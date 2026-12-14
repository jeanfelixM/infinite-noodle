import Lean.Replay
import Noodle

/-!
Optional kernel audit for the stationary integer-sign theorem.

Run this file with `lake env lean -j2 <path-to-this-file>` after building
the project. It needs the compiled imports and their private proof bodies.

The audit reads the checked constants directly. It does not use imported
axiom lists to select dependencies. It rejects missing and unsafe constants,
partial definitions and axioms outside the stated list, then replays the
joint dependency closure in an empty environment at trust level zero.
Lean's own kernel is used for replay. This checks the specified roots.
It does not authenticate source files, binaries or the toolchain.
-/

open Lean

/- Check the expanded mathematical statement, including both products. -/
open MeasureTheory in
open scoped ENNReal in
example :
    ∀ᵐ z : Bool → ℤ → ℤ ∂(Measure.infinitePi fun _ : Bool =>
       Measure.infinitePi fun _ : ℤ =>
         (2⁻¹ : ℝ≥0∞) • Measure.dirac (1:ℤ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1:ℤ)),
    ∀ v : ℤ, Set.Finite {u : ℤ |
      Relation.EqvGen (fun i j : ℤ => ∃ r : Bool, z r i = 1 ∧
        IsLeast {k : ℤ | i < k ∧ (∑ l ∈ Finset.Icc i k, z r l) = 0} j) v u} :=
  Noodle.stationary_noodle

run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  let roots := #[``Noodle.stationary_noodle, ``Noodle.original_matching, ``Noodle.original_theta_zero,
                 ``Noodle.ae_extinction, ``Noodle.theta_zero, ``Noodle.original_probability,
                 ``Noodle.law_as_single_product, ``Noodle.coin_mass, ``Noodle.ae_unique,
                 ``Noodle.theta_iff_absence, ``Noodle.dangling_iff_exit, ``Noodle.dangling_local,
                 ``Noodle.q_antitone, ``Noodle.q_limit, ``Noodle.theta_inf,
                 ``Noodle.ModelChecks.original_exact_cylinders,
                 ``Noodle.ModelChecks.measurable_integer_event,
                 ``Noodle.ModelChecks.labeled_graph_extinction,
                 ``Noodle.ModelChecks.labeled_origin,
                 ``Noodle.ModelChecks.one_edge_per_row,
                 ``Noodle.ModelChecks.finite_labeled_edges,
                 ``Noodle.ModelChecks.parallel_probability,
                 ``Noodle.ModelChecks.global_probability_zero,
                 ``Noodle.ModelChecks.nonempty_infinite_event,
                 ``Noodle.ModelChecks.law_theta_eq,
                 ``Noodle.ModelChecks.all_coordinates_valid]
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut pending : Array Name := roots
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut ax : Std.HashSet Name := {}
  let mut opaques : Nat := 0
  let mut project : Nat := 0
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if decls.contains name then continue
    let some ci := ker.find? name | throwError "absent declaration {name}"
    if ci.name != name then throwError "bad name {name}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe/partial {name}"
    if let some idx := env.getModuleIdxFor? name then
      if (`Noodle).isPrefixOf env.header.moduleNames[idx.toNat]! then
        project := project + 1
    if let .axiomInfo _ := ci then
      unless standard.contains name do
        throwError "extra axiom {name}"
      ax := ax.insert name
    if let .opaqueInfo _ := ci then
      if (ci.value? (allowOpaque := true)).isNone then throwError "missing opaque body {name}"
      opaques := opaques + 1
    decls := decls.insert name ci
    -- getUsedConstantsAsSet visits the type and the body, including opaque bodies.
    for dep in ci.getUsedConstantsAsSet do
      if !decls.contains dep then pending := pending.push dep
    -- Also carry complete mutual inductive blocks and recursor reduction rules.
    if let .inductInfo val := ci then
      pending := pending ++ val.all.toArray
    if let .ctorInfo val := ci then
      pending := pending.push val.induct
    if let .recInfo val := ci then
      for rule in val.rules do
        pending := pending.push rule.ctor ++ rule.rhs.getUsedConstants
  unless ax.size == standard.length do
    throwError "expected all three standard axioms, found {ax.toArray}"
  logInfo m!"Dependency set {decls.size}, project {project}, axioms {ax.toArray}, opaques {opaques}"
  let fresh ← mkEmptyEnvironment 0
  let checked ← fresh.replay decls
  let replayed := checked.checked.get
  for (name, original) in decls do
    let some current := replayed.find? name | throwError "not replayed {name}"
    if current.type != original.type || current.levelParams != original.levelParams ||
        current.value? (allowOpaque := true) != original.value? (allowOpaque := true) then
      throwError "changed dependency {name}"
  for root in roots do
    let some (.thmInfo r) := replayed.find? root | throwError "not replayed {root}"
    let some (.thmInfo t) := ker.find? root | throwError "not a theorem {root}"
    if r.type != t.type || r.value != t.value || r.levelParams != t.levelParams then
      throwError "changed theorem {root}"
  logInfo m!"Kernel replay at trust level 0 succeeded for {decls.size} declarations."
  logInfo m!"Theorem types, universe parameters and proof bodies agree for {roots}"
