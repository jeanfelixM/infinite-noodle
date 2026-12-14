# Finiteness of components in the stationary infinite noodle

**Theorem.** In two independent rows of independent fair signs on the whole integer line, match an opening to its least subsequent inclusive zero sum in its own row. With probability one every connected component of the two matchings is finite. In particular \(\theta=0\).

## Check the theorem

Use a fresh extraction of this directory, Git, Python 3.8 or later and Lean's [elan](https://github.com/leanprover/elan) toolchain manager on the PATH. The toolchain file selects Lean **4.33.1**. The manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and lists the transitive revisions. Keep those pins. Initial dependency downloads require network access and several GB of space. From this directory run

```sh
python3 verify.py --fresh
```

The script checks [source digests](SOURCE_SHA256), downloads relevant Mathlib cache files, builds the project with warnings treated as errors, checks the expanded statement, prints axiom dependencies, and replays the proof. The final `--fresh` step additionally asks Lean's own `leanchecker` to replay the full imported environment. It can take several minutes. Use `--skip-cache` with an existing Mathlib installation in Lake's dependency tree. An optional `--packages FILE` is a Lake override for local dependencies.

After the dependencies are available the core commands are

```sh
lake --no-cache --wfail build Noodle
lake env lean -j2 Verify.lean
lake env lean -j2 Replay.lean
lake env leanchecker --fresh --verbose Noodle
```

A clean rebuild means starting with an extraction containing no `.lake/build`. The `--fresh` option controls the extra kernel replay, independently of Lake's build cache. The archive contains no project object files or executables.

## What was proved

[Original.lean](Noodle/Original.lean) ends with `Noodle.stationary_noodle`. The example in [Verify.lean](Verify.lean) supplies its type entirely in Lean and Mathlib notation. There are no hypotheses.

```lean
open MeasureTheory
open scoped ENNReal

example :
    ∀ᵐ X : Bool → ℤ → ℤ ∂(Measure.infinitePi fun _ : Bool =>
       Measure.infinitePi fun _ : ℤ =>
         (2⁻¹ : ℝ≥0∞) • Measure.dirac (1:ℤ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1:ℤ)),
    ∀ v : ℤ, Set.Finite {u : ℤ |
      Relation.EqvGen (fun i j : ℤ => ∃ s : Bool, X s i = 1 ∧
        IsLeast {k : ℤ | i < k ∧ (∑ l ∈ Finset.Icc i k, X s l) = 0} j) v u} :=
  Noodle.stationary_noodle
```

The two values of `Bool` index rows. The products give independent signs in each row and independence between the rows. `Finset.Icc` includes both endpoints. `IsLeast` requires membership in the displayed set and minimality there. `Relation.EqvGen` gives precisely undirected connectivity by a finite path of these edges. The almost-sure quantifier covers **all** integer roots at once.

| Claim | Lean theorem in namespace `Noodle` |
|---|---|
| Probability law, perfect noncrossing matchings | `original_probability`, `original_matching` |
| Probability zero at the origin | `original_theta_zero` |
| Exact probabilities of finite prescribed signs | `ModelChecks.original_exact_cylinders` |
| Probability zero of an infinite component anywhere | `ModelChecks.global_probability_zero` |
| Same conclusion in a graph with row-labelled parallel edges | `ModelChecks.labeled_graph_extinction`, `ModelChecks.one_edge_per_row` |
| Nonvacuity, including deterministic valid rows yielding an infinite path | `ModelChecks.nonempty_infinite_event` |
| Unmatched exits give a local test | `dangling_iff_exit`, `dangling_local` |
| Coordinate exit probabilities decrease to their infimum, which is zero | `q_antitone`, `q_limit`, `theta_inf`, `q_vanish` |

The window theorems use the internal Boolean encoding. `signs_preserving`, `originalConn_signs` and `ModelChecks.law_theta_eq` verify its relation to the integer formulation. The graph has no extra horizontal edges. See [ModelChecks](Noodle/ModelChecks.lean) and [WindowExit](Noodle/WindowExit.lean).

## How to read the proof

Work backwards from [Extinction](Noodle/Extinction.lean). If a double ray exists almost surely, [Branches](Noodle/Branches.lean) proves its uniqueness. Order two distant anchors along the oriented ray. The comparison reverses under simultaneous unit shift up to an error tending to zero. [OrderCube](Noodle/OrderCube.lean), [Protected](Noodle/Protected.lean) and [Loss](Noodle/Loss.lean) show that the same comparison is stable when many compatible one-row switches are resampled.

[Weight](Noodle/Weight.lean) converts this stability into small weighted exchange energy for a nearby function. [Forest](Noodle/Forest.lean) bounds the cost of changing a sibling list. [Delete](Noodle/Delete.lean) bounds the cost of translating a row. [Comparison](Noodle/Comparison.lean) and [Translate](Noodle/Translate.lean) combine these bounds. Two separate translations then preserve the sign asymptotically, contradicting reversal. `survival_dichotomy` turns exclusion of almost sure survival into almost sure simultaneous finiteness. No uniqueness theorem or tail estimate for meanders is assumed.

## Evidence and scope

The recorded build used the pinned source archives and pre-existing Mathlib cache files through Lake's local package override. The project itself was built from source with no precompiled project files. All 83 project modules compiled. [Verify](checks/verify.log) reports exactly `propext`, `Classical.choice` and `Quot.sound` for the main theorem. There are no project axioms and no proof placeholders.

[Replay.lean](Replay.lean) traverses the proof bodies and types of 26 roots, rejects unsafe or partial declarations and other axioms in their dependency set, then replays that set in an empty Lean environment at trust level zero. It checks equality of the resulting types, universe parameters and proof bodies. The [replay log](checks/replay.log) shows 36,058 declarations, including 2,241 from the project. This is a wider check than replaying the single main theorem. See also the [clean build](checks/build.log), [full fresh replay](checks/fresh.log) and [second build using the script](checks/recipe.log).

The check files are separate from the proof. They inspect it after building `Noodle`. A further audit package supplies alternative checkers and a comparison with an independently compiled Mathlib-only statement. The trust assumptions of the basic check include Lean's kernel and the meaning of its standard definitions. A digest tests consistency of a local copy. It does not authenticate the distribution. No claim of publication or human peer review is intended.
