import Noodle

open MeasureTheory
open scoped ENNReal

/-- Type-check against the target using only Lean and Mathlib names in the statement. -/
example :
    ∀ᵐ X : Bool → ℤ → ℤ ∂(Measure.infinitePi fun _ : Bool =>
       Measure.infinitePi fun _ : ℤ =>
         (2⁻¹ : ℝ≥0∞) • Measure.dirac (1:ℤ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1:ℤ)),
    ∀ v : ℤ, Set.Finite {u : ℤ |
      Relation.EqvGen (fun i j : ℤ => ∃ s : Bool, X s i = 1 ∧
        IsLeast {k : ℤ | i < k ∧ (∑ l ∈ Finset.Icc i k, X s l) = 0} j) v u} :=
  Noodle.stationary_noodle

#print Noodle.stationary_noodle
#print Noodle.original_theta_zero
#check Noodle.firstReturn_iff
#print Noodle.OriginalConn
#print Noodle.FirstReturn
#print Noodle.originalLaw
#print Noodle.signLaw
#print Noodle.ValidRow
#check Noodle.original_matching
#check Noodle.original_probability
#check Noodle.ae_extinction
#check Noodle.theta_zero
#check Noodle.theta_iff_absence
#check Noodle.dangling_iff_exit
#check Noodle.dangling_local
#check Noodle.q_antitone
#check Noodle.q_limit
#check Noodle.theta_inf
#print axioms Noodle.stationary_noodle
#print axioms Noodle.original_theta_zero
#print axioms Noodle.original_matching
#print axioms Noodle.original_probability
#print axioms Noodle.ae_extinction
#print axioms Noodle.theta_zero
#print axioms Noodle.ae_unique
#print axioms Noodle.theta_iff_absence
#print axioms Noodle.dangling_iff_exit
#print axioms Noodle.dangling_local
#print axioms Noodle.q_antitone
#print axioms Noodle.q_limit
#print axioms Noodle.theta_inf


#check Noodle.ModelChecks.original_exact_cylinders
#check Noodle.ModelChecks.labeled_graph_extinction
#check Noodle.ModelChecks.one_edge_per_row
#check Noodle.ModelChecks.global_probability_zero
#check Noodle.ModelChecks.nonempty_infinite_event
#print axioms Noodle.ModelChecks.original_exact_cylinders
#print axioms Noodle.ModelChecks.measurable_integer_event
#print axioms Noodle.ModelChecks.labeled_graph_extinction
#print axioms Noodle.ModelChecks.labeled_origin
#print axioms Noodle.ModelChecks.one_edge_per_row
#print axioms Noodle.ModelChecks.finite_labeled_edges
#print axioms Noodle.ModelChecks.parallel_probability
#print axioms Noodle.ModelChecks.global_probability_zero
#print axioms Noodle.ModelChecks.nonempty_infinite_event

#print axioms Noodle.ModelChecks.law_theta_eq
#print axioms Noodle.ModelChecks.all_coordinates_valid

