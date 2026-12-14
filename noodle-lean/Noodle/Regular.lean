import Noodle.Cube
import Noodle.Observable
import Noodle.DeleteWalk
import Noodle.WalkGood

/-! Recurrence and canonical noncrossing matchings, for both whole-line words. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

open Deletion

theorem test_rightTrip (r : Bool) (s R : ℤ) :
    Test (fun x => RightTrip (x r) s R 0) := by
  apply test_ex; intro t
  apply (test_const (s ≤ t)).both
  apply (test_const (t ≤ R)).both
  exact measurableSet_lt (meas_inc r s t) measurable_const

theorem test_leftTrip (r : Bool) (s L : ℤ) :
    Test (fun x => LeftTrip (x r) s L 0) := by
  apply test_ex; intro t
  apply (test_const (L < t)).both
  apply (test_const (t ≤ s)).both
  exact measurableSet_lt measurable_const (meas_inc r t s)

theorem ae_trips {Trip : Row → ℤ → Prop} (r : Bool)
    (ht : ∀ t, Test (fun x => Trip (x r) t))
    (h : ∀ ε : ℝ, 0 < ε → ∃ t I, ∀ C, ClosedCube C I →
      (∑ w ∈ C, miss (Trip w t)) ≤ ε * C.card) :
    ∀ᵐ x ∂law, ∃ t, Trip (x r) t := by
  suffices hh : ∀ᵐ x ∂law, ¬¬∃ t, Trip (x r) t by simpa using hh
  apply ae_of_prob_small
  intro ε he
  obtain ⟨t,I,hbound⟩ := h ε he
  apply (prob_mono (Q:=fun x => ¬Trip (x r) t) (fun x h h' => h ⟨t,h'⟩)).trans
  rw [← (ht t).no.expect]
  have hi := transfer r I (ht t).no.int (integrable_const ε) (Eventually.of_forall (fun x => by
    have hh := hbound _ (cube_closed I (x r))
    have hb (p : Prop) : bit (¬p) = miss p := by by_cases h : p <;> simp [miss,bit,h]
    simp only [cubeSum,setRow_apply,hb,sum_const,nsmul_eq_mul]
    rw [mul_comm _ ε]; exact hh))
  simpa using hi

theorem ae_goodRow (r : Bool) : ∀ᵐ x ∂law, GoodRow (x r) := by
  have hr : ∀ᵐ x ∂law, ∀ s : ℤ, ∃ R, RightTrip (x r) s R 0 := by
    apply ae_all_iff.mpr
    intro s
    apply ae_trips (Trip:=fun w R => RightTrip w s R 0) r (test_rightTrip r s)
    intro ε he
    obtain ⟨N,h⟩ := right_trip_bound 0 le_rfl ε he
    exact ⟨s+N,Ico s (s+N),fun C hc => h hc le_rfl (Subset.refl _)⟩
  have hl : ∀ᵐ x ∂law, ∀ s : ℤ, ∃ L, LeftTrip (x r) s L 0 := by
    apply ae_all_iff.mpr
    intro s
    apply ae_trips (Trip:=fun w L => LeftTrip w s L 0) r (test_leftTrip r s)
    intro ε he
    obtain ⟨N,h⟩ := left_trip_bound 0 le_rfl ε he
    exact ⟨s-N-1,Ico (s-N) s,fun C hc => h hc (by omega) (Subset.refl _)⟩
  filter_upwards [hr,hl] with x hx hx'
  exact goodRow_of_trips hx hx'

theorem ae_good : ∀ᵐ x ∂law, Good x := ae_all_iff.mpr ae_goodRow

end
end Noodle

