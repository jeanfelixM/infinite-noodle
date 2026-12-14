import Noodle.WeightBad
import Noodle.WeightPersistence

/-!
For any coefficient constant along the two exchanges and supported on separate
pairs, the integrated cross term is a nonnegative mixed difference square.
This will apply both to the full commuting event and to each fixed coloring.
-/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {C : Finset Row} {I : Finset ℤ}

def mixed (u : Row → ℝ) (w : Row) (e g : Proposal) : ℝ :=
  (Q u w e - Q u (turn w g) e)^2

theorem mixed_nonneg (u : Row → ℝ) (w : Row) (e g : Proposal) : 0 ≤ mixed u w e g :=
  sq_nonneg _

theorem mixed_identity (hC : ClosedCube C I) (he : e ∈ proposals I) (hg : g ∈ proposals I)
    (u a : Row → ℝ) (heq : ∀ w ∈ C, a (turn w e) = a w)
    (hgq : ∀ w ∈ C, a (turn w g) = a w)
    (hs : ∀ w ∈ C, a w ≠ 0 → Separate e g) :
    (∑ w ∈ C, a w * mixed u w e g) =
      4 * ∑ w ∈ C, a w * (Q u w e * Q u w g) := by
  let F : Row → ℝ := fun w => a w * (Q u w e * Q u w g)
  have hp : ∀ w ∈ C, a w * mixed u w e g =
      F w + F (turn w e) + F (turn w g) + F (turn (turn w g) e) := by
    intro w hw
    dsimp only [F]
    rw [heq w hw,heq _ (turn_mem hC hw hg),hgq w hw]
    by_cases hz : a w = 0
    · simp [hz]
    have hc := hs w hw hz
    rw [Q_turn,Q_turn,Q_turn,turn_comm w (separate_swap hc),Q_turn]
    simp only [mixed,Q,turn_comm w hc]
    ring
  rw [sum_congr rfl hp,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  rw [sum_turn hC he F,sum_turn hC hg F,sum_turn hC hg (fun w => F (turn w e)),sum_turn hC he F]
  unfold F
  ring

theorem jointWeight_symm (w : Row) (e g : Proposal) : jointWeight w e g = jointWeight w g e := by
  have heq : Joint w e g ↔ Joint w g e := ⟨Joint.symm,Joint.symm⟩
  simp only [jointWeight,heq,mul_comm (gamma w e) (gamma w g)]

theorem jointWeight_turn (hw : GoodRow w) (hw' : GoodRow (turn w g)) (e : Proposal) :
    jointWeight (turn w g) e g = jointWeight w e g := by
  by_cases h : Joint w e g
  · rw [jointWeight,jointWeight,if_pos (h.persist hw hw'),if_pos h,h.gamma hw,gamma_turn]
  have h' : ¬ Joint (turn w g) e g := by
    intro hj
    exact h (by simpa only [turn_turn] using hj.persist hw' (by rwa [turn_turn]))
  rw [jointWeight,jointWeight,if_neg h',if_neg h]

theorem joint_mixed (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (he : e ∈ proposals I) (hg : g ∈ proposals I) (u : Row → ℝ) :
    (∑ w ∈ C, jointWeight w e g * mixed u w e g) =
      4 * ∑ w ∈ C, jointWeight w e g * (Q u w e * Q u w g) := by
  refine mixed_identity hC he hg u (fun w => jointWeight w e g) ?_ ?_ ?_
  · intro w hw
    rw [jointWeight_symm,jointWeight_turn (hG _ hw) (hG _ (turn_mem hC hw he)),jointWeight_symm]
  · intro w hw
    exact jointWeight_turn (hG _ hw) (hG _ (turn_mem hC hw hg)) e
  intro w _ hn
  by_cases h : Joint w e g
  · exact h.sep
  exact (hn (if_neg h)).elim

def K (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : ℝ :=
  ∑ e ∈ proposals I, ∑ g ∈ proposals I, ∑ w ∈ C, jointWeight w e g * mixed u w e g

theorem K_nonneg (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : 0 ≤ K C I u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (jointWeight_nonneg ..) (mixed_nonneg ..)

theorem K_cross (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w) (u : Row → ℝ) :
    K C I u = 4 * ∑ w ∈ C, ∑ e ∈ proposals I, ∑ g ∈ proposals I,
      jointWeight w e g * (Q u w e * Q u w g) := by
  unfold K
  rw [← sum3 (proposals I) (proposals I) C,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [mul_sum]
  exact sum_congr rfl fun g hg => joint_mixed hC hG he hg u

theorem K_le_Z (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w) (u : Row → ℝ) :
    K C I u ≤ 4 * (∑ w ∈ C, (H I u w)^2) + 3300 * (∑ w ∈ C, E I u w) +
      (∑ w ∈ C, Z I u w) / 8 := by
  rw [K_cross hC hG]
  have hs := sum_le_sum (s:=C) (fun w hw => joint_cross (hG w hw) I u)
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at hs
  linarith only [hs]

end
end Noodle.Weight
