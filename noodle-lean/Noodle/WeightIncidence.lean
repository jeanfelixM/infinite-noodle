import Noodle.WeightCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
Square estimates for the ordinary and exceptional (parent) incidences.
The parent estimate here keeps the ordered sibling sum, treated separately
by a change of variables.
-/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {c : ℤ}

theorem sum3 {α β κ : Type*} (A : Finset α) (B : Finset β) (S : Finset κ)
    (v : α → β → κ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ i ∈ S, v a b i) =
      ∑ i ∈ S, ∑ a ∈ A, ∑ b ∈ B, v a b i := by
  rw [← sum_comm (s := A) (t := S)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem weighted_square (w : Row) (T : Finset Proposal) (u : Row → ℝ)
    (a : Proposal → ℝ) (ha : ∀ e, 0 < a e) :
    (∑ e ∈ T, gamma w e * |Q u w e|)^2 ≤
      (∑ e ∈ T, gamma w e * (Q u w e)^2 / a e) * ∑ e ∈ T, gamma w e * a e := by
  let f := fun e => gamma w e * (Q u w e)^2 / a e
  let g := fun e => gamma w e * a e
  have hf : ∀ e, 0 ≤ f e := fun e =>
    div_nonneg (mul_nonneg (gamma_nonneg ..) (sq_nonneg _)) (ha e).le
  have hg : ∀ e, 0 ≤ g e := fun e => mul_nonneg (gamma_nonneg ..) (ha e).le
  have hm : ∀ e, √(f e) * √(g e) = gamma w e * |Q u w e| := by
    intro e
    rw [← Real.sqrt_mul (hf e)]
    have heq : f e * g e = (gamma w e * Q u w e)^2 := by
      unfold f g
      rw [mul_comm (gamma w e) (a e), ← mul_assoc, div_mul_cancel₀ _ (ha e).ne']
      ring
    rw [heq,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (gamma_nonneg ..)]
  have hs := sum_mul_sq_le_sq_mul_sq T (fun e => √(f e)) (fun e => √(g e))
  simp only [hm,Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] at hs
  exact hs

def U (u : Row → ℝ) (w : Row) (c : ℤ) (e : Proposal) : ℝ :=
  if c ∈ ordinary w e then gamma w e * |Q u w e| else 0

def V (u : Row → ℝ) (w : Row) (c : ℤ) (e : Proposal) : ℝ :=
  if parent w e c then gamma w e * |Q u w e| else 0

theorem U_nonneg (u : Row → ℝ) (w : Row) (c : ℤ) (e : Proposal) : 0 ≤ U u w c e := by
  unfold U
  split
  · exact mul_nonneg (gamma_nonneg ..) (abs_nonneg _)
  · exact le_rfl

theorem V_nonneg (u : Row → ℝ) (w : Row) (c : ℤ) (e : Proposal) : 0 ≤ V u w c e := by
  unfold V
  split
  · exact mul_nonneg (gamma_nonneg ..) (abs_nonneg _)
  · exact le_rfl

theorem ordinary_one (hw : GoodRow w) (u : Row → ℝ) (T : Finset Proposal) (c : ℤ) :
    (∑ e ∈ T, U u w c e)^2 ≤
      25 * ∑ e ∈ T, if c ∈ ordinary w e then gamma w e * (Q u w e)^2 / degree w e else 0 := by
  unfold U
  rw [← sum_filter,← sum_filter,mul_comm]
  refine (weighted_square w _ u (degree w) (degree_pos w)).trans ?_
  exact mul_le_mul_of_nonneg_left (ordinary_charge hw T c)
    (sum_nonneg fun e _ => div_nonneg
      (mul_nonneg (gamma_nonneg ..) (sq_nonneg _)) (degree_pos ..).le)

theorem ordinary_many (J : Finset ℤ) (w : Row) (u : Row → ℝ) (e : Proposal) :
    (∑ c ∈ J, if c ∈ ordinary w e then gamma w e * (Q u w e)^2 / degree w e else 0) ≤
      gamma w e * (Q u w e)^2 := by
  rw [sum_ite_mem,sum_const,nsmul_eq_mul]
  have hc : ((J ∩ ordinary w e).card : ℝ) ≤ degree w e := by
    have := (card_le_card (inter_subset_right (s₁:=J) (s₂:=ordinary w e))).trans (ordinary_card w e)
    unfold degree
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right hc (div_nonneg
    (mul_nonneg (gamma_nonneg ..) (sq_nonneg _)) (degree_pos ..).le)).trans ?_
  exact le_of_eq (mul_div_cancel₀ _ (degree_pos w e).ne')

theorem ordinary_square (hw : GoodRow w) (J I : Finset ℤ) (u : Row → ℝ) :
    (∑ c ∈ J, (∑ e ∈ proposals I, U u w c e)^2) ≤ 25 * E I u w := by
  refine (sum_le_sum (fun c _ => ordinary_one hw u (proposals I) c)).trans ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ => ordinary_many J w u e)) (by norm_num)

/-- A bound for the squared total at one parent by a full ordered pair sum. -/
theorem parent_one (w : Row) (u : Row → ℝ) (T : Finset Proposal) (c : ℤ) :
    (∑ e ∈ T, V u w c e)^2 ≤ ∑ e ∈ T, ∑ g ∈ T,
      if parent w e c ∧ parent w g c then gamma w e * gamma w g * (Q u w e)^2 else 0 := by
  let S := T.filter (fun e => parent w e c)
  have hs := weighted_square w S u (fun _ => 1) (fun _ => one_pos)
  simp only [div_one,mul_one,sum_mul_sum] at hs
  unfold V
  rw [← sum_filter]
  refine hs.trans (le_of_eq ?_)
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rw [sum_filter]
  by_cases h : parent w e c
  · simp only [h,if_true,true_and]
    exact sum_congr rfl fun g _ => by split <;> ring
  · simp [h]

def siblingWeight (w : Row) (e g : Proposal) : ℝ :=
  if Siblings w e g then gamma w e * gamma w g else 0

theorem siblingWeight_nonneg (w : Row) (e g : Proposal) : 0 ≤ siblingWeight w e g := by
  unfold siblingWeight
  split
  · exact mul_nonneg (gamma_nonneg ..) (gamma_nonneg ..)
  · exact le_rfl

def Z (I : Finset ℤ) (u : Row → ℝ) (w : Row) : ℝ :=
  ∑ e ∈ proposals I, ∑ g ∈ proposals I, siblingWeight w e g * (Q u w e)^2

theorem parent_many (J : Finset ℤ) (w : Row) (u : Row → ℝ) (e g : Proposal) :
    (∑ c ∈ J, if parent w e c ∧ parent w g c then
      gamma w e * gamma w g * (Q u w e)^2 else 0) ≤
      siblingWeight w e g * (Q u w e)^2 := by
  by_cases he : Active w e
  · by_cases hg : Active w g
    · by_cases hs : Siblings w e g
      · have ht : ∀ c, parent w e c ∧ parent w g c ↔ c = outerL w g := by
          intro c
          simp [parent,hs.leftPeak,hs.rightPeak,hs.common]
        simp only [ht,sum_ite_eq',siblingWeight,if_pos hs]
        split
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (gamma_nonneg ..) (gamma_nonneg ..)) (sq_nonneg _)
      · have ht : ∀ c, ¬ (parent w e c ∧ parent w g c) := by
          rintro c ⟨⟨he',hc⟩,⟨hg',hc'⟩⟩
          exact hs ⟨he,hg,he',hg',hc.symm.trans hc'⟩
        simp [ht,siblingWeight,hs]
    · simp [siblingWeight,gamma_inactive hg]
  · simp [siblingWeight,gamma_inactive he]

theorem parent_square (J I : Finset ℤ) (w : Row) (u : Row → ℝ) :
    (∑ c ∈ J, (∑ e ∈ proposals I, V u w c e)^2) ≤ Z I u w := by
  refine (sum_le_sum (fun c _ => parent_one w u (proposals I) c)).trans ?_
  rw [← sum3]
  exact sum_le_sum fun e _ => sum_le_sum fun g _ => parent_many J w u e g

end
end Noodle.Weight
