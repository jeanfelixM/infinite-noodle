import Noodle.WeightColor
import Noodle.WeightSibling

/-! Second moments of the selected sums. The mixed square identity is applied
before discarding the additional black constraints in the joint count. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {C : Finset Row} {I J : Finset ℤ}

def M (I : Finset ℤ) (χ : Color) (b : ℤ) (u : Row → ℝ) (w : Row) : ℝ :=
  ∑ e ∈ proposals I, flag χ b w e * Q u w e

theorem flag_product (χ : Color) (b : ℤ) (w : Row) (e g : Proposal) :
    flag χ b w e * flag χ b w g =
      if Marked χ b w e ∧ Marked χ b w g then 1 else 0 := by
  by_cases he : Marked χ b w e <;> by_cases hg : Marked χ b w g <;> simp [flag,he,hg]

theorem flag_product_turn (hw : GoodRow w) (hw' : GoodRow (turn w g))
    (χ : Color) (b : ℤ) (e : Proposal) :
    flag χ b (turn w g) e * flag χ b (turn w g) g = flag χ b w e * flag χ b w g := by
  have hh : Marked χ b (turn w g) e ∧ Marked χ b (turn w g) g ↔
      Marked χ b w e ∧ Marked χ b w g := by
    constructor
    · rintro ⟨he,hg⟩
      simpa only [turn_turn] using
        And.intro (he.persist hw' (by rwa [turn_turn]) hg) (hg.own hw')
    rintro ⟨he,hg⟩
    exact ⟨he.persist hw hw' hg,hg.own hw⟩
  rw [flag_product,flag_product,if_congr hh rfl rfl]

theorem flag_mixed (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (he : e ∈ proposals I) (hg : g ∈ proposals I) (hne : e ≠ g)
    (χ : Color) (b : ℤ) (u : Row → ℝ) :
    (∑ w ∈ C, flag χ b w e * flag χ b w g * mixed u w e g) =
      4 * ∑ w ∈ C, flag χ b w e * flag χ b w g * (Q u w e * Q u w g) := by
  refine mixed_identity hC he hg u (fun w => flag χ b w e * flag χ b w g) ?_ ?_ ?_
  · intro w hw
    rw [mul_comm,flag_product_turn (hG _ hw) (hG _ (turn_mem hC hw he)),mul_comm]
  · intro w hw
    exact flag_product_turn (hG _ hw) (hG _ (turn_mem hC hw hg)) χ b e
  intro w hw hn
  rw [flag_product] at hn
  by_cases h : Marked χ b w e ∧ Marked χ b w g
  · exact h.1.separate (hG _ hw) h.2 hne
  exact (hn (if_neg h)).elim

theorem average_offdiag (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (he : e ∈ proposals I) (hg : g ∈ proposals I) (hne : e ≠ g)
    (hJ : sites C I ⊆ J) (b : ℤ) (u : Row → ℝ) :
    (∑ p ∈ palette J, ∑ w ∈ C,
      flag (color p) b w e * flag (color p) b w g * (Q u w e * Q u w g)) ≤
      (81 * N J / 4) * ∑ w ∈ C, jointWeight w e g * mixed u w e g := by
  have h1 : (∑ p ∈ palette J, ∑ w ∈ C,
      flag (color p) b w e * flag (color p) b w g * mixed u w e g) ≤
      (81 * N J) * ∑ w ∈ C, jointWeight w e g * mixed u w e g := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (flag_pair (hG _ hw) ((sites_cover hw he).trans hJ) ((sites_cover hw hg).trans hJ) hne b)
      (mixed_nonneg ..)
  have h2 := sum_congr (s₁:=palette J) rfl (fun p _ => flag_mixed hC hG he hg hne (color p) b u)
  rw [h2,← mul_sum] at h1
  linarith only [h1]

theorem average_diag (hG : ∀ w ∈ C, GoodRow w)
    (he : e ∈ proposals I) (hJ : sites C I ⊆ J) (b : ℤ) (u : Row → ℝ) :
    (∑ p ∈ palette J, ∑ w ∈ C,
      flag (color p) b w e * flag (color p) b w e * (Q u w e * Q u w e)) ≤
      N J * ∑ w ∈ C, gamma w e * (Q u w e)^2 := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun w hw => ?_
  simp only [flag_sq]
  rw [← sq,← sum_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (flag_le (hG _ hw) ((sites_cover hw he).trans hJ) b)
    (sq_nonneg _)

theorem average_pair (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (he : e ∈ proposals I) (hg : g ∈ proposals I)
    (hJ : sites C I ⊆ J) (b : ℤ) (u : Row → ℝ) :
    (∑ p ∈ palette J, ∑ w ∈ C,
      flag (color p) b w e * flag (color p) b w g * (Q u w e * Q u w g)) ≤
      (if e = g then N J * ∑ w ∈ C, gamma w e * (Q u w e)^2 else 0) +
      (81 * N J / 4) * ∑ w ∈ C, jointWeight w e g * mixed u w e g := by
  by_cases heq : e = g
  · subst g
    rw [if_pos rfl]
    refine (average_diag hG he hJ b u).trans (le_add_of_nonneg_right ?_)
    have hn := N_pos J
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      mul_nonneg (jointWeight_nonneg ..) (mixed_nonneg ..))
  rw [if_neg heq,zero_add]
  exact average_offdiag hC hG he hg heq hJ b u

theorem M_square_expand (C : Finset Row) (I : Finset ℤ) (χ : Color) (b : ℤ) (u : Row → ℝ) :
    (∑ w ∈ C, (M I χ b u w)^2) =
      ∑ e ∈ proposals I, ∑ g ∈ proposals I, ∑ w ∈ C,
        flag χ b w e * flag χ b w g * (Q u w e * Q u w g) := by
  rw [sum3]
  refine sum_congr rfl fun w _ => ?_
  rw [M,sq,sum_mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun g _ => by ring

theorem M_square (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hJ : sites C I ⊆ J) (b : ℤ) (u : Row → ℝ) :
    (∑ p ∈ palette J, ∑ w ∈ C, (M I (color p) b u w)^2) ≤ 100000 * N J * D C I u := by
  simp only [M_square_expand]
  rw [← sum3 (proposals I) (proposals I) (palette J)]
  refine (sum_le_sum (fun e he => sum_le_sum
    (fun g hg => average_pair hC hG he hg hJ b u))).trans ?_
  have hdiag : (∑ e ∈ proposals I, ∑ g ∈ proposals I,
      if e = g then N J * ∑ w ∈ C, gamma w e * (Q u w e)^2 else 0) =
      N J * ∑ w ∈ C, E I u w := by
    rw [show (∑ w ∈ C, E I u w) = ∑ e ∈ proposals I, ∑ w ∈ C, gamma w e * (Q u w e)^2
      from sum_comm,mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [sum_ite_eq,if_pos he]
  simp only [sum_add_distrib,← mul_sum]
  rw [hdiag]
  have hk := mul_le_mul_of_nonneg_left (K_bound hC hG u) (N_pos J).le
  have he : N J * (∑ w ∈ C, E I u w) ≤ N J * D C I u :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (N_pos J).le
  have hd := mul_nonneg (N_pos J).le (D_nonneg C I u)
  unfold K at hk
  linarith only [hk,he,hd]

end
end Noodle.Weight
