import Noodle.WeightMixed

/-! Sibling pairs and absorption of the exceptional parent contribution. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {C : Finset Row} {I : Finset ℤ}

theorem sibling_point (hw : GoodRow w) (u : Row → ℝ) (e g : Proposal) :
    siblingWeight w e g * (Q u w e)^2 ≤
      2 * (siblingWeight w e g * (Q u (turn w g) e)^2) +
      2 * (jointWeight w e g * mixed u w e g) := by
  have hn := mul_nonneg (jointWeight_nonneg w e g) (mixed_nonneg u w e g)
  by_cases hs : Siblings w e g
  · by_cases he : e = g
    · subst g
      rw [Q_turn,neg_sq]
      linarith only [hn,mul_nonneg (siblingWeight_nonneg w e e) (sq_nonneg (Q u w e))]
    rw [siblingWeight,if_pos hs,jointWeight,if_pos (hs.joint hw he),mixed]
    have hp := mul_nonneg (mul_nonneg (gamma_nonneg w e) (gamma_nonneg w g))
      (sq_nonneg (Q u w e - 2 * Q u (turn w g) e))
    linarith only [hp]
  rw [siblingWeight,if_neg hs]
  linarith only [hn]

theorem sibling_image_pair (hw' : GoodRow (turn w g)) (e : Proposal) :
    siblingWeight (turn w g) e g ≤ gamma w e *
      ∑ c ∈ black w e, if c ∈ ordinary w g then gamma w g else 0 := by
  have hn : ∀ c : ℤ, 0 ≤ (if c ∈ ordinary w g then gamma w g else 0) := by
    intro c
    split
    · exact gamma_nonneg ..
    · exact le_rfl
  by_cases hs : Siblings (turn w g) e g
  · obtain ⟨c,hc,hc'⟩ := hs.image hw'
    rw [turn_turn] at hc hc'
    have hγ := hs.gamma hw'
    rw [turn_turn] at hγ
    rw [siblingWeight,if_pos hs,← hγ,gamma_turn]
    apply mul_le_mul_of_nonneg_left _ (gamma_nonneg ..)
    have ht := single_le_sum (s:=black w e) (fun c _ => hn c) hc
    rwa [if_pos hc'] at ht
  rw [siblingWeight,if_neg hs]
  exact mul_nonneg (gamma_nonneg ..) (sum_nonneg fun c _ => hn c)

theorem sibling_image_sum (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hw : w ∈ C) (e : Proposal) :
    (∑ g ∈ proposals I, siblingWeight (turn w g) e g) ≤ 100 * gamma w e := by
  refine (sum_le_sum (fun g hg => sibling_image_pair (hG _ (turn_mem hC hw hg)) e)).trans ?_
  rw [← mul_sum,sum_comm,mul_comm (100:ℝ)]
  by_cases he : Active w e
  · apply mul_le_mul_of_nonneg_left _ (gamma_nonneg ..)
    have ht : ∀ c ∈ black w e, (∑ g ∈ proposals I,
        if c ∈ ordinary w g then gamma w g else 0) ≤ 25 := by
      intro c _
      rw [← sum_filter]
      exact ordinary_mass (hG _ hw) _ c
    refine (sum_le_sum ht).trans ?_
    rw [sum_const,black_card (hG _ hw) he]
    norm_num
  rw [gamma_inactive he,zero_mul,zero_mul]

theorem sibling_image_total (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w) (u : Row → ℝ) :
    (∑ e ∈ proposals I, ∑ g ∈ proposals I, ∑ w ∈ C,
      siblingWeight w e g * (Q u (turn w g) e)^2) ≤ 100 * ∑ w ∈ C, E I u w := by
  calc
    _ = ∑ e ∈ proposals I, ∑ g ∈ proposals I, ∑ w ∈ C,
        siblingWeight (turn w g) e g * (Q u w e)^2 := by
      refine sum_congr rfl fun e _ => sum_congr rfl fun g hg => ?_
      simpa only [turn_turn] using
        (sum_turn hC hg (fun w => siblingWeight w e g * (Q u (turn w g) e)^2)).symm
    _ ≤ _ := by
      rw [sum3,mul_sum]
      refine sum_le_sum fun w hw => ?_
      rw [E,mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sibling_image_sum hC hG hw e) (sq_nonneg _)

theorem Z_le_K (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w) (u : Row → ℝ) :
    (∑ w ∈ C, Z I u w) ≤ 200 * (∑ w ∈ C, E I u w) + 2 * K C I u := by
  unfold Z
  rw [← sum3]
  refine (sum_le_sum (fun e _ => sum_le_sum (fun g _ =>
    sum_le_sum (fun w hw => sibling_point (hG _ hw) u e g)))).trans ?_
  simp only [sum_add_distrib,← mul_sum,K]
  linarith only [sibling_image_total hC hG u]

/-- The uniform estimate on the sum of mixed difference squares. -/
theorem K_bound (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w) (u : Row → ℝ) :
    K C I u ≤ 4500 * D C I u := by
  have he : 0 ≤ ∑ w ∈ C, E I u w := sum_nonneg fun _ _ => E_nonneg ..
  have hh : 0 ≤ ∑ w ∈ C, (H I u w)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold D
  linarith only [K_le_Z hC hG u,Z_le_K hC hG u,he,hh]

end
end Noodle.Weight
