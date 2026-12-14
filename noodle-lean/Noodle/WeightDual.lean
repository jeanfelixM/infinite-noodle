import Noodle.WeightAverage

/-! Testing the refresh estimate against the selected sums. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e : Proposal} {C : Finset Row} {I J : Finset ℤ}
variable {χ : Color} {b : ℤ} {δ : ℝ} {f h : Row → ℝ}

theorem M_mean (hw : GoodRow w) (I : Finset ℤ) (u : Row → ℝ)
    (hJ : ∀ e ∈ proposals I, red w e ∪ black w e ⊆ J) :
    (∑ p ∈ palette J, M I (color p) 0 u w) + (∑ p ∈ palette J, M I (color p) 1 u w) =
      N J * H I u w := by
  unfold M H
  rw [sum_comm,sum_comm (s:=palette J) (t:=proposals I),← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_mul,← sum_mul,← add_mul,flag_both hw (hJ e he),mul_assoc]

theorem M_pairing (hG : ∀ w ∈ C, GoodRow w) (hJ : sites C I ⊆ J) (u f : Row → ℝ) :
    (∑ p ∈ palette J, ∑ w ∈ C, f w * M I (color p) 0 u w) +
    (∑ p ∈ palette J, ∑ w ∈ C, f w * M I (color p) 1 u w) =
      N J * ∑ w ∈ C, f w * H I u w := by
  rw [sum_comm,sum_comm (s:=palette J) (t:=C),← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← mul_sum,← mul_sum,← mul_add,M_mean (hG w hw) I u (fun _ he => (sites_cover hw he).trans hJ)]
  ring

theorem flag_anti (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hh : ∀ w ∈ C, ∀ e ∈ selected I χ b w, h (turn w e) = h w)
    (he : e ∈ proposals I) (u : Row → ℝ) :
    (∑ w ∈ C, h w * (flag χ b w e * Q u w e)) = 0 := by
  let F : Row → ℝ := fun w => h w * (flag χ b w e * Q u w e)
  have ht : ∀ w ∈ C, F (turn w e) = -F w := by
    intro w hw
    dsimp only [F]
    by_cases hm : Marked χ b w e
    · have hh' := hh w hw e (mem_filter.mpr ⟨he,hm⟩)
      simp [flag,hm,hm.own (hG _ hw),hh']
    have hm' : ¬ Marked χ b (turn w e) e := fun h' => hm (by
      simpa only [turn_turn] using h'.own (hG _ (turn_mem hC hw he)))
    simp [flag,hm,hm']
  have hs := sum_turn hC he F
  rw [sum_congr rfl ht,sum_neg_distrib] at hs
  change (∑ w ∈ C, F w) = 0
  linarith only [hs]

theorem M_orthogonal (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hh : ∀ w ∈ C, ∀ e ∈ selected I χ b w, h (turn w e) = h w) (u : Row → ℝ) :
    (∑ w ∈ C, h w * M I χ b u w) = 0 := by
  simp only [M,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun _ he => flag_anti hC hG hh he u

theorem M_test (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hr : RefreshBound C I f δ) (χ : Color) (b : ℤ) (u : Row → ℝ) (t : ℝ) :
    2*t * (∑ w ∈ C, f w * M I χ b u w) ≤ t^2 * δ + ∑ w ∈ C, (M I χ b u w)^2 := by
  obtain ⟨h,hh,hvar⟩ := hr b (selected I χ b) (selected_family hC hG χ b)
  have hzero := M_orthogonal hC hG (h:=h) (χ:=χ) (b:=b) hh u
  have hp : ∀ w ∈ C, 2*t * (f w * M I χ b u w) ≤
      t^2 * (f w - h w)^2 + (M I χ b u w)^2 + 2*t * (h w * M I χ b u w) := by
    intro w _
    linarith only [sq_nonneg (t*(f w - h w) - M I χ b u w)]
  have hs := sum_le_sum hp
  simp only [sum_add_distrib,← mul_sum,hzero,mul_zero,add_zero] at hs
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) _)

theorem M_test_all (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hJ : sites C I ⊆ J) (hr : RefreshBound C I f δ) (b : ℤ) (u : Row → ℝ) (t : ℝ) :
    2*t * (∑ p ∈ palette J, ∑ w ∈ C, f w * M I (color p) b u w) ≤
      N J * (t^2 * δ) + 100000 * N J * D C I u := by
  have hs := sum_le_sum (s:=palette J) (fun p _ => M_test hC hG hr (color p) b u t)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  exact hs.trans (add_le_add_right (M_square hC hG hJ b u) _)

theorem D_bound (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hr : RefreshBound C I f δ) (u : Row → ℝ)
    (heq : (∑ w ∈ C, f w * H I u w) = D C I u) :
    D C I u ≤ 400000 * δ := by
  let J := sites C I
  have hJ : sites C I ⊆ J := Subset.rfl
  have hs := add_le_add (M_test_all hC hG hJ hr 0 u 200000)
    (M_test_all hC hG hJ hr 1 u 200000)
  rw [← mul_add,M_pairing hG hJ u f,heq] at hs
  apply le_of_mul_le_mul_left _ (N_pos J)
  linarith only [hs]

end
end Noodle.Weight
