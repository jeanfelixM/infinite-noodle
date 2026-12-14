import Noodle.Delete
import Noodle.Forest
import Noodle.Weight

/-! The finite deterministic comparison from refresh to translation.

An adjacent exchange has zero cost when the signs agree. For unequal
signs one of the two words has the adjacent peak, a childless chord.
This bounds the last term of the deletion estimate by twice the arc
energy. We then combine deletion, sibling routing and smoothing. -/
namespace Noodle
open Finset
noncomputable section

open scoped Classical in
private def arcTerm (u : Row → ℝ) (i j : ℤ) (w : Row) : ℝ :=
  if Chord w i j then (2/3 : ℝ)^nKids w i j * (u w - u (exch w i j))^2 else 0

private theorem arcTerm_nonneg (u : Row → ℝ) (i j : ℤ) (w : Row) :
    0 ≤ arcTerm u i j w := by
  unfold arcTerm
  split
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)
  · exact le_rfl

private theorem arcTerm_adj {i : ℤ} {w : Row} (u : Row → ℝ)
    (hi : w i = true) (hj : w (i+1) = false) :
    arcTerm u i (i+1) w = (u w - u (exch w i (i+1)))^2 := by
  have hc : Chord w i (i+1) := ⟨hi,hj,Dyck.refl ..⟩
  simp [arcTerm,hc,nKids_eq]

private theorem adjacent_point (u : Row → ℝ) (i : ℤ) (w : Row) :
    (u w - u (exch w i (i+1)))^2 ≤
      arcTerm u i (i+1) w + arcTerm u i (i+1) (exch w i (i+1)) := by
  by_cases he : w i = w (i+1)
  · rw [exch_of_eq he,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (arcTerm_nonneg ..) (arcTerm_nonneg ..)
  cases hi : w i with
  | true =>
    have hj : w (i+1) = false := by cases h : w (i+1) <;> simp_all
    rw [arcTerm_adj u hi hj]
    exact le_add_of_nonneg_right (arcTerm_nonneg ..)
  | false =>
    have hj : w (i+1) = true := by cases h : w (i+1) <;> simp_all
    have hl := (exch_left w i (i+1)).trans hj
    have hr := (exch_right w i (i+1)).trans hi
    rw [arcTerm_adj u hl hr,exch_exch,sub_sq_comm]
    exact le_add_of_nonneg_left (arcTerm_nonneg ..)

theorem adjacent_comparison {C : Finset Row} {I : Finset ℤ}
    (hc : ClosedCube C I) (u : Row → ℝ) :
    adjEnergy C I u ≤ 2 * arcEnergy C I (2/3) u := by
  change adjEnergy C I u ≤ 2 * ∑ w ∈ C, ∑ i ∈ I, ∑ j ∈ I, arcTerm u i j w
  rw [adjEnergy,sum_comm,sum_comm (s := C),mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hj : i+1 ∈ I
  · simp only [if_pos hj]
    have h := sum_le_sum (s := C) (fun w _ => adjacent_point u i w)
    rw [sum_add_distrib,hc.sum_exch hi hj (arcTerm u i (i+1)),← two_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun w _ => single_le_sum (f := fun j => arcTerm u i j w)
      (fun _ _ => arcTerm_nonneg ..) hj
  · simp only [if_neg hj,sum_const_zero]
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => arcTerm_nonneg ..)

private theorem comparison_middle {C : Finset Row} {I : Finset ℤ} {f g u : Row → ℝ}
    {B δ : ℝ} (hb : 0 ≤ B)
    (hs : sibEnergy C I u ≤ B * arcEnergy C I (2/3) u)
    (ha : adjEnergy C I u ≤ 2 * arcEnergy C I (2/3) u)
    (hw : (∑ w ∈ C, (f w - u w)^2) + arcEnergy C I (2/3) u ≤ 129600000 * δ) :
    (∑ w ∈ C, (g w - u w)^2) + sibEnergy C I u + adjEnergy C I u ≤
      ((B + 2) * 129600000) * (δ + (∑ w ∈ C, (g w - f w)^2)) := by
  have ht := sum_le_sum (s := C) (fun w _ => Forest.sq_triangle (g w) (f w) (u w))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hf : 0 ≤ ∑ w ∈ C, (f w-u w)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ w ∈ C, (g w-f w)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ B + 2 by linarith)
  have h2 := mul_nonneg hb hf
  have h3 := mul_nonneg (show 0 ≤ (B+2)*129600000-2 by linarith) hg
  linarith only [ht,hs,ha,h1,h2,h3]

theorem total_comparison : ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ C : Finset Row, ClosedCube C (Icc (-(n:ℤ)) n) →
      (∀ w ∈ C, GoodRow w) → ∀ (f g : Row → ℝ) (δ : ℝ),
      (∀ w, |f w| ≤ 1) → (∀ w, |g w| ≤ 1) →
      (∀ w z : Row, (∀ i ∈ Icc (-(m:ℤ)) m, w i = z i) → g w = g z) →
      RefreshBound C (Icc (-(n:ℤ)) n) f δ →
      (∑ w ∈ C, (g w - g (fun i => w (i+1)))^2) ≤
        K * (δ + (∑ w ∈ C, (g w - f w)^2)) + ε * C.card := by
  obtain ⟨D,hd,hs⟩ := shift_comparison
  obtain ⟨B,hb,hbnd⟩ := sibling_comparison
  refine ⟨D * ((B+2) * 129600000),by positivity,?_⟩
  intro m ε hε
  obtain ⟨N,hN⟩ := hs m ε hε
  refine ⟨N,?_⟩
  intro n hn C hc hG f g δ hf hg hloc hr
  obtain ⟨u,hu,hw⟩ := weight_bound_explicit _ _ _ _ hc hG hf hr
  have hm := comparison_middle (g := g) hb (hbnd C _ _ u hc) (adjacent_comparison hc u) hw
  apply (hN n hn C hc g u hg hu hloc).trans
  rw [mul_assoc D]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm hd.le) _

end
end Noodle

