import Noodle.DeleteRun

/-!
Summing the charges uses distinct label positions and each of the two
families of neighboring pairs separately.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {C : Finset Row} {I : Finset ℤ} {u : Row → ℝ} {a n : ℤ} {r : ℕ}

theorem sib_total (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    (∑ i ∈ I, sibAt C I u i) = sibEnergy C I u := by
  unfold sibAt sibWord sibEnergy
  rw [sum_comm]

theorem adj_total (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    (∑ i ∈ I with i+1 ∈ I, adjAt C u i) = adjEnergy C I u := by
  unfold adjAt adjEnergy
  rw [sum_filter,sum_comm (s:=C)]
  simp only [sum_ite_irrel,sum_const_zero]

theorem sum_distinct_le (f : ℤ → ℝ) (hn : ∀ i, 0 ≤ f i) (g : ℕ → ℤ)
    (inj : Function.Injective g) (sub : ∀ j < r, g j ∈ I) :
    (∑ j ∈ range r, f (g j)) ≤ ∑ i ∈ I, f i := by
  rw [← sum_image inj.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hn i)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact sub j (mem_range.mp hj)

theorem sum_price (C : Finset Row) (u : Row → ℝ) (hl : a ≤ -(r : ℤ)) (hr : (r : ℤ) ≤ n) :
    (∑ j ∈ range r, price C a n u (label (-(r : ℤ)) j)) ≤
      16 * (sibEnergy C (Icc a n) u + 2 * adjEnergy C (Icc a n) u) +
        4 * (r : ℝ) * ∑ w ∈ C, miss (RightTrip w r n (2*(r : ℤ)+2)) := by
  let G := label (-(r : ℤ))
  have g : Function.Injective G := by
    intro i j e
    unfold G label node at e
    omega
  have g' : Function.Injective (fun j => G j - 1) := by
    intro i j e
    exact g (by change G i - 1 = G j - 1 at e; omega)
  have hlo : ∀ j < r, a ≤ G j - 1 := by
    intro j hj
    unfold G label node
    omega
  have hhi : ∀ j < r, G j + 1 ≤ n := by
    intro j hj
    unfold G label node
    omega
  have hs : (∑ j ∈ range r, sibAt C (Icc a n) u (G j)) ≤ sibEnergy C (Icc a n) u := by
    rw [← sib_total]
    apply sum_distinct_le _ (sibAt_nonneg C (Icc a n) u) G g
    intro j hj
    have := hlo j hj
    have := hhi j hj
    exact mem_Icc.mpr (by omega)
  have ha : (∑ j ∈ range r, adjAt C u (G j-1)) ≤ adjEnergy C (Icc a n) u := by
    rw [← adj_total]
    apply sum_distinct_le _ (adjAt_nonneg C u) _ g'
    intro j hj
    have := hlo j hj
    have := hhi j hj
    simp only [mem_filter,mem_Icc]
    omega
  have hb : (∑ j ∈ range r, adjAt C u (G j)) ≤ adjEnergy C (Icc a n) u := by
    rw [← adj_total]
    apply sum_distinct_le _ (adjAt_nonneg C u) _ g
    intro j hj
    have := hlo j hj
    have := hhi j hj
    simp only [mem_filter,mem_Icc]
    omega
  have hi : (∑ j ∈ range r, ∑ w ∈ C, miss (RightTrip w (G j+1) n 2)) ≤
      (r : ℝ) * ∑ w ∈ C, miss (RightTrip w r n (2*(r : ℤ)+2)) := by
    rw [← nsmul_eq_mul,← card_range r,← sum_const,card_range]
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply sum_le_sum
    intro w _
    apply miss_mono
    intro trip
    unfold G label node
    exact trip.transfer (by omega) (by omega)
  unfold price
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib]
  dsimp only [G] at hs ha hb hi
  linarith only [hs,ha,hb,hi]

end
end Noodle.Deletion
