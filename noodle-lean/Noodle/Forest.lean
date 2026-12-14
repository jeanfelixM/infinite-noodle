import Noodle.ForestTail

/-! Sibling-to-chord comparison on a finite uniform cube.

The constants are independent of the window, the exterior signs and
the number of assignments. See also `ForestWeights` for the binary
quadratic estimate and `ForestRecursive` for the recursive absorption.
-/
namespace Noodle
open Finset
noncomputable section

namespace Forest

variable {C : Finset Row} {L R : ℤ}

theorem parent_variance (hC : ClosedCube C (Icc L R)) (u : Row → ℝ)
    (k : ℕ) {o : Root} (ho : Valid C (Icc L R) o) :
    (k:ℝ) * o.variance u ≤ (k:ℝ) * (4 * headCost k u o) +
      30 * ∑ a ∈ o.sites, toll (Icc L R) (mesh L R) u (o.edge a) := by
  let f (a : ℤ) := toll (Icc L R) (mesh L R) u (o.edge a)
  have hf : ∀ a, 0 ≤ f a := fun a => toll_nonneg _ (mesh_pos L R) _ _
  rcases le_total o.sites.card (2*k) with hk|hk
  · have hh : o.variance u ≤ 4 * headCost k u o := by
      linarith only [small_variance hk u, headCost_nonneg k u o]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hf _)))
  have hb (a : ℤ) (ha : a ∈ first k o.sites) :
      o.variance u ≤ 4 * headCost k u o + 30 * f a :=
    edge_variance hC u (ho.linked (mem_filter.mp ha).1) hk ha
  have hs := sum_le_sum hb
  have hc : (first k o.sites).card = k := first_card (by omega)
  rw [sum_const,sum_add_distrib,sum_const,hc,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at hs
  have ht : ∑ a ∈ first k o.sites, f a ≤ ∑ a ∈ o.sites, f a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hf _)
  exact hs.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (by norm_num)) _)

theorem comparison_step (hC : ClosedCube C (Icc L R)) (u : Row → ℝ) (k : ℕ) :
    (k:ℝ) * sibEnergy C (Icc L R) u ≤
      (k:ℝ) * (4 * ((p^(2*k))⁻¹ * arcEnergy C (Icc L R) (2/3) u)) +
      30 * (265 * sibEnergy C (Icc L R) u +
        7926 * arcEnergy C (Icc L R) (2/3) u) := by
  have hs := sum_le_sum (s := parents C (Icc L R)) (fun _ ho =>
    parent_variance hC u k (mem_parents.mp ho))
  rw [← mul_sum,sum_variance,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_edges] at hs
  have hh := (le_inv_mul_iff₀ (pow_pos p_pos (2*k))).mpr (head_bound hC u k)
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_left (sum_toll hC u) (by norm_num)))

/-- Taking k = 7951 leaves one copy of the original variance after the
term from final images, 30 × 265, is moved to the left. -/
theorem comparison_constant (k : ℕ) (hk : k = 7951) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : Finset Row) (a b : ℤ) (u : Row → ℝ),
      ClosedCube C (Icc a b) →
      sibEnergy C (Icc a b) u ≤ B * arcEnergy C (Icc a b) (2/3) u := by
  refine ⟨(k:ℝ) * (4 * (p^(2*k))⁻¹) + 30*7926,?_,?_⟩
  · have hp := p_pos
    positivity
  intro C a b u hC
  have hk' : (k : ℝ) = 7951 := by exact_mod_cast hk
  have hs := comparison_step hC u k
  rw [hk'] at hs ⊢
  linarith only [hs]

end Forest

theorem sibling_comparison : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (C : Finset Row) (a b : ℤ) (u : Row → ℝ),
      ClosedCube C (Icc a b) →
      sibEnergy C (Icc a b) u ≤ K * arcEnergy C (Icc a b) (2/3) u :=
  Forest.comparison_constant 7951 rfl

end
end Noodle

