import Noodle.WeightDual
import Noodle.WeightResolvent

/-!
Uniform smoothing from simultaneous refresh to the sum of all individual arc energies.
All color and sign sums are finite. The constant is independent of the cube, the
number of exchange proposals and their ranks.
-/
namespace Noodle
open Finset Weight
noncomputable section

theorem weight_bound_explicit (I : Finset ℤ) (C : Finset Row) (f : Row → ℝ) (δ : ℝ)
    (hC : ClosedCube C I) (hG : ∀ w ∈ C, GoodRow w)
    (hf : ∀ w, |f w| ≤ 1) (hr : RefreshBound C I f δ) :
    ∃ u : Row → ℝ, (∀ w, |u w| ≤ 1) ∧
      (∑ w ∈ C, (f w - u w)^2) + arcEnergy C I (2/3) u ≤ 129600000 * δ := by
  obtain ⟨u,hb,hu⟩ := resolvent hC f hf
  refine ⟨u,hb,?_⟩
  have hd := D_bound hC hG hr u (resolvent_pairing hC hu)
  linarith only [resolvent_arc hu,hd]

theorem weight_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (I : Finset ℤ) (C : Finset Row) (f : Row → ℝ) (δ : ℝ),
      ClosedCube C I → (∀ w ∈ C, GoodRow w) → (∀ w, |f w| ≤ 1) → RefreshBound C I f δ →
      ∃ u : Row → ℝ, (∀ w, |u w| ≤ 1) ∧
        (∑ w ∈ C, (f w - u w)^2) + arcEnergy C I (2/3) u ≤ K * δ :=
  ⟨129600000,by norm_num,weight_bound_explicit⟩

end
end Noodle
