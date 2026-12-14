import Noodle.PolarFrozen

/-! The finite two-order estimate for every persistent family of disjoint switches. -/
namespace Noodle
open Finset Polar
open scoped Classical
noncomputable section

theorem polar_bound_explicit (I : Finset ℤ) (C : Finset Row) (b : ℤ)
    (S : Row → Finset Proposal) (Frozen : Proposal → Prop) (f : Row → ℝ) (ok : Row → Prop)
    (hC : ClosedCube C I) (hS : SwitchFamily C I b S)
    (hf : ∀ w, |f w| ≤ 1) (hs : ∀ w ∈ C, ok w → f w = -1 ∨ f w = 1)
    (ha : ∀ w ∈ C, ∀ z ∈ C, ok w → ok z → Upward S Frozen w z → f w = f z) :
    ∃ h : Row → ℝ, (∀ w ∈ C, ∀ e ∈ S w, h (exch w e.1 e.2) = h w) ∧
      (∑ w ∈ C, (f w - h w)^2) ≤ 16 * ((∑ w ∈ C, if ok w then 0 else (1:ℝ)) +
        ∑ w ∈ C, ∑ e ∈ S w, if Frozen e then (f w - f (exch w e.1 e.2))^2 else 0) :=
  Valid.full ⟨hC,hS⟩ ⟨hf,hs,ha⟩

theorem polar_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (I : Finset ℤ) (C : Finset Row) (b : ℤ)
      (S : Row → Finset Proposal) (Frozen : Proposal → Prop) (f : Row → ℝ) (ok : Row → Prop),
      ClosedCube C I → SwitchFamily C I b S → (∀ w, |f w| ≤ 1) →
      (∀ w ∈ C, ok w → f w = -1 ∨ f w = 1) →
      (∀ w ∈ C, ∀ z ∈ C, ok w → ok z → Upward S Frozen w z → f w = f z) →
      ∃ h : Row → ℝ, (∀ w ∈ C, ∀ e ∈ S w, h (exch w e.1 e.2) = h w) ∧
        (∑ w ∈ C, (f w - h w)^2) ≤ K * ((∑ w ∈ C, if ok w then 0 else (1:ℝ)) +
          ∑ w ∈ C, ∑ e ∈ S w, if Frozen e then (f w - f (exch w e.1 e.2))^2 else 0) :=
  ⟨16,by norm_num,polar_bound_explicit⟩

end
end Noodle
