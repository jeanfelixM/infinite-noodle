import Noodle.DeleteCompare
import Noodle.DeleteWalk

/-!
Comparison between unit translation and the sibling and adjacent energies.

The inner deletion radius depends only on the cylinder and the requested
accuracy. The outer cube is then chosen large enough to close the marked
words, up to a uniformly small exceptional count.
-/
namespace Noodle
open Finset Deletion
noncomputable section

theorem shift_comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ C : Finset Row, ClosedCube C (Icc (-(n : ℤ)) n) →
    ∀ f u : Row → ℝ, (∀ w, |f w| ≤ 1) → (∀ w, |u w| ≤ 1) →
    (∀ w z : Row, (∀ i ∈ Icc (-(m : ℤ)) m, w i = z i) → f w = f z) →
    (∑ w ∈ C, (f w - f (fun i => w (i + 1)))^2) ≤
      K * ((∑ w ∈ C, (f w - u w)^2) + sibEnergy C (Icc (-(n : ℤ)) n) u +
        adjEnergy C (Icc (-(n : ℤ)) n) u) + ε * C.card := by
  refine ⟨192,by norm_num,?_⟩
  intro m ε he
  have he' : 0 < ε/144 := div_pos he (by norm_num)
  obtain ⟨L,hL⟩ := left_trip_bound (2*(m : ℤ)) (by omega) _ he'
  obtain ⟨R,hR⟩ := right_trip_bound (2*(m : ℤ)) (by omega) _ he'
  let r := m + L + R + 1
  have hm : m < r := by unfold r; omega
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < 48 * (r : ℝ) := mul_pos (by norm_num) hr
  let δ := ε / (48 * (r : ℝ))
  have hd : 0 < δ := div_pos he hc
  obtain ⟨O,hO⟩ := right_trip_bound (2*(r : ℤ)+2) (by omega) _ hd
  refine ⟨r+O,?_⟩
  intro n hn C hC f u hf hu win
  have hl := hL (s:=-(m : ℤ)) (L:=-(r : ℤ)) hC (by unfold r; omega) (by
    intro i hi
    simp only [mem_Ico,mem_Icc] at hi ⊢
    unfold r at hn
    omega)
  have hi := hR (s:=(m : ℤ)+1) (R:=r) hC (by unfold r; omega) (by
    intro i hi
    simp only [mem_Ico,mem_Icc] at hi ⊢
    unfold r at hn
    omega)
  have ho := hO (s:=r) (R:=n) hC (by omega) (by
    intro i hi
    simp only [mem_Ico,mem_Icc] at hi ⊢
    omega)
  have out := mul_le_mul_of_nonneg_left ho (show 0 ≤ 24 * (r : ℝ) from
    mul_nonneg (by norm_num) hr.le)
  have hh : δ * (48 * (r : ℝ)) = ε := div_mul_cancel₀ _ hc.ne'
  have eq := congrArg (fun x : ℝ => x * C.card) hh
  have comp := finite_comparison hC hf hu win hm (show r ≤ n by omega)
  linarith only [comp,hl,hi,out,eq]

end
end Noodle
