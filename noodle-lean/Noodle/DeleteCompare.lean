import Noodle.DeleteBudget

/-!
The deterministic comparison on a finite cube. All errors are expressed as
counts of missing one-sided walk excursions.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {C : Finset Row} {I : Finset ℤ} {V : Row → Finset ℤ} {u f : Row → ℝ}
  {m n r : ℕ}

def Window (m : ℕ) (f : Row → ℝ) :=
  ∀ w z : Row, (∀ i ∈ Icc (-(m : ℤ)) m, w i = z i) → f w = f z

theorem initial_energy (C : Finset Row) (d : Window m f) (hn : m < n) :
    (∑ w ∈ C, (f w - f (fun i => w (i+1)))^2) =
      energy C (fun _ => Icc (-(n : ℤ)) n) f := by
  apply sum_congr rfl
  intro w _
  have g : f (fun i => w (i+1)) = f (shift (fun _ => Icc (-(n : ℤ)) n) w) := by
    apply d
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    have e : Next (Icc (-(n : ℤ)) n) i (i+1) :=
      Next.consecutive (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) rfl
    exact (e.cycle w).symm
  rw [g]

theorem terminal_energy (C : Finset Row) (d : Window m f) (hf : ∀ w, |f w| ≤ 1) (hm : m < r)
    (left : ∀ w, -(r : ℤ) ∈ V w) (right : ∀ w, (r : ℤ) ∈ V w)
    (term : ∀ w, Terminal w (V w) (-(r : ℤ)) r) :
    energy C V f ≤
      4 * ((∑ w ∈ C, miss (LeftTrip w (-(m : ℤ)) (-(r : ℤ)) (2*(m : ℤ)))) +
           (∑ w ∈ C, miss (RightTrip w ((m : ℤ)+1) r (2*(m : ℤ))))) := by
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro w _
  have b : (f w - f (shift V w))^2 ≤ 4 := by
    linarith only [(sq_le_one_iff_abs_le_one _).mpr (hf w),
      (sq_le_one_iff_abs_le_one _).mpr (hf (shift V w)),sq_nonneg (f w + f (shift V w))]
  unfold miss
  split
  next tl =>
    split
    next tr =>
      have eq : f w = f (shift V w) := by
        apply d
        intro i hi
        have h := (term w).inactive (left w) (right w) (by omega) (by omega) tl tr hi
        exact (cycle_fixed h w).symm
      simp [eq]
    next => simpa using b
  next =>
    split <;> linarith only [b]

theorem compare_energy (hC : ClosedCube C I) (st : Stable I V) (f u : Row → ℝ) :
    energy C V f ≤ 3 * energy C V u + 6 * ∑ w ∈ C, (f w-u w)^2 := by
  have point : ∀ w ∈ C, (f w - f (shift V w))^2 ≤
      3 * (u w - u (shift V w))^2 + 3 * (f w - u w)^2 +
      3 * (f (shift V w) - u (shift V w))^2 := by
    intro w _
    linarith only [sq_nonneg ((f w-u w)-(u w-u (shift V w))),
      sq_nonneg ((f w-u w)+(f (shift V w)-u (shift V w))),
      sq_nonneg ((u w-u (shift V w))+(f (shift V w)-u (shift V w)))]
  have g := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    st.sum_shift hC (fun w => (f w-u w)^2)] at g
  unfold energy
  linarith only [g]

theorem finite_comparison (hC : ClosedCube C (Icc (-(n : ℤ)) n))
    (hf : ∀ w, |f w| ≤ 1) (hu : ∀ w, |u w| ≤ 1) (d : Window m f)
    (hm : m < r) (hr : r ≤ n) :
    (∑ w ∈ C, (f w - f (fun i => w (i+1)))^2) ≤
      192 * ((∑ w ∈ C, (f w-u w)^2) + sibEnergy C (Icc (-(n : ℤ)) n) u +
        adjEnergy C (Icc (-(n : ℤ)) n) u) +
      36 * ((∑ w ∈ C, miss (LeftTrip w (-(m : ℤ)) (-(r : ℤ)) (2*(m : ℤ)))) +
           (∑ w ∈ C, miss (RightTrip w ((m : ℤ)+1) r (2*(m : ℤ))))) +
      24 * (r : ℝ) * ∑ w ∈ C, miss (RightTrip w r n (2*(r : ℤ)+2)) := by
  have hl : -(n : ℤ) ≤ -(r : ℤ) := by omega
  have hr' : (r : ℤ) ≤ n := by omega
  have e : node (-(r : ℤ)) r = (r : ℤ) := by unfold node; omega
  obtain ⟨V,st,left,right,term,est⟩ := run hC hu hl (e.le.trans hr')
  rw [e] at right term
  have init := compare_energy hC (stable_const Subset.rfl) f u
  have last := compare_energy hC st u f
  have sym : (∑ w ∈ C, (u w-f w)^2) = ∑ w ∈ C, (f w-u w)^2 := by
    apply sum_congr rfl
    intro w _
    ring
  rw [sym] at last
  have prices := sum_price C u hl hr'
  have final := terminal_energy C d hf hm left right term
  have cost : 0 ≤ ∑ w ∈ C, (f w-u w)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have sib : 0 ≤ sibEnergy C (Icc (-(n : ℤ)) n) u := by
    rw [← sib_total]
    exact sum_nonneg (fun _ _ => sibAt_nonneg ..)
  rw [initial_energy C d (hm.trans_le hr)]
  linarith only [init,last,est,prices,final,cost,sib]

end
end Noodle.Deletion
