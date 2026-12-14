import Noodle.DeleteTurn

/-!
Comparison estimates for one single deletion and for one maximal batch.
The same nonnegative upper bound is used for both types of steps.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A I : Finset ℤ} {C : Finset Row} {U : Row → Finset ℤ}
  {w z : Row} {u : Row → ℝ} {a n h R : ℤ}

def price (C : Finset Row) (a n : ℤ) (u : Row → ℝ) (h : ℤ) : ℝ :=
  16 * (sibAt C (Icc a n) u h + adjAt C u (h-1) + adjAt C u h) +
    4 * ∑ w ∈ C, miss (RightTrip w (h+1) n 2)

theorem stable_const (sub : A ⊆ I) : Stable I (fun _ => A) :=
  ⟨fun _ => sub,fun _ _ _ => rfl⟩

theorem single_input (g : Next A (h-1) h) (e : Next A h (h+1))
    (f : cycle A z = cycle (cut A h (h+1)) w) : z = exch w h (h+1) := by
  funext x
  by_cases hx : x = h
  · subst x
    rw [exch_left,← g.cycle z,f,(cut_jump g e.right e.lt.le).cycle]
  by_cases hy : x = h+1
  · subst x
    rw [exch_right,← e.cycle z,f,cut_deleted le_rfl e.lt]
  rw [exch_of_ne _ hx hy]
  exact cut_input_eq e.right (.inr (by omega)) f

theorem single_output (g : Next A (h-1) h) (e : Next A h (h+1)) (w : Row) :
    cycle (cut A h (h+1)) w = exch (cycle A w) (h-1) h := by
  funext x
  by_cases hx : x = h-1
  · subst x
    rw [exch_left,e.cycle,(cut_jump g e.right e.lt.le).cycle]
  by_cases hy : x = h
  · subst x
    rw [exch_right,cut_deleted le_rfl e.lt,g.cycle]
  rw [exch_of_ne _ hx hy]
  exact (cut_output_eq g (.inr (by omega)) w).symm

def avg (u : Row → ℝ) (i j : ℤ) (w : Row) : ℝ := (u w + u (exch w i j))/2

theorem avg_symm (u : Row → ℝ) (i j : ℤ) (w : Row) :
    avg u i j (exch w i j) = avg u i j w := by
  rw [avg,exch_exch,avg,add_comm]

theorem avg_error (C : Finset Row) (u : Row → ℝ) (i : ℤ) :
    (∑ w ∈ C, (u w - avg u i (i+1) w)^2) ≤ adjAt C u i := by
  apply sum_le_sum
  intro w _
  unfold avg
  linarith only [sq_nonneg (u w - u (exch w i (i+1)))]

theorem single_energy (hC : ClosedCube C (Icc a n)) (sub : A ⊆ Icc a n)
    (hm : h-1 ∈ A) (hh : h ∈ A) (hp : h+1 ∈ A) (u : Row → ℝ) :
    energy C (fun _ => A) u ≤ energy C (fun _ => cut A h (h+1)) u + price C a n u h := by
  have g : Next A (h-1) h := Next.consecutive hm hh (by omega)
  have e : Next A h (h+1) := Next.consecutive hh hp rfl
  have sub' : cut A h (h+1) ⊆ Icc a n := Subset.trans (cut_sub ..) sub
  have f : ∀ w z, cycle A z = cycle (cut A h (h+1)) w → avg u h (h+1) z = avg u h (h+1) w := by
    intro w z hz
    rw [single_input g e hz,avg_symm]
  have k : ∀ w, avg u (h-1) h (cycle A w) = avg u (h-1) h (cycle (cut A h (h+1)) w) := by
    intro w
    rw [single_output g e w,avg_symm]
  have tr := transition hC (stable_const sub) (stable_const sub') u
    (avg u h (h+1)) (avg u (h-1) h) f k
  have hm' := avg_error C u (h-1)
  rw [sub_add_cancel] at hm'
  have he := sum_nonneg (s:=C) (fun w _ => miss_nonneg (RightTrip w (h+1) n 2))
  unfold price
  linarith only [tr,hm',avg_error C u h,he,sibAt_nonneg C (Icc a n) u h,
    adjAt_nonneg C u h,adjAt_nonneg C u (h-1)]

theorem Stable.merged (aU : Stable I U) (e : ∀ w, Next (U w) (h-1) (h+1))
    (hR : h+1 ≤ R) : Stable I (Deletion.batch U h R) :=
  aU.batch (fun w => (e w).inactive (by omega) (by omega)) (fun w => (e w).right) hR

theorem batch_energy (hC : ClosedCube C (Icc a n)) (hu : ∀ w, |u w| ≤ 1)
    (aU : Stable (Icc a n) U) (e : ∀ w, Next (U w) (h-1) (h+1)) (hR : h+1 ≤ R) :
    energy C U u ≤ energy C (batch U h R) u + price C a n u h := by
  have aV := aU.merged e hR
  have f : ∀ w z, shift U z = shift (batch U h R) w →
      rep (Icc a n) u h false z = rep (Icc a n) u h false w := by
    intro w z hz
    have old : U z = U w := by
      rw [← aU.after_shift z,hz]
      exact aU.same w _ (fun x hx =>
        (cycle_fixed (show x ∉ batch U h R w from fun g => hx (cut_sub _ _ _ g)) w).symm)
    have hz' : cycle (U w) z = shift (batch U h R) w := by
      rw [← old]
      exact hz
    exact (boundary_round w (e w).right hR).input (e w) (aU.sub w) hz' u
  have k : ∀ w, rep (Icc a n) u h true (shift U w) =
      rep (Icc a n) u h true (shift (batch U h R) w) :=
    fun w => (boundary_round w (e w).right hR).output (e w) (aU.sub w) u
  have tr := transition hC aU aV u (rep (Icc a n) u h false) (rep (Icc a n) u h true) f k
  have hm : h-1 ∈ Icc a n := aU.sub (fun _ => true) (e _).left
  have hp : h+1 ∈ Icc a n := aU.sub (fun _ => true) (e _).right
  have hh : h ∈ Icc a n := by
    simp only [mem_Icc] at hm hp ⊢
    omega
  unfold price
  linarith only [tr,rep_error hC hu hh hm false,rep_error hC hu hh hm true]

end
end Noodle.Deletion
