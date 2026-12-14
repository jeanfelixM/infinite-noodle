import Noodle.PolarCore

/-! Positive association for a finite sequence of unfrozen exchanges.
The proof conditions on a single bit at each step. -/
namespace Noodle.Polar
open Finset Weight
open scoped Classical
noncomputable section

def Increasing (C : Finset Row) (S : Row → Finset Proposal)
    (Frozen : Proposal → Prop) (u : Row → ℝ) : Prop :=
  ∀ w ∈ C, ∀ e ∈ S w, ¬ Frozen e → w e.1 = false → u w ≤ u (toggle S e w)

variable {C : Finset Row} {I : Finset ℤ} {b : ℤ} {S : Row → Finset Proposal}
  {Frozen : Proposal → Prop} {w : Row} {e : Proposal} {u v : Row → ℝ}

theorem Valid.step_increasing (h : Valid C I b S) (g : Proposal)
    (hu : Increasing C S Frozen u) : Increasing C S Frozen (step S g u) := by
  intro w hw e he hf hs
  by_cases heq : e = g
  · subst g
    exact (h.step_fixed e u w hw).symm.le
  have he' : e ∈ S (toggle S g w) := by rwa [h.stable g hw]
  have hs' := (h.other_sign hw he heq).trans hs
  rw [step,step,h.comm e g hw]
  exact div_le_div_of_nonneg_right
    (add_le_add (hu _ hw _ he hf hs) (hu _ (h.mem g hw) _ he' hf hs')) (by norm_num)

theorem Valid.avg_increasing (h : Valid C I b S) (L : List Proposal)
    (hu : Increasing C S Frozen u) : Increasing C S Frozen (avg S L u) := by
  induction L with
  | nil => exact hu
  | cons g L ih => exact h.step_increasing g ih

theorem Valid.covariance (h : Valid C I b S) (hw : w ∈ C) (hf : ¬ Frozen e)
    (hu : Increasing C S Frozen u) (hv : Increasing C S Frozen v) :
    0 ≤ (u w - u (toggle S e w)) * (v w - v (toggle S e w)) := by
  by_cases he : e ∈ S w
  · cases hs : w e.1 with
    | false =>
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu w hw e he hf hs))
        (sub_nonpos.mpr (hv w hw e he hf hs))
    | true =>
      have he' : e ∈ S (toggle S e w) := by rwa [h.stable e hw]
      have hs' : toggle S e w e.1 = false := by
        rw [toggle_on he,turn_left]
        exact ((h.active hw he).chord hs).2.1
      have ha := hu _ (h.mem e hw) e he' hf hs'
      have hb := hv _ (h.mem e hw) e he' hf hs'
      rw [h.twice e hw] at ha hb
      exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rw [toggle_off he,sub_self,zero_mul]

theorem Valid.harris (h : Valid C I b S) (L : List Proposal) (hL : ∀ e ∈ L, ¬ Frozen e)
    (hu : Increasing C S Frozen u) (hv : Increasing C S Frozen v) :
    ∀ w ∈ C, avg S L u w * avg S L v w ≤ avg S L (fun x => u x * v x) w := by
  induction L with
  | nil => intro _ _; exact le_rfl
  | cons e L ih =>
    intro w hw
    have ih' := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))
    have hc := h.covariance hw (hL e (by simp))
      (h.avg_increasing L hu) (h.avg_increasing L hv)
    rw [avg,avg,avg,step,step,step]
    linarith only [hc,ih' _ hw,ih' _ (h.mem e hw)]

theorem Valid.avg_unit (h : Valid C I b S) (L : List Proposal)
    (hu : ∀ w ∈ C, 0 ≤ u w ∧ u w ≤ 1) (hw : w ∈ C) :
    0 ≤ avg S L u w ∧ avg S L u w ≤ 1 := by
  constructor
  · rw [← avg_const S L 0 w]
    exact h.avg_mono L (fun w hw => (hu w hw).1) w hw
  · rw [← avg_const S L 1 w]
    exact h.avg_mono L (fun w hw => (hu w hw).2) w hw

theorem small_min {x y d : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hd : 0 ≤ d) (hs : 1 ≤ x + y + d) (hp : x * y ≤ d) : min x y ≤ 3*d := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left hs hx.1,mul_le_mul_of_nonneg_left h hx.1,
      mul_le_mul_of_nonneg_right hx.2 hd,hp]
  · rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_left hs hy.1,mul_le_mul_of_nonneg_left h hy.1,
      mul_le_mul_of_nonneg_right hy.2 hd,hp]

/-- The smaller mean of two increasing indicators is controlled by the
probability of an exceptional set containing their overlap and uncovered part. -/
theorem Valid.min_bound (h : Valid C I b S) (L : List Proposal) (hL : ∀ e ∈ L, ¬ Frozen e)
    (hu : Increasing C S Frozen u) (hv : Increasing C S Frozen v)
    (hu' : ∀ w ∈ C, 0 ≤ u w ∧ u w ≤ 1) (hv' : ∀ w ∈ C, 0 ≤ v w ∧ v w ≤ 1)
    (d : Row → ℝ) (hd : ∀ w ∈ C, 0 ≤ d w ∧ d w ≤ 1)
    (hs : ∀ w ∈ C, 1 ≤ u w + v w + d w) (hp : ∀ w ∈ C, u w * v w ≤ d w) :
    ∀ w ∈ C, min (avg S L u w) (avg S L v w) ≤ 3 * avg S L d w := by
  intro w hw
  refine small_min (h.avg_unit L hu' hw) (h.avg_unit L hv' hw)
    (h.avg_unit L hd hw).1 ?_ ?_
  · have hm := h.avg_mono (u:=fun _ => 1) (v:=fun w => u w + v w + d w) L hs w hw
    rwa [avg_const,avg_add,avg_add] at hm
  · exact (h.harris L hL hu hv w hw).trans (h.avg_mono L hp w hw)

end
end Noodle.Polar
