import Noodle.PolarInterface
import Noodle.WeightBase

/-!
A finite family of switches acts by commuting involutions on the cube.
We average in a list of coordinates, allowing identities off each coordinate's
selection event. This uses counting measure directly on the original cube.
-/
namespace Noodle.Polar
open Finset Weight
open scoped Classical
noncomputable section

structure Valid (C : Finset Row) (I : Finset ℤ) (b : ℤ) (S : Row → Finset Proposal) : Prop where
  closed : ClosedCube C I
  family : SwitchFamily C I b S

def toggle (S : Row → Finset Proposal) (e : Proposal) (w : Row) : Row :=
  if e ∈ S w then turn w e else w

def Fixed (C : Finset Row) (S : Row → Finset Proposal) (e : Proposal) (u : Row → ℝ) : Prop :=
  ∀ w ∈ C, u (toggle S e w) = u w

def step (S : Row → Finset Proposal) (e : Proposal) (u : Row → ℝ) (w : Row) : ℝ :=
  (u w + u (toggle S e w)) / 2

def avg (S : Row → Finset Proposal) : List Proposal → (Row → ℝ) → Row → ℝ
  | [], u => u
  | e :: l, u => step S e (avg S l u)

variable {C : Finset Row} {I : Finset ℤ} {b : ℤ} {S : Row → Finset Proposal}
  {w : Row} {e g : Proposal} {u v : Row → ℝ}

theorem toggle_on (he : e ∈ S w) : toggle S e w = turn w e := if_pos he
theorem toggle_off (he : e ∉ S w) : toggle S e w = w := if_neg he

theorem Valid.active (h : Valid C I b S) (hw : w ∈ C) (he : e ∈ S w) : Active w e :=
  (h.family.1 w hw e he).2.2.2.1

theorem Valid.subset (h : Valid C I b S) (hw : w ∈ C) : S w ⊆ proposals I :=
  fun e he => mem_product.mpr ⟨(h.family.1 w hw e he).1,(h.family.1 w hw e he).2.1⟩

theorem Valid.mem (h : Valid C I b S) (e : Proposal) (hw : w ∈ C) : toggle S e w ∈ C := by
  by_cases he : e ∈ S w
  · rw [toggle_on he]
    exact turn_mem h.closed hw (h.subset hw he)
  rwa [toggle_off he]

theorem Valid.stable (h : Valid C I b S) (e : Proposal) (hw : w ∈ C) :
    S (toggle S e w) = S w := by
  by_cases he : e ∈ S w
  · rw [toggle_on he]
    exact (h.family.1 w hw e he).2.2.2.2
  rw [toggle_off he]

theorem Valid.twice (h : Valid C I b S) (e : Proposal) (hw : w ∈ C) :
    toggle S e (toggle S e w) = w := by
  by_cases he : e ∈ S w
  · have he' : e ∈ S (toggle S e w) := by rwa [h.stable e hw]
    rw [toggle_on he',toggle_on he,turn_turn]
  rw [toggle_off he,toggle_off he]

theorem Valid.comm (h : Valid C I b S) (e g : Proposal) (hw : w ∈ C) :
    toggle S g (toggle S e w) = toggle S e (toggle S g w) := by
  by_cases heq : e = g
  · rw [heq]
  by_cases he : e ∈ S w
  · have he' : e ∈ S (toggle S g w) := by rwa [h.stable g hw]
    by_cases hg : g ∈ S w
    · have hg' : g ∈ S (toggle S e w) := by rwa [h.stable e hw]
      rw [toggle_on hg',toggle_on he',toggle_on he,toggle_on hg]
      exact turn_comm w (h.family.2 w hw e he g hg heq)
    have hg' : g ∉ S (toggle S e w) := by rwa [h.stable e hw]
    rw [toggle_off hg',toggle_off hg]
  have he' : e ∉ S (toggle S g w) := by rwa [h.stable g hw]
  rw [toggle_off he',toggle_off he]

theorem Valid.other_sign (h : Valid C I b S) (hw : w ∈ C) (he : e ∈ S w) (hne : e ≠ g) :
    toggle S g w e.1 = w e.1 := by
  by_cases hg : g ∈ S w
  · have hs := h.family.2 w hw e he g hg hne
    rw [toggle_on hg,turn_ne w hs.1 hs.2.1]
  rw [toggle_off hg]

theorem Valid.sum_toggle (h : Valid C I b S) (e : Proposal) (u : Row → ℝ) :
    (∑ w ∈ C, u (toggle S e w)) = ∑ w ∈ C, u w :=
  sum_nbij' (toggle S e) (toggle S e) (fun _ hw => h.mem e hw) (fun _ hw => h.mem e hw)
    (fun _ hw => h.twice e hw) (fun _ hw => h.twice e hw) (fun _ _ => rfl)

theorem Valid.step_fixed (h : Valid C I b S) (e : Proposal) (u : Row → ℝ) :
    Fixed C S e (step S e u) := by
  intro w hw
  rw [step,step,h.twice e hw,add_comm]

theorem Valid.step_preserves (h : Valid C I b S) (g : Proposal) (hu : Fixed C S e u) :
    Fixed C S e (step S g u) := by
  intro w hw
  rw [step,step,hu w hw,h.comm e g hw,hu _ (h.mem g hw)]

theorem Valid.avg_fixed (h : Valid C I b S) (L : List Proposal)
    (he : e ∈ L ∨ Fixed C S e u) : Fixed C S e (avg S L u) := by
  induction L with
  | nil => exact he.resolve_left (by simp)
  | cons g L ih =>
    rw [avg]
    by_cases hh : e = g
    · subst g
      exact h.step_fixed e _
    exact h.step_preserves g (ih (by simpa only [List.mem_cons,hh,false_or] using he))

theorem Valid.sum_step (h : Valid C I b S) (e : Proposal) (u : Row → ℝ) :
    (∑ w ∈ C, step S e u w) = ∑ w ∈ C, u w := by
  simp only [step,div_eq_mul_inv,← sum_mul,sum_add_distrib,h.sum_toggle e u]
  ring

theorem Valid.sum_avg (h : Valid C I b S) (L : List Proposal) (u : Row → ℝ) :
    (∑ w ∈ C, avg S L u w) = ∑ w ∈ C, u w := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [avg,h.sum_step,ih]

theorem Valid.avg_mono (h : Valid C I b S) (L : List Proposal)
    (huv : ∀ w ∈ C, u w ≤ v w) : ∀ w ∈ C, avg S L u w ≤ avg S L v w := by
  induction L with
  | nil => exact huv
  | cons e L ih =>
    intro w hw
    rw [avg,avg,step,step]
    exact div_le_div_of_nonneg_right (add_le_add (ih _ hw) (ih _ (h.mem e hw))) (by norm_num)

theorem avg_const (S : Row → Finset Proposal) (L : List Proposal) (a : ℝ) (w : Row) :
    avg S L (fun _ => a) w = a := by
  induction L generalizing w with
  | nil => rfl
  | cons e L ih =>
    rw [avg,step,ih,ih]
    ring

theorem avg_add (S : Row → Finset Proposal) (L : List Proposal) (u v : Row → ℝ) (w : Row) :
    avg S L (fun w => u w + v w) w = avg S L u w + avg S L v w := by
  induction L generalizing w with
  | nil => rfl
  | cons e L ih =>
    rw [avg,avg,avg,step,step,step,ih,ih]
    ring

theorem Valid.avg_if (h : Valid C I b S) (L : List Proposal) (P : Row → Prop)
    (hP : ∀ e ∈ L, ∀ w ∈ C, P (toggle S e w) ↔ P w) (u v : Row → ℝ) :
    ∀ w ∈ C, avg S L (fun w => if P w then u w else v w) w =
      if P w then avg S L u w else avg S L v w := by
  induction L with
  | nil => intro _ _; rfl
  | cons e L ih =>
    intro w hw
    have ih' := ih (fun g hg => hP g (List.mem_cons_of_mem _ hg))
    rw [avg,avg,avg,step,step,step,ih' _ hw,ih' _ (h.mem e hw),
      if_congr (hP e (by simp) w hw) rfl rfl]
    split <;> rfl

end
end Noodle.Polar
