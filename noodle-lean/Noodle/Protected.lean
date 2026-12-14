import Noodle.Frozen
import Noodle.OrderCube
import Noodle.AnchorInterface
import Noodle.Polar

/-!
From a finite-window prediction of the two spatial anchors to a uniform bound
for every partition of a finite cube into persistent, same-parity exchanges.
-/
namespace Noodle
open Finset
open scoped Classical
noncomputable section

namespace Protected

variable {I C} {S : Row → Finset Proposal} {p a b : ℤ} {w z : Row}
  {H : Finset ℤ} {x : Sample} {r : Bool} {P : Sample → Prop}

theorem fixed_window (hc : ClosedCube C I) (hs : SwitchFamily C I p S)
    (hw : w ∈ C) (hup : Upward S (Touch H) w z) :
    ∀ s : Bool, ∀ i ∈ H, setRow x r w s i = setRow x r z s i := by
  intro s i hi
  by_cases he : s = r
  · subst s
    rw [setRow_apply,setRow_apply]
    apply upward_fixed hc hs hw hup
    intro e h
    rcases h with h|h
    · exact .inl (h.symm ▸ hi)
    · exact .inr (h.symm ▸ hi)
  rw [setRow_other _ _ he,setRow_other _ _ he]

theorem agree (hc : ClosedCube C I) (hs : SwitchFamily C I p S)
    (hg : ∀ w ∈ C, Good (setRow x r w)) (hu : ∀ w ∈ C, UniquePath (setRow x r w))
    (hr : ∀ w ∈ C, Roams (setRow x r w))
    (hp : ∀ y z : Sample, P y → P z → (∀ s : Bool, ∀ i ∈ H, y s i = z s i) →
      anchor y a = anchor z a ∧ anchor y b = anchor z b)
    (hw : w ∈ C) (hz : z ∈ C) (pw : P (setRow x r w)) (pz : P (setRow x r z))
    (hup : Upward S (Touch H) w z) :
    compAt (setRow x r w) a b = compAt (setRow x r z) a b := by
  obtain ⟨ha,hb⟩ := hp _ _ pw pz (fixed_window hc hs hw hup)
  have hza : Live (setRow x r z) (anchor (setRow x r w) a) := by
    rw [ha]; exact (hr z hz).live_anchor a
  have hzb : Live (setRow x r z) (anchor (setRow x r w) b) := by
    rw [hb]; exact (hr z hz).live_anchor b
  have ht := upward_order hc hs hg hu hw hup
    ((hr w hw).live_anchor a) ((hr w hw).live_anchor b) hza hzb
  rw [compAt,compAt,← ha,← hb]
  exact if_congr ht rfl rfl

end Protected

theorem refresh_protected_explicit (I : Finset ℤ) (C : Finset Row) (x : Sample) (r : Bool)
    (a b : ℤ) (H : Finset ℤ) (J : Finset Proposal) (P : Sample → Prop)
    (hc : ClosedCube C I)
    (hg : ∀ w ∈ C, Good (setRow x r w)) (hu : ∀ w ∈ C, UniquePath (setRow x r w))
    (hr : ∀ w ∈ C, Roams (setRow x r w))
    (hp : ∀ y z : Sample, P y → P z → (∀ s : Bool, ∀ i ∈ H, y s i = z s i) →
      anchor y a = anchor z a ∧ anchor y b = anchor z b) :
    let f := fun w => compAt (setRow x r w) a b
    RefreshBound C I f (16 * ((∑ w ∈ C, if P (setRow x r w) then 0 else (1:ℝ)) +
      (∑ w ∈ C, shortCost J f w) +
      8 * (H.card : ℝ) * (∑ w ∈ C, if FarChord H J w then (1:ℝ) else 0))) := by
  intro f p S hs
  let ok := fun w => P (setRow x r w)
  have hf : ∀ w, |f w| ≤ 1 := by
    intro w
    unfold f compAt
    split <;> norm_num
  have hv : ∀ w ∈ C, ok w → f w = -1 ∨ f w = 1 := by
    intro w _ _
    unfold f compAt
    split <;> simp
  have ha : ∀ w ∈ C, ∀ z ∈ C, ok w → ok z → Upward S (Touch H) w z → f w = f z :=
    fun _ hw _ hz pw pz hup => Protected.agree hc hs hg hu hr hp hw hz pw pz hup
  obtain ⟨h,hh,hd⟩ := polar_bound_explicit I C p S (Touch H) f ok hc hs hf hv ha
  refine ⟨h,hh,?_⟩
  have ht := frozen_cost I C p S H J f hc hs hf
  unfold ok at hd
  linarith only [hd,ht]

theorem refresh_protected : ∃ K : ℝ, 0 < K ∧
    ∀ (I : Finset ℤ) (C : Finset Row) (x : Sample) (r : Bool) (a b : ℤ)
      (H : Finset ℤ) (J : Finset Proposal) (P : Sample → Prop),
      ClosedCube C I →
      (∀ w ∈ C, Good (setRow x r w)) →
      (∀ w ∈ C, UniquePath (setRow x r w)) →
      (∀ w ∈ C, Roams (setRow x r w)) →
      (∀ y z : Sample, P y → P z → (∀ s : Bool, ∀ i ∈ H, y s i = z s i) →
        anchor y a = anchor z a ∧ anchor y b = anchor z b) →
      let f := fun w => compAt (setRow x r w) a b
      RefreshBound C I f (K * ((∑ w ∈ C, if P (setRow x r w) then 0 else (1:ℝ)) +
        (∑ w ∈ C, shortCost J f w) +
        8 * (H.card : ℝ) * (∑ w ∈ C, if FarChord H J w then (1:ℝ) else 0))) :=
  ⟨16,by norm_num,refresh_protected_explicit⟩

end
end Noodle
