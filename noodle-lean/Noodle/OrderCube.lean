import Noodle.Order
import Noodle.PolarInterface

/-! Order is constant along an increasing path of switches, provided the
two marked sites survive at both ends. For gaps of one parity survival
propagates forwards, and for gaps of the other it propagates backwards.
This keeps both sites alive through the entire path. -/
namespace Noodle
open Finset
variable {C : Finset Row} {I : Finset ℤ} {S : Row → Finset Proposal} {F : Proposal → Prop}
  {b i j : ℤ} {w u v : Row} {x : Sample} {r : Bool}

namespace Upward

theorem mem (hup : Upward S F w u) (hc : ClosedCube C I) (hs : SwitchFamily C I b S)
    (hw : w ∈ C) : u ∈ C := by
  induction hup with
  | refl => exact hw
  | @tail v u _ h ih =>
    obtain ⟨e,he,_,_,rfl⟩ := h
    obtain ⟨hi,hj,_⟩ := hs.1 v ih e he
    exact hc.exch_mem ih hi hj

theorem gap_forward (hup : Upward S F w u) (hc : ClosedCube C I) (hs : SwitchFamily C I b S)
    (hw : w ∈ C) (hi : i%2 = b) (h : LiveGap (setRow x r w) i) :
    LiveGap (setRow x r u) i := by
  induction hup with
  | refl => exact h
  | @tail v u hh hstep ih =>
    obtain ⟨e,he,_,hv,rfl⟩ := hstep
    have hm := Upward.mem hh hc hs hw
    obtain ⟨_,_,hp,ha,_⟩ := hs.1 v hm e he
    have hg : Grows (setRow x r v r) (exch v e.1 e.2) (e.1%2) := by
      rw [setRow_apply]
      exact ha.valley_grows hv
    simpa using LiveGap.grows hg ih (hi.trans hp.symm)

theorem gap_backward (hup : Upward S F w u) (hc : ClosedCube C I) (hs : SwitchFamily C I b S)
    (hw : w ∈ C) (hi : i%2 ≠ b) (h : LiveGap (setRow x r u) i) :
    LiveGap (setRow x r w) i := by
  induction hup with
  | refl => exact h
  | @tail v u hh hstep ih =>
    obtain ⟨e,he,_,hv,rfl⟩ := hstep
    have hm := Upward.mem hh hc hs hw
    obtain ⟨_,_,hp,ha,_⟩ := hs.1 v hm e he
    have hp' : i%2 = e.2%2 := by have := ha.parity; omega
    have hpeak : exch v e.1 e.2 e.1 = true := (exch_left ..).trans (ha.valley hv)
    have hg : Grows (setRow x r (exch v e.1 e.2) r) v (e.2%2) := by
      rw [setRow_apply]
      simpa using ha.switch.peak_grows hpeak
    apply ih
    simpa using LiveGap.grows hg h hp'

theorem live_between (h1 : Upward S F w v) (h2 : Upward S F v u)
    (hc : ClosedCube C I) (hs : SwitchFamily C I b S)
    (hg : ∀ s ∈ C, Good (setRow x r s)) (hw : w ∈ C)
    (hi : Live (setRow x r w) i) (hi' : Live (setRow x r u) i) :
    Live (setRow x r v) i := by
  have hv := h1.mem hc hs hw
  have hmid (a : ℤ) (ha : LiveGap (setRow x r w) a) (ha' : LiveGap (setRow x r u) a) :
      LiveGap (setRow x r v) a := by
    by_cases h : a%2 = b
    · exact h1.gap_forward hc hs hw h ha
    · exact h2.gap_backward hc hs hv h ha'
  exact (live_iff_gaps (hg v hv)).mpr ⟨hmid i hi.gaps.1 hi'.gaps.1,
    hmid (i+1) hi.gaps.2 hi'.gaps.2⟩

end Upward

theorem upward_order (hc : ClosedCube C I) (hs : SwitchFamily C I b S)
    (hg : ∀ v ∈ C, Good (setRow x r v)) (hu : ∀ v ∈ C, UniquePath (setRow x r v))
    (hw : w ∈ C) (hup : Upward S F w u)
    (hwi : Live (setRow x r w) i) (hwj : Live (setRow x r w) j)
    (hui : Live (setRow x r u) i) (huj : Live (setRow x r u) j) :
    Before (setRow x r w) i j ↔ Before (setRow x r u) i j := by
  induction hup with
  | refl => exact Iff.rfl
  | @tail v u h1 hstep ih =>
    have h2 : Upward S F v u := Relation.ReflTransGen.single hstep
    have hvi := Upward.live_between h1 h2 hc hs hg hw hwi hui
    have hvj := Upward.live_between h1 h2 hc hs hg hw hwj huj
    have hv := Upward.mem h1 hc hs hw
    have hu' := h2.mem hc hs hv
    obtain ⟨e,he,_,_,rfl⟩ := hstep
    obtain ⟨_,_,_,ha,_⟩ := hs.1 v hv e he
    have ha' : Active (setRow x r v r) e := by simpa using ha
    exact (ih hvi hvj).trans (Before.switch (hg v hv) (hu v hv) (hg _ hu') (hu _ hu')
      ha' (by simp) hvi hvj hui huj)

theorem upward_fixed (_hc : ClosedCube C I) (_hs : SwitchFamily C I b S)
    (_hw : w ∈ C) (hup : Upward S F w u)
    (hf : ∀ e : Proposal, e.1 = i ∨ e.2 = i → F e) : w i = u i := by
  induction hup with
  | refl => rfl
  | @tail v u _ hstep ih =>
    obtain ⟨e,_,hne,_,rfl⟩ := hstep
    have hi : i ≠ e.1 := fun h => hne (hf e (Or.inl h.symm))
    have hj : i ≠ e.2 := fun h => hne (hf e (Or.inr h.symm))
    exact ih.trans (exch_of_ne _ hi hj).symm

end Noodle

