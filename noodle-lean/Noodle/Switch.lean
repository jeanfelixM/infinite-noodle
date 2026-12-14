import Noodle.Chords
import Noodle.WeightInterface

/-! Local relations for a single balanced switch. -/
namespace Noodle
open Finset
noncomputable section
variable {w u : Row} {i j k a b c d : ℤ} {e : Proposal}

theorem Active.lt (h : Active w e) : e.1 < e.2 := by have := h.2.1; omega

theorem Active.parity (h : Active w e) : e.1%2 ≠ e.2%2 := by
  have := h.2.parity; omega

theorem Active.chord (h : Active w e) (hp : w e.1 = true) : Chord w e.1 e.2 := by
  refine ⟨hp,?_,h.2⟩
  have := h.1
  cases ht : w e.2 <;> simp_all

theorem Chord.active (h : Chord w i j) : Active w (i,j) :=
  ⟨by simp [h.1,h.2.1],h.2.2⟩

theorem Active.switch (h : Active w e) : Active (exch w e.1 e.2) e := by
  refine ⟨?_,h.2.eqOn ?_⟩
  · simp [Ne.symm h.1]
  · intro l hl hl'
    exact (exch_of_ne w (by omega) (by omega)).symm

theorem Active.kids (_h : Active w e) :
    Noodle.kids (exch w e.1 e.2) e.1 e.2 = Noodle.kids w e.1 e.2 := by
  rw [kids_eq,kids_eq]
  exact roots_eqOn fun _ hl hl' => exch_of_ne w (by omega) (by omega)

theorem Active.nKids (h : Active w e) :
    Noodle.nKids (exch w e.1 e.2) e.1 e.2 = Noodle.nKids w e.1 e.2 := by
  simp only [Noodle.nKids,h.kids]

theorem Active.pattern (h : Active w e) (hw : GoodRow w) :
    ∃ a b, w a = true ∧ w b = false ∧ Dyck w (a+1) e.1 ∧ Dyck w (e.2+1) b := by
  cases he : w e.1 with
  | false =>
    have ho : w e.2 = true := by
      have := h.1; cases hj : w e.2 <;> simp_all
    obtain ⟨a,ha⟩ := hw.2.1 _ he
    obtain ⟨b,hb⟩ := hw.1 _ ho
    exact ⟨a,b,ha.1,hb.2.1,ha.2.2,hb.2.2⟩
  | true =>
    have hc := h.chord he
    obtain ⟨a,b,hab,hi⟩ := hw.2.2 _ _ hc
    obtain ⟨j,_,hj,hd⟩ := hab.child hi
    rw [hj.right_unique hc] at hd
    exact ⟨a,b,hab.1,hab.2.1,(mem_kids.mp hi).2.2.2,hd⟩

theorem Dyck.closed_left {a b : ℤ} (h : Dyck w a b) (hi : a ≤ i) (hi' : i < b)
    (ht : w i = false) : ∃ j, a ≤ j ∧ Chord w j i := by
  obtain ⟨j,hj,hch,hpre⟩ := h.last (by omega)
  have hl := hch.lt
  rcases lt_trichotomy i j with ht'|ht'|ht'
  · exact hpre.closed_left hi ht' ht
  · rw [ht',hch.1] at ht; contradiction
  by_cases he : i=b-1
  · exact ⟨j,hj,he.symm ▸ hch⟩
  obtain ⟨l,hl',hlc⟩ := hch.2.2.closed_left (by omega) (by omega) ht
  exact ⟨l,by omega,hlc⟩
termination_by (b-a).toNat
decreasing_by all_goals omega

theorem Dyck.contains_open (h : Dyck w a b) (hch : Chord w i j)
    (hi : a ≤ i) (hi' : i < b) : j < b := by
  obtain ⟨l,hl,hcl⟩ := h.closed hi hi' hch.1
  exact (hch.right_unique hcl).symm ▸ hl

theorem Dyck.contains_close (h : Dyck w a b) (hch : Chord w i j)
    (hj : a ≤ j) (hj' : j < b) : a ≤ i := by
  obtain ⟨l,hl,hcl⟩ := h.closed_left hj hj' hch.2.1
  exact (hch.left_unique hcl).symm ▸ hl

theorem Dyck.subword (h : Dyck w a b) {l r : ℤ} (h1 : a ≤ l) (h2 : l ≤ r)
    (h3 : r ≤ b) (he : inc w a l = 0) (he' : inc w a r = 0) : Dyck w l r := by
  exact (show Dyck w a r from ⟨h1.trans h2, he', fun k hl hr =>
      h.2.2 k hl (hr.trans h3)⟩).drop_left
    ⟨h1,he,fun k hl hr => h.2.2 k hl (hr.trans (h2.trans h3))⟩ h2

theorem Active.inc_full (h : Active w e) {l r : ℤ} (ha : l ≤ e.1) (hb : e.2 < r) :
    inc (exch w e.1 e.2) l r = inc w l r := by
  have ht := h.lt
  have aux : ∀ u : Row, Active u e → inc u l r =
      inc u l e.1 + (sign (u e.1) + (sign (u e.2) + inc u (e.2+1) r)) := by
    intro u hu
    rw [inc_split u ha (by omega : e.1 ≤ r),
      inc_succ_left u (by omega : e.1 < r),
      inc_split u hu.2.1 (by omega : e.2 ≤ r),hu.2.2.1,zero_add,
      inc_succ_left u hb]
  rw [aux _ h.switch,aux _ h,
      inc_eqOn (w:=exch w e.1 e.2) (u:=w) (a:=l) (b:=e.1)
        (fun _ _ hh => exch_of_ne w (by omega) (by omega)),
      inc_eqOn (w:=exch w e.1 e.2) (u:=w) (a:=e.2+1) (b:=r)
        (fun _ hh _ => exch_of_ne w (by omega) (by omega)),exch_left,exch_right]
  omega

theorem Chord.persist (hc : Chord w i j) (h : Active w e)
    (h1 : i ≠ e.1) (h2 : i ≠ e.2) (h3 : j ≠ e.1) (h4 : j ≠ e.2)
    (hp : ¬ (e.1 ∈ kids w i j ∧ w e.1=true)) : Chord (exch w e.1 e.2) i j := by
  have hij := hc.lt
  have he := h.lt
  by_cases hin : i < e.1 ∧ e.2 < j
  · let v := exch w e.1 e.2
    have hl := hin.1
    have hr := hin.2
    have hpre : inc v (i+1) e.1 = inc w (i+1) e.1 :=
      inc_eqOn fun _ _ ht => exch_of_ne w (by omega) (by omega)
    have hnon := hc.2.2.2.2 e.1 (by omega) (by omega)
    have hmin : 0 ≤ inc w (i+1) e.1 + sign (w e.2) := by
      cases ht : w e.2 with
      | true => rw [sign_true]; omega
      | false =>
        rw [sign_false]
        have hwt : w e.1 = true := by
          have hd := h.1
          cases hh : w e.1 <;> simp_all
        by_contra hn
        have hdy : Dyck w (i+1) e.1 := ⟨by omega, by omega,fun l hh hh' =>
          hc.2.2.2.2 _ hh (by omega)⟩
        exact hp ⟨mem_kids.mpr ⟨hl,by omega,hwt,hdy⟩,hwt⟩
    refine ⟨(exch_of_ne w h1 h2).trans hc.1,(exch_of_ne w h3 h4).trans hc.2.1,
      by omega,(h.inc_full (by omega) hr).trans hc.2.2.2.1,?_⟩
    intro l hh hh'
    by_cases hle : l ≤ e.1
    · have heq : inc v (i+1) l = inc w (i+1) l :=
        inc_eqOn fun _ _ ht => exch_of_ne w (by omega) (by omega)
      exact heq.symm ▸ hc.2.2.2.2 l hh hh'
    by_cases hge : e.2 < l
    · rw [h.inc_full (by omega) hge]
      exact hc.2.2.2.2 _ hh hh'
    have hmid := h.switch.2.2.2 l (by omega) (by omega)
    change 0 ≤ inc v (i+1) l
    rw [inc_split v (show i+1 ≤ e.1 by omega) (show e.1 ≤ l by omega),hpre,
      inc_succ_left v (show e.1 < l by omega)]
    have hv : v e.1 = w e.2 := exch_left ..
    rw [hv]
    change 0 ≤ inc v (e.1+1) l at hmid
    omega
  apply hc.eqOn
  intro l hl hl'
  by_cases hi : e.1 < i ∧ i < e.2
  · have hj := h.2.contains_open hc (by omega) hi.2
    exact (exch_of_ne w (by omega) (by omega)).symm
  by_cases hj : e.1 < j ∧ j < e.2
  · have hi' := h.2.contains_close hc (by omega) hj.2
    omega
  exact (exch_of_ne w (by omega) (by omega)).symm

end
end Noodle
