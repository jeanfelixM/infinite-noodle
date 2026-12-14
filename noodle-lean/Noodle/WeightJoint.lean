import Noodle.WeightGeometry

/-! Selection, disjointness and the geometry of two peaks sharing a parent. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

abbrev Color := ℤ → Fin 3

def Mask (χ : Color) (R B : Finset ℤ) : Prop :=
  (∀ c ∈ R, χ c ≠ 0) ∧ (∀ c ∈ B, χ c = 0)

def Picks (χ : Color) (w : Row) (e : Proposal) : Prop :=
  Active w e ∧ Mask χ (red w e) (black w e)

def Marked (χ : Color) (b : ℤ) (w : Row) (e : Proposal) : Prop :=
  e.1 % 2 = b ∧ Picks χ w e

/-- This event includes all left parities. It is the region on which the two
exchanges can simultaneously be made with disjoint sites and a common coloring. -/
structure Joint (w : Row) (e g : Proposal) : Prop where
  left : Active w e
  right : Active w g
  sep : Separate e g
  rb : Disjoint (red w e) (black w g)
  br : Disjoint (red w g) (black w e)

variable {χ : Color} {b : ℤ} {w : Row} {e g : Proposal}

theorem Picks.cross (he : Picks χ w e) (hg : Picks χ w g) :
    Disjoint (red w e) (black w g) :=
  disjoint_left.2 fun _ hc hc' => he.2.1 _ hc (hg.2.2 _ hc')

theorem Joint.symm (h : Joint w e g) : Joint w g e :=
  ⟨h.right,h.left,separate_swap h.sep,h.br,h.rb⟩

theorem joint_of_picks (he : Picks χ w e) (hg : Picks χ w g) (hs : Separate e g) :
    Joint w e g := ⟨he.1,hg.1,hs,he.cross hg,hg.cross he⟩

theorem Joint.coloring (hw : GoodRow w) (h : Joint w e g) :
    ∃ χ : Color, Picks χ w e ∧ Picks χ w g := by
  let χ : Color := fun c => if c ∈ red w e ∪ red w g then 1 else 0
  refine ⟨χ, ⟨h.left, ?_, ?_⟩, ⟨h.right, ?_, ?_⟩⟩
  · intro c hc
    exact (if_pos (mem_union.mpr (.inl hc) : c ∈ red w e ∪ red w g) :
      χ c = 1).trans_ne (by decide)
  · intro c hc
    apply if_neg
    intro ht
    rcases mem_union.mp ht with hr|hr
    · exact disjoint_left.mp (red_disjoint_black hw h.left) hr hc
    · exact disjoint_left.mp h.br hr hc
  · intro c hc
    exact (if_pos (mem_union.mpr (.inr hc) : c ∈ red w e ∪ red w g) :
      χ c = 1).trans_ne (by decide)
  · intro c hc
    apply if_neg
    intro ht
    rcases mem_union.mp ht with hr|hr
    · exact disjoint_left.mp h.rb hr hc
    · exact disjoint_left.mp (red_disjoint_black hw h.right) hr hc

/-- A common return immediately after the left site of the second proposal would
color the same opening both red and black. -/
theorem no_cut (hw : GoodRow w) (hg : Active w g)
    (hd : Disjoint (red w e) (black w g)) (hl : e.1 < g.1) (hr : g.1 < e.2)
    (hp : Dyck w (e.1+1) (g.1+1)) : False := by
  obtain ⟨x,hx,hc,hdx⟩ := hp.last (by omega)
  rw [add_sub_cancel_right] at hc
  have ht := hc.lt
  have hx' : x ∈ red w e := mem_kids.mpr ⟨by omega, by omega,hc.1,hdx⟩
  exact disjoint_left.mp hd hx' ((black_iff hw hg hc).mpr (by simp [black]))

theorem Joint.red_disjoint (hw : GoodRow w) (h : Joint w e g) :
    Disjoint (red w e) (red w g) := by
  apply disjoint_left.2
  intro c hc hc'
  obtain ⟨h1,h2,_,h3⟩ := mem_kids.mp hc
  obtain ⟨h4,h5,_,h6⟩ := mem_kids.mp hc'
  rcases lt_or_gt_of_ne h.sep.1 with hl|hr
  · exact no_cut hw h.right h.rb hl (by omega) (h3.drop_right h6 (by omega))
  · exact no_cut hw h.left h.br hr (by omega) (h6.drop_right h3 (by omega))

theorem Picks.left_unique (he : Picks χ w e) (hg : Picks χ w g) (h : e.1 = g.1) : e = g := by
  apply Prod.ext h
  cases hs : w e.1 with
  | true =>
    have hc := he.1.chord hs
    rw [h] at hc
    exact hc.right_unique (hg.1.chord (by rw [← h,hs]))
  | false =>
    have ht := active_valley he.1 hs
    have hu := active_valley hg.1 (by rw [← h,hs])
    have hl := he.1.lt
    have hr := hg.1.lt
    rcases lt_trichotomy e.2 g.2 with ht'|ht'|ht'
    · have hk : e.2 ∈ red w g := mem_kids.mpr
        ⟨by omega,ht',ht,by rw [← h]; exact he.1.2⟩
      exact (disjoint_left.mp (hg.cross he) hk (by simp [black])).elim
    · exact ht'
    · have hk : g.2 ∈ red w e := mem_kids.mpr
        ⟨by omega,ht',hu,by rw [h]; exact hg.1.2⟩
      exact (disjoint_left.mp (he.cross hg) hk (by simp [black])).elim

theorem Picks.right_unique (hw : GoodRow w) (he : Picks χ w e) (hg : Picks χ w g)
    (h : e.2 = g.2) : e = g := by
  have hl := he.1.lt
  have hr := hg.1.lt
  have hd := he.1.2
  rw [h] at hd
  rcases lt_trichotomy e.1 g.1 with ht|ht|ht
  · exact (no_cut hw hg.1 (he.cross hg) ht (by omega)
      (hd.drop_right hg.1.2 (by omega))).elim
  · exact Prod.ext ht h
  · exact (no_cut hw he.1 (hg.cross he) ht (by omega)
      (hg.1.2.drop_right hd (by omega))).elim

theorem Marked.separate (hw : GoodRow w) (he : Marked χ b w e) (hg : Marked χ b w g)
    (hne : e ≠ g) : Separate e g := by
  have hp := he.1.trans hg.1.symm
  have hl := he.2.1.parity
  have hr := hg.2.1.parity
  exact ⟨fun h => hne (he.2.left_unique hg.2 h),by omega,by omega,
    fun h => hne (he.2.right_unique hw hg.2 h)⟩

theorem Marked.joint (hw : GoodRow w) (he : Marked χ b w e) (hg : Marked χ b w g)
    (hne : e ≠ g) : Joint w e g :=
  joint_of_picks he.2 hg.2 (he.separate hw hg hne)

/-- The diagonal is included. -/
structure Siblings (w : Row) (e g : Proposal) : Prop where
  left : Active w e
  right : Active w g
  leftPeak : w e.1 = true
  rightPeak : w g.1 = true
  common : outerL w e = outerL w g

theorem Siblings.symm (h : Siblings w e g) : Siblings w g e :=
  ⟨h.right,h.left,h.rightPeak,h.leftPeak,h.common.symm⟩

theorem Siblings.commonRight (hw : GoodRow w) (h : Siblings w e g) :
    outerR w e = outerR w g := by
  have hp := parent_chord hw h.left h.leftPeak
  rw [h.common] at hp
  exact hp.right_unique (parent_chord hw h.right h.rightPeak)

theorem Siblings.between (hw : GoodRow w) (h : Siblings w e g) (hl : e.1 < g.1) :
    Dyck w (e.2+1) g.1 := by
  have hL := (left_spec hw h.left).2
  rw [h.common] at hL
  have hD := (left_spec hw h.right).2.drop_left hL hl.le
  have hc := h.left.chord h.leftPeak
  have ht := hD.contains_open hc le_rfl hl
  exact hD.drop_left hc.dyck (by omega)

theorem Siblings.joint_of_lt (hw : GoodRow w) (h : Siblings w e g) (hl : e.1 < g.1) :
    Joint w e g := by
  have ht := (h.between hw hl).1
  have hi := h.left.lt
  have hj := h.right.lt
  have hu := (left_spec hw h.left).lt
  have hv := (right_spec hw h.right).lt
  have ha := h.common
  have hb := h.commonRight hw
  refine ⟨h.left,h.right,⟨by omega,by omega,by omega,by omega⟩,
    disjoint_left.2 ?_, disjoint_left.2 ?_⟩
  all_goals
    intro c hc hc'
    obtain ⟨h1,h2,_⟩ := mem_kids.mp hc
    rw [mem_black] at hc'
    omega

theorem Siblings.joint (hw : GoodRow w) (h : Siblings w e g) (hne : e ≠ g) : Joint w e g := by
  rcases lt_trichotomy e.1 g.1 with hl|he|hr
  · exact h.joint_of_lt hw hl
  · have hc := h.left.chord h.leftPeak
    rw [he] at hc
    exact (hne (Prod.ext he (hc.right_unique (h.right.chord h.rightPeak)))).elim
  · exact (h.symm.joint_of_lt hw hr).symm

/-- After exchanging a sibling, one of the exchanged sites is among the four
black sites of the original proposal. This also holds on the diagonal. -/
theorem Siblings.image (hw : GoodRow w) (h : Siblings w e g) :
    ∃ c ∈ black (turn w g) e, c ∈ ordinary (turn w g) g := by
  have hg := h.right.lt
  rcases lt_trichotomy e.1 g.1 with hl|he|hr
  · have hb : RightEnd (turn w g) e.2 g.1 := by
      refine ⟨(turn_left w g).trans (h.right.chord h.rightPeak).2.1,
        (h.between hw hl).eqOn ?_⟩
      exact fun _ _ ht => (turn_ne w ht.ne (by omega)).symm
    exact ⟨g.1, mem_black.mpr (.inr (.inr (.inr hb.outer.symm))), mem_ordinary.mpr (.inl rfl)⟩
  · exact ⟨g.1, mem_black.mpr (.inr (.inl he.symm)), mem_ordinary.mpr (.inl rfl)⟩
  · have ha : LeftEnd (turn w g) e.1 g.2 := by
      refine ⟨(turn_right w g).trans h.rightPeak, (h.symm.between hw hr).eqOn ?_⟩
      exact fun _ ht _ => (turn_ne w (by omega) (by omega)).symm
    exact ⟨g.2, mem_black.mpr (.inl ha.outer.symm), mem_ordinary.mpr (.inr (.inl rfl))⟩

end
end Noodle.Weight
