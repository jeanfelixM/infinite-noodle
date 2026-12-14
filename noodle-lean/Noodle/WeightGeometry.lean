import Noodle.WeightBase

/-!
The four sites in a switch and the sites carrying color constraints.

The two outer sites are characterized by the Dyck words on the left and right.
For an immediate interior chord we color just its opening. By contrast all four
sites of the two changed chords have to be black.
-/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {c x y i j : ℤ}

def LeftEnd (w : Row) (i x : ℤ) := w x = true ∧ Dyck w (x+1) i
def RightEnd (w : Row) (j y : ℤ) := w y = false ∧ Dyck w (j+1) y

theorem LeftEnd.lt (hx : LeftEnd w i x) : x < i := by have := hx.2.1; omega
theorem RightEnd.lt (hy : RightEnd w j y) : j < y := by have := hy.2.1; omega

theorem LeftEnd.not_lt (hx : LeftEnd w i x) (hy : LeftEnd w i y) : ¬ x < y := by
  intro hl
  have hd := hx.2.drop_right hy.2 (by omega)
  obtain ⟨_,_,hc,_⟩ := hd.last (by omega)
  have := hc.2.1
  rw [add_sub_cancel_right, hy.1] at this
  contradiction

theorem LeftEnd.unique (hx : LeftEnd w i x) (hy : LeftEnd w i y) : x = y :=
  le_antisymm (le_of_not_gt (hy.not_lt hx)) (le_of_not_gt (hx.not_lt hy))

theorem RightEnd.not_lt (hx : RightEnd w j x) (hy : RightEnd w j y) : ¬ x < y := by
  intro hl
  have := (hy.2.drop_left hx.2 hl.le).opening hl
  rw [hx.1] at this
  contradiction

theorem RightEnd.unique (hx : RightEnd w j x) (hy : RightEnd w j y) : x = y :=
  le_antisymm (le_of_not_gt (hy.not_lt hx)) (le_of_not_gt (hx.not_lt hy))

def outerL (w : Row) (e : Proposal) : ℤ := Classical.epsilon (LeftEnd w e.1)
def outerR (w : Row) (e : Proposal) : ℤ := Classical.epsilon (RightEnd w e.2)

theorem left_spec (hw : GoodRow w) (he : Active w e) : LeftEnd w e.1 (outerL w e) := by
  obtain ⟨x,_,hx,_,hd,_⟩ := he.pattern hw
  exact Classical.epsilon_spec (show ∃ x, LeftEnd w e.1 x from ⟨x,hx,hd⟩)

theorem right_spec (hw : GoodRow w) (he : Active w e) : RightEnd w e.2 (outerR w e) := by
  obtain ⟨_,y,_,hy,_,hd⟩ := he.pattern hw
  exact Classical.epsilon_spec (show ∃ y, RightEnd w e.2 y from ⟨y,hy,hd⟩)

theorem LeftEnd.outer {e : Proposal} (hx : LeftEnd w e.1 x) : outerL w e = x :=
  (show LeftEnd w e.1 (outerL w e) from Classical.epsilon_spec ⟨x,hx⟩).unique hx

theorem RightEnd.outer {e : Proposal} (hy : RightEnd w e.2 y) : outerR w e = y :=
  (show RightEnd w e.2 (outerR w e) from Classical.epsilon_spec ⟨y,hy⟩).unique hy

theorem outerL_turn (hw : GoodRow w) (he : Active w e) :
    outerL (turn w e) e = outerL w e := by
  have hx := left_spec hw he
  have hl := hx.lt
  have hr := he.lt
  apply LeftEnd.outer
  refine ⟨(turn_ne w hl.ne (by omega)).trans hx.1, hx.2.eqOn ?_⟩
  exact fun _ _ ht => (turn_ne w ht.ne (by omega)).symm

theorem outerR_turn (hw : GoodRow w) (he : Active w e) :
    outerR (turn w e) e = outerR w e := by
  have hy := right_spec hw he
  have hl := he.lt
  have hr := hy.lt
  apply RightEnd.outer
  refine ⟨(turn_ne w (by omega) hr.ne').trans hy.1, hy.2.eqOn ?_⟩
  exact fun _ ht _ => (turn_ne w (by omega) (by omega)).symm

theorem parent_chord (hw : GoodRow w) (he : Active w e) (hp : w e.1 = true) :
    Chord w (outerL w e) (outerR w e) := by
  have hx := left_spec hw he
  have hy := right_spec hw he
  exact ⟨hx.1,hy.1,(hx.2.append (he.chord hp).dyck).append hy.2⟩

theorem valley_left (hw : GoodRow w) (he : Active w e) (hv : w e.1 = false) :
    Chord w (outerL w e) e.1 :=
  ⟨(left_spec hw he).1, hv, (left_spec hw he).2⟩

theorem valley_right (hw : GoodRow w) (he : Active w e) (hv : w e.1 = false) :
    Chord w e.2 (outerR w e) :=
  ⟨active_valley he hv, (right_spec hw he).1, (right_spec hw he).2⟩

def black (w : Row) (e : Proposal) : Finset ℤ := {outerL w e, e.1, e.2, outerR w e}

theorem mem_black : c ∈ black w e ↔ c = outerL w e ∨ c = e.1 ∨ c = e.2 ∨ c = outerR w e := by
  simp only [black,mem_insert,mem_singleton]

theorem black_turn (hw : GoodRow w) (he : Active w e) :
    black (turn w e) e = black w e := by
  rw [black,black,outerL_turn hw he,outerR_turn hw he]

theorem black_card (hw : GoodRow w) (he : Active w e) : (black w e).card = 4 := by
  have ha := (left_spec hw he).lt
  have hb := (right_spec hw he).lt
  have ht := he.lt
  unfold black
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp only [mem_insert,mem_singleton]; omega

theorem red_disjoint_black (hw : GoodRow w) (he : Active w e) :
    Disjoint (red w e) (black w e) := by
  have ha := (left_spec hw he).lt
  have hb := (right_spec hw he).lt
  apply disjoint_left.2
  intro k hk hk'
  obtain ⟨h1,h2,_⟩ := mem_kids.mp hk
  rw [mem_black] at hk'
  omega

/-- All four black sites are paired within the black set. -/
theorem black_open (hw : GoodRow w) (he : Active w e) (hx : x ∈ black w e)
    (ht : w x = true) : ∃ y, y ∈ black w e ∧ Chord w x y := by
  have ha := (left_spec hw he).1
  have hb := (right_spec hw he).1
  cases h : w e.1 with
  | false =>
    rcases mem_black.mp hx with rfl|rfl|rfl|rfl
    · exact ⟨e.1, by simp [black], valley_left hw he h⟩
    · simp [h] at ht
    · exact ⟨outerR w e, by simp [black], valley_right hw he h⟩
    · simp [hb] at ht
  | true =>
    have hj := (he.chord h).2.1
    rcases mem_black.mp hx with rfl|rfl|rfl|rfl
    · exact ⟨outerR w e, by simp [black], parent_chord hw he h⟩
    · exact ⟨e.2, by simp [black], he.chord h⟩
    · simp [hj] at ht
    · simp [hb] at ht

theorem black_close (hw : GoodRow w) (he : Active w e) (hy : y ∈ black w e)
    (ht : w y = false) : ∃ x, x ∈ black w e ∧ Chord w x y := by
  have ha := (left_spec hw he).1
  cases h : w e.1 with
  | false =>
    have hj := active_valley he h
    rcases mem_black.mp hy with rfl|rfl|rfl|rfl
    · simp [ha] at ht
    · exact ⟨outerL w e, by simp [black], valley_left hw he h⟩
    · simp [hj] at ht
    · exact ⟨e.2, by simp [black], valley_right hw he h⟩
  | true =>
    rcases mem_black.mp hy with rfl|rfl|rfl|rfl
    · simp [ha] at ht
    · simp [h] at ht
    · exact ⟨e.1, by simp [black], he.chord h⟩
    · exact ⟨outerL w e, by simp [black], parent_chord hw he h⟩

theorem black_iff (hw : GoodRow w) (he : Active w e) (hc : Chord w x y) :
    x ∈ black w e ↔ y ∈ black w e := by
  constructor
  · intro hx
    obtain ⟨b,hb,hc'⟩ := black_open hw he hx hc.1
    rwa [hc.right_unique hc']
  intro hy
  obtain ⟨a,ha,hc'⟩ := black_close hw he hy hc.2.1
  rwa [hc.left_unique hc']

theorem chord_persist (hw : GoodRow w) (he : Active w e) (hc : Chord w x y)
    (hx : x ∉ black w e) : Chord (turn w e) x y := by
  have hy := mt (black_iff hw he hc).mpr hx
  simp only [mem_black,not_or] at hx hy
  refine hc.persist he hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 ?_
  rintro ⟨hm,_⟩
  have hl : LeftEnd w e.1 x := ⟨hc.1,(mem_kids.mp hm).2.2.2⟩
  exact hx.1 (hl.unique (left_spec hw he))

/-- Ordinary incidences have bounded multiplicity at each rank. A peak's parent is
counted separately, as arbitrarily many peaks can have the same parent. -/
def ordinary (w : Row) (e : Proposal) : Finset ℤ :=
  insert e.1 (insert e.2 (red w e ∪ if w e.1 = false then {outerL w e} else ∅))

def parent (w : Row) (e : Proposal) (c : ℤ) : Prop :=
  w e.1 = true ∧ c = outerL w e

theorem mem_ordinary :
    c ∈ ordinary w e ↔ c = e.1 ∨ c = e.2 ∨ c ∈ red w e ∨ w e.1 = false ∧ c = outerL w e := by
  cases h : w e.1 <;> simp [ordinary,h,or_comm]

theorem ordinary_card (w : Row) (e : Proposal) : (ordinary w e).card ≤ (red w e).card + 3 := by
  unfold ordinary
  refine (card_insert_le ..).trans ?_
  apply Nat.succ_le_succ
  refine (card_insert_le ..).trans ?_
  apply Nat.succ_le_succ
  refine (card_union_le ..).trans ?_
  cases h : w e.1 <;> simp

theorem red_subset_ordinary (w : Row) (e : Proposal) : red w e ⊆ ordinary w e :=
  fun _ hc => mem_ordinary.mpr (.inr (.inr (.inl hc)))

theorem black_split (hw : GoodRow w) (he : Active w e) (hc : c ∈ black w e)
    (ht : w c = true) : c ∈ ordinary w e ∨ parent w e c := by
  have hb := (right_spec hw he).1
  rcases mem_black.mp hc with rfl|rfl|rfl|rfl
  · cases h : w e.1 <;> simp [mem_ordinary,parent,h]
  · exact .inl (mem_ordinary.mpr (.inl rfl))
  · exact .inl (mem_ordinary.mpr (.inr (.inl rfl)))
  · simp [hb] at ht

end
end Noodle.Weight
