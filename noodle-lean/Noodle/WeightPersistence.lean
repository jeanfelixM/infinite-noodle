import Noodle.WeightJoint

/-! Persistence of the selected family, including possible changes of the two outer
partners. The red openings mark complete immediate chords. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {χ : Color} {b : ℤ} {w : Row} {e g : Proposal} {x y i j : ℤ}

theorem roots_persist {i j : ℤ} (hw : GoodRow w) (hg : Active w g) (ht : Dyck w i j)
    (hd : Disjoint (roots w i j) (black w g)) :
    Dyck (turn w g) i j ∧ roots (turn w g) i j = roots w i j := by
  rcases ht.1.eq_or_lt with he|hl
  · subst j
    exact ⟨Dyck.refl ..,by simp⟩
  obtain ⟨k,hk,hc,hs⟩ := ht.first hl
  have hp := hc.lt
  have ha : i ∈ roots w i j := mem_roots.mpr ⟨le_rfl,hl,hc.1,Dyck.refl ..⟩
  have hc' := chord_persist hw hg hc (disjoint_left.mp hd ha)
  have heq := hc.dyck.roots_append hs
  have hd' : Disjoint (roots w (k+1) j) (black w g) := by
    rw [heq] at hd
    exact disjoint_left.2 fun _ hm => disjoint_left.mp hd (mem_union_right _ hm)
  obtain ⟨hs',hEq⟩ := roots_persist hw hg hs hd'
  refine ⟨hc'.dyck.append hs',?_⟩
  rw [hc'.dyck.roots_append hs',heq,hEq,hc.roots,hc'.roots]
termination_by (j-i).toNat
decreasing_by omega

theorem Joint.interior (hw : GoodRow w) (h : Joint w e g) :
    Active (turn w g) e ∧ red (turn w g) e = red w e := by
  have hd := h.rb
  unfold red at hd ⊢
  rw [kids_eq] at hd
  rw [kids_eq,kids_eq]
  obtain ⟨hd',hr⟩ := roots_persist hw h.right h.left.2 hd
  refine ⟨⟨?_,hd'⟩,hr⟩
  rw [turn_ne _ h.sep.1 h.sep.2.1, turn_ne _ h.sep.2.2.1 h.sep.2.2.2]
  exact h.left.1

theorem Joint.gamma (hw : GoodRow w) (h : Joint w e g) :
    Weight.gamma (turn w g) e = Weight.gamma w e := by
  obtain ⟨he,hr⟩ := h.interior hw
  rw [gamma_active he,gamma_active h.left,hr]

theorem Siblings.gamma (hw : GoodRow w) (h : Siblings w e g) :
    Weight.gamma (turn w g) e = Weight.gamma w e := by
  by_cases he : e = g
  · subst e; exact gamma_turn w g
  exact (h.joint hw he).gamma hw

/-- If the candidate parent has persisted as a chord, a new immediate child
inside it could only come from the interior list of the exchange. -/
theorem parent_prefix (hg : Active w g) (hc : Chord w x y) (hi : i < y)
    (hp : Dyck (turn w g) (x+1) i) (hx : x ∉ black w g)
    (hi' : i ∉ red w g) (hs : i ≠ g.2) : Dyck w (x+1) i := by
  have ht := hg.lt
  have hl := hp.1
  have hx1 : x ≠ g.1 := fun h => hx (mem_black.mpr (.inr (.inl h)))
  by_cases he : i ≤ g.1 ∨ g.2 ≤ x ∨ g.1 < x ∧ i ≤ g.2
  · exact hp.eqOn fun _ ha hb => turn_ne w (by omega) (by omega)
  have hleft : x < g.1 := by
    by_contra hn
    have hu := hg.2.contains_open hc (by omega) (by omega)
    omega
  by_cases hr : g.2 < i
  · refine ⟨hl,?_,fun k hk hk' => hc.2.2.2.2 k hk (by omega)⟩
    exact (hg.inc_full (l:=x+1) (by omega) hr).symm.trans hp.2.1
  have hm : g.1 + 1 ≤ i := by omega
  have hn : i < g.2 := by omega
  have h' : Active (turn w g) g := hg.switch
  have hz : inc (turn w g) (g.1+1) i = 0 := by
    have h1 := hp.2.2 (g.1+1) (by omega) hm
    have h2 := h'.2.2.2 i hm hn.le
    have h3 := hp.2.1
    rw [inc_split _ (show x+1 ≤ g.1+1 by omega) hm] at h3
    omega
  have hd : Dyck (turn w g) (g.1+1) i :=
    ⟨hm,hz,fun k hk hk' => h'.2.2.2 k hk (hk'.trans hn.le)⟩
  have hd' : Dyck w (g.1+1) i :=
    hd.eqOn fun _ ha hb => turn_ne w (by omega) (by omega)
  exact (hi' (mem_kids.mpr ⟨by omega,hn,(hg.2.drop_left hd' hn.le).opening hn,hd'⟩)).elim

theorem chord_back (hw : GoodRow w) (hw' : GoodRow (turn w g)) (hg : Active w g)
    (hc : Chord (turn w g) x y) (hn : x ∉ black w g ∨ y ∉ black w g) :
    Chord w x y := by
  rw [← black_turn hw hg] at hn
  have hx : x ∉ black (turn w g) g := hn.elim id fun hy =>
    mt (black_iff hw' (show Active (turn w g) g from hg.switch) hc).mp hy
  simpa only [turn_turn] using chord_persist hw' (show Active (turn w g) g from hg.switch) hc hx

theorem Joint.peak_partners (hw : GoodRow w) (hw' : GoodRow (turn w g))
    (h : Joint w e g) (hp : w e.1 = true) :
    (outerL (turn w g) e = outerL w e ∧ outerR (turn w g) e = outerR w e) ∨
    (outerL (turn w g) e ∈ black w g ∧ outerR (turn w g) e ∈ black w g) := by
  have he' := (h.interior hw).1
  have hp' : turn w g e.1 = true := (turn_ne w h.sep.1 h.sep.2.1).trans hp
  have hc' := parent_chord hw' he' hp'
  by_cases hx : outerL (turn w g) e ∈ black w g
  · right
    refine ⟨hx,?_⟩
    rw [← black_turn hw h.right] at hx ⊢
    exact (black_iff hw' (show Active (turn w g) g from h.right.switch) hc').mp hx
  have hc := chord_back hw hw' h.right hc' (.inl hx)
  have hlt : e.1 < outerR (turn w g) e := he'.lt.trans (right_spec hw' he').lt
  have hn : e.1 ∉ red w g := fun hi =>
    disjoint_left.mp h.br hi (mem_black.mpr (.inr (.inl rfl)))
  have hd := parent_prefix h.right hc hlt (left_spec hw' he').2 hx hn h.sep.2.1
  have heq := (show LeftEnd w e.1 (outerL (turn w g) e) from ⟨hc.1,hd⟩).unique (left_spec hw h.left)
  left
  refine ⟨heq,?_⟩
  rw [heq] at hc
  exact hc.right_unique (parent_chord hw h.left hp)

theorem Joint.valley_partners (hw : GoodRow w) (hw' : GoodRow (turn w g))
    (h : Joint w e g) (hv : w e.1 = false) :
    (outerL (turn w g) e = outerL w e ∨ outerL (turn w g) e ∈ black w g) ∧
    (outerR (turn w g) e = outerR w e ∨ outerR (turn w g) e ∈ black w g) := by
  have he' := (h.interior hw).1
  have hv' : turn w g e.1 = false := (turn_ne w h.sep.1 h.sep.2.1).trans hv
  constructor
  · by_cases hx : outerL (turn w g) e ∈ black w g
    · exact .inr hx
    have hc := chord_back hw hw' h.right (valley_left hw' he' hv') (.inl hx)
    exact .inl (hc.left_unique (valley_left hw h.left hv))
  · by_cases hy : outerR (turn w g) e ∈ black w g
    · exact .inr hy
    have hc := chord_back hw hw' h.right (valley_right hw' he' hv') (.inr hy)
    exact .inl (hc.right_unique (valley_right hw h.left hv))

theorem Joint.black_subset (hw : GoodRow w) (hw' : GoodRow (turn w g))
    (h : Joint w e g) : black (turn w g) e ⊆ black w e ∪ black w g := by
  have hp : (outerL (turn w g) e = outerL w e ∨ outerL (turn w g) e ∈ black w g) ∧
      (outerR (turn w g) e = outerR w e ∨ outerR (turn w g) e ∈ black w g) := by
    cases hv : w e.1 with
    | false => exact h.valley_partners hw hw' hv
    | true =>
      rcases h.peak_partners hw hw' hv with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact ⟨.inl hl,.inl hr⟩
      · exact ⟨.inr hl,.inr hr⟩
  intro c hc
  rw [mem_union]
  rcases mem_black.mp hc with rfl|rfl|rfl|rfl
  · exact hp.1.imp (fun hx => mem_black.mpr (.inl hx)) id
  · exact .inl (by simp [black])
  · exact .inl (by simp [black])
  · exact hp.2.imp (fun hy => mem_black.mpr (.inr (.inr (.inr hy)))) id

theorem Picks.own (hw : GoodRow w) (he : Picks χ w e) : Picks χ (turn w e) e := by
  refine ⟨he.1.switch,?_⟩
  rw [red_turn,black_turn hw he.1]
  exact he.2

theorem Picks.other (hw : GoodRow w) (hw' : GoodRow (turn w g)) (he : Picks χ w e)
    (hg : Picks χ w g) (hs : Separate e g) : Picks χ (turn w g) e := by
  have h := joint_of_picks he hg hs
  obtain ⟨ha,hr⟩ := h.interior hw
  refine ⟨ha,?_,?_⟩
  · rw [hr]; exact he.2.1
  intro c hc
  exact (mem_union.mp (h.black_subset hw hw' hc)).elim (he.2.2 c) (hg.2.2 c)

theorem Joint.persist (hw : GoodRow w) (hw' : GoodRow (turn w g)) (h : Joint w e g) :
    Joint (turn w g) e g := by
  obtain ⟨χ,he,hg⟩ := h.coloring hw
  exact joint_of_picks (he.other hw hw' hg h.sep) (hg.own hw) h.sep

theorem Marked.own (hw : GoodRow w) (he : Marked χ b w e) : Marked χ b (turn w e) e :=
  ⟨he.1,he.2.own hw⟩

theorem Marked.persist (hw : GoodRow w) (hw' : GoodRow (turn w g)) (he : Marked χ b w e)
    (hg : Marked χ b w g) : Marked χ b (turn w g) e := by
  by_cases heq : e = g
  · subst e; exact hg.own hw
  exact ⟨he.1,he.2.other hw hw' hg.2 (he.separate hw hg heq)⟩

def selected (I : Finset ℤ) (χ : Color) (b : ℤ) (w : Row) : Finset Proposal :=
  (proposals I).filter (Marked χ b w)

theorem selected_turn (I : Finset ℤ) (hw : GoodRow w) (hw' : GoodRow (turn w e))
    (he : Marked χ b w e) : selected I χ b (turn w e) = selected I χ b w := by
  ext g
  simp only [selected,mem_filter]
  refine and_congr_right fun _ => ⟨fun hg => ?_,fun hg => hg.persist hw hw' he⟩
  simpa only [turn_turn] using hg.persist hw' (by rwa [turn_turn]) (he.own hw)

theorem selected_family {C : Finset Row} {I : Finset ℤ} (hC : ClosedCube C I)
    (hG : ∀ w ∈ C, GoodRow w) (χ : Color) (b : ℤ) :
    SwitchFamily C I b (selected I χ b) := by
  constructor
  · intro w hw e he
    obtain ⟨hm,ht⟩ := mem_filter.mp he
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    exact ⟨hi,hj,ht.1,ht.2.1,selected_turn I (hG w hw) (hG _ (turn_mem hC hw hm)) ht⟩
  intro w hw e he g hg hne
  exact (mem_filter.mp he).2.separate (hG w hw) (mem_filter.mp hg).2 hne

end
end Noodle.Weight
