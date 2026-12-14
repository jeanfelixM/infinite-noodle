import Noodle.OrderCross

/-! A balanced switch exchanges the destinations of two oriented edges.
The four sites alternate in parity, so the two possible choices of
orientation are handled symmetrically. -/
namespace Noodle
variable {x y : Sample} {w : Row} {e : Proposal} {r : Bool} {a b i j : ℤ}

private theorem peak_chord (he : Active w e) (hp : w e.1 = true)
    (hc : Chord w a b) (hk : e.1 ∈ kids w a b) (h : Chord w i j) :
    Chord (exch w e.1 e.2) i j ∨ (i = e.1 ∧ j = e.2) ∨ (i = a ∧ j = b) := by
  have hh := he.chord hp
  by_cases hi : i = e.1
  · subst i
    exact Or.inr (Or.inl ⟨rfl,h.right_unique hh⟩)
  by_cases hj : j = e.2
  · subst j
    exact Or.inr (Or.inl ⟨h.left_unique hh,rfl⟩)
  have hi' : i ≠ e.2 := by
    intro ht
    have := h.1
    rw [ht,hh.2.1] at this
    contradiction
  have hj' : j ≠ e.1 := by
    intro ht
    have := h.2.1
    rw [ht,hp] at this
    contradiction
  by_cases hpar : e.1 ∈ kids w i j
  · exact Or.inr (Or.inr (immediate_parent_unique h hc hpar hk))
  exact Or.inl (h.persist he hi hi' hj' hj (fun h => hpar h.1))

private theorem peak_step (he : Active (x r) e) (hp : x r e.1 = true)
    (hc : Chord (x r) a b) (hk : e.1 ∈ kids (x r) a b)
    (hey : y = setRow x r (exch (x r) e.1 e.2)) (h : Step x i j) :
    Step y i j ∨ ((r = true ↔ i%2 = 0) ∧ (i = e.1 ∨ i = e.2 ∨ i = a ∨ i = b)) := by
  obtain ⟨s,hs,hh⟩ := h
  by_cases hsr : s = r
  · subst s
    have hy : y r = exch (x r) e.1 e.2 := by rw [hey,setRow_apply]
    rcases hh with hh|hh
    · rcases peak_chord he hp hc hk hh with h|h|h
      · rw [← hy] at h
        exact Or.inl ⟨r,hs,Or.inl h⟩
      · exact Or.inr ⟨hs,Or.inl h.1⟩
      · exact Or.inr ⟨hs,Or.inr (Or.inr (Or.inl h.1))⟩
    · rcases peak_chord he hp hc hk hh with h|h|h
      · rw [← hy] at h
        exact Or.inl ⟨r,hs,Or.inr h⟩
      · exact Or.inr ⟨hs,Or.inr (Or.inl h.2)⟩
      · exact Or.inr ⟨hs,Or.inr (Or.inr (Or.inr h.2))⟩
  left
  refine ⟨s,hs,?_⟩
  rw [hey,setRow_other _ _ hsr]
  exact hh

private theorem peak_cross (hx : Good x) (he : Active (x r) e) (hp : x r e.1 = true)
    (hey : y = setRow x r (exch (x r) e.1 e.2)) :
    ∃ u v s t, Cross x y u v s t := by
  have hmid := he.chord hp
  obtain ⟨a,b,hc,hk⟩ := (hx r).2.2 _ _ hmid
  have hy : y r = exch (x r) e.1 e.2 := by rw [hey,setRow_apply]
  obtain ⟨hl,hr⟩ := he.parent_after hp hc hk
  rw [← hy] at hl hr
  have h1 := hl.lt
  have h2 := hmid.lt
  have h3 := hr.lt
  have ha := hl.parity
  have hi := hmid.parity
  have hb := hr.parity
  by_cases hrow : r = true ↔ e.1%2 = 0
  · have hrow' : r = true ↔ b%2 = 0 := hrow.trans (by omega)
    refine ⟨e.1,b,e.2,a,by omega,⟨r,hrow,Or.inl hmid⟩,⟨r,hrow',Or.inr hc⟩,
      ⟨r,hrow,Or.inr hl⟩,⟨r,hrow',Or.inr hr⟩,?_⟩
    intro i j hne hne' hs
    rcases peak_step he hp hc hk hey hs with h|⟨h,h'⟩
    · exact h
    have : e.1%2 = 0 ↔ i%2 = 0 := hrow.symm.trans h
    omega
  · have hrow' : r = true ↔ a%2 = 0 := by
      cases r <;> simp only [Bool.false_eq_true, false_iff, true_iff] at hrow ⊢ <;> omega
    have hs' : r = true ↔ e.2%2 = 0 := hrow'.trans (by omega)
    refine ⟨a,e.2,b,e.1,by omega,⟨r,hrow',Or.inl hc⟩,⟨r,hs',Or.inr hmid⟩,
      ⟨r,hrow',Or.inl hl⟩,⟨r,hs',Or.inl hr⟩,?_⟩
    intro i j hne hne' hs
    rcases peak_step he hp hc hk hey hs with h|⟨h,h'⟩
    · exact h
    have : a%2 = 0 ↔ i%2 = 0 := hrow'.symm.trans h
    omega

theorem switch_cross (hx : Good x) (hy : Good y) (he : Active (x r) e)
    (hey : y = setRow x r (exch (x r) e.1 e.2)) :
    ∃ u v s t, Cross x y u v s t := by
  cases hp : x r e.1 with
  | true => exact peak_cross hx he hp hey
  | false =>
    have hy' : y r = exch (x r) e.1 e.2 := by rw [hey,setRow_apply]
    have he' : Active (y r) e := by rw [hy']; exact he.switch
    have hp' : y r e.1 = true := by rw [hy',exch_left,he.valley hp]
    have hey' : x = setRow y r (exch (y r) e.1 e.2) := by simp [hey]
    obtain ⟨u,v,s,t,h⟩ := peak_cross hy he' hp' hey'
    exact ⟨u,v,t,s,h.reverse hy⟩

theorem Before.switch (hx : Good x) (ux : UniquePath x) (hy : Good y) (uy : UniquePath y)
    (he : Active (x r) e) (hey : y = setRow x r (exch (x r) e.1 e.2))
    (ha : Live x a) (hb : Live x b) (hya : Live y a) (hyb : Live y b) :
    Before x a b ↔ Before y a b := by
  obtain ⟨_,_,_,_,h⟩ := switch_cross hx hy he hey
  exact ⟨h.preserve hx ux hy ha hya hyb,(h.reverse hx).preserve hy uy hx hya ha hb⟩

theorem finite_change (hx : Good x) (_ux : UniquePath x) (hy : Good y) (_uy : UniquePath y)
    (he : Active (x r) e) (hey : y = setRow x r (exch (x r) e.1 e.2)) :
    Set.Finite {i | ¬ (Live x i ↔ Live y i)} := by
  obtain ⟨_,_,_,_,h⟩ := switch_cross hx hy he hey
  exact h.finite_difference hx

end Noodle

