import Noodle.Gaps

namespace Noodle
open Finset
noncomputable section
open scoped Classical
variable {w u v : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

def Grows (w u : Row) (t : ℤ) := ∀ i j, i%2=t → RowFace w i j → RowFace u i j
def Merged (w u : Row) (t g : ℤ) :=
  Grows w u t ∧ ∀ i j, i%2=t → RowFace u i j → RowFace w i j ∨ RowFace u i g

theorem Grows.refl (w : Row) (t : ℤ) : Grows w w t := fun _ _ _ h => h
theorem Grows.trans (h : Grows w u t) (h' : Grows u v t) : Grows w v t :=
  fun i j hp hf => h' i j hp (h i j hp hf)
theorem Merged.refl (w : Row) (t g : ℤ) : Merged w w t g :=
  ⟨Grows.refl w t, fun _ _ _ h => .inl h⟩

theorem Merged.change (hm : Merged w u t g) (hf : RowFace u g a) : Merged w u t a := by
  refine ⟨hm.1,fun i j hp hij => ?_⟩
  rcases hm.2 i j hp hij with h|h
  · exact .inl h
  · exact .inr (h.trans hf)

theorem Merged.trans (h : Merged w u t g) (h' : Merged u v t g) : Merged w v t g := by
  refine ⟨h.1.trans h'.1,fun i j hp hij => ?_⟩
  rcases h'.2 i j hp hij with hu|hv
  · rcases h.2 i j hp hu with hw|hw
    · exact .inl hw
    · exact .inr (h'.1 _ _ hp hw)
  · exact .inr hv

theorem Grows.of_chords
    (hc : ∀ i j, i%2=t → Chord w i j → RowFace u i (j+1)) : Grows w u t := by
  suffices hh : ∀ a b, a%2=t → Dyck w a b → RowFace u a b by
    intro i j hp hf
    rcases hf with h|h
    · exact hh _ _ hp h
    · exact (hh _ _ (h.parity.trans hp) h).symm
  intro a b
  suffices hh : ∀ n : ℕ, ∀ l, (b-l).toNat ≤ n → l%2=t → Dyck w l b → RowFace u l b by
    exact hh _ a le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl hp hd
    have := hd.1
    rw [show b=l by omega]
    exact RowFace.refl ..
  | succ n ih =>
    intro l hl hp hd
    rcases hd.1.eq_or_lt with he|hlt
    · rw [he]; exact RowFace.refl ..
    obtain ⟨j,hj,hch,hr⟩ := hd.first hlt
    have := hch.lt
    exact (hc l j hp hch).trans (ih (j+1) (by omega) (hch.dyck.parity.symm.trans hp) hr)

theorem Merged.of_chords (hg : Grows w u t)
    (hc : ∀ i j, i%2=t → Chord u i j → RowFace w i (j+1) ∨ RowFace u i g) :
    Merged w u t g := by
  have hh {a b : ℤ} (hp : a%2=t) (hd : Dyck u a b) :
      RowFace w a b ∨ RowFace u a g := by
    by_cases h : RowFace u a g
    · exact .inr h
    left
    suffices hq : ∀ n : ℕ, ∀ l, (b-l).toNat ≤ n → l%2=t → Dyck u l b →
        ¬ RowFace u l g → RowFace w l b by
      exact hq _ a le_rfl hp hd h
    intro n
    induction n with
    | zero =>
      intro l hl hp hd _
      have := hd.1
      rw [show b=l by omega]
      exact RowFace.refl ..
    | succ n ih =>
      intro l hl hp hd hn
      rcases hd.1.eq_or_lt with he|hlt
      · rw [he]; exact RowFace.refl ..
      obtain ⟨j,hj,hch,hr⟩ := hd.first hlt
      have := hch.lt
      have hr' : ¬ RowFace u (j+1) g := fun h' => hn ((RowFace.trans (.inl hch.dyck)) h')
      exact ((hc _ _ hp hch).resolve_right hn).trans
        (ih _ (by omega) (hch.dyck.parity.symm.trans hp) hr hr')
  refine ⟨hg,?_⟩
  intro i j hp hf
  rcases hf with h|h
  · exact hh hp h
  rcases hh (h.parity.trans hp) h with h'|h'
  · exact .inl h'.symm
  · exact .inr (RowFace.trans (.inr h) h')

theorem Active.valley (h : Active w e) (hv : w e.1 = false) : w e.2 = true := by
  have := h.1
  cases hj : w e.2 <;> simp_all

theorem Active.peak (h : Active w e) (hp : w e.1 = true) : w e.2 = false :=
  (h.chord hp).2.1

theorem Active.parent_after (h : Active w e) (hp : w e.1 = true)
    (hc : Chord w i j) (hk : e.1 ∈ Noodle.kids w i j) :
    Chord (exch w e.1 e.2) i e.1 ∧ Chord (exch w e.1 e.2) e.2 j := by
  obtain ⟨l,hl,hch,hend⟩ := hc.child hk
  have he := h.chord hp
  have hu := hch.right_unique he
  subst l
  obtain ⟨hi,_,_,hpre⟩ := mem_kids.mp hk
  have ht := he.lt
  exact ⟨⟨by rw [exch_of_ne _ (by omega) (by omega),hc.1], by rw [exch_left,he.2.1],
    hpre.eqOn (fun a ha hb => (exch_of_ne w (by omega) (by omega)).symm)⟩,
    ⟨by rw [exch_right,hp],by rw [exch_of_ne _ (by omega) (by omega),hc.2.1],
    hend.eqOn (fun a ha hb => (exch_of_ne w (by omega) (by omega)).symm)⟩⟩

theorem Active.valley_grows (h : Active w e) (hv : w e.1 = false) :
    Grows w (exch w e.1 e.2) (e.1%2) := by
  apply Grows.of_chords
  intro i j hp hc
  have he := h.valley hv
  have hi : i ≠ e.1 := by intro hl; have := hc.1; rw [hl,hv] at this; contradiction
  have hj : j ≠ e.2 := by intro hl; have := hc.2.1; rw [hl,he] at this; contradiction
  have := h.parity
  have := hc.parity
  exact .inl (hc.persist h hi (by omega) (by omega) hj (by simp [hv])).dyck

theorem Active.peak_grows (h : Active w e) (hv : w e.1 = true) :
    Grows w (exch w e.1 e.2) (e.2%2) := by
  apply Grows.of_chords
  intro i j hp hc
  by_cases hk : e.1 ∈ Noodle.kids w i j
  · obtain ⟨hl,hr⟩ := h.parent_after hv hc hk
    exact .inl ((hl.dyck.append h.switch.2).append hr.dyck)
  have he := h.peak hv
  have hi : i ≠ e.2 := by intro hl; have := hc.1; rw [hl,he] at this; contradiction
  have hj : j ≠ e.1 := by intro hl; have := hc.2.1; rw [hl,hv] at this; contradiction
  have := h.parity
  have := hc.parity
  exact .inl (hc.persist h (by omega) hi hj (by omega) (by simp [hk])).dyck

theorem Active.valley_merge (h : Active w e) (hv : w e.1 = false) :
    Merged w (exch w e.1 e.2) (e.1%2) e.1 := by
  apply Merged.of_chords (h.valley_grows hv)
  intro i j hp hc
  have h1 : exch w e.1 e.2 e.1 = true := by rw [exch_left,h.valley hv]
  have h2 := h.switch.chord h1
  by_cases hi : i = e.1
  · rw [hi]; exact .inr (RowFace.refl ..)
  have hj : j ≠ e.2 := fun hh => hi (hc.left_unique (hh.symm ▸ h2))
  have hn : e.1 ∉ Noodle.kids (exch w e.1 e.2) i j := by
    intro hk
    have hd := (mem_kids.mp hk).2.2.2.parity
    omega
  have := h.parity
  have := hc.parity
  have hx := hc.persist h.switch hi (by omega) (by omega) hj (by simp [hn])
  rw [exch_exch] at hx
  exact .inl (.inl hx.dyck)

theorem Active.peak_merge (h : Active w e) (hv : w e.1 = true) :
    Merged w (exch w e.1 e.2) (e.2%2) (e.1+1) := by
  apply Merged.of_chords (h.peak_grows hv)
  intro i j hp hc
  have h1 : exch w e.1 e.2 e.1 = false := by rw [exch_left,h.peak hv]
  by_cases hi : i = e.2
  · rw [hi]; exact .inr (.inr h.switch.2)
  by_cases hj : j = e.1
  · subst j; exact .inr (.inl hc.dyck)
  have := h.parity
  have := hc.parity
  have hx := hc.persist h.switch (by omega) hi hj (by omega) (fun hh => Bool.false_ne_true (h1.symm.trans hh.2))
  rw [exch_exch] at hx
  exact .inl (.inl hx.dyck)

theorem Face.grows (hg : Grows w u t) (h1 : x r = w) (h2 : y = setRow x r u)
    (hf : Face x a b) (ha : a%2=t) : Face y a b := by
  subst y
  subst w
  induction hf with
  | rel i j h =>
    obtain ⟨s,h⟩ := h
    apply Face.of_row (r:=s)
    by_cases he : s=r
    · subst s; rw [setRow_apply]; exact hg _ _ ha h
    · rw [setRow_other _ _ he]; exact h
  | refl => exact Face.refl ..
  | symm i j h ih =>
    have hp := (show Face x i j from h).parity
    exact (ih (hp.trans ha)).symm
  | trans i j l h h' ih ih' =>
    have hp := (show Face x i j from h).parity
    exact (ih ha).trans (ih' (hp.symm.trans ha))

theorem LiveGap.grows (hg : Grows (x r) u t) (h : LiveGap x a) (ha : a%2=t) :
    LiveGap (setRow x r u) a :=
  h.mono (fun _ hf => Face.grows hg rfl rfl hf ha)

def Rewire (w u : Row) : Prop :=
  Relation.ReflTransGen (fun v v' => ∃ a b, v' = exch v a b) w u

theorem Rewire.refl (w : Row) : Rewire w w := Relation.ReflTransGen.refl
theorem Rewire.step (w : Row) (i j : ℤ) : Rewire w (exch w i j) :=
  Relation.ReflTransGen.single ⟨i,j,rfl⟩
theorem Rewire.trans (hw : Rewire w u) (hu : Rewire u v) : Rewire w v :=
  Relation.ReflTransGen.trans hw hu

theorem chord_dimer (h1 : w i = true) (h2 : w (i+1) = false) :
    Chord w i (i+1) := ⟨h1,h2,Dyck.refl ..⟩
theorem dimer_face (h1 : w i = true) (h2 : w (i+1) = false) :
    RowFace w i (i+2) := by rw [show i+2=i+1+1 by omega]; exact .inl (chord_dimer h1 h2).dyck

theorem GoodRow.merge_next (hw : GoodRow w) (a : ℤ) :
    ∃ v, Rewire w v ∧ Merged w v (a%2) a ∧ RowFace v a (a+2) := by
  cases h0 : w a <;> cases h1 : w (a+1)
  · obtain ⟨i,hc⟩ := hw.2.1 a h0
    have hl := hc.lt
    have hd : RowFace (exch w i a) a (a+2) :=
      dimer_face (by rw [exch_right, hc.1]) (by rw [exch_of_ne _ (by omega) (by omega),h1])
    have hm : Merged w (exch w i a) (a%2) (i+1) := hc.active.peak_merge hc.1
    have hg : RowFace (exch w i a) (i+1) a := .inl hc.active.switch.2
    exact ⟨_,Rewire.step w i a,hm.change hg,hd⟩
  · have h : Active w (a,a+1) := ⟨by simp [h0,h1],Dyck.refl ..⟩
    exact ⟨_,Rewire.step w a (a+1),h.valley_merge h0,
      dimer_face (by rw [exch_left,h1]) (by rw [exch_right,h0])⟩
  · exact ⟨w,Rewire.refl w,Merged.refl ..,dimer_face h0 h1⟩
  · obtain ⟨j,hc⟩ := hw.1 _ h1
    have hl := hc.lt
    have hd : RowFace (exch w (a+1) j) a (a+2) :=
      dimer_face (by rw [exch_of_ne _ (by omega) (by omega),h0]) (by rw [exch_left,hc.2.1])
    have hm : Merged w (exch w (a+1) j) (j%2) (a+1+1) := hc.active.peak_merge h1
    rw [show a+1+1=a+2 by omega] at hm
    have hp : j%2 = a%2 := by have := hc.parity; omega
    rw [hp] at hm
    exact ⟨_,Rewire.step w (a+1) j,hm.change hd.symm,hd⟩

theorem merge_right (hw : ∀ u, Rewire w u → GoodRow u)
    (h : a ≤ b) (hp : a%2=b%2) :
    ∃ v, Rewire w v ∧ Merged w v (a%2) a ∧ RowFace v a b := by
  suffices hh : ∀ n : ℕ, ∀ k, a ≤ k → (k-a).toNat ≤ n → a%2=k%2 →
      ∃ v, Rewire w v ∧ Merged w v (a%2) a ∧ RowFace v a k by
    exact hh _ b h le_rfl hp
  intro n
  induction n with
  | zero =>
    intro k hk hk' _
    rw [show k=a by omega]
    exact ⟨w,Rewire.refl w,Merged.refl ..,RowFace.refl ..⟩
  | succ n ih =>
    intro k hk hk' hpk
    by_cases he : k=a
    · subst k
      exact ⟨w,Rewire.refl w,Merged.refl ..,RowFace.refl ..⟩
    have hpp : a%2=(k-2)%2 := by omega
    obtain ⟨u,hwu,hmu,hfu⟩ := ih (k-2) (by omega) (by omega) hpp
    obtain ⟨v,huv,hmv,hfv⟩ := (hw u hwu).merge_next (k-2)
    rw [← hpp] at hmv
    rw [sub_add_cancel] at hfv
    have hv := hmv.1 _ _ rfl hfu
    exact ⟨v,hwu.trans huv,hmu.trans (hmv.change hv.symm),hv.trans hfv⟩

theorem merge_pair (hw : ∀ u, Rewire w u → GoodRow u)
    (hp : a%2=b%2) : ∃ v, Rewire w v ∧ Merged w v (a%2) a ∧ RowFace v a b := by
  rcases le_total a b with hl|hr
  · exact merge_right hw hl hp
  obtain ⟨v,hrw,hm,hf⟩ := merge_right hw hr hp.symm
  rw [← hp] at hm
  exact ⟨v,hrw,hm.change hf,hf.symm⟩

theorem merge_triple (hw : ∀ u, Rewire w u → GoodRow u)
    (hp : a%2=b%2) (hp' : a%2=c%2) :
    ∃ v, Rewire w v ∧ Merged w v (a%2) a ∧ RowFace v a b ∧ RowFace v a c := by
  obtain ⟨u,hwu,hm,hf⟩ := merge_pair hw hp
  obtain ⟨v,huv,hm',hf'⟩ := merge_pair (w:=u) (fun _ hu => hw _ (hwu.trans hu)) hp'
  exact ⟨v,hwu.trans huv,hm.trans hm',hm'.1 _ _ rfl hf,hf'⟩

end
end Noodle
