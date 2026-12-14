import Noodle.Splice

/-! Removing the links of one upper class and joining several infinite classes. -/
namespace Noodle
open Finset
noncomputable section
open scoped Classical
variable {w u v : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

abbrev Upper (x : Sample) := RowFace (x true)
def Avoid (x : Sample) (c : ℤ) := Relation.EqvGen (fun i j =>
  RowFace (x false) i j ∨ (Upper x i j ∧ ¬Upper x c i))
def Arm (x : Sample) (c i : ℤ) :=
  Upper x c i ∧ Set.Infinite {j | Avoid x c i j}
def Encounter (x : Sample) (c : ℤ) :=
  ∃ i j k, Arm x c i ∧ Arm x c j ∧ Arm x c k ∧
    ¬Avoid x c i j ∧ ¬Avoid x c i k ∧ ¬Avoid x c j k

def Two (x : Sample) (t : ℤ) :=
  ∃ a b, a%2=t ∧ b%2=t ∧ LiveGap x a ∧ LiveGap x b ∧ ¬Face x a b

theorem Avoid.low (c : ℤ) (h : RowFace (x false) i j) :
    Avoid x c i j := .rel _ _ (.inl h)
theorem Avoid.high (h : Upper x i j) (hn : ¬Upper x c i) :
    Avoid x c i j := .rel _ _ (.inr ⟨h,hn⟩)
theorem Avoid.refl (x : Sample) (c i : ℤ) : Avoid x c i i :=
  Relation.EqvGen.refl _
theorem Avoid.symm (h : Avoid x c i j) : Avoid x c j i := Relation.EqvGen.symm _ _ h
theorem Avoid.trans (h : Avoid x c i j) (h' : Avoid x c j k) : Avoid x c i k :=
  Relation.EqvGen.trans _ _ _ h h'

theorem Avoid.face (h : Avoid x c i j) : Face x i j := by
  induction h with
  | rel i j h =>
    rcases h with h|h
    · exact Face.of_row h
    · exact Face.of_row (r:=true) h.1
  | refl => exact Face.refl ..
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Avoid.change (h : Avoid x c i j) (hn : ¬Avoid x c i d) : Avoid x d i j := by
  induction h with
  | rel i j h =>
    rcases h with h|⟨h,hc⟩
    · exact Avoid.low _ h
    · exact Avoid.high h (fun hd => hn (Avoid.high hd.symm hc))
  | refl => exact Avoid.refl ..
  | symm i j hij ih =>
    exact (ih (fun h => hn ((Avoid.symm hij).trans h))).symm
  | trans i j k hij _ ih ih' =>
    exact (ih hn).trans (ih' (fun h => hn ((Avoid.trans hij) h)))

def Hits (x : Sample) (c i : ℤ) := ∃ k, Upper x c k ∧ Avoid x c i k

theorem Hits.of_upper (h : Upper x c i) : Hits x c i := ⟨i,h,Avoid.refl ..⟩
theorem Hits.move (h : Hits x c i) (h' : Avoid x c j i) : Hits x c j :=
  let ⟨k,hk,hik⟩ := h
  ⟨k,hk,h'.trans hik⟩

theorem Face.cut (h : Face x i j) (c : ℤ) :
    Avoid x c i j ∨ Hits x c i ∧ Hits x c j := by
  induction h with
  | rel i j h =>
    obtain ⟨r,h⟩ := h
    cases r
    · exact .inl (Avoid.low _ h)
    by_cases hc : Upper x c i
    · exact .inr ⟨Hits.of_upper hc,Hits.of_upper (hc.trans h)⟩
    · exact .inl (Avoid.high h hc)
  | refl => exact .inl (Avoid.refl ..)
  | symm i j _ ih =>
    rcases ih with h|⟨h,h'⟩
    · exact .inl h.symm
    · exact .inr ⟨h',h⟩
  | trans i j k _ _ ih ih' =>
    rcases ih with h|⟨h,h'⟩ <;> rcases ih' with f|⟨f,f'⟩
    · exact .inl (h.trans f)
    · exact .inr ⟨f.move h,f'⟩
    · exact .inr ⟨h,h'.move f.symm⟩
    · exact .inr ⟨h,f'⟩

theorem Face.hits (h : Face x c i) : Hits x c i := by
  rcases h.cut c with ha|hh
  · exact ⟨c,RowFace.refl ..,ha.symm⟩
  · exact hh.2

theorem Face.strand (h : Face x c i) (hcd : ¬Upper x c d) (hi : ¬Avoid x c i d) :
    Avoid x d i c := by
  obtain ⟨k,hk,hik⟩ := h.hits
  exact (hik.change hi).trans (Avoid.high hk.symm (fun hd => hcd (hk.trans hd.symm)))

theorem Avoid.before_merge (h : Avoid (setRow x true u) c i j)
    (hm : Merged (x true) u t c) (hi : i%2=t) : Face x i j := by
  induction h with
  | rel i j h =>
    rcases h with h|⟨h,hc⟩
    · rw [setRow_other _ _ Bool.false_ne_true] at h
      exact Face.of_row h
    · unfold Upper at h hc
      rw [setRow_apply] at h hc
      exact Face.of_row (r:=true) ((hm.2 i j hi h).resolve_right (fun hr => hc hr.symm))
  | refl => exact Face.refl ..
  | symm i j hij ih =>
    exact (ih ((Avoid.face hij).parity.trans hi)).symm
  | trans i j k hij _ ih ih' =>
    exact (ih hi).trans (ih' ((Avoid.face hij).parity.symm.trans hi))

theorem Face.before_merge (h : Face (setRow x true u) i j)
    (hm : Merged (x true) u t c) (hi : i%2=t)
    (hn : ¬Face (setRow x true u) c i) : Face x i j := by
  rcases h.cut c with ha|⟨⟨k,hk,hik⟩,_⟩
  · exact ha.before_merge hm hi
  · exact (hn ((Face.of_row (r:=true) hk).trans hik.face.symm)).elim

theorem LiveGap.before_merge (h : LiveGap (setRow x true u) i)
    (hm : Merged (x true) u t c) (hi : i%2=t)
    (hn : ¬Face (setRow x true u) c i) : LiveGap x i :=
  h.mono (fun _ hf => Face.before_merge hf hm hi hn)

theorem LiveGap.arm (h : LiveGap x a) (hm : Merged (x true) u t c)
    (hu : GoodRow u) (ha : a%2=t) (hc : RowFace u c a) :
    ∃ i, Arm (setRow x true u) c i ∧ Face x a i := by
  let y := setRow x true u
  have he : y true = u := setRow_apply ..
  have hf : Set.Finite {i | Upper y c i ∧ Face x a i} :=
    (hu.face_finite c).subset (fun i hi => by rw [← he]; exact hi.1)
  by_contra hn
  apply h
  have ht : ∀ i ∈ {i | Upper y c i ∧ Face x a i}, Set.Finite {j | Avoid y c i j} := by
    intro i hi
    exact Set.not_infinite.mp fun hi' => hn ⟨i,⟨hi.1,hi'⟩,hi.2⟩
  apply (hf.biUnion ht).subset
  intro j hj
  have hij : Face x a j := hj
  have hg : Face y c a := Face.of_row (r:=true) (by rw [he]; exact hc)
  obtain ⟨i,hi,hji⟩ := (hg.trans (Face.grows hm.1 rfl rfl hij ha)).hits
  exact Set.mem_iUnion₂.mpr ⟨i,⟨hi,hij.trans (hji.before_merge hm (hij.parity.symm.trans ha))⟩,
    hji.symm⟩

theorem separate_arms (hm : Merged (x true) u t c) (hp : a%2=t)
    (hi : Face x a i) (hj : Face x b j) (hn : ¬Face x a b) :
    ¬Avoid (setRow x true u) c i j :=
  fun h => hn (hi.trans ((h.before_merge hm (hi.parity.symm.trans hp)).trans hj.symm))

theorem make_encounter (ha : LiveGap x a) (hb : LiveGap x b) (hc : LiveGap x c)
    (hp : a%2=b%2) (hq : a%2=c%2)
    (hab : ¬Face x a b) (hac : ¬Face x a c) (hbc : ¬Face x b c)
    (hw : ∀ u, Rewire (x true) u → GoodRow u) :
    ∃ u, Rewire (x true) u ∧ Encounter (setRow x true u) a := by
  obtain ⟨u,hr,hm,hb',hc'⟩ := merge_triple hw hp hq
  have hu := hw u hr
  obtain ⟨i,hi,fi⟩ := ha.arm hm hu rfl (RowFace.refl ..)
  obtain ⟨j,hj,fj⟩ := hb.arm hm hu hp.symm hb'
  obtain ⟨k,hk,fk⟩ := hc.arm hm hu hq.symm hc'
  exact ⟨u,hr,i,j,k,hi,hj,hk,separate_arms hm rfl fi fj hab,
    separate_arms hm rfl fi fk hac,separate_arms hm hp.symm fj fk hbc⟩

/-- Two infinite classes surviving a merge of two old ones force a third old class. -/
theorem extra_class (hm : Merged (x true) u (a%2) a) (hf : RowFace u a b)
    (ht : Two (setRow x true u) (a%2)) :
    ∃ c, LiveGap x c ∧ a%2=c%2 ∧ ¬Face x a c ∧ ¬Face x b c := by
  let y := setRow x true u
  obtain ⟨i,j,hi,hj,hvi,hvj,hn⟩ := ht
  have : ∃ c, c%2=a%2 ∧ LiveGap y c ∧ ¬Face y a c := by
    by_cases h : Face y a i
    · exact ⟨j,hj,hvj,fun h' => hn (h.symm.trans h')⟩
    · exact ⟨i,hi,hvi,h⟩
  obtain ⟨c,hc,hvc,hac⟩ := this
  have hab : Face y a b := Face.of_row (r:=true) (by simp only [y,setRow_apply]; exact hf)
  exact ⟨c,hvc.before_merge hm hc hac,hc.symm,
    fun h => hac (Face.grows hm.1 rfl rfl h rfl),
    fun h => hac (hab.trans (Face.grows hm.1 rfl rfl h hf.parity.symm))⟩

theorem unique_of_stable
    (hw : ∀ u, Rewire (x true) u → GoodRow u)
    (hne : ∀ u, Rewire (x true) u → ∀ c, ¬Encounter (setRow x true u) c)
    (hs : ∀ u, Rewire (x true) u → ∀ t, Two x t → Two (setRow x true u) t) :
    UniqueGaps x := by
  intro a b hp ha hb
  by_contra hab
  obtain ⟨u,hr,hm,hf⟩ := merge_pair hw hp
  obtain ⟨c,hc,hq,hac,hbc⟩ := extra_class hm hf (hs u hr
    (a%2) ⟨a,b,rfl,hp.symm,ha,hb,hab⟩)
  obtain ⟨v,hv,he⟩ := make_encounter ha hb hc hp hq hab hac hbc hw
  exact hne _ hv _ he

end
end Noodle

