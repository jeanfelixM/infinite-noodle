import Noodle.Encounter
import Mathlib.Data.Finset.Max
/-! An upper-class encounter is charged to the boundary of any enclosing window. -/
namespace Noodle
open Finset
noncomputable section
open scoped Classical
variable {w u v : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

variable {I B T : Finset ℤ}

private theorem preserve_strict {m s t : Finset ℤ}
    (hs : Disjoint m s ∨ m ⊂ s) (ht : Disjoint m t ∨ m ⊂ t)
    (hst : s ⊂ t) (ha : a ∈ m) (hb : b ∈ m) (hba : b ≠ a) :
    s.erase a ⊂ t.erase a := by
  apply (ssubset_iff_of_subset (erase_subset_erase a hst.1)).mpr
  obtain ⟨i,hi,hi'⟩ := exists_of_ssubset hst
  by_cases h : i=a
  · subst i
    have h1 := hs.resolve_right (fun hs' => hi' (hs'.1 ha))
    have h2 := ht.resolve_left (fun ht' => disjoint_left.mp ht' ha hi)
    exact ⟨b,mem_erase.mpr ⟨hba,h2.1 hb⟩,fun h => disjoint_left.mp h1 hb (mem_erase.mp h).2⟩
  · exact ⟨i,mem_erase.mpr ⟨h,hi⟩,fun h' => hi' (mem_erase.mp h').2⟩

theorem laminar_card (S : ℤ → Finset ℤ)
    (hb : ∀ c ∈ T, S c ⊆ B)
    (hs : ∀ c ∈ T, 1 < (S c).card)
    (hl : ∀ c ∈ T, ∀ d ∈ T, c ≠ d → Disjoint (S c) (S d) ∨ S c ⊂ S d ∨ S d ⊂ S c) :
    T.card ≤ B.card := by
  induction T using Finset.strongInductionOn generalizing B S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨c,hc,hmin⟩ := exists_min_image T (fun d => (S d).card) h
    obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp (hs c hc)
    have hbase (d : ℤ) (hd : d ∈ T.erase c) : Disjoint (S c) (S d) ∨ S c ⊂ S d := by
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      exact (hl c hc d hd hne.symm).imp_right (fun h => h.resolve_right
        (fun h' => (not_lt.mpr (hmin d hd)) (card_lt_card h')))
    have hrest : (T.erase c).card ≤ (B.erase a).card := by
      apply ih _ (erase_ssubset hc) (B:=B.erase a) (S:=fun d => (S d).erase a)
      · intro d hd
        exact erase_subset_erase _ (hb d (mem_erase.mp hd).2)
      · intro d hd
        by_cases HH : a ∈ S d
        · have hv := (hbase d hd).resolve_left (fun h' => disjoint_left.mp h' ha HH)
          have ht := card_lt_card hv
          have := hs c hc
          rw [card_erase_of_mem HH]; omega
        · rw [erase_eq_of_notMem HH]
          exact hs d (mem_erase.mp hd).2
      · intro d hd e he hne
        rcases hl d (mem_erase.mp hd).2 e (mem_erase.mp he).2 hne with h|h|h
        · exact .inl (Disjoint.mono (erase_subset ..) (erase_subset ..) h)
        · exact .inr (.inl (preserve_strict (hbase d hd) (hbase e he) h ha hb' hab.symm))
        · exact .inr (.inr (preserve_strict (hbase e he) (hbase d hd) h ha hb' hab.symm))
    have hB := card_pos.mpr (show B.Nonempty from ⟨a,hb c hc ha⟩)
    rw [card_erase_of_mem hc,card_erase_of_mem (hb c hc ha)] at hrest
    omega

def Rim (x : Sample) (I : Finset ℤ) :=
  I.filter (fun i => ∃ r : Bool, ∃ j, RowFace (x r) i j ∧ j ∉ I)
def Inside (x : Sample) (I : Finset ℤ) (c : ℤ) :=
  ∀ i, Upper x c i → i ∈ I

theorem Avoid.exit (h : Avoid x c i j) (hi : i ∈ I) (hj : j ∉ I) :
    ∃ b ∈ Rim x I, Avoid x c i b := by
  by_contra hn
  suffices hh : ∀ m n, Avoid x c m n → Avoid x c i m → (m ∈ I ↔ n ∈ I) by
    exact hj ((hh _ _ h (Avoid.refl ..)).mp hi)
  have cross (m n : ℤ) (s : Bool) (h : RowFace (x s) m n)
      (hm : Avoid x c i m) (hm' : m ∈ I) : n ∈ I := by
    by_contra he
    exact hn ⟨m,mem_filter.mpr ⟨hm',s,n,h,he⟩,hm⟩
  intro m n hav
  induction hav with
  | rel l r h =>
    intro h1
    have hl := h1.trans (.rel _ _ h)
    rcases h with h|⟨h,_⟩
    · exact ⟨cross _ _ false h h1,cross _ _ false h.symm hl⟩
    · exact ⟨cross _ _ true h h1,cross _ _ true h.symm hl⟩
  | refl => exact fun _ => Iff.rfl
  | symm l r h ih =>
    exact fun h' => (ih (h'.trans (Avoid.symm h))).symm
  | trans l r s h _ ih ih' =>
    exact fun h' => (ih h').trans (ih' (h'.trans h))

theorem Arm.exit (h : Arm x c i) (hi : Inside x I c) :
    ∃ b ∈ Rim x I, Avoid x c i b := by
  obtain ⟨j,hj,hj'⟩ := h.2.exists_notMem_finset I
  exact Avoid.exit hj (hi _ h.1) hj'

def baseGap (x : Sample) (c : ℤ) :=
  (show {i | Face x c i}.Nonempty from ⟨c,Face.refl ..⟩).some

theorem baseGap_face (x : Sample) (c : ℤ) : Face x c (baseGap x c) :=
  (show {i | Face x c i}.Nonempty from ⟨c,Face.refl ..⟩).some_mem

theorem Face.base_eq (h : Face x c d) : baseGap x c = baseGap x d := by
  have he : {i | Face x c i} = {i | Face x d i} := by
    ext a
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  unfold baseGap
  congr 1

def Sector (x : Sample) (I : Finset ℤ) (c : ℤ) :=
  (Rim x I).filter (fun i => Face x c i ∧ ¬Avoid x c i (baseGap x c))

theorem mem_sector : i ∈ Sector x I c ↔
    i ∈ Rim x I ∧ Face x c i ∧ ¬Avoid x c i (baseGap x c) := mem_filter

theorem Encounter.sector (h : Encounter x c) (hi : Inside x I c) :
    ∃ a ∈ Sector x I c, ∃ b ∈ Sector x I c, ¬Avoid x c a b := by
  obtain ⟨i,j,k,h1,h2,h3,hn1,hn2,hn3⟩ := h
  have two : ∃ a b, Arm x c a ∧ Arm x c b ∧ ¬Avoid x c a b ∧
      ¬Avoid x c a (baseGap x c) ∧ ¬Avoid x c b (baseGap x c) := by
    by_cases hr : Avoid x c i (baseGap x c)
    · exact ⟨j,k,h2,h3,hn3,fun h => hn1 (hr.trans h.symm),fun h => hn2 (hr.trans h.symm)⟩
    by_cases hr' : Avoid x c j (baseGap x c)
    · exact ⟨i,k,h1,h3,hn2,hr,fun h => hn3 (hr'.trans h.symm)⟩
    · exact ⟨i,j,h1,h2,hn1,hr,hr'⟩
  obtain ⟨p,q,hp,hq,hpq,np,nq⟩ := two
  obtain ⟨a,ha,hpa⟩ := hp.exit hi
  obtain ⟨b,hb,hqb⟩ := hq.exit hi
  exact ⟨a,mem_sector.mpr ⟨ha,(Face.of_row (r:=true) hp.1).trans hpa.face,
    fun hr => np (hpa.trans hr)⟩,b,
    mem_sector.mpr ⟨hb,(Face.of_row (r:=true) hq.1).trans hqb.face,
    fun hr => nq (hqb.trans hr)⟩,fun h => hpq (hpa.trans (h.trans hqb.symm))⟩

theorem sector_sub (h : Face x c d) (hcd : ¬Upper x c d)
    (hn : ¬Avoid x c (baseGap x c) d) (hj : j ∈ Sector x I d) :
    j ∈ Sector x I c ∧ Avoid x c j d := by
  obtain ⟨hb,hf,hj⟩ := mem_sector.mp hj
  rw [← h.base_eq] at hj
  have hc := h.trans hf
  have hav : Avoid x c j d := by
    by_contra ht
    exact hj ((hc.strand hcd ht).trans ((baseGap_face x c).strand hcd hn).symm)
  exact ⟨mem_sector.mpr ⟨hb,hc,fun h' => hn (h'.symm.trans hav)⟩,hav⟩

theorem Encounter.sector_strict (he : Encounter x c) (hi : Inside x I c)
    (h : Face x c d) (hcd : ¬Upper x c d) (hn : ¬Avoid x c (baseGap x c) d) :
    Sector x I d ⊂ Sector x I c := by
  refine ⟨fun _ hj => (sector_sub h hcd hn hj).1,fun hs => ?_⟩
  obtain ⟨a,ha,b,hb,hab⟩ := he.sector hi
  exact hab ((sector_sub h hcd hn (hs ha)).2.trans (sector_sub h hcd hn (hs hb)).2.symm)

theorem sectors_laminar (he : Encounter x c) (hi : Inside x I c)
    (he' : Encounter x d) (hi' : Inside x I d) (hcd : ¬Upper x c d) :
    Disjoint (Sector x I c) (Sector x I d) ∨ Sector x I c ⊂ Sector x I d ∨
      Sector x I d ⊂ Sector x I c := by
  by_cases hd : Disjoint (Sector x I c) (Sector x I d)
  · exact .inl hd
  obtain ⟨i,hi1,hi2⟩ := not_disjoint_iff.mp hd
  obtain ⟨_,hf1,hn1⟩ := mem_sector.mp hi1
  obtain ⟨_,hf2,hn2⟩ := mem_sector.mp hi2
  have h := hf1.trans hf2.symm
  by_cases hv : Avoid x c (baseGap x c) d
  · have hs := hf1.strand hcd (fun ha => hn1 (ha.trans hv.symm))
    exact .inr (.inl (he'.sector_strict hi' h.symm (fun h => hcd h.symm)
      (fun hv' => hn2 (hs.trans hv'.symm))))
  · exact .inr (.inr (he.sector_strict hi h hcd hv))

theorem encounter_bound (ht : ∀ c ∈ T, Encounter x c ∧ Inside x I c)
    (hd : ∀ c ∈ T, ∀ d ∈ T, c ≠ d → ¬Upper x c d) :
    T.card ≤ (Rim x I).card := by
  apply laminar_card (Sector x I)
  · exact fun _ _ _ h => (mem_sector.mp h).1
  · intro c hc
    obtain ⟨he,hi⟩ := ht c hc
    obtain ⟨a,ha,b,hb,hn⟩ := he.sector hi
    exact one_lt_card.mpr ⟨a,ha,b,hb,fun h => hn (by rw [h]; exact Avoid.refl ..)⟩
  · exact fun c hc d hd' h => sectors_laminar (ht c hc).1 (ht c hc).2
      (ht d hd').1 (ht d hd').2 (hd c hc d hd' h)

def Chief (x : Sample) (c : ℤ) := ∀ i, Upper x c i → c ≤ i
def Witness (x : Sample) (R c : ℤ) :=
  Encounter x c ∧ Chief x c ∧ Inside x (Icc (c-R) (c+R)) c

theorem Encounter.chief (h : Encounter x c) (hw : GoodRow (x true)) :
    ∃ d, ∃ R : ℕ, Witness x R d := by
  have hu := hw.face_finite c
  have hs : hu.toFinset.Nonempty := ⟨c,(Set.Finite.mem_toFinset hu).mpr (RowFace.refl ..)⟩
  let d := hu.toFinset.min' hs
  have hd' (i : ℤ) (hi : RowFace (x true) c i) : d ≤ i :=
    min'_le _ _ ((Set.Finite.mem_toFinset hu).mpr hi)
  have hc : Upper x c d := (Set.Finite.mem_toFinset hu).mp (min'_mem _ hs)
  have hr : ∀ i, Upper x c i ↔ Upper x d i :=
    fun i => ⟨fun f => hc.symm.trans f,fun f => hc.trans f⟩
  have hh : Avoid x c = Avoid x d := by
    unfold Avoid
    simp_rw [hr]
  have he : Encounter x d := by
    unfold Encounter Arm at h ⊢
    simp_rw [hr,hh] at h
    exact h
  obtain ⟨b,hb⟩ := hu.bddAbove
  refine ⟨d,(b-d).toNat,he,fun i hi => hd' _ ((hr i).mpr hi),?_⟩
  intro i hi
  have hj := (hr i).mpr hi
  have := hd' i hj
  have : i ≤ b := hb hj
  exact mem_Icc.mpr (by omega)

theorem witness_bound (x : Sample) (R n : ℕ) :
    ((Icc (-(n:ℤ)) n).filter (Witness x R)).card ≤
      (Rim x (Icc (-(n:ℤ)-R) ((n:ℤ)+R))).card := by
  apply encounter_bound
  · intro c hc
    obtain ⟨hc,he,_,hi⟩ := mem_filter.mp hc
    have := mem_Icc.mp hc
    exact ⟨he,fun i h => mem_Icc.mpr (by have := mem_Icc.mp (hi _ h); omega)⟩
  · intro c hc d hd hne h
    have h1 := (mem_filter.mp hc).2.2.1 d h
    have h2 := (mem_filter.mp hd).2.2.1 c h.symm
    omega

end
end Noodle

