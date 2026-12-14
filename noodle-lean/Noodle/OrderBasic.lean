import Noodle.OrderInterface

/-! The directed order on an infinite component. Chord uniqueness gives
both forward and backward uniqueness of steps. A nontrivial directed
cycle traps its whole component in a finite union of finite tracks. -/
namespace Noodle
open Relation
variable {x : Sample} {a b c d : ℤ}

private theorem mate_unique {w : Row} (h : Chord w a b ∨ Chord w b a)
    (h' : Chord w a c ∨ Chord w c a) : b = c := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.right_unique h'
  · exact ((by decide : true ≠ false) (h.1.symm.trans h'.2.1)).elim
  · exact ((by decide : true ≠ false) (h'.1.symm.trans h.2.1)).elim
  · exact h.left_unique h'

theorem Step.right_unique (h : Step x a b) (h' : Step x a c) : b = c := by
  obtain ⟨r,hr,hc⟩ := h
  obtain ⟨s,hs,hd⟩ := h'
  have he := Bool.eq_iff_iff.mpr (hr.trans hs.symm)
  subst s
  exact mate_unique hc hd

theorem Step.parity (h : Step x a b) : a%2 ≠ b%2 := by
  obtain ⟨_,_,hc|hc⟩ := h
  · exact hc.parity
  · exact Ne.symm hc.parity

theorem Step.ne (h : Step x a b) : a ≠ b := by
  have := h.parity
  omega

theorem Step.left_unique (h : Step x a b) (h' : Step x c b) : a = c := by
  have hp := h.parity
  have hp' := h'.parity
  obtain ⟨r,hr,hc⟩ := h
  obtain ⟨s,hs,hd⟩ := h'
  have he : r = s :=
    Bool.eq_iff_iff.mpr (hr.trans ((show a%2 = 0 ↔ c%2 = 0 by omega).trans hs.symm))
  subst s
  exact mate_unique hc.symm hd.symm

theorem Step.exists_next (hx : Good x) (a : ℤ) : ∃ b, Step x a b := by
  let r := decide (a%2 = 0)
  have hr : r = true ↔ a%2 = 0 := decide_eq_true_iff
  cases h : x r a with
  | false =>
    obtain ⟨i,hi⟩ := (hx r).2.1 a h
    exact ⟨i,r,hr,Or.inr hi⟩
  | true =>
    obtain ⟨i,hi⟩ := (hx r).1 a h
    exact ⟨i,r,hr,Or.inl hi⟩

theorem Chord.oriented {r : Bool} (h : Chord (x r) a b) : Step x a b ∨ Step x b a := by
  by_cases hr : r = true ↔ a%2 = 0
  · exact Or.inl ⟨r,hr,Or.inl h⟩
  have := h.parity
  have hs : r = true ↔ b%2 = 0 := by
    cases r <;> simp only [Bool.false_eq_true, false_iff, true_iff] at hr ⊢ <;> omega
  exact Or.inr ⟨r,hs,Or.inr h⟩

theorem Step.conn (h : Step x a b) : Conn x a b := by
  obtain ⟨_,_,h|h⟩ := h
  · exact Conn.of_chord h
  · exact (Conn.of_chord h).symm

theorem Before.conn (h : Before x a b) : Conn x a b := by
  induction h with
  | refl => exact Conn.refl ..
  | tail _ hs ih => exact ih.trans (Step.conn hs)

theorem Before.live (h : Before x a b) (ha : Live x a) : Live x b := h.conn.live ha

theorem Before.cases_head (h : Before x a b) : a = b ∨ ∃ c, Step x a c ∧ Before x c b :=
  ReflTransGen.cases_head h

theorem Before.cases_tail (h : Before x a b) : b = a ∨ ∃ c, Before x a c ∧ Step x c b :=
  ReflTransGen.cases_tail h

theorem Before.after_step (h : Before x a b) (hs : Step x a c) (hne : a ≠ b) :
    Before x c b := by
  obtain ⟨d,hd,hdb⟩ := h.cases_head.resolve_left hne
  rwa [hs.right_unique hd]

theorem Before.common_source (h : Before x a b) (h' : Before x a c) :
    Before x b c ∨ Before x c b := by
  induction h with
  | refl => exact Or.inl h'
  | @tail j k hj hs ih =>
    rcases ih with hl|hr
    · rcases Before.cases_head hl with rfl|⟨d,hd,h'⟩
      · exact Or.inr (Step.before hs)
      · rw [Step.right_unique hs hd]
        exact Or.inl h'
    · exact Or.inr (Before.trans hr (Step.before hs))

theorem Before.common_target (h : Before x a b) (h' : Before x c b) :
    Before x a c ∨ Before x c a := by
  induction h with
  | refl => exact Or.inr h'
  | @tail j k hj hs ih =>
    rcases h'.cases_tail with rfl|⟨d,hd,hs'⟩
    · exact Or.inl (Before.trans hj (Step.before hs))
    rw [Step.left_unique hs' hs] at hd
    exact ih hd

theorem Before.total (_hx : Good x) (h : Conn x a b) : Before x a b ∨ Before x b a := by
  induction h with
  | rel i j hh =>
    obtain ⟨_,hc⟩ := hh
    exact hc.oriented.imp Step.before Step.before
  | refl => exact Or.inl (Before.refl ..)
  | symm _ _ _ ih => exact ih.symm
  | trans i j k _ _ ih ih' =>
    rcases ih with h|h <;> rcases ih' with h'|h'
    · exact Or.inl (h.trans h')
    · exact h.common_target h'
    · exact h.common_source h'
    · exact Or.inr (h'.trans h)

theorem Conn.invariant (h : Conn x a b) {P : ℤ → Prop}
    (hp : ∀ i j, Step x i j → (P i ↔ P j)) : P a ↔ P b := by
  induction h with
  | rel i j hh =>
    obtain ⟨_,hc⟩ := hh
    rcases hc.oriented with h|h
    · exact hp i j h
    · exact (hp j i h).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'


private structure Track (x : Sample) (a b : ℤ) (S : Set ℤ) : Prop where
  fin : S.Finite
  start : a ∈ S
  finish : b ∈ S
  next : ∀ i j, Step x i j → i ∈ S → i ≠ b → j ∈ S
  prev : ∀ i j, Step x i j → j ∈ S → j ≠ a → i ∈ S

private theorem Before.track (h : Before x a b) : ∃ S, Track x a b S := by
  induction h with
  | refl =>
    refine ⟨{a},Set.finite_singleton a,rfl,rfl,?_,?_⟩
    · exact fun _ _ _ hi hn => (hn hi).elim
    · exact fun _ _ _ hj hn => (hn hj).elim
  | @tail j k hj hs ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨insert k S,hS.fin.insert _,Or.inr hS.start,Or.inl rfl,?_,?_⟩
    · intro i l hi hil hne
      rcases hil with he|hmem
      · exact (hne he).elim
      by_cases he : i = j
      · subst i
        exact Or.inl (hi.right_unique hs)
      exact Or.inr (hS.next i l hi hmem he)
    · intro i l hi hil hne
      rcases hil with he|hmem
      · subst l
        exact Or.inr ((hi.left_unique hs).symm ▸ hS.finish)
      exact Or.inr (hS.prev i l hi hmem hne)

theorem Before.antisymm (_hx : Good x) (ha : Live x a) (h : Before x a b)
    (h' : Before x b a) : a = b := by
  by_contra hab
  obtain ⟨S,hS⟩ := h.track
  obtain ⟨T,hT⟩ := h'.track
  have inv : ∀ i j, Step x i j → (i ∈ S ∪ T ↔ j ∈ S ∪ T) := by
    intro i j hs
    constructor
    · rintro (hi|hi)
      · by_cases he : i = b
        · subst i
          exact Or.inr (hT.next _ _ hs hT.start (Ne.symm hab))
        exact Or.inl (hS.next _ _ hs hi he)
      · by_cases he : i = a
        · subst i
          exact Or.inl (hS.next _ _ hs hS.start hab)
        exact Or.inr (hT.next _ _ hs hi he)
    · rintro (hj|hj)
      · by_cases he : j = a
        · subst j
          exact Or.inr (hT.prev _ _ hs hT.finish hab)
        exact Or.inl (hS.prev _ _ hs hj he)
      · by_cases he : j = b
        · subst j
          exact Or.inl (hS.prev _ _ hs hS.finish (Ne.symm hab))
        exact Or.inr (hT.prev _ _ hs hj he)
  apply ha
  apply (hS.fin.union hT.fin).subset
  intro i hi
  exact ((show Conn x a i from hi).invariant inv).mp (Or.inl hS.start)

theorem Before.between (hx : Good x) (ha : Live x a) (b : ℤ) :
    Set.Finite {k | Before x a k ∧ Before x k b} := by
  by_cases hab : Before x a b
  · induction hab with
    | refl =>
      apply (Set.finite_singleton a).subset
      rintro k ⟨hak,hka⟩
      exact (Before.antisymm hx ha hak hka).symm
    | @tail j k hj hs ih =>
      apply (ih.insert k).subset
      rintro i ⟨hai,hik⟩
      rcases Before.cases_tail hik with he|⟨d,hid,hdk⟩
      · exact Or.inl he.symm
      · rw [Step.left_unique hdk hs] at hid
        exact Or.inr ⟨hai,hid⟩
  apply (Set.finite_empty (α := ℤ)).subset
  rintro k ⟨hak,hkb⟩
  exact (hab (Before.trans hak hkb)).elim

/-- On a finite component, every directed edge has a directed return
path. Restrict the successor map to the finite forward orbit. -/
theorem Step.finite_return (hx : Good x) (ha : ¬ Live x a) (h : Step x a b) :
    Before x b a := by
  let S := {i | Before x b i}
  have hfin : S.Finite := by
    apply (Set.not_infinite.mp ha).subset
    exact fun i hi => h.conn.trans (Before.conn hi)
  let : Finite ↥S := hfin.to_subtype
  let φ : ↥S → ↥S := fun i =>
    ⟨(Step.exists_next hx i.val).choose,
      Before.trans i.property (Step.before (Step.exists_next hx i.val).choose_spec)⟩
  have hφ (i : ↥S) : Step x i.val (φ i).val := (Step.exists_next hx i.val).choose_spec
  have hinj : Function.Injective φ := by
    intro i j he
    apply Subtype.ext
    apply (hφ i).left_unique
    rw [he]
    exact hφ j
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj ⟨b,Before.refl x b⟩
  have hs := hφ i
  rw [hi] at hs
  rw [h.left_unique hs]
  exact i.property

end Noodle

