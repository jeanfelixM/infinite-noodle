import Noodle.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Noodle
open Finset
noncomputable section
variable {w u : Row} {i j k a b c d : ℤ} {C : Finset Row} {I : Finset ℤ}

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl

theorem flip_apply (w : Row) (i j : ℤ) :
    flip w i j = if j=i then !w i else w j := Function.update_apply ..

@[simp] theorem flip_at (w : Row) (i : ℤ) : flip w i i = !w i := by
  simp [flip_apply]

@[simp] theorem flip_of_ne (w : Row) (h : j ≠ i) : flip w i j = w j := by
  simp [flip_apply,h]

@[simp] theorem flip_flip (w : Row) (i : ℤ) : flip (flip w i) i = w := by
  funext k
  by_cases hk : k = i
  · subst k; simp
  · simp [hk]

theorem flip_comm (w : Row) (i j : ℤ) : flip (flip w i) j = flip (flip w j) i := by
  funext k
  by_cases hij : i = j
  · subst i; rfl
  by_cases h : k = i
  · subst k; simp [hij]
  by_cases h' : k = j
  · subst k; simp [Ne.symm hij]
  simp [h,h']

theorem exch_apply (w : Row) (i j k : ℤ) :
    exch w i j k = if k=i then w j else if k=j then w i else w k := by
  simp only [exch, Function.comp_apply, Equiv.swap_apply_def, apply_ite w]

@[simp] theorem exch_left (w : Row) (i j : ℤ) : exch w i j i = w j := by
  simp [exch]

@[simp] theorem exch_right (w : Row) (i j : ℤ) : exch w i j j = w i := by
  simp [exch]

@[simp] theorem exch_of_ne (w : Row) (h : k ≠ i) (h' : k ≠ j) :
    exch w i j k = w k := by simp [exch_apply,h,h']

@[simp] theorem exch_exch (w : Row) (i j : ℤ) : exch (exch w i j) i j = w := by
  funext k; simp [exch]

theorem exch_comm (w : Row) (i j : ℤ) : exch w i j = exch w j i := by
  simp only [exch, Equiv.swap_comm i j]

theorem exch_of_eq (h : w i = w j) : exch w i j = w := by
  funext k
  by_cases hki : k = i
  · subst k; simp [h]
  by_cases hkj : k = j
  · subst k; simp [h]
  simp [hki,hkj]

theorem exch_of_diff (h : w i ≠ w j) : exch w i j = flip (flip w i) j := by
  have hij : i ≠ j := by intro hh; subst i; contradiction
  funext k
  by_cases hki : k = i
  · subst k; simp [hij]; cases hv : w i <;> cases ht : w j <;> simp_all
  by_cases hkj : k = j
  · subst k; simp [Ne.symm hij]; cases hv : w i <;> cases ht : w j <;> simp_all
  simp [hki,hkj]

theorem ClosedCube.exch_mem (hC : ClosedCube C I) (hw : w ∈ C)
    (hi : i ∈ I) (hj : j ∈ I) : exch w i j ∈ C := by
  by_cases h : w i = w j
  · rwa [exch_of_eq h]
  rw [exch_of_diff h]
  exact hC _ (hC w hw _ hi) _ hj

theorem ClosedCube.sum_flip (hC : ClosedCube C I) (hi : i ∈ I) (f : Row → ℝ) :
    (∑ w ∈ C, f (flip w i)) = ∑ w ∈ C, f w :=
  sum_nbij' (fun w => flip w i) (fun w => flip w i) (fun w hw => hC w hw i hi)
    (fun w hw => hC w hw i hi) (fun w _ => flip_flip w i) (fun w _ => flip_flip w i)
    (fun _ _ => rfl)

theorem ClosedCube.sum_exch (hC : ClosedCube C I) (hi : i ∈ I) (hj : j ∈ I) (f : Row → ℝ) :
    (∑ w ∈ C, f (exch w i j)) = ∑ w ∈ C, f w :=
  sum_nbij' (fun w => exch w i j) (fun w => exch w i j)
    (fun _ hw => hC.exch_mem hw hi hj) (fun _ hw => hC.exch_mem hw hi hj)
    (fun w _ => exch_exch w i j) (fun w _ => exch_exch w i j) (fun _ _ => rfl)

@[simp] theorem inc_self (w : Row) (a : ℤ) : inc w a a = 0 := by simp [inc]

@[simp] theorem inc_one (w : Row) (a : ℤ) : inc w a (a+1) = sign (w a) := by
  have hs : Ico a (a+1) = {a} := by ext i; simp; omega
  simp [inc, hs]

theorem inc_split (w : Row) (hab : a ≤ b) (hbc : b ≤ c) :
    inc w a c = inc w a b + inc w b c := by
  have hu : Ico a c = Ico a b ∪ Ico b c := by ext i; simp; omega
  have hd : Disjoint (Ico a b) (Ico b c) := by
    refine disjoint_left.2 ?_
    intro i hi hu'
    simp only [mem_Ico] at hi hu'
    omega
  unfold inc
  rw [hu, sum_union hd]

theorem inc_succ_right (w : Row) (h : a ≤ b) :
    inc w a (b+1) = inc w a b + sign (w b) := by
  rw [inc_split w h (show b ≤ b+1 by omega), inc_one]

theorem inc_succ_left (w : Row) (h : a < b) :
    inc w a b = sign (w a) + inc w (a+1) b := by
  rw [inc_split w (show a ≤ a+1 by omega) (show a+1 ≤ b by omega), inc_one]

theorem inc_eqOn (he : ∀ i, a ≤ i → i < b → w i = u i) :
    inc w a b = inc u a b := by
  unfold inc
  apply sum_congr rfl
  intro i hi
  rw [he i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]

theorem Dyck.refl (w : Row) (i : ℤ) : Dyck w i i := by
  refine ⟨le_rfl, inc_self .., ?_⟩
  intro k hk hk'
  rw [show k = i by omega, inc_self]

theorem Dyck.append (h : Dyck w a b) (h' : Dyck w b c) : Dyck w a c := by
  refine ⟨h.1.trans h'.1, ?_, ?_⟩
  · rw [inc_split w h.1 h'.1, h.2.1, h'.2.1, add_zero]
  intro k hk hk'
  rcases le_total k b with hl|hr
  · exact h.2.2 k hk hl
  · rw [inc_split w h.1 hr, h.2.1, zero_add]
    exact h'.2.2 k hr hk'

theorem Dyck.drop_left (h : Dyck w a c) (h' : Dyck w a b) (hbc : b ≤ c) :
    Dyck w b c := by
  refine ⟨hbc, ?_, ?_⟩
  · have hh := h.2.1
    rwa [inc_split w h'.1 hbc,h'.2.1,zero_add] at hh
  intro k hk hk'
  have hh := h.2.2 k (h'.1.trans hk) hk'
  rwa [inc_split w h'.1 hk,h'.2.1,zero_add] at hh

theorem Dyck.drop_right (h : Dyck w a c) (h' : Dyck w b c) (hab : a ≤ b) :
    Dyck w a b := by
  refine ⟨hab, ?_, fun k hk hk' => h.2.2 k hk (hk'.trans h'.1)⟩
  have hh := h.2.1
  rwa [inc_split w hab h'.1,h'.2.1,add_zero] at hh

theorem Dyck.eqOn (h : Dyck w a b) (he : ∀ i, a ≤ i → i < b → w i = u i) :
    Dyck u a b := by
  refine ⟨h.1, (inc_eqOn he).symm.trans h.2.1, ?_⟩
  intro k hk hk'
  rw [← inc_eqOn (b:=k) (fun i hi hi' => he i hi (hi'.trans_le hk'))]
  exact h.2.2 k hk hk'

theorem Chord.eqOn (h : Chord w a b) (he : ∀ i, a ≤ i → i ≤ b → w i = u i) :
    Chord u a b := by
  have hl := h.2.2.1
  exact ⟨(he a le_rfl (by omega)).symm.trans h.1, (he b (by omega) le_rfl).symm.trans h.2.1,
    h.2.2.eqOn (fun i h1 h2 => he i (by omega) h2.le)⟩

theorem Chord.lt (h : Chord w i j) : i < j := by have := h.2.2.1; omega

theorem Chord.positive (h : Chord w a b) (hl : a < k) (hr : k ≤ b) :
    0 < inc w a k := by
  rw [inc_succ_left w hl, h.1, sign_true]
  have := h.2.2.2.2 k (by omega) hr
  omega

theorem Chord.dyck (h : Chord w i j) : Dyck w i (j+1) := by
  have hl := h.lt
  have hz : inc w i (j+1) = 0 := by
    rw [inc_succ_right w hl.le, h.2.1, sign_false, inc_succ_left w hl, h.1,
      sign_true, h.2.2.2.1]
    decide
  refine ⟨by omega, hz, ?_⟩
  intro k hk hk'
  rcases eq_or_lt_of_le hk with he|hl'
  · subst k; simp
  by_cases he : k = j+1
  · rw [he,hz]
  exact (h.positive hl' (by omega)).le

theorem Chord.no_prefix (h : Chord w a b) {s : ℤ} (hl : a < s) (hr : s ≤ b) :
    ¬ Dyck w a s := fun hh => (h.positive hl hr).ne' hh.2.1

theorem Chord.right_unique (h : Chord w a b) (h' : Chord w a c) : b = c := by
  rcases lt_trichotomy b c with lt|eq|gt
  · exact (h'.no_prefix (by have := h.lt; omega) (by omega) h.dyck).elim
  · exact eq
  · exact (h.no_prefix (by have := h'.lt; omega) (by omega) h'.dyck).elim

theorem Chord.left_unique (h : Chord w a b) (h' : Chord w c b) : a = c := by
  rcases lt_trichotomy a c with lt|eq|gt
  · exact (h.no_prefix lt h'.lt.le (h.dyck.drop_right h'.dyck lt.le)).elim
  · exact eq
  · exact (h'.no_prefix gt h.lt.le (h'.dyck.drop_right h.dyck gt.le)).elim

/-- All opening and closing partners exist, as do all parents. -/
def GoodRow (w : Row) : Prop :=
  (∀ a, w a = true → ∃ b, Chord w a b) ∧
  (∀ b, w b = false → ∃ a, Chord w a b) ∧
  (∀ a b, Chord w a b → ∃ i j, Chord w i j ∧ a ∈ kids w i j)

theorem chord_iff_return : Chord w a b ↔
    a < b ∧ inc w a (b+1) = 0 ∧ ∀ k, a < k → k ≤ b → 0 < inc w a k := by
  constructor
  · intro h
    exact ⟨h.lt,h.dyck.2.1,fun k h1 h2 => h.positive h1 h2⟩
  rintro ⟨hab,hz,hpos⟩
  have ha := hpos (a+1) (by omega) (by omega)
  rw [inc_one] at ha
  have hua : w a = true := by cases hwa : w a <;> simp_all
  have hb := hpos b hab le_rfl
  rw [inc_succ_right w hab.le] at hz
  have hub : w b = false := by
    cases hwb : w b
    · rfl
    · rw [hwb, sign_true] at hz; omega
  rw [hub,sign_false,inc_succ_left w hab,hua,sign_true] at hz
  refine ⟨hua,hub,by omega,by omega,?_⟩
  intro k hk hk'
  have hak : a < k := by omega
  have hn := hpos k hak hk'
  rw [inc_succ_left w hak,hua,sign_true] at hn
  omega

theorem Dyck.first (h : Dyck w a b) (hlt : a < b) :
    ∃ j, j < b ∧ Chord w a j ∧ Dyck w (j+1) b := by
  let s := (Ioc a b).filter (fun k => inc w a k = 0)
  have hs : s.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt,le_rfl⟩,h.2.1⟩⟩
  let k := s.min' hs
  obtain ⟨hmem,hk⟩ := mem_filter.mp (s.min'_mem hs)
  have hak : a < k := (mem_Ioc.mp hmem).1
  have hkb : k ≤ b := (mem_Ioc.mp hmem).2
  have hch : Chord w a (k-1) := by
    have hpos : ∀ l, a < l → l < k → 0 < inc w a l := by
      intro l ha hl
      have hh := h.2.2 l ha.le (by omega)
      by_contra hn
      have hls : l ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha, by omega⟩, by omega⟩
      exact (not_le.mpr hl) (s.min'_le l hls)
    have hgap : a+1 < k := by
      by_contra hn
      have he : inc w a k = 0 := hk
      rw [show k = a+1 by omega,inc_one] at he
      cases heq : w a <;> simp [heq] at he
    rw [chord_iff_return]
    refine ⟨by omega,?_,fun l hl hl' => hpos l hl (by omega)⟩
    rw [sub_add_cancel]
    exact hk
  exact ⟨k-1, by omega, hch, h.drop_left hch.dyck (by omega)⟩

theorem Dyck.opening (h : Dyck w a b) (hlt : a < b) : w a = true := by
  obtain ⟨_,_,hc,_⟩ := h.first hlt
  exact hc.1

theorem mem_kids : i ∈ kids w a b ↔ a < i ∧ i < b ∧ w i = true ∧ Dyck w (a+1) i := by
  simp [kids, and_assoc]

theorem Chord.child (h : Chord w a b) (hi : i ∈ kids w a b) :
    ∃ j, j < b ∧ Chord w i j ∧ Dyck w (j+1) b := by
  obtain ⟨_,hib,_,hd⟩ := mem_kids.mp hi
  exact (h.2.2.drop_left hd hib.le).first hib

theorem Chord.no_cross (h : Chord w a b) (h' : Chord w c d)
    (hl : a < c) (hr : c ≤ b) : d < b := by
  have h1 := h.positive hl hr
  have ht := h'.lt
  by_contra hn
  have h2 := h'.dyck.2.2 (b+1) (by omega) (by omega)
  have h3 := h.dyck.2.1
  rw [inc_split w hl.le (show c ≤ b+1 by omega)] at h3
  omega

theorem immediate_parent_unique (h : Chord w a b) (h' : Chord w c d)
    (hi : i ∈ kids w a b) (hi' : i ∈ kids w c d) : a = c ∧ b = d := by
  obtain ⟨hai,hib,_,hd⟩ := mem_kids.mp hi
  obtain ⟨hci,hid,_,hd'⟩ := mem_kids.mp hi'
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | hEq | hgt
    · have hp := h'.positive hci hid.le
      have hs := hd.2.1
      rw [inc_split w (show a+1 ≤ c by omega) hci.le] at hs
      have := hd.2.2 c (by omega) hci.le
      omega
    · exact hEq
    · have hp := h.positive hai hib.le
      have hs := hd'.2.1
      rw [inc_split w (show c+1 ≤ a by omega) hai.le] at hs
      have := hd'.2.2 a (by omega) hai.le
      omega
  subst c
  exact ⟨rfl,h.right_unique h'⟩

theorem inc_parity (w : Row) (h : a ≤ b) :
    inc w a b % 2 = (b-a)%2 := by
  induction b using Int.inductionOn' (b:=a) with
  | zero => simp
  | succ k hk ih =>
    rw [inc_succ_right w hk]
    specialize ih hk
    cases he : w k <;> simp only [sign_true,sign_false] <;> omega
  | pred k hk => omega

theorem Dyck.parity (h : Dyck w a b) : a%2=b%2 := by
  have hp := inc_parity w h.1
  rw [h.2.1] at hp
  omega

theorem Chord.parity (h : Chord w a b) : a%2≠b%2 := by
  have := h.dyck.parity; omega

theorem Dyck.closed (h : Dyck w a b) (hi : a ≤ i) (hi' : i < b)
    (ht : w i = true) : ∃ j, j < b ∧ Chord w i j := by
  let s := (Ioc i b).filter (fun k => inc w i k ≤ 0)
  have he := h.2.1
  rw [inc_split w hi hi'.le] at he
  have hn := h.2.2 i hi hi'.le
  have hs : s.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi',le_rfl⟩,by omega⟩⟩
  let k := s.min' hs
  obtain ⟨hm,hk⟩ := mem_filter.mp (s.min'_mem hs)
  have hik : i < k := (mem_Ioc.mp hm).1
  have hkb : k ≤ b := (mem_Ioc.mp hm).2
  have hp : ∀ l, i < l → l < k → 0 < inc w i l := by
    intro l hl hl'
    by_contra ht'
    exact (not_le.mpr hl') (s.min'_le l (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hl,by omega⟩, by omega⟩))
  have hl : i < k - 1 := by
    by_contra ht'
    have hh : inc w i k ≤ 0 := hk
    rw [show k = i+1 by omega,inc_one,ht,sign_true] at hh
    omega
  refine ⟨k-1, by omega, chord_iff_return.mpr ⟨hl,?_,fun l hl hl' => hp l hl (by omega)⟩⟩
  have hpos := hp (k-1) hl (by omega)
  have hh : inc w i (k-1+1) ≤ 0 := by rw [sub_add_cancel]; exact hk
  rw [inc_succ_right w hl.le] at hh ⊢
  cases hv : w (k-1) <;> rw [hv] at hh <;> simp only [sign_true,sign_false] at * <;> omega

theorem Dyck.last {a : ℤ} (h : Dyck w a b) (hlt : a < b) :
    ∃ j, a ≤ j ∧ Chord w j (b-1) ∧ Dyck w a j := by
  obtain ⟨i,hi,hc,hd⟩ := h.first hlt
  by_cases he : i+1=b
  · exact ⟨a,le_rfl,by rw [show b-1=i by omega]; exact hc,Dyck.refl ..⟩
  have il := hc.lt
  obtain ⟨j,hj,hch,hpre⟩ := hd.last (by omega)
  exact ⟨j,by omega,hch,hc.dyck.append hpre⟩
termination_by (b-a).toNat
decreasing_by omega

def roots (w : Row) (a b : ℤ) := kids w (a-1) b
def nRoots (w : Row) (a b : ℤ) : ℕ := (roots w a b).card

theorem mem_roots : i ∈ roots w a b ↔ a ≤ i ∧ i < b ∧ w i = true ∧ Dyck w a i := by
  rw [roots,mem_kids,sub_add_cancel,show (a-1<i)=(a≤i) by apply propext; omega]

theorem kids_eq (w : Row) (a b : ℤ) : kids w a b = roots w (a+1) b := by
  simp [roots]

theorem nKids_eq (w : Row) (i j : ℤ) : nKids w i j = nRoots w (i+1) j := by
  simp [nKids,nRoots,roots]

@[simp] theorem roots_self (w : Row) (a : ℤ) : roots w a a = ∅ := by
  ext i; rw [mem_roots]; simp; omega

@[simp] theorem nRoots_self (w : Row) (a : ℤ) : nRoots w a a = 0 := by
  simp [nRoots]

theorem Dyck.roots_append (h : Dyck w a b) (h' : Dyck w b c) :
    roots w a c = roots w a b ∪ roots w b c := by
  ext i
  rw [mem_union,mem_roots,mem_roots,mem_roots]
  constructor
  · rintro ⟨ha,hc,ht,hpre⟩
    rcases lt_or_ge i b with hl|hr
    · exact .inl ⟨ha,hl,ht,hpre⟩
    · exact .inr ⟨hr,hc,ht,hpre.drop_left h hr⟩
  rintro (⟨ha,hb,ht,hpre⟩|⟨hb,hc,ht,hpre⟩)
  · exact ⟨ha,hb.trans_le h'.1,ht,hpre⟩
  · exact ⟨h.1.trans hb,hc,ht,h.append hpre⟩

theorem Dyck.nRoots_append (h : Dyck w a b) (h' : Dyck w b c) :
    nRoots w a c = nRoots w a b + nRoots w b c := by
  unfold nRoots
  rw [h.roots_append h',card_union_of_disjoint]
  apply disjoint_left.2
  intro i hi hi'
  exact (not_lt.mpr (mem_roots.mp hi').1) (mem_roots.mp hi).2.1

theorem Chord.roots (h : Chord w a b) : Noodle.roots w a (b+1) = {a} := by
  ext i
  rw [mem_roots,mem_singleton]
  constructor
  · rintro ⟨ha,hb,_,hpre⟩
    by_contra ht
    exact h.no_prefix (by omega) (by omega) hpre
  intro hi
  subst i
  exact ⟨le_rfl,by have := h.lt; omega,h.1,Dyck.refl ..⟩

theorem Chord.nRoots (h : Chord w a b) : Noodle.nRoots w a (b+1) = 1 := by
  simp [Noodle.nRoots,h.roots]

theorem roots_eqOn (he : ∀ k, a ≤ k → k < b → w k = u k) :
    roots w a b = roots u a b := by
  ext k
  rw [mem_roots,mem_roots]
  constructor
  · rintro ⟨ha,hb,hk,hd⟩
    exact ⟨ha,hb,(he _ ha hb).symm.trans hk,hd.eqOn fun i hi hi' => he i hi (hi'.trans hb)⟩
  rintro ⟨ha,hb,hk,hd⟩
  exact ⟨ha,hb,(he _ ha hb).trans hk,hd.eqOn fun i hi hi' => (he i hi (hi'.trans hb)).symm⟩

theorem Dyck.roots_rigid (h : Dyck w a b) (h' : Dyck w a c)
    (hc : nRoots w a b = nRoots w a c) : b = c := by
  have hp : ∀ {i j : ℤ}, Dyck w a i → Dyck w a j → i < j →
      nRoots w a i < nRoots w a j := by
    intro i j hh hh' hi
    have d := hh'.drop_left hh hi.le
    rw [hh.nRoots_append d]
    have hn : (roots w i j).Nonempty := ⟨i,mem_roots.mpr
      ⟨le_rfl,hi,d.opening hi,Dyck.refl ..⟩⟩
    exact Nat.lt_add_of_pos_right (card_pos.mpr hn)
  rcases lt_trichotomy b c with hl|he|hr
  · exact ((hp h h' hl).ne hc).elim
  · exact he
  · exact ((hp h' h hr).ne hc.symm).elim

theorem Dyck.roots_rigid_left (h : Dyck w a b) (h' : Dyck w c b)
    (hc : nRoots w a b = nRoots w c b) : a = c := by
  have hp : ∀ {i j : ℤ}, Dyck w i b → Dyck w j b → i < j →
      nRoots w j b < nRoots w i b := by
    intro i j hh hh' hi
    have d := hh.drop_right hh' hi.le
    rw [d.nRoots_append hh']
    have hn : (roots w i j).Nonempty := ⟨i,mem_roots.mpr
      ⟨le_rfl,hi,d.opening hi,Dyck.refl ..⟩⟩
    exact Nat.lt_add_of_pos_left (card_pos.mpr hn)
  rcases lt_trichotomy a c with hl|he|hr
  · exact ((hp h h' hl).ne hc.symm).elim
  · exact he
  · exact ((hp h' h hr).ne hc).elim

end
end Noodle
