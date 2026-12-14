import Noodle.Switch
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Data.Set.Finite.Lattice

/-! Gaps before each site, and reachability in the two matching rows. -/
namespace Noodle
open Finset
noncomputable section
open scoped Classical
variable {w u : Row} {i j k a b c d : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

def RowFace (w : Row) (a b : ℤ) := Dyck w a b ∨ Dyck w b a
def Face (x : Sample) := Relation.EqvGen (fun i j => ∃ r : Bool, RowFace (x r) i j)
def Conn (x : Sample) := Relation.EqvGen (fun i j => ∃ r : Bool, Chord (x r) i j)
def LiveGap (x : Sample) (a : ℤ) := Set.Infinite {b : ℤ | Face x a b}
def Live (x : Sample) (a : ℤ) := Set.Infinite {b : ℤ | Conn x a b}
def Good (x : Sample) := ∀ r : Bool, GoodRow (x r)
def UniquePath (x : Sample) := ∀ i j, Live x i → Live x j → Conn x i j
def UniqueGaps (x : Sample) := ∀ i j, i%2 = j%2 → LiveGap x i → LiveGap x j → Face x i j
def setRow (x : Sample) (r : Bool) (w : Row) : Sample := Function.update x r w

@[simp] theorem setRow_apply (x : Sample) (r : Bool) (w : Row) : setRow x r w r = w :=
  Function.update_self ..
@[simp] theorem setRow_other (x : Sample) (w : Row) {r s : Bool} (hr : s ≠ r) :
    setRow x r w s = x s := Function.update_of_ne hr .. 
@[simp] theorem setRow_same (x : Sample) (r : Bool) : setRow x r (x r) = x := by
  ext s i; by_cases h : s=r <;> simp [h]
@[simp] theorem setRow_setRow (x : Sample) (r : Bool) (w u : Row) :
    setRow (setRow x r w) r u = setRow x r u := by
  ext s i; by_cases h : s=r <;> simp [h]

theorem RowFace.refl (w : Row) (i : ℤ) : RowFace w i i := .inl (Dyck.refl ..)
theorem RowFace.symm (h : RowFace w a b) : RowFace w b a := Or.symm h

theorem RowFace.trans (h : RowFace w a b) (h' : RowFace w b c) : RowFace w a c := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact .inl (h.append h')
  · rcases le_total a c with hle|hle
    · exact .inl (h.drop_right h' hle)
    · exact .inr (h'.drop_right h hle)
  · rcases le_total a c with hle|hle
    · exact .inl (h'.drop_left h hle)
    · exact .inr (h.drop_left h' hle)
  · exact .inr (h'.append h)

theorem RowFace.parity (h : RowFace w a b) : a%2=b%2 := by
  rcases h with h|h
  · exact h.parity
  · exact h.parity.symm

theorem Face.of_row (h : RowFace (x r) a b) : Face x a b :=
  .rel _ _ ⟨r,h⟩
theorem Face.of_dyck (h : Dyck (x r) a b) : Face x a b := Face.of_row (r:=r) (.inl h)
theorem Face.refl (x : Sample) (a : ℤ) : Face x a a := Relation.EqvGen.refl _
theorem Face.symm (h : Face x a b) : Face x b a := Relation.EqvGen.symm _ _ h
theorem Face.trans (h : Face x a b) (h' : Face x b c) : Face x a c := Relation.EqvGen.trans _ _ _ h h'
theorem Face.parity (h : Face x a b) : a%2=b%2 := by
  induction h with
  | rel i j h => obtain ⟨r,h⟩ := h; exact h.parity
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Conn.of_chord (h : Chord (x r) a b) : Conn x a b := .rel _ _ ⟨r,h⟩
theorem Conn.refl (x : Sample) (a : ℤ) : Conn x a a := Relation.EqvGen.refl _
theorem Conn.symm (h : Conn x a b) : Conn x b a := Relation.EqvGen.symm _ _ h
theorem Conn.trans (h : Conn x a b) (h' : Conn x b c) : Conn x a c := Relation.EqvGen.trans _ _ _ h h'
theorem Conn.live (h : Conn x a b) (ha : Live x a) : Live x b := by
  apply Set.Infinite.mono _ ha
  exact fun _ hh => h.symm.trans hh

theorem Face.live (h : Face x a b) (ha : LiveGap x a) : LiveGap x b := by
  apply Set.Infinite.mono _ ha
  exact fun _ hh => h.symm.trans hh

theorem Conn.adjacent (h : Conn x a b) :
    (Face x a b ∧ Face x (a+1) (b+1)) ∨ (Face x a (b+1) ∧ Face x (a+1) b) := by
  induction h with
  | rel i j h =>
    obtain ⟨r,h⟩ := h
    exact .inr ⟨Face.of_dyck h.dyck,Face.of_dyck h.2.2⟩
  | refl => exact .inl ⟨Face.refl .., Face.refl ..⟩
  | symm i j _ ih =>
    rcases ih with ⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨h.symm,h'.symm⟩
    · exact .inr ⟨h'.symm,h.symm⟩
  | trans i j k _ _ ih ih' =>
    rcases ih with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases ih' with ⟨g,g'⟩|⟨g,g'⟩
    · exact .inl ⟨h.trans g,h'.trans g'⟩
    · exact .inr ⟨h.trans g,h'.trans g'⟩
    · exact .inr ⟨h.trans g',h'.trans g⟩
    · exact .inl ⟨h.trans g',h'.trans g⟩

theorem Live.gaps (h : Live x a) : LiveGap x a ∧ LiveGap x (a+1) := by
  constructor
  · intro hn
    apply h
    apply (hn.union (hn.image (fun i => i-1))).subset
    intro b hb
    rcases (show Conn x a b from hb).adjacent with ⟨f,_⟩|⟨f,_⟩
    · exact .inl f
    · exact .inr ⟨b+1,f,by simp⟩
  · intro hn
    apply h
    apply (hn.union (hn.image (fun i => i-1))).subset
    intro b hb
    rcases (show Conn x a b from hb).adjacent with ⟨_,f⟩|⟨_,f⟩
    · exact .inr ⟨b+1,f,by simp⟩
    · exact .inl f

theorem GoodRow.cover (hw : GoodRow w) (a b : ℤ) :
    ∃ i j, i < a ∧ b < j ∧ Chord w i j := by
  have hh : ∃ i j, i ≤ a ∧ a ≤ j ∧ Chord w i j := by
    cases he : w a with
    | false =>
      obtain ⟨i,hi⟩ := hw.2.1 a he
      exact ⟨i,a,hi.lt.le,le_rfl,hi⟩
    | true =>
      obtain ⟨j,hj⟩ := hw.1 a he
      exact ⟨a,j,le_rfl,hj.lt.le,hj⟩
  have hg (n : ℕ) : ∃ i j, i ≤ a - n ∧ a + n ≤ j ∧ Chord w i j := by
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      obtain ⟨i,j,h1,h2,hc⟩ := ih
      obtain ⟨k,l,hd,hm⟩ := hw.2.2 i j hc
      have hh := mem_kids.mp hm
      have ht := hd.no_cross hc hh.1 hh.2.1.le
      exact ⟨k,l,by omega,by omega,hd⟩
  obtain ⟨i,j,h1,h2,hc⟩ := hg ((b-a).toNat+1)
  exact ⟨i,j,by omega,by omega,hc⟩

theorem GoodRow.face_finite (hw : GoodRow w) (a : ℤ) :
    Set.Finite {b | RowFace w a b} := by
  obtain ⟨i,j,hi,hj,hc⟩ := hw.cover a a
  apply (Set.finite_Icc (i+1) j).subset
  intro b hb
  have hpos := hc.positive hi hj.le
  rcases (show RowFace w a b from hb) with hd|hd
  · have hab := hd.1
    refine ⟨by omega,?_⟩
    by_contra hn
    have hh := hd.2.2 (j+1) (by omega) (by omega)
    have he := hc.dyck.2.1
    rw [inc_split w hi.le (by omega : a ≤ j+1)] at he
    omega
  · have hab := hd.1
    refine ⟨?_,by omega⟩
    by_contra hn
    have hh := hd.2.2 i (by omega) hi.le
    have he := hd.2.1
    rw [inc_split w (by omega : b ≤ i) hi.le] at he
    omega

/-- An integer primitive of a function on sites. -/
def accum (f : ℤ → ℤ) (i : ℤ) : ℤ := (∑ j ∈ Ico 0 i, f j) - ∑ j ∈ Ico i 0, f j

theorem accum_add (f : ℤ → ℤ) (i : ℤ) :
    accum f (i+1) = accum f i + f i := by
  unfold accum
  rcases le_or_gt 0 i with h|h
  · have hu : Ico (0:ℤ) (i+1) = insert i (Ico 0 i) := by ext; simp; omega
    rw [hu,sum_insert (by simp),Ico_eq_empty_of_le (by omega : (0:ℤ) ≤ i+1),
        Ico_eq_empty_of_le h]
    simp [add_comm]
  · have hu : Ico i (0:ℤ) = insert i (Ico (i+1) 0) := by ext; simp; omega
    rw [hu,sum_insert (by simp),
        Ico_eq_empty_of_le (by omega : i+1 ≤ (0:ℤ)), Ico_eq_empty_of_le h.le]
    omega

theorem accum_consecutive (f : ℤ → ℤ) (h : i ≤ j) :
    accum f j = accum f i + ∑ k ∈ Ico i j, f k := by
  induction j using Int.inductionOn' (b:=i) with
  | zero => simp
  | succ k hk ih =>
    have hu : Ico i (k+1) = insert k (Ico i k) := by ext; simp; omega
    rw [hu,sum_insert (by simp),accum_add,ih hk]
    omega
  | pred => omega

def score (x : Sample) (a : ℤ) (g : ℤ) : ℤ :=
  accum (fun i => if Conn x a i then 1 else 0) g

theorem score_next (x : Sample) (a g : ℤ) :
    score x a (g+1) = score x a g + if Conn x a g then 1 else 0 :=
  accum_add _ _

theorem Dyck.score_eq {a b : ℤ} (h : Dyck (x r) a b) (v : ℤ) :
    score x v a % 2 = score x v b % 2 := by
  rcases h.1.eq_or_lt with he|hl
  · rw [he]
  obtain ⟨i,hi,hc,hd⟩ := h.first hl
  have ht := hc.lt
  have hu := hc.2.2.score_eq v
  have hv := hd.score_eq v
  have hcon := Conn.of_chord hc
  have hh : Conn x v a ↔ Conn x v i :=
    ⟨fun f => f.trans hcon, fun f => f.trans hcon.symm⟩
  rw [score_next] at hu hv
  rw [hh] at hu
  split at hu <;> rename_i hh' <;> simp only [hh', if_true, if_false] at hv <;> omega
termination_by (b-a).toNat
decreasing_by all_goals omega

theorem Face.score_eq (h : Face x a b) (v : ℤ) :
    score x v a % 2 = score x v b % 2 := by
  induction h with
  | rel i j h =>
    obtain ⟨r,h|h⟩ := h
    · exact h.score_eq v
    · exact (h.score_eq v).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem score_outside (ht : ∀ i, a ≤ i → i < b → ¬Conn x k i) (hl : a ≤ b) :
    score x k b = score x k a := by
  unfold score
  rw [accum_consecutive _ hl, sum_eq_zero, add_zero]
  intro i hi
  simp [ht i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]

theorem live_iff_gaps (hx : Good x) : Live x i ↔ LiveGap x i ∧ LiveGap x (i+1) := by
  refine ⟨Live.gaps,?_⟩
  rintro ⟨h0,h1⟩ hfin
  obtain ⟨a,ha⟩ := Set.Finite.bddBelow hfin
  obtain ⟨b,hb⟩ := Set.Finite.bddAbove hfin
  obtain ⟨j,k,hj,hk,hc⟩ := (hx true).cover a b
  have he := hc.dyck.score_eq i
  have out (t : ℤ) (ht : LiveGap x t) : score x i t % 2 = score x i j % 2 := by
    by_contra hne
    apply ht
    apply (Set.finite_Icc j (k+1)).subset
    intro l hl
    have hlt := (show Face x t l from hl).score_eq i
    constructor
    · by_contra hlow
      have hs : score x i j = score x i l :=
        score_outside (fun g _ hg2 hg => by have : a ≤ g := ha hg; omega) (by omega)
      exact hne (by omega)
    · by_contra hupp
      have hs : score x i l = score x i (k+1) :=
        score_outside (fun g hg1 _ hg => by have : g ≤ b := hb hg; omega) (by omega)
      exact hne (by omega)
  have he0 := out i h0
  have he1 := out (i+1) h1
  rw [score_next,if_pos (Conn.refl ..)] at he1
  omega

theorem UniqueGaps.path (hu : UniqueGaps x) : UniquePath x := by
  intro i j hi hj
  by_contra hn
  have hneq : score x i i % 2 ≠ score x i (i+1) % 2 := by
    rw [score_next,if_pos (Conn.refl ..)]; omega
  have heq : score x i j = score x i (j+1) := by rw [score_next,if_neg hn,add_zero]
  by_cases hp : i%2=j%2
  · have hu1 := (hu i j hp hi.gaps.1 hj.gaps.1).score_eq i
    have hu2 := (hu (i+1) (j+1) (by omega) hi.gaps.2 hj.gaps.2).score_eq i
    omega
  · have hu1 := (hu i (j+1) (by omega) hi.gaps.1 hj.gaps.2).score_eq i
    have hu2 := (hu (i+1) j (by omega) hi.gaps.2 hj.gaps.1).score_eq i
    omega

end
end Noodle
