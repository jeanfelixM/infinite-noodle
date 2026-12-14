import Noodle.Laminar
import Noodle.OrderInterface

/-! Simultaneous integer shift on the whole line and the induced parity behavior. -/
namespace Noodle
open Finset
noncomputable section
open scoped Classical
variable {w u v : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

def slide (d : ℤ) (w : Row) : Row := fun i => w (i+d)
def shift (d : ℤ) (x : Sample) : Sample := fun r => slide d (x r)
def move (r : Bool) (x : Sample) : Sample := setRow x r (slide 1 (x r))
def change (r : Bool) (a b : ℤ) (x : Sample) := setRow x r (exch (x r) a b)

@[simp] theorem slide_zero (w : Row) : slide 0 w = w := by ext; simp [slide]
@[simp] theorem shift_zero (x : Sample) : shift 0 x = x := by ext; simp [shift,slide]
@[simp] theorem slide_add (a b : ℤ) (w : Row) : slide a (slide b w) = slide (a+b) w := by
  ext; simp [slide,add_assoc]
@[simp] theorem shift_add (a b : ℤ) (x : Sample) : shift a (shift b x) = shift (a+b) x := by
  ext; simp [shift,slide,add_assoc]

theorem move_both (x : Sample) : move false (move true x) = shift 1 x := by
  ext r; cases r <;> simp [move,shift]

theorem slide_exch (d : ℤ) (w : Row) (i j : ℤ) :
    slide d (exch w (i+d) (j+d)) = exch (slide d w) i j := by
  ext a
  simp [slide,exch_apply]

theorem shift_change (d : ℤ) (x : Sample) (r : Bool) (i j : ℤ) :
    shift d (change r (i+d) (j+d) x) = change r i j (shift d x) := by
  funext s
  by_cases he : s=r
  · subst s; simp [shift,change,slide_exch]
  · simp [shift,change,he]

theorem inc_slide (w : Row) (d i j : ℤ) : inc (slide d w) i j = inc w (i+d) (j+d) := by
  apply sum_bij' (fun k _ => k+d) (fun k _ => k-d)
  · intro a ha; simp only [mem_Ico] at *; omega
  · intro a ha; simp only [mem_Ico] at *; omega
  · intros; omega
  · intros; omega
  · intros; rfl

theorem dyck_slide : Dyck (slide d w) i j ↔ Dyck w (i+d) (j+d) := by
  simp only [Dyck, inc_slide,add_le_add_iff_right]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_,?_⟩))
  · intro h k hk hk'
    have hh := h (k-d) (by omega) (by omega)
    rw [sub_add_cancel] at hh
    exact hh
  · intro h k hk hk'
    exact h _ (by omega) (by omega)

theorem chord_slide : Chord (slide d w) i j ↔ Chord w (i+d) (j+d) := by
  simp only [Chord,dyck_slide,show i+1+d=i+d+1 by omega]
  rfl

theorem active_slide : Active (slide d w) (i,j) ↔ Active w (i+d,j+d) := by
  simp only [Active,dyck_slide,show i+1+d=i+d+1 by omega]
  rfl

theorem rowface_slide : RowFace (slide d w) i j ↔ RowFace w (i+d) (j+d) := by
  simp only [RowFace,dyck_slide]

private theorem eqv_map {A B : ℤ → ℤ → Prop} (d : ℤ)
    (h : ∀ i j, A i j → B (i+d) (j+d)) (h' : Relation.EqvGen A i j) :
    Relation.EqvGen B (i+d) (j+d) := by
  induction h' with
  | rel i j f => exact .rel _ _ (h i j f)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

private theorem eqv_iff {A B : ℤ → ℤ → Prop} (d : ℤ)
    (h : ∀ i j, A i j ↔ B (i+d) (j+d)) :
    Relation.EqvGen A i j ↔ Relation.EqvGen B (i+d) (j+d) := by
  refine ⟨eqv_map d (fun i j => (h i j).mp),fun f => ?_⟩
  have hh : ∀ i j, B i j → A (i+ -d) (j+ -d) := by
    intro l m
    simpa using (h (l + -d) (m + -d)).mpr
  simpa using eqv_map (-d) hh f

theorem shifted_infinite {P Q : ℤ → Prop} (d : ℤ)
    (h : ∀ j, P j ↔ Q (j+d)) :
    Set.Infinite {j | P j} ↔ Set.Infinite {j | Q j} := by
  constructor
  · intro hp hq
    apply hp
    apply (hq.image (fun i => i-d)).subset
    exact fun j hj => ⟨j+d,(h j).mp hj,by simp⟩
  · intro hq hp
    apply hq
    apply (hp.image (fun i => i+d)).subset
    intro j hj
    exact ⟨j-d,(h _).mpr (by rw [sub_add_cancel]; exact hj),by simp⟩

theorem face_shift : Face (shift d x) i j ↔ Face x (i+d) (j+d) :=
  eqv_iff d (by intros; simp only [shift,rowface_slide])
theorem conn_shift : Conn (shift d x) i j ↔ Conn x (i+d) (j+d) :=
  eqv_iff d (by intros; simp only [shift,chord_slide])
theorem avoid_shift : Avoid (shift d x) c i j ↔ Avoid x (c+d) (i+d) (j+d) :=
  eqv_iff d (by intros; simp only [Upper,shift,rowface_slide])
theorem live_shift : Live (shift d x) i ↔ Live x (i+d) :=
  shifted_infinite d (fun _ => conn_shift)
theorem liveGap_shift : LiveGap (shift d x) i ↔ LiveGap x (i+d) :=
  shifted_infinite d (fun _ => face_shift)
theorem arm_shift : Arm (shift d x) c i ↔ Arm x (c+d) (i+d) :=
  and_congr rowface_slide (shifted_infinite d (fun _ => avoid_shift))

theorem exists_shift {P Q : ℤ → Prop} (d : ℤ) (h : ∀ i, P i ↔ Q (i+d)) :
    (∃ i, P i) ↔ ∃ i, Q i := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i+d,(h i).mp hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i-d,(h _).mpr (by simpa)⟩

theorem forall_shift {P Q : ℤ → Prop} (d : ℤ) (h : ∀ i, P i ↔ Q (i+d)) :
    (∀ i, P i) ↔ ∀ i, Q i := by
  constructor
  · intro f i; simpa using (h _).mp (f (i-d))
  · intro f i; exact (h i).mpr (f _)

theorem encounter_shift : Encounter (shift d x) c ↔ Encounter x (c+d) := by
  apply exists_shift d
  intro i
  apply exists_shift d
  intro j
  apply exists_shift d
  intro k
  simp only [arm_shift,avoid_shift]

theorem chief_shift : Chief (shift d x) c ↔ Chief x (c+d) := by
  apply forall_shift d
  intro i
  simp only [Upper,shift,rowface_slide,add_le_add_iff_right]

theorem inside_shift : Inside (shift d x) (Icc (c-t) (c+t)) c ↔
    Inside x (Icc (c+d-t) (c+d+t)) (c+d) := by
  apply forall_shift d
  intro i
  simp only [Upper,shift,rowface_slide,mem_Icc]
  exact imp_congr Iff.rfl (by omega)

theorem witness_shift : Witness (shift d x) t c ↔ Witness x t (c+d) :=
  and_congr encounter_shift (and_congr chief_shift inside_shift)

theorem two_shift (hd : d%2=0) : Two (shift d x) t ↔ Two x t := by
  apply exists_shift d
  intro i
  apply exists_shift d
  intro j
  simp only [liveGap_shift,face_shift,show (i+d)%2=i%2 by omega,show (j+d)%2=j%2 by omega]

theorem step_even (hd : d%2=0) : Step (shift d x) i j ↔ Step x (i+d) (j+d) := by
  simp only [Step,shift,chord_slide,show (i+d)%2=i%2 by omega]

theorem step_odd (hd : d%2≠0) : Step (shift d x) i j ↔ Step x (j+d) (i+d) := by
  apply exists_congr
  intro s
  simp only [shift,chord_slide]
  have hp (h : Chord (x s) (i+d) (j+d) ∨ Chord (x s) (j+d) (i+d)) :
      i%2=0 ↔ (j+d)%2=0 := by
    rcases h with h|h <;> have := h.parity <;> omega
  constructor
  · rintro ⟨h,h'⟩; exact ⟨h.trans (hp h'),h'.symm⟩
  · rintro ⟨h,h'⟩; exact ⟨h.trans (hp h'.symm).symm,h'.symm⟩

private theorem Before.shift_of_even (hd : d%2=0) (h : Before (shift d x) i j) :
    Before x (i+d) (j+d) := by
  induction h with
  | refl => exact Before.refl ..
  | tail h s ih => exact ih.trans ((step_even hd).mp s).before

private theorem Before.shift_of_odd (hd : d%2≠0) (h : Before (shift d x) i j) :
    Before x (j+d) (i+d) := by
  induction h with
  | refl => exact Before.refl ..
  | tail h s ih => exact ((step_odd hd).mp s).before.trans ih

theorem before_even (hd : d%2=0) :
    Before (shift d x) i j ↔ Before x (i+d) (j+d) := by
  refine ⟨Before.shift_of_even hd,fun h => ?_⟩
  have h' : Before (shift (-d) (shift d x)) (i+d) (j+d) := by simpa
  simpa using Before.shift_of_even (d:= -d) (by omega) h'

theorem before_odd (hd : d%2≠0) :
    Before (shift d x) i j ↔ Before x (j+d) (i+d) := by
  refine ⟨Before.shift_of_odd hd,fun h => ?_⟩
  have h' : Before (shift (-d) (shift d x)) (j+d) (i+d) := by simpa
  simpa using Before.shift_of_odd (d:= -d) (by omega) h'

end
end Noodle

