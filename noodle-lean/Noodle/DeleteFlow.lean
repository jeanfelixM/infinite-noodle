import Noodle.Chords
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The deletion estimate, part 1. Cyclic shifts on the unread sites preserve counting
measure. We compare successive shifts by a direct telescoping estimate.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A B I : Finset ℤ} {C : Finset Row} {w z : Row} {x y t l s b : ℤ}

/-- Adjacent sites in a finite ordered set. -/
structure Next (A : Finset ℤ) (x y : ℤ) : Prop where
  left : x ∈ A
  right : y ∈ A
  lt : x < y
  gap : ∀ t ∈ A, x < t → y ≤ t

theorem Next.prior (h : Next A x y) (ht : t ∈ A) (hy : t < y) : t ≤ x := by
  by_contra! hxt
  exact hy.not_ge (h.gap t ht hxt)

theorem Next.unique (h : Next A x y) (g : Next A x t) : y = t :=
  le_antisymm (h.gap t g.right g.lt) (g.gap y h.right h.lt)

theorem Next.consecutive (hx : x ∈ A) (hy : y ∈ A) (h : y = x + 1) : Next A x y :=
  ⟨hx, hy, by omega, fun _ _ _ => by omega⟩

theorem exists_next (hx : x ∈ A) (hy : y ∈ A) (h : x < y) :
    ∃ t, Next A x t ∧ t ≤ y := by
  let S := A.filter (fun i => x < i)
  have hy' : y ∈ S := mem_filter.mpr ⟨hy,h⟩
  have hn : S.Nonempty := ⟨y,hy'⟩
  obtain ⟨ht,hxt⟩ := mem_filter.mp (S.min'_mem hn)
  exact ⟨S.min' hn, ⟨hx,ht,hxt,fun i hi hxi =>
    S.min'_le i (mem_filter.mpr ⟨hi,hxi⟩)⟩, S.min'_le y hy'⟩

theorem exists_prev (hx : x ∈ A) (hy : y ∈ A) (h : x < y) :
    ∃ t, Next A t y ∧ x ≤ t := by
  let S := A.filter (fun i => i < y)
  have hx' : x ∈ S := mem_filter.mpr ⟨hx,h⟩
  have hn : S.Nonempty := ⟨x,hx'⟩
  obtain ⟨ht,hty⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨S.max' hn, ⟨ht,hy,hty,?_⟩, S.le_max' x hx'⟩
  intro i hi hti
  by_contra! hiy
  exact hti.not_ge (S.le_max' i (mem_filter.mpr ⟨hi,hiy⟩))

/-- The order on the active sites is cyclic. Inactive sites stay fixed. -/
inductive Follow (A : Finset ℤ) (x : ℤ) : ℤ → Prop where
  | still (h : x ∉ A) : Follow A x x
  | next {y : ℤ} (h : Next A x y) : Follow A x y
  | wrap {y : ℤ} (hx : x ∈ A) (hy : y ∈ A)
      (last : ∀ i ∈ A, i ≤ x) (first : ∀ i ∈ A, y ≤ i) : Follow A x y

theorem follow_exists (A : Finset ℤ) (x : ℤ) : ∃ y, Follow A x y := by
  by_cases hx : x ∈ A
  · have hn : A.Nonempty := ⟨x,hx⟩
    by_cases h : ∃ y ∈ A, x < y
    · obtain ⟨y,hy,hxy⟩ := h
      obtain ⟨t,ht,_⟩ := exists_next hx hy hxy
      exact ⟨t,.next ht⟩
    · push Not at h
      exact ⟨A.min' hn,.wrap hx (A.min'_mem hn) h (fun i hi => A.min'_le i hi)⟩
  · exact ⟨x,.still hx⟩

theorem precede_exists (A : Finset ℤ) (y : ℤ) : ∃ x, Follow A x y := by
  by_cases hy : y ∈ A
  · have hn : A.Nonempty := ⟨y,hy⟩
    by_cases h : ∃ x ∈ A, x < y
    · obtain ⟨x,hx,hxy⟩ := h
      obtain ⟨t,ht,_⟩ := exists_prev hx hy hxy
      exact ⟨t,.next ht⟩
    · push Not at h
      exact ⟨A.max' hn,.wrap (A.max'_mem hn) hy (fun i hi => A.le_max' i hi) h⟩
  · exact ⟨y,.still hy⟩

theorem Follow.unique (h : Follow A x y) (g : Follow A x t) : y = t := by
  cases h with
  | still hx =>
    cases g with
    | still => rfl
    | next h => exact (hx h.left).elim
    | wrap hx' => exact (hx hx').elim
  | next h =>
    cases g with
    | still hx => exact (hx h.left).elim
    | next g => exact h.unique g
    | wrap _ _ last => exact (h.lt.not_ge (last _ h.right)).elim
  | wrap hx hy last first =>
    cases g with
    | still hx' => exact (hx' hx).elim
    | next h => exact (h.lt.not_ge (last _ h.right)).elim
    | wrap _ ht _ first' => exact le_antisymm (first _ ht) (first' _ hy)

def cycle (A : Finset ℤ) (w : Row) : Row := fun i =>
  w (Classical.choose (follow_exists A i))

theorem Follow.cycle (h : Follow A x y) (w : Row) : cycle A w x = w y :=
  congrArg w ((Classical.choose_spec (follow_exists A x)).unique h)

theorem Next.cycle (h : Next A x y) (w : Row) : cycle A w x = w y :=
  (Follow.next h).cycle w

theorem cycle_fixed (hx : x ∉ A) (w : Row) : cycle A w x = w x :=
  (Follow.still hx).cycle w

theorem cycle_inj (A : Finset ℤ) : Function.Injective (cycle A) := by
  intro w z e
  funext y
  obtain ⟨x,h⟩ := precede_exists A y
  rw [← h.cycle w, e, h.cycle z]

/-- Erase the active sites in a half-open interval. -/
def cut (A : Finset ℤ) (s b : ℤ) : Finset ℤ := A.filter (fun i => i < s ∨ b ≤ i)

@[simp] theorem mem_cut : x ∈ cut A s b ↔ x ∈ A ∧ (x < s ∨ b ≤ x) := mem_filter

theorem cut_sub (A : Finset ℤ) (s b : ℤ) : cut A s b ⊆ A := filter_subset ..

@[simp] theorem cut_nil (A : Finset ℤ) (s : ℤ) : cut A s s = A := by
  ext i
  simp only [mem_cut]
  exact and_iff_left (lt_or_ge i s)

theorem cut_jump (h : Next A l s) (hb : b ∈ A) (hs : s ≤ b) :
    Next (cut A s b) l b := by
  refine ⟨mem_cut.mpr ⟨h.left,.inl h.lt⟩,mem_cut.mpr ⟨hb,.inr le_rfl⟩,h.lt.trans_le hs,?_⟩
  intro i hi hli
  obtain ⟨hi,hi'⟩ := mem_cut.mp hi
  exact hi'.resolve_left (h.gap i hi hli).not_gt

theorem Follow.keep (h : Follow A x y) (hx : x < s ∨ b ≤ x) (hy : y < s ∨ b ≤ y) :
    Follow (cut A s b) x y := by
  cases h with
  | still hn => exact .still (fun e => hn (cut_sub _ _ _ e))
  | next h =>
    exact .next ⟨mem_cut.mpr ⟨h.left,hx⟩,mem_cut.mpr ⟨h.right,hy⟩,h.lt,
      fun i hi e => h.gap i (cut_sub _ _ _ hi) e⟩
  | wrap hx' hy' last first =>
    exact .wrap (mem_cut.mpr ⟨hx',hx⟩) (mem_cut.mpr ⟨hy',hy⟩)
      (fun i hi => last i (cut_sub _ _ _ hi)) (fun i hi => first i (cut_sub _ _ _ hi))

theorem Follow.keep_of_left (h : Follow A x y) (hl : Next A l s)
    (hx : x < l ∨ b ≤ x) : Follow (cut A s b) x y := by
  have hls := hl.lt
  apply h.keep (by omega)
  cases h with
  | still => omega
  | next h =>
    rcases hx with e|e
    · exact .inl ((h.gap l hl.left e).trans_lt hls)
    · exact .inr (e.trans h.lt.le)
  | wrap _ _ _ first => exact .inl ((first l hl.left).trans_lt hls)

theorem Follow.keep_of_right (h : Follow A x y) (hb : b ∈ A)
    (hy : y < s ∨ b < y) : Follow (cut A s b) x y := by
  refine h.keep ?_ (by omega)
  cases h with
  | still => omega
  | next h =>
    rcases hy with e|e
    · exact .inl (h.lt.trans e)
    · exact .inr (h.prior hb e)
  | wrap _ _ last => exact .inr (last b hb)

theorem cut_output_eq (hl : Next A l s) (hx : x ∉ A ∨ x < l ∨ b ≤ x) (w : Row) :
    cycle A w x = cycle (cut A s b) w x := by
  rcases hx with e|e
  · rw [cycle_fixed e, cycle_fixed (show x ∉ cut A s b from fun h => e (cut_sub _ _ _ h))]
  · obtain ⟨y,h⟩ := follow_exists A x
    rw [h.cycle, (h.keep_of_left hl e).cycle]

theorem cut_input_eq (hb : b ∈ A) (hx : x ∉ A ∨ x < s ∨ b < x)
    (e : cycle A z = cycle (cut A s b) w) : z x = w x := by
  rcases hx with h|h
  · rw [← cycle_fixed h z, e, cycle_fixed (show x ∉ cut A s b from fun g => h (cut_sub _ _ _ g))]
  · obtain ⟨t,g⟩ := precede_exists A x
    rw [← g.cycle z, e, (g.keep_of_right hb h).cycle]

theorem cut_deleted (hs : s ≤ x) (hb : x < b) (A : Finset ℤ) (w : Row) :
    cycle (cut A s b) w x = w x :=
  cycle_fixed (fun h => by have := (mem_cut.mp h).2; omega) w

/-- All unread signs can change without altering the set of unread sites. -/
structure Stable (I : Finset ℤ) (U : Row → Finset ℤ) : Prop where
  sub : ∀ w, U w ⊆ I
  same : ∀ w z, (∀ i, i ∉ U w → w i = z i) → U z = U w

def shift (U : Row → Finset ℤ) (w : Row) : Row := cycle (U w) w

variable {U V : Row → Finset ℤ}

theorem Stable.after_shift (h : Stable I U) (w : Row) : U (shift U w) = U w :=
  h.same w _ (fun _ hi => (cycle_fixed hi w).symm)

theorem Stable.shift_inj (h : Stable I U) : Function.Injective (shift U) := by
  intro w z e
  have g : U w = U z := by rw [← h.after_shift w, e, h.after_shift z]
  apply cycle_inj (U z)
  rw [← g, show cycle (U w) w = shift U w from rfl, e, shift, g]

theorem cube_replace (hC : ClosedCube C I) (hw : w ∈ C)
    (e : ∀ x, x ∉ I → w x = z x) : z ∈ C := by
  induction I using Finset.induction_on generalizing w with
  | empty =>
    have : w = z := funext (fun x => e x (notMem_empty _))
    exact this ▸ hw
  | @insert i J hi ih =>
    have hc' : ClosedCube C J := fun v hv j hj => hC v hv j (mem_insert_of_mem hj)
    by_cases hv : w i = z i
    · refine ih hc' hw (fun x hx => ?_)
      by_cases h : x = i
      · exact h.symm ▸ hv
      · exact e x (by simp [h,hx])
    · refine ih hc' (hC w hw i (mem_insert_self ..)) (fun x hx => ?_)
      by_cases h : x = i
      · subst x
        rw [flip_at]
        cases g : w i <;> cases f : z i <;> simp_all
      · rw [flip_of_ne w h]
        exact e x (by simp [h,hx])

theorem Stable.shift_mem (h : Stable I U) (hC : ClosedCube C I) (hw : w ∈ C) :
    shift U w ∈ C :=
  cube_replace hC hw (fun _ hi => (cycle_fixed (fun e => hi (h.sub w e)) w).symm)

theorem Stable.shift_surj (h : Stable I U) (hC : ClosedCube C I) :
    Set.SurjOn (shift U) (↑C) (↑C) :=
  surjOn_of_injOn_of_card_le _ (fun _ hw => h.shift_mem hC hw) h.shift_inj.injOn le_rfl

theorem Stable.sum_shift (h : Stable I U) (hC : ClosedCube C I) (f : Row → ℝ) :
    (∑ w ∈ C, f (shift U w)) = ∑ w ∈ C, f w :=
  sum_nbij _ (fun _ hw => h.shift_mem hC hw) h.shift_inj.injOn (h.shift_surj hC) (fun _ _ => rfl)

def energy (C : Finset Row) (U : Row → Finset ℤ) (u : Row → ℝ) : ℝ :=
  ∑ w ∈ C, (u w - u (shift U w))^2

private theorem telescoping_scalar (x y t a b : ℝ) :
    (x-y)^2 - (x-t)^2 ≤
      2 * (x-a)^2 + (y-b)^2 + (t-b)^2 + (y^2 - 2*a*y) - (t^2 - 2*a*t) := by
  linarith only [sq_nonneg ((x-a) + (y-b)), sq_nonneg ((x-a) - (t-b))]

/-- Representatives constant on the two comparison relations suffice to
telescope the energy. The last two terms cancel by a change of variables. -/
theorem transition (hC : ClosedCube C I) (hU : Stable I U) (hV : Stable I V)
    (u a b : Row → ℝ)
    (ha : ∀ w z, shift U z = shift V w → a z = a w)
    (hb : ∀ w, b (shift U w) = b (shift V w)) :
    energy C U u ≤ energy C V u +
      2 * ((∑ w ∈ C, (u w - a w)^2) + (∑ w ∈ C, (u w - b w)^2)) := by
  let g : Row → ℝ := fun y => u y ^ 2 - 2 * a (Function.invFun (shift U) y) * u y
  have hleft := Function.leftInverse_invFun hU.shift_inj
  have hpoint : ∀ w ∈ C, (u w - u (shift U w))^2 - (u w - u (shift V w))^2 ≤
      2 * (u w-a w)^2 + (u (shift U w) - b (shift U w))^2 +
      (u (shift V w)-b (shift V w))^2 + g (shift U w) - g (shift V w) := by
    intro w hw
    obtain ⟨z,_,he⟩ := hU.shift_surj hC (hV.shift_mem hC hw)
    have h' : a (Function.invFun (shift U) (shift V w)) = a w := by
      rw [← he,hleft z,ha _ _ he]
    dsimp only [g]
    rw [hleft w,h',hb w]
    exact telescoping_scalar ..
  have h := sum_le_sum hpoint
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← mul_sum,hU.sum_shift hC g,hV.sum_shift hC g,
      hU.sum_shift hC (fun w => (u w-b w)^2), hV.sum_shift hC (fun w => (u w-b w)^2)] at h
  unfold energy
  linarith only [h]

end
end Noodle.Deletion
