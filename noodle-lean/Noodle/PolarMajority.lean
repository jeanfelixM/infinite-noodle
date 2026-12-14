import Noodle.PolarHarris

/-! Upward closures of the two orders and their invariant majority choice. -/
namespace Noodle.Polar
open Finset Weight
open scoped Classical
noncomputable section

structure Agrees (C : Finset Row) (S : Row → Finset Proposal) (Frozen : Proposal → Prop)
    (f : Row → ℝ) (ok : Row → Prop) : Prop where
  bound : ∀ w, |f w| ≤ 1
  sign : ∀ w ∈ C, ok w → f w = -1 ∨ f w = 1
  compare : ∀ w ∈ C, ∀ z ∈ C, ok w → ok z → Upward S Frozen w z → f w = f z

def bad (ok : Row → Prop) (w : Row) : ℝ := if ok w then 0 else 1

def reach (C : Finset Row) (S : Row → Finset Proposal) (Frozen : Proposal → Prop)
    (f : Row → ℝ) (ok : Row → Prop) (t : ℝ) (w : Row) : Prop :=
  ∃ x ∈ C, ok x ∧ f x = t ∧ Upward S Frozen x w

def mark (C : Finset Row) (S : Row → Finset Proposal) (Frozen : Proposal → Prop)
    (f : Row → ℝ) (ok : Row → Prop) (t : ℝ) (w : Row) : ℝ :=
  if reach C S Frozen f ok t w then 1 else 0

def prefer (S : Row → Finset Proposal) (L : List Proposal) (u v : Row → ℝ) (w : Row) : Prop :=
  avg S L v w ≤ avg S L u w

def vote (P : Row → Prop) (w : Row) : ℝ := if P w then 1 else -1

def other (P : Row → Prop) (u v : Row → ℝ) (w : Row) : ℝ :=
  if P w then v w else u w

variable {C : Finset Row} {I : Finset ℤ} {b : ℤ} {S : Row → Finset Proposal}
  {Frozen : Proposal → Prop} {w : Row} {e : Proposal} {f : Row → ℝ} {ok : Row → Prop}

theorem bad_unit (ok : Row → Prop) (w : Row) : 0 ≤ bad ok w ∧ bad ok w ≤ 1 := by
  unfold bad
  split <;> norm_num

theorem mark_unit (t : ℝ) (w : Row) :
    0 ≤ mark C S Frozen f ok t w ∧ mark C S Frozen f ok t w ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem mark_increasing (t : ℝ) : Increasing C S Frozen (mark C S Frozen f ok t) := by
  intro w _ e he hf hs
  by_cases ha : reach C S Frozen f ok t w
  · have hb : reach C S Frozen f ok t (toggle S e w) := by
      obtain ⟨x,hx,ho,ht,hp⟩ := ha
      exact ⟨x,hx,ho,ht,Relation.ReflTransGen.tail hp ⟨e,he,hf,hs,toggle_on he⟩⟩
    rw [mark,mark,if_pos ha,if_pos hb]
  rw [mark,if_neg ha]
  exact (mark_unit _ _).1

theorem Agrees.mark_eq (h : Agrees C S Frozen f ok) (hw : w ∈ C) (ho : ok w) (t : ℝ) :
    mark C S Frozen f ok t w = if f w = t then 1 else 0 := by
  have ha : reach C S Frozen f ok t w ↔ f w = t := by
    constructor
    · rintro ⟨x,hx,hx',ht,hp⟩
      exact (h.compare x hx w hw hx' ho hp).symm.trans ht
    · intro ht
      exact ⟨w,hw,ho,ht,Relation.ReflTransGen.refl⟩
  exact if_congr ha rfl rfl

theorem Agrees.cover (h : Agrees C S Frozen f ok) (hw : w ∈ C) :
    1 ≤ mark C S Frozen f ok 1 w + mark C S Frozen f ok (-1) w + bad ok w := by
  by_cases ho : ok w
  · rw [h.mark_eq hw ho,h.mark_eq hw ho,bad,if_pos ho]
    rcases h.sign w hw ho with ht|ht <;> norm_num [ht]
  rw [bad,if_neg ho]
  exact le_add_of_nonneg_left (add_nonneg (mark_unit _ _).1 (mark_unit _ _).1)

theorem Agrees.overlap (h : Agrees C S Frozen f ok) (hw : w ∈ C) :
    mark C S Frozen f ok 1 w * mark C S Frozen f ok (-1) w ≤ bad ok w := by
  by_cases ho : ok w
  · rw [h.mark_eq hw ho,h.mark_eq hw ho,bad,if_pos ho]
    rcases h.sign w hw ho with ht|ht <;> norm_num [ht]
  rw [bad,if_neg ho]
  exact mul_le_one₀ (mark_unit _ _).2 (mark_unit _ _).1 (mark_unit _ _).2

theorem Agrees.vote_error (h : Agrees C S Frozen f ok) (P : Row → Prop) (hw : w ∈ C) :
    (f w - vote P w)^2 ≤ 4 * (bad ok w +
      other P (mark C S Frozen f ok 1) (mark C S Frozen f ok (-1)) w) := by
  unfold other vote
  by_cases ho : ok w
  · rw [h.mark_eq hw ho,h.mark_eq hw ho,bad,if_pos ho]
    rcases h.sign w hw ho with ht|ht <;> split <;> norm_num [ht]
  rw [bad,if_neg ho]
  have hb := abs_le.mp (h.bound w)
  have hu := (mark_unit (C:=C) (S:=S) (Frozen:=Frozen) (f:=f) (ok:=ok) 1 w).1
  have hv := (mark_unit (C:=C) (S:=S) (Frozen:=Frozen) (f:=f) (ok:=ok) (-1) w).1
  split <;> nlinarith only [hb.1,hb.2,hu,hv]

theorem Valid.prefer_stable (h : Valid C I b S) (L : List Proposal) (u v : Row → ℝ)
    (he : e ∈ L) (hw : w ∈ C) :
    prefer S L u v (toggle S e w) ↔ prefer S L u v w := by
  unfold prefer
  rw [h.avg_fixed L (u:=v) (.inl he) w hw,h.avg_fixed L (u:=u) (.inl he) w hw]

theorem Valid.other_sum (h : Valid C I b S) (L : List Proposal) (u v : Row → ℝ) :
    (∑ w ∈ C, other (prefer S L u v) u v w) =
      ∑ w ∈ C, min (avg S L u w) (avg S L v w) := by
  rw [← h.sum_avg L]
  refine sum_congr rfl fun w hw => ?_
  unfold other
  rw [h.avg_if L (prefer S L u v) (fun _ he _ hw => h.prefer_stable L u v he hw) v u w hw]
  unfold prefer
  split
  next hn => exact (min_eq_right hn).symm
  next hn => exact (min_eq_left (le_of_not_ge hn)).symm

/-- On the cube with frozen bits fixed, the predicted order is constant and
its total squared error is charged to exceptional rows. -/
theorem Valid.majority (h : Valid C I b S) (ha : Agrees C S Frozen f ok)
    (L : List Proposal) (hL : ∀ e ∈ L, ¬ Frozen e) :
    ∃ r : Row → ℝ, (∀ e ∈ L, Fixed C S e r) ∧
      (∑ w ∈ C, (f w - r w)^2) ≤ 16 * ∑ w ∈ C, bad ok w := by
  let u := mark C S Frozen f ok 1
  let v := mark C S Frozen f ok (-1)
  let P := prefer S L u v
  refine ⟨vote P,?_,?_⟩
  · intro e he w hw
    exact if_congr (h.prefer_stable L u v he hw) rfl rfl
  have hm : ∀ w ∈ C, min (avg S L u w) (avg S L v w) ≤ 3 * avg S L (bad ok) w :=
    h.min_bound L hL (mark_increasing _) (mark_increasing _)
      (fun w _ => mark_unit _ w) (fun w _ => mark_unit _ w)
      (bad ok) (fun w _ => bad_unit ok w) (fun _ hw => ha.cover hw) (fun _ hw => ha.overlap hw)
  have hm' := sum_le_sum hm
  rw [← mul_sum,h.sum_avg,← h.other_sum] at hm'
  have he := sum_le_sum (s:=C) (fun w hw => ha.vote_error P hw)
  rw [← mul_sum,sum_add_distrib] at he
  dsimp only [P,u,v] at hm' he ⊢
  linarith only [hm',he]

end
end Noodle.Polar
