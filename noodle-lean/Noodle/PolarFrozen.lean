import Noodle.PolarMajority

/-! Completing a refresh by averaging the frozen coordinates one at a time. -/
namespace Noodle.Polar
open Finset Weight
open scoped Classical
noncomputable section

def cost (C : Finset Row) (S : Row → Finset Proposal) (f : Row → ℝ) (e : Proposal) : ℝ :=
  ∑ w ∈ C, (f w - f (toggle S e w))^2

variable {C : Finset Row} {I : Finset ℤ} {b : ℤ} {S : Row → Finset Proposal}
  {Frozen : Proposal → Prop} {w : Row} {e : Proposal} {f : Row → ℝ} {ok : Row → Prop}

theorem cost_nonneg (C : Finset Row) (S : Row → Finset Proposal) (f : Row → ℝ) (e : Proposal) :
    0 ≤ cost C S f e := sum_nonneg fun _ _ => sq_nonneg _

theorem Valid.step_error (h : Valid C I b S) (e : Proposal) (f r : Row → ℝ) :
    (∑ w ∈ C, (f w - step S e r w)^2) ≤ (∑ w ∈ C, (f w - r w)^2) + cost C S f e := by
  let a := fun w => (f w - step S e r w)^2
  let d := fun w => (f w - r w)^2
  have hp : ∀ w ∈ C, a w + a (toggle S e w) ≤ d w + d (toggle S e w) +
      2 * (f w - f (toggle S e w))^2 := by
    intro w hw
    dsimp only [a,d]
    rw [h.step_fixed e r w hw,step]
    linarith only [sq_nonneg ((f w - r w) - (f (toggle S e w) - r (toggle S e w))),
      sq_nonneg (f w - f (toggle S e w))]
  have hs := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    h.sum_toggle e a,h.sum_toggle e d] at hs
  change (∑ w ∈ C, a w) ≤ (∑ w ∈ C, d w) + _
  unfold cost
  linarith only [hs]

theorem Valid.avg_error (h : Valid C I b S) (L : List Proposal) (f r : Row → ℝ) :
    (∑ w ∈ C, (f w - avg S L r w)^2) ≤
      (∑ w ∈ C, (f w - r w)^2) + (L.map (cost C S f)).sum := by
  induction L with
  | nil => simp [avg]
  | cons e L ih =>
    rw [avg,List.map_cons,List.sum_cons]
    linarith only [h.step_error e f (avg S L r),ih]

theorem Valid.cost_sum (h : Valid C I b S) (Frozen : Proposal → Prop) (f : Row → ℝ) :
    (∑ e ∈ proposals I with Frozen e, cost C S f e) =
      ∑ w ∈ C, ∑ e ∈ S w, if Frozen e then (f w - f (exch w e.1 e.2))^2 else 0 := by
  unfold cost
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_filter]
  refine (sum_subset (h.subset hw) (f:=fun e => if Frozen e then
    (f w - f (toggle S e w))^2 else 0) ?_).symm.trans ?_
  · intro e _ he
    simp [toggle_off he]
  refine sum_congr rfl fun e he => ?_
  rw [toggle_on he,turn]

theorem Valid.full (h : Valid C I b S) (ha : Agrees C S Frozen f ok) :
    ∃ r : Row → ℝ, (∀ w ∈ C, ∀ e ∈ S w, r (exch w e.1 e.2) = r w) ∧
      (∑ w ∈ C, (f w - r w)^2) ≤
        16 * ((∑ w ∈ C, bad ok w) +
          ∑ w ∈ C, ∑ e ∈ S w, if Frozen e then (f w - f (exch w e.1 e.2))^2 else 0) := by
  let L := ((proposals I).filter fun e => ¬ Frozen e).toList
  let T := (proposals I).filter Frozen
  have hL : ∀ e ∈ L, ¬ Frozen e :=
    fun _ he => (mem_filter.mp (mem_toList.mp he)).2
  obtain ⟨r,hfix,hr⟩ := h.majority ha L hL
  refine ⟨avg S T.toList r,?_,?_⟩
  · intro w hw e he
    have hh : e ∈ T.toList ∨ Fixed C S e r := by
      by_cases hf : Frozen e
      · exact .inl (mem_toList.mpr (mem_filter.mpr ⟨h.subset hw he,hf⟩))
      exact .inr (hfix e (mem_toList.mpr (mem_filter.mpr ⟨h.subset hw he,hf⟩)))
    have heq := h.avg_fixed T.toList hh w hw
    rwa [toggle_on he,turn] at heq
  have hs := h.avg_error T.toList f r
  rw [sum_map_toList] at hs
  have hn : 0 ≤ ∑ e ∈ T, cost C S f e := sum_nonneg fun _ _ => cost_nonneg ..
  rw [← h.cost_sum]
  change (∑ w ∈ C, (f w - avg S T.toList r w)^2) ≤
    16 * ((∑ w ∈ C, bad ok w) + ∑ e ∈ T, cost C S f e)
  linarith only [hs,hr,hn]

end
end Noodle.Polar
