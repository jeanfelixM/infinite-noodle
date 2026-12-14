import Noodle.Invariant
import Noodle.AnchorShift

/-! If there is a positive probability of survival, both anchor tails exist a.s. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

def Survival (x : Sample) := ∃ i, Live x i

theorem test_survival : Test Survival := test_ex test_live
theorem survival_invariant : EvenInvariant Survival :=
  fun d _ _ => exists_shift d (fun _ => live_shift)

theorem survival_dichotomy :
    (∀ᵐ x ∂law, ¬Survival x) ∨ ∀ᵐ x ∂law, Survival x :=
  survival_invariant.zero_one test_survival

def Vacant (n : ℕ) (x : Sample) := ∀ i, i ∈ win n → ¬Live x i

theorem test_vacant (n : ℕ) : Test (Vacant n) := by
  apply test_all; intro i
  exact (test_const _).imply (test_live i).no

theorem vacant_vanish (hs : ∀ᵐ x ∂law, Survival x) :
    Tendsto (fun n => prob (Vacant n)) atTop (𝓝 0) := by
  apply prob_vanish test_vacant
  filter_upwards [hs] with x hx
  obtain ⟨i,hi⟩ := hx
  exact eventually_atTop.mpr ⟨i.natAbs,fun n hn hv =>
    hv i (mem_Icc.mpr (by omega)) hi⟩

theorem ae_roams (hs : ∀ᵐ x ∂law, Survival x) : ∀ᵐ x ∂law, Roams x := by
  have hh (P : ℤ → Prop) (h : ∀ n : ℕ, ∃ d : ℤ, ∀ i ∈ win n, P (i+d)) :
      ∀ᵐ x ∂law, ∃ i, P i ∧ Live x i := by
    suffices hp : ∀ᵐ x ∂law, ¬¬∃ i, P i ∧ Live x i by simpa using hp
    apply ae_of_prob_small
    intro ε he
    obtain ⟨n,hn⟩ := ((vacant_vanish hs).eventually (gt_mem_nhds he)).exists
    obtain ⟨d,hd⟩ := h n
    apply le_trans _ (le_of_lt hn)
    rw [← (test_vacant n).preserved (law_shift d)]
    exact prob_mono (fun x hx i hi hl => hx ⟨i+d,hd i hi,live_shift.mp hl⟩)
  have hr : ∀ᵐ x ∂law, ∀ a, ∃ i, a ≤ i ∧ Live x i :=
    ae_all_iff.mpr (fun a => hh _ (fun n =>
      ⟨a+n,fun i hi => by have := mem_Icc.mp hi; omega⟩))
  have hl : ∀ᵐ x ∂law, ∀ a, ∃ i, i ≤ a ∧ Live x i :=
    ae_all_iff.mpr (fun a => hh _ (fun n =>
      ⟨a-n,fun i hi => by have := mem_Icc.mp hi; omega⟩))
  exact hr.and hl

theorem Roams.distinct_right (h : Roams x) (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, anchor x a ≠ anchor x n :=
  eventually_atTop.mpr ⟨(anchor x a).toNat+1,fun n hn => by
    have := h.anchor_ge n
    omega⟩

theorem Roams.distinct_left (h : Roams x) (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, anchor x a ≠ anchor x (-(n:ℤ)) := by
  obtain ⟨j,hj,hj'⟩ := h.2 (a-1)
  refine eventually_atTop.mpr ⟨j.natAbs,fun n hn => ?_⟩
  have := h.anchor_le (a:= -(n:ℤ)) (by omega) hj'
  have := h.anchor_ge a
  omega

end
end Noodle

