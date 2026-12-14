import Noodle.Roams
import Noodle.Branches

/-! Holding a pair of finite windows fixed predicts the two random anchors. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {ε : ℝ} {a b : ℤ}

theorem prob_fail_both (P Q : Sample → Prop) :
    prob (fun x => ¬(P x ∧ Q x)) ≤ prob (fun x => ¬ P x) + prob (fun x => ¬ Q x) :=
  prob_le_add (by intro x; tauto)

theorem finite_predict (S : Finset ℤ) (hε : 0 < ε) :
    ∃ (R : ℕ) (P : Sample → Prop), Test P ∧ prob (fun x => ¬ P x) < ε ∧
      ∀ x y, P x → P y → Agree R x y → ∀ i ∈ S, anchor x 0 = i ↔ anchor y 0 = i := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0,fun _ => True,test_const _,?_,by simp⟩
    simpa [prob] using hε
  | @insert i S _ ih =>
    obtain ⟨m,P,hp,hb,hm⟩ := ih (half_pos hε)
    obtain ⟨n,Q,hq,hl,he⟩ := (test_anchor 0 i).approx (half_pos hε)
    let T (x : Sample) := anchor x 0 = i ↔ Q x
    refine ⟨max m n,fun x => P x ∧ T x,hp.both ((test_anchor _ _).iff hq),
      (prob_fail_both P T).trans_lt ?_,?_⟩
    · change prob (fun x => ¬T x) < ε/2 at he
      linarith
    · intro x y hx hy ha j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        exact hx.2.trans ((hl x y (ha.shrink (le_max_right ..))).trans hy.2.symm)
      · exact hm x y hx.1 hy.1 (ha.shrink (le_max_left ..)) j h

theorem predict_anchor (hε : 0 < ε) :
    ∃ (R : ℕ) (P : Sample → Prop), Test P ∧ prob (fun x => ¬ P x) < ε ∧
      ∀ x y, P x → P y → Agree R x y → anchor x 0 = anchor y 0 := by
  let T (k : ℕ) (x : Sample) := anchor x 0 ∈ win k
  have ht (k : ℕ) : Test (T k) := by
    have hh : Test (fun x => ∃ j, anchor x 0 = j ∧ j ∈ win k) := by
      apply test_ex; intro j; exact (test_anchor _ _).both (test_const _)
    exact hh.of_iff (by intro x; simp [T])
  have hs : Tendsto (fun k => prob (fun x => ¬ T k x)) atTop (𝓝 0) := by
    apply prob_vanish (fun k => (ht k).no)
    apply Eventually.of_forall; intro x
    refine eventually_atTop.mpr ⟨(anchor x 0).natAbs,fun k hk hn => ?_⟩
    exact hn (mem_Icc.mpr (by omega))
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨R,P,hp,hb,hr⟩ := finite_predict (win k) (half_pos hε)
  refine ⟨R,fun x => P x ∧ T k x,hp.both (ht k),(prob_fail_both P (T k)).trans_lt ?_,?_⟩
  · change prob (fun x => ¬ T k x) < ε/2 at hk
    linarith
  · intro x y hx hy h
    exact ((hr x y hx.1 hy.1 h _ hx.2).mp rfl).symm

def protect (n : ℤ) (R : ℕ) := win R ∪ (win R).image (fun i => i+n)
def ProtectedPair (n : ℤ) (H : Finset ℤ) (P : Sample → Prop) :=
  ∀ y z : Sample, P y → P z → (∀ s : Bool, ∀ i ∈ H, y s i = z s i) →
    anchor y 0 = anchor z 0 ∧ anchor y n = anchor z n

theorem predict_pair (hε : 0 < ε) :
    ∃ R : ℕ, ∀ n : ℤ, ∃ P, Test P ∧ prob (fun x => ¬P x) < ε ∧
      ProtectedPair n (protect n R) P := by
  obtain ⟨R,P,hp,hb,h⟩ := predict_anchor (half_pos hε)
  refine ⟨R,fun n => ⟨fun x => P x ∧ P (shift n x),hp.both (hp.comp (law_shift n).measurable),
    (prob_fail_both _ _).trans_lt ?_,?_⟩⟩
  · rw [hp.no.preserved (law_shift n)]
    linarith
  · intro y z hy hz hfix
    have h1 := h y z hy.1 hz.1 (fun s i hi => hfix _ _ (mem_union_left _ hi))
    have h2 := h _ _ hy.2 hz.2 (fun s i hi =>
      hfix s (i+n) (mem_union_right _ (mem_image_of_mem _ hi)))
    have hh := congrArg (fun a : ℤ => a+n) h2
    exact ⟨h1,by simpa only [anchor_shift,zero_add] using hh⟩

theorem protect_size (n : ℤ) (R : ℕ) : ((protect n R).card:ℝ) ≤ 2 * ((win R).card:ℝ) := by
  have ht : (protect n R).card ≤ 2*(win R).card := by
    refine (card_union_le ..).trans ?_
    have hh : ((win R).image (fun i => i+n)).card ≤ _ := card_image_le
    omega
  exact_mod_cast ht

theorem predict_order (a b : ℤ) (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Sample → ℝ), Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x y, Agree m x y → g x = g y) ∧
      (∫ x, (g x - compAt x a b)^2 ∂law) < ε := by
  obtain ⟨m,Q,hq,hl,he⟩ := (test_comparison a b).approx (show 0<ε/4 by linarith)
  let g (x : Sample) := if Q x then (1:ℝ) else -1
  refine ⟨m,g,Measurable.ite hq measurable_const measurable_const,
    fun x => by unfold g; split <;> norm_num,fun x y h => by simp only [g,hl x y h],?_⟩
  let B (x : Sample) := ¬ (Before x (anchor x a) (anchor x b) ↔ Q x)
  have ht : Test B := ((test_comparison _ _).iff hq).no
  have hh (x : Sample) : (g x - compAt x a b)^2 = 4 * bit (B x) := by
    by_cases h : Q x <;> by_cases h' : Before x (anchor x a) (anchor x b) <;>
      norm_num [g,compAt,B,h,h',bit]
  simp_rw [hh]
  rw [integral_const_mul,ht.expect]
  change prob B < ε/4 at he
  linarith

end
end Noodle

