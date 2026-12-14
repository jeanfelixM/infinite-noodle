import Noodle.Law

open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

def Test (P : Sample → Prop) : Prop := MeasurableSet {x | P x}
def prob (P : Sample → Prop) : ℝ := law.real {x | P x}
def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_true : bit True = 1 := if_pos trivial
@[simp] theorem bit_false : bit False = 0 := if_neg id
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit,hp,h hp]
  · simpa [bit,hp] using bit_nonneg q

theorem Test.of_iff (hp : Test P) (h : ∀ x, P x ↔ Q x) : Test Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ hp

theorem test_const (p : Prop) : Test (fun _ => p) := by
  unfold Test
  by_cases h : p <;> simp [h]

theorem Test.no (hp : Test P) : Test (fun x => ¬P x) := MeasurableSet.compl hp

theorem Test.both (hp : Test P) (hq : Test Q) : Test (fun x => P x ∧ Q x) :=
  MeasurableSet.inter hp hq

theorem Test.either (hp : Test P) (hq : Test Q) : Test (fun x => P x ∨ Q x) :=
  MeasurableSet.union hp hq

theorem Test.imply (hp : Test P) (hq : Test Q) : Test (fun x => P x → Q x) :=
  (hp.no.either hq).of_iff (fun _ => or_iff_not_imp_left.trans (by simp))

theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun x => P x ↔ Q x) :=
  ((hp.imply hq).both (hq.imply hp)).of_iff (fun _ => iff_iff_implies_and_implies.symm)

theorem test_all [Countable α] {p : Sample → α → Prop} (h : ∀ a, Test (fun x => p x a)) :
    Test (fun x => ∀ a, p x a) := by
  unfold Test
  rw [Set.ofPred_forall (fun a x => p x a)]
  exact MeasurableSet.iInter h

theorem test_ex [Countable α] {p : Sample → α → Prop} (h : ∀ a, Test (fun x => p x a)) :
    Test (fun x => ∃ a, p x a) := by
  unfold Test
  rw [Set.ofPred_exists (fun a x => p x a)]
  exact MeasurableSet.iUnion h

theorem test_eq [MeasurableSpace α] [MeasurableEq α] {f g : Sample → α}
    (hf : Measurable f) (hg : Measurable g) : Test (fun x => f x = g x) :=
  measurableSet_eq_fun hf hg

theorem Test.comp (hp : Test P) {f : Sample → Sample} (hf : Measurable f) :
    Test (fun x => P (f x)) := hf hp

theorem Test.meas (hp : Test P) : Measurable (fun x => bit (P x)) :=
  Measurable.ite hp measurable_const measurable_const

theorem Test.int (hp : Test P) : Integrable (fun x => bit (P x)) law := by
  apply Integrable.of_bound hp.meas.aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bit_nonneg _)]; exact bit_le _

theorem Test.expect (hp : Test P) :
    (∫ x, bit (P x) ∂law) = prob P := by
  have he : (fun x => bit (P x)) = {x | P x}.indicator (1 : Sample → ℝ) := by
    ext x; simp [Set.indicator,bit]
  rw [he]
  exact integral_indicator_one hp

theorem Test.preserved (hp : Test P) {f : Sample → Sample} (hf : MeasurePreserving f law law) :
    prob (fun x => P (f x)) = prob P := hf.measureReal_preimage (MeasurableSet.nullMeasurableSet hp)

theorem prob_nonneg (P : Sample → Prop) : 0 ≤ prob P := measureReal_nonneg

theorem prob_mono (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  measureReal_mono (fun x => h x)

theorem prob_le_add {R : Sample → Prop} (h : ∀ x, P x → Q x ∨ R x) :
    prob P ≤ prob Q + prob R :=
  (prob_mono h).trans (measureReal_union_le {x | Q x} {x | R x})

theorem prob_congr (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  congrArg prob (funext fun x => propext (h x))

theorem prob_zero : prob P = 0 ↔ ∀ᵐ x ∂law, ¬P x := by
  rw [prob,measureReal_eq_zero_iff,ae_iff]
  simp

theorem ae_of_prob_small (h : ∀ ε : ℝ, 0 < ε → prob P ≤ ε) : ∀ᵐ x ∂law, ¬P x :=
  prob_zero.mp (le_antisymm (le_of_forall_pos_le_add (by simpa)) (prob_nonneg _))

theorem prob_one {P : Sample → Prop} (hp : Test P) : prob (fun x => ¬ P x) = 1 - prob P :=
  by
    change law.real {x | P x}ᶜ = 1 - law.real {x | P x}
    rw [measureReal_compl hp]; simp

theorem count_expect {s : Finset α} {P : Sample → α → Prop}
    (hp : ∀ i, Test (fun x => P x i)) :
    (∫ x, ((s.filter (P x)).card:ℝ) ∂law) = ∑ i ∈ s, prob (fun x => P x i) := by
  have h (x : Sample) : ((s.filter (P x)).card:ℝ) = ∑ i ∈ s, bit (P x i) := by
    rw [Finset.card_filter,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by by_cases h : P x i <;> simp [h,bit]
  simp_rw [h]
  rw [integral_finsetSum s (fun i _ => (hp i).int)]
  exact sum_congr rfl fun i _ => (hp i).expect

theorem prob_vanish {T : ℕ → Sample → Prop} (ht : ∀ n, Test (T n))
    (h : ∀ᵐ x ∂law, ∀ᶠ n in atTop, ¬T n x) :
    Tendsto (fun n => prob (T n)) atTop (𝓝 0) := by
  have hf (n : ℕ) : ∀ᵐ x ∂law, ‖bit (T n x)‖ ≤ (1:ℝ) :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bit_nonneg _)]; exact bit_le _
  have hlim : ∀ᵐ x ∂law, Tendsto (fun n => bit (T n x)) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    apply EventuallyEq.tendsto
    filter_upwards [hx] with n hn
    simp [bit,hn]
  have hh := tendsto_integral_of_dominated_convergence (μ:=law) (fun _ => (1:ℝ))
    (F:=fun n x => bit (T n x)) (f:=fun _ => 0)
    (fun n => (ht n).meas.aestronglyMeasurable) (integrable_const _) hf hlim
  simp only [integral_zero] at hh
  exact hh.congr (fun n => (ht n).expect)

end
end Noodle

