import Noodle.Windows
import Noodle.Cube

/-! Local stability of invariant events and the zero-one law. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

def EvenInvariant (P : Sample → Prop) : Prop :=
  ∀ d : ℤ, d%2=0 → ∀ x, P (shift d x) ↔ P x

theorem EvenInvariant.rewire (hi : EvenInvariant P) (hp : Test P) (r : Bool) :
    ∀ᵐ x ∂law, ∀ w, Rewire (x r) w → (P (setRow x r w) ↔ P x) := by
  have hh : ∀ᵐ x ∂law, ∀ i j, P (change r i j x) ↔ P x := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hp.stable hi
      (law_change r i j) ⟨max i j,?_⟩))
    intro x s k hk
    by_cases h : s=r
    · subst s; rw [change,setRow_apply,exch_of_ne _ (by omega) (by omega)]
    · simp [change,h]
  filter_upwards [ae_rewire hh r] with x hx w hw
  induction hw with
  | refl => rw [setRow_same]
  | @tail w u h1 h2 ih =>
    obtain ⟨a,b,rfl⟩ := h2
    have hu := hx _ h1 a b
    simp only [change,setRow_apply,setRow_setRow] at hu
    exact hu.trans ih

theorem EvenInvariant.toggle_bit (hi : EvenInvariant P) (hp : Test P) (r : Bool) (i : ℤ) :
    ∀ᵐ x ∂law, P (toggle r i x) ↔ P x := by
  refine hp.stable hi (law_toggle _ _) ⟨i,?_⟩
  intro x s k hk
  by_cases h : s=r
  · subst s; simp [toggle,ne_of_gt hk]
  · simp [toggle,h]

abbrev Coord := Bool × ℤ
def writeBit (p : Coord) (b : Bool) (x : Sample) :=
  setRow x p.1 (Function.update (x p.1) p.2 b)

theorem writeBit_meas (p : Coord) (b : Bool) : Measurable (writeBit p b) := by
  apply measurable_pi_lambda; intro s
  apply measurable_pi_lambda; intro i
  by_cases h : s = p.1
  · subst s
    by_cases he : i = p.2
    · subst i; simp [writeBit]
    · simp only [writeBit,setRow_apply,Function.update_of_ne he]
      exact meas_sample _ _
  · simp only [writeBit,setRow_other _ _ h]
    exact meas_sample _ _

theorem writeBit_same (p : Coord) (x : Sample) : writeBit p (x p.1 p.2) x = x := by
  simp [writeBit]
theorem writeBit_opp (p : Coord) (x : Sample) :
    writeBit p (!x p.1 p.2) x = toggle p.1 p.2 x := rfl

theorem bisect (hp : Test P) (hi : EvenInvariant P) (hq : Test Q) (p : Coord) :
    prob (fun x => P x ∧ Q (writeBit p true x)) +
    prob (fun x => P x ∧ Q (writeBit p false x)) =
    2 * prob (fun x => P x ∧ Q x) := by
  have h0 := hp.both (hq.comp (writeBit_meas p true))
  have h1 := hp.both (hq.comp (writeBit_meas p false))
  have h2 := hp.both hq
  have h3 := h2.comp (law_toggle p.1 p.2).measurable
  have he := h2.preserved (law_toggle p.1 p.2)
  rw [two_mul,← h0.expect,← h1.expect,← integral_add h0.int h1.int]
  conv_rhs => rhs; rw [← he]
  rw [← h2.expect,← h3.expect,← integral_add h2.int h3.int]
  apply integral_congr_ae
  filter_upwards [hi.toggle_bit hp p.1 p.2] with x hx
  have h := writeBit_same p x
  have h' := writeBit_opp p x
  cases e : x p.1 p.2 <;> simp only [e,Bool.not_false,Bool.not_true] at h h' <;>
    simp only [hx,h,h',add_comm]

def Depends (S : Finset Coord) (Q : Sample → Prop) :=
  ∀ x y, (∀ p ∈ S, x p.1 p.2 = y p.1 p.2) → (Q x ↔ Q y)

theorem Depends.erase {S : Finset Coord} {p : Coord} (h : Depends (insert p S) Q) (b : Bool) :
    Depends S (fun x => Q (writeBit p b x)) := by
  intro x y he
  apply h
  intro q hq
  rcases mem_insert.mp hq with hq|hq
  · subst q; simp [writeBit]
  by_cases hs : q.1 = p.1
  · by_cases hi : q.2 = p.2
    · simp [writeBit,hs,hi]
    · simpa [writeBit,hs,hi] using he q hq
  · simpa [writeBit,hs] using he q hq

theorem EvenInvariant.local_indep (hi : EvenInvariant P) (hp : Test P)
    {S : Finset Coord} (hq : Test Q) (hd : Depends S Q) :
    prob (fun x => P x ∧ Q x) = prob P * prob Q := by
  induction S using Finset.induction_on generalizing Q with
  | empty =>
    have hh := hd (fun _ _ => false)
    by_cases ht : Q (fun _ _ => false)
    · have h : ∀ x, Q x := fun x => (hh x (by simp)).mp ht
      rw [prob_congr (P:=fun x => P x ∧ Q x) (Q:=P) (fun x => by simp [h x])]
      have he : prob Q = 1 := by simp [prob,h]
      rw [he,mul_one]
    · have h : ∀ x, ¬Q x := fun x hx => ht ((hh x (by simp)).mpr hx)
      have h0 : prob Q = 0 := prob_zero.mpr (Eventually.of_forall h)
      rw [h0,mul_zero]
      exact prob_zero.mpr (Eventually.of_forall fun x hx => h _ hx.2)
  | @insert p S _ ih =>
    have ha := bisect hp hi hq p
    have hb := bisect (test_const True) (by intro d _ x; rfl) hq p
    simp only [true_and] at hb
    rw [ih (hq.comp (writeBit_meas p true)) (hd.erase _),
      ih (hq.comp (writeBit_meas p false)) (hd.erase _),← mul_add,hb] at ha
    linarith

theorem EvenInvariant.zero_one (hi : EvenInvariant P) (hp : Test P) :
    (∀ᵐ x ∂law, ¬P x) ∨ ∀ᵐ x ∂law, P x := by
  have hh : prob P ≤ prob P * prob P := by
    apply le_of_forall_pos_le_add
    intro ε he
    have hP := prob_nonneg P
    have hpc : prob P ≤ 1 := by
      have h := prob_nonneg (fun x => ¬P x)
      rw [prob_one hp] at h; linarith
    obtain ⟨n,Q,hq,hl,heq⟩ := hp.approx (half_pos he)
    have hd : Depends (univ ×ˢ win n) Q :=
      fun x y h => hl x y fun r i hi => h (r,i) (mem_product.mpr ⟨mem_univ _,hi⟩)
    have hq' := hi.local_indep hp hq hd
    let bad (x : Sample) := ¬ (P x ↔ Q x)
    have ha : prob P ≤ prob (fun x => P x ∧ Q x) + prob bad :=
      prob_le_add (by intro x hx; unfold bad; tauto)
    have hb : prob Q ≤ prob P + prob bad :=
      prob_le_add (by intro x hx; unfold bad; tauto)
    change prob bad < ε/2 at heq
    have hc := mul_le_mul_of_nonneg_left hb hP
    have hv := mul_le_mul_of_nonneg_right hpc (prob_nonneg bad)
    linarith
  by_cases hz : prob P = 0
  · exact .inl (prob_zero.mp hz)
  · right
    have hpos := (prob_nonneg P).lt_of_ne (Ne.symm hz)
    have hc : 1 ≤ prob P := le_of_mul_le_mul_left (by simpa) hpos
    have h : prob (fun x => ¬P x) = 0 :=
      le_antisymm (by rw [prob_one hp]; linarith) (prob_nonneg _)
    simpa using prob_zero.mp h

end
end Noodle

