import Noodle.Far
import Noodle.Anchor

/-! Local order changes next to either protected window. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {n L : ℕ}

def Disturb (r : Bool) (e : Proposal) (n : ℕ) (x : Sample) :=
  Active (x r) e ∧
  (compAt x 0 n ≠ compAt (change r e.1 e.2 x) 0 n ∨
    compAt x 0 (-(n:ℤ)) ≠ compAt (change r e.1 e.2 x) 0 (-(n:ℤ)) ∨
    compAt x (-(n:ℤ)) 0 ≠ compAt (change r e.1 e.2 x) (-(n:ℤ)) 0)

def Disturbs (r : Bool) (L n : ℕ) (x : Sample) :=
  ∃ e ∈ near L, Disturb r e n x

def Fault (r : Bool) (L n : ℕ) (x : Sample) :=
  ∃ e ∈ pairsAt n L, Active (x r) e ∧ compAt x 0 n ≠ compAt (change r e.1 e.2 x) 0 n

theorem test_change (r : Bool) (e : Proposal) (a b : ℤ) :
    Test (fun x => compAt x a b ≠ compAt (change r e.1 e.2 x) a b) :=
  (test_eq (meas_compAt a b) ((meas_compAt a b).comp (law_change r e.1 e.2).measurable)).no

theorem test_disturbs (r : Bool) (L n : ℕ) : Test (Disturbs r L n) := by
  apply test_ex; intro e
  exact (test_const _).both ((test_active r e).both ((test_change r e _ _).either
    ((test_change r e _ _).either (test_change r e _ _))))

theorem test_fault (r : Bool) (L n : ℕ) : Test (Fault r L n) := by
  apply test_ex; intro e
  exact (test_const _).both ((test_active r e).both (test_change r e _ _))

theorem disturb_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (hy : Good y) (uy : UniquePath y) (ry : Roams y) (hey : y = change r e.1 e.2 x) :
    ∀ᶠ n in atTop, ¬ Disturb r e n x := by
  by_cases he : Active (x r) e
  · obtain ⟨N,hN⟩ := compAt_switch_eventually hx ux rx hy uy ry he hey 0
    filter_upwards [eventually_ge_atTop N,rx.distinct_left 0,ry.distinct_left 0]
      with n hn hl hl'
    obtain ⟨h0,h1⟩ := hN n hn
    have h2 : compAt x (-(n:ℤ)) 0 = compAt y (-(n:ℤ)) 0 := by
      rw [compAt_swap hx ux rx hl.symm,compAt_swap hy uy ry hl'.symm,h1]
    rw [Disturb,← hey]
    exact fun h => h.2.elim (fun f => f h0) (fun f => f.elim (fun q => q h1) (fun q => q h2))
  · exact Eventually.of_forall fun _ h => he h.1

def Typical (x : Sample) := Good x ∧ UniquePath x ∧ Roams x

theorem ae_typical (hs : ∀ᵐ x ∂law, Survival x) : ∀ᵐ x ∂law, Typical x :=
  ae_good.and (ae_unique.and (ae_roams hs))

theorem disturb_vanish (hs : ∀ᵐ x ∂law, Survival x) (r : Bool) (L : ℕ) :
    Tendsto (fun n => prob (Disturbs r L n)) atTop (𝓝 0) := by
  apply prob_vanish (test_disturbs r L)
  have hc : ∀ᵐ x ∂law, ∀ e : Proposal, Typical (change r e.1 e.2 x) :=
    ae_all_iff.mpr (fun e => ae_preserved (law_change _ _ _) (ae_typical hs))
  filter_upwards [ae_typical hs,hc] with x hx hx'
  have ht : ∀ᶠ n in atTop, ∀ e ∈ near L, ¬Disturb r e n x := by
    refine (eventually_all_finset _).mpr (fun e _ => ?_)
    obtain ⟨hy,uy,ry⟩ := hx' e
    exact disturb_eventually hx.1 hx.2.1 hx.2.2 hy uy ry rfl
  filter_upwards [ht] with n hn
  rintro ⟨e,he,h⟩
  exact hn e he h

theorem fault_translate (h : Fault r L n x) :
    Disturbs r L n x ∨ Disturbs r L n (shift n x) := by
  obtain ⟨e,he,ha,hn⟩ := h
  rcases mem_union.mp he with hi|hi
  · exact .inl ⟨e,hi,ha,.inl hn⟩
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
  let y := change r (f.1+n) (f.2+n) x
  have he : change r f.1 f.2 (shift n x) = shift n y := (shift_change n x r f.1 f.2).symm
  have hact : Active (shift n x r) f := active_slide.mpr ha
  change compAt x 0 n ≠ compAt y 0 n at hn
  refine .inr ⟨f,hf,hact,.inr ?_⟩
  rw [he]
  by_cases hp : (n:ℤ)%2=0
  · right
    simpa only [compAt_even _ _ _ hp,neg_add_cancel,zero_add]
  · left
    simpa only [compAt_odd _ _ _ hp,neg_add_cancel,zero_add]

theorem fault_vanish (hs : ∀ᵐ x ∂law, Survival x) (r : Bool) (L : ℕ) :
    Tendsto (fun n => prob (Fault r L n)) atTop (𝓝 0) := by
  have h := (disturb_vanish hs r L).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => prob_nonneg _) ?_
  intro n
  change prob (Fault r L n) ≤ 2 * prob (Disturbs r L n)
  rw [two_mul]
  conv_rhs => rhs; rw [← (test_disturbs r L n).preserved (law_shift n)]
  exact prob_le_add (fun _ => fault_translate)

def faultCost (r : Bool) (L n : ℕ) (x : Sample) : ℝ :=
  (8 * ((near L).card:ℝ)) * bit (Fault r L n x)

theorem faultCost_int (r : Bool) (L n : ℕ) : Integrable (faultCost r L n) law :=
  (test_fault r L n).int.const_mul _

theorem faultCost_vanish (hs : ∀ᵐ x ∂law, Survival x) (r : Bool) (L : ℕ) :
    Tendsto (fun n => ∫ x, faultCost r L n x ∂law) atTop (𝓝 0) := by
  have h := (fault_vanish hs r L).const_mul (8 * ((near L).card:ℝ))
  rw [mul_zero] at h
  exact h.congr (fun n => by rw [← (test_fault r L n).expect,← integral_const_mul]; rfl)

theorem short_to_fault (r : Bool) (L n : ℕ) (x : Sample) :
    shortCost (pairsAt n L) (fun w => compAt (setRow x r w) 0 n) (x r) ≤ faultCost r L n x := by
  have hs : ((pairsAt n L).card:ℝ) ≤ 2*((near L).card:ℝ) := by
    have hh : (pairsAt n L).card ≤ 2*(near L).card := by
      refine (card_union_le ..).trans ?_
      have hv : ((near L).image (liftPair n)).card ≤ _ := card_image_le
      omega
    exact_mod_cast hh
  unfold shortCost
  have ht (e : Proposal) (he : e ∈ pairsAt n L) :
      (if Active (x r) e then (compAt x 0 n - compAt (change r e.1 e.2 x) 0 n)^2 else 0)
          ≤ 4 * bit (Fault r L n x) := by
    by_cases ha : Active (x r) e
    · rw [if_pos ha]
      by_cases h : compAt x 0 n = compAt (change r e.1 e.2 x) 0 n
      · rw [h,sub_self]; nlinarith [bit_nonneg (Fault r L n x)]
      · rw [bit,if_pos (show Fault r L n x from ⟨e,he,ha,h⟩)]
        rcases compAt_values x 0 n with h1|h1 <;>
          rcases compAt_values (change r e.1 e.2 x) 0 n with h2|h2 <;> norm_num [h1,h2]
    · rw [if_neg ha]; exact mul_nonneg (by norm_num) (bit_nonneg _)
  have hsum := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at hsum
  simp only [setRow_same]
  refine hsum.trans ?_
  unfold faultCost
  nlinarith [mul_le_mul_of_nonneg_right hs (bit_nonneg (Fault r L n x))]

end
end Noodle

