import Noodle.Short
import Noodle.Protected

/-! A single additive error simultaneously controls all finite switches. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {C : Finset Row} {I : Finset ℤ} {n L R : ℕ}

theorem RefreshBound.mono {f : Row → ℝ} {a b : ℝ} (h : RefreshBound C I f a)
    (hle : a ≤ b) : RefreshBound C I f b := by
  intro t S hs
  obtain ⟨g,hg,h'⟩ := h t S hs
  exact ⟨g,hg,h'.trans hle⟩

def cost (r : Bool) (R L n : ℕ) (P : Sample → Prop) (x : Sample) : ℝ :=
  16 * (bit (¬P x) + faultCost r L n x +
    8 * ((protect n R).card:ℝ) * bit (FarChord (protect n R) (pairsAt n L) (x r)))

theorem cost_int (r : Bool) (R L n : ℕ) (hp : Test P) : Integrable (cost r R L n P) law :=
  ((hp.no.int.add (faultCost_int r L n)).add
    ((test_farChord r (protect n R) (pairsAt n L)).int.const_mul _)).const_mul _

theorem cost_expect (r : Bool) (R L n : ℕ) (hp : Test P) :
    (∫ x, cost r R L n P x ∂law) =
      16 * (prob (fun x => ¬P x) + (∫ x, faultCost r L n x ∂law) +
      8 * ((protect n R).card:ℝ) *
        prob (fun x => FarChord (protect n R) (pairsAt n L) (x r))) := by
  have ha := hp.no.int
  have hb := faultCost_int r L n
  have hc := test_farChord r (protect n R) (pairsAt n L)
  have hi : Integrable (fun x => bit (¬P x) + faultCost r L n x) law := ha.add hb
  unfold cost
  rw [integral_const_mul,integral_add hi (hc.int.const_mul _),integral_add ha hb,
    integral_const_mul,hp.no.expect,hc.expect]

theorem cost_refresh (hc : ClosedCube C I) (ht : ∀ w ∈ C, Typical (setRow x r w))
    (hfix : ProtectedPair n (protect n R) P) (L : ℕ) :
    RefreshBound C I (fun w => compAt (setRow x r w) 0 n)
      (∑ w ∈ C, cost r R L n P (setRow x r w)) := by
  have hr := refresh_protected_explicit I C x r 0 n (protect n R) (pairsAt n L) P
    hc (fun w hw => (ht w hw).1) (fun w hw => (ht w hw).2.1)
    (fun w hw => (ht w hw).2.2) hfix
  apply hr.mono
  have hh (w : Row) : shortCost (pairsAt n L) (fun v => compAt (setRow x r v) 0 n) w ≤
      faultCost r L n (setRow x r w) := by
    simpa only [setRow_setRow,setRow_apply] using short_to_fault r L n (setRow x r w)
  have he (p : Prop) : bit (¬p) = if p then 0 else 1 := by by_cases h : p <;> simp [h,bit]
  simp only [cost,he,setRow_apply,← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (sum_le_sum (fun w _ => hh w)) _) _) (by norm_num)

def UniformRefresh (r : Bool) (n : ℕ) (F : Sample → ℝ) :=
  ∀ I : Finset ℤ, ∀ᵐ x ∂law, RefreshBound (cube I (x r)) I
    (fun w => compAt (setRow x r w) 0 n) (cubeSum r I F x)

theorem small_refresh (hs : ∀ᵐ x ∂law, Survival x) (r : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ F, Integrable F law ∧ (∫ x, F x ∂law) < ε ∧ UniformRefresh r n F := by
  have hd : 0 < ε/48 := by linarith
  obtain ⟨R,hr⟩ := predict_pair hd
  obtain ⟨L,hl⟩ := far_small r R hd
  filter_upwards [(faultCost_vanish hs r L).eventually (gt_mem_nhds hd)] with n hn
  obtain ⟨P,hp,hP,hfix⟩ := hr n
  refine ⟨cost r R L n P,cost_int _ _ _ _ hp,?_,?_⟩
  · rw [cost_expect _ _ _ _ hp]
    change (∫ x, faultCost r L n x ∂law) < ε/48 at hn
    linarith only [hn,hP,hl n]
  · intro I
    filter_upwards [ae_cube (ae_typical hs) r I] with x hx
    exact cost_refresh (cube_closed I (x r)) hx hfix L

end
end Noodle

