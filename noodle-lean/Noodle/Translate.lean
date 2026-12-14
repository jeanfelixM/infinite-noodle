import Noodle.Loss
import Noodle.Comparison

/-! Average the finite comparison before taking the limit in anchor separation. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {f g : Sample → ℝ} {n : ℕ}

theorem sqdiff_int (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => (f x - g x)^2) law := by
  apply Integrable.of_bound ((hf.sub hg).pow_const (2:ℕ)).aestronglyMeasurable 4
  apply Eventually.of_forall; intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨hl,hu⟩ := abs_le.mp (bf x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (bg x)
  simp only [Pi.sub_apply]
  nlinarith [mul_nonneg (show 0 ≤ 2-(f x-g x) by linarith)
    (show 0 ≤ 2+(f x-g x) by linarith)]

theorem move_setRow (x : Sample) (r : Bool) (w : Row) :
    move r (setRow x r w) = setRow x r (fun i => w (i+1)) := by
  rw [move,setRow_apply,setRow_setRow]; rfl

theorem agree_setRow {m : ℕ} (x : Sample) (r : Bool) (w z : Row)
    (h : ∀ i ∈ win m, w i = z i) : Agree m (setRow x r w) (setRow x r z) := by
  intro s i hi
  by_cases hs : s=r
  · subst s; simpa only [setRow_apply] using h i hi
  · simp [hs]

def obs (n : ℕ) (x : Sample) := compAt x 0 n

theorem obs_meas (n : ℕ) : Measurable (obs n) := meas_compAt _ _
theorem obs_bound (n : ℕ) (x : Sample) : |obs n x| ≤ 1 := (compAt_abs x 0 n).le

theorem averaged_comparison : ∃ K : ℝ, 0<K ∧
    ∀ (r : Bool) (n : ℕ) (F : Sample → ℝ), UniformRefresh r n F → Integrable F law →
    ∀ (m : ℕ) (g : Sample → ℝ), Measurable g → (∀ x, |g x| ≤ 1) →
    (∀ x y, Agree m x y → g x = g y) →
    ∀ ε : ℝ, 0 < ε →
    (∫ x, (g x - g (move r x))^2 ∂law) ≤
      K * ((∫ x, F x ∂law) + (∫ x, (g x - obs n x)^2 ∂law)) + ε := by
  obtain ⟨K,hK,ht⟩ := total_comparison
  refine ⟨K,hK,?_⟩
  intro r n F hF hFi m g hg bg hl ε he
  obtain ⟨N,hN⟩ := ht m ε he
  let I := win N
  let D (x : Sample) := (g x - obs n x)^2
  have hd : Integrable D law := sqdiff_int hg (obs_meas _) bg (obs_bound _)
  have he1 : Integrable (fun x => (g x - g (move r x))^2) law :=
    sqdiff_int hg (hg.comp (law_move r).measurable) bg (fun _ => bg _)
  have he2 : Integrable (fun x => F x + D x) law := hFi.add hd
  have he3 : Integrable (fun x => K*(F x + D x) + ε) law :=
    (he2.const_mul K).add (integrable_const ε)
  have hsum : ∀ᵐ x ∂law, cubeSum r I (fun x => (g x - g (move r x))^2) x ≤
      cubeSum r I (fun x => K*(F x + D x) + ε) x := by
    filter_upwards [hF I,ae_cube ae_good r I] with x hx hx'
    let C := cube I (x r)
    have hw : ∀ w ∈ C, GoodRow w := by
      intro w hw
      simpa only [setRow_apply] using hx' w hw r
    have hh := hN N le_rfl C (cube_closed I (x r)) hw
      (fun w => obs n (setRow x r w)) (fun w => g (setRow x r w)) (cubeSum r I F x)
      (fun w => obs_bound _ _) (fun w => bg _)
      (fun w z h => hl _ _ (agree_setRow x r w z h)) hx
    simp only [cubeSum,D,sum_add_distrib,← mul_sum,move_setRow,sum_const,nsmul_eq_mul]
    rw [mul_comm _ ε]
    exact hh
  have hh := transfer r I he1 he3 hsum
  rw [integral_add (he2.const_mul K) (integrable_const _),integral_const_mul,
    integral_add hFi hd,integral_const] at hh
  simpa only [probReal_univ,one_smul,D] using hh

def RowChange (r : Bool) (n : ℕ) (x : Sample) := obs n x ≠ obs n (move r x)

theorem test_rowChange (r : Bool) (n : ℕ) : Test (RowChange r n) :=
  (test_eq (obs_meas _) ((obs_meas _).comp (law_move r).measurable)).no

theorem obs_l2 (r : Bool) (n : ℕ) :
    (∫ x, (obs n x - obs n (move r x))^2 ∂law) = 4 * prob (RowChange r n) := by
  rw [← (test_rowChange r n).expect,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall; intro x
  rcases compAt_values x 0 n with h|h <;>
    rcases compAt_values (move r x) 0 n with h'|h' <;>
      norm_num [RowChange,obs,bit,h,h']

private theorem sq_three (a b c d : ℝ) :
    (a-d)^2 ≤ 3 * ((b-a)^2 + (b-c)^2 + (c-d)^2) := by
  linarith only [sq_nonneg (a-2*b+c),sq_nonneg (b-2*c+d),sq_nonneg (a-b-c+d)]

theorem move_approx (r : Bool) (n : ℕ) {g : Sample → ℝ}
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) :
    4 * prob (RowChange r n) ≤ 3 * (2 * (∫ x, (g x - obs n x)^2 ∂law) +
      (∫ x, (g x - g (move r x))^2 ∂law)) := by
  let D (x : Sample) := (g x - obs n x)^2
  let V (x : Sample) := (g x - g (move r x))^2
  have hm := law_move r
  have hd : Integrable D law := sqdiff_int hg (obs_meas _) bg (obs_bound _)
  have hv : Integrable V law := sqdiff_int hg (hg.comp hm.measurable) bg (fun _ => bg _)
  have ht : Integrable (fun x => D (move r x)) law := hm.integrable_comp_of_integrable hd
  have h1 := sqdiff_int (obs_meas n) ((obs_meas n).comp hm.measurable)
    (obs_bound n) (fun _ => obs_bound n _)
  have h2 : Integrable (fun x => D x + V x) law := hd.add hv
  have h3 : Integrable (fun x => D x + V x + D (move r x)) law := h2.add ht
  have h := integral_mono h1 (h3.const_mul 3) (fun x => sq_three _ (g x) (g (move r x)) _)
  have hD : Measurable D := (hg.sub (obs_meas n)).pow_const 2
  simp only [Function.comp_apply] at h
  rw [obs_l2,integral_const_mul,integral_add h2 ht,integral_add hd hv,expectation_preserved hm hD] at h
  change _ ≤ 3 * (2 * (∫ x, D x ∂law) + (∫ x, V x ∂law))
  linarith only [h]

theorem row_change_small (hs : ∀ᵐ x ∂law, Survival x) (r : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, prob (RowChange r n) < ε := by
  obtain ⟨K,hK,ht⟩ := averaged_comparison
  let δ := ε / (3+2*K)
  have hpos : 0 < 3+2*K := by linarith
  have hd : 0 < δ := div_pos he hpos
  have hδ : δ * (3+2*K) = ε := div_mul_cancel₀ _ hpos.ne'
  filter_upwards [small_refresh hs r hd] with n hn
  obtain ⟨F,hF,hfi,hfu⟩ := hn
  obtain ⟨m,g,hg,bg,hl,hgap⟩ := predict_order 0 n hd
  change (∫ x, (g x - obs n x)^2 ∂law) < δ at hgap
  have h1 := ht r n F hfu hF m g hg bg hl δ hd
  have h2 := move_approx r n hg bg
  have h3 := mul_lt_mul_of_pos_left (add_lt_add hfi hgap) hK
  linarith only [hδ,hgap,h1,h2,h3,he]

end
end Noodle

