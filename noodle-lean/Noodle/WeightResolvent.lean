import Noodle.WeightBase
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite resolvent. The maximum principle gives injectivity and preservation
of the pointwise bound, including cubes with an arbitrary exterior. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {C : Finset Row} {I : Finset ℤ}

theorem maximum_principle (hC : ClosedCube C I) (u : Row → ℝ) (B : ℝ)
    (hb : ∀ w ∈ C, |u w + H I u w| ≤ B) :
    ∀ w ∈ C, |u w| ≤ B := by
  intro w hw
  obtain ⟨x,hx,hmin⟩ := C.exists_min_image u ⟨w,hw⟩
  obtain ⟨y,hy,hmax⟩ := C.exists_max_image u ⟨w,hw⟩
  have hx' : H I u x ≤ 0 := by
    refine sum_nonpos fun e he => mul_nonpos_of_nonneg_of_nonpos (gamma_nonneg ..) ?_
    unfold Q
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hmin _ (turn_mem hC hx he))) (by norm_num)
  have hy' : 0 ≤ H I u y := by
    refine sum_nonneg fun e he => mul_nonneg (gamma_nonneg ..) ?_
    unfold Q
    exact div_nonneg (sub_nonneg.mpr (hmax _ (turn_mem hC hy he))) (by norm_num)
  apply abs_le.mpr
  constructor
  · linarith only [hx',(abs_le.mp (hb x hx)).1,hmin w hw]
  · linarith only [hy',(abs_le.mp (hb y hy)).2,hmax w hw]

def extend (C : Finset Row) (v : ↥C → ℝ) (w : Row) : ℝ :=
  if hw : w ∈ C then v ⟨w,hw⟩ else 0

@[simp] theorem extend_coe (C : Finset Row) (v : ↥C → ℝ) (w : ↥C) :
    extend C v w = v w := by simp [extend,w.property]

theorem extend_add (C : Finset Row) (u v : ↥C → ℝ) :
    extend C (u + v) = extend C u + extend C v := by
  funext w
  by_cases hw : w ∈ C <;> simp [extend,hw]

theorem extend_smul (C : Finset Row) (a : ℝ) (v : ↥C → ℝ) :
    extend C (a • v) = a • extend C v := by
  funext w
  by_cases hw : w ∈ C <;> simp [extend,hw]

theorem H_add (I : Finset ℤ) (u v : Row → ℝ) (w : Row) :
    H I (u + v) w = H I u w + H I v w := by
  unfold H
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Q,Pi.add_apply]; ring

theorem H_smul (I : Finset ℤ) (a : ℝ) (v : Row → ℝ) (w : Row) :
    H I (a • v) w = a * H I v w := by
  unfold H
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [Q,Pi.smul_apply,smul_eq_mul]; ring

def operator (C : Finset Row) (I : Finset ℤ) : (↥C → ℝ) →ₗ[ℝ] (↥C → ℝ) where
  toFun v w := extend C v w + H I (extend C v) w
  map_add' u v := by
    funext w
    simp only [extend_add,H_add,Pi.add_apply]
    ring
  map_smul' a v := by
    funext w
    simp only [extend_smul,H_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem operator_injective (hC : ClosedCube C I) : Function.Injective (operator C I) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hb : ∀ w ∈ C, |extend C v w + H I (extend C v) w| ≤ 0 := by
    intro w hw
    change |operator C I v ⟨w,hw⟩| ≤ 0
    rw [hv,Pi.zero_apply,abs_zero]
  funext w
  have h := maximum_principle hC (extend C v) 0 hb w w.property
  simpa only [extend_coe,abs_nonpos_iff,Pi.zero_apply] using h

theorem resolvent (hC : ClosedCube C I) (f : Row → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    ∃ u : Row → ℝ, (∀ w, |u w| ≤ 1) ∧ ∀ w ∈ C, u w + H I u w = f w := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (operator_injective hC)
    (fun w : ↥C => f w)
  have he : ∀ w ∈ C, extend C v w + H I (extend C v) w = f w :=
    fun w hw => congrFun hv (⟨w,hw⟩ : ↥C)
  refine ⟨extend C v,?_,he⟩
  intro w
  by_cases hw : w ∈ C
  · refine maximum_principle hC _ 1 ?_ w hw
    intro y hy
    rw [he y hy]
    exact hf y
  simp [extend,hw]

theorem resolvent_pairing (hC : ClosedCube C I) {u f : Row → ℝ}
    (hu : ∀ w ∈ C, u w + H I u w = f w) :
    (∑ w ∈ C, f w * H I u w) = D C I u := by
  rw [D,← sum_mul_H hC,← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [← hu w hw]
  ring

theorem resolvent_arc {u f : Row → ℝ}
    (hu : ∀ w ∈ C, u w + H I u w = f w) :
    (∑ w ∈ C, (f w - u w)^2) + arcEnergy C I (2/3) u ≤ 324 * D C I u := by
  have he : (∑ w ∈ C, (f w - u w)^2) = ∑ w ∈ C, (H I u w)^2 := by
    refine sum_congr rfl fun w hw => ?_
    rw [← hu w hw,add_sub_cancel_left]
  have hn : 0 ≤ ∑ w ∈ C, (H I u w)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [he,D]
  linarith only [arcEnergy_le C I u,hn]

end
end Noodle.Weight
