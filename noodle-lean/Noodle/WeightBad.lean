import Noodle.WeightIncidence

/-! Control of the signed part of the expansion outside the commuting regions. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {c : ℤ} {J : Finset ℤ}

def Hit (w : Row) (e g : Proposal) (c : ℤ) : Prop :=
  (c ∈ ordinary w e ∧ c ∈ ordinary w g) ∨
  (c ∈ ordinary w e ∧ parent w g c) ∨
  (parent w e c ∧ c ∈ ordinary w g)

theorem no_hit_joint (hw : GoodRow w) (he : Active w e) (hg : Active w g)
    (hJ : red w e ∪ black w e ⊆ J) (hJ' : red w g ∪ black w g ⊆ J)
    (hn : ∀ c ∈ J, ¬Hit w e g c) : Joint w e g := by
  have hn' : Disjoint (ordinary w e) (ordinary w g) :=
    disjoint_left.2 fun c hc hc' => hn c (hJ (ordinary_subset w e hc)) (.inl ⟨hc,hc'⟩)
  have hl := disjoint_iff_ne.mp hn' e.1 (mem_ordinary.mpr (.inl rfl))
  have hr := disjoint_iff_ne.mp hn' e.2 (mem_ordinary.mpr (.inr (.inl rfl)))
  have ha : g.1 ∈ ordinary w g := mem_ordinary.mpr (.inl rfl)
  have hb : g.2 ∈ ordinary w g := mem_ordinary.mpr (.inr (.inl rfl))
  refine ⟨he,hg,⟨hl _ ha,hl _ hb,hr _ ha,hr _ hb⟩,disjoint_left.2 ?_,disjoint_left.2 ?_⟩
  · intro c hc hc'
    have hm := red_subset_ordinary _ _ hc
    rcases black_split hw hg hc' (mem_kids.mp hc).2.2.1 with h|h
    · exact disjoint_left.mp hn' hm h
    · exact hn c (hJ (mem_union_left _ hc)) (.inr (.inl ⟨hm,h⟩))
  · intro c hc hc'
    have hm := red_subset_ordinary _ _ hc
    rcases black_split hw he hc' (mem_kids.mp hc).2.2.1 with h|h
    · exact disjoint_left.mp hn' h hm
    · exact hn c (hJ' (mem_union_left _ hc)) (.inr (.inr ⟨h,hm⟩))

def jointWeight (w : Row) (e g : Proposal) : ℝ :=
  if Joint w e g then gamma w e * gamma w g else 0

theorem jointWeight_nonneg (w : Row) (e g : Proposal) : 0 ≤ jointWeight w e g := by
  unfold jointWeight
  split
  · exact mul_nonneg (gamma_nonneg ..) (gamma_nonneg ..)
  · exact le_rfl

def collision (u : Row → ℝ) (w : Row) (c : ℤ) (e g : Proposal) : ℝ :=
  U u w c e * U u w c g + U u w c e * V u w c g + V u w c e * U u w c g

theorem collision_nonneg (u : Row → ℝ) (w : Row) (c : ℤ) (e g : Proposal) :
    0 ≤ collision u w c e g :=
  add_nonneg (add_nonneg
    (mul_nonneg (U_nonneg ..) (U_nonneg ..)) (mul_nonneg (U_nonneg ..) (V_nonneg ..)))
    (mul_nonneg (V_nonneg ..) (U_nonneg ..))

theorem Hit.le_collision (u : Row → ℝ) (h : Hit w e g c) :
    gamma w e * |Q u w e| * (gamma w g * |Q u w g|) ≤ collision u w c e g := by
  have ha := mul_nonneg (U_nonneg u w c e) (U_nonneg u w c g)
  have hb := mul_nonneg (U_nonneg u w c e) (V_nonneg u w c g)
  have hd := mul_nonneg (V_nonneg u w c e) (U_nonneg u w c g)
  unfold collision
  rcases h with ⟨he,hg⟩|⟨he,hg⟩|⟨he,hg⟩
  · have hh : U u w c e * U u w c g = gamma w e * |Q u w e| * (gamma w g * |Q u w g|) :=
      by simp [U,he,hg]
    linarith only [hh,hb,hd]
  · have hh : U u w c e * V u w c g = gamma w e * |Q u w e| * (gamma w g * |Q u w g|) :=
      by simp [U,V,he,hg]
    linarith only [hh,ha,hd]
  · have hh : V u w c e * U u w c g = gamma w e * |Q u w e| * (gamma w g * |Q u w g|) :=
      by simp [U,V,he,hg]
    linarith only [hh,ha,hb]

theorem pair_major (hw : GoodRow w) (u : Row → ℝ)
    (hJ : red w e ∪ black w e ⊆ J) (hJ' : red w g ∪ black w g ⊆ J) :
    jointWeight w e g * (Q u w e * Q u w g) ≤
      gamma w e * Q u w e * (gamma w g * Q u w g) + ∑ c ∈ J, collision u w c e g := by
  have hn : 0 ≤ ∑ c ∈ J, collision u w c e g := sum_nonneg fun c _ => collision_nonneg ..
  by_cases hj : Joint w e g
  · rw [jointWeight,if_pos hj]
    exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right hn)
  rw [jointWeight,if_neg hj,zero_mul]
  by_cases he : Active w e
  · by_cases hg : Active w g
    · have hnot := mt (no_hit_joint hw he hg hJ hJ') hj
      push Not at hnot
      obtain ⟨c,hc,hh⟩ := hnot
      have hb := neg_le_abs (gamma w e * Q u w e * (gamma w g * Q u w g))
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (gamma_nonneg ..),abs_of_nonneg (gamma_nonneg ..)] at hb
      have hsum : collision u w c e g ≤ ∑ k ∈ J, collision u w k e g :=
        single_le_sum (fun k _ => collision_nonneg u w k e g) hc
      linarith only [hb,hh.le_collision u,hsum]
    · simpa only [gamma_inactive hg,zero_mul,mul_zero,zero_add] using hn
  · simpa only [gamma_inactive he,zero_mul,zero_add] using hn

theorem collision_one (u : Row → ℝ) (w : Row) (T : Finset Proposal) (c : ℤ) :
    (∑ e ∈ T, ∑ g ∈ T, collision u w c e g) ≤
      33 * (∑ e ∈ T, U u w c e)^2 + (∑ e ∈ T, V u w c e)^2 / 32 := by
  simp only [collision,sum_add_distrib,← sum_mul_sum]
  linarith only [sq_nonneg ((∑ e ∈ T, V u w c e) - 32 * (∑ e ∈ T, U u w c e))]

theorem collision_total (hw : GoodRow w) (J I : Finset ℤ) (u : Row → ℝ) :
    (∑ e ∈ proposals I, ∑ g ∈ proposals I, ∑ c ∈ J, collision u w c e g) ≤
      825 * E I u w + Z I u w / 32 := by
  rw [sum3]
  refine (sum_le_sum (fun c _ => collision_one u w (proposals I) c)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  simp only [div_eq_mul_inv,← sum_mul]
  linarith only [ordinary_square hw J I u, parent_square J I w u]

theorem joint_cross (hw : GoodRow w) (I : Finset ℤ) (u : Row → ℝ) :
    (∑ e ∈ proposals I, ∑ g ∈ proposals I, jointWeight w e g * (Q u w e * Q u w g)) ≤
      (H I u w)^2 + (825 * E I u w + Z I u w / 32) := by
  let J := sites {w} I
  have hJ : ∀ e ∈ proposals I, red w e ∪ black w e ⊆ J :=
    fun _ he => sites_cover (mem_singleton_self w) he
  refine (sum_le_sum (fun e he => sum_le_sum (fun g hg => pair_major hw u (hJ e he) (hJ g hg)))).trans ?_
  simp only [sum_add_distrib,← sum_mul_sum,← sq,H]
  exact add_le_add_right (collision_total hw J I u) _

end
end Noodle.Weight
