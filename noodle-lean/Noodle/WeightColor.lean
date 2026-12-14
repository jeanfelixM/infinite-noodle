import Noodle.WeightBad
import Mathlib.Data.Fintype.BigOperators

/-!
Coloring counts on the finite set of sites used by a list of exchanges.
A red opening has two allowed colors out of three. A black site has one.
-/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

abbrev Paint (J : Finset ℤ) := (c : ℤ) → c ∈ J → Fin 3

def palette (J : Finset ℤ) : Finset (Paint J) :=
  J.pi (fun _ => (univ : Finset (Fin 3)))

def N (J : Finset ℤ) : ℝ := ((palette J).card : ℝ)

def color {J : Finset ℤ} (p : Paint J) : Color :=
  fun i => if h : i ∈ J then p i h else 0

def allowed (R B : Finset ℤ) (i : ℤ) : Finset (Fin 3) :=
  if i ∈ R then univ.erase 0 else if i ∈ B then {0} else univ

variable {J R B : Finset ℤ} {w : Row} {e g : Proposal} {χ : Color} {b : ℤ}

theorem N_eq (J : Finset ℤ) : N J = 3^J.card := by
  simp [N,palette,card_pi]

theorem N_pos (J : Finset ℤ) : 0 < N J := by
  rw [N_eq]; positivity

theorem mask_eq_pi (hR : R ⊆ J) (hB : B ⊆ J) (hd : Disjoint R B) :
    (palette J).filter (fun p => Mask (color p) R B) =
      J.pi (β:=fun _ => Fin 3) (allowed R B) := by
  ext p
  rw [mem_filter,palette,mem_pi,mem_pi]
  simp only [mem_univ,implies_true,true_and]
  constructor
  · intro hm i hi
    by_cases hr : i ∈ R
    · have hp := hm.1 i hr
      simpa [allowed,hr,color,hi] using hp
    by_cases hb : i ∈ B
    · have hp := hm.2 i hb
      simpa [allowed,hr,hb,color,hi] using hp
    simp [allowed,hr,hb]
  intro hp
  constructor
  · intro i hi
    simpa [color,hR hi,allowed,hi] using hp i (hR hi)
  · intro i hi
    have hr : i ∉ R := disjoint_right.mp hd hi
    simpa [color,hB hi,allowed,hi,hr] using hp i (hB hi)

theorem allowed_card (hd : Disjoint R B) (i : ℤ) :
    ((allowed R B i).card : ℝ) =
      3 * (if i ∈ R then 2/3 else 1) * (if i ∈ B then 1/3 else 1) := by
  by_cases hr : i ∈ R
  · have hb := disjoint_left.mp hd hr
    norm_num [allowed,hr,hb,card_erase_of_mem]
  by_cases hb : i ∈ B <;> norm_num [allowed,hr,hb]

theorem mask_count (hR : R ⊆ J) (hB : B ⊆ J) (hd : Disjoint R B) :
    (∑ p ∈ palette J, if Mask (color p) R B then (1:ℝ) else 0) =
      N J * (2/3)^R.card * (1/3)^B.card := by
  rw [sum_boole,mask_eq_pi hR hB hd,card_pi,Nat.cast_prod]
  simp only [allowed_card hd,prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr hR,
    inter_eq_right.mpr hB,prod_const,N_eq]

def flag (χ : Color) (b : ℤ) (w : Row) (e : Proposal) : ℝ :=
  if Marked χ b w e then 1 else 0

theorem flag_nonneg (χ : Color) (b : ℤ) (w : Row) (e : Proposal) : 0 ≤ flag χ b w e := by
  unfold flag
  split <;> norm_num

theorem flag_sq (χ : Color) (b : ℤ) (w : Row) (e : Proposal) :
    flag χ b w e * flag χ b w e = flag χ b w e := by
  unfold flag
  split <;> norm_num

theorem flag_count (hw : GoodRow w) (hc : red w e ∪ black w e ⊆ J) (b : ℤ) :
    (∑ p ∈ palette J, flag (color p) b w e) =
      if e.1 % 2 = b then N J * gamma w e else 0 := by
  by_cases hp : e.1 % 2 = b
  · by_cases he : Active w e
    · simp only [flag,Marked,Picks,he,hp,true_and,gamma_active he,rate,if_true]
      rw [mask_count (subset_union_left.trans hc) (subset_union_right.trans hc)
        (red_disjoint_black hw he),black_card hw he]
      ring
    simp [flag,Marked,Picks,he,gamma_inactive he]
  simp [flag,Marked,hp]

theorem flag_le (hw : GoodRow w) (hc : red w e ∪ black w e ⊆ J) (b : ℤ) :
    (∑ p ∈ palette J, flag (color p) b w e) ≤ N J * gamma w e := by
  rw [flag_count hw hc]
  split
  · exact le_rfl
  · exact mul_nonneg (N_pos J).le (gamma_nonneg ..)

theorem flag_both (hw : GoodRow w) (hc : red w e ∪ black w e ⊆ J) :
    (∑ p ∈ palette J, flag (color p) 0 w e) +
    (∑ p ∈ palette J, flag (color p) 1 w e) = N J * gamma w e := by
  rw [flag_count hw hc,flag_count hw hc]
  rcases (show e.1 % 2 = 0 ∨ e.1 % 2 = 1 by omega) with h|h <;> simp [h]

theorem shared_mask (he : Marked χ b w e) (hg : Marked χ b w g) :
    Mask χ (red w e ∪ red w g) (black w e) := by
  refine ⟨?_,he.2.2.2⟩
  intro c hc
  exact (mem_union.mp hc).elim (he.2.2.1 c) (hg.2.2.1 c)

/-- Keeping both red lists and only the first black list gives the factor 81.
No exact correction for shared black sites is needed. -/
theorem flag_pair (hw : GoodRow w) (hc : red w e ∪ black w e ⊆ J)
    (hc' : red w g ∪ black w g ⊆ J) (hne : e ≠ g) (b : ℤ) :
    (∑ p ∈ palette J, flag (color p) b w e * flag (color p) b w g) ≤
      81 * N J * jointWeight w e g := by
  by_cases hj : Joint w e g
  · have hr : red w e ∪ red w g ⊆ J :=
      union_subset (subset_union_left.trans hc) (subset_union_left.trans hc')
    have hd : Disjoint (red w e ∪ red w g) (black w e) :=
      disjoint_union_left.mpr ⟨red_disjoint_black hw hj.left,hj.br⟩
    refine le_trans (b := ∑ p ∈ palette J,
      if Mask (color p) (red w e ∪ red w g) (black w e) then (1:ℝ) else 0) ?_ ?_
    · refine sum_le_sum fun p _ => ?_
      unfold flag
      by_cases he : Marked (color p) b w e
      · by_cases hg : Marked (color p) b w g
        · simp [he,hg,shared_mask he hg]
        rw [if_neg hg,mul_zero]
        split <;> norm_num
      rw [if_neg he,zero_mul]
      split <;> norm_num
    rw [mask_count hr (subset_union_right.trans hc) hd,black_card hw hj.left,
      card_union_of_disjoint (hj.red_disjoint hw),pow_add,jointWeight,if_pos hj,
      gamma_active hj.left,gamma_active hj.right,rate,rate]
    exact le_of_eq (by ring)
  have hz : ∀ p : Paint J, flag (color p) b w e * flag (color p) b w g = 0 := by
    intro p
    by_cases he : Marked (color p) b w e
    · have hg : ¬ Marked (color p) b w g := fun hg => hj (he.joint hw hg hne)
      simp [flag,hg]
    simp [flag,he]
  simp [hz,jointWeight,hj]

end
end Noodle.Weight
