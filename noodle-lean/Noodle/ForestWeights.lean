import Noodle.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite binary weights for the sibling comparison.

The generating function `poly` has the same two fixed endpoints on every
tree. Its derivative is the sum of leaf weights. A quadratic potential
bounds the analogous internal-vertex sum. Rectangular sums on a common
finite mesh suffice throughout, so all averages here are finite.
-/
namespace Noodle.Forest
open Finset
noncomputable section

def p : ℝ := 2 / 3

theorem p_pos : 0 < p := by norm_num [p]
theorem p_nonneg : 0 ≤ p := p_pos.le
theorem p_le_one : p ≤ 1 := by norm_num [p]

def Band (x : ℝ) : Prop := 1 / 2 ≤ x ∧ x ≤ 1

theorem Band.nonneg {x : ℝ} (h : Band x) : 0 ≤ x := by linarith [h.1]

/-- Only the integer label of each vertex is needed. -/
inductive Bin where
  | tip (i : ℤ)
  | fork (i : ℤ) (A B : Bin)

namespace Bin

def within (I : Finset ℤ) : Bin → Prop
  | .tip i => i ∈ I
  | .fork i A B => i ∈ I ∧ A.within I ∧ B.within I

def leaves : Bin → ℕ
  | .tip _ => 1
  | .fork _ A B => A.leaves + B.leaves

def poly (t : ℝ) : Bin → ℝ
  | .tip _ => t
  | .fork _ A B => 1 / 3 + p * (A.poly t * B.poly t)

def mass (t : ℝ) : Bin → ℝ
  | .tip _ => 1
  | .fork _ A B => p * (B.poly t * A.mass t + A.poly t * B.mass t)

def nodes (t : ℝ) : Bin → ℝ
  | .tip _ => 0
  | .fork _ A B => 1 + p * (B.poly t * A.nodes t + A.poly t * B.nodes t)

def leaf (t : ℝ) (z : ℤ) : Bin → ℝ
  | .tip i => if z = i then 1 else 0
  | .fork _ A B => p * (B.poly t * A.leaf t z + A.poly t * B.leaf t z)

def node (t : ℝ) (z : ℤ) : Bin → ℝ
  | .tip _ => 0
  | .fork i A B => (if z = i then 1 else 0) +
      p * (B.poly t * A.node t z + A.poly t * B.node t z)

variable {I : Finset ℤ} {t : ℝ}

theorem poly_half (F : Bin) : F.poly (1/2) = 1/2 := by
  induction F with
  | tip => rfl
  | fork i A B hA hB => norm_num [poly, hA, hB, p]

theorem poly_one (F : Bin) : F.poly 1 = 1 := by
  induction F with
  | tip => rfl
  | fork i A B hA hB => norm_num [poly, hA, hB, p]

theorem poly_band (F : Bin) (ht : Band t) : Band (F.poly t) := by
  induction F with
  | tip => exact ht
  | fork i A B hA hB =>
    have lo := mul_le_mul hA.1 hB.1 (by norm_num) hA.nonneg
    have hi := mul_le_mul hA.2 hB.2 hB.nonneg (by norm_num)
    rw [poly, p]
    constructor <;> linarith

theorem poly_nonneg (F : Bin) (ht : Band t) : 0 ≤ F.poly t :=
  (F.poly_band ht).nonneg

theorem leaf_nonneg (F : Bin) (ht : Band t) (z : ℤ) : 0 ≤ F.leaf t z := by
  induction F with
  | tip i => simp only [leaf]; split <;> norm_num
  | fork i A B hA hB =>
    rw [leaf]
    exact mul_nonneg p_nonneg
      (add_nonneg (mul_nonneg (B.poly_nonneg ht) hA) (mul_nonneg (A.poly_nonneg ht) hB))

theorem node_nonneg (F : Bin) (ht : Band t) (z : ℤ) : 0 ≤ F.node t z := by
  induction F with
  | tip i => exact le_rfl
  | fork i A B hA hB =>
    rw [node]
    exact add_nonneg (by split <;> norm_num) (mul_nonneg p_nonneg
      (add_nonneg (mul_nonneg (B.poly_nonneg ht) hA) (mul_nonneg (A.poly_nonneg ht) hB)))

theorem mass_nonneg (F : Bin) (ht : Band t) : 0 ≤ F.mass t := by
  induction F with
  | tip i => exact zero_le_one
  | fork i A B hA hB =>
    rw [mass]
    exact mul_nonneg p_nonneg
      (add_nonneg (mul_nonneg (B.poly_nonneg ht) hA) (mul_nonneg (A.poly_nonneg ht) hB))

theorem mass_le (F : Bin) (ht : Band t) : F.mass t ≤ F.leaves := by
  induction F with
  | tip i => simp [mass, leaves]
  | fork i A B hA hB =>
    rw [mass, leaves, Nat.cast_add]
    have ha := mul_le_of_le_one_left (A.mass_nonneg ht) (B.poly_band ht).2
    have hb := mul_le_of_le_one_left (B.mass_nonneg ht) (A.poly_band ht).2
    exact (mul_le_of_le_one_left
      (add_nonneg (mul_nonneg (B.poly_nonneg ht) (A.mass_nonneg ht))
        (mul_nonneg (A.poly_nonneg ht) (B.mass_nonneg ht))) p_le_one).trans
      (add_le_add (ha.trans hA) (hb.trans hB))

theorem sum_leaf {F : Bin} (hF : F.within I) (t : ℝ) :
    ∑ z ∈ I, F.leaf t z = F.mass t := by
  induction F with
  | tip i =>
    change i ∈ I at hF
    simp [leaf, mass, hF]
  | fork i A B hA hB =>
    rw [within] at hF
    simp only [leaf, mass, ← mul_sum, sum_add_distrib, hA hF.2.1, hB hF.2.2]

theorem sum_node {F : Bin} (hF : F.within I) (t : ℝ) :
    ∑ z ∈ I, F.node t z = F.nodes t := by
  induction F with
  | tip i => simp [node, nodes]
  | fork i A B hA hB =>
    rw [within] at hF
    simp only [node, nodes, ← mul_sum, sum_add_distrib, hA hF.2.1, hB hF.2.2]
    simp [hF.1]


private def reserve (x : ℝ) : ℝ := 6 - 36 * (2*x-1)^2

private theorem reserve_aux {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ≤ 1) (ht' : t ≤ 1) :
    1 ≤ 2 - 2*s - 2*t + 12*((1+t)*s^2+(1+s)*t^2) - 4*(s+t+s*t)^2 := by
  have ha := mul_nonneg (mul_nonneg (sq_nonneg s) ht) (sub_nonneg.mpr ht')
  have hb := mul_nonneg (mul_nonneg (sq_nonneg t) hs) (sub_nonneg.mpr hs')
  linarith only [ha, hb, sq_nonneg (s*t), sq_nonneg (s-t),
    sq_nonneg (s-2*s*t), sq_nonneg (t-2*s*t), sq_nonneg (2*s-1), sq_nonneg (2*t-1)]

private theorem reserve_step {x y : ℝ} (hx : Band x) (hy : Band y) :
    1 + p * (y * reserve x + x * reserve y) ≤ reserve (1/3 + p * (x*y)) := by
  have h := reserve_aux (s := 2*x-1) (t := 2*y-1) (by linarith [hx.1])
    (by linarith [hy.1]) (by linarith [hx.2]) (by linarith [hy.2])
  unfold p reserve
  linarith only [h]

private theorem reserve_bound (F : Bin) (ht : Band t) :
    F.nodes t ≤ 30 * F.mass t + reserve (F.poly t) := by
  induction F with
  | tip i =>
    rw [nodes, mass, poly, reserve]
    have h := mul_nonneg (sub_nonneg.mpr ht.2) ht.nonneg
    linarith
  | fork i A B hA hB =>
    rw [nodes, mass, poly]
    have ha := mul_le_mul_of_nonneg_left hA (B.poly_nonneg ht)
    have hb := mul_le_mul_of_nonneg_left hB (A.poly_nonneg ht)
    have h := reserve_step (A.poly_band ht) (B.poly_band ht)
    have hab := mul_le_mul_of_nonneg_left (add_le_add ha hb) p_nonneg
    linarith only [h, hab]

theorem nodes_le (F : Bin) (ht : Band t) :
    F.nodes t ≤ 30 * F.mass t + 6 := by
  have h := F.reserve_bound ht
  unfold reserve at h
  linarith [sq_nonneg (2*F.poly t - 1)]

/-- Endpoint rectangle bounds giving the finite mesh estimates. -/
theorem rectangles (F : Bin) {x y : ℝ} (hx : Band x) (hy : Band y) (hxy : x ≤ y) :
    F.mass x * (y - x) ≤ F.poly y - F.poly x ∧
    F.poly y - F.poly x ≤ F.mass y * (y - x) := by
  induction F with
  | tip i => simp [poly, mass]
  | fork i A B hA hB =>
    rw [mass, mass, poly, poly]
    have ha := (mul_nonneg (A.mass_nonneg hx) (sub_nonneg.mpr hxy)).trans hA.1
    have hb := (mul_nonneg (B.mass_nonneg hx) (sub_nonneg.mpr hxy)).trans hB.1
    have hab := mul_nonneg ha hb
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hA.1 (B.poly_nonneg hx)
      have h2 := mul_le_mul_of_nonneg_left hB.1 (A.poly_nonneg hx)
      unfold p
      linarith only [h1,h2,hab]
    · have h1 := mul_le_mul_of_nonneg_left hA.2 (B.poly_nonneg hy)
      have h2 := mul_le_mul_of_nonneg_left hB.2 (A.poly_nonneg hy)
      unfold p
      linarith only [h1,h2,hab]

end Bin


def grid (n i : ℕ) : ℝ := 1/2 + i / (2 * (n : ℝ))

def avg (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ range n, f (grid n (i+1))) / (n : ℝ)

variable {n : ℕ}

theorem grid_band (hn : 0 < n) {i : ℕ} (hi : i ≤ n) : Band (grid n i) := by
  unfold grid
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h : (i : ℝ) / (2*n) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity : 0 < (2:ℝ) * n)]
      linarith [(Nat.cast_le (α := ℝ)).mpr hi]
    linarith

theorem avg_mono (hn : 0 < n) {f g : ℝ → ℝ} (h : ∀ t, Band t → f t ≤ g t) :
    avg n f ≤ avg n g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i hi => h _ (grid_band hn (mem_range.mp hi))

theorem avg_const (hn : 0 < n) (c : ℝ) : avg n (fun _ => c) = c := by
  simp only [avg, sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)

theorem avg_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    avg n (fun t => c * f t) = c * avg n f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

theorem avg_add (n : ℕ) (f g : ℝ → ℝ) :
    avg n (fun t => f t + g t) = avg n f + avg n g := by
  unfold avg
  rw [sum_add_distrib, add_div]

theorem avg_sum {α : Type*} (n : ℕ) (s : Finset α) (f : α → ℝ → ℝ) :
    ∑ z ∈ s, avg n (f z) = avg n (fun t => ∑ z ∈ s, f z t) := by
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_nonneg (hn : 0 < n) {f : ℝ → ℝ} (h : ∀ t, Band t → 0 ≤ f t) :
    0 ≤ avg n f := by
  exact (avg_const hn 0).symm.le.trans (avg_mono hn h)

theorem avg_le_mul (hn : 0 < n) {f g : ℝ → ℝ} {c : ℝ}
    (h : ∀ t, Band t → f t ≤ c * g t) : avg n f ≤ c * avg n g := by
  rw [← avg_mul]
  exact avg_mono hn h

namespace Bin

private theorem grid_step (F : Bin) (hn : 0 < n) {i : ℕ} (hi : i ∈ range n) :
    F.mass (grid n i) ≤ 2*(n:ℝ) * (F.poly (grid n (i+1)) - F.poly (grid n i)) ∧
    2*(n:ℝ) * (F.poly (grid n (i+1)) - F.poly (grid n i)) ≤ F.mass (grid n (i+1)) := by
  have hn' : 0 < 2*(n:ℝ) := by positivity
  have he : grid n (i+1) - grid n i = 1 / (2*(n:ℝ)) := by
    unfold grid
    push_cast
    ring
  have hxy : grid n i ≤ grid n (i+1) := by
    apply sub_nonneg.mp
    rw [he]
    positivity
  have h := F.rectangles (grid_band hn (mem_range.mp hi).le)
    (grid_band hn (mem_range.mp hi)) hxy
  rw [he, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
    div_le_iff₀ hn', le_div_iff₀ hn'] at h
  constructor <;> linarith [h.1,h.2]

private theorem grid_sum (F : Bin) (hn : 0 < n) :
    (∑ i ∈ range n, F.mass (grid n i)) ≤ (n:ℝ) ∧
    (n:ℝ) ≤ ∑ i ∈ range n, F.mass (grid n (i+1)) := by
  have h0 : grid n 0 = 1/2 := by simp [grid]
  have h1 : grid n n = 1 := by
    unfold grid
    field_simp
    ring
  have hsum : ∑ i ∈ range n,
      2*(n:ℝ) * (F.poly (grid n (i+1)) - F.poly (grid n i)) = (n:ℝ) := by
    rw [← mul_sum, sum_range_sub (fun i => F.poly (grid n i)), h0, h1, poly_half, poly_one]
    ring
  exact ⟨(sum_le_sum (fun i hi => (F.grid_step hn hi).1)).trans hsum.le,
    hsum.symm.le.trans (sum_le_sum (fun i hi => (F.grid_step hn hi).2))⟩

theorem avg_mass (F : Bin) (hn : 0 < n) (hF : F.leaves ≤ n) :
    1 ≤ avg n (fun t => F.mass t) ∧ avg n (fun t => F.mass t) ≤ 2 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have ht := sum_range_sub (fun i => F.mass (grid n i)) n
  rw [sum_sub_distrib] at ht
  have h0 := F.mass_nonneg (grid_band hn (Nat.zero_le n))
  have h1 := (F.mass_le (grid_band hn le_rfl)).trans (Nat.cast_le.mpr hF)
  unfold avg
  rw [le_div_iff₀ hn', div_le_iff₀ hn']
  constructor <;> linarith [(F.grid_sum hn).1, (F.grid_sum hn).2]

theorem avg_nodes (F : Bin) (hn : 0 < n) (hF : F.leaves ≤ n) :
    avg n (fun t => F.nodes t) ≤ 66 := by
  calc
    _ ≤ avg n (fun t => 30 * F.mass t + 6) := avg_mono hn fun t ht => F.nodes_le ht
    _ = 30 * avg n (fun t => F.mass t) + 6 := by rw [avg_add, avg_mul, avg_const hn]
    _ ≤ 66 := by linarith [(F.avg_mass hn hF).2]

end Bin
end
end Noodle.Forest

