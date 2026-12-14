import Noodle.Switch
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The exchange operators on one finite cube.

Proposals are indexed by their two sites. The activity test and the weight are evaluated
in each row and are invariant under the exchange of those sites. This avoids a separate
rank index. The exchange is defined even on inactive rows, where its weight is zero.
-/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {C : Finset Row} {I : Finset ℤ}

abbrev proposals (I : Finset ℤ) := I ×ˢ I

def turn (w : Row) (e : Proposal) := exch w e.1 e.2

@[simp] theorem turn_turn (w : Row) (e : Proposal) : turn (turn w e) e = w :=
  exch_exch ..

@[simp] theorem turn_left (w : Row) (e : Proposal) : turn w e e.1 = w e.2 :=
  exch_left ..

@[simp] theorem turn_right (w : Row) (e : Proposal) : turn w e e.2 = w e.1 :=
  exch_right ..

theorem turn_ne {i : ℤ} (w : Row) (h : i ≠ e.1) (h' : i ≠ e.2) : turn w e i = w i :=
  exch_of_ne w h h'

theorem separate_swap (hs : Separate e g) : Separate g e :=
  ⟨hs.1.symm, hs.2.2.1.symm, hs.2.1.symm, hs.2.2.2.symm⟩

theorem turn_comm (w : Row) (hs : Separate e g) : turn (turn w e) g = turn (turn w g) e := by
  obtain ⟨ha,hb,hc,hd⟩ := hs
  funext k
  by_cases h : k = e.1
  · rw [h, turn_ne _ ha hb, turn_left, turn_left, turn_ne _ hc hd]
  by_cases h' : k = e.2
  · rw [h', turn_ne _ hc hd, turn_right, turn_right, turn_ne _ ha hb]
  rw [turn_ne _ h h']
  by_cases j : k = g.1
  · rw [j, turn_left, turn_left, turn_ne _ hb.symm hd.symm]
  by_cases j' : k = g.2
  · rw [j', turn_right, turn_right, turn_ne _ ha.symm hc.symm]
  rw [turn_ne _ j j', turn_ne _ j j', turn_ne _ h h']

theorem turn_mem (hC : ClosedCube C I) (hw : w ∈ C) (he : e ∈ proposals I) :
    turn w e ∈ C :=
  hC.exch_mem hw (mem_product.mp he).1 (mem_product.mp he).2

theorem sum_turn (hC : ClosedCube C I) (he : e ∈ proposals I) (v : Row → ℝ) :
    (∑ w ∈ C, v (turn w e)) = ∑ w ∈ C, v w :=
  hC.sum_exch (mem_product.mp he).1 (mem_product.mp he).2 v

theorem active_valley (he : Active w e) (h : w e.1 = false) : w e.2 = true := by
  cases hj : w e.2
  · exact (he.1 (h.trans hj.symm)).elim
  · rfl

theorem turn_interior (w : Row) (e : Proposal) (i : ℤ) (hi : e.1 + 1 ≤ i) (hj : i < e.2) :
    w i = turn w e i :=
  (turn_ne w (by omega) hj.ne).symm

@[simp] theorem active_turn (w : Row) (e : Proposal) : Active (turn w e) e ↔ Active w e := by
  refine ⟨fun h => ?_, fun h => h.switch⟩
  simpa only [turn,exch_exch] using h.switch

abbrev red (w : Row) (e : Proposal) := kids w e.1 e.2

@[simp] theorem red_turn (w : Row) (e : Proposal) : red (turn w e) e = red w e := by
  unfold red
  rw [kids_eq,kids_eq]
  exact (roots_eqOn (turn_interior w e)).symm

def rate (d : ℕ) : ℝ := (1/3)^4 * (2/3)^d

def gamma (w : Row) (e : Proposal) : ℝ :=
  if Active w e then rate (red w e).card else 0

theorem rate_pos (d : ℕ) : 0 < rate d := by unfold rate; positivity

theorem gamma_nonneg (w : Row) (e : Proposal) : 0 ≤ gamma w e := by
  unfold gamma
  split
  · exact (rate_pos _).le
  · exact le_rfl

theorem gamma_active (he : Active w e) : gamma w e = rate (red w e).card :=
  if_pos he

theorem gamma_inactive (he : ¬Active w e) : gamma w e = 0 :=
  if_neg he

@[simp] theorem gamma_turn (w : Row) (e : Proposal) : gamma (turn w e) e = gamma w e := by
  simp only [gamma,active_turn,red_turn]

def Q (u : Row → ℝ) (w : Row) (e : Proposal) : ℝ := (u w - u (turn w e)) / 2

@[simp] theorem Q_turn (u : Row → ℝ) (w : Row) (e : Proposal) :
    Q u (turn w e) e = -Q u w e := by
  rw [Q,Q,turn_turn]; ring

/-- Pointwise weighted energy. -/
def E (I : Finset ℤ) (u : Row → ℝ) (w : Row) : ℝ :=
  ∑ e ∈ proposals I, gamma w e * (Q u w e)^2

/-- The weighted sum of the exchange projections. -/
def H (I : Finset ℤ) (u : Row → ℝ) (w : Row) : ℝ :=
  ∑ e ∈ proposals I, gamma w e * Q u w e

def D (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : ℝ :=
  (∑ w ∈ C, E I u w) + ∑ w ∈ C, (H I u w)^2

theorem E_nonneg (I : Finset ℤ) (u : Row → ℝ) (w : Row) : 0 ≤ E I u w :=
  sum_nonneg fun e _ => mul_nonneg (gamma_nonneg w e) (sq_nonneg _)

theorem D_nonneg (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : 0 ≤ D C I u :=
  add_nonneg (sum_nonneg (fun _ _ => E_nonneg ..)) (sum_nonneg (fun _ _ => sq_nonneg _))

/-- The two resolutions exchange under the site transposition. -/
theorem projection_identity (hC : ClosedCube C I) (he : e ∈ proposals I) (u : Row → ℝ) :
    (∑ w ∈ C, u w * (gamma w e * Q u w e)) = ∑ w ∈ C, gamma w e * (Q u w e)^2 := by
  have ht := sum_turn hC he (fun w => u w * (gamma w e * Q u w e))
  simp only [gamma_turn,Q_turn] at ht
  have hs : (∑ w ∈ C, u w * (gamma w e * Q u w e)) +
      (∑ w ∈ C, u (turn w e) * (gamma w e * - Q u w e)) =
      2 * ∑ w ∈ C, gamma w e * (Q u w e)^2 := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun w _ => by unfold Q; ring
  linarith

theorem sum_mul_H (hC : ClosedCube C I) (u : Row → ℝ) :
    (∑ w ∈ C, u w * H I u w) = ∑ w ∈ C, E I u w := by
  simp only [H,E,mul_sum]
  rw [sum_comm, sum_comm (s := C)]
  exact sum_congr rfl fun _ he => projection_identity hC he u

theorem arcEnergy_le (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    arcEnergy C I (2/3) u ≤ 324 * ∑ w ∈ C, E I u w := by
  unfold arcEnergy E proposals
  simp only [sum_product, mul_sum]
  refine sum_le_sum fun w _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  next hc =>
    rw [gamma_active hc.active]
    simp only [rate,red,nKids,Q,turn]
    exact le_of_eq (by ring)
  next =>
    exact mul_nonneg (by norm_num) (mul_nonneg (gamma_nonneg _ _) (sq_nonneg _))

end
end Noodle.Weight
