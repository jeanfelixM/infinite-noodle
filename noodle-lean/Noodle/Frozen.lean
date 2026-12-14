import Noodle.PolarCore

/-!
Cost of freezing every selected switch touching a finite window.

Short switches are paid for individually. A selected switch outside the short
list is a peak exactly half the time, by the conditional involution. In a row
there are at most as many selected long peaks as there are window sites.
-/
namespace Noodle
open Finset
open scoped Classical
noncomputable section

def Touch (H : Finset ℤ) (e : Proposal) : Prop := e.1 ∈ H ∨ e.2 ∈ H

def FarChord (H : Finset ℤ) (J : Finset Proposal) (w : Row) : Prop :=
  ∃ e : Proposal, Touch H e ∧ e ∉ J ∧ Chord w e.1 e.2

def shortCost (J : Finset Proposal) (f : Row → ℝ) (w : Row) : ℝ :=
  ∑ e ∈ J, if Active w e then (f w - f (exch w e.1 e.2))^2 else 0

namespace FrozenEstimate
open Polar Weight

def long (S : Row → Finset Proposal) (H : Finset ℤ) (J : Finset Proposal)
    (w : Row) (e : Proposal) : Prop :=
  e ∈ S w ∧ Touch H e ∧ e ∉ J

def count (S : Row → Finset Proposal) (H : Finset ℤ) (J : Finset Proposal)
    (w : Row) (e : Proposal) : ℝ :=
  if long S H J w e then 1 else 0

def peaks (S : Row → Finset Proposal) (H : Finset ℤ) (J : Finset Proposal)
    (w : Row) (e : Proposal) : ℝ :=
  if long S H J w e ∧ w e.1 = true then 1 else 0

def site (H : Finset ℤ) (e : Proposal) : ℤ := if e.1 ∈ H then e.1 else e.2

variable {C : Finset Row} {I : Finset ℤ} {b : ℤ} {S : Row → Finset Proposal}
  {w : Row} {e g : Proposal} {H : Finset ℤ} {J : Finset Proposal} {f : Row → ℝ}

theorem site_mem (ht : Touch H e) : site H e ∈ H := by
  unfold site
  split
  next h => exact h
  next h => exact ht.resolve_left h

theorem site_ne (H : Finset ℤ) (hs : Separate e g) : site H e ≠ site H g := by
  obtain ⟨h1,h2,h3,h4⟩ := hs
  unfold site
  split <;> split <;> assumption

theorem peak_bound (h : Valid C I b S) (H : Finset ℤ) (J : Finset Proposal) (hw : w ∈ C) :
    (∑ e ∈ proposals I, peaks S H J w e) ≤
      H.card * (if FarChord H J w then 1 else 0 : ℝ) := by
  by_cases hf : FarChord H J w
  · rw [if_pos hf,mul_one]
    let T := (proposals I).filter fun e => long S H J w e ∧ w e.1 = true
    have hc : T.card ≤ H.card := by
      refine card_le_card_of_injOn (site H) ?_ ?_
      · intro e he
        exact site_mem (mem_filter.mp he).2.1.2.1
      intro e he g hg heq
      have hm := (mem_filter.mp he).2.1.1
      have hm' := (mem_filter.mp hg).2.1.1
      by_contra hn
      exact site_ne H (h.family.2 w hw e hm g hm' hn) heq
    unfold peaks
    rw [sum_boole]
    exact Nat.cast_le.mpr hc
  rw [if_neg hf,mul_zero]
  refine le_of_eq (sum_eq_zero ?_)
  intro e _
  refine if_neg ?_
  rintro ⟨⟨he,ht,hj⟩,hp⟩
  exact hf ⟨e,ht,hj,(h.active hw he).chord hp⟩

theorem count_pair (h : Valid C I b S) (H : Finset ℤ) (J : Finset Proposal)
    (hw : w ∈ C) (e : Proposal) :
    count S H J w e = peaks S H J w e + peaks S H J (toggle S e w) e := by
  have hs : long S H J (toggle S e w) e ↔ long S H J w e := by
    simp only [long,h.stable e hw]
  by_cases hl : long S H J w e
  · have hm := hl.1
    have he := h.active hw hm
    have ht : toggle S e w e.1 = w e.2 := by rw [toggle_on hm,turn_left]
    cases hp : w e.1 with
    | true => simp [count,peaks,hl,hs,hp,ht,(he.chord hp).2.1]
    | false => simp [count,peaks,hl,hs,hp,ht,active_valley he hp]
  simp [count,peaks,hl,hs]

theorem count_sum (h : Valid C I b S) (H : Finset ℤ) (J : Finset Proposal) :
    (∑ w ∈ C, ∑ e ∈ proposals I, count S H J w e) ≤
      2 * H.card * ∑ w ∈ C, if FarChord H J w then (1:ℝ) else 0 := by
  have hp : ∀ e : Proposal,
      (∑ w ∈ C, count S H J w e) = 2 * ∑ w ∈ C, peaks S H J w e := by
    intro e
    rw [sum_congr rfl (fun w hw => count_pair h H J hw e),sum_add_distrib,
      h.sum_toggle e (fun w => peaks S H J w e),two_mul]
  rw [sum_comm]
  simp only [hp,← mul_sum]
  rw [sum_comm,mul_assoc]
  have hb := sum_le_sum (s:=C) (fun w hw => peak_bound h H J hw)
  rw [← mul_sum] at hb
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem diff_le_four (hf : ∀ w, |f w| ≤ 1) (w z : Row) : (f w - f z)^2 ≤ 4 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (hf w)
  obtain ⟨hc,hd⟩ := abs_le.mp (hf z)
  have h1 : -2 ≤ f w - f z := by linarith
  have h2 : f w - f z ≤ 2 := by linarith
  nlinarith only [h1,h2]

theorem row_bound (h : Valid C I b S) (H : Finset ℤ) (J : Finset Proposal)
    (hf : ∀ w, |f w| ≤ 1) (hw : w ∈ C) :
    (∑ e ∈ S w, if Touch H e then (f w - f (exch w e.1 e.2))^2 else 0) ≤
      shortCost J f w + 4 * ∑ e ∈ proposals I, count S H J w e := by
  let a := fun e => if Active w e then (f w - f (exch w e.1 e.2))^2 else 0
  have ha : ∀ e, 0 ≤ a e := by
    intro e
    unfold a
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hc : ∀ e, 0 ≤ count S H J w e := by
    intro e
    unfold count
    split <;> norm_num
  have hp : ∀ e ∈ S w, (if Touch H e then (f w - f (exch w e.1 e.2))^2 else 0) ≤
      (if e ∈ J then a e else 0) + 4 * count S H J w e := by
    intro e he
    by_cases ht : Touch H e
    · rw [if_pos ht]
      by_cases hj : e ∈ J
      · simp only [hj,if_true,a,h.active hw he]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (hc e))
      have hl : long S H J w e := ⟨he,ht,hj⟩
      simpa only [if_neg hj,count,if_pos hl,mul_one,zero_add] using
        diff_le_four hf w (exch w e.1 e.2)
    rw [if_neg ht]
    exact add_nonneg (by split; exact ha _; exact le_rfl) (mul_nonneg (by norm_num) (hc e))
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,sum_ite_mem,← mul_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e _ _ => ha e))
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (h.subset hw) (fun e _ _ => hc e)) (by norm_num))

end FrozenEstimate

theorem frozen_cost (I : Finset ℤ) (C : Finset Row) (b : ℤ) (S : Row → Finset Proposal)
    (H : Finset ℤ) (J : Finset Proposal) (f : Row → ℝ)
    (hc : ClosedCube C I) (hs : SwitchFamily C I b S) (hf : ∀ w, |f w| ≤ 1) :
    (∑ w ∈ C, ∑ e ∈ S w, if Touch H e then (f w - f (exch w e.1 e.2))^2 else 0) ≤
      (∑ w ∈ C, shortCost J f w) +
        8 * (H.card : ℝ) * (∑ w ∈ C, if FarChord H J w then (1:ℝ) else 0) := by
  have h : Polar.Valid C I b S := ⟨hc,hs⟩
  have ht := sum_le_sum (s:=C) (fun _ hw => FrozenEstimate.row_bound h H J hf hw)
  rw [sum_add_distrib,← mul_sum] at ht
  linarith only [ht,FrozenEstimate.count_sum h H J]

end
end Noodle
