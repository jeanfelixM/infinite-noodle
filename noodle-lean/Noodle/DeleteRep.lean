import Noodle.DeleteMark

/-!
The energy of a batch representative is bounded by the sibling variance at
its opening, two adjacent exchanges and the missing-excursion error.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {C : Finset Row} {I : Finset ℤ} {w : Row} {h i j a n : ℤ}
  {out : Bool} {u : Row → ℝ}

def pair (u : Row → ℝ) (w : Row) (i : ℤ) : ℝ :=
  if w i = true ∧ w (i+1) = true then (u (flip w i) - u (flip w (i+1)))^2 else 0

def adjAt (C : Finset Row) (u : Row → ℝ) (i : ℤ) : ℝ :=
  ∑ w ∈ C, (u w - u (exch w i (i+1)))^2

open scoped Classical in
def sibWord (I : Finset ℤ) (u : Row → ℝ) (w : Row) (h : ℤ) : ℝ :=
  ∑ j ∈ I, if Chord w h j then varFlip u w (kids w h j) else 0

def sibAt (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) : ℝ :=
  ∑ w ∈ C, sibWord I u w h

theorem pair_nonneg (u : Row → ℝ) (w : Row) (i : ℤ) : 0 ≤ pair u w i := by
  unfold pair
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem adjAt_nonneg (C : Finset Row) (u : Row → ℝ) (i : ℤ) : 0 ≤ adjAt C u i :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem var_nonneg (u : Row → ℝ) (w : Row) (I : Finset ℤ) : 0 ≤ varFlip u w I :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem sibWord_nonneg (I : Finset ℤ) (u : Row → ℝ) (w : Row) (h : ℤ) :
    0 ≤ sibWord I u w h := by
  apply sum_nonneg
  intro j hj
  split
  · exact var_nonneg ..
  · exact le_rfl

theorem sibAt_nonneg (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) :
    0 ≤ sibAt C I u h := sum_nonneg (fun _ _ => sibWord_nonneg ..)

theorem sum_pair_le (hC : ClosedCube C I) (hi : i ∈ I) (u : Row → ℝ) :
    (∑ w ∈ C, pair u w i) ≤ adjAt C u i := by
  unfold adjAt
  rw [← hC.sum_flip hi (fun w => (u w - u (exch w i (i+1)))^2)]
  apply sum_le_sum
  intro w _
  unfold pair
  split
  next e =>
    have hg : flip w i i ≠ flip w i (i+1) := by
      rw [flip_at,flip_of_ne w (show i+1 ≠ i by omega),e.1,e.2]
      decide
    rw [exch_of_diff hg,flip_flip]
  next => exact sq_nonneg _

private theorem sq_three (a b c d : ℝ) :
    (a-d)^2 ≤ 3 * ((c-d)^2 + (a-b)^2 + (b-c)^2) := by
  linarith only [sq_nonneg ((a-b)-(b-c)),sq_nonneg ((a-b)-(c-d)),sq_nonneg ((b-c)-(c-d))]

/-- An additional marked site is compared to the first child through two
positive neighbors. With no children our chosen center already agrees. -/
theorem extra_le (g : Chord w h j) (hj : j ∈ I)
    (p : Mark (flip w (h-1)) h out (h-1)) (u : Row → ℝ) :
    (u (flip w (h-1)) - center I u h w)^2 ≤
      3 * (varFlip u w (kids w h j) + pair u w (h-1) + pair u w h) := by
  classical
  rw [center_closed hj g]
  split
  next ne =>
    obtain ⟨i,hi⟩ := ne
    obtain ⟨h1,h2,_,_⟩ := mem_kids.mp hi
    have e : h+1 < j := by omega
    have hpos := g.2.2.opening e
    have hk : h+1 ∈ kids w h j := mem_kids.mpr ⟨by omega,e,hpos,Dyck.refl ..⟩
    have hv : (u (flip w (h+1)) - meanFlip u w (kids w h j))^2 ≤
        varFlip u w (kids w h j) :=
      single_le_sum (f:=fun i => (u (flip w i)-meanFlip u w (kids w h j))^2)
        (fun _ _ => sq_nonneg _) hk
    simp only [pair,p.plus,sub_add_cancel,g.1,hpos,and_self,if_true]
    exact (sq_three _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left hv _) _) (by norm_num))
  next =>
    rw [sub_self]
    have p1 := pair_nonneg u w (h-1)
    have p2 := pair_nonneg u w h
    have v := var_nonneg u w (kids w h j)
    linarith only [p1,p2,v]

theorem charge_closed_le (g : Chord w h j) (hj : j ∈ I) (u : Row → ℝ) (out : Bool) :
    (∑ i ∈ I, charge I u h out w i) ≤
      4 * (varFlip u w (kids w h j) + pair u w (h-1) + pair u w h) := by
  classical
  let S := kids w h j
  let F (i : ℤ) := (u (flip w i) - meanFlip u w S)^2
  let E := 3 * (varFlip u w S + pair u w (h-1) + pair u w h)
  have he : 0 ≤ E := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (var_nonneg ..) (pair_nonneg ..)) (pair_nonneg ..))
  have hf : ∀ i, 0 ≤ (if i ∈ S then F i else 0) := by
    intro i
    split
    · exact sq_nonneg _
    · exact le_rfl
  have point : ∀ i ∈ I, charge I u h out w i ≤
      (if i ∈ S then F i else 0) + (if i = h-1 then E else 0) := by
    intro i _
    unfold charge
    split
    next p =>
      by_cases eq : i = h-1
      · subst i
        rw [if_pos rfl]
        exact (extra_le g hj p.1 u).trans (le_add_of_nonneg_left (hf _))
      · have hk : i ∈ S := p.1.kid g eq
        have ne : (kids w h j).Nonempty := ⟨i,hk⟩
        rw [if_neg eq,if_pos hk,add_zero,center_closed hj g,if_pos ne]
    next =>
      exact add_nonneg (hf _) (by split <;> first | exact he | exact le_rfl)
  have estimate := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_ite_eq'] at estimate
  have hsub : (∑ i ∈ I with i ∈ S, F i) ≤ varFlip u w S :=
    sum_le_sum_of_subset_of_nonneg (fun _ e => (mem_filter.mp e).2)
      (fun _ _ _ => sq_nonneg _)
  have hlast : (if h-1 ∈ I then E else 0) ≤ E := by split <;> first | exact he | exact le_rfl
  apply estimate.trans
  apply (add_le_add hsub hlast).trans
  change varFlip u w S + E ≤ 4 * (varFlip u w S + pair u w (h-1) + pair u w h)
  unfold E
  linarith only [pair_nonneg u w (h-1),pair_nonneg u w h]

theorem charge_sum_le (I : Finset ℤ) (u : Row → ℝ) (w : Row) (h : ℤ) (out : Bool) :
    (∑ i ∈ I, charge I u h out w i) ≤
      4 * (sibWord I u w h + pair u w (h-1) + pair u w h) := by
  classical
  by_cases e : ∃ j ∈ I, Chord w h j
  · obtain ⟨j,hj,g⟩ := e
    have hv : varFlip u w (kids w h j) ≤ sibWord I u w h := by
      have z := single_le_sum (f:=fun j =>
        if Chord w h j then varFlip u w (kids w h j) else 0)
        (fun j (_ : j ∈ I) => by
          split
          · exact var_nonneg ..
          · exact le_rfl) hj
      rw [if_pos g] at z
      exact z
    apply (charge_closed_le g hj u out).trans
    linarith only [hv]
  · have z : ∀ i ∈ I, charge I u h out w i = 0 := by
      intro i _
      simp [charge,e]
    rw [sum_eq_zero z]
    linarith only [sibWord_nonneg I u w h, pair_nonneg u w (h-1),pair_nonneg u w h]

theorem rep_error (hC : ClosedCube C (Icc a n)) (hu : ∀ w, |u w| ≤ 1)
    (hh : h ∈ Icc a n) (hm : h-1 ∈ Icc a n) (out : Bool) :
    (∑ w ∈ C, (u w - rep (Icc a n) u h out w)^2) ≤
      4 * (sibAt C (Icc a n) u h + adjAt C u (h-1) + adjAt C u h) +
        ∑ w ∈ C, miss (RightTrip w (h+1) n 2) := by
  let I := Icc a n
  have estimate := sum_le_sum (s:=C) (fun w _ => rep_pointwise hu hh hm w out)
  rw [sum_add_distrib,sum_comm] at estimate
  apply estimate.trans
  have e : (∑ i ∈ I, ∑ w ∈ C, charge I u h out (flip w i) i) =
      ∑ w ∈ C, ∑ i ∈ I, charge I u h out w i := by
    rw [sum_comm (s:=C)]
    exact sum_congr rfl (fun i hi => hC.sum_flip hi (fun w => charge I u h out w i))
  dsimp only [I] at e
  rw [e]
  apply add_le_add_left
  apply (sum_le_sum (s:=C) (fun w _ => charge_sum_le (Icc a n) u w h out)).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (sum_pair_le hC hm u)) (sum_pair_le hC hh u)) (by norm_num)

end
end Noodle.Deletion
