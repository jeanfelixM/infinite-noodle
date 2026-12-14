import Noodle.DeleteTerminal

/-!
For a positive label, mark the first minus, admitting the extra site h−1 in
output mode. Change the marked sign to a plus to obtain a common representative.
A sufficiently deep right excursion ensures the resulting chord closes.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {I : Finset ℤ} {w z : Row} {h i j a b t n : ℤ} {out : Bool} {u : Row → ℝ}

/-- The first minus on a candidate list. After the optional extra site, this
is the (unique) closing of h in the original word. -/
def Mark (w : Row) (h : ℤ) (out : Bool) (i : ℤ) :=
  w h = true ∧ w i = false ∧
  ((out = true ∧ i = h-1) ∨ ((out = true → w (h-1) = true) ∧ Dyck w (h+1) i))

theorem Mark.chord (p : Mark w h out i) (hi : i ≠ h-1) : Chord w h i :=
  ⟨p.1,p.2.1,(p.2.2.resolve_left (fun e => hi e.2)).2⟩

theorem Mark.unique (p : Mark w h out i) (q : Mark w h out j) : i = j := by
  rcases p.2.2 with ⟨ep,ei⟩|⟨fp,dp⟩ <;> rcases q.2.2 with ⟨eq,ej⟩|⟨fq,dq⟩
  · exact ei.trans ej.symm
  · have f := p.2.1
    simp [ei,fq ep] at f
  · have f := q.2.1
    simp [ej,fp eq] at f
  · exact (show Chord w h i from ⟨p.1,p.2.1,dp⟩).right_unique ⟨q.1,q.2.1,dq⟩

theorem Mark.plus (p : Mark (flip w i) h out i) : w i = true := by
  simpa using p.2.1

theorem Mark.kid (p : Mark (flip w i) h out i) (g : Chord w h j)
    (hi : i ≠ h-1) : i ∈ kids w h j := by
  have f := p.chord hi
  have hi' := f.lt
  have d : Dyck w (h+1) i := f.2.2.eqOn (fun k _ hk => flip_of_ne w hk.ne)
  refine mem_kids.mpr ⟨hi',?_,p.plus,d⟩
  by_contra! hji
  rcases hji.eq_or_lt with e|e
  · subst j
    have m := g.2.1
    simp [p.plus] at m
  · have g' : Chord (flip w i) h j :=
      g.eqOn (fun k _ hk => (flip_of_ne w (hk.trans_lt e).ne).symm)
    exact e.ne (g'.right_unique f)

open scoped Classical in
def center (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) (w : Row) : ℝ :=
  if e : ∃ j ∈ I, Chord w h j then
    let S := kids w h (Classical.choose e)
    if S.Nonempty then meanFlip u w S else u (flip w (h-1))
  else 0

theorem center_closed (hj : j ∈ I) (g : Chord w h j) :
    center I u h w = if (kids w h j).Nonempty then meanFlip u w (kids w h j)
                      else u (flip w (h-1)) := by
  classical
  have e : ∃ j ∈ I, Chord w h j := ⟨j,hj,g⟩
  rw [center,dif_pos e, (Classical.choose_spec e).2.right_unique g]

open scoped Classical in
def rep (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) (out : Bool) (w : Row) : ℝ :=
  if w h = true then
    if e : ∃ i ∈ I, Mark w h out i then center I u h (flip w (Classical.choose e)) else 0
  else u w

theorem rep_mark (hi : i ∈ I) (p : Mark w h out i) :
    rep I u h out w = center I u h (flip w i) := by
  classical
  have e : ∃ i ∈ I, Mark w h out i := ⟨i,hi,p⟩
  rw [rep,if_pos p.1,dif_pos e,(Classical.choose_spec e).2.unique p]

theorem rep_match (hi : i ∈ I) (hj : j ∈ I) (p : Mark w h out i) (q : Mark z h out j)
    (f : flip w i = flip z j) : rep I u h out w = rep I u h out z := by
  rw [rep_mark hi p,rep_mark hj q,f]

/-- First descent furnishes a closing inside the finite interval. -/
theorem close_before (wh : w h = true) (hh : h ∈ Icc a n)
    (e : h+1 ≤ t) (f : t ≤ n) (d : inc w (h+1) t < 0) :
    ∃ j ∈ Icc a n, Chord w h j := by
  let S := (Icc (h+1) t).filter (fun k => inc w (h+1) k < 0)
  have hn : S.Nonempty := ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨e,le_rfl⟩,d⟩⟩
  let k := S.min' hn
  obtain ⟨hk,dk⟩ := mem_filter.mp (show k ∈ S from S.min'_mem hn)
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  have hk' : h+1 < k := by
    rcases hk1.eq_or_lt with g|g
    · simp [← g] at dk
    · exact g
  have pre : ∀ i, h+1 ≤ i → i ≤ k-1 → 0 ≤ inc w (h+1) i := by
    intro i hi hi'
    by_contra! m
    have him : i ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,m⟩
    have : k ≤ i := S.min'_le i him
    omega
  have h0 := pre (k-1) (by omega) le_rfl
  have f' := inc_succ_right w (show h+1 ≤ k-1 by omega)
  rw [sub_add_cancel] at f'
  obtain ⟨ha,_⟩ := mem_Icc.mp hh
  refine ⟨k-1,mem_Icc.mpr (by omega),wh,?_,by omega,?_,pre⟩
  · cases hg : w (k-1)
    · rfl
    · rw [hg,sign_true] at f'
      omega
  · have := sign_bounds (w (k-1))
    omega

theorem inc_flip_le (w : Row) (i a b : ℤ) :
    inc (flip w i) a b ≤ inc w a b + 2 := by
  by_cases g : a ≤ i ∧ i < b
  · have f : inc (flip w i) a i = inc w a i :=
      inc_eqOn (fun k _ hk => flip_of_ne w hk.ne)
    have f' : inc (flip w i) (i+1) b = inc w (i+1) b :=
      inc_eqOn (fun k hk _ => flip_of_ne w (show k ≠ i by omega))
    rw [inc_split (flip w i) g.1 g.2.le,inc_split w g.1 g.2.le,
      inc_succ_left (flip w i) g.2,inc_succ_left w g.2,f,f']
    have := sign_bounds (w i)
    have := sign_bounds (flip w i i)
    omega
  · have f : inc (flip w i) a b = inc w a b :=
      inc_eqOn (fun k hk hk' => flip_of_ne w (show k ≠ i by omega))
    omega

theorem mark_of_trip (wh : w h = true) (hh : h ∈ Icc a n) (hm : h-1 ∈ Icc a n)
    (r : RightTrip w (h+1) n 2) (out : Bool) :
    ∃ i ∈ Icc a n, Mark w h out i := by
  by_cases e : out = true ∧ w (h-1) = false
  · exact ⟨h-1,hm,wh,e.2,.inl ⟨e.1,rfl⟩⟩
  obtain ⟨t,h1,h2,h3⟩ := r
  obtain ⟨j,hj,g⟩ := close_before wh hh h1 h2 (by omega)
  exact ⟨j,hj,wh,g.2.1,.inr ⟨fun ho =>
    Bool.eq_true_of_not_eq_false (fun f => e ⟨ho,f⟩),g.2.2⟩⟩

theorem Mark.closed_of_trip (p : Mark w h out i) (hh : h ∈ Icc a n)
    (r : RightTrip w (h+1) n 2) : ∃ j ∈ Icc a n, Chord (flip w i) h j := by
  obtain ⟨t,h1,h2,h3⟩ := r
  have e : h ≠ i := by
    intro f
    have g := p.2.1
    simp [← f,p.1] at g
  have f := inc_flip_le w i (h+1) t
  exact close_before ((flip_of_ne w e).trans p.1) hh h1 h2 (by omega)

open scoped Classical in
def charge (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) (out : Bool) (w : Row) (i : ℤ) : ℝ :=
  if Mark (flip w i) h out i ∧ (∃ j ∈ I, Chord w h j) then
    (u (flip w i) - center I u h w)^2
  else 0

theorem charge_nonneg (I : Finset ℤ) (u : Row → ℝ) (h : ℤ) (out : Bool) (w : Row) (i : ℤ) :
    0 ≤ charge I u h out w i := by
  unfold charge
  split
  · exact sq_nonneg _
  · exact le_rfl

open scoped Classical in
def miss (p : Prop) : ℝ := if p then 0 else 1

theorem miss_nonneg (p : Prop) : 0 ≤ miss p := by
  unfold miss
  split <;> simp

theorem miss_mono {p q : Prop} (h : p → q) : miss q ≤ miss p := by
  unfold miss
  split <;> split <;> first | simp | tauto

/-- Move a marked word into its canonical fiber. Missing closes are
charged at most one unit per word, before changing variables. -/
theorem rep_pointwise (hu : ∀ w, |u w| ≤ 1) (hh : h ∈ Icc a n) (hm : h-1 ∈ Icc a n)
    (w : Row) (out : Bool) :
    (u w - rep (Icc a n) u h out w)^2 ≤
      (∑ i ∈ Icc a n, charge (Icc a n) u h out (flip w i) i) + miss (RightTrip w (h+1) n 2) := by
  classical
  have hp := sum_nonneg (s:=Icc a n)
    (fun i _ => charge_nonneg (Icc a n) u h out (flip w i) i)
  have hq := miss_nonneg (RightTrip w (h+1) n 2)
  have hu' := (sq_le_one_iff_abs_le_one _).mpr (hu w)
  by_cases wh : w h = true
  · by_cases e : ∃ i ∈ Icc a n, Mark w h out i
    · obtain ⟨i,hi,p⟩ := e
      rw [rep_mark hi p]
      by_cases g : ∃ j ∈ Icc a n, Chord (flip w i) h j
      · have lb := single_le_sum (s:=Icc a n)
          (fun k _ => charge_nonneg (Icc a n) u h out (flip w k) k) hi
        apply le_trans _ (le_add_of_nonneg_right hq)
        refine le_trans (le_of_eq ?_) lb
        unfold charge
        rw [flip_flip,if_pos ⟨p,g⟩]
      · have bad : ¬ RightTrip w (h+1) n 2 := fun r => g (p.closed_of_trip hh r)
        rw [center,dif_neg g,sub_zero,miss,if_neg bad]
        exact hu'.trans (le_add_of_nonneg_left hp)
    · have bad : ¬ RightTrip w (h+1) n 2 := fun r => e (mark_of_trip wh hh hm r out)
      rw [rep,if_pos wh,dif_neg e,sub_zero,miss,if_neg bad]
      exact hu'.trans (le_add_of_nonneg_left hp)
  · rw [rep,if_neg wh,sub_self]
    simpa using add_nonneg hp hq

end
end Noodle.Deletion
