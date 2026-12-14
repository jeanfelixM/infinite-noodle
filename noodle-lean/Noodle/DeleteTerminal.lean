import Noodle.DeleteGap

/-!
A surviving separator forces a whole one-sided walk to stay on one side
of its starting height. This deterministic criterion avoids estimating the
number of terminal gaps.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A I : Finset ℤ} {U : Row → Finset ℤ} {w : Row} {x y i j s t L R m d : ℤ}

theorem sign_bounds (v : Bool) : -1 ≤ sign v ∧ sign v ≤ 1 := by
  cases v <;> simp

theorem inc_bounds (w : Row) {y : ℤ} (h : x ≤ y) :
    x - y ≤ inc w x y ∧ inc w x y ≤ y - x := by
  rcases h.eq_or_lt with e|e
  · subst y
    simp
  have b := inc_bounds w (show x ≤ y-1 by omega)
  have f := inc_succ_right w (show x ≤ y-1 by omega)
  rw [sub_add_cancel] at f
  have := sign_bounds (w (y-1))
  omega
termination_by (y-x).toNat
decreasing_by omega

theorem Rise.prefix_nonneg (p : Rise w x y) (hi : x < i) (hi' : i ≤ y) :
    0 ≤ Noodle.inc w (x+1) i := by
  by_cases e : i = x+1
  · simp [e]
  have z := p.2.2.2 i (by omega) hi'
  rw [inc_succ_left w (show x+1<i by omega),p.1,sign_true,show x+1+1=x+2 by omega]
  omega

theorem Desc.suffix_nonpos (p : Desc w x y) (hi : x < i) (hi' : i ≤ y) :
    Noodle.inc w i y ≤ 0 := by
  rcases hi'.eq_or_lt with e|e
  · simp [e]
  have z := p.1.2.2 i (by omega) (by omega)
  have f := inc_split w (show x+1 ≤ i by omega) e.le
  have := p.inc
  omega

theorem Terminal.right {x y : ℤ} (q : Terminal w A L R) (hR : R ∈ A)
    (e : Next A x y) (hx : L ≤ x) (hy : y ≤ R) (p : Rise w x y)
    (hi : x < i) (hi' : i ≤ R) : 0 ≤ inc w (x+1) i := by
  by_cases h : i ≤ y
  · exact p.prefix_nonneg hi h
  obtain ⟨t,g,ht⟩ := exists_next e.right hR (by omega)
  have hxy := e.lt
  have hz := q.sorted _ _ _ hx ht e g p
  have z := Terminal.right q hR g (hx.trans hxy.le) ht hz (show y < i by omega) hi'
  rw [inc_split w (show x+1 ≤ y by omega) (show y ≤ i by omega),
    p.inc, inc_succ_left w (show y < i by omega)]
  have := sign_bounds (w y)
  omega
termination_by (R-x).toNat
decreasing_by omega

theorem Terminal.left {x y : ℤ} (q : Terminal w A L R) (hL : L ∈ A)
    (e : Next A x y) (hx : L ≤ x) (hy : y ≤ R) (p : Desc w x y)
    (hi : L < i) (hi' : i ≤ y) : inc w i y ≤ 0 := by
  by_cases h : x < i
  · exact p.suffix_nonpos h hi'
  obtain ⟨t,g,ht⟩ := exists_prev hL e.left (by omega)
  have hxy := e.lt
  have hz := (q.each _ _ ht (hxy.le.trans hy) g).resolve_right
    (fun f => p.not_rise (q.sorted _ _ _ ht hy g e f))
  have z := Terminal.left q hL g ht (hxy.le.trans hy) hz hi (show i ≤ x by omega)
  rw [inc_split w (show i ≤ x by omega) hxy.le,inc_succ_left w hxy,p.inc]
  have := sign_bounds (w x)
  omega
termination_by (y-L).toNat
decreasing_by omega

theorem Terminal.blocked (q : Terminal w A L R) (hL : L ∈ A) (hR : R ∈ A)
    (hx : x ∈ A) (hl : L < x) (hr : x < R) :
    (∀ i, L < i → i ≤ x → inc w i x ≤ 0) ∨
    (∀ j, x < j → j ≤ R → 0 ≤ inc w (x+1) j) := by
  obtain ⟨t,e,ht⟩ := exists_prev hL hx hl
  obtain ⟨y,g,hy⟩ := exists_next hx hR hr
  rcases q.each _ _ ht hr.le e with d|p
  · exact .inl (fun _ hi he => q.left hL e ht hr.le d hi he)
  · have f := q.sorted _ _ _ ht hy e g p
    exact .inr (fun _ hj he => q.right hR g hl.le hy f hj he)

/-- Right and left walk excursions. The left endpoint L is excluded. -/
def RightTrip (w : Row) (s R d : ℤ) := ∃ t, s ≤ t ∧ t ≤ R ∧ inc w s t < -d

def LeftTrip (w : Row) (s L d : ℤ) := ∃ t, L < t ∧ t ≤ s ∧ d < inc w t s

theorem RightTrip.transfer (r : RightTrip w s R d) (hi : i ≤ s) (h : s - i + j ≤ d) :
    RightTrip w i R j := by
  obtain ⟨t,ht,ht',e⟩ := r
  refine ⟨t,hi.trans ht,ht',?_⟩
  rw [inc_split w hi ht]
  have := inc_bounds w hi
  omega

theorem LeftTrip.transfer (r : LeftTrip w s L d) (hi : s ≤ i) (h : i - s + j ≤ d) :
    LeftTrip w i L j := by
  obtain ⟨t,ht,ht',e⟩ := r
  refine ⟨t,ht,ht'.trans hi,?_⟩
  rw [inc_split w ht' hi]
  have := inc_bounds w hi
  omega

theorem Terminal.inactive (q : Terminal w A L R) (hL : L ∈ A) (hR : R ∈ A)
    (hl : L < -m) (hr : m < R)
    (left : LeftTrip w (-m) L (2*m)) (right : RightTrip w (m+1) R (2*m))
    (hx : x ∈ Icc (-m) m) : x ∉ A := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hx
  intro e
  rcases q.blocked hL hR e (by omega) (by omega) with f|f
  · obtain ⟨i,hi,hi',he⟩ := left.transfer (j:=0) h1 (by omega)
    exact he.not_ge (f i hi hi')
  · obtain ⟨j,hj,hj',he⟩ :=
      right.transfer (i:=x+1) (j:=0) (by omega) (by omega)
    exact (by have := f j (by omega) hj'; omega)

end
end Noodle.Deletion
