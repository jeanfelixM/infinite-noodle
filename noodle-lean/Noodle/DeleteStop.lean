import Noodle.DeleteMark

/-!
Finite walk estimate on an arbitrary closed cube. The walk is read along an
injective sequence of sites, with either choice of sign orientation. Before
exiting the strip, each increment has zero mean and variance one.
-/
namespace Noodle.Deletion.Walk
open Finset
noncomputable section

variable {p : ℕ → ℤ} {back : Bool} {d M : ℤ} {k N : ℕ} {w : Row}
  {C : Finset Row} {I : Finset ℤ}

def jump (back : Bool) (x : Bool) : ℤ := if back then - sign x else sign x

theorem jump_bounds (back x : Bool) : -1 ≤ jump back x ∧ jump back x ≤ 1 := by
  cases back <;> cases x <;> simp [jump]

def raw (p : ℕ → ℤ) (back : Bool) (w : Row) : ℕ → ℤ
  | 0 => 0
  | k+1 => raw p back w k + jump back (w (p k))

def Hit (p : ℕ → ℤ) (back : Bool) (d : ℤ) (w : Row) (N : ℕ) :=
  ∃ k ≤ N, raw p back w k < -d

def alive (d M x : ℤ) : ℝ := if -d ≤ x ∧ x < M then 1 else 0

def stop (p : ℕ → ℤ) (back : Bool) (d M : ℤ) (w : Row) : ℕ → ℤ
  | 0 => 0
  | k+1 =>
    let x := stop p back d M w k
    if -d ≤ x ∧ x < M then x + jump back (w (p k)) else x

theorem stop_bounds (hd : 0 ≤ d) (hm : 0 ≤ M) (p : ℕ → ℤ) (back : Bool) (w : Row) (N : ℕ) :
    -d-1 ≤ stop p back d M w N ∧ stop p back d M w N ≤ M := by
  induction N with
  | zero => rw [stop]; omega
  | succ k ih =>
    have := jump_bounds back (w (p k))
    simp only [stop]
    split <;> omega

theorem stop_no_hit (hd : 0 ≤ d) (hm : 0 ≤ M) (no : ¬ Hit p back d w N) :
    stop p back d M w N = M ∨ stop p back d M w N = raw p back w N := by
  induction N with
  | zero => exact .inr rfl
  | succ k ih =>
    have g : ¬ Hit p back d w k := by
      rintro ⟨i,hi,h⟩
      exact no ⟨i,by omega,h⟩
    have low : -d ≤ raw p back w k := le_of_not_gt (fun e => g ⟨k,le_rfl,e⟩)
    have hi := (stop_bounds hd hm p back w k).2
    rcases ih g with e|e
    · left
      simp [stop,e]
    · by_cases eq : stop p back d M w k = M
      · left
        simp [stop,eq]
      · right
        have h : -d ≤ stop p back d M w k ∧ stop p back d M w k < M := by omega
        simp only [stop,if_pos h,raw]
        rw [e]

theorem alive_nonneg (d M x : ℤ) : 0 ≤ alive d M x := by
  unfold alive
  split <;> simp

theorem alive_step (p : ℕ → ℤ) (back : Bool) (d M : ℤ) (w : Row) (k : ℕ) :
    alive d M (stop p back d M w (k+1)) ≤ alive d M (stop p back d M w k) := by
  simp only [stop]
  split
  next h =>
    unfold alive
    rw [if_pos h]
    split <;> simp
  next => exact le_rfl

theorem stop_flip (inj : Function.Injective p) (back : Bool) (d M : ℤ) (w : Row) (h : k ≤ N) :
    stop p back d M (flip w (p N)) k = stop p back d M w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have g : p k ≠ p N := fun e => by have := inj e; omega
    simp only [stop,ih (by omega),flip_of_ne w g]

theorem paired_moments (inj : Function.Injective p) (back : Bool) (d M : ℤ) (w : Row) (k : ℕ) :
    ((stop p back d M w (k+1) : ℝ) + stop p back d M (flip w (p k)) (k+1) =
      2 * (stop p back d M w k : ℝ)) ∧
    ((stop p back d M w (k+1) : ℝ)^2 + (stop p back d M (flip w (p k)) (k+1) : ℝ)^2 =
      2 * ((stop p back d M w k : ℝ)^2 + alive d M (stop p back d M w k))) := by
  simp only [stop,stop_flip inj back d M w (le_refl k),flip_at,alive]
  split
  · cases back <;> cases e : w (p k) <;> simp [jump] <;> constructor <;> ring
  · constructor <;> ring

/-- Summing over a cube pairs each partial path with the path that takes
the opposite next step, with no probabilistic limit theorem. -/
theorem sum_moments (hC : ClosedCube C I) (inj : Function.Injective p)
    (back : Bool) (d M : ℤ) (hk : p k ∈ I) :
    (∑ w ∈ C, (stop p back d M w (k+1) : ℝ)) = ∑ w ∈ C, (stop p back d M w k : ℝ) ∧
    (∑ w ∈ C, (stop p back d M w (k+1) : ℝ)^2) =
      (∑ w ∈ C, (stop p back d M w k : ℝ)^2) +
      (∑ w ∈ C, alive d M (stop p back d M w k)) := by
  constructor
  · have g := sum_congr (s₁:=C) rfl (fun w _ => (paired_moments inj back d M w k).1)
    rw [sum_add_distrib, hC.sum_flip hk (fun w => (stop p back d M w (k+1) : ℝ)),
      ← mul_sum] at g
    linarith only [g]
  · have g := sum_congr (s₁:=C) rfl (fun w _ => (paired_moments inj back d M w k).2)
    rw [sum_add_distrib, hC.sum_flip hk (fun w => (stop p back d M w (k+1) : ℝ)^2),
      ← mul_sum,sum_add_distrib] at g
    linarith only [g]

theorem stopped_moments (hC : ClosedCube C I) (inj : Function.Injective p)
    (back : Bool) (d M : ℤ) (readable : ∀ i < N, p i ∈ I) :
    (∑ w ∈ C, (stop p back d M w N : ℝ)) = 0 ∧
    (N : ℝ) * (∑ w ∈ C, alive d M (stop p back d M w N)) ≤
      ∑ w ∈ C, (stop p back d M w N : ℝ)^2 := by
  induction N with
  | zero => simp [stop]
  | succ k ih =>
    obtain ⟨mean,second⟩ := ih (fun i hi => readable i (by omega))
    obtain ⟨m,s⟩ := sum_moments hC inj back d M (readable k (by omega))
    refine ⟨m.trans mean,?_⟩
    have e := sum_le_sum (s:=C) (fun w _ => alive_step p back d M w k)
    rw [s,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left e (add_nonneg (Nat.cast_nonneg k) zero_le_one)).trans
      (by linarith only [second])

end
end Noodle.Deletion.Walk
