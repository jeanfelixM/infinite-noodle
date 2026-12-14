import Noodle.DeleteStop
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
The stopped process gives a uniform finite-time bound for missing a lower
barrier. Reversing both order and signs provides the analogous left excursion.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

namespace Walk
variable {p : ℕ → ℤ} {back : Bool} {d M : ℤ} {N : ℕ}
  {C : Finset Row} {I : Finset ℤ}

def width (d M : ℤ) := (d : ℝ) + 1 + (M : ℝ)

theorem width_pos (hd : 0 ≤ d) (hm : 0 ≤ M) : 0 < width d M :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Int.cast_nonneg hd) zero_lt_one)
    (Int.cast_nonneg hm)

theorem stop_real_bounds (hd : 0 ≤ d) (hm : 0 ≤ M) (p : ℕ → ℤ) (back : Bool)
    (w : Row) (N : ℕ) :
    -(d : ℝ)-1 ≤ (stop p back d M w N : ℝ) ∧ (stop p back d M w N : ℝ) ≤ (M : ℝ) := by
  obtain ⟨hl,hr⟩ := stop_bounds hd hm p back w N
  refine ⟨?_,Int.cast_le.mpr hr⟩
  simpa only [Int.cast_sub,Int.cast_neg,Int.cast_one] using
    (Int.cast_le.mpr hl : ((-d-1 : ℤ) : ℝ) ≤ _)

theorem stop_square (hd : 0 ≤ d) (hm : 0 ≤ M) (p : ℕ → ℤ) (back : Bool)
    (w : Row) (N : ℕ) : (stop p back d M w N : ℝ)^2 ≤ (width d M)^2 := by
  obtain ⟨hl,hr⟩ := stop_real_bounds hd hm p back w N
  unfold width
  apply sq_le_sq'
  · linarith only [hl,Int.cast_nonneg (R:=ℝ) hm]
  · linarith only [hr,Int.cast_nonneg (R:=ℝ) hd]

theorem miss_point (hd : 0 ≤ d) (hm : 0 ≤ M) (p : ℕ → ℤ) (back : Bool)
    (w : Row) (N : ℕ) :
    width d M * miss (Hit p back d w N) ≤
      (stop p back d M w N : ℝ) + ((d : ℝ)+1) + width d M * alive d M (stop p back d M w N) := by
  have lower := (stop_real_bounds hd hm p back w N).1
  unfold miss
  split
  next =>
    have e := mul_nonneg (width_pos hd hm).le (alive_nonneg d M (stop p back d M w N))
    linarith only [lower,e]
  next no =>
    by_cases upper : stop p back d M w N = M
    · simp [upper,alive,width]
      linarith
    have eq := (stop_no_hit hd hm no).resolve_left upper
    have live : -d ≤ stop p back d M w N ∧ stop p back d M w N < M := by
      have low : -d ≤ raw p back w N := le_of_not_gt (fun e => no ⟨N,le_rfl,e⟩)
      have := (stop_bounds hd hm p back w N).2
      omega
    rw [alive,if_pos live]
    linarith only [lower]

theorem count (hC : ClosedCube C I) (inj : Function.Injective p)
    (hd : 0 ≤ d) (hm : 0 ≤ M) (back : Bool) (readable : ∀ i < N, p i ∈ I)
    (hn : (width d M)^3 ≤ (N : ℝ)) :
    width d M * (∑ w ∈ C, miss (Hit p back d w N)) ≤ ((d : ℝ) + 2) * C.card := by
  obtain ⟨mean,second⟩ := stopped_moments hC inj back d M readable
  have sq := sum_le_sum (s:=C) (fun w _ => stop_square hd hm p back w N)
  rw [sum_const,nsmul_eq_mul] at sq
  have active : width d M * (∑ w ∈ C, alive d M (stop p back d M w N)) ≤ (C.card : ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos (width_pos hd hm) 2)
    calc
      _ = (width d M)^3 * (∑ w ∈ C, alive d M (stop p back d M w N)) := by ring
      _ ≤ (N : ℝ) * (∑ w ∈ C, alive d M (stop p back d M w N)) :=
        mul_le_mul_of_nonneg_right hn (sum_nonneg (fun _ _ => alive_nonneg ..))
      _ ≤ _ := second.trans (sq.trans (le_of_eq (mul_comm ..)))
  have g := sum_le_sum (s:=C) (fun w _ => miss_point hd hm p back w N)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,mean,sum_const,nsmul_eq_mul,← mul_sum] at g
  linarith only [g,active]

theorem uniform (d : ℤ) (hd : 0 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Finset ℤ} {C : Finset Row} {p : ℕ → ℤ} (back : Bool),
      ClosedCube C I → Function.Injective p → (∀ i < N, p i ∈ I) →
      (∑ w ∈ C, miss (Hit p back d w N)) ≤ ε * C.card := by
  obtain ⟨m,h⟩ := exists_nat_ge (((d : ℝ)+2)/ε)
  have hm : 0 ≤ (m : ℤ) := by omega
  have big : (d : ℝ) + 2 ≤ width d m * ε := by
    apply (div_le_iff₀ he).mp
    refine h.trans ?_
    unfold width
    rw [Int.cast_natCast]
    linarith only [Int.cast_nonneg (R:=ℝ) hd]
  obtain ⟨N,hn⟩ := exists_nat_ge ((width d m)^3)
  refine ⟨N,?_⟩
  intro I C p back hC inj read
  apply le_of_mul_le_mul_left _ (width_pos hd hm)
  rw [← mul_assoc]
  exact (count hC inj hd hm back read hn).trans
    (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg _))

theorem right_raw (w : Row) (s : ℤ) (k : ℕ) :
    raw (fun i => s+i) false w k = inc w s (s+k) := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [raw,ih,Nat.cast_succ,← add_assoc,inc_succ_right w (show s ≤ s + k by omega)]
    rfl

theorem left_raw (w : Row) (s : ℤ) (k : ℕ) :
    raw (fun i => s-i-1) true w k = -inc w (s-k) s := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [raw,ih,Nat.cast_succ,show s-((k : ℤ)+1)=s-k-1 by omega,
      inc_succ_left w (show s-(k : ℤ)-1 < s by omega),sub_add_cancel]
    simp only [jump,if_true]
    omega

end Walk

theorem right_trip_bound (d : ℤ) (hd : 0 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Finset ℤ} {C : Finset Row} {s R : ℤ},
      ClosedCube C I → s + N ≤ R → Ico s (s+N) ⊆ I →
      (∑ w ∈ C, miss (RightTrip w s R d)) ≤ ε * C.card := by
  obtain ⟨N,g⟩ := Walk.uniform d hd ε he
  refine ⟨N,?_⟩
  intro I C s R hC hr sub
  have inj : Function.Injective (fun i : ℕ => s+i) := by
    intro i j e
    dsimp only at e
    omega
  have read : ∀ i < N, s + (i : ℕ) ∈ I := fun i hi => sub (mem_Ico.mpr (by omega))
  apply le_trans _ (g false hC inj read)
  apply sum_le_sum
  intro w _
  apply miss_mono
  rintro ⟨k,hk,h⟩
  rw [Walk.right_raw] at h
  exact ⟨s+k,by omega,by omega,h⟩

theorem left_trip_bound (d : ℤ) (hd : 0 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {I : Finset ℤ} {C : Finset Row} {s L : ℤ},
      ClosedCube C I → L < s - N → Ico (s-N) s ⊆ I →
      (∑ w ∈ C, miss (LeftTrip w s L d)) ≤ ε * C.card := by
  obtain ⟨N,g⟩ := Walk.uniform d hd ε he
  refine ⟨N,?_⟩
  intro I C s L hC hl sub
  have inj : Function.Injective (fun i : ℕ => s-i-1) := by
    intro i j e
    dsimp only at e
    omega
  have read : ∀ i < N, s - (i : ℕ) - 1 ∈ I := fun i hi => sub (mem_Ico.mpr (by omega))
  apply le_trans _ (g true hC inj read)
  apply sum_le_sum
  intro w _
  apply miss_mono
  rintro ⟨k,hk,h⟩
  rw [Walk.left_raw] at h
  exact ⟨s-k,by omega,by omega,by omega⟩

end
end Noodle.Deletion
