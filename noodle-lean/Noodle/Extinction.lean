import Noodle.Translate

/-! Translation reverses the order on a putative unique infinite path.
The one-row estimates force the same comparison to be preserved. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {n : ℕ}

def BadEnd (n : ℕ) (x : Sample) :=
  ¬ (compAt x 0 n = -compAt x n 1 ∧
     compAt x 0 (1-n) = compAt x 1 (1-n) ∧ compAt x (1-n) 0 = compAt x (1-n) 1)

theorem test_badEnd (n : ℕ) : Test (BadEnd n) :=
  ((test_eq (meas_compAt _ _) (meas_compAt _ _).neg).both
    ((test_eq (meas_compAt _ _) (meas_compAt _ _)).both
      (test_eq (meas_compAt _ _) (meas_compAt _ _)))).no

theorem badEnd_eventually (ht : Typical x) : ∀ᶠ n in atTop, ¬ BadEnd n x := by
  obtain ⟨hg,hu,hr⟩ := ht
  obtain ⟨N,hN⟩ := compAt_succ_eventually hg hu hr 0
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hr.distinct_left 0)
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (hr.distinct_left 1)
  filter_upwards [eventually_ge_atTop (N+N₀+N₁+1),hr.distinct_right 1] with n hn he
  have ha := (hN n (by omega)).1
  have hb := (hN (n-1) (by omega)).2
  have hc := compAt_swap hg hu hr (h₀ (n-1) (by omega)).symm
  have hd := compAt_swap hg hu hr (h₁ (n-1) (by omega)).symm
  have hsub : -((↑(n-1:ℕ)):ℤ) = 1-(n:ℤ) := by omega
  rw [hsub] at hb hc hd
  refine fun h => h ⟨ha.trans (compAt_swap hg hu hr he),hb,?_⟩
  rw [hc,hd,hb,zero_add]

theorem badEnd_vanish (hs : ∀ᵐ x ∂law, Survival x) :
    Tendsto (fun n => prob (BadEnd n)) atTop (𝓝 0) :=
  prob_vanish test_badEnd ((ae_typical hs).mono fun _ => badEnd_eventually)

theorem reversal (h1 : ¬BadEnd n x) (h2 : ¬BadEnd n (shift n x)) :
    obs n x = -obs n (shift 1 x) := by
  have h := (not_not.mp h1).1
  have he : compAt x n 1 = compAt x (n+1) 1 := by
    by_cases hp : (n:ℤ)%2=0
    · have h' := (not_not.mp h2).2.1
      simpa only [compAt_even _ _ _ hp,zero_add,sub_add_cancel,show (1:ℤ)+n=(n:ℤ)+1 by omega] using h'
    · have h' := (not_not.mp h2).2.2
      simpa only [compAt_odd _ _ _ hp,zero_add,sub_add_cancel,show (1:ℤ)+n=(n:ℤ)+1 by omega] using h'
  rw [obs,obs,compAt_odd _ _ _ (by decide : (1:ℤ)%2≠0),zero_add,← he]
  exact h

theorem stable_and_reversed (x : Sample) (n : ℕ) :
    (BadEnd n x ∨ BadEnd n (shift n x)) ∨
      (RowChange true n x ∨ RowChange false n (move true x)) := by
  by_contra hn
  have h := reversal (x:=x) (n:=n) (fun h => hn (.inl (.inl h))) (fun h => hn (.inl (.inr h)))
  have h1 : obs n x = obs n (move true x) := by
    by_contra h'; exact hn (.inr (.inl h'))
  have h2 : obs n (move true x) = obs n (move false (move true x)) := by
    by_contra h'; exact hn (.inr (.inr h'))
  rw [move_both] at h2
  rw [← h2,← h1] at h
  rcases compAt_values x 0 n with ha|ha <;> norm_num [obs,ha] at h

theorem not_ae_survival : ¬(∀ᵐ x ∂law, Survival x) := by
  intro hs
  have he : 0 < (1:ℝ)/4 := by norm_num
  obtain ⟨n,hb,ht,hf⟩ := (((badEnd_vanish hs).eventually (gt_mem_nhds he)).and
    ((row_change_small hs true he).and (row_change_small hs false he))).exists
  have h0 := prob_le_add (P:=fun _ => True) (Q:=fun x => BadEnd n x ∨ BadEnd n (shift n x))
    (R:=fun x => RowChange true n x ∨ RowChange false n (move true x))
    (fun x _ => stable_and_reversed x n)
  have h1 : prob (fun x => BadEnd n x ∨ BadEnd n (shift n x)) ≤
      prob (BadEnd n) + prob (fun x => BadEnd n (shift n x)) := prob_le_add (fun _ h => h)
  have h2 : prob (fun x => RowChange true n x ∨ RowChange false n (move true x)) ≤
      prob (RowChange true n) + prob (fun x => RowChange false n (move true x)) :=
    prob_le_add (fun _ h => h)
  rw [(test_badEnd n).preserved (law_shift n)] at h1
  rw [(test_rowChange false n).preserved (law_move true)] at h2
  rw [show prob (fun _ => True) = 1 by simp [prob]] at h0
  change prob (BadEnd n) < 1/4 at hb
  linarith only [h0,h1,h2,hb,ht,hf]

/-- Every component in the stationary infinite noodle is finite almost surely. -/
theorem ae_extinction : ∀ᵐ x ∂law, ∀ i : ℤ, Set.Finite {j : ℤ | Conn x i j} := by
  filter_upwards [survival_dichotomy.resolve_right not_ae_survival] with x hx i
  exact Set.not_infinite.mp fun hi => hx ⟨i,hi⟩

/-- Probability in the extended nonnegative reals. -/
def theta : ℝ≥0∞ := law {x | Live x 0}

theorem theta_zero : theta = 0 := by
  have h : ∀ᵐ x ∂law, ¬Live x 0 :=
    ae_extinction.mono fun _ hx => Set.not_infinite.mpr (hx 0)
  exact (measureReal_eq_zero_iff (μ:=law) (s:={x | Live x 0})).mp (prob_zero.mpr h)

end
end Noodle

