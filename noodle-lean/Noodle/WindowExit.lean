import Noodle.Extinction

/-! Coordinate exits, dangling incidences and continuity of the root probability. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {n m : ℕ}

def Matched (w : Row) (i j : ℤ) := Chord w i j ∨ Chord w j i

theorem Matched.unique (h : Matched w i j) (h' : Matched w i k) : j = k := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.right_unique h'
  · exact (Bool.false_ne_true (h'.2.1.symm.trans h.1)).elim
  · exact (Bool.false_ne_true (h.2.1.symm.trans h'.1)).elim
  · exact h.left_unique h'

theorem GoodRow.matched (hw : GoodRow w) (i : ℤ) : ∃ j, Matched w i j := by
  cases h : w i
  · obtain ⟨j,hj⟩ := hw.2.1 _ h
    exact ⟨j,.inr hj⟩
  · obtain ⟨j,hj⟩ := hw.1 _ h
    exact ⟨j,.inl hj⟩

def Internal (x : Sample) (n : ℕ) := Relation.EqvGen (fun i j =>
  i ∈ win n ∧ j ∈ win n ∧ ∃ r : Bool, Chord (x r) i j)

def Dangling (n : ℕ) (x : Sample) :=
  ∃ i ∈ win n, Internal x n 0 i ∧ ∃ r : Bool, ¬∃ j ∈ win n, Matched (x r) i j

def Exit (n : ℕ) (x : Sample) := ∃ j, Conn x 0 j ∧ j ∉ win n

theorem Internal.conn (h : Internal x n i j) : Conn x i j :=
  Relation.EqvGen.mono (fun _ _ h' => h'.2.2) _ _ h

theorem no_dangling_step (h : ¬Dangling n x) (hi : i ∈ win n ∧ Internal x n 0 i)
    (hj : Matched (x r) i j) : j ∈ win n ∧ Internal x n 0 j := by
  have hh : ∃ k ∈ win n, Matched (x r) i k := by
    by_contra hn
    exact h ⟨i,hi.1,hi.2,r,hn⟩
  obtain ⟨k,hk,hk'⟩ := hh
  have he := hk'.unique hj
  subst k
  refine ⟨hk,Relation.EqvGen.trans _ _ _ hi.2 ?_⟩
  rcases hj with hj|hj
  · exact .rel _ _ ⟨hi.1,hk,r,hj⟩
  · exact .symm _ _ (.rel _ _ ⟨hk,hi.1,r,hj⟩)

theorem dangling_iff_exit (hx : Good x) : Dangling n x ↔ Exit n x := by
  constructor
  · rintro ⟨i,_,hi,r,hr⟩
    obtain ⟨j,hj⟩ := (hx r).matched i
    refine ⟨j,hi.conn.trans ?_,fun h => hr ⟨j,h,hj⟩⟩
    rcases hj with hj|hj
    · exact Conn.of_chord hj
    · exact (Conn.of_chord hj).symm
  · rintro ⟨j,hj,hn⟩
    by_contra hd
    let P (i : ℤ) := i ∈ win n ∧ Internal x n 0 i
    have hh {a b : ℤ} (h : Conn x a b) : P a ↔ P b := by
      induction h with
      | rel a b h =>
        obtain ⟨r,h⟩ := h
        exact ⟨fun ha => no_dangling_step (r:=r) hd ha (.inl h),
          fun hb => no_dangling_step (r:=r) hd hb (.inr h)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact hn (((hh hj).mp ⟨mem_Icc.mpr (by omega),.refl _⟩).1)

theorem Agree.chord (h : Agree n x y) (hi : i ∈ win n) (hj : j ∈ win n) (r : Bool) :
    Chord (x r) i j ↔ Chord (y r) i j := by
  have he (k : ℤ) (hl : i ≤ k) (hu : k ≤ j) : x r k = y r k :=
    h r _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hl,hu.trans (mem_Icc.mp hj).2⟩)
  exact ⟨fun hc => hc.eqOn he,fun hc => hc.eqOn (fun _ hl hu => (he _ hl hu).symm)⟩

theorem Agree.internal (h : Agree n x y) : Internal x n = Internal y n := by
  unfold Internal
  congr 1
  funext i j
  apply propext
  exact and_congr_right (fun hi => and_congr_right (fun hj => exists_congr (h.chord hi hj)))

theorem dangling_local (n : ℕ) : LocalTest n (Dangling n) := by
  intro x y h
  unfold Dangling
  rw [h.internal]
  refine exists_congr fun i => and_congr_right fun hi => and_congr Iff.rfl ?_
  refine exists_congr fun r => not_congr (exists_congr fun j => and_congr_right fun hj => ?_)
  exact or_congr (h.chord hi hj r) (h.chord hj hi r)

def q (n : ℕ) : ℝ≥0∞ := law {x | Exit n x}

theorem exit_measurable (n : ℕ) : Test (Exit n) :=
  test_ex (fun j => (test_conn 0 j).both (test_const _))

theorem exits_decrease : Antitone (fun n => {x | Exit n x}) := by
  intro m n h x hx
  obtain ⟨j,hj,hj'⟩ := hx
  exact ⟨j,hj,fun hh => hj' (win_le h hh)⟩

theorem q_antitone : Antitone q := fun _ _ h => measure_mono (exits_decrease h)

theorem exit_all : (⋂ n : ℕ, {x | Exit n x}) = {x | Live x 0} := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, Exit n x) ↔ Live x 0
  constructor
  · intro hx hfin
    obtain ⟨a,ha⟩ := Set.Finite.bddBelow hfin
    obtain ⟨b,hb⟩ := Set.Finite.bddAbove hfin
    obtain ⟨j,hj,hn⟩ := hx (a.natAbs+b.natAbs)
    have hl : a ≤ j := ha hj
    have hu : j ≤ b := hb hj
    exact hn (mem_Icc.mpr (by omega))
  · exact fun h n => h.exists_notMem_finset (win n)

theorem q_limit : Tendsto q atTop (𝓝 theta) := by
  have h := tendsto_measure_iInter_atTop (μ:=law)
    (fun n => MeasurableSet.nullMeasurableSet (exit_measurable n)) exits_decrease
    ⟨0,measure_ne_top law _⟩
  rw [exit_all] at h
  exact h

theorem theta_inf : theta = ⨅ n, q n :=
  tendsto_nhds_unique q_limit (tendsto_atTop_iInf q_antitone)

theorem theta_iff_absence : theta = 0 ↔ ∀ᵐ x ∂law, ¬Survival x := by
  have he : theta = 0 ↔ ∀ᵐ x ∂law, ¬ Live x 0 :=
    (measureReal_eq_zero_iff (μ:=law) (s:={x | Live x 0})).symm.trans prob_zero
  rw [he]
  constructor
  · intro h
    have ha : ∀ᵐ x ∂law, ∀ i, ¬ Live x i := by
      apply ae_all_iff.mpr; intro i
      simpa only [live_shift,zero_add] using ae_preserved (law_shift i) h
    exact ha.mono (fun _ hx ⟨i,hi⟩ => hx i hi)
  · exact fun h => h.mono (fun _ hx h' => hx ⟨0,h'⟩)

theorem q_vanish : Tendsto q atTop (𝓝 0) := theta_zero ▸ q_limit

end
end Noodle

