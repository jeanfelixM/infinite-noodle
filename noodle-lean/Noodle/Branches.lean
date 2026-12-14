import Noodle.Invariant
import Noodle.Regular

/-! No encounter, hence uniqueness, for the explicit iid probability measure. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

theorem win_card (n : ℕ) : (win n).card = 2*n+1 := by rw [win,Int.card_Icc]; omega
theorem win_le {n m : ℕ} (h : n ≤ m) : win n ⊆ win m := by
  intro i hi; simp only [win,mem_Icc] at *; omega

def Spill (x : Sample) (k : ℕ) (i : ℤ) :=
  ∃ r : Bool, ∃ j, RowFace (x r) i j ∧ j ∉ Icc (i-k) (i+k)

theorem test_spill (k : ℕ) (i : ℤ) : Test (fun x => Spill x k i) := by
  apply test_ex; intro r; apply test_ex; intro j
  exact (test_rowFace r i j).both (test_const _)

theorem spill_shift (k : ℕ) : Spill (shift d x) k i ↔ Spill x k (i+d) := by
  apply exists_congr; intro r
  apply exists_shift d; intro j
  simp only [shift,rowface_slide,mem_Icc]
  exact and_congr Iff.rfl (by omega)

theorem spill_vanish : Tendsto (fun k => prob (fun x => Spill x k 0)) atTop (𝓝 0) := by
  apply prob_vanish (fun k => test_spill k 0)
  filter_upwards [ae_good] with x hx
  have hf : Set.Finite {j | ∃ r, RowFace (x r) 0 j} := by
    apply (((hx true).face_finite 0).union ((hx false).face_finite 0)).subset
    rintro j ⟨r,h⟩
    cases r
    · exact .inr h
    · exact .inl h
  obtain ⟨l,hl⟩ := hf.bddBelow
  obtain ⟨u,hu⟩ := hf.bddAbove
  refine eventually_atTop.mpr ⟨l.natAbs + u.natAbs,fun k hk => ?_⟩
  rintro ⟨r,j,hj,hn⟩
  have h1 : j ≤ u := hu (show j ∈ {j | ∃ r, RowFace (x r) 0 j} from ⟨r,hj⟩)
  have h2 : l ≤ j := hl (show j ∈ {j | ∃ r, RowFace (x r) 0 j} from ⟨r,hj⟩)
  exact hn (mem_Icc.mpr (by omega))

theorem witness_spill (x : Sample) (R k n : ℕ) :
    ((win n).filter (Witness x R)).card ≤ ((win n).filter (Spill x k)).card + 2*(k+R) := by
  let I := win (n+k+R)
  have hi : win n ⊆ I := win_le (by omega)
  have hsub : Rim x I ⊆ (win n).filter (Spill x k) ∪ (I \ win n) := by
    intro i hi'
    obtain ⟨h0,r,j,hr,hj⟩ := mem_filter.mp hi'
    by_cases h : i ∈ win n
    · refine mem_union_left _ (mem_filter.mpr ⟨h,r,j,hr,fun h' => hj ?_⟩)
      simp only [I,win,mem_Icc] at *
      omega
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h0,h⟩)
  have hi' : (I \ win n).card = 2*(k+R) := by
    rw [card_sdiff_of_subset hi]
    simp only [I,win_card]
    omega
  have hb : ((win (n+k)).filter (Witness x R)).card ≤ (Rim x I).card := by
    have := witness_bound x R (n+k)
    simpa only [win,I,Nat.cast_add,neg_add,sub_eq_add_neg] using this
  have hle : (win n).filter (Witness x R) ⊆ (win (n+k)).filter (Witness x R) :=
    filter_subset_filter _ (win_le (by omega))
  refine (card_le_card hle).trans (hb.trans ((card_le_card hsub).trans ?_))
  rw [← hi']
  exact card_union_le _ _

theorem count_int {s : Finset α} {P : Sample → α → Prop}
    (hp : ∀ i, Test (fun x => P x i)) :
    Integrable (fun x => ((s.filter (P x)).card:ℝ)) law := by
  have h (x : Sample) : ((s.filter (P x)).card:ℝ) = ∑ i ∈ s, bit (P x i) := by
    rw [Finset.card_filter,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by by_cases h : P x i <;> simp [h,bit]
  simp_rw [h]
  exact integrable_finsetSum s fun i _ => (hp i).int

theorem prob_at_shift {F : Sample → ℤ → Prop} (ht : Test (fun x => F x 0))
    (hs : ∀ x d, F (shift d x) 0 ↔ F x d) (i : ℤ) :
    prob (fun x => F x i) = prob (fun x => F x 0) :=
  (prob_congr (fun x => (hs x i).symm)).trans (ht.preserved (law_shift i))

theorem witness_prob (R k n : ℕ) :
    ((win n).card:ℝ) * prob (fun x => Witness x R 0) ≤
      ((win n).card:ℝ) * prob (fun x => Spill x k 0) + ((2*(k+R) : ℕ):ℝ) := by
  have hw := count_int (s:=win n) (P:=fun x i => Witness x R i) (test_witness R)
  have hs := count_int (s:=win n) (P:=fun x i => Spill x k i) (test_spill k)
  have hi := integral_mono hw (hs.add (integrable_const (((2*(k+R) : ℕ):ℝ))))
    (by intro x; simp only [Pi.add_apply]; exact_mod_cast witness_spill x R k n)
  simp only [Pi.add_apply] at hi
  rw [count_expect (test_witness R),integral_add hs (integrable_const _),
    count_expect (test_spill k),integral_const] at hi
  have h1 := prob_at_shift (F:=fun x i => Witness x R i) (test_witness R 0)
    (fun x d => by rw [witness_shift,zero_add])
  have h2 := prob_at_shift (F:=fun x i => Spill x k i) (test_spill k 0)
    (fun x d => by rw [spill_shift,zero_add])
  simp_rw [h1,h2] at hi
  simpa [nsmul_eq_mul] using hi

theorem ae_no_witness (R : ℕ) : ∀ᵐ x ∂law, ¬ Witness x R 0 := by
  apply ae_of_prob_small
  intro ε he
  obtain ⟨k,hk⟩ := (spill_vanish.eventually (gt_mem_nhds he)).exists
  let q := prob (fun x => Spill x k 0)
  have h : 0 < ε-q := sub_pos.mpr hk
  obtain ⟨n,hn⟩ := exists_nat_gt ((((2*(k+R) : ℕ):ℝ)) / (ε-q))
  have hn' := (div_lt_iff₀ h).mp hn
  have hs : (n:ℝ) ≤ ((win n).card:ℝ) := by rw [win_card]; exact_mod_cast (show n ≤ 2*n+1 by omega)
  have hi := hn'.trans_le (mul_le_mul_of_nonneg_right hs h.le)
  by_contra! hnot
  have hp := mul_le_mul_of_nonneg_left hnot.le (Nat.cast_nonneg (α:=ℝ) (win n).card)
  have hb := witness_prob R k n
  unfold q at hi
  linarith

theorem ae_no_encounter : ∀ᵐ x ∂law, ∀ c, ¬Encounter x c := by
  have h : ∀ᵐ x ∂law, ∀ c (R : ℕ), ¬Witness x R c := by
    refine ae_all_iff.mpr (fun c => ae_all_iff.mpr (fun R => ?_))
    filter_upwards [ae_preserved (law_shift c) (ae_no_witness R)] with x hx
    simpa only [witness_shift,zero_add] using hx
  filter_upwards [ae_good,h] with x hx hx' c hc
  obtain ⟨d,R,hd⟩ := hc.chief (hx true)
  exact hx' d R hd

theorem ae_unique_gaps : ∀ᵐ x ∂law, UniqueGaps x := by
  have h : ∀ᵐ x ∂law, ∀ t w, Rewire (x true) w →
      (Two (setRow x true w) t ↔ Two x t) := by
    apply ae_all_iff.mpr; intro t
    have he : EvenInvariant (fun x => Two x t) := fun _ h _ => two_shift h
    exact he.rewire (test_two t) true
  filter_upwards [ae_rewire ae_good true,ae_rewire ae_no_encounter true,h] with x hg he hu
  apply unique_of_stable _ he (fun w hw t => (hu t w hw).mpr)
  intro w hw
  simpa only [setRow_apply] using hg w hw true

theorem ae_unique : ∀ᵐ x ∂law, UniquePath x := ae_unique_gaps.mono (fun _ => UniqueGaps.path)

end
end Noodle

