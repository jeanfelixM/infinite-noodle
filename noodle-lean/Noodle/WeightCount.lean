import Noodle.WeightJoint

/-! A uniform bound on the weighted number of ordinary incidences at a site. -/
namespace Noodle.Weight
open Finset
open scoped Classical
noncomputable section

variable {w : Row} {e g : Proposal} {c : ℤ}

theorem rank_left_unique (he : Active w e) (hg : Active w g) (hs : e.1 = g.1)
    (hd : (red w e).card = (red w g).card) : e = g := by
  apply Prod.ext hs
  have ht := he.2
  rw [hs] at ht
  apply ht.roots_rigid hg.2
  simpa only [red,kids_eq,hs,nRoots] using hd

theorem rank_right_unique (he : Active w e) (hg : Active w g) (hs : e.2 = g.2)
    (hd : (red w e).card = (red w g).card) : e = g := by
  refine Prod.ext ?_ hs
  have ht := he.2
  rw [hs] at ht
  apply add_right_cancel (b:=1)
  apply ht.roots_rigid_left hg.2
  simpa only [red,kids_eq,hs,nRoots] using hd

/-- At fixed rank, at most one proposal for each exchanged endpoint, at most
one valley with a given outer left partner, and at most one proposal for each
possible position of the given root in its interior word. -/
theorem multiplicity (hw : GoodRow w) (c : ℤ) (d : ℕ) {T : Finset Proposal}
    (ht : ∀ e ∈ T, Active w e ∧ c ∈ ordinary w e ∧ (red w e).card = d) :
    T.card ≤ d+4 := by
  let L := T.filter (fun e => c = e.1)
  let R := T.filter (fun e => c = e.2)
  let V := T.filter (fun e => w e.1 = false ∧ c = outerL w e)
  let K := T.filter (fun e => c ∈ red w e)
  have hl : L.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he g hg
    obtain ⟨he,hce⟩ := mem_filter.mp he
    obtain ⟨hg,hcg⟩ := mem_filter.mp hg
    exact rank_left_unique (ht e he).1 (ht g hg).1 (hce.symm.trans hcg)
      ((ht e he).2.2.trans (ht g hg).2.2.symm)
  have hr : R.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he g hg
    obtain ⟨he,hce⟩ := mem_filter.mp he
    obtain ⟨hg,hcg⟩ := mem_filter.mp hg
    exact rank_right_unique (ht e he).1 (ht g hg).1 (hce.symm.trans hcg)
      ((ht e he).2.2.trans (ht g hg).2.2.symm)
  have hv : V.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he g hg
    obtain ⟨he,hve,hce⟩ := mem_filter.mp he
    obtain ⟨hg,hvg,hcg⟩ := mem_filter.mp hg
    have hc := valley_left hw (ht e he).1 hve
    rw [← hce,hcg] at hc
    exact rank_left_unique (ht e he).1 (ht g hg).1
      (hc.right_unique (valley_left hw (ht g hg).1 hvg))
      ((ht e he).2.2.trans (ht g hg).2.2.symm)
  have hk : K.card ≤ d+1 := by
    rw [← card_range (d+1)]
    refine card_le_card_of_injOn (fun e => nRoots w (e.1+1) c) ?_ ?_
    · intro e he
      obtain ⟨hm,hc⟩ := mem_filter.mp he
      obtain ⟨_,hce,_,hd⟩ := mem_kids.mp hc
      have ha := (ht e hm).1
      have hn : nRoots w (e.1+1) e.2 = d := by
        simpa only [red,kids_eq,nRoots] using (ht e hm).2.2
      rw [hd.nRoots_append (ha.2.drop_left hd hce.le)] at hn
      exact mem_range.mpr (show nRoots w (e.1+1) c < d+1 by omega)
    intro e he g hg hd
    obtain ⟨he,hce⟩ := mem_filter.mp he
    obtain ⟨hg,hcg⟩ := mem_filter.mp hg
    have hs := (mem_kids.mp hce).2.2.2.roots_rigid_left (mem_kids.mp hcg).2.2.2 hd
    exact rank_left_unique (ht e he).1 (ht g hg).1 (by omega)
      ((ht e he).2.2.trans (ht g hg).2.2.symm)
  have hsub : T ⊆ L ∪ R ∪ V ∪ K := by
    intro e he
    simp only [L,R,V,K,mem_union,mem_filter,he,true_and]
    rcases mem_ordinary.mp (ht e he).2.1 with h|h|h|h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inr h
    · exact .inl (.inr h)
  have h1 := card_le_card hsub
  have h2 := card_union_le (L ∪ R ∪ V) K
  have h3 := card_union_le (L ∪ R) V
  have h4 := card_union_le L R
  omega

def degree (w : Row) (e : Proposal) : ℝ := (red w e).card + 3

theorem degree_pos (w : Row) (e : Proposal) : 0 < degree w e := by
  unfold degree
  positivity

theorem degree_ge_one (w : Row) (e : Proposal) : 1 ≤ degree w e := by
  unfold degree
  linarith [Nat.cast_nonneg (α:=ℝ) (red w e).card]

/-- A telescoping bound avoids introducing infinite series of ranks. -/
theorem rank_sum (m : ℕ) :
    (∑ d ∈ range m, ((d:ℝ)+4) * (rate d * ((d:ℝ)+3))) ≤ 25 := by
  let v : ℕ → ℝ := fun d => ((d:ℝ)+5)^2 * (2/3)^d
  have step : ∀ d : ℕ, ((d:ℝ)+4) * (rate d * ((d:ℝ)+3)) ≤ v d - v (d+1) := by
    intro d
    have ha : ((d:ℝ)+4) * ((1/3)^4 * ((d:ℝ)+3)) ≤
        ((d:ℝ)+5)^2 - ((d:ℝ)+1+5)^2 * (2/3) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) d,sq_nonneg (d:ℝ)]
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (2/3:ℝ)^d by positivity)
    dsimp only [v,rate]
    rw [Nat.cast_add,Nat.cast_one,pow_succ (2/3:ℝ) d]
    linarith
  calc
    _ ≤ ∑ d ∈ range m, (v d - v (d+1)) := sum_le_sum fun d _ => step d
    _ = v 0 - v m := sum_range_sub' v m
    _ ≤ 25 := by
      have hm : 0 ≤ v m := by unfold v; positivity
      have hz : v 0 = 25 := by norm_num [v]
      linarith

theorem ordinary_charge (hw : GoodRow w) (T : Finset Proposal) (c : ℤ) :
    (∑ e ∈ T with c ∈ ordinary w e, gamma w e * degree w e) ≤ 25 := by
  let S := T.filter (fun e => Active w e ∧ c ∈ ordinary w e)
  let rank := fun e => (red w e).card
  let m := S.sup rank + 1
  have hmem : ∀ e ∈ S, rank e ∈ range m :=
    fun e he => mem_range.mpr (Nat.lt_succ_of_le (le_sup he))
  calc
    _ = ∑ e ∈ S, rate (rank e) * ((rank e:ℝ)+3) := by
      unfold S
      rw [sum_filter,sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : Active w e
      · simp only [he,true_and,gamma_active he,degree,rank]
      · simp [he,gamma_inactive he]
    _ = ∑ d ∈ range m, ∑ _e ∈ S with rank _e = d, rate d * ((d:ℝ)+3) :=
      (sum_fiberwise_of_maps_to' hmem (fun d => rate d * ((d:ℝ)+3))).symm
    _ ≤ ∑ d ∈ range m, ((d:ℝ)+4) * (rate d * ((d:ℝ)+3)) := by
      refine sum_le_sum fun d _ => ?_
      rw [sum_const,nsmul_eq_mul]
      have hcard : (S.filter fun e => rank e = d).card ≤ d+4 := by
        refine multiplicity hw c d ?_
        intro e he
        obtain ⟨hm,hd⟩ := mem_filter.mp he
        obtain ⟨_,ha,hc⟩ := mem_filter.mp hm
        exact ⟨ha,hc,hd⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (rate_pos d).le (by positivity))
    _ ≤ 25 := rank_sum m

theorem ordinary_mass (hw : GoodRow w) (T : Finset Proposal) (c : ℤ) :
    (∑ e ∈ T with c ∈ ordinary w e, gamma w e) ≤ 25 := by
  refine le_trans (sum_le_sum ?_) (ordinary_charge hw T c)
  intro e _
  exact le_mul_of_one_le_right (gamma_nonneg ..) (degree_ge_one ..)

/-- It suffices to color a finite set even when the outside of each row is infinite. -/
def sites (C : Finset Row) (I : Finset ℤ) : Finset ℤ :=
  C.biUnion fun w => (proposals I).biUnion fun e => red w e ∪ black w e

theorem sites_cover {C : Finset Row} {I : Finset ℤ} (hw : w ∈ C) (he : e ∈ proposals I) :
    red w e ∪ black w e ⊆ sites C I :=
  fun _ hc => mem_biUnion.mpr ⟨w,hw,mem_biUnion.mpr ⟨e,he,hc⟩⟩

theorem ordinary_subset (w : Row) (e : Proposal) : ordinary w e ⊆ red w e ∪ black w e := by
  intro c hc
  rcases mem_ordinary.mp hc with rfl|rfl|hr|⟨_,rfl⟩
  · simp [black]
  · simp [black]
  · exact mem_union_left _ hr
  · simp [black]

end
end Noodle.Weight
