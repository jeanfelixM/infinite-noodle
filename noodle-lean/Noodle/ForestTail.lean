import Noodle.ForestMove

/-! Flipping a later child before the move shortens the original parent
to that site. This gives an injective change of variables to the marked
incidences in the recursive exchange estimate. -/
namespace Noodle.Forest
open Finset
noncomputable section

def change (u : Row → ℝ) (m : Mark) (x : ℤ) :=
  (u (flip m.1.w x) - u (flip (output m).w x))^2

def tailCost (n : ℕ) (u : Row → ℝ) (m : Mark) :=
  weight n m.1 m.2 * (∑ x ∈ waiting m.1, change u m x)

def tailMap (t : Mark × ℤ) : Mark :=
  (⟨flip t.1.1.w t.2,t.1.1.h,t.2,t.1.1.a,t.1.1.c⟩,t.1.2)

def waitingMarks (C : Finset Row) (I : Finset ℤ) : Finset (Mark × ℤ) :=
  (chosen C I ×ˢ I).filter fun t => t.2 ∈ waiting t.1.1

variable {C : Finset Row} {L R : ℤ} {I : Finset ℤ} {e : Edge} {z x : ℤ}

theorem mem_waitingMarks :
    ((e,z),x) ∈ waitingMarks C (Icc L R) ↔
      (e,z) ∈ chosen C (Icc L R) ∧ x ∈ waiting e := by
  rw [waitingMarks,mem_filter,mem_product]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hm,hx⟩
  have he := (mem_chosen.mp hm).1
  exact ⟨⟨hm,he.parent.site_mem (mem_filter.mp hx).1⟩,hx⟩

theorem tailMap_mem (hC : ClosedCube C (Icc L R)) (hm : (e,z) ∈ chosen C (Icc L R))
    (hx : x ∈ waiting e) : tailMap ((e,z),x) ∈ marks C (Icc L R) := by
  obtain ⟨he,hz⟩ := mem_chosen.mp hm
  obtain ⟨hcx,_,_,_⟩ := he.waiting_info hx
  have hsite : x ∈ e.parent.sites := (mem_filter.mp hx).1
  have ho : Valid C (Icc L R) ⟨flip e.w x,e.h,x⟩ :=
    mem_parents.mp ((he.parent.linked hsite).headTarget_mem hC)
  have hc : Chord e.w e.a e.c := he.child.ch
  have ha := hc.lt
  have hh := he.before.1
  have hc' : Chord (flip e.w x) e.a e.c :=
    hc.eqOn fun i _ hi => (flip_of_ne _ (by omega : i ≠ x)).symm
  have hk : e.a ∈ kids (flip e.w x) e.h x :=
    mem_kids.mpr ⟨by omega,by omega,hc'.1,
      he.before.eqOn fun i _ hi => (flip_of_ne _ (by omega : i ≠ x)).symm⟩
  exact mem_marks.mpr ⟨⟨ho,⟨ho.row,he.child.lo,he.child.hi,hc'⟩,hk⟩,
    (mem_choices.mp hz).1⟩

theorem tailMap_inj {s t : Mark × ℤ} (hs : s ∈ waitingMarks C (Icc L R))
    (ht : t ∈ waitingMarks C (Icc L R)) (heq : tailMap s = tailMap t) : s = t := by
  rcases s with ⟨⟨⟨w,h,j,a,c⟩,z⟩,x⟩
  rcases t with ⟨⟨⟨v,h',j',a',c'⟩,z'⟩,x'⟩
  simp only [tailMap,Prod.mk.injEq,Edge.mk.injEq] at heq
  obtain ⟨⟨hv,rfl,rfl,rfl,rfl⟩,rfl⟩ := heq
  have hw : w = v := by simpa using congrArg (fun r => flip r x) hv
  subst v
  have hp := (mem_chosen.mp (mem_waitingMarks.mp hs).1).1.parent.ch
  have hp' := (mem_chosen.mp (mem_waitingMarks.mp ht).1).1.parent.ch
  have hj : j = j' := hp.right_unique hp'
  rw [hj]

theorem tailMap_cost (n : ℕ) (u : Row → ℝ) (hm : (e,z) ∈ chosen C I)
    (hx : x ∈ waiting e) :
    weight n e z * change u (e,z) x = down n u (tailMap ((e,z),x)) := by
  obtain ⟨he,hz⟩ := mem_chosen.mp hm
  obtain ⟨haz,hzc,hwz⟩ := (mem_choices.mp hz).2.bounds he
  have hcx := (he.waiting_info hx).1
  have hc : Chord e.w e.a e.c := he.child.ch
  have hw := X_eqOn (v := flip e.w x) n z hc.2.2
    (fun i _ hi => (flip_of_ne _ (by omega : i ≠ x)).symm)
  have hex : exch (flip e.w x) e.a z = flip (exch e.w e.a z) x := by
    have hne : e.w e.a ≠ e.w z := by simp [hc.1,hwz]
    have hne' : flip e.w x e.a ≠ flip e.w x z := by
      rw [flip_of_ne _ (by omega : e.a ≠ x),flip_of_ne _ (by omega : z ≠ x)]
      exact hne
    rw [exch_of_diff hne',exch_of_diff hne,flip_comm _ x e.a,flip_comm _ x z]
  simp only [change,output,tailMap,weight,down,hw,hex]

theorem sum_tail_cost (C : Finset Row) (L R : ℤ) (n : ℕ) (u : Row → ℝ) :
    ∑ m ∈ chosen C (Icc L R), tailCost n u m =
    ∑ t ∈ waitingMarks C (Icc L R), weight n t.1.1 t.1.2 * change u t.1 t.2 := by
  rw [waitingMarks,sum_filter,sum_product]
  apply sum_congr rfl
  rintro ⟨e,z⟩ hm
  have he := (mem_chosen.mp hm).1
  have hsub : waiting e ⊆ Icc L R :=
    fun _ hx => he.parent.site_mem (mem_filter.mp hx).1
  rw [tailCost,mul_sum]
  change ∑ x ∈ waiting e, weight n e z * change u (e,z) x =
    ∑ x ∈ Icc L R, if x ∈ waiting e then weight n e z * change u (e,z) x else 0
  rw [sum_ite_mem,inter_eq_right.mpr hsub]

theorem tail_bound (hC : ClosedCube C (Icc L R)) (u : Row → ℝ) :
    ∑ m ∈ chosen C (Icc L R), tailCost (mesh L R) u m ≤
      7926 * arcEnergy C (Icc L R) (2/3) u := by
  rw [sum_tail_cost]
  refine le_trans ?_ (down_bound hC u)
  refine sum_embedded tailMap (fun x _ => down_nonneg (mesh_pos L R) _ x)
    ?_ (fun _ hs _ ht => tailMap_inj hs ht) ?_
  · rintro ⟨⟨e,z⟩,x⟩ ht
    obtain ⟨hm,hx⟩ := mem_waitingMarks.mp ht
    exact tailMap_mem hC hm hx
  · rintro ⟨⟨e,z⟩,x⟩ ht
    obtain ⟨hm,hx⟩ := mem_waitingMarks.mp ht
    exact (tailMap_cost _ u hm hx).le


def toll (I : Finset ℤ) (n : ℕ) (u : Row → ℝ) (e : Edge) : ℝ :=
  ∑ z ∈ choices I e, (finalCost n u (e,z) + tailCost n u (e,z))

theorem toll_nonneg (I : Finset ℤ) {n : ℕ} (hn : 0 < n) (u : Row → ℝ) (e : Edge) :
    0 ≤ toll I n u e := by
  apply sum_nonneg
  intro z _
  have hw := weight_nonneg hn e z
  exact add_nonneg (mul_nonneg hw (Root.variance_nonneg _ _))
    (mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _))

theorem sum_toll (hC : ClosedCube C (Icc L R)) (u : Row → ℝ) :
    ∑ e ∈ edges C (Icc L R), toll (Icc L R) (mesh L R) u e ≤
      265 * sibEnergy C (Icc L R) u + 7926 * arcEnergy C (Icc L R) (2/3) u := by
  have he := sum_chosen C (Icc L R) (fun m =>
    finalCost (mesh L R) u m + tailCost (mesh L R) u m)
  unfold toll
  rw [← he,sum_add_distrib]
  exact add_le_add (final_bound hC u) (tail_bound hC u)

def outMean (u : Row → ℝ) (m : Mark) :=
  meanFlip u (output m).w (output m).sites

theorem deviations_waiting (u : Row → ℝ) (hm : Moved C I e z) :
    deviations u e.w (waiting e) (outMean u (e,z)) ≤
      2 * (∑ x ∈ waiting e, change u (e,z) x) + 2 * (output (e,z)).variance u := by
  let c := outMean u (e,z)
  have h := sum_le_sum (s := waiting e) (fun x _ =>
    sq_triangle (u (flip e.w x)) (u (flip (output (e,z)).w x)) c)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (deviations_mono u _ hm.kept c) (by norm_num)) _)

theorem weighted_variance (hC : ClosedCube C (Icc L R)) (u : Row → ℝ)
    (he : Linked C (Icc L R) e) (hz : z ∈ choices (Icc L R) e)
    {k : ℕ} (hk : 2*k ≤ e.parent.sites.card) (ha : e.a ∈ first k e.parent.sites) :
    weight (mesh L R) e z * (e.parent.variance u - 4*headCost k u e.parent) ≤
      10 * (finalCost (mesh L R) u (e,z) + tailCost (mesh L R) u (e,z)) := by
  have h1 := overlapping u e.w hk ha (u (flip e.w e.h)) (outMean u (e,z))
  have h2 := deviations_waiting u (moved hC he hz)
  have h3 : e.parent.variance u - 4*headCost k u e.parent ≤
      10 * ((output (e,z)).variance u + ∑ x ∈ waiting e, change u (e,z) x) := by
    change e.parent.variance u ≤ 4 * headCost k u e.parent +
      5 * deviations u e.w (waiting e) (outMean u (e,z)) at h1
    linarith only [h1,h2]
  apply le_trans (mul_le_mul_of_nonneg_left h3 (weight_nonneg (mesh_pos L R) e z))
  simp only [finalCost,tailCost]
  exact le_of_eq (by ring)

theorem edge_variance (hC : ClosedCube C (Icc L R)) (u : Row → ℝ)
    (he : Linked C (Icc L R) e) {k : ℕ} (hk : 2*k ≤ e.parent.sites.card)
    (ha : e.a ∈ first k e.parent.sites) :
    e.parent.variance u ≤ 4*headCost k u e.parent +
      30 * toll (Icc L R) (mesh L R) u e := by
  by_cases hv : e.parent.variance u ≤ 4*headCost k u e.parent
  · exact hv.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (toll_nonneg _ (mesh_pos L R) _ _)))
  have hb := mul_le_mul_of_nonneg_right (choice_mass he)
    (sub_nonneg.mpr (le_of_not_ge hv))
  have hs := sum_le_sum fun _ hz => weighted_variance hC u he hz hk ha
  rw [← sum_mul,← mul_sum] at hs
  unfold toll
  linarith only [hs,hb]

end
end Noodle.Forest

