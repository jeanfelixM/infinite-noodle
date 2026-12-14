import Noodle.ForestLedger

/-! Variance around an arbitrary center, with an overlap of two equal
blocks. The first block can use the second block to change centers. -/
namespace Noodle.Forest
open Finset
noncomputable section

def indexOf (S : Finset ℤ) (x : ℤ) := (S.filter (· < x)).card
def first (k : ℕ) (S : Finset ℤ) := S.filter fun x => indexOf S x < k
def later (S : Finset ℤ) (a : ℤ) := S.filter fun x => a < x

variable {S : Finset ℤ} {k : ℕ} {a x y : ℤ}

theorem index_lt (hx : x ∈ S) (hxy : x < y) : indexOf S x < indexOf S y := by
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h1,h2.trans hxy⟩
  · intro h
    exact (lt_irrefl x) (mem_filter.mp (h (mem_filter.mpr ⟨hx,hxy⟩))).2

theorem index_lt_card (hx : x ∈ S) : indexOf S x < S.card := by
  apply card_lt_card
  exact ssubset_def.mpr ⟨filter_subset ..,fun h => (lt_irrefl x) (mem_filter.mp (h hx)).2⟩

theorem index_inj (S : Finset ℤ) : Set.InjOn (indexOf S) (↑S : Set ℤ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((index_lt hi h).ne he).elim
  · exact h
  · exact ((index_lt hj h).ne he.symm).elim

theorem first_card (hk : k ≤ S.card) : (first k S).card = k := by
  have hall : S.image (indexOf S) = range S.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ hx => mem_range.mpr (index_lt_card hx))
    · rw [card_range, card_image_of_injOn (index_inj S)]
  have he : (first k S).image (indexOf S) = range k := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr (fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
    intro i hi
    have hh : i ∈ S.image (indexOf S) := by
      rw [hall]
      exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hk)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mem_range.mp hi⟩,rfl⟩
  have hf : Set.InjOn (indexOf S) (↑(first k S) : Set ℤ) :=
    fun _ hi _ hj => index_inj S (mem_filter.mp hi).1 (mem_filter.mp hj).1
  rw [← card_image_of_injOn hf,he,card_range]

theorem first_all (hk : S.card ≤ k) : first k S = S := by
  apply Subset.antisymm (filter_subset ..)
  exact fun _ hx => mem_filter.mpr ⟨hx,lt_of_lt_of_le (index_lt_card hx) hk⟩

theorem later_subset (S : Finset ℤ) (a : ℤ) : later S a ⊆ S := filter_subset ..

theorem later_of_first (ha : a ∈ first k S) : S \ first k S ⊆ later S a := by
  obtain ⟨ha',hr⟩ := mem_filter.mp ha
  intro j hj
  obtain ⟨hj',hnot⟩ := mem_sdiff.mp hj
  refine mem_filter.mpr ⟨hj',?_⟩
  rcases lt_trichotomy a j with h|h|h
  · exact h
  · exact (hnot (h ▸ ha)).elim
  · exact (hnot (mem_filter.mpr ⟨hj',(index_lt hj' h).trans hr⟩)).elim

def deviations (u : Row → ℝ) (w : Row) (S : Finset ℤ) (c : ℝ) :=
  ∑ x ∈ S, (u (flip w x) - c)^2

theorem deviations_nonneg (u : Row → ℝ) (w : Row) (S : Finset ℤ) (c : ℝ) :
    0 ≤ deviations u w S c := by
  unfold deviations
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem deviations_mono (u : Row → ℝ) (w : Row) {T : Finset ℤ} (h : S ⊆ T) (c : ℝ) :
    deviations u w S c ≤ deviations u w T c :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem deviations_split (u : Row → ℝ) (w : Row) {T : Finset ℤ} (h : S ⊆ T) (c : ℝ) :
    deviations u w (T \ S) c + deviations u w S c = deviations u w T c := sum_sdiff h

theorem var_center (u : Row → ℝ) (w : Row) (S : Finset ℤ) (c : ℝ) :
    varFlip u w S ≤ deviations u w S c := by
  let m := meanFlip u w S
  have hm : ∑ x ∈ S, (u (flip w x)-m) = 0 := by
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr h
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hn).symm
  have h := sum_le_sum (s := S) (fun x _ =>
    show (u (flip w x)-m)^2 + 2*(m-c)*(u (flip w x)-m) ≤ (u (flip w x)-c)^2 from
      by linarith only [sq_nonneg (m-c)])
  rw [sum_add_distrib,← mul_sum,hm,mul_zero,add_zero] at h
  exact h

theorem sq_triangle (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  linarith only [sq_nonneg (x-2*y+z)]

theorem deviations_change (u : Row → ℝ) (w : Row) (S : Finset ℤ) (a b : ℝ) :
    deviations u w S b ≤ 2*deviations u w S a + 2*S.card*(a-b)^2 := by
  have h := sum_le_sum (s := S) (fun x _ => sq_triangle (u (flip w x)) a b)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  unfold deviations
  linarith only [h]

theorem center_cost (u : Row → ℝ) (w : Row) (S : Finset ℤ) (a b : ℝ) :
    S.card*(a-b)^2 ≤ 2*deviations u w S a + 2*deviations u w S b := by
  have h := sum_le_sum (s := S) (fun x _ => sq_triangle a (u (flip w x)) b)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    show ∀ y, (a-y)^2 = (y-a)^2 from fun y => by ring] at h
  simpa only [deviations, show (b-a)^2 = (a-b)^2 by ring] using h


/-- The two equal-size blocks are the first k positions and the next k.
All positions after a selected index in the first block may use the
new center. -/
theorem overlapping (u : Row → ℝ) (w : Row) (hk : 2*k ≤ S.card)
    (ha : a ∈ first k S) (y c : ℝ) :
    varFlip u w S ≤ 4 * deviations u w (first (2*k) S) y +
      5 * deviations u w (later S a) c := by
  let E := first k S
  let H := first (2*k) S
  let D := H \ E
  have he : E ⊆ S := filter_subset ..
  have hh : H ⊆ S := filter_subset ..
  have heh : E ⊆ H := by
    intro x hx
    obtain ⟨hx',hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx',by omega⟩
  have hD : D ⊆ later S a := by
    intro x hx
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    exact later_of_first ha (mem_sdiff.mpr ⟨hh hx',hx''⟩)
  have hec : E.card = k := first_card (by omega)
  have hdc : D.card = k := by
    rw [show D = H \ E by rfl,card_sdiff_of_subset heh,hec,show H.card = 2*k from first_card hk]
    omega
  have h1 := deviations_change u w E y c
  have h2 := center_cost u w D y c
  rw [hec] at h1
  rw [hdc] at h2
  have h3 := deviations_split u w heh y
  have h4 := deviations_split u w he c
  have h5 := deviations_mono u w hD c
  have h6 := deviations_mono u w (later_of_first ha) c
  change _ ≤ 4 * deviations u w H y + _
  change deviations u w D y + _ = _ at h3
  change deviations u w (S \ E) c ≤ _ at h6
  linarith only [h1,h2,h3,h4,h5,h6,var_center u w S c,deviations_nonneg u w E y]

def headCost (k : ℕ) (u : Row → ℝ) (o : Root) : ℝ :=
  deviations u o.w (first (2*k) o.sites) (u (flip o.w o.h))

theorem headCost_nonneg (k : ℕ) (u : Row → ℝ) (o : Root) : 0 ≤ headCost k u o :=
  deviations_nonneg _ _ _ _

theorem small_variance {o : Root} (hk : o.sites.card ≤ 2*k) (u : Row → ℝ) :
    o.variance u ≤ headCost k u o := by
  rw [headCost,first_all hk]
  exact var_center .. 

theorem index_kid {w : Row} {h j i : ℤ} (hi : i ∈ kids w h j) :
    indexOf (kids w h j) i = nKids w h i := by
  have hij := (mem_kids.mp hi).2.1
  have he : (kids w h j).filter (· < i) = kids w h i := by
    ext x
    rw [mem_filter, mem_kids, mem_kids]
    exact ⟨fun hh => ⟨hh.1.1,hh.2,hh.1.2.2⟩,fun hh =>
      ⟨⟨hh.1,hh.2.1.trans hij,hh.2.2⟩,hh.2.1⟩⟩
  rw [indexOf,he,nKids]

def headTarget (e : Edge) : Root := ⟨flip e.w e.a,e.h,e.a⟩

theorem Linked.headTarget_mem {C : Finset Row} {I : Finset ℤ} {e : Edge}
    (he : Linked C I e) (hC : ClosedCube C I) : headTarget e ∈ parents C I := by
  have hp : Chord e.w e.h e.j := he.parent.ch
  have hc : Chord e.w e.a e.c := he.child.ch
  have hha := (mem_kids.mp he.kid).1
  apply mem_parents.mpr
  refine ⟨hC _ he.parent.row _ he.child.lo,he.parent.lo,he.child.lo,?_⟩
  change Chord (flip e.w e.a) e.h e.a
  exact ⟨by simp [hha.ne,hp.1],by simp [hc.1],
    he.before.eqOn fun _ _ hi => (flip_of_ne _ hi.ne).symm⟩

theorem headTarget_inj {C : Finset Row} {I : Finset ℤ} {e f : Edge}
    (he : Linked C I e) (hf : Linked C I f) (ht : headTarget e = headTarget f) :
    e = f := by
  rcases e with ⟨w,h,j,a,c⟩
  rcases f with ⟨v,h',j',a',c'⟩
  simp only [headTarget,Root.mk.injEq] at ht
  obtain ⟨hh,rfl,rfl⟩ := ht
  have hw : w = v := by simpa using congrArg (fun r => flip r a) hh
  subst v
  have hj : j = j' := he.parent.ch.right_unique hf.parent.ch
  have hc : c = c' := he.child.ch.right_unique hf.child.ch
  rw [hj,hc]

private theorem headPoint {C : Finset Row} {I : Finset ℤ} {e : Edge}
    (he : Linked C I e) (u : Row → ℝ) (k : ℕ) :
    p^(2*k) * (if indexOf e.parent.sites e.a < 2*k then
      (u (flip e.w e.a)-u (flip e.w e.h))^2 else 0) ≤ (headTarget e).cost u := by
  have hp : Chord e.w e.h e.j := he.parent.ch
  have hc : Chord e.w e.a e.c := he.child.ch
  have hha := (mem_kids.mp he.kid).1
  have ex : exch (flip e.w e.a) e.h e.a = flip e.w e.h := by
    have hne : flip e.w e.a e.h ≠ flip e.w e.a e.a := by simp [hha.ne,hp.1,hc.1]
    rw [exch_of_diff hne,flip_comm _ e.a e.h,flip_flip]
  have hk : nKids (flip e.w e.a) e.h e.a = nKids e.w e.h e.a := by
    rw [nKids_eq,nKids_eq,nRoots,nRoots]
    exact congrArg Finset.card (roots_eqOn (fun i _ hi => flip_of_ne _ hi.ne))
  split
  · next hi =>
      change indexOf (kids e.w e.h e.j) e.a < 2*k at hi
      rw [index_kid he.kid] at hi
      simp only [Root.cost,headTarget,ex,hk]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p_nonneg p_le_one hi.le)
        (sq_nonneg _)
  · rw [mul_zero]
    exact Root.cost_nonneg _ _

theorem head_bound {C : Finset Row} {L R : ℤ} (hC : ClosedCube C (Icc L R))
    (u : Row → ℝ) (k : ℕ) :
    p^(2*k) * (∑ o ∈ parents C (Icc L R), headCost k u o) ≤
      arcEnergy C (Icc L R) (2/3) u := by
  let f (e : Edge) := if indexOf e.parent.sites e.a < 2*k then
      (u (flip e.w e.a)-u (flip e.w e.h))^2 else 0
  have he : ∑ o ∈ parents C (Icc L R), headCost k u o =
      ∑ e ∈ edges C (Icc L R), f e := by
    rw [sum_edges]
    apply sum_congr rfl
    intro o _
    unfold headCost deviations first
    rw [sum_filter]
    rfl
  rw [he,mul_sum,← sum_cost]
  exact sum_embedded headTarget (fun _ _ => Root.cost_nonneg _ _)
    (fun _ h => (mem_edges.mp h).headTarget_mem hC)
    (fun _ h _ h' => headTarget_inj (mem_edges.mp h) (mem_edges.mp h'))
    (fun _ h => headPoint (mem_edges.mp h) u k)

end
end Noodle.Forest

