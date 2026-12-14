import Noodle.ForestLedger

/-! Recursive exchange cost.

Starting at a child opening, a marked closing is either the child's
own closing, or belongs to one of its children. In the latter case the
first part of the change is a smaller change of the same kind. Its
coefficient is strictly less than one even after the squared triangle
inequality, so it can be absorbed in a finite sum. The second part is
an actual chord exchange in the intermediate word.
-/
namespace Noodle.Forest
open Finset
noncomputable section

def weight (n : ℕ) (e : Edge) (z : ℤ) := X n e.w (e.a+1) e.c z

def down (n : ℕ) (u : Row → ℝ) (m : Mark) : ℝ :=
  weight n m.1 m.2 * (u m.1.w - u (exch m.1.w m.1.a m.2))^2

def across (n : ℕ) (u : Row → ℝ) (m : Mark) : ℝ :=
  m.1.child.cost u * Y n m.1.w (m.1.c+1) m.1.j m.2

def Active (n : ℕ) (m : Mark) := m.2 ≠ m.1.c ∧ weight n m.1 m.2 ≠ 0

variable {C : Finset Row} {I : Finset ℤ} {L R : ℤ} {n : ℕ} {u : Row → ℝ}

theorem weight_nonneg (hn : 0 < n) (e : Edge) (z : ℤ) : 0 ≤ weight n e z :=
  X_nonneg hn _ _ _ _

theorem down_nonneg (hn : 0 < n) (u : Row → ℝ) (m : Mark) : 0 ≤ down n u m :=
  mul_nonneg (weight_nonneg hn _ _) (sq_nonneg _)

theorem across_nonneg (hn : 0 < n) (u : Row → ℝ) (m : Mark) : 0 ≤ across n u m :=
  mul_nonneg (Root.cost_nonneg _ _) (Y_nonneg hn _ _ _ _)

open scoped Classical in
theorem split_down (C : Finset Row) (I : Finset ℤ) (hn : 0 < n) (u : Row → ℝ) :
    ∑ m ∈ marks C I, down n u m ≤ arcEnergy C I (2/3) u +
      ∑ m ∈ (marks C I).filter (Active n), down n u m := by
  let diag (m : Mark) : ℝ := if m.2 = m.1.c then m.1.child.cost u else 0
  have hd : ∑ m ∈ marks C I, diag m ≤ arcEnergy C I (2/3) u := by
    refine le_trans ?_ (sum_child_cost C I u)
    rw [marks, sum_product]
    apply sum_le_sum
    intro e he
    have hc : e.c ∈ I := (mem_edges.mp he).child.hi
    simp [diag,hc]
  apply le_trans _ (add_le_add_left hd _)
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨e,z⟩ hm
  obtain ⟨he,_⟩ := mem_marks.mp hm
  by_cases hz : z = e.c
  · subst z
    have hc : Chord e.w e.a e.c := he.child.ch
    simp only [diag,Active,ne_eq,not_true_eq_false,false_and,if_false,if_true,add_zero]
    exact mul_le_mul_of_nonneg_right (X_self hn hc) (sq_nonneg _)
  by_cases hw : weight n e z = 0
  · simp [down,diag,hz,hw]
  · simp [diag,Active,hz,hw]

theorem sum_across (C : Finset Row) (L R : ℤ) (u : Row → ℝ) :
    ∑ m ∈ marks C (Icc L R), across (mesh L R) u m ≤
      66 * arcEnergy C (Icc L R) (2/3) u := by
  rw [marks, sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_child_cost C (Icc L R) u) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have hv := mem_edges.mp he
  have hl : L ≤ e.c := (mem_Icc.mp hv.child.hi).1
  have hr : e.j ≤ R := (mem_Icc.mp hv.parent.hi).2
  simp only [across, ← mul_sum]
  rw [mul_comm (66:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_Y hv.after (by omega) hr) (Root.cost_nonneg u _)

private theorem split_square (x y z : ℝ) :
    (x-z)^2 ≤ 5/4*(x-y)^2 + 5*(y-z)^2 := by
  linarith only [sq_nonneg (x-y-4*(y-z))]

private theorem weighted_square {v g d q : ℝ}
    (hv : 0 ≤ v) (hg : 0 ≤ g) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hvg : v ≤ d * p * g) (hgq : g ≤ 4*q) (x y z : ℝ) :
    v * (x-z)^2 ≤ 5/6 * (g * (x-y)^2) + 20 * (d * (y-z)^2 * q) := by
  have h1 : v ≤ p * g :=
    hvg.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p_nonneg hd1) hg)
  have h2 : v ≤ d * (4*q) := by
    rw [mul_assoc] at hvg
    exact hvg.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hg p_le_one).trans hgq) hd)
  have h3 := mul_le_mul_of_nonneg_left (split_square x y z) hv
  unfold p at h1
  linarith only [h3,mul_le_mul_of_nonneg_right h1 (sq_nonneg (x-y)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (y-z))]

theorem exch_step {w : Row} {a b z : ℤ} (ha : w a = true) (hb : w b = true)
    (hz : w z = false) (hab : a < b) : exch (exch w b z) a b = exch w a z := by
  have haz : a ≠ z := by intro h; rw [h,hz] at ha; contradiction
  have hbz : b ≠ z := by intro h; rw [h,hz] at hb; contradiction
  have h1 : w b ≠ w z := by simp [hb,hz]
  have h2 : w a ≠ w z := by simp [ha,hz]
  have h3 : exch w b z a ≠ exch w b z b := by
    rw [exch_of_ne _ hab.ne haz,exch_left]
    exact h2
  rw [exch_of_diff h3, exch_of_diff h1, exch_of_diff h2, flip_comm _ b z,
    flip_comm _ a b, flip_flip, flip_comm]


/-- The two intermediate targets retain different parts of the source.
The first remembers its immediate parent. The second remembers enough
to reverse the two sign changes. -/
def Enters (m y : Mark) : Prop := m.1.child = y.1.parent ∧ m.2 = y.2

def Shortens (m y : Mark) : Prop :=
  m.1.parent = ⟨exch y.1.w y.1.c y.2,y.1.h,y.1.j⟩ ∧ m.1.a = y.1.a ∧ m.2 = y.2

theorem enters_unique {x x' y : Mark} (hx : x ∈ marks C I) (hx' : x' ∈ marks C I)
    (hy : Enters x y) (hy' : Enters x' y) : x = x' :=
  Prod.ext ((mem_marks.mp hx).1.child_inj (mem_marks.mp hx').1
    (hy.1.trans hy'.1.symm)) (hy.2.trans hy'.2.symm)

theorem shortens_unique {x x' y : Mark} (hx : x ∈ marks C I) (hx' : x' ∈ marks C I)
    (hy : Shortens x y) (hy' : Shortens x' y) : x = x' := by
  apply Prod.ext _ (hy.2.2.trans hy'.2.2.symm)
  calc
    x.1 = x.1.parent.edge x.1.a := (mem_marks.mp hx).1.edge_eq.symm
    _ = x'.1.parent.edge x'.1.a := by rw [hy.1,hy'.1,hy.2.1,hy'.2.1]
    _ = x'.1 := (mem_marks.mp hx').1.edge_eq

variable {e : Edge} {b d z : ℤ}

private theorem shorten (hC : ClosedCube C I) (hn : 0 < n) (he : Linked C I e)
    (ib : b ∈ I) (iz : z ∈ I)
    (hpre : Dyck e.w (e.a+1) b) (hbd : Chord e.w b d) (hsuf : Dyck e.w (d+1) e.c)
    (hbz : b < z) (hzd : z ≤ d) (hz : e.w z = false) :
    Linked C I ⟨exch e.w b z,e.h,e.j,e.a,b⟩ ∧
    nKids (exch e.w b z) e.a b = nKids e.w e.a b ∧
    X n e.w (b+1) d z ≤ 4 * Y n (exch e.w b z) (b+1) e.j z := by
  have hc : Chord e.w e.a e.c := he.child.ch
  have hp : Chord e.w e.h e.j := he.parent.ch
  have h0 := he.before.1
  have h1 := hpre.1
  have h2 := hsuf.1
  have h3 := he.after.1
  let v := exch e.w b z
  obtain ⟨hrest,hq⟩ := shuffle hn hbd.1 (by omega : b < b+1) hbd.2.2 hbd.2.1
    hsuf hc.2.1 he.after (by omega) hzd hz
  have hv : v ∈ C := hC.exch_mem he.parent.row ib iz
  have heq : ∀ i, i < b → e.w i = v i :=
    fun i hi => (exch_of_ne e.w hi.ne (hi.trans hbz).ne).symm
  have ha : v e.a = true := (heq e.a (by omega)).symm.trans hc.1
  have hbefore : Dyck v (e.h+1) e.a :=
    he.before.eqOn fun i _ hi => heq i (by omega)
  have hc' : Chord v e.a b :=
    ⟨ha,(exch_left e.w b z).trans hz,hpre.eqOn (fun i _ hi => heq i hi)⟩
  have hp' : Chord v e.h e.j :=
    ⟨(heq e.h (by omega)).symm.trans hp.1,
      (exch_of_ne _ (by omega : e.j ≠ b) (by omega : e.j ≠ z)).trans hp.2.1,
      (hbefore.append hc'.dyck).append hrest⟩
  have hkid : e.a ∈ kids v e.h e.j :=
    mem_kids.mpr ⟨by omega,by omega,ha,hbefore⟩
  refine ⟨⟨⟨hv,he.parent.lo,he.parent.hi,hp'⟩,⟨hv,he.child.lo,ib,hc'⟩,hkid⟩,?_,hq⟩
  rw [nKids_eq,nKids_eq,nRoots,nRoots]
  exact congrArg Finset.card (roots_eqOn (fun i _ hi => (heq i hi).symm))

private theorem recursive_pair (hC : ClosedCube C (Icc L R)) (hn : 0 < n) (u : Row → ℝ)
    (he : Linked C (Icc L R) e) (iz : z ∈ Icc L R) (hactive : Active n (e,z)) :
    ∃ y ∈ marks C (Icc L R), ∃ q ∈ marks C (Icc L R), Enters (e,z) y ∧
      Shortens (e,z) q ∧ down n u (e,z) ≤ 5/6 * down n u y + 20 * across n u q := by
  have hc : Chord e.w e.a e.c := he.child.ch
  have hne : z ≠ e.c := hactive.1
  obtain ⟨hl,hr,hw⟩ := X_support hn hc.2.2 hactive.2
  have hz := hw.resolve_left hne
  obtain ⟨b,d,hpre,hbd,hsuf,hbz,hzd⟩ := covering_tree hc.2.2 hl (lt_of_le_of_ne hr hne) hz
  have h1 := hpre.1
  have h2 := hsuf.1
  have ib : b ∈ Icc L R := between (i := e.a) (j := e.c) he.child.lo he.child.hi (by omega) (by omega)
  have id' : d ∈ Icc L R := between (i := e.a) (j := e.c) he.child.lo he.child.hi (by omega) (by omega)
  have hy : Linked C (Icc L R) ⟨e.w,e.a,e.c,b,d⟩ :=
    ⟨he.child,⟨he.parent.row,ib,id',hbd⟩,mem_kids.mpr ⟨show e.a < b by omega,show b < e.c by omega,hbd.1,hpre⟩⟩
  obtain ⟨hq,hdeg,hwq⟩ := shorten hC hn he ib iz hpre hbd hsuf hbz hzd hz
  refine ⟨(⟨e.w,e.a,e.c,b,d⟩,z),mem_marks.mpr ⟨hy,iz⟩,
    (⟨exch e.w b z,e.h,e.j,e.a,b⟩,z),mem_marks.mpr ⟨hq,iz⟩,
    ⟨rfl,rfl⟩,⟨?_,rfl,rfl⟩,?_⟩
  · change e.parent = ⟨exch (exch e.w b z) b z,e.h,e.j⟩
    rw [exch_exch]
    rfl
  · simp only [down,weight,across,Root.cost,Edge.child,hdeg,
      exch_step hc.1 hbd.1 hz (by omega)]
    exact weighted_square (X_nonneg hn _ _ _ _) (X_nonneg hn _ _ _ _)
      (pow_nonneg p_nonneg _) (pow_le_one₀ p_nonneg p_le_one)
      (X_descend hn hpre hbd hsuf hbz hzd) hwq _ _ _


open scoped Classical in
theorem active_bound (hC : ClosedCube C (Icc L R)) (hn : 0 < n) (u : Row → ℝ) :
    ∑ m ∈ (marks C (Icc L R)).filter (Active n), down n u m ≤
      5/6 * (∑ m ∈ marks C (Icc L R), down n u m) +
      20 * (∑ m ∈ marks C (Icc L R), across n u m) := by
  rw [mul_sum, mul_sum]
  apply sum_paired Enters Shortens
  · exact fun m _ => mul_nonneg (by norm_num) (down_nonneg hn u m)
  · exact fun m _ => mul_nonneg (by norm_num) (across_nonneg hn u m)
  · intro x hx x' hx' y
    exact enters_unique (mem_filter.mp hx).1 (mem_filter.mp hx').1
  · intro x hx x' hx' y
    exact shortens_unique (mem_filter.mp hx).1 (mem_filter.mp hx').1
  · rintro ⟨f,s⟩ hx
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    obtain ⟨hf,hs⟩ := mem_marks.mp hm
    exact recursive_pair hC hn u hf hs ha

theorem down_bound (hC : ClosedCube C (Icc L R)) (u : Row → ℝ) :
    ∑ m ∈ marks C (Icc L R), down (mesh L R) u m ≤
      7926 * arcEnergy C (Icc L R) (2/3) u := by
  have hn := mesh_pos L R
  linarith only [split_down C (Icc L R) hn u,active_bound hC hn u,sum_across C L R u]

end
end Noodle.Forest

