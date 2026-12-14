import Noodle.ForestRecursive
import Noodle.ForestVariance

/-! Move the later children to a new parent one site after a chosen
child opening. The initial deterministic step is implemented by
restricting the leaf weights. This retains at least a third of the mass.
-/
namespace Noodle.Forest
open Finset
noncomputable section

def Choice (e : Edge) (z : ℤ) : Prop :=
  (e.c = e.a+1 ∧ z = e.c) ∨ ∃ m, Chord e.w (e.a+1) m ∧
    Dyck e.w (m+1) e.c ∧ e.a+1 < z ∧ z ≤ m ∧ e.w z = false

open scoped Classical in
def choices (I : Finset ℤ) (e : Edge) : Finset ℤ := I.filter (Choice e)

open scoped Classical in
def chosen (C : Finset Row) (I : Finset ℤ) : Finset Mark :=
  (marks C I).filter fun m => Choice m.1 m.2

def output (m : Mark) : Root := ⟨exch m.1.w m.1.a m.2,m.1.a+1,m.1.j⟩

def waiting (e : Edge) := later e.parent.sites e.a

variable {C : Finset Row} {I : Finset ℤ} {L R : ℤ} {n : ℕ} {e : Edge} {z x : ℤ}

theorem mem_choices : z ∈ choices I e ↔ z ∈ I ∧ Choice e z := by
  classical
  rw [choices,mem_filter]

theorem mem_chosen : (e,z) ∈ chosen C I ↔ Linked C I e ∧ z ∈ choices I e := by
  classical
  rw [chosen,mem_filter,mem_marks,mem_choices,and_assoc]

theorem sum_chosen (C : Finset Row) (I : Finset ℤ) (f : Mark → ℝ) :
    ∑ m ∈ chosen C I, f m =
      ∑ e ∈ edges C I, ∑ z ∈ choices I e, f (e,z) := by
  classical
  simp only [chosen,marks,choices,sum_filter,sum_product]

theorem choice_mass (he : Linked C (Icc L R) e) :
    1/3 ≤ ∑ z ∈ choices (Icc L R) e, weight (mesh L R) e z := by
  classical
  have hn := mesh_pos L R
  have hc : Chord e.w e.a e.c := he.child.ch
  rcases hc.2.2.1.eq_or_lt with h|h
  · have hm : e.c ∈ choices (Icc L R) e :=
      mem_choices.mpr ⟨he.child.hi,Or.inl ⟨h.symm,rfl⟩⟩
    have hw : weight (mesh L R) e e.c = 1 := by rw [weight,h,X_empty hn]
    apply le_trans _ (single_le_sum (f := weight (mesh L R) e)
      (fun z _ => weight_nonneg hn e z) hm)
    rw [hw]
    norm_num
  obtain ⟨m,hm,hch,hd⟩ := hc.2.2.first h
  have hl : L ≤ e.a := (mem_Icc.mp he.child.lo).1
  have hr : e.c ≤ R := (mem_Icc.mp he.child.hi).2
  have hs := sum_X (a := L) (b := R) hch.2.2 (by omega) (by omega)
  rw [choices,sum_filter]
  calc
    _ ≤ 1/3 * ∑ z ∈ Icc L R, X (mesh L R) e.w (e.a+1+1) m z := by linarith
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      by_cases hw : X (mesh L R) e.w (e.a+1+1) m z = 0
      · rw [hw,mul_zero]
        split
        · exact weight_nonneg hn _ _
        · exact le_rfl
      obtain ⟨hlz,hzm,hz⟩ := X_support hn hch.2.2 hw
      have hwz : e.w z = false := hz.elim (fun h => h ▸ hch.2.1) id
      have hgood : Choice e z := Or.inr ⟨m,hch,hd,by omega,hzm,hwz⟩
      rw [if_pos hgood]
      exact X_first hn hch hd hzm

theorem Choice.bounds (hg : Choice e z) (he : Linked C I e) :
    e.a < z ∧ z ≤ e.c ∧ e.w z = false := by
  rcases hg with ⟨_,rfl⟩|⟨m,_,hd,hl,hr,hz⟩
  · have hc : Chord e.w e.a e.c := he.child.ch
    exact ⟨hc.lt,le_rfl,hc.2.1⟩
  · have := hd.1
    exact ⟨by omega,by omega,hz⟩

theorem Linked.waiting_info (he : Linked C I e) (hx : x ∈ waiting e) :
    e.c < x ∧ x < e.j ∧ e.w x = true ∧ Dyck e.w (e.c+1) x := by
  have hc : Chord e.w e.a e.c := he.child.ch
  obtain ⟨hh,hax⟩ := mem_filter.mp hx
  obtain ⟨_,hxj,hx',hpre⟩ := mem_kids.mp hh
  have hax' := hpre.drop_left he.before hax.le
  have hcx : e.c < x := by
    by_contra hn
    exact hc.no_prefix hax (not_lt.mp hn) hax'
  exact ⟨hcx,hxj,hx',hax'.drop_left hc.dyck (by omega)⟩

/-- The selected opening at a is replaced by a closing. The following
position becomes a new parent with its first part ending at c. -/
theorem choice_prefix (hn : 0 < n) (he : Linked C I e) (hg : Choice e z) :
    exch e.w e.a z (e.a+1) = true ∧
    Dyck (exch e.w e.a z) (e.a+1+1) (e.c+1) ∧
    weight n e z ≤ (if z = e.a+1 then 1 else 0) +
      4 * Y n (exch e.w e.a z) (e.a+1+1) e.j z := by
  have hc : Chord e.w e.a e.c := he.child.ch
  rcases hg with ⟨hc',rfl⟩|⟨m,hch,hd,haz,hzm,hz⟩
  · constructor
    · rw [← hc',exch_right]
      exact hc.1
    constructor
    · rw [hc']
      exact Dyck.refl ..
    · have hweight : weight n e e.c = 1 := by rw [weight,← hc',X_empty hn]
      rw [hweight,if_pos hc']
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Y_nonneg hn _ _ _ _))
  have h1 : e.a < e.a+1+1 := by omega
  have h2 : e.a+1+1 ≤ z := by omega
  have hs := shuffle hn hc.1 h1 hch.2.2 hch.2.1 hd hc.2.1 he.after h2 hzm hz
  have hs' := shuffle hn hc.1 h1 hch.2.2 hch.2.1 hd hc.2.1 (Dyck.refl ..) h2 hzm hz
  refine ⟨(exch_of_ne _ (by omega : e.a+1 ≠ e.a) haz.ne).trans hch.1, hs'.1, ?_⟩
  rw [if_neg haz.ne',zero_add]
  have hx := X_descend hn (a := e.a) (Dyck.refl ..) hch hd haz hzm
  refine hx.trans (le_trans ?_ hs.2)
  exact mul_le_of_le_one_left (X_nonneg hn _ _ _ _)
    (mul_le_one₀ (pow_le_one₀ p_nonneg p_le_one) p_nonneg p_le_one)


structure Moved (C : Finset Row) (I : Finset ℤ) (e : Edge) (z : ℤ) : Prop where
  previous : Chord (exch e.w e.a z) e.h e.a
  current : Valid C I (output (e,z))
  kept : waiting e ⊆ (output (e,z)).sites

theorem moved (hC : ClosedCube C (Icc L R)) (he : Linked C (Icc L R) e)
    (hz : z ∈ choices (Icc L R) e) : Moved C (Icc L R) e z := by
  obtain ⟨iz,hg⟩ := mem_choices.mp hz
  obtain ⟨haz,hzc,hwz⟩ := hg.bounds he
  obtain ⟨hstart,hpre,_⟩ := choice_prefix (mesh_pos L R) he hg
  have hp : Chord e.w e.h e.j := he.parent.ch
  have h0 := he.before.1
  have h1 := he.after.1
  let v := exch e.w e.a z
  have heq : ∀ i, i < e.a ∨ e.c < i → e.w i = v i := by
    intro i hi
    exact (exch_of_ne _ (by omega : i ≠ e.a) (by omega : i ≠ z)).symm
  have hprev : Chord v e.h e.a :=
    ⟨(heq e.h (Or.inl (by omega))).symm.trans hp.1,(exch_left ..).trans hwz,
      he.before.eqOn fun i _ hi => heq i (Or.inl hi)⟩
  have hafter : Dyck v (e.c+1) e.j :=
    he.after.eqOn fun i hi _ => heq i (Or.inr (by omega))
  have hcur : Chord v (e.a+1) e.j :=
    ⟨hstart,(heq e.j (Or.inr (by omega))).symm.trans hp.2.1,hpre.append hafter⟩
  have ia : e.a+1 ∈ Icc L R := between (i := e.a) (j := e.c)
    he.child.lo he.child.hi (by omega) (by omega)
  refine ⟨hprev,⟨hC.exch_mem he.parent.row he.child.lo iz,ia,he.parent.hi,hcur⟩,?_⟩
  intro x hx
  obtain ⟨hcx,hxj,hx',hd⟩ := he.waiting_info hx
  change x ∈ kids v (e.a+1) e.j
  exact mem_kids.mpr ⟨by omega,hxj,(heq x (Or.inr hcx)).symm.trans hx',
    hpre.append (hd.eqOn fun i hi _ => heq i (Or.inr (by omega)))⟩

def outMap (m : Mark) : Root × ℤ := (output m,m.2)

theorem outMap_inj (hC : ClosedCube C (Icc L R)) {x y : Mark}
    (hx : x ∈ chosen C (Icc L R)) (hy : y ∈ chosen C (Icc L R))
    (heq : outMap x = outMap y) : x = y := by
  rcases x with ⟨⟨w,h,j,a,c⟩,z⟩
  rcases y with ⟨⟨v,h',j',a',c'⟩,z'⟩
  simp only [outMap,output,Prod.mk.injEq,Root.mk.injEq,add_left_inj] at heq
  obtain ⟨⟨hv,rfl,rfl⟩,rfl⟩ := heq
  have hw : w = v := by simpa using congrArg (fun r => exch r a z) hv
  subst v
  obtain ⟨he,hz⟩ := mem_chosen.mp hx
  obtain ⟨he',hz'⟩ := mem_chosen.mp hy
  have hh : h = h' := (moved hC he hz).previous.left_unique (moved hC he' hz').previous
  have hc : c = c' := he.child.ch.right_unique he'.child.ch
  rw [hh,hc]

def outWeight (n : ℕ) (o : Root) (z : ℤ) : ℝ :=
  (if z = o.h then 1 else 0) + 4 * Y n o.w (o.h+1) o.j z

theorem outWeight_nonneg (hn : 0 < n) (o : Root) (z : ℤ) : 0 ≤ outWeight n o z :=
  add_nonneg (by split <;> norm_num) (mul_nonneg (by norm_num) (Y_nonneg hn _ _ _ _))

theorem sum_outWeight {o : Root} (ho : Valid C (Icc L R) o) :
    ∑ z ∈ Icc L R, outWeight (mesh L R) o z ≤ 265 := by
  have hl := (mem_Icc.mp ho.lo).1
  have hr := (mem_Icc.mp ho.hi).2
  have h := sum_Y (a := L) ho.ch.2.2 (by omega) hr
  simp only [outWeight,sum_add_distrib,← mul_sum]
  have h1 : (∑ z ∈ Icc L R, if z = o.h then (1:ℝ) else 0) = 1 := by simp [ho.lo]
  linarith only [h,h1]

def finalCost (n : ℕ) (u : Row → ℝ) (m : Mark) :=
  weight n m.1 m.2 * (output m).variance u

theorem final_bound (hC : ClosedCube C (Icc L R)) (u : Row → ℝ) :
    ∑ m ∈ chosen C (Icc L R), finalCost (mesh L R) u m ≤
      265 * sibEnergy C (Icc L R) u := by
  have hn := mesh_pos L R
  let f (x : Root × ℤ) := outWeight (mesh L R) x.1 x.2 * x.1.variance u
  calc
    _ ≤ ∑ x ∈ parents C (Icc L R) ×ˢ Icc L R, f x := by
      refine sum_embedded outMap ?_ ?_ (fun _ hx _ hy => outMap_inj hC hx hy) ?_
      · exact fun _ _ => mul_nonneg (outWeight_nonneg hn _ _) (Root.variance_nonneg _ _)
      · rintro ⟨e,z⟩ hm
        obtain ⟨he,hz⟩ := mem_chosen.mp hm
        exact mem_product.mpr ⟨mem_parents.mpr (moved hC he hz).current,(mem_choices.mp hz).1⟩
      · rintro ⟨e,z⟩ hm
        obtain ⟨he,hz⟩ := mem_chosen.mp hm
        exact mul_le_mul_of_nonneg_right
          (choice_prefix hn he (mem_choices.mp hz).2).2.2 (Root.variance_nonneg _ _)
    _ ≤ _ := by
      rw [sum_product,← sum_variance,mul_sum]
      apply sum_le_sum
      intro o ho
      simp only [f,← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_outWeight (mem_parents.mp ho))
        (Root.variance_nonneg _ _)

end
end Noodle.Forest

