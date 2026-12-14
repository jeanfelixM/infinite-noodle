import Noodle.ForestInverse
import Mathlib.Data.Finset.Prod

/-! Finite sums over chords and over parent-child incidences.
The comparisons below use injectivity on the actual source restrictions.
-/
namespace Noodle.Forest
open Finset
noncomputable section

section Comparison
variable {α β γ : Type*} {s : Finset α} {t : Finset β} {r : Finset γ}
  {f : α → ℝ} {g : β → ℝ} {h : γ → ℝ}

theorem sum_embedded (φ : α → β) (hg : ∀ y ∈ t, 0 ≤ g y)
    (hmem : ∀ x ∈ s, φ x ∈ t)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, φ x = φ x' → x = x')
    (hle : ∀ x ∈ s, f x ≤ g (φ x)) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  classical
  have hi : Set.InjOn φ ↑s := fun x hx y hy => hinj x hx y hy
  have hs : s.image φ ⊆ t := image_subset_iff.mpr hmem
  apply (sum_le_sum hle).trans
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => hg y hy)

theorem sum_paired (P : α → β → Prop) (Q : α → γ → Prop)
    (hg : ∀ y ∈ t, 0 ≤ g y) (hh : ∀ z ∈ r, 0 ≤ h z)
    (hp : ∀ x ∈ s, ∀ x' ∈ s, ∀ y, P x y → P x' y → x = x')
    (hq : ∀ x ∈ s, ∀ x' ∈ s, ∀ z, Q x z → Q x' z → x = x')
    (cover : ∀ x ∈ s, ∃ y ∈ t, ∃ z ∈ r, P x y ∧ Q x z ∧ f x ≤ g y + h z) :
    ∑ x ∈ s, f x ≤ (∑ y ∈ t, g y) + ∑ z ∈ r, h z := by
  let Y : ↥s → β := fun x => (cover x.val x.property).choose
  have hy (x : ↥s) : Y x ∈ t ∧ ∃ z ∈ r, P x.val (Y x) ∧ Q x.val z ∧
      f x.val ≤ g (Y x) + h z := (cover x.val x.property).choose_spec
  let Z : ↥s → γ := fun x => (hy x).2.choose
  have hz (x : ↥s) : Z x ∈ r ∧ P x.val (Y x) ∧ Q x.val (Z x) ∧
      f x.val ≤ g (Y x) + h (Z x) := (hy x).2.choose_spec
  rw [← sum_attach s f]
  refine (sum_le_sum (fun x _ => (hz x).2.2.2)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · refine sum_embedded Y hg (fun x _ => (hy x).1) ?_ (fun _ _ => le_rfl)
    intro x _ x' _ he
    apply Subtype.ext
    exact hp x.val x.property x'.val x'.property (Y x) (hz x).2.1
      (by rw [he]; exact (hz x').2.1)
  · refine sum_embedded Z hh (fun x _ => (hz x).1) ?_ (fun _ _ => le_rfl)
    intro x _ x' _ he
    apply Subtype.ext
    exact hq x.val x.property x'.val x'.property (Z x) (hz x).2.2.1
      (by rw [he]; exact (hz x').2.2.1)

end Comparison

structure Root where
  w : Row
  h : ℤ
  j : ℤ

structure Edge where
  w : Row
  h : ℤ
  j : ℤ
  a : ℤ
  c : ℤ

abbrev Mark := Edge × ℤ

def Edge.parent (e : Edge) : Root := ⟨e.w,e.h,e.j⟩
def Edge.child (e : Edge) : Root := ⟨e.w,e.a,e.c⟩
def Root.sites (o : Root) : Finset ℤ := kids o.w o.h o.j
def Root.cost (u : Row → ℝ) (o : Root) : ℝ :=
  p ^ nKids o.w o.h o.j * (u o.w - u (exch o.w o.h o.j))^2
def Root.variance (u : Row → ℝ) (o : Root) : ℝ := varFlip u o.w o.sites

theorem Root.cost_nonneg (u : Row → ℝ) (o : Root) : 0 ≤ o.cost u :=
  mul_nonneg (pow_nonneg p_nonneg _) (sq_nonneg _)

theorem Root.variance_nonneg (u : Row → ℝ) (o : Root) : 0 ≤ o.variance u := by
  unfold Root.variance varFlip
  exact sum_nonneg fun _ _ => sq_nonneg _

private def mkRoot : (Row × ℤ × ℤ) ↪ Root where
  toFun x := ⟨x.1,x.2.1,x.2.2⟩
  inj' := by rintro ⟨w,h,j⟩ ⟨w',h',j'⟩; simp

private def mkEdge : (Root × ℤ × ℤ) ↪ Edge where
  toFun x := ⟨x.1.w,x.1.h,x.1.j,x.2.1,x.2.2⟩
  inj' := by rintro ⟨⟨w,h,j⟩,a,c⟩ ⟨⟨w',h',j'⟩,a',c'⟩; simp [and_assoc]

open scoped Classical in
def parents (C : Finset Row) (I : Finset ℤ) : Finset Root :=
  ((C ×ˢ I ×ˢ I).map mkRoot).filter fun o => Chord o.w o.h o.j

open scoped Classical in
def edges (C : Finset Row) (I : Finset ℤ) : Finset Edge :=
  ((parents C I ×ˢ I ×ˢ I).map mkEdge).filter fun e =>
    e.a ∈ e.parent.sites ∧ Chord e.w e.a e.c

def marks (C : Finset Row) (I : Finset ℤ) : Finset Mark := edges C I ×ˢ I

structure Valid (C : Finset Row) (I : Finset ℤ) (o : Root) : Prop where
  row : o.w ∈ C
  lo : o.h ∈ I
  hi : o.j ∈ I
  ch : Chord o.w o.h o.j

structure Linked (C : Finset Row) (I : Finset ℤ) (e : Edge) : Prop where
  parent : Valid C I e.parent
  child : Valid C I e.child
  kid : e.a ∈ kids e.w e.h e.j

variable {C : Finset Row} {I : Finset ℤ} {o : Root} {e : Edge} {z : ℤ}

theorem mem_parents : o ∈ parents C I ↔ Valid C I o := by
  classical
  rw [parents, mem_filter]
  constructor
  · rintro ⟨hm,hc⟩
    obtain ⟨⟨w,h,j⟩,hs,rfl⟩ := mem_map.mp hm
    simp only [mem_product] at hs
    exact ⟨hs.1,hs.2.1,hs.2.2,hc⟩
  intro hv
  exact ⟨mem_map.mpr ⟨(o.w,o.h,o.j),mem_product.mpr ⟨hv.row,
    mem_product.mpr ⟨hv.lo,hv.hi⟩⟩,rfl⟩,hv.ch⟩

theorem mem_edges : e ∈ edges C I ↔ Linked C I e := by
  classical
  rw [edges, mem_filter]
  constructor
  · rintro ⟨hm,ha,hc⟩
    obtain ⟨⟨o,a,c⟩,hs,rfl⟩ := mem_map.mp hm
    simp only [mem_product, mem_parents] at hs
    exact ⟨hs.1,⟨hs.1.row,hs.2.1,hs.2.2,hc⟩,ha⟩
  intro he
  exact ⟨mem_map.mpr ⟨(e.parent,e.a,e.c),mem_product.mpr ⟨mem_parents.mpr he.parent,
    mem_product.mpr ⟨he.child.lo,he.child.hi⟩⟩,rfl⟩,he.kid,he.child.ch⟩

theorem mem_marks : (e,z) ∈ marks C I ↔ Linked C I e ∧ z ∈ I := by
  rw [marks, mem_product, mem_edges]

theorem sum_cost (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    ∑ o ∈ parents C I, o.cost u = arcEnergy C I (2/3) u := by
  classical
  simp only [parents, sum_filter, sum_map, sum_product]
  rfl

theorem sum_variance (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    ∑ o ∈ parents C I, o.variance u = sibEnergy C I u := by
  classical
  simp only [parents, sum_filter, sum_map, sum_product]
  rfl


theorem Linked.before (he : Linked C I e) : Dyck e.w (e.h+1) e.a :=
  (mem_kids.mp he.kid).2.2.2

theorem Linked.after (he : Linked C I e) : Dyck e.w (e.c+1) e.j := by
  obtain ⟨_,_,hc,hd⟩ := he.parent.ch.child he.kid
  rwa [hc.right_unique he.child.ch] at hd

theorem Linked.child_inj {e' : Edge} (he : Linked C I e) (he' : Linked C I e')
    (h : e.child = e'.child) : e = e' := by
  rcases e with ⟨w,i,j,a,c⟩
  rcases e' with ⟨w',i',j',a',c'⟩
  simp only [Edge.child, Root.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  have hh : i = i' ∧ j = j' := immediate_parent_unique he.parent.ch he'.parent.ch he.kid he'.kid
  rw [hh.1,hh.2]

theorem sum_child_cost (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) :
    ∑ e ∈ edges C I, e.child.cost u ≤ arcEnergy C I (2/3) u := by
  rw [← sum_cost]
  exact sum_embedded Edge.child (fun o _ => o.cost_nonneg u)
    (fun _ he => mem_parents.mpr (mem_edges.mp he).child)
    (fun _ he _ he' => (mem_edges.mp he).child_inj (mem_edges.mp he')) (fun _ _ => le_rfl)

open scoped Classical in
def partner (w : Row) (a : ℤ) : ℤ :=
  if h : ∃ c, Chord w a c then h.choose else a

theorem partner_eq {w : Row} {a c : ℤ} (hc : Chord w a c) : partner w a = c := by
  rw [partner]
  split
  · next h => exact h.choose_spec.right_unique hc
  · next h => exact (h ⟨c,hc⟩).elim

def Root.edge (o : Root) (a : ℤ) : Edge := ⟨o.w,o.h,o.j,a,partner o.w a⟩

theorem Linked.edge_eq (he : Linked C I e) : e.parent.edge e.a = e := by
  change Edge.mk e.w e.h e.j e.a (partner e.w e.a) = e
  have hc : Chord e.w e.a e.c := he.child.ch
  rw [partner_eq hc]

variable {L R a : ℤ}

theorem between {i j k : ℤ} (hi : i ∈ Icc L R) (hj : j ∈ Icc L R)
    (hik : i ≤ k) (hkj : k ≤ j) : k ∈ Icc L R :=
  mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hik,hkj.trans (mem_Icc.mp hj).2⟩

theorem Valid.site_mem (ho : Valid C (Icc L R) o) (ha : a ∈ o.sites) : a ∈ Icc L R :=
  between ho.lo ho.hi (mem_kids.mp ha).1.le (mem_kids.mp ha).2.1.le

theorem Valid.linked (ho : Valid C (Icc L R) o) (ha : a ∈ o.sites) :
    Linked C (Icc L R) (o.edge a) := by
  obtain ⟨c,hlt,hc,_⟩ := ho.ch.child ha
  have hia := ho.site_mem ha
  have hic := between hia ho.hi hc.lt.le hlt.le
  unfold Root.edge
  rw [partner_eq hc]
  exact ⟨ho,⟨ho.row,hia,hic,hc⟩,ha⟩

theorem sum_edges (C : Finset Row) (L R : ℤ) (f : Edge → ℝ) :
    ∑ e ∈ edges C (Icc L R), f e =
    ∑ o ∈ parents C (Icc L R), ∑ a ∈ o.sites, f (o.edge a) := by
  classical
  let T := (parents C (Icc L R) ×ˢ Icc L R).filter fun x => x.2 ∈ x.1.sites
  have ht : ∀ x : Root × ℤ, x ∈ T ↔ Valid C (Icc L R) x.1 ∧ x.2 ∈ x.1.sites := by
    intro x
    simp only [T, mem_filter, mem_product, mem_parents]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.1.site_mem h.2⟩,h.2⟩⟩
  calc
    _ = ∑ x ∈ T, f (x.1.edge x.2) := by
      refine sum_nbij' (fun e => (e.parent,e.a)) (fun x => x.1.edge x.2) ?_ ?_ ?_ ?_ ?_
      · intro e he
        exact (ht _).mpr ⟨(mem_edges.mp he).parent,(mem_edges.mp he).kid⟩
      · intro x hx
        have h := (ht x).mp hx
        exact mem_edges.mpr (h.1.linked h.2)
      · exact fun _ he => (mem_edges.mp he).edge_eq
      · exact fun _ _ => rfl
      · intro e he
        rw [(mem_edges.mp he).edge_eq]
    _ = _ := by
      rw [show T = _ from rfl, sum_filter, sum_product]
      apply sum_congr rfl
      intro o ho
      change ∑ a ∈ Icc L R, (if a ∈ o.sites then f (o.edge a) else 0) = _
      rw [sum_ite_mem, inter_eq_right.mpr]
      exact fun _ ha => (mem_parents.mp ho).site_mem ha

end
end Noodle.Forest

