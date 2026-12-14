import Noodle.OrderBasic

/-! Swapping the destinations of two directed edges.

If both cuts lie on the infinite path, the interval between them becomes
a finite cycle. If a cut lies on a finite component, its cycle supplies
a directed detour. The order of all surviving sites is unchanged. -/
namespace Noodle
open Relation
variable {x y : Sample} {a b u v s t : ℤ}

/-- Replace steps of a directed path up to the first arrival at its
endpoint. This also applies when the original path was part of a cycle. -/
theorem Before.transfer (h : Before x a b)
    (keep : ∀ i j, Before x a i → i ≠ b → Step x i j → Before x j b → Before y i j) :
    Before y a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Before.refl ..
  | @head i j hs ht ih =>
    by_cases he : i = b
    · subst i
      exact Before.refl ..
    apply (keep i j (Before.refl ..) he hs ht).trans
    apply ih
    intro k l hj
    exact keep k l ((Step.before hs).trans hj)

structure Cross (x y : Sample) (u v s t : ℤ) : Prop where
  diff : u ≠ v
  xu : Step x u s
  xv : Step x v t
  yu : Step y u t
  yv : Step y v s
  other : ∀ i j, i ≠ u → i ≠ v → Step x i j → Step y i j

namespace Cross

theorem swap (h : Cross x y u v s t) : Cross x y v u t s :=
  ⟨h.diff.symm,h.xv,h.xu,h.yv,h.yu,fun i j hi hi' => h.other i j hi' hi⟩

theorem reverse (h : Cross x y u v s t) (hx : Good x) : Cross y x u v t s := by
  refine ⟨h.diff,h.yu,h.yv,h.xu,h.xv,?_⟩
  intro i j hi hi' hs
  obtain ⟨k,hk⟩ := Step.exists_next hx i
  rw [hs.right_unique (h.other _ _ hi hi' hk)]
  exact hk

private def small (x : Sample) (a : ℤ) := {i | Conn x i a ∧ ¬ Live x i}

private theorem finite_small (x : Sample) (a : ℤ) : (small x a).Finite := by
  by_cases ha : Live x a
  · apply (Set.finite_empty (α := ℤ)).subset
    rintro i ⟨hi,hn⟩
    exact (hn ((Conn.symm hi).live ha)).elim
  exact (Set.not_infinite.mp ha).subset (fun _ hi => Conn.symm hi.1)

private theorem loss (h : Cross x y u v s t) (ha : Live x a) (ha' : ¬ Live y a) :
    a ∈ small y u ∪ small y v := by
  by_cases hu : Conn y a u
  · exact Or.inl ⟨hu,ha'⟩
  by_cases hv : Conn y a v
  · exact Or.inr ⟨hv,ha'⟩
  have inv : ∀ i j, Step x i j → (Conn y a i ↔ Conn y a j) := by
    intro i j hs
    by_cases hi : i = u
    · subst i
      rw [hs.right_unique h.xu]
      exact iff_of_false hu (fun hf => hv (hf.trans h.yv.conn.symm))
    by_cases hi' : i = v
    · subst i
      rw [hs.right_unique h.xv]
      exact iff_of_false hv (fun hf => hu (hf.trans h.yu.conn.symm))
    have hc := (h.other _ _ hi hi' hs).conn
    exact ⟨fun hf => hf.trans hc,fun hf => hf.trans hc.symm⟩
  apply (ha' _).elim
  apply Set.Infinite.mono _ ha
  exact fun _ hh => ((show Conn x a _ from hh).invariant inv).mp (Conn.refl ..)

theorem finite_difference (h : Cross x y u v s t) (hx : Good x) :
    Set.Finite {i | ¬ (Live x i ↔ Live y i)} := by
  apply (((finite_small y u).union (finite_small y v)).union
    ((finite_small x u).union (finite_small x v))).subset
  intro i hi
  change ¬ (Live x i ↔ Live y i) at hi
  by_cases hi' : Live x i
  · exact Or.inl (h.loss hi' fun hl => hi (iff_of_true hi' hl))
  have hl : Live y i := by
    by_contra hn
    exact hi (iff_of_false hi' hn)
  exact Or.inr ((h.reverse hx).loss hl hi')

private theorem finite_case (h : Cross x y u v s t) (hx : Good x)
    (hv : ¬ Live x v) (ha : Live x a) (hab : Before x a b) : Before y a b := by
  apply hab.transfer
  intro i j hai _ hs _
  have hi := hai.live ha
  have hiv : i ≠ v := by intro he; subst i; exact hv hi
  by_cases heu : i = u
  · subst i
    rw [hs.right_unique h.xu]
    have hret := h.xv.finite_return hx hv
    have hdetour : Before y t v := by
      apply hret.transfer
      intro k l htk hkv hkl _
      have hku : k ≠ u := by
        intro he
        subst k
        exact hv ((h.xv.before.trans htk).conn.symm.live hi)
      exact (h.other _ _ hku hkv hkl).before
    exact h.yu.before.trans (hdetour.trans h.yv.before)
  exact (h.other _ _ heu hiv hs).before


/-- The segment from s to v is left intact. -/
private theorem inside (h : Cross x y u v s t) (hx : Good x) (hu : Live x u)
    (hsa : Before x s a) (hav : Before x a v) : Before y a v := by
  apply hav.transfer
  intro i j hai hiv hs _
  have hiu : i ≠ u := by
    intro he
    subst i
    exact h.xu.ne (Before.antisymm hx hu h.xu.before (hsa.trans hai))
  exact (h.other _ _ hiu hiv hs).before

/-- Adding the new edge from v back to s closes this segment into a cycle. -/
private theorem lost_inside (h : Cross x y u v s t) (hx : Good x) (hy : Good y)
    (hu : Live x u) (hsa : Before x s a) (hav : Before x a v) : ¬ Live y a := by
  intro ha
  have hv := (h.inside hx hu hsa hav).live ha
  have hsv := h.inside hx hu (Before.refl ..) (hsa.trans hav)
  exact h.yv.ne (Before.antisymm hy hv h.yv.before hsv)

private theorem before_cut (h : Cross x y u v s t) (hx : Good x)
    (hu : Live x u) (huv : Before x u v) (hau : Before x a u) : Before y a u := by
  apply hau.transfer
  intro i j _ hiu hs hju
  have hiv : i ≠ v := by
    intro he
    subst i
    exact h.diff (Before.antisymm hx hu huv (hs.before.trans hju))
  exact (h.other _ _ hiu hiv hs).before

private theorem after_cut (h : Cross x y u v s t) (hx : Good x)
    (hu : Live x u) (huv : Before x u v) (htb : Before x t b) : Before y t b := by
  apply htb.transfer
  intro i j hti _ hs _
  have hvi := h.xv.before.trans hti
  have hiu : i ≠ u := by
    intro he
    subst i
    exact h.diff (Before.antisymm hx hu huv hvi)
  have hiv : i ≠ v := by
    intro he
    subst i
    exact h.xv.ne (Before.antisymm hx (huv.live hu) h.xv.before hti)
  exact (h.other _ _ hiu hiv hs).before

private theorem both_case (h : Cross x y u v s t) (hx : Good x) (hy : Good y)
    (hu : Live x u) (huv : Before x u v) (ha : Live y a) (hb : Live y b)
    (hab : Before x a b) : Before y a b := by
  have hsv := huv.after_step h.xu h.diff
  by_cases cross : Before x a u ∧ Before x t b
  · exact (h.before_cut hx hu huv cross.1).trans
      (h.yu.before.trans (h.after_cut hx hu huv cross.2))
  apply hab.transfer
  intro i j hai _ hs hjb
  have hiu : i ≠ u := by
    intro he
    subst i
    rw [hs.right_unique h.xu] at hjb
    have hnv : ¬ Before x b v := fun hbv => h.lost_inside hx hy hu hjb hbv hb
    have hvb := (hjb.common_source hsv).resolve_left hnv
    have hne : v ≠ b := by intro hf; subst b; exact hnv (Before.refl ..)
    exact cross ⟨hai,hvb.after_step h.xv hne⟩
  have hiv : i ≠ v := by
    intro he
    subst i
    rw [hs.right_unique h.xv] at hjb
    have hns : ¬ Before x s a := fun hsa => h.lost_inside hx hy hu hsa hai ha
    have has := (hai.common_target hsv).resolve_right hns
    rcases has.cases_tail with he|⟨d,had,hds⟩
    · subst a
      exact hns (Before.refl ..)
    rw [hds.left_unique h.xu] at had
    exact cross ⟨had,hjb⟩
  exact (h.other _ _ hiu hiv hs).before

theorem preserve (h : Cross x y u v s t) (hx : Good x) (ux : UniquePath x)
    (hy : Good y) (ha : Live x a) (ha' : Live y a) (hb' : Live y b)
    (hab : Before x a b) : Before y a b := by
  by_cases hv : Live x v
  · by_cases hu : Live x u
    · rcases Before.total hx (ux _ _ hu hv) with huv|hvu
      · exact h.both_case hx hy hu huv ha' hb' hab
      · exact h.swap.both_case hx hy hv hvu ha' hb' hab
    · exact h.swap.finite_case hx hu ha hab
  · exact h.finite_case hx hv ha hab

end Cross
end Noodle

