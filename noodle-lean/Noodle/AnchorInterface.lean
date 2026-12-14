import Noodle.OrderInterface

/-! Spatial anchors select the first site of an infinite component at or
to the right of a specified position. -/
namespace Noodle
open Finset
noncomputable section
open scoped Classical

def IsAnchor (x : Sample) (a i : ℤ) := a ≤ i ∧ Live x i ∧ ∀ j, a ≤ j → Live x j → i ≤ j

def anchor (x : Sample) (a : ℤ) := if h : ∃ i, IsAnchor x a i then h.choose else a

def Roams (x : Sample) := (∀ a, ∃ i, a ≤ i ∧ Live x i) ∧ (∀ a, ∃ i, i ≤ a ∧ Live x i)

def compAt (x : Sample) (a b : ℤ) : ℝ := if Before x (anchor x a) (anchor x b) then 1 else -1

variable {x : Sample} {a i j : ℤ}

theorem IsAnchor.unique (p : IsAnchor x a i) (q : IsAnchor x a j) : i = j :=
  le_antisymm (p.2.2 _ q.1 q.2.1) (q.2.2 _ p.1 p.2.1)

theorem IsAnchor.eq_anchor (p : IsAnchor x a i) : i = anchor x a := by
  have h : ∃ i, IsAnchor x a i := ⟨i,p⟩
  rw [anchor,dif_pos h]
  exact p.unique h.choose_spec

theorem Roams.isAnchor (h : Roams x) (a : ℤ) : IsAnchor x a (anchor x a) := by
  obtain ⟨j,haj,hj⟩ := h.1 a
  let S := (Icc a j).filter (Live x)
  have hn : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨haj,le_rfl⟩,hj⟩⟩
  obtain ⟨hi,hl⟩ := mem_filter.mp (S.min'_mem hn)
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  have p : IsAnchor x a (S.min' hn) := by
    refine ⟨ha,hl,?_⟩
    intro k hak hk
    rcases le_total k j with e|e
    · exact S.min'_le k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hak,e⟩,hk⟩)
    · exact hb.trans e
  exact p.eq_anchor ▸ p

theorem Roams.live_anchor (h : Roams x) (a : ℤ) : Live x (anchor x a) :=
  (h.isAnchor a).2.1

theorem Roams.anchor_ge (h : Roams x) (a : ℤ) : a ≤ anchor x a :=
  (h.isAnchor a).1

theorem Roams.anchor_le (h : Roams x) (ha : a ≤ i) (hi : Live x i) : anchor x a ≤ i :=
  (h.isAnchor a).2.2 i ha hi

theorem Live.anchor_eq (h : Live x a) : anchor x a = a :=
  (show IsAnchor x a a from ⟨le_rfl,h,fun _ e _ => e⟩).eq_anchor.symm

end
end Noodle
