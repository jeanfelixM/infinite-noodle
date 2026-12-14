import Noodle.Shift
import Noodle.AnchorTail

/-! Simultaneous shifts of the two rows translate spatial anchors and
reverse their directed comparison exactly for odd shifts. -/
namespace Noodle
noncomputable section
open scoped Classical
variable {x : Sample} {a b d i : ℤ}

theorem isAnchor_shift : IsAnchor (shift d x) a i ↔ IsAnchor x (a+d) (i+d) := by
  simp only [IsAnchor,live_shift,add_le_add_iff_right]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  apply forall_shift d
  intro j
  simp only [add_le_add_iff_right]

theorem anchor_shift (x : Sample) (a d : ℤ) : anchor (shift d x) a + d = anchor x (a+d) := by
  by_cases e : ∃ i, IsAnchor (shift d x) a i
  · obtain ⟨i,p⟩ := e
    rw [← p.eq_anchor]
    exact (isAnchor_shift.mp p).eq_anchor
  · have g : ¬ ∃ i, IsAnchor x (a+d) i :=
      fun h => e ((exists_shift d (fun _ => isAnchor_shift)).mpr h)
    rw [anchor,dif_neg e,anchor,dif_neg g]

theorem compAt_even (x : Sample) (a b : ℤ) (hd : d%2 = 0) :
    compAt (shift d x) a b = compAt x (a+d) (b+d) := by
  simp only [compAt,before_even hd,anchor_shift]

theorem compAt_odd (x : Sample) (a b : ℤ) (hd : d%2 ≠ 0) :
    compAt (shift d x) a b = compAt x (b+d) (a+d) := by
  simp only [compAt,before_odd hd,anchor_shift]

theorem compAt_swap (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (hne : anchor x a ≠ anchor x b) : compAt x a b = -compAt x b a := by
  have ha := rx.live_anchor a
  have hb := rx.live_anchor b
  rcases Before.total hx (ux _ _ ha hb) with g|g
  · have ng : ¬ Before x (anchor x b) (anchor x a) :=
      fun h => hne (Before.antisymm hx ha g h)
    simp [compAt,g,ng]
  · have ng : ¬ Before x (anchor x a) (anchor x b) :=
      fun h => hne (Before.antisymm hx ha h g)
    simp [compAt,g,ng]

theorem compAt_values (x : Sample) (a b : ℤ) : compAt x a b = -1 ∨ compAt x a b = 1 := by
  unfold compAt
  split <;> simp

theorem compAt_abs (x : Sample) (a b : ℤ) : |compAt x a b| = 1 := by
  rcases compAt_values x a b with h|h <;> simp [h]

end
end Noodle
