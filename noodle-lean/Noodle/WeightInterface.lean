import Noodle.Basic

/-! The finite hypothesis for simultaneous exchanges on a single row. -/
namespace Noodle
open Finset
noncomputable section

abbrev Proposal := ℤ × ℤ

/-- An exchange of a peak with a valley, with the same Dyck word between the sites. -/
def Active (w : Row) (e : Proposal) : Prop :=
  w e.1 ≠ w e.2 ∧ Dyck w (e.1 + 1) e.2

def Separate (e g : Proposal) : Prop :=
  e.1 ≠ g.1 ∧ e.1 ≠ g.2 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2

/-- In a class the chosen exchanges have a fixed left parity, are disjoint, and the
whole family persists when any chosen exchange is made. -/
def SwitchFamily (C : Finset Row) (I : Finset ℤ) (b : ℤ)
    (S : Row → Finset Proposal) : Prop :=
  (∀ w ∈ C, ∀ e ∈ S w, e.1 ∈ I ∧ e.2 ∈ I ∧ e.1 % 2 = b ∧ Active w e ∧
    S (exch w e.1 e.2) = S w) ∧
  (∀ w ∈ C, ∀ e ∈ S w, ∀ g ∈ S w, e ≠ g → Separate e g)

/-- A bound for the sum of variances within a partition into switch cubes.
The approximant can be any function constant on each of the cubes. -/
def RefreshBound (C : Finset Row) (I : Finset ℤ) (f : Row → ℝ) (δ : ℝ) : Prop :=
  ∀ (b : ℤ) (S : Row → Finset Proposal), SwitchFamily C I b S →
    ∃ h : Row → ℝ, (∀ w ∈ C, ∀ e ∈ S w, h (exch w e.1 e.2) = h w) ∧
      (∑ w ∈ C, (f w - h w)^2) ≤ δ

end
end Noodle
