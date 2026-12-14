import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common definitions on a single row. Intervals for words are half-open. -/
namespace Noodle
open Finset
noncomputable section

abbrev Row := ℤ → Bool
abbrev Sample := Bool → Row

def sign (x : Bool) : ℤ := if x then 1 else -1

/-- The sum from a through b-1. Empty if b ≤ a. -/
def inc (w : Row) (a b : ℤ) := ∑ k ∈ Ico a b, sign (w k)

def Dyck (w : Row) (a b : ℤ) : Prop :=
  a ≤ b ∧ inc w a b = 0 ∧ ∀ k : ℤ, a ≤ k → k ≤ b → 0 ≤ inc w a k

def Chord (w : Row) (a b : ℤ) : Prop :=
  w a = true ∧ w b = false ∧ Dyck w (a+1) b

open scoped Classical in
def kids (w : Row) (a b : ℤ) : Finset ℤ :=
  (Ioo a b).filter (fun k => w k = true ∧ Dyck w (a+1) k)

def nKids (w : Row) (a b : ℤ) : ℕ := (kids w a b).card

def flip (w : Row) (i : ℤ) : Row := Function.update w i (!w i)
def exch (w : Row) (i j : ℤ) : Row := w ∘ Equiv.swap i j

/-- All assignments on I have equal counting weight, with the exterior arbitrary. -/
def ClosedCube (C : Finset Row) (I : Finset ℤ) : Prop :=
  ∀ w ∈ C, ∀ i ∈ I, flip w i ∈ C

def meanFlip (u : Row → ℝ) (w : Row) (s : Finset ℤ) : ℝ :=
  (∑ j ∈ s, u (flip w j)) / (s.card : ℝ)
def varFlip (u : Row → ℝ) (w : Row) (s : Finset ℤ) : ℝ :=
  ∑ j ∈ s, (u (flip w j) - meanFlip u w s)^2

open scoped Classical in
def sibEnergy (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : ℝ :=
  ∑ w ∈ C, ∑ i ∈ I, ∑ j ∈ I, if Chord w i j then varFlip u w (kids w i j) else 0

open scoped Classical in
def arcEnergy (C : Finset Row) (I : Finset ℤ) (p : ℝ) (u : Row → ℝ) : ℝ :=
  ∑ w ∈ C, ∑ i ∈ I, ∑ j ∈ I, if Chord w i j then
    p ^ (nKids w i j) * (u w - u (exch w i j))^2 else 0

def adjEnergy (C : Finset Row) (I : Finset ℤ) (u : Row → ℝ) : ℝ :=
  ∑ w ∈ C, ∑ i ∈ I, if i+1 ∈ I then (u w - u (exch w i (i+1)))^2 else 0

end
end Noodle
