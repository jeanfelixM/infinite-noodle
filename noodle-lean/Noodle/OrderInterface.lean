import Noodle.Splice

/-! The directed order along a connected component. Each even site
exits on the true row and each odd site exits on the false row. -/
namespace Noodle

def Step (x : Sample) (i j : ℤ) : Prop :=
  ∃ r : Bool, (r = true ↔ i%2 = 0) ∧ (Chord (x r) i j ∨ Chord (x r) j i)

def Before (x : Sample) : ℤ → ℤ → Prop := Relation.ReflTransGen (Step x)

variable {x : Sample} {a b c : ℤ}

theorem Before.refl (x : Sample) (a : ℤ) : Before x a a :=
  Relation.ReflTransGen.refl

theorem Before.trans (h : Before x a b) (h' : Before x b c) : Before x a c :=
  Relation.ReflTransGen.trans h h'

theorem Step.before (h : Step x a b) : Before x a b := Relation.ReflTransGen.single h

end Noodle

