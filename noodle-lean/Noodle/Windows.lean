import Noodle.Observable
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Local approximation for any event in the product sigma algebra. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {m n : ℕ}

def win (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)
def Agree (n : ℕ) (x y : Sample) : Prop :=
  ∀ r : Bool, ∀ i ∈ win n, x r i = y r i

theorem Agree.shrink (h : Agree n x y) (hle : m ≤ n) : Agree m x y := by
  intro r i hi
  apply h
  simp only [win,mem_Icc] at *
  omega

def LocalTest (n : ℕ) (P : Sample → Prop) : Prop :=
  ∀ x y, Agree n x y → (P x ↔ P y)

def cylinderRing := {s : Set Sample | MeasurableSet s ∧ ∃ n, LocalTest n (fun x => x ∈ s)}

theorem cylinders_ring : IsSetRing cylinderRing where
  empty_mem := ⟨MeasurableSet.empty,0,fun _ _ _ => Iff.rfl⟩
  union_mem := by
    rintro s t ⟨hs,m,hm⟩ ⟨ht,n,hn⟩
    exact ⟨hs.union ht,max m n,fun x y h =>
      or_congr (hm x y (h.shrink (le_max_left ..))) (hn x y (h.shrink (le_max_right ..)))⟩
  sdiff_mem := by
    rintro s t ⟨hs,m,hm⟩ ⟨ht,n,hn⟩
    exact ⟨MeasurableSet.diff hs ht,max m n,fun x y h =>
      and_congr (hm x y (h.shrink (le_max_left ..))) (not_congr (hn x y (h.shrink (le_max_right ..))))⟩

theorem cylinders_generate :
    (inferInstance : MeasurableSpace Sample) = MeasurableSpace.generateFrom cylinderRing := by
  apply le_antisymm _ (MeasurableSpace.generateFrom_le (fun _ h => h.1))
  have hi : @Measurable Sample Sample (MeasurableSpace.generateFrom cylinderRing) _ id := by
    refine @measurable_pi_lambda Sample Bool (fun _ => Row)
      (MeasurableSpace.generateFrom cylinderRing) _ id (fun r => ?_)
    refine @measurable_pi_lambda Sample ℤ (fun _ => Bool)
      (MeasurableSpace.generateFrom cylinderRing) _ (fun x => x r) (fun i => ?_)
    intro s hs
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨meas_sample r i hs,i.natAbs,?_⟩
    intro x y he
    change x r i ∈ s ↔ y r i ∈ s
    rw [he r i (by simp only [win,mem_Icc]; omega)]
  simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp hi

theorem Test.approx (hp : Test P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Q : Sample → Prop), Test Q ∧ LocalTest n Q ∧
      prob (fun x => ¬(P x ↔ Q x)) < ε := by
  have hc : ∃ D : Set (Set Sample), D.Countable ∧ D ⊆ cylinderRing ∧ law (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr ?_,by simp⟩
    exact ⟨MeasurableSet.univ,0,fun _ _ _ => Iff.rfl⟩
  obtain ⟨s,⟨hs,n,hn⟩,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    cylinders_ring hc cylinders_generate hp (ENNReal.ofReal_pos.mpr hε)
  refine ⟨n,(· ∈ s),hs,hn,?_⟩
  have heq : {x | ¬(P x ↔ x ∈ s)} = symmDiff s {x | P x} := by
    ext x; simp only [Set.mem_symmDiff,Set.mem_ofPred_eq]; tauto
  rw [prob,heq]
  exact ENNReal.toReal_lt_of_lt_ofReal he

/-- Invariance under even translations implies stability under a fixed bounded edit. -/
theorem Test.stable (hp : Test P) (hs : ∀ (d : ℤ), d%2=0 → ∀ x, P (shift d x) ↔ P x)
    {f : Sample → Sample} (hf : MeasurePreserving f law law)
    (hb : ∃ B : ℤ, ∀ x r i, B < i → f x r i = x r i) :
    ∀ᵐ x ∂law, P (f x) ↔ P x := by
  have hz : ∀ᵐ x ∂law, ¬¬(P (f x) ↔ P x) := by
    apply ae_of_prob_small
    intro ε hε
    obtain ⟨B,hB⟩ := hb
    obtain ⟨m,Q,hq,hl,he⟩ := hp.approx (half_pos hε)
    let d := 2 * (B.natAbs + m + 1 : ℤ)
    have hd : d%2=0 := by unfold d; omega
    let bad (x : Sample) := ¬(P x ↔ Q x)
    have ht : Test bad := (hp.iff hq).no
    have h1 := ht.preserved ((law_shift d).comp hf)
    have h2 := ht.preserved (law_shift d)
    refine (prob_le_add (Q:=fun x => bad (shift d (f x))) (R:=fun x => bad (shift d x)) ?_).trans ?_
    · intro x hn
      by_contra hh
      have hh' : Q (shift d (f x)) ↔ Q (shift d x) :=
        hl _ _ (fun r i hi => hB x r _ (by simp only [win,mem_Icc] at hi; unfold d; omega))
      have ha : P (shift d (f x)) ↔ Q (shift d (f x)) := by
        by_contra ha; exact hh (.inl ha)
      have hb' : P (shift d x) ↔ Q (shift d x) := by
        by_contra ha; exact hh (.inr ha)
      exact hn ((hs d hd _).symm.trans (ha.trans (hh'.trans (hb'.symm.trans (hs d hd _)))))
    · change prob (fun x => bad ((shift d ∘ f) x)) + prob (fun x => bad (shift d x)) ≤ ε
      rw [h1,h2]
      change prob bad < ε/2 at he
      linarith
  simpa using hz

end
end Noodle

