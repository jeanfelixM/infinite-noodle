import Noodle.Events
import Noodle.AnchorInterface

/-! Countable descriptions of connectivity, anchors, and encounters. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

theorem meas_sample (r : Bool) (i : ℤ) : Measurable (fun x : Sample => x r i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)

theorem meas_inc (r : Bool) (i j : ℤ) : Measurable (fun x : Sample => inc (x r) i j) :=
  Finset.measurable_fun_sum _ (fun k _ => (measurable_of_countable sign).comp (meas_sample r k))

theorem test_dyck (r : Bool) (i j : ℤ) : Test (fun x => Dyck (x r) i j) := by
  apply (test_const (i ≤ j)).both
  apply (test_eq (meas_inc r i j) (measurable_const (a:=(0:ℤ)))).both
  apply test_all
  intro k
  apply (test_const (i ≤ k)).imply
  apply (test_const (k ≤ j)).imply
  exact measurableSet_le measurable_const (meas_inc r i k)

theorem test_chord (r : Bool) (i j : ℤ) : Test (fun x => Chord (x r) i j) :=
  (test_eq (meas_sample r i) measurable_const).both
    ((test_eq (meas_sample r j) measurable_const).both (test_dyck r _ _))

theorem test_active (r : Bool) (e : Proposal) : Test (fun x => Active (x r) e) :=
  (test_eq (meas_sample r e.1) (meas_sample r e.2)).no.both (test_dyck r _ _)

theorem test_rowFace (r : Bool) (i j : ℤ) : Test (fun x => RowFace (x r) i j) :=
  (test_dyck r _ _).either (test_dyck r _ _)

private def Route (R : ℤ → ℤ → Prop) (i : ℤ) : ℕ → ℤ → Prop
  | 0, j => i = j
  | n+1, j => ∃ k, Route R i n k ∧ R k j

private theorem route_iff (R : ℤ → ℤ → Prop) :
    (∃ n, Route R i n j) ↔ Relation.ReflTransGen R i j := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing j with
    | zero =>
      have : i = j := h
      rw [this]
    | succ n ih =>
      obtain ⟨k,hk,h⟩ := h
      exact .tail (ih hk) h
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail a b _ h ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,a,hn,h⟩

theorem test_reach {R : Sample → ℤ → ℤ → Prop}
    (h : ∀ i j, Test (fun x => R x i j)) (i j : ℤ) :
    Test (fun x => Relation.ReflTransGen (R x) i j) := by
  refine Test.of_iff (P:=fun x => ∃ n, Route (R x) i n j) ?_ (fun _ => route_iff _)
  apply test_ex
  intro n
  induction n generalizing j with
  | zero => exact test_const (i=j)
  | succ n ih =>
    simp only [Route]
    apply test_ex
    intro k
    exact (ih k).both (h k j)

theorem test_eqv {R : Sample → ℤ → ℤ → Prop}
    (h : ∀ i j, Test (fun x => R x i j)) (i j : ℤ) :
    Test (fun x => Relation.EqvGen (R x) i j) := by
  simp only [← Relation.EqvGen.reflTransGen_symmGen]
  exact test_reach (fun a b => (h a b).either (h b a)) i j

theorem test_infinite {R : Sample → ℤ → Prop} (h : ∀ i, Test (fun x => R x i)) :
    Test (fun x => Set.Infinite {i | R x i}) := by
  have ht : Test (fun x => ∃ l k : ℤ, ∀ i, R x i → l ≤ i ∧ i ≤ k) := by
    apply test_ex; intro l; apply test_ex; intro k; apply test_all; intro i
    exact (h i).imply (test_const _)
  apply ht.no.of_iff
  intro x
  rw [← Set.not_finite,Set.finite_iff_bddAbove_bddBelow]
  exact not_congr ⟨fun ⟨l,k,hk⟩ =>
    ⟨⟨k,fun i hi => (hk i hi).2⟩,⟨l,fun i hi => (hk i hi).1⟩⟩,
    fun ⟨⟨k,hk⟩,⟨l,hl⟩⟩ => ⟨l,k,fun i hi => ⟨hl hi,hk hi⟩⟩⟩

theorem test_step (i j : ℤ) : Test (fun x => Step x i j) := by
  apply test_ex; intro r
  exact (test_const _).both ((test_chord r i j).either (test_chord r j i))

theorem test_before (i j : ℤ) : Test (fun x => Before x i j) := test_reach test_step _ _
theorem test_conn (i j : ℤ) : Test (fun x => Conn x i j) :=
  test_eqv (fun a b => test_ex (fun r => test_chord r a b)) i j
theorem test_face (i j : ℤ) : Test (fun x => Face x i j) :=
  test_eqv (fun a b => test_ex (fun r => test_rowFace r a b)) i j
theorem test_avoid (c i j : ℤ) : Test (fun x => Avoid x c i j) := by
  apply test_eqv
  intro a b
  exact (test_rowFace false a b).either
    ((test_rowFace true a b).both (test_rowFace true c a).no)

theorem test_live (i : ℤ) : Test (fun x => Live x i) := test_infinite (test_conn i)
theorem test_liveGap (i : ℤ) : Test (fun x => LiveGap x i) := test_infinite (test_face i)
theorem test_arm (c i : ℤ) : Test (fun x => Arm x c i) :=
  (test_rowFace true c i).both (test_infinite (test_avoid c i))

theorem test_encounter (c : ℤ) : Test (fun x => Encounter x c) := by
  apply test_ex; intro i; apply test_ex; intro j; apply test_ex; intro k
  exact (test_arm c i).both ((test_arm c j).both ((test_arm c k).both
    ((test_avoid c i j).no.both ((test_avoid c i k).no.both (test_avoid c j k).no))))

theorem test_witness (R c : ℤ) : Test (fun x => Witness x R c) := by
  apply (test_encounter c).both
  apply Test.both
  · apply test_all; intro i; exact (test_rowFace true c i).imply (test_const _)
  · apply test_all; intro i; exact (test_rowFace true c i).imply (test_const _)

theorem test_two (t : ℤ) : Test (fun x => Two x t) := by
  apply test_ex; intro a; apply test_ex; intro b
  exact (test_const _).both ((test_const _).both
    ((test_liveGap a).both ((test_liveGap b).both (test_face a b).no)))

theorem test_isAnchor (a i : ℤ) : Test (fun x => IsAnchor x a i) := by
  apply (test_const (a ≤ i)).both
  apply (test_live i).both
  apply test_all; intro j
  exact (test_const _).imply ((test_live j).imply (test_const _))

theorem test_anchor (a i : ℤ) : Test (fun x => anchor x a = i) := by
  apply ((test_isAnchor a i).either
    ((test_ex (fun j => test_isAnchor a j)).no.both (test_const (a=i)))).of_iff
  intro x
  by_cases h : ∃ j, IsAnchor x a j
  · simp only [h,not_true_eq_false,false_and,or_false,anchor,dif_pos]
    exact ⟨fun f => h.choose_spec.unique f,fun he => he ▸ h.choose_spec⟩
  · simp [anchor,h,show ¬IsAnchor x a i from fun hi => h ⟨i,hi⟩]

theorem test_comparison (a b : ℤ) :
    Test (fun x => Before x (anchor x a) (anchor x b)) := by
  have ht : Test (fun x => ∃ i j, anchor x a = i ∧ anchor x b = j ∧ Before x i j) := by
    apply test_ex; intro i; apply test_ex; intro j
    exact (test_anchor a i).both ((test_anchor b j).both (test_before i j))
  exact ht.of_iff (fun x => by simp)

theorem meas_compAt (a b : ℤ) : Measurable (fun x => compAt x a b) :=
  Measurable.ite (test_comparison a b) measurable_const measurable_const

end
end Noodle

