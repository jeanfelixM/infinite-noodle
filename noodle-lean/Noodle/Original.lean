import Noodle.Extinction

/-!
Statement in the original integer signs. The probability law is the product
over two rows of the product over ℤ of equal masses at +1 and -1.
First return is literally the least larger index with zero inclusive sum.
-/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

abbrev OriginalSample := Bool → ℤ → ℤ

def signLaw : Measure ℤ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1:ℤ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1:ℤ)

instance signLaw_probability : IsProbabilityMeasure signLaw := by
  constructor; simp [signLaw,ENNReal.inv_two_add_inv_two]

def originalLaw : Measure OriginalSample :=
  Measure.infinitePi fun _ : Bool => Measure.infinitePi fun _ : ℤ => signLaw

instance original_probability : IsProbabilityMeasure originalLaw := by
  unfold originalLaw
  infer_instance

def signs (x : Sample) : OriginalSample := fun r i => sign (x r i)

theorem signs_preserving : MeasurePreserving signs law originalLaw := by
  have hc : coin.map sign = signLaw := by
    rw [coin,Measure.map_add _ _ (measurable_of_countable sign),Measure.map_smul,
      Measure.map_smul,Measure.map_dirac,Measure.map_dirac]
    rfl
  let f (w : Row) := fun i => sign (w i)
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    (measurable_of_countable sign).comp (measurable_pi_apply i))
  have hr : rowLaw.map f = Measure.infinitePi (fun _ : ℤ => signLaw) := by
    unfold rowLaw
    rw [show f = (fun w : Row => fun i => sign (w i)) by rfl,
      Measure.infinitePi_map_pi _ (f:=fun _ => sign) (fun _ => measurable_of_countable sign)]
    simp_rw [hc]
  refine ⟨measurable_pi_lambda _ (fun r => hf.comp (measurable_pi_apply r)),?_⟩
  rw [law,show signs = (fun x : Sample => fun r => f (x r)) by rfl,
    Measure.infinitePi_map_pi _ (f:=fun _ => f) (fun _ => hf)]
  simp_rw [hr]
  rfl

def FirstReturn (z : ℤ → ℤ) (i j : ℤ) :=
  z i = 1 ∧ IsLeast {k : ℤ | i < k ∧ (∑ l ∈ Icc i k, z l) = 0} j

def OriginalConn (z : OriginalSample) :=
  Relation.EqvGen (fun i j => ∃ r : Bool, FirstReturn (z r) i j)

theorem inclusive_inc (w : Row) (i j : ℤ) :
    (∑ l ∈ Icc i j, sign (w l)) = inc w i (j+1) := by
  rw [inc,show Icc i j = Ico i (j+1) by ext; simp]

theorem firstReturn_iff : FirstReturn (fun l => sign (w l)) i j ↔ Chord w i j := by
  simp only [FirstReturn,inclusive_inc]
  constructor
  · rintro ⟨hi,⟨hij,hret⟩,hmin⟩
    refine chord_iff_return.mpr ⟨hij,hret,?_⟩
    intro k hik hkj
    induction k using Int.inductionOn' (b:=i+1) with
    | zero => rw [inc_one,hi]; omega
    | succ k hk ih =>
      have hpos := ih (by omega) (by omega)
      have hstep : -1 ≤ sign (w k) := by cases w k <;> simp
      have hn : inc w i (k+1) ≠ 0 := by
        intro h
        have : j ≤ k := hmin (show k ∈ {k | i < k ∧ inc w i (k+1) = 0} from ⟨by omega,h⟩)
        omega
      rw [inc_succ_right w (by omega : i ≤ k)] at hn ⊢
      omega
    | pred => omega
  · intro h
    refine ⟨by simp [h.1],⟨h.lt,h.dyck.2.1⟩,?_⟩
    rintro k ⟨hk,hk'⟩
    by_contra hn
    have := h.positive (k:=k+1) (by omega) (by omega)
    omega

theorem firstReturn_signs (x : Sample) (r : Bool) (i j : ℤ) :
    FirstReturn (signs x r) i j ↔ Chord (x r) i j := firstReturn_iff

theorem originalConn_signs (x : Sample) : OriginalConn (signs x) = Conn x := by
  unfold OriginalConn Conn
  simp_rw [firstReturn_signs]

def ValidRow (z : ℤ → ℤ) : Prop :=
  (∀ i, z i = 1 ∨ z i = -1) ∧
  (∀ i, z i = 1 → ∃! j, FirstReturn z i j) ∧
  (∀ j, z j = -1 → ∃! i, FirstReturn z i j) ∧
  (∀ i j, FirstReturn z i j → z j = -1) ∧
  (∀ a b c d, FirstReturn z a b → FirstReturn z c d → a<c → c≤b → d<b)

theorem valid_signs (hw : GoodRow w) : ValidRow (fun l => sign (w l)) := by
  unfold ValidRow
  simp_rw [firstReturn_iff]
  refine ⟨fun i => by cases w i <;> simp,?_,?_,?_,?_⟩
  · intro i hi
    have h : w i = true := by cases h : w i <;> simp_all
    obtain ⟨j,hj⟩ := hw.1 i h
    exact ⟨j,hj,fun _ h' => h'.right_unique hj⟩
  · intro j hj
    have h : w j = false := by cases h : w j <;> simp_all
    obtain ⟨i,hi⟩ := hw.2.1 j h
    exact ⟨i,hi,fun _ h' => h'.left_unique hi⟩
  · intro i j h
    simp [h.2.1]
  · exact fun _ _ _ _ h h' ha hb => h.no_cross h' ha hb

theorem signs_embedding : MeasurableEmbedding signs := by
  apply signs_preserving.measurable.measurableEmbedding
  intro x y he
  funext r i
  have hh : sign (x r i) = sign (y r i) := congrFun (congrFun he r) i
  cases h1 : x r i <;> cases h2 : y r i <;> simp [h1,h2] at hh ⊢

theorem signs_ae {P : OriginalSample → Prop} (hp : ∀ᵐ x ∂law, P (signs x)) :
    ∀ᵐ z ∂originalLaw, P z := by
  rw [← signs_preserving.map_eq]
  exact signs_embedding.ae_map_iff.mpr hp

theorem original_matching : ∀ᵐ z ∂originalLaw, ∀ r, ValidRow (z r) := by
  apply signs_ae
  filter_upwards [ae_good] with x hx r
  exact valid_signs (hx r)

theorem original_finite : ∀ᵐ z ∂originalLaw, ∀ i : ℤ,
    Set.Finite {j | OriginalConn z i j} := by
  apply signs_ae
  filter_upwards [ae_extinction] with x hx i
  rw [originalConn_signs]
  exact hx i

theorem original_theta_zero :
    originalLaw {z | Set.Infinite {j | OriginalConn z 0 j}} = 0 := by
  have h : ∀ᵐ z ∂originalLaw, ¬Set.Infinite {j | OriginalConn z 0 j} :=
    original_finite.mono fun _ hx => Set.not_infinite.mpr (hx 0)
  rw [ae_iff] at h
  simpa only [not_not] using h

/-- An expanded theorem with no project-specific definitions in its statement. -/
theorem stationary_noodle :
    ∀ᵐ z : Bool → ℤ → ℤ ∂(Measure.infinitePi fun _ : Bool =>
       Measure.infinitePi fun _ : ℤ =>
         (2⁻¹ : ℝ≥0∞) • Measure.dirac (1:ℤ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1:ℤ)),
    ∀ v : ℤ, Set.Finite {u : ℤ |
      Relation.EqvGen (fun i j : ℤ => ∃ r : Bool, z r i = 1 ∧
        IsLeast {k : ℤ | i < k ∧ (∑ l ∈ Finset.Icc i k, z r l) = 0} j) v u} :=
  original_finite

end
end Noodle

