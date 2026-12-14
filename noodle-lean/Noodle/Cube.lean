import Noodle.Events

/-! Transfer of pointwise estimates on finite sections to the iid law. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {I J : Finset ℤ}

def mirror (w : Row) (J : Finset ℤ) : Row := fun i => if i ∈ J then !w i else w i

def cube (I : Finset ℤ) (w : Row) := I.powerset.image (mirror w)

theorem mirror_injective (w : Row) : Function.Injective (mirror w) := by
  intro s t h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [mirror,hs,ht] at he ⊢

theorem cube_card (I : Finset ℤ) (w : Row) : (cube I w).card = 2^I.card := by
  rw [cube,card_image_of_injOn (mirror_injective w).injOn,card_powerset]

theorem mem_cube : u ∈ cube I w ↔ ∀ i, i ∉ I → u i = w i := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact fun i hi => if_neg (fun hi' => hi ((mem_powerset.mp hs) hi'))
  · intro h
    refine mem_image.mpr ⟨I.filter (fun i => u i ≠ w i),mem_powerset.mpr (filter_subset ..),?_⟩
    funext i
    by_cases hi : i ∈ I
    · simp [mirror,hi]
      cases u i <;> cases w i <;> simp
    · simp [mirror,hi,h i hi]

theorem cube_closed (I : Finset ℤ) (w : Row) : ClosedCube (cube I w) I := by
  intro u hu i hi
  apply mem_cube.mpr
  intro j hj
  rw [flip_of_ne u (by exact fun h => hj (h.symm ▸ hi))]
  exact mem_cube.mp hu _ hj

def mask (r : Bool) (J : Finset ℤ) (x : Sample) := setRow x r (mirror (x r) J)

theorem law_mask (r : Bool) (J : Finset ℤ) : MeasurePreserving (mask r J) law law := by
  apply law_one r (f:=fun w => mirror w J)
  let f (i : ℤ) : Bool → Bool := if i ∈ J then Bool.not else id
  have he : (fun w => mirror w J) = (fun w : Row => fun i => f i (w i)) := by
    funext w i; by_cases h : i ∈ J <;> simp [f,mirror,h]
  rw [he]
  apply rowLaw_bitwise
  intro i
  unfold f
  split
  · exact coin_not
  · exact MeasurePreserving.id _

theorem ae_cube (hp : ∀ᵐ x ∂law, P x) (r : Bool) (I : Finset ℤ) :
    ∀ᵐ x ∂law, ∀ w ∈ cube I (x r), P (setRow x r w) := by
  have hh : ∀ᵐ x ∂law, ∀ J : Finset ℤ, P (mask r J x) :=
    ae_all_iff.mpr (fun J => ae_preserved (law_mask _ _) hp)
  filter_upwards [hh] with x hx w hw
  obtain ⟨J,_,rfl⟩ := mem_image.mp hw
  exact hx J

def cubeSum (r : Bool) (I : Finset ℤ) (f : Sample → ℝ) (x : Sample) :=
  ∑ w ∈ cube I (x r), f (setRow x r w)

theorem cubeSum_masks (r : Bool) (I : Finset ℤ) (f : Sample → ℝ) (x : Sample) :
    cubeSum r I f x = ∑ J ∈ I.powerset, f (mask r J x) :=
  sum_image (mirror_injective (x r)).injOn

theorem cubeSum_int (r : Bool) (I : Finset ℤ) {f : Sample → ℝ} (hf : Integrable f law) :
    Integrable (cubeSum r I f) law := by
  have h (J : Finset ℤ) : Integrable (fun x => f (mask r J x)) law :=
    (law_mask r J).integrable_comp_of_integrable hf
  rw [funext (cubeSum_masks r I f)]
  exact integrable_finsetSum _ (fun J _ => h J)

theorem cubeSum_expect (r : Bool) (I : Finset ℤ) {f : Sample → ℝ} (hf : Integrable f law) :
    (∫ x, cubeSum r I f x ∂law) = 2^I.card * (∫ x, f x ∂law) := by
  have h (J : Finset ℤ) : Integrable (fun x => f (mask r J x)) law :=
    (law_mask r J).integrable_comp_of_integrable hf
  have he (J : Finset ℤ) : (∫ x, f (mask r J x) ∂law) = ∫ x, f x ∂law := by
    rw [← integral_map (law_mask r J).measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (mask r J) law) by
        rw [(law_mask r J).map_eq]; exact hf.aestronglyMeasurable),(law_mask r J).map_eq]
  rw [funext (cubeSum_masks r I f),integral_finsetSum _ (fun J _ => h J)]
  simp_rw [he]
  simp [nsmul_eq_mul]

theorem transfer (r : Bool) (I : Finset ℤ) {f g : Sample → ℝ}
    (hf : Integrable f law) (hg : Integrable g law)
    (h : ∀ᵐ x ∂law, cubeSum r I f x ≤ cubeSum r I g x) :
    (∫ x, f x ∂law) ≤ ∫ x, g x ∂law := by
  have hi := integral_mono_ae (cubeSum_int r I hf) (cubeSum_int r I hg) h
  rw [cubeSum_expect _ _ hf,cubeSum_expect _ _ hg] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

end
end Noodle

