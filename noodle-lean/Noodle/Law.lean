import Noodle.Shift
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}

/-- The fair coin, with true representing an opening. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance coin_probability : IsProbabilityMeasure coin := by
  constructor
  simp [coin,ENNReal.inv_two_add_inv_two]

@[simp] theorem coin_mass (b : Bool) : coin {b} = 2⁻¹ := by cases b <;> simp [coin]

def rowLaw : Measure Row := Measure.infinitePi (fun _ : ℤ => coin)
def law : Measure Sample := Measure.infinitePi (fun _ : Bool => rowLaw)

instance rowLaw_probability : IsProbabilityMeasure rowLaw := by
  unfold rowLaw; infer_instance

instance law_probability : IsProbabilityMeasure law := by
  unfold law; infer_instance

theorem law_as_single_product :
    law = (Measure.infinitePi (fun _ : Bool × ℤ => coin)).map
      (MeasurableEquiv.curry Bool ℤ Bool) :=
  (Measure.infinitePi_map_curry (fun (_ : Bool) (_ : ℤ) => coin)).symm

theorem coin_not : MeasurePreserving Bool.not coin coin := by
  refine ⟨Measurable.of_discrete,?_⟩
  rw [coin,Measure.map_add _ _ Measurable.of_discrete,Measure.map_smul,Measure.map_smul,
    Measure.map_dirac,Measure.map_dirac,add_comm]
  rfl

theorem rowLaw_reindex (p : Equiv.Perm ℤ) :
    MeasurePreserving (fun w : Row => w ∘ p) rowLaw rowLaw := by
  have he : (fun w : Row => w ∘ p) = (MeasurableEquiv.piCongrLeft
      (fun _ : ℤ => Bool) p.symm : Row → Row) := by
    funext w i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _ : ℤ => Bool) p.symm w (p i)).symm
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => coin) p.symm⟩

theorem rowLaw_slide (d : ℤ) : MeasurePreserving (slide d) rowLaw rowLaw :=
  rowLaw_reindex (Equiv.addRight d)

theorem rowLaw_exch (i j : ℤ) : MeasurePreserving (fun w => exch w i j) rowLaw rowLaw :=
  rowLaw_reindex (Equiv.swap i j)

theorem rowLaw_bitwise (f : ℤ → Bool → Bool)
    (h : ∀ i, MeasurePreserving (f i) coin coin) :
    MeasurePreserving (fun w : Row => fun i => f i (w i)) rowLaw rowLaw := by
  refine ⟨measurable_pi_lambda _ (fun i => (h i).measurable.comp (measurable_pi_apply i)),?_⟩
  unfold rowLaw
  rw [Measure.infinitePi_map_pi _ (f:=f) (fun i => (h i).measurable)]
  exact congrArg Measure.infinitePi (funext fun i => (h i).map_eq)

theorem rowLaw_flip (i : ℤ) : MeasurePreserving (fun w => flip w i) rowLaw rowLaw := by
  let f (j : ℤ) : Bool → Bool := if j=i then Bool.not else id
  have he : (fun w => flip w i) = (fun w : Row => fun j => f j (w j)) := by
    funext w j; by_cases h : j=i <;> simp [flip,f,h,Function.update_of_ne]
  rw [he]
  apply rowLaw_bitwise
  intro j
  unfold f
  split
  · exact coin_not
  · exact MeasurePreserving.id _

theorem law_rows (f : Bool → Row → Row)
    (h : ∀ s, MeasurePreserving (f s) rowLaw rowLaw) :
    MeasurePreserving (fun x : Sample => fun s => f s (x s)) law law := by
  refine ⟨measurable_pi_lambda _ (fun s => (h s).measurable.comp (measurable_pi_apply s)),?_⟩
  unfold law
  rw [Measure.infinitePi_map_pi _ (f:=f) (fun s => (h s).measurable)]
  exact congrArg Measure.infinitePi (funext fun s => (h s).map_eq)

theorem law_shift (d : ℤ) : MeasurePreserving (shift d) law law :=
  law_rows (fun _ => slide d) (fun _ => rowLaw_slide d)

theorem law_one (r : Bool) {f : Row → Row} (h : MeasurePreserving f rowLaw rowLaw) :
    MeasurePreserving (fun x => setRow x r (f (x r))) law law := by
  let g (s : Bool) : Row → Row := if s=r then f else id
  have he : (fun x => setRow x r (f (x r))) = (fun x : Sample => fun s => g s (x s)) := by
    funext x s; by_cases hs : s=r <;> simp [g,hs]
  rw [he]
  apply law_rows
  intro s
  unfold g
  split
  · exact h
  · exact MeasurePreserving.id _

theorem law_move (r : Bool) : MeasurePreserving (move r) law law := law_one r (rowLaw_slide 1)

theorem law_change (r : Bool) (a b : ℤ) : MeasurePreserving (change r a b) law law :=
  law_one r (rowLaw_exch a b)

def toggle (r : Bool) (i : ℤ) (x : Sample) := setRow x r (flip (x r) i)

theorem law_toggle (r : Bool) (i : ℤ) : MeasurePreserving (toggle r i) law law :=
  law_one r (rowLaw_flip i)

theorem law_eval (r : Bool) : MeasurePreserving (fun x => x r) law rowLaw :=
  measurePreserving_eval_infinitePi (fun _ : Bool => rowLaw) r

theorem expectation_preserved {f : Sample → Sample}
    (h : MeasurePreserving f law law) {g : Sample → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂law) = ∫ x, g x ∂law := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable,h.map_eq]

theorem ae_preserved {f : Sample → Sample}
    (h : MeasurePreserving f law law) {P : Sample → Prop} (hp : ∀ᵐ x ∂law, P x) :
    ∀ᵐ x ∂law, P (f x) := h.quasiMeasurePreserving.ae hp

/-- After any finite sequence of transformations in a countable family. -/
theorem ae_reach {ι : Type} [Countable ι] (f : ι → Sample → Sample)
    (h : ∀ i, MeasurePreserving (f i) law law)
    {P : Sample → Prop} (hp : ∀ᵐ x ∂law, P x) :
    ∀ᵐ x ∂law, ∀ y, Relation.ReflTransGen (fun v v' => ∃ i, v' = f i v) x y → P y := by
  have hall : ∀ᵐ x ∂law, ∀ l : List ι, P (l.foldr f x) := by
    refine ae_all_iff.mpr (fun l => ?_)
    induction l using List.reverseRecOn with
    | nil => exact hp
    | append_singleton l i ih =>
      simpa using ae_preserved (h i) ih
  filter_upwards [hall] with x hx y hy
  have hh : ∃ l : List ι, y = l.foldr f x := by
    induction hy with
    | refl => exact ⟨[],rfl⟩
    | tail _ h' ih =>
      obtain ⟨l,rfl⟩ := ih
      obtain ⟨i,rfl⟩ := h'
      exact ⟨i::l,rfl⟩
  obtain ⟨l,rfl⟩ := hh
  exact hx l

theorem ae_rewire {P : Sample → Prop} (hp : ∀ᵐ x ∂law, P x) (r : Bool) :
    ∀ᵐ x ∂law, ∀ w, Rewire (x r) w → P (setRow x r w) := by
  filter_upwards [ae_reach (fun e : Proposal => change r e.1 e.2)
    (fun e => law_change _ _ _) hp] with x hx w hw
  apply hx
  induction hw with
  | refl => rw [setRow_same]
  | tail h1 h2 ih =>
    obtain ⟨a,b,rfl⟩ := h2
    exact .tail ih ⟨(a,b),by simp [change]⟩

end
end Noodle

