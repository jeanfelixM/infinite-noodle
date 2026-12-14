import Noodle.Original

/-! Supplemental model checks. These are independent consequences of the main
theorem or proofs about the model that do not enter the proof of finiteness. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace Noodle.ModelChecks
noncomputable section

/-! The infinite-component event is measurable on the full integer-valued sample space. -/
abbrev Zevent (P : OriginalSample → Prop) : Prop := MeasurableSet {z | P z}
theorem fixed (p : Prop) : Zevent (fun _ => p) := by
  by_cases hp : p <;> simp [Zevent,hp]
theorem forAllZ {A : Type} [Countable A] {p : OriginalSample → A → Prop}
    (h : ∀ i, Zevent (fun z => p z i)) : Zevent (fun z => ∀ i, p z i) := by
  unfold Zevent; rw [Set.ofPred_forall (fun i z => p z i)]
  exact MeasurableSet.iInter h
theorem someZ {A : Type} [Countable A] {p : OriginalSample → A → Prop}
    (h : ∀ i, Zevent (fun z => p z i)) : Zevent (fun z => ∃ i, p z i) := by
  unfold Zevent; rw [Set.ofPred_exists (fun i z => p z i)]
  exact MeasurableSet.iUnion h
theorem impliesZ {p q : OriginalSample → Prop} (hp : Zevent p) (hq : Zevent q) :
    Zevent (fun z => p z → q z) := by
  simp only [imp_iff_not_or]
  exact MeasurableSet.union (MeasurableSet.compl hp) hq
theorem meval (r : Bool) (i : ℤ) : Measurable (fun z : OriginalSample => z r i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)
theorem mreturn (r : Bool) (i j : ℤ) : Zevent (fun z => FirstReturn (z r) i j) := by
  have ht (k : ℤ) : Zevent (fun z => i < k ∧ (∑ l ∈ Icc i k, z r l) = 0) :=
    MeasurableSet.inter (fixed _) (measurableSet_eq_fun
      (Finset.measurable_fun_sum _ (fun l _ => meval r l)) measurable_const)
  exact MeasurableSet.inter (measurableSet_eq_fun (meval r i) measurable_const)
    (MeasurableSet.inter (ht j) (forAllZ (p:=fun z k => (i < k ∧
      (∑ l ∈ Icc i k, z r l) = 0) → j ≤ k) (fun k => impliesZ (ht k) (fixed _))))

def stepZ (z : OriginalSample) := Relation.SymmGen (fun i j => ∃ r : Bool, FirstReturn (z r) i j)
def walkZ (z : OriginalSample) (i : ℤ) : ℕ → ℤ → Prop
 | 0,j => i = j
 | n+1,j => ∃ k, walkZ z i n k ∧ stepZ z k j
theorem measZConn (i j : ℤ) : Zevent (fun z => OriginalConn z i j) := by
  have he (z : OriginalSample) : OriginalConn z i j ↔ ∃ n, walkZ z i n j := by
    unfold OriginalConn
    rw [← Relation.EqvGen.reflTransGen_symmGen]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0,rfl⟩
      | @tail k l _ he ih => obtain ⟨n,hk⟩ := ih; exact ⟨n+1,k,hk,he⟩
    · rintro ⟨n,hn⟩
      induction n generalizing j with
      | zero => change i = j at hn; subst j; exact .refl
      | succ n ih => obtain ⟨k,hk,h⟩ := hn; exact .tail (ih k hk) h
  simp_rw [he]
  clear he
  apply someZ; intro n
  induction n generalizing j with
  | zero => exact fixed _
  | succ n ih =>
    simp only [walkZ]
    apply someZ; intro k
    exact MeasurableSet.inter (ih k) (MeasurableSet.union
      (someZ (fun r => mreturn r k j)) (someZ (fun r => mreturn r j k)))

theorem measurable_integer_event (i : ℤ) :
    MeasurableSet {z | Set.Infinite {j | OriginalConn z i j}} := by
  have he (z : OriginalSample) : Set.Infinite {j | OriginalConn z i j} ↔
      ¬∃ l u : ℤ, ∀ j, OriginalConn z i j → l ≤ j ∧ j ≤ u := by
    rw [← Set.not_finite,Set.finite_iff_bddAbove_bddBelow]
    exact not_congr ⟨fun ⟨⟨u,hu⟩,⟨l,hl⟩⟩ => ⟨l,u,fun _ h => ⟨hl h,hu h⟩⟩,
      fun ⟨l,u,h⟩ => ⟨⟨u,fun j hj => (h j hj).2⟩,⟨l,fun j hj => (h j hj).1⟩⟩⟩
  simp_rw [he]
  exact MeasurableSet.compl (someZ (fun l => someZ (fun u =>
    forAllZ (fun j => impliesZ (measZConn i j) (fixed (l ≤ j ∧ j ≤ u))))))

/-! Cylinder probabilities directly from the integer product law. -/
theorem original_exact_cylinders (s : Finset (Bool × ℤ)) (w : Bool × ℤ → Bool) :
    originalLaw {z | ∀ q ∈ s, z q.1 q.2 = sign (w q)} = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  let T (q : Bool × ℤ) := ({sign (w q)} : Set ℤ)
  have hc : MeasurableSet {z : OriginalSample | ∀ q ∈ s, z q.1 q.2 = sign (w q)} :=
    forAllZ (p:=fun z q => q ∈ s → z q.1 q.2 = sign (w q)) (fun q =>
      impliesZ (fixed _) (measurableSet_eq_fun (meval _ _) measurable_const))
  rw [originalLaw, ←Measure.infinitePi_map_curry (fun (_ : Bool) (_ : ℤ) => signLaw),
    Measure.map_apply (MeasurableEquiv.curry Bool ℤ ℤ).measurable hc]
  have pre : (MeasurableEquiv.curry Bool ℤ ℤ) ⁻¹' {z : OriginalSample | ∀ q ∈ s, z q.1 q.2 = sign (w q)} =
      (s : Set (Bool × ℤ)).pi T := by
    ext x; simp [Set.mem_pi, T]
  rw [pre, Measure.infinitePi_pi _ (by intro i hi; exact measurableSet_singleton (sign (w i)))]
  have hs (q : Bool × ℤ) : signLaw (T q) = 2⁻¹ := by
    unfold T
    cases (w q) <;> simp [signLaw]
  simp [hs]

theorem parallel_mass :
    originalLaw {z | ∀ r : Bool, z r 0 = 1 ∧ z r 1 = -1} = (2⁻¹ : ℝ≥0∞) ^ 4 := by
  let s : Finset (Bool × ℤ) := {(true,0),(false,0),(true,1),(false,1)}
  have h := original_exact_cylinders s (fun q => decide (q.2 = 0))
  rw [show s.card = 4 by decide] at h
  rw [← h]
  congr 1; ext z
  simp [s,Bool.forall_bool]
  tauto

/-! Each edge carries its row and both endpoints. Connectivity means a finite walk. -/
abbrev Labeled (z : OriginalSample) :=
   {e : Bool × ℤ × ℤ // FirstReturn (z e.1) e.2.1 e.2.2}
def link (z : OriginalSample) (i j : ℤ) : Prop :=
  ∃ e : Labeled z, e.val.2 = (i,j) ∨ e.val.2 = (j,i)
theorem link_iff (z : OriginalSample) (i j : ℤ) : link z i j ↔
    Relation.SymmGen (fun a b => ∃ r : Bool, FirstReturn (z r) a b) i j := by
  constructor
  · rintro ⟨⟨⟨r,a,b⟩,h⟩,he⟩
    change FirstReturn (z r) a b at h
    change (a,b) = (i,j) ∨ (a,b) = (j,i) at he
    rcases he with he | he
    · cases he; exact .inl ⟨r,h⟩
    · cases he; exact .inr ⟨r,h⟩
  · rintro (⟨r,h⟩|⟨r,h⟩)
    · exact ⟨⟨(r,i,j),h⟩,.inl rfl⟩
    · exact ⟨⟨(r,j,i),h⟩,.inr rfl⟩
theorem labeled_walk_iff (z : OriginalSample) (i j : ℤ) :
    Relation.ReflTransGen (link z) i j ↔ OriginalConn z i j := by
  have hn := funext (fun a => funext (fun b => propext (link_iff z a b)))
  rw [hn, Relation.EqvGen.reflTransGen_symmGen]
  rfl

theorem labeled_graph_extinction :
    ∀ᵐ z ∂originalLaw, ∀ i : ℤ, Set.Finite {j | Relation.ReflTransGen (link z) i j} := by
  simp only [labeled_walk_iff]
  exact original_finite
theorem labeled_origin :
    originalLaw {z | Set.Infinite {j | Relation.ReflTransGen (link z) (0:ℤ) j}} = 0 := by
  simp only [labeled_walk_iff]
  exact original_theta_zero

def touches {z : OriginalSample} (i : ℤ) (e : Labeled z) :=
  e.val.2.1 = i ∨ e.val.2.2 = i

theorem one_edge_per_row :
    ∀ᵐ z ∂originalLaw, ∀ (i : ℤ) (r : Bool), ∃! e : Labeled z, e.val.1 = r ∧ touches i e := by
  filter_upwards [original_matching] with z h i r
  rcases h r with ⟨hs,hp,hn,hend,_⟩
  rcases hs i with hi|hi
  · obtain ⟨j,hj,hju⟩ := hp i hi
    refine ⟨⟨(r,i,j),hj⟩,⟨rfl,.inl rfl⟩,?_⟩
    rintro ⟨⟨s,a,b⟩,he⟩ ⟨hr,ht⟩
    change FirstReturn (z s) a b at he
    change s = r at hr
    subst s
    change a = i ∨ b = i at ht
    rcases ht with ha|hb
    · subst a; have := hju b he; subst b; rfl
    · subst b; have := hend a i he; omega
  · obtain ⟨j,hj,hju⟩ := hn i hi
    refine ⟨⟨(r,j,i),hj⟩,⟨rfl,.inr rfl⟩,?_⟩
    rintro ⟨⟨s,a,b⟩,he⟩ ⟨hr,ht⟩
    change FirstReturn (z s) a b at he
    change s = r at hr
    subst s
    change a = i ∨ b = i at ht
    rcases ht with ha|hb
    · subst a; have := he.1; omega
    · subst b; have := hju a he; subst a; rfl

theorem no_loops {z : OriginalSample} (e : Labeled z) : e.val.2.1 < e.val.2.2 :=
  e.property.2.1.1

/-! Finite vertex components are exactly finite labelled edge components. -/
def componentEdges (z : OriginalSample) (i : ℤ) := {e : Labeled z | OriginalConn z i e.val.2.1}

theorem finite_edges_iff (z : OriginalSample) (i : ℤ) :
    (componentEdges z i).Finite ↔ Set.Finite {j | OriginalConn z i j} := by
  constructor
  · intro hf
    let l (e : Labeled z) := e.val.2.1
    let r (e : Labeled z) := e.val.2.2
    refine ((Set.finite_singleton i).union ((hf.image l).union (hf.image r))).subset ?_
    intro j hj
    have hc := (labeled_walk_iff z i j).mpr hj
    rcases hc.cases_tail with rfl|⟨k,hk,⟨e,he⟩⟩
    · exact .inl rfl
    right
    rcases he with he|he
    · right
      refine ⟨e,?_,?_⟩
      · change OriginalConn z i e.val.2.1
        rw [he]; exact (labeled_walk_iff z i k).mp hk
      · unfold r; rw [he]
    · left
      refine ⟨e,?_,?_⟩
      · change OriginalConn z i e.val.2.1
        rw [he]; exact hj
      · unfold l; rw [he]
  · intro hf
    have ht := (Set.finite_univ (α:=Bool)).prod (hf.prod hf)
    refine (ht.preimage (f:=@Subtype.val _ _) Subtype.val_injective.injOn).subset ?_
    intro e he
    exact ⟨Set.mem_univ _, he, Relation.EqvGen.trans _ _ _ he
      (Relation.EqvGen.rel _ _ ⟨e.val.1,e.property⟩)⟩

theorem finite_labeled_edges : ∀ᵐ z ∂originalLaw, ∀ i, (componentEdges z i).Finite := by
  filter_upwards [original_finite] with z hz i
  exact (finite_edges_iff z i).mpr (hz i)

/-! Two copies of the same chord form an isolated pair on valid rows. -/
theorem adjacent {w : ℤ → ℤ} {i : ℤ} (hi : w i = 1) (hj : w (i + 1) = -1) :
    FirstReturn w i (i + 1) := by
  refine ⟨hi, ⟨by omega,?_⟩, ?_⟩
  · have hs : Icc i (i + 1) = {i,i + 1} := by ext k; simp; omega
    rw [hs, sum_pair (by omega), hi, hj]; norm_num
  · rintro k ⟨h,_⟩
    omega

theorem two_parallel {z : OriginalSample} (h : ∀ r : Bool, z r 0 = 1 ∧ z r 1 = -1) :
    ∃ e f : Labeled z, e ≠ f ∧ e.val.2 = (0,1) ∧ f.val.2 = (0,1) := by
  have he (r : Bool) : FirstReturn (z r) 0 1 := adjacent (i:=0) (h r).1 (h r).2
  refine ⟨⟨(true,0,1),he true⟩,⟨(false,0,1),he false⟩,?_,rfl,rfl⟩
  intro eq
  have : true = false := congrArg (fun e : Labeled z => e.val.1) eq
  contradiction

theorem isolated_pair {z : OriginalSample} (hv : ∀ r, ValidRow (z r))
    (h : ∀ r : Bool, z r 0 = 1 ∧ z r 1 = -1) :
    {j | OriginalConn z 0 j} = ({0,1} : Set ℤ) := by
  have he (r : Bool) : FirstReturn (z r) 0 1 := adjacent (i:=0) (h r).1 (h r).2
  have hforward (r : Bool) (a b : ℤ) (hab : FirstReturn (z r) a b) (ha : a = 0 ∨ a = 1) :
      b = 0 ∨ b = 1 := by
    rcases ha with rfl|rfl
    · exact .inr (((hv r).2.1 0 (h r).1).unique hab (he r))
    · have h1 := (h r).2; have h2 := hab.1; omega
  have hback (r : Bool) (a b : ℤ) (hab : FirstReturn (z r) a b) (hb : b = 0 ∨ b = 1) :
      a = 0 ∨ a = 1 := by
    rcases hb with rfl|rfl
    · have h1 := (h r).1; have h2 := (hv r).2.2.2.1 _ _ hab; omega
    · exact .inl (((hv r).2.2.1 1 (h r).2).unique hab (he r))
  ext j
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, ← labeled_walk_iff]
  constructor
  · intro hj
    induction hj with
    | refl => exact .inl rfl
    | @tail a b _ hab ih =>
      rcases (link_iff z a b).mp hab with ⟨r,hf⟩|⟨r,hb⟩
      · exact hforward r a b hf ih
      · exact hback r b a hb ih
  · rintro (rfl|rfl)
    · exact .refl
    · exact .single ((link_iff _ _ _).mpr (.inl ⟨true,he true⟩))

/-! The parallel-edge event has strictly positive mass. -/
theorem parallel_probability :
    originalLaw {z | ∃ e f : Labeled z, e ≠ f ∧ e.val.2 = (0,1) ∧ f.val.2 = (0,1)} =
      (2⁻¹ : ℝ≥0∞) ^ 4 := by
  rw [← parallel_mass]
  congr 1; ext z
  constructor
  · rintro ⟨⟨⟨r,a,b⟩,he⟩,⟨⟨s,c,d⟩,hf⟩,hne,hab,hcd⟩
    change (a,b) = (0,1) at hab
    change (c,d) = (0,1) at hcd
    cases hab; cases hcd
    have hu : r ≠ s := by intro h; subst s; exact hne rfl
    have hsign (t : Bool) (h : FirstReturn (z t) 0 1) : z t 0 = 1 ∧ z t 1 = -1 := by
      have hh := h.2.1.2
      have hs : Icc (0:ℤ) 1 = {0,1} := by ext k; simp; omega
      rw [hs, sum_pair (by omega), h.1] at hh
      exact ⟨h.1,by omega⟩
    intro t
    have : t = r ∨ t = s := by cases r <;> cases s <;> cases t <;> simp_all
    rcases this with rfl|rfl
    · exact hsign _ he
    · exact hsign _ hf
  · exact two_parallel

/-! Valid matchings can still have an infinite component on an exceptional sample. -/
def alternating : OriginalSample := fun r i =>
  if i%2 = (if r then 0 else 1) then 1 else -1

theorem alternating_rule (r : Bool) (i j : ℤ) :
    FirstReturn (alternating r) i j ↔ alternating r i = 1 ∧ j = i + 1 := by
  have ha (hi : alternating r i = 1) : FirstReturn (alternating r) i (i+1) := by
    apply adjacent hi
    unfold alternating at *
    split_ifs at * <;> omega
  constructor
  · intro h
    exact ⟨h.1,h.2.unique (ha h.1).2⟩
  · rintro ⟨hi,rfl⟩; exact ha hi

theorem alternating_valid (r : Bool) : ValidRow (alternating r) := by
  unfold ValidRow; simp_rw [alternating_rule]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i; unfold alternating; split_ifs <;> omega
  · intro i hi
    exact ⟨i+1,⟨hi,rfl⟩,fun _ h => h.2⟩
  · intro j hj
    refine ⟨j-1,⟨?_,by omega⟩,fun i hi => by have := hi.2; omega⟩
    unfold alternating at *; split_ifs at * <;> omega
  · rintro i _ ⟨hi,rfl⟩
    unfold alternating at *; split_ifs at * <;> omega
  · rintro a _ c _ ⟨ha,rfl⟩ ⟨hc,rfl⟩ hac hca
    unfold alternating at *; split_ifs at * <;> omega

theorem alternating_all : {j | OriginalConn alternating 0 j} = Set.univ := by
  have step (i : ℤ) : OriginalConn alternating i (i+1) := by
    let r := decide (i%2 = 0)
    refine Relation.EqvGen.rel _ _ ⟨r,(alternating_rule _ _ _).mpr ⟨?_,rfl⟩⟩
    simp only [alternating,r,decide_eq_true_eq]
    split_ifs <;> omega
  ext j; simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
  induction j using Int.inductionOn' (b:=0) with
  | zero => exact Relation.EqvGen.refl _
  | succ j _ ih => exact Relation.EqvGen.trans _ _ _ ih (step j)
  | pred j _ ih =>
    have h := step (j-1)
    rw [sub_add_cancel] at h
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ h)

theorem nonempty_infinite_event :
    ∃ z, (∀ r, ValidRow (z r)) ∧ Set.Infinite {j | OriginalConn z 0 j} := by
  refine ⟨alternating,alternating_valid,?_⟩
  rw [alternating_all]
  exact Set.infinite_univ

/-- The probability of the global existence event is also zero. -/
theorem global_probability_zero :
    originalLaw {z | ∃ i : ℤ, Set.Infinite {j | OriginalConn z i j}} = 0 := by
  have h : ∀ᵐ z ∂originalLaw, ¬∃ i : ℤ, Set.Infinite {j | OriginalConn z i j} := by
    filter_upwards [original_finite] with z hz
    rintro ⟨i,hi⟩
    exact hi (hz i)
  rw [ae_iff] at h
  simpa only [not_not] using h

/-! Same root probability by pushforward, independently of both zero-probability proofs.
Every integer coordinate belongs to {+1,-1} almost surely by the marginal laws. -/
theorem law_component_probability (i : ℤ) :
    originalLaw {z | Set.Infinite {j | OriginalConn z i j}} = law {x | Live x i} := by
  rw [← signs_preserving.measure_preimage (measurable_integer_event i).nullMeasurableSet]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred, originalConn_signs, Live]

theorem law_theta_eq : originalLaw {z | Set.Infinite {j | OriginalConn z 0 j}} = theta :=
  law_component_probability 0

theorem all_coordinates_valid : ∀ᵐ z ∂originalLaw, ∀ (r : Bool) (i : ℤ), z r i = 1 ∨ z r i = -1 := by
  apply ae_all_iff.mpr; intro r
  apply ae_all_iff.mpr; intro i
  have he : MeasurePreserving (fun z : OriginalSample => z r i) originalLaw signLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => signLaw) i).comp
      (measurePreserving_eval_infinitePi (fun _ : Bool => Measure.infinitePi (fun _ : ℤ => signLaw)) r)
  apply he.quasiMeasurePreserving.ae (p:=fun k => k = 1 ∨ k = -1)
  rw [ae_iff]
  simp [signLaw]


end
end Noodle.ModelChecks
