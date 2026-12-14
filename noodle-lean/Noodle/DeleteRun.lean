import Noodle.DeleteStep

/-!
Run the finite procedure. First remove alternate labels from left to right.
Then process the labels in reverse order, one maximal batch at a time.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A : Finset ℤ} {C : Finset Row} {U : Row → Finset ℤ} {u : Row → ℝ}
  {a n L R x y s b : ℤ} {k : ℕ}

def node (L : ℤ) (k : ℕ) := L + 2 * k
def label (L : ℤ) (k : ℕ) := node L k + 1

@[simp] theorem node_zero (L : ℤ) : node L 0 = L := by simp [node]

theorem node_succ (L : ℤ) (k : ℕ) : node L (k+1) = label L k + 1 := by
  unfold label node
  omega

theorem node_left (L : ℤ) (k : ℕ) : node L k = label L k - 1 := by
  unfold label
  omega

theorem Next.before_cut (e : Next A x y) (hy : y < s) (b : ℤ) : Next (cut A s b) x y :=
  ⟨mem_cut.mpr ⟨e.left,.inl (e.lt.trans hy)⟩,mem_cut.mpr ⟨e.right,.inl hy⟩,e.lt,
    fun t ht hxt => e.gap t (cut_sub _ _ _ ht) hxt⟩

def Prefix (A : Finset ℤ) (L : ℤ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → Next A (label L j - 1) (label L j + 1)

theorem prepare (hC : ClosedCube C (Icc a n)) (u : Row → ℝ) (hL : a ≤ L)
    (hR : node L k ≤ n) :
    ∃ A : Finset ℤ, A ⊆ Icc a n ∧ Prefix A L k ∧
      (∀ x, node L k ≤ x → x ≤ n → x ∈ A) ∧
      energy C (fun _ => Icc a n) u ≤ energy C (fun _ => A) u +
        ∑ j ∈ range k, price C a n u (label L j) := by
  induction k with
  | zero =>
    refine ⟨Icc a n,Subset.rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim,?_,?_⟩
    · intro x hx hx'
      rw [node_zero] at hx
      exact mem_Icc.mpr ⟨hL.trans hx,hx'⟩
    · simp
  | succ k ih =>
    rw [node_succ] at hR
    have old : node L k ≤ n := by rw [node_left]; omega
    obtain ⟨A,sub,pre,tail,est⟩ := ih old
    let h := label L k
    have first : node L k = h-1 := node_left L k
    have hm : h-1 ∈ A := tail _ (by omega) (by omega)
    have hh : h ∈ A := tail _ (by omega) (by omega)
    have hp : h+1 ∈ A := tail _ (by omega) hR
    refine ⟨cut A h (h+1),Subset.trans (cut_sub ..) sub,?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|e
      · exact cut_jump (Next.consecutive hm hh (by omega)) hp (by omega)
      · apply (pre j e).before_cut
        unfold h label node
        omega
    · intro x hx hx'
      rw [node_succ] at hx
      exact mem_cut.mpr ⟨tail _ (by omega) hx',.inr hx⟩
    · rw [sum_range_succ]
      have step := single_energy hC sub hm hh hp u
      dsimp only [h] at *
      linarith only [step,est]

theorem finish (hC : ClosedCube C (Icc a n)) (hu : ∀ w, |u w| ≤ 1) (hR : node L k ≤ R)
    (aU : Stable (Icc a n) U) (pre : ∀ w, Prefix (U w) L k)
    (cur : ∀ w, node L k ∈ U w) (last : ∀ w, R ∈ U w)
    (term : ∀ w, Terminal w (U w) (node L k) R) :
    ∃ V : Row → Finset ℤ, Stable (Icc a n) V ∧ (∀ w, L ∈ V w) ∧ (∀ w, R ∈ V w) ∧
      (∀ w, Terminal w (V w) L R) ∧
      energy C U u ≤ energy C V u + ∑ j ∈ range k, price C a n u (label L j) := by
  induction k generalizing U with
  | zero =>
    simp only [node_zero] at cur term
    exact ⟨U,aU,cur,last,term,by simp⟩
  | succ k ih =>
    let h := label L k
    rw [node_succ] at hR
    simp only [node_succ] at term
    have e : ∀ w, Next (U w) (h-1) (h+1) := fun w => pre w k (by omega)
    have aV := aU.merged e hR
    have pre' : ∀ w, Prefix (batch U h R w) L k := by
      intro w j hj
      apply (pre w j (by omega)).before_cut
      unfold h label node
      omega
    have cur' : ∀ w, node L k ∈ batch U h R w := by
      intro w
      rw [node_left]
      exact mem_cut.mpr ⟨(e w).left,.inl (e w).lt⟩
    have last' : ∀ w, R ∈ batch U h R w := fun w =>
      mem_cut.mpr ⟨last w,.inr (boundary_round w (e w).right hR).cap⟩
    have term' : ∀ w, Terminal w (batch U h R w) (node L k) R := by
      intro w
      rw [node_left]
      exact (term w).extend (e w) (boundary_round w (e w).right hR)
    have old : node L k ≤ R := by rw [node_left]; omega
    obtain ⟨V,st,lv,rv,qv,est⟩ := ih old aV pre' cur' last' term'
    refine ⟨V,st,lv,rv,qv,?_⟩
    rw [sum_range_succ]
    have step := batch_energy hC hu aU e hR
    dsimp only [h] at *
    linarith only [est,step]

/-- Comparison from the initial cyclic shift to a terminal shift, with
two charges per label. -/
theorem run (hC : ClosedCube C (Icc a n)) (hu : ∀ w, |u w| ≤ 1)
    (hL : a ≤ L) (hR : node L k ≤ n) :
    ∃ V : Row → Finset ℤ, Stable (Icc a n) V ∧ (∀ w, L ∈ V w) ∧
      (∀ w, node L k ∈ V w) ∧ (∀ w, Terminal w (V w) L (node L k)) ∧
      energy C (fun _ => Icc a n) u ≤ energy C V u +
        2 * ∑ j ∈ range k, price C a n u (label L j) := by
  obtain ⟨A,sub,pre,tail,est⟩ := prepare hC u hL hR
  have cur : ∀ _ : Row, node L k ∈ A := fun _ => tail _ le_rfl hR
  obtain ⟨V,st,lv,rv,qv,f⟩ := finish hC hu (le_refl (node L k)) (stable_const sub)
    (fun _ => pre) cur cur (fun w => Terminal.nil w A _)
  exact ⟨V,st,lv,rv,qv,by linarith only [est,f]⟩

end
end Noodle.Deletion
