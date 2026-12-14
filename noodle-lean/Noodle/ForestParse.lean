import Noodle.ForestWeights
import Noodle.Chords

/-! The binary representation of a Dyck forest, and its weights on integer sites. -/
namespace Noodle.Forest
open Finset
noncomputable section

variable {w v : Row} {l m r a b c d z : ℤ} {n : ℕ}

theorem dyckInduction {l r : ℤ} {motive : ∀ i j, Dyck w i j → Prop}
    (empty : ∀ i, motive i i (Dyck.refl w i))
    (join : ∀ {i j k} (hc : Chord w i j) (hd : Dyck w (j+1) k),
      motive (i+1) j hc.2.2 → motive (j+1) k hd → motive i k (hc.dyck.append hd))
    (h : Dyck w l r) : motive l r h := by
  rcases h.1.eq_or_lt with he|hl
  · subst r
    exact empty l
  obtain ⟨j,hj,hc,hd⟩ := h.first hl
  have := hc.lt
  exact join hc hd (dyckInduction empty join hc.2.2) (dyckInduction empty join hd)
termination_by (r-l).toNat
decreasing_by all_goals omega

open scoped Classical in
def tree (w : Row) (l r : ℤ) : Bin :=
  if h : ∃ j, j < r ∧ Chord w l j then
    have := h.choose_spec.1
    have := h.choose_spec.2.lt
    .fork l (tree w (l+1) h.choose) (tree w (h.choose+1) r)
  else .tip l
termination_by (r-l).toNat
decreasing_by all_goals omega

@[simp] theorem tree_empty (w : Row) (l : ℤ) : tree w l l = .tip l := by
  rw [tree]
  split
  · next h => have := h.choose_spec.1; have := h.choose_spec.2.lt; omega
  · rfl

theorem tree_fork (hc : Chord w l m) (hd : Dyck w (m+1) r) :
    tree w l r = .fork l (tree w (l+1) m) (tree w (m+1) r) := by
  have := hd.1
  rw [tree]
  split
  · next h =>
      have he := h.choose_spec.2.right_unique hc
      dsimp only
      rw [he]
  · next h => exact (h ⟨m,by omega,hc⟩).elim

theorem tree_eqOn (h : Dyck w l r) (he : ∀ k, l ≤ k → k < r → w k = v k) :
    tree w l r = tree v l r := by
  induction h using dyckInduction with
  | empty i => simp
  | @join i j k hc hd hA hB =>
    have := hc.lt
    have := hd.1
    have hc' : Chord v i j := hc.eqOn fun t ht ht' => he t ht (by omega)
    have hd' : Dyck v (j+1) k := hd.eqOn fun t ht ht' => he t (by omega) ht'
    rw [tree_fork hc hd, tree_fork hc' hd',
      hA (fun t ht ht' => he t (by omega) (by omega)),
      hB (fun t ht ht' => he t (by omega) ht')]

theorem tree_within (h : Dyck w l r) (hl : a ≤ l) (hr : r ≤ b) :
    (tree w l r).within (Icc a b) := by
  induction h using dyckInduction with
  | empty i =>
    rw [tree_empty, Bin.within]
    exact mem_Icc.mpr ⟨hl,hr⟩
  | @join i j k hc hd hA hB =>
    have := hc.lt
    have := hd.1
    rw [tree_fork hc hd, Bin.within]
    exact ⟨mem_Icc.mpr ⟨hl,by omega⟩, hA (by omega) (by omega), hB (by omega) hr⟩

def mesh (a b : ℤ) : ℕ := (b-a).toNat + 1

theorem mesh_pos (a b : ℤ) : 0 < mesh a b := Nat.succ_pos _

theorem tree_leaves (h : Dyck w l r) :
    (tree w l r).leaves ≤ (r-l).toNat + 1 := by
  induction h using dyckInduction with
  | empty i => simp [Bin.leaves]
  | @join i j k hc hd hA hB =>
    have := hc.lt
    have := hd.1
    rw [tree_fork hc hd, Bin.leaves]
    omega

theorem tree_le_mesh (h : Dyck w l r) (hl : a ≤ l) (hr : r ≤ b) :
    (tree w l r).leaves ≤ mesh a b := by
  have := tree_leaves h
  unfold mesh
  omega

theorem leaf_support {t : ℝ} (h : Dyck w l r) (hz : (tree w l r).leaf t z ≠ 0) :
    l ≤ z ∧ z ≤ r ∧ (z = r ∨ w z = false) := by
  induction h using dyckInduction with
  | empty i =>
    have he : z = i := by
      by_contra hn
      simp [Bin.leaf,hn] at hz
    subst z
    exact ⟨le_rfl,le_rfl,Or.inl rfl⟩
  | @join i j k hc hd hA hB =>
    have := hc.lt
    have := hd.1
    rw [tree_fork hc hd, Bin.leaf] at hz
    by_cases hL : (tree w (i+1) j).leaf t z = 0
    · have hR : (tree w (j+1) k).leaf t z ≠ 0 := by
        intro he
        simp [hL,he] at hz
      obtain ⟨h1,h2,h3⟩ := hB hR
      exact ⟨by omega,h2,h3⟩
    obtain ⟨h1,h2,h3⟩ := hA hL
    refine ⟨by omega,by omega,Or.inr ?_⟩
    rcases h3 with rfl|hw
    · exact hc.2.1
    · exact hw

/-- An occurrence of a closing belongs to exactly one top-level tree.
Only the existence part is needed here. -/
theorem covering_tree (h : Dyck w l r) (hl : l ≤ z) (hr : z < r) (hz : w z = false) :
    ∃ b d, Dyck w l b ∧ Chord w b d ∧ Dyck w (d+1) r ∧ b < z ∧ z ≤ d := by
  induction h using dyckInduction with
  | empty i => omega
  | @join i j k hc hd _ hB =>
    by_cases he : z ≤ j
    · have hne : i ≠ z := by intro hf; have hh := hc.1; rw [hf,hz] at hh; contradiction
      exact ⟨i,j,Dyck.refl ..,hc,hd,by omega,he⟩
    obtain ⟨b,d,hpre,hc',hafter,hbz,hzd⟩ := hB (by omega) hr
    exact ⟨b,d,hc.dyck.append hpre,hc',hafter,hbz,hzd⟩


def X (n : ℕ) (w : Row) (l r z : ℤ) : ℝ :=
  avg n (fun t => (tree w l r).leaf t z)

def Y (n : ℕ) (w : Row) (l r z : ℤ) : ℝ :=
  avg n (fun t => (tree w l r).node t z)

theorem X_nonneg (hn : 0 < n) (w : Row) (l r z : ℤ) : 0 ≤ X n w l r z :=
  avg_nonneg hn fun _ ht => Bin.leaf_nonneg _ ht z

theorem Y_nonneg (hn : 0 < n) (w : Row) (l r z : ℤ) : 0 ≤ Y n w l r z :=
  avg_nonneg hn fun _ ht => Bin.node_nonneg _ ht z

theorem X_empty (hn : 0 < n) (w : Row) (l : ℤ) : X n w l l l = 1 := by
  simp [X, Bin.leaf, avg_const hn]

theorem X_support (hn : 0 < n) (h : Dyck w l r) (hz : X n w l r z ≠ 0) :
    l ≤ z ∧ z ≤ r ∧ (z = r ∨ w z = false) := by
  by_contra hbad
  have he : ∀ t, (tree w l r).leaf t z = 0 := by
    intro t
    by_contra hh
    exact hbad (leaf_support h hh)
  simp [X,he,avg_const hn] at hz

theorem X_eqOn (n : ℕ) (z : ℤ) (h : Dyck w l r)
    (he : ∀ k, l ≤ k → k < r → w k = v k) :
    X n w l r z = X n v l r z := by
  unfold X
  rw [tree_eqOn h he]

theorem Y_eqOn (n : ℕ) (z : ℤ) (h : Dyck w l r)
    (he : ∀ k, l ≤ k → k < r → w k = v k) :
    Y n w l r z = Y n v l r z := by
  unfold Y
  rw [tree_eqOn h he]

theorem sum_X (h : Dyck w l r) (hl : a ≤ l) (hr : r ≤ b) :
    1 ≤ ∑ z ∈ Icc a b, X (mesh a b) w l r z := by
  have hw := tree_within h hl hr
  unfold X
  rw [avg_sum]
  simp only [Bin.sum_leaf hw]
  exact ((tree w l r).avg_mass (mesh_pos a b) (tree_le_mesh h hl hr)).1

theorem sum_Y (h : Dyck w l r) (hl : a ≤ l) (hr : r ≤ b) :
    ∑ z ∈ Icc a b, Y (mesh a b) w l r z ≤ 66 := by
  have hw := tree_within h hl hr
  unfold Y
  rw [avg_sum]
  simp only [Bin.sum_node hw]
  exact (tree w l r).avg_nodes (mesh_pos a b) (tree_le_mesh h hl hr)

theorem leaf_left (t : ℝ) (hc : Chord w l m) (hd : Dyck w (m+1) r) (hz : z ≤ m) :
    (tree w l r).leaf t z =
      p * ((tree w (m+1) r).poly t * (tree w (l+1) m).leaf t z) := by
  have he : (tree w (m+1) r).leaf t z = 0 := by
    by_contra hne
    have := (leaf_support hd hne).1
    omega
  rw [tree_fork hc hd, Bin.leaf, he, mul_zero, add_zero]

theorem leaf_right (t : ℝ) (hc : Chord w l m) (hd : Dyck w (m+1) r) (hz : m < z) :
    (tree w l r).leaf t z =
      p * ((tree w (l+1) m).poly t * (tree w (m+1) r).leaf t z) := by
  have he : (tree w (l+1) m).leaf t z = 0 := by
    by_contra hne
    have := (leaf_support hc.2.2 hne).2.1
    omega
  rw [tree_fork hc hd, Bin.leaf, he, mul_zero, zero_add]

theorem leaf_skip {t : ℝ} (ht : Band t) (h : Dyck w l m) (hd : Dyck w m r) (hz : m ≤ z) :
    (tree w l r).leaf t z ≤ p ^ nRoots w l m * (tree w m r).leaf t z := by
  induction h using dyckInduction with
  | empty i => simp
  | @join i j k hc hR _ ih =>
    have := hR.1
    rw [leaf_right t hc (hR.append hd) (by omega), hc.dyck.nRoots_append hR, hc.nRoots,
      pow_add, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Bin.leaf_nonneg _ ht z)
        (Bin.poly_band _ ht).2).trans (ih hd hz)) p_nonneg

theorem X_self (hn : 0 < n) (h : Chord w a c) :
    X n w (a+1) c c ≤ p ^ nKids w a c := by
  rw [nKids_eq, ← avg_const hn (p ^ _)]
  apply avg_mono hn
  intro t ht
  simpa [Bin.leaf] using leaf_skip (z := c) ht h.2.2 (Dyck.refl w c) le_rfl

theorem X_descend (hn : 0 < n) (h : Dyck w (a+1) b) (hc : Chord w b d)
    (hd : Dyck w (d+1) c) (hb : b < z) (hz : z ≤ d) :
    X n w (a+1) c z ≤ (p ^ nKids w a b * p) * X n w (b+1) d z := by
  rw [nKids_eq]
  apply avg_le_mul hn
  intro t ht
  have h1 := leaf_skip ht h (hc.dyck.append hd) hb.le
  rw [leaf_left t hc hd hz] at h1
  refine h1.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Bin.leaf_nonneg _ ht z) (Bin.poly_band _ ht).2)
    (mul_nonneg (pow_nonneg p_nonneg _) p_nonneg)

theorem X_first (hn : 0 < n) (hc : Chord w l m) (hd : Dyck w (m+1) r) (hz : z ≤ m) :
    1/3 * X n w (l+1) m z ≤ X n w l r z := by
  unfold X
  rw [← avg_mul]
  apply avg_mono hn
  intro t ht
  rw [leaf_left t hc hd hz, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Bin.leaf_nonneg _ ht z)
  unfold p
  linarith [(Bin.poly_band (tree w (m+1) r) ht).1]

end
end Noodle.Forest

