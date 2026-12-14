import Noodle.ForestParse

/-! Reversing the change of forests.

In a string F − B − C, turn one closing of F (or its next minus)
into a plus. The resulting Dyck forest identifies the selected label
as an internal vertex. The two extra factors in the product account
for the two forests B and C that enter along the selected path.
-/
namespace Noodle.Forest
open Finset
noncomputable section

variable {w v : Row} {l m k r a b z : ℤ} {n : ℕ}

namespace Bin
variable {t : ℝ} (A B : Bin) (i z : ℤ)

theorem node_root (ht : Band t) : 1 ≤ (fork i A B).node t i := by
  rw [node, if_pos rfl]
  exact le_add_of_nonneg_right (mul_nonneg p_nonneg
    (add_nonneg (mul_nonneg (B.poly_nonneg ht) (A.node_nonneg ht i))
      (mul_nonneg (A.poly_nonneg ht) (B.node_nonneg ht i))))

theorem node_left (ht : Band t) :
    p * (B.poly t * A.node t z) ≤ (fork i A B).node t z := by
  rw [node]
  refine le_trans ?_ (le_add_of_nonneg_left (by split <;> norm_num))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (A.poly_nonneg ht) (B.node_nonneg ht z))) p_nonneg

theorem node_right (ht : Band t) :
    p * (A.poly t * B.node t z) ≤ (fork i A B).node t z := by
  rw [node]
  refine le_trans ?_ (le_add_of_nonneg_left (by split <;> norm_num))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (B.poly_nonneg ht) (A.node_nonneg ht z))) p_nonneg

end Bin

theorem shuffle_raw (hF : Dyck w l m)
    (hm : w m = false) (hB : Dyck w (m+1) k) (hk : w k = false)
    (hC : Dyck w (k+1) r) (hlz : l ≤ z) (hzm : z ≤ m)
    (hz : w z = false) (hz' : v z = true)
    (he : ∀ i, l ≤ i → i < r → i ≠ z → w i = v i) :
    Dyck v l r ∧ ∀ t, Band t →
      (tree w l m).leaf t z * (tree w (m+1) k).poly t * (tree w (k+1) r).poly t ≤
      (tree v l r).node t z := by
  induction hF using dyckInduction generalizing k r with
  | empty i =>
    have := hB.1
    have := hC.1
    have hi : z = i := by omega
    subst z
    have hB' : Dyck v (i+1) k := hB.eqOn fun j hj hj' => he j (by omega) (by omega) (by omega)
    have hC' : Dyck v (k+1) r := hC.eqOn fun j hj hj' => he j (by omega) hj' (by omega)
    have hc : Chord v i k := ⟨hz', (he k (by omega) (by omega) (by omega)).symm.trans hk,hB'⟩
    refine ⟨hc.dyck.append hC',?_⟩
    intro t ht
    rw [tree_empty, Bin.leaf, if_pos rfl, one_mul, tree_fork hc hC']
    exact (mul_le_one₀ (Bin.poly_band _ ht).2 (Bin.poly_nonneg _ ht)
      (Bin.poly_band _ ht).2).trans (Bin.node_root _ _ i ht)
  | @join i j m hc hR hAih hRih =>
    have := hc.lt
    have := hR.1
    have := hB.1
    have := hC.1
    have hiz : i ≠ z := by
      intro hi
      have hh := hc.1
      rw [hi,hz] at hh
      contradiction
    rcases le_or_gt z j with hzj|hjz
    · obtain ⟨hA',hbound⟩ := hAih hc.2.1 hR hm hB (by omega) hzj
        (fun s hs hs' hn => he s (by omega) (by omega) hn)
      have hCeq : ∀ s, k+1 ≤ s → s < r → w s = v s :=
        fun s hs hs' => he s (by omega) hs' (by omega)
      have hc' : Chord v i k :=
        ⟨(he i le_rfl (by omega) hiz).symm.trans hc.1,
          (he k (by omega) (by omega) (by omega)).symm.trans hk, hA'⟩
      have hC' := hC.eqOn hCeq
      refine ⟨hc'.dyck.append hC',?_⟩
      intro t ht
      rw [tree_fork hc' hC', leaf_left t hc hR hzj, tree_eqOn hC hCeq]
      apply le_trans _ (Bin.node_left _ _ _ _ ht)
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound t ht) (Bin.poly_nonneg _ ht)) p_nonneg)
      exact le_of_eq (by ring)
    · obtain ⟨hR',hbound⟩ := hRih hm hB hk hC (by omega) hzm
        (fun s hs hs' hn => he s (by omega) hs' hn)
      have hc' : Chord v i j := hc.eqOn fun s hs hs' => he s hs (by omega) (by omega)
      have hAeq : ∀ s, i+1 ≤ s → s < j → w s = v s :=
        fun s hs hs' => he s (by omega) (by omega) (by omega)
      refine ⟨hc'.dyck.append hR',?_⟩
      intro t ht
      rw [tree_fork hc' hR', leaf_right t hc hR hjz, tree_eqOn hc.2.2 hAeq]
      apply le_trans _ (Bin.node_right _ _ _ _ ht)
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound t ht) (Bin.poly_nonneg _ ht)) p_nonneg)
      exact le_of_eq (by ring)


/-- The extra forests each cost at most a factor of two. -/
theorem shuffle (hn : 0 < n) (ha : w a = true) (hal : a < l) (hF : Dyck w l m)
    (hm : w m = false) (hB : Dyck w (m+1) k) (hk : w k = false)
    (hC : Dyck w (k+1) r) (hlz : l ≤ z) (hzm : z ≤ m) (hz : w z = false) :
    Dyck (exch w a z) l r ∧ X n w l m z ≤ 4 * Y n (exch w a z) l r z := by
  obtain ⟨hd,hb⟩ := shuffle_raw hF hm hB hk hC hlz hzm hz
    ((exch_right w a z).trans ha)
    (fun s hs _ hs' => (exch_of_ne w (by omega : s ≠ a) hs').symm)
  refine ⟨hd,avg_le_mul hn ?_⟩
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left ((tree w (m+1) k).poly_band ht).1
    ((tree w l m).leaf_nonneg ht z)
  have h2 := mul_le_mul_of_nonneg_left ((tree w (k+1) r).poly_band ht).1
    (mul_nonneg ((tree w l m).leaf_nonneg ht z) ((tree w (m+1) k).poly_nonneg ht))
  linarith only [h1,h2,hb t ht]

/-- At fixed output there is a uniform bound after summing over all possible
marked sites, even when the two extra forests vary with the site. -/
theorem inverse_sum (h : Dyck w l r) (hl : a ≤ l) (hr : r ≤ b)
    {f : ℤ → ℝ} (hf : ∀ z ∈ Icc a b, f z ≤ 4 * Y (mesh a b) w l r z) :
    ∑ z ∈ Icc a b, f z ≤ 264 := by
  apply (sum_le_sum hf).trans
  rw [← mul_sum]
  linarith [sum_Y h hl hr]

end
end Noodle.Forest

