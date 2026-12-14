import Noodle.AnchorInterface
import Noodle.OrderBasic

/-!
The anchor at either spatial infinity leaves every finite set. In particular
it leaves the finite intrinsic interval between any two fixed live sites.
This suffices even if a spatial direction visits both ends of the double ray.
-/
namespace Noodle
noncomputable section
open scoped Classical
variable {x y : Sample} {a b i : ℤ}

theorem Roams.anchor_avoids (rx : Roams x) {S : Set ℤ} (hs : S.Finite) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → anchor x n ∉ S ∧ anchor x (-(n : ℤ)) ∉ S := by
  obtain ⟨upper,hu⟩ := hs.bddAbove
  obtain ⟨lower,hl⟩ := hs.bddBelow
  obtain ⟨j,hj,hj'⟩ := rx.2 (lower-1)
  refine ⟨(upper+1).toNat + (-j).toNat,?_⟩
  intro n hn
  constructor
  · intro h
    have le : anchor x n ≤ upper := hu h
    have := rx.anchor_ge n
    omega
  · intro h
    have ge : lower ≤ anchor x (-(n : ℤ)) := hl h
    have := rx.anchor_le (show -(n : ℤ) ≤ j by omega) hj'
    omega

theorem anchors_equal (rx : Roams x) (ry : Roams y)
    (hx : Live y (anchor x i)) (hy : Live x (anchor y i)) :
    anchor x i = anchor y i :=
  le_antisymm (rx.anchor_le (ry.anchor_ge i) hy) (ry.anchor_le (rx.anchor_ge i) hx)

theorem anchors_eventually_equal (rx : Roams x) (ry : Roams y)
    (fin : Set.Finite {k | ¬ (Live x k ↔ Live y k)}) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      anchor x n = anchor y n ∧ anchor x (-(n : ℤ)) = anchor y (-(n : ℤ)) := by
  obtain ⟨A,ha⟩ := rx.anchor_avoids fin
  obtain ⟨B,hb⟩ := ry.anchor_avoids fin
  have eq (i : ℤ) (hx : ¬ ¬ (Live x (anchor x i) ↔ Live y (anchor x i)))
      (hy : ¬ ¬ (Live x (anchor y i) ↔ Live y (anchor y i))) : anchor x i = anchor y i :=
    anchors_equal rx ry ((not_not.mp hx).mp (rx.live_anchor i))
      ((not_not.mp hy).mpr (ry.live_anchor i))
  refine ⟨max A B,?_⟩
  intro n hn
  obtain ⟨hp,hm⟩ := ha n (by omega)
  obtain ⟨hp',hm'⟩ := hb n (by omega)
  exact ⟨eq n hp hp',eq _ hm hm'⟩

/-- Only sites between the two reference points can distinguish them. -/
theorem finite_order_disagreement (hx : Good x) (ux : UniquePath x)
    (ha : Live x a) (hb : Live x b) :
    Set.Finite {k | Live x k ∧ ¬ (Before x a k ↔ Before x b k)} := by
  apply ((Before.between hx ha b).union (Before.between hx hb a)).subset
  rintro k ⟨hk,ne⟩
  by_contra e
  apply ne
  constructor
  · intro hak
    exact (Before.total hx (ux _ _ hb hk)).resolve_right (fun hkb => e (.inl ⟨hak,hkb⟩))
  · intro hbk
    exact (Before.total hx (ux _ _ ha hk)).resolve_right (fun hka => e (.inr ⟨hbk,hka⟩))

theorem before_anchor_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (ha : Live x a) (hb : Live x b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Before x a (anchor x n) ↔ Before x b (anchor x n)) ∧
      (Before x a (anchor x (-(n : ℤ))) ↔ Before x b (anchor x (-(n : ℤ)))) := by
  obtain ⟨N,far⟩ := rx.anchor_avoids (finite_order_disagreement hx ux ha hb)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hp,hm⟩ := far n hn
  exact ⟨Classical.byContradiction (fun h => hp ⟨rx.live_anchor _,h⟩),
    Classical.byContradiction (fun h => hm ⟨rx.live_anchor _,h⟩)⟩

theorem compAt_fixed_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (a b : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      compAt x a n = compAt x b n ∧ compAt x a (-(n : ℤ)) = compAt x b (-(n : ℤ)) := by
  obtain ⟨N,g⟩ := before_anchor_eventually hx ux rx (rx.live_anchor a) (rx.live_anchor b)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hp,hm⟩ := g n hn
  simp only [compAt,hp,hm,and_self]

theorem compAt_succ_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (a : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      compAt x a n = compAt x (a+1) n ∧
      compAt x a (-(n : ℤ)) = compAt x (a+1) (-(n : ℤ)) :=
  compAt_fixed_eventually hx ux rx a (a+1)

/-- Agreement off a finite set and preservation of the order on common
live sites suffice, even when the near anchors in x and y differ. -/
theorem compAt_agree_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (hy : Good y) (uy : UniquePath y) (ry : Roams y)
    (fin : Set.Finite {k | ¬ (Live x k ↔ Live y k)})
    (order : ∀ i j, Live x i → Live x j → Live y i → Live y j →
      (Before x i j ↔ Before y i j)) (a : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      compAt x a n = compAt y a n ∧ compAt x a (-(n : ℤ)) = compAt y a (-(n : ℤ)) := by
  obtain ⟨B,common⟩ := anchors_eventually_equal rx ry fin
  obtain ⟨X,hX⟩ := compAt_fixed_eventually hx ux rx a B
  obtain ⟨Y,hY⟩ := compAt_fixed_eventually hy uy ry B a
  have eq (i : ℤ) (g : anchor x i = anchor y i) : compAt x B i = compAt y B i := by
    have e := (common B le_rfl).1
    have f := order _ _ (rx.live_anchor B) (rx.live_anchor i)
      (e.symm ▸ ry.live_anchor B) (g.symm ▸ ry.live_anchor i)
    simp only [compAt,f]
    rw [e,g]
  refine ⟨max B (max X Y),?_⟩
  intro n hn
  obtain ⟨hp,hm⟩ := common n (by omega)
  obtain ⟨xp,xm⟩ := hX n (by omega)
  obtain ⟨yp,ym⟩ := hY n (by omega)
  exact ⟨xp.trans ((eq n hp).trans yp),xm.trans ((eq _ hm).trans ym)⟩

end
end Noodle
