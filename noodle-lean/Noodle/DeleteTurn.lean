import Noodle.DeleteRep

/-!
Input and output comparison pairs undergo the same one-step rotation. The
first minus may move, but flipping that minus produces the same marked word.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A I : Finset ℤ} {w z z' : Row} {out : Bool} {a p c h b t R i x : ℤ}

def Slot (A : Finset ℤ) (a c x : ℤ) := x ∈ A ∧ a ≤ x ∧ x ≤ c

def FirstMinus (z : Row) (A : Finset ℤ) (a c i : ℤ) :=
  Slot A a c i ∧ z i = false ∧ ∀ x ∈ A, a ≤ x → x < i → z x = true

/-- All slots except possibly the last two are initially positive. Rotate
their signs one step right, keeping the sites between slots fixed. -/
structure Turn (A : Finset ℤ) (a p c : ℤ) (z z' : Row) : Prop where
  active : a ∈ A
  le : a ≤ p
  last : Next A p c
  fixed : ∀ x, ¬ Slot A a c x → z x = z' x
  before : ∀ x ∈ A, a ≤ x → x < p → z x = true
  after : ∀ x ∈ A, a < x → x ≤ p → z' x = true
  front : z' a = z c
  back : z' c = z p

theorem Turn.original (e : Turn A a p c z z') (r : Slot A a c x) :
    z x = if x = c then z c else if x = p then z p else true := by
  by_cases f : x = c
  · simp [f]
  by_cases g : x = p
  · rw [if_neg f,if_pos g,g]
  rw [if_neg f,if_neg g]
  exact e.before x r.1 r.2.1 (lt_of_le_of_ne (e.last.prior r.1 (lt_of_le_of_ne r.2.2 f)) g)

theorem Turn.rotated (e : Turn A a p c z z') (r : Slot A a c x) :
    z' x = if x = c then z p else if x = a then z c else true := by
  by_cases f : x = c
  · simp [f,e.back]
  by_cases g : x = a
  · rw [if_neg f,if_pos g,g,e.front]
  rw [if_neg f,if_neg g]
  exact e.after x r.1 (lt_of_le_of_ne r.2.1 (Ne.symm g)) (e.last.prior r.1 (lt_of_le_of_ne r.2.2 f))

theorem Turn.first (e : Turn A a p c z z') (f : z p = false ∨ z c = false) :
    FirstMinus z A a c (if z p then c else p) := by
  split
  next hp =>
    have hc := f.resolve_left (by simp [hp])
    refine ⟨⟨e.last.right,e.le.trans e.last.lt.le,le_rfl⟩,hc,?_⟩
    intro x hx ha hxc
    rw [e.original ⟨hx,ha,hxc.le⟩,if_neg hxc.ne,hp,ite_self]
  next hp =>
    exact ⟨⟨e.last.left,e.le,e.last.lt.le⟩,Bool.eq_false_of_not_eq_true hp,e.before⟩

theorem Turn.next_first (e : Turn A a p c z z') (f : z p = false ∨ z c = false) :
    FirstMinus z' A a c (if z c then c else a) := by
  split
  next hc =>
    have hp := f.resolve_right (by simp [hc])
    refine ⟨⟨e.last.right,e.le.trans e.last.lt.le,le_rfl⟩,e.back.trans hp,?_⟩
    intro x hx ha hxc
    rw [e.rotated ⟨hx,ha,hxc.le⟩,if_neg hxc.ne,hc,ite_self]
  next hc =>
    exact ⟨⟨e.active,le_rfl,e.le.trans e.last.lt.le⟩,e.front.trans (Bool.eq_false_of_not_eq_true hc),
      fun _ _ f g => (g.not_ge f).elim⟩

theorem Turn.marked (e : Turn A a p c z z') (f : z p = false ∨ z c = false) :
    flip z (if z p then c else p) = flip z' (if z c then c else a) := by
  have hi := e.first f
  have hj := e.next_first f
  funext x
  rw [flip_apply,flip_apply,hi.2.1,hj.2.1]
  by_cases r : Slot A a c x
  · rw [e.original r,e.rotated r]
    have hpc := e.last.lt
    have hac := e.le.trans_lt hpc
    by_cases hxc : x = c
    · subst x
      cases hp : z p <;> cases hc : z c <;> simp [hpc.ne',hac.ne']
    · cases hp : z p <;> cases hc : z c <;> simp [hxc]
  · have ri : x ≠ (if z p then c else p) := fun g => r (g.symm ▸ hi.1)
    have rj : x ≠ (if z c then c else a) := fun g => r (g.symm ▸ hj.1)
    rw [if_neg ri,if_neg rj,e.fixed x r]

/-- Every gap between candidates, except the optional initial gap, has
the same negative word in all assignments on the active sites. -/
structure Track (w : Row) (A : Finset ℤ) (h : ℤ) (out : Bool) (a c : ℤ) : Prop where
  pos : w h = true
  gone : h ∉ A
  origin : h+1 ∈ A
  mode : (out = false ∧ a = h+1) ∨ (out = true ∧ a = h-1)
  gaps : ∀ x y, h+1 ≤ x → y ≤ c → Next A x y → Desc w x y

theorem Track.mark (r : Track w A h out a c) (ha : a ∈ A)
    (f : ∀ x, x ∉ A → w x = z x) (q : FirstMinus z A a c i) : Mark z h out i := by
  obtain ⟨⟨hi,h1,h2⟩,hm,hp⟩ := q
  refine ⟨(f h r.gone).symm.trans r.pos,hm,?_⟩
  by_cases e : i = h-1
  · left
    refine ⟨?_,e⟩
    rcases r.mode with m|m
    · have := m.2
      omega
    · exact m.1
  have ne : i ≠ h := fun g => r.gone (g ▸ hi)
  have hlo : h-1 ≤ a := by rcases r.mode with ⟨_,m⟩|⟨_,m⟩ <;> omega
  have hhi : a ≤ h+1 := by rcases r.mode with ⟨_,m⟩|⟨_,m⟩ <;> omega
  right
  refine ⟨?_,dyck_chain r.origin hi (by omega) ?_ ?_⟩
  · intro ho
    have ea := (r.mode.resolve_left (by simp [ho])).2
    rw [← ea]
    exact hp a ha le_rfl (by omega)
  · intro x y hx hy g
    exact (r.gaps x y hx (hy.trans h2) g).change g f
  · intro x hx hx' hxi
    exact hp x hx (hhi.trans hx') hxi

theorem Turn.rep_eq (e : Turn A a p c z z') (sub : A ⊆ I) (r : Track w A h out a c)
    (f : ∀ x, x ∉ A → w x = z x) (u : Row → ℝ) :
    rep I u h out z = rep I u h out z' := by
  by_cases g : z p = false ∨ z c = false
  · have m := e.first g
    have m' := e.next_first g
    have f' : ∀ x, x ∉ A → w x = z' x :=
      fun x hx => (f x hx).trans (e.fixed x (fun v => hx v.1))
    exact rep_match (sub m.1.1) (sub m'.1.1) (r.mark e.active f m) (r.mark e.active f' m')
      (e.marked g)
  · have eq : z = z' := by
      funext x
      by_cases q : Slot A a c x
      · have hp := Bool.eq_true_of_not_eq_false (fun h => g (.inl h))
        have hc := Bool.eq_true_of_not_eq_false (fun h => g (.inr h))
        rw [e.original q,e.rotated q,hp,hc,ite_self,ite_self,ite_self,ite_self]
      · exact e.fixed x q
    rw [eq]

theorem Round.turn_in (r : Round w A h R b) (e : Next A (h-1) (h+1))
    (tlast : Next A t b) (hst : h+1 ≤ t)
    (f : cycle A z = cycle (cut A (h+1) b) w) : Turn A (h+1) t b w z := by
  have htb := tlast.lt
  refine ⟨e.right,hst,tlast,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (cut_input_eq r.reach.right _ f).symm
    unfold Slot at hx
    by_cases hm : x ∈ A
    · have k : ¬ (h+1 ≤ x ∧ x ≤ b) := fun v => hx ⟨hm,v⟩
      exact .inr (by omega)
    · exact .inl hm
  · intro x hx hs he
    exact r.reach.earlier tlast.left htb hx hs he
  · intro x hx hs he
    obtain ⟨y,g,hy⟩ := exists_prev e.right hx hs
    have hyt := g.lt.trans_le he
    rw [← g.cycle z,f,cut_deleted hy (hyt.trans htb)]
    exact r.reach.earlier tlast.left htb g.left hy hyt
  · rw [← e.cycle z,f,(cut_jump e r.reach.right r.reach.le).cycle]
  · rw [← tlast.cycle z,f,cut_deleted hst htb]

theorem Round.turn_out (r : Round w A h R b) (e : Next A (h-1) (h+1))
    (tlast : Next A t b) (hst : h+1 ≤ t) (g : Next A p t) (hp : h-1 ≤ p) :
    Turn A (h-1) p t (cycle A w) (cycle (cut A (h+1) b) w) := by
  have htb := tlast.lt
  have hpt := g.lt
  refine ⟨e.left,hp,g,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply cut_output_eq e
    unfold Slot at hx
    by_cases hm : x ∈ A
    · by_cases h : x < h-1
      · exact .inr (.inl h)
      · exact .inr (.inr (tlast.gap x hm (lt_of_not_ge (fun g => hx ⟨hm,le_of_not_gt h,g⟩))))
    · exact .inl hm
  · intro x hx hs he
    obtain ⟨y,d,hy⟩ := exists_next hx g.left he
    have hy' := e.gap y d.right (hs.trans_lt d.lt)
    rw [d.cycle]
    exact r.reach.earlier tlast.left htb d.right hy' (hy.trans_lt hpt)
  · intro x hx hs he
    have hx' := e.gap x hx hs
    have hxt := he.trans_lt hpt
    rw [cut_deleted hx' (hxt.trans htb)]
    exact r.reach.earlier tlast.left htb hx hx' hxt
  · rw [(cut_jump e r.reach.right r.reach.le).cycle,tlast.cycle]
  · rw [cut_deleted hst htb,g.cycle]

theorem Round.input (r : Round w A h R b) (e : Next A (h-1) (h+1)) (sub : A ⊆ I)
    (f : cycle A z = cycle (cut A (h+1) b) w) (u : Row → ℝ) :
    rep I u h false z = rep I u h false w := by
  rcases r.reach.le.eq_or_lt with eq|lt
  · rw [← eq,cut_nil] at f
    rw [cycle_inj A f]
  obtain ⟨t,tlast,hst⟩ := exists_prev e.right r.reach.right lt
  have tr : Track w A h false (h+1) b :=
    ⟨r.start lt,e.inactive (by omega) (by omega),e.right,.inl ⟨rfl,rfl⟩,r.reach.gaps⟩
  exact ((r.turn_in e tlast hst f).rep_eq sub tr (fun _ _ => rfl) u).symm

theorem Round.output (r : Round w A h R b) (e : Next A (h-1) (h+1)) (sub : A ⊆ I)
    (u : Row → ℝ) :
    rep I u h true (cycle A w) = rep I u h true (cycle (cut A (h+1) b) w) := by
  rcases r.reach.le.eq_or_lt with eq|lt
  · rw [← eq,cut_nil]
  obtain ⟨t,tlast,hst⟩ := exists_prev e.right r.reach.right lt
  obtain ⟨p,g,hp⟩ := exists_prev e.left tlast.left (by omega)
  have tr : Track w A h true (h-1) t :=
    ⟨r.start lt,e.inactive (by omega) (by omega),e.right,.inr ⟨rfl,rfl⟩,
      fun x y hx hy v => r.reach.gaps x y hx (hy.trans tlast.lt.le) v⟩
  exact (r.turn_out e tlast hst g hp).rep_eq sub tr
    (fun _ hx => (cycle_fixed hx w).symm) u

end
end Noodle.Deletion
