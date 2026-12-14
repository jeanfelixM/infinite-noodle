import Noodle.DeleteFlow

/-!
Between two consecutive active sites a negative gap is a Dyck word and a
minus, and a positive gap is a plus and a Dyck word. The right-to-left scan
merges a maximal initial string of negative gaps after a positive singleton.
-/
namespace Noodle.Deletion
open Finset
noncomputable section

variable {A I : Finset ℤ} {U : Row → Finset ℤ} {w z : Row} {x y t l h s b c R : ℤ}

def Desc (w : Row) (x y : ℤ) := Dyck w (x+1) (y-1) ∧ w (y-1) = false
def Rise (w : Row) (x y : ℤ) := w (x+1) = true ∧ Dyck w (x+2) y

theorem Desc.dyck (d : Desc w x y) (hx : w x = true) : Dyck w x y := by
  have e : Chord w x (y-1) := ⟨hx,d.2,d.1⟩
  simpa using e.dyck

theorem Desc.inc (d : Desc w x y) : inc w (x+1) y = -1 := by
  have e := inc_succ_right w d.1.1
  rw [sub_add_cancel, d.1.2.1,d.2,sign_false] at e
  exact e

theorem Rise.inc (d : Rise w x y) : inc w (x+1) y = 1 := by
  have := d.2.1
  rw [inc_succ_left w (show x+1<y by omega),d.1,sign_true,
    show x+1+1=x+2 by omega,d.2.2.1,add_zero]

theorem Desc.not_rise (d : Desc w x y) : ¬ Rise w x y := by
  intro e
  have := d.inc
  have := e.inc
  omega

theorem Next.inactive (e : Next A x y) (hx : x < t) (hy : t < y) : t ∉ A :=
  fun ht => hy.not_ge (e.gap t ht hx)

theorem Desc.change (d : Desc w x y) (e : Next A x y)
    (f : ∀ i, i ∉ A → w i = z i) : Desc z x y := by
  have := d.1.1
  refine ⟨d.1.eqOn ?_,?_⟩
  · intro i hi hj
    exact f i (e.inactive (by omega) (by omega))
  · exact (f _ (e.inactive (by omega) (by omega))).symm.trans d.2

/-- Concatenating the primitive Dyck words formed from a plus and a negative gap. -/
theorem dyck_chain {b : ℤ} (hs : s ∈ A) (hb : b ∈ A) (hsb : s ≤ b)
    (gaps : ∀ x y, s ≤ x → y ≤ b → Next A x y → Desc w x y)
    (signs : ∀ x ∈ A, s ≤ x → x < b → w x = true) : Dyck w s b := by
  by_cases e : s = b
  · exact e ▸ Dyck.refl w s
  obtain ⟨t,ht,hst⟩ := exists_prev hs hb (by omega)
  have htb := ht.lt
  exact (dyck_chain hs ht.left hst
    (fun x y hx hy g => gaps x y hx (hy.trans htb.le) g)
    (fun x hx h1 h2 => signs x hx h1 (h2.trans htb))).append
    ((gaps t b hst le_rfl ht).dyck (signs t ht.left hst htb))
termination_by (b-s).toNat
decreasing_by omega

/-- The scan reached b, and the last sign before b may already be a minus. -/
structure Reach (w : Row) (A : Finset ℤ) (s b : ℤ) : Prop where
  left : s ∈ A
  right : b ∈ A
  le : s ≤ b
  gaps : ∀ x y, s ≤ x → y ≤ b → Next A x y → Desc w x y
  signs : ∀ x y, s ≤ x → y < b → Next A x y → w x = true

theorem Reach.nil (w : Row) (hs : s ∈ A) : Reach w A s s := by
  refine ⟨hs,hs,le_rfl,?_,?_⟩
  · intro x y hx hy e
    have := e.lt
    omega
  · intro x y hx hy e
    have := e.lt
    omega

theorem Reach.step (r : Reach w A s b) (e : Next A b c) (d : Desc w b c)
    (p : ∀ x ∈ A, s ≤ x → x < b → w x = true) : Reach w A s c := by
  refine ⟨r.left,e.right,r.le.trans e.lt.le,?_,?_⟩
  · intro x y hx hy g
    by_cases h : y ≤ b
    · exact r.gaps _ _ hx h g
    have hy' := e.gap y g.right (by omega)
    have hx' := e.prior g.left (g.lt.trans_le hy)
    have hx'' := g.prior e.left (by omega)
    rwa [show x=b by omega,show y=c by omega]
  · intro x y hx hy g
    exact p x g.left hx (g.lt.trans_le (e.prior g.right hy))

theorem Reach.earlier (r : Reach w A s b) (ht : t ∈ A) (htb : t < b)
    (hx : x ∈ A) (hsx : s ≤ x) (hxt : x < t) : w x = true := by
  obtain ⟨y,e,hy⟩ := exists_next hx ht hxt
  exact r.signs x y hsx (hy.trans_lt htb) e

/-- A maximal batch. The open label h has already been read, the site h+1
is active. The stop condition inspects no sign at or beyond b except
inside old gaps. -/
structure Round (w : Row) (A : Finset ℤ) (h R b : ℤ) : Prop where
  reach : Reach w A (h+1) b
  cap : b ≤ R
  start : h+1 < b → w h = true
  stop : ∀ y, Next A b y → y ≤ R → w h = true → Desc w b y →
    ∃ t ∈ A, h+1 ≤ t ∧ t < b ∧ w t = false

theorem round_exists (w : Row) (hs : h+1 ∈ A) (hR : h+1 ≤ R) :
    ∃ b, Round w A h R b := by
  classical
  let S := A.filter (fun b => Reach w A (h+1) b ∧ b ≤ R ∧ (h+1 < b → w h = true))
  have hs' : h+1 ∈ S := mem_filter.mpr ⟨hs,Reach.nil w hs,hR,by omega⟩
  have hn : S.Nonempty := ⟨h+1,hs'⟩
  let b := S.max' hn
  obtain ⟨_,r,hb,f⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨b,⟨r,hb,f,?_⟩⟩
  intro y e hy hh d
  by_contra! hneg
  have hp : ∀ x ∈ A, h+1 ≤ x → x < b → w x = true := by
    intro x hx h1 h2
    exact Bool.eq_true_of_not_eq_false (hneg x hx h1 h2)
  have hy' : y ∈ S := mem_filter.mpr ⟨e.right,r.step e d hp,hy,fun _ => hh⟩
  exact e.lt.not_ge (S.le_max' y hy')

theorem Round.max (r : Round w A h R b) (q : Round w A h R c) : c ≤ b := by
  by_contra! e
  obtain ⟨y,g,hy⟩ := exists_next r.reach.right q.reach.right e
  obtain ⟨t,ht,hst,htb,hm⟩ := r.stop y g (hy.trans q.cap)
    (q.start (r.reach.le.trans_lt e)) (q.reach.gaps b y r.reach.le hy g)
  have hplus := q.reach.earlier r.reach.right e ht hst htb
  simp [hm] at hplus

theorem Round.unique (r : Round w A h R b) (q : Round w A h R c) : b = c :=
  le_antisymm (q.max r) (r.max q)

theorem Round.change (r : Round w A h R b) (hh : h ∉ A)
    (f : ∀ i, i ∉ cut A (h+1) b → w i = z i) : Round z A h R b := by
  have f' : ∀ i, i ∉ A → w i = z i :=
    fun i hi => f i (fun g => hi (cut_sub _ _ _ g))
  have g : ∀ i, h+1 ≤ i → i < b → w i = z i :=
    fun i hi hj => f i (fun e => by have := (mem_cut.mp e).2; omega)
  refine ⟨⟨r.reach.left,r.reach.right,r.reach.le,?_,?_⟩,r.cap,?_,?_⟩
  · intro x y hx hy e
    exact (r.reach.gaps x y hx hy e).change e f'
  · intro x y hx hy e
    rw [← g x hx (e.lt.trans hy)]
    exact r.reach.signs x y hx hy e
  · intro e
    exact (f' h hh).symm.trans (r.start e)
  · intro y e hy hz d
    obtain ⟨t,ht,hst,htb,htw⟩ := r.stop _ e hy ((f' h hh).trans hz)
      (d.change e (fun i hi => (f' i hi).symm))
    exact ⟨t,ht,hst,htb,(g _ hst htb).symm.trans htw⟩

open scoped Classical in
def boundary (w : Row) (A : Finset ℤ) (h R : ℤ) : ℤ :=
  if e : ∃ b, Round w A h R b then Classical.choose e else h+1

theorem boundary_round (w : Row) (hs : h+1 ∈ A) (hR : h+1 ≤ R) :
    Round w A h R (boundary w A h R) := by
  rw [boundary,dif_pos (round_exists w hs hR)]
  exact Classical.choose_spec _

def batch (U : Row → Finset ℤ) (h R : ℤ) (w : Row) : Finset ℤ :=
  cut (U w) (h+1) (boundary w (U w) h R)

theorem Stable.batch (a : Stable I U) (hn : ∀ w, h ∉ U w)
    (hs : ∀ w, h+1 ∈ U w) (hR : h+1 ≤ R) : Stable I (batch U h R) := by
  refine ⟨fun w => Subset.trans (cut_sub _ _ _) (a.sub w),?_⟩
  intro w z e
  have f : ∀ i, i ∉ U w → w i = z i := fun i hi => e i (fun g => hi (cut_sub _ _ _ g))
  have r := (boundary_round w (hs w) hR).change (hn w) e
  unfold Deletion.batch
  rw [a.same w z f, (boundary_round z (hs w) hR).unique r]

/-- At the new gap, a positive residual is incompatible with a negative
next gap, by maximality of the batch. -/
theorem Round.gap (r : Round w A h R b) :
    Desc w (h-1) b ∨ (Rise w (h-1) b ∧
      ∀ y, Next A b y → y ≤ R → ¬ Desc w b y) := by
  have rs := r.reach
  by_cases wh : w h = true
  · by_cases hp : ∀ x ∈ A, h+1 ≤ x → x < b → w x = true
    · refine .inr ⟨?_,?_⟩
      · unfold Rise
        rw [sub_add_cancel,show h-1+2=h+1 by omega]
        exact ⟨wh,dyck_chain rs.left rs.right rs.le rs.gaps hp⟩
      · intro y e hy d
        obtain ⟨t,ht,hst,htb,tm⟩ := r.stop y e hy wh d
        simp [hp t ht hst htb] at tm
    · push Not at hp
      obtain ⟨t,ht,hst,htb,tm⟩ := hp
      have g : Next A t b := by
        obtain ⟨y,e,hy⟩ := exists_next ht rs.right htb
        rcases hy.eq_or_lt with he|hl
        · exact he ▸ e
        · exact (tm (rs.signs t y hst hl e)).elim
      have d := rs.gaps t b hst le_rfl g
      have dc : Dyck w (h+1) t := dyck_chain rs.left ht hst
        (fun x y hx hy e => rs.gaps x y hx (hy.trans htb.le) e)
        (fun _ hx h1 h2 => rs.earlier ht htb hx h1 h2)
      have ch : Chord w h t := ⟨wh,Bool.eq_false_of_not_eq_true tm,dc⟩
      left
      unfold Desc
      rw [sub_add_cancel]
      exact ⟨ch.dyck.append d.1,d.2⟩
  · have hb := rs.le
    have e : b = h+1 := by
      by_contra g
      exact wh (r.start (by omega))
    left
    unfold Desc
    rw [e,sub_add_cancel,add_sub_cancel_right]
    exact ⟨Dyck.refl ..,Bool.eq_false_of_not_eq_true wh⟩

/-- A terminal suffix contains no positive gap followed by a negative gap. -/
structure Terminal (w : Row) (A : Finset ℤ) (s R : ℤ) : Prop where
  each : ∀ x y, s ≤ x → y ≤ R → Next A x y → Desc w x y ∨ Rise w x y
  sorted : ∀ x y t, s ≤ x → t ≤ R → Next A x y → Next A y t → Rise w x y → Rise w y t

theorem Terminal.nil (w : Row) (A : Finset ℤ) (R : ℤ) : Terminal w A R R := by
  constructor
  · intro x y hx hy e
    have := e.lt
    omega
  · intro x y t hx ht e f
    have := e.lt.trans f.lt
    omega

theorem Next.after_cut (e : Next (cut A s b) x y) (hx : b ≤ x) : Next A x y :=
  ⟨cut_sub _ _ _ e.left,cut_sub _ _ _ e.right,e.lt,fun t ht hxt =>
    e.gap t (mem_cut.mpr ⟨ht,.inr (hx.trans hxt.le)⟩) hxt⟩

theorem Terminal.extend (q : Terminal w A (h+1) R) (e : Next A (h-1) (h+1))
    (r : Round w A h R b) : Terminal w (cut A (h+1) b) (h-1) R := by
  have j := cut_jump e r.reach.right r.reach.le
  constructor
  · intro x y hx hy f
    rcases hx.eq_or_lt with hl|hl
    · subst x
      rw [j.unique f |>.symm]
      exact r.gap.imp_right And.left
    · have hbx := j.gap x f.left hl
      exact q.each _ _ (r.reach.le.trans hbx) hy (f.after_cut hbx)
  · intro x y t hx ht f g p
    have hby := j.gap y g.left (hx.trans_lt f.lt)
    have g' := g.after_cut hby
    rcases hx.eq_or_lt with hl|hl
    · subst x
      have ey := f.unique j
      subst y
      have hstop := (r.gap.resolve_left (fun d => d.not_rise p)).2
      exact (q.each _ _ r.reach.le ht g').resolve_left (hstop _ g' ht)
    · have hbx := j.gap x f.left hl
      exact q.sorted _ _ _ (r.reach.le.trans hbx) ht (f.after_cut hbx) g' p

end
end Noodle.Deletion
