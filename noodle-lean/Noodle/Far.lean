import Noodle.Predict
import Noodle.Frozen

/-! Any selected switch that meets a protected window is charged either to a
fixed list or to an actual long chord. These bounds use both endpoint windows. -/
open MeasureTheory Finset Filter
open scoped ENNReal Classical Topology
namespace Noodle
noncomputable section
variable {w u : Row} {i j k a b c d t g : ℤ} {e : Proposal} {x y : Sample} {r : Bool}
variable {P Q : Sample → Prop} {α : Type}

variable {H : Finset ℤ} {J : Finset Proposal}

def liftPair (d : ℤ) (e : Proposal) : Proposal := (e.1+d,e.2+d)
def near (L : ℕ) := (win L) ×ˢ (win L)
def pairsAt (n : ℤ) (L : ℕ) := near L ∪ (near L).image (liftPair n)

theorem test_farChord (r : Bool) (H : Finset ℤ) (J : Finset Proposal) :
    Test (fun x => FarChord H J (x r)) := by
  apply test_ex; intro e
  exact (test_const _).both ((test_const _).both (test_chord r e.1 e.2))

theorem far_vanish (r : Bool) (R : ℕ) :
    Tendsto (fun L => prob (fun x => FarChord (win R) (near L) (x r))) atTop (𝓝 0) := by
  apply prob_vanish (fun _ => test_farChord _ _ _)
  filter_upwards [ae_good] with x hx
  obtain ⟨i,j,hi,hj,hc⟩ := (hx r).cover (-(R:ℤ)) R
  refine eventually_atTop.mpr ⟨i.natAbs+j.natAbs,fun L hL => ?_⟩
  rintro ⟨⟨a,b⟩,ht,hne,hb⟩
  change Chord (x r) a b at hb
  have hab := hb.lt
  change a ∈ win R ∨ b ∈ win R at ht
  simp only [win,mem_Icc] at ht
  have hia : i ≤ a := by
    by_contra hn
    have := hb.no_cross hc (by omega) (by omega)
    omega
  have hbj : b ≤ j := by
    rcases hia.eq_or_lt with h|h
    · subst a; exact le_of_eq (hb.right_unique hc)
    · exact (hc.no_cross hb h (by omega)).le
  exact hne (mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),mem_Icc.mpr (by dsimp; omega)⟩)

theorem far_protected (n : ℤ) (R L : ℕ) (w : Row)
    (h : FarChord (protect n R) (pairsAt n L) w) :
    FarChord (win R) (near L) w ∨ FarChord (win R) (near L) (slide n w) := by
  obtain ⟨e,ht,hn,hc⟩ := h
  by_cases hf : Touch (win R) e
  · exact .inl ⟨e,hf,fun he => hn (mem_union_left _ he),hc⟩
  let f : Proposal := (e.1-n,e.2-n)
  have he : liftPair n f = e := by simp [liftPair,f]
  have ha : Touch (win R) f := by
    simp only [Touch,protect,mem_union,mem_image,f] at ht hf ⊢
    rcases ht with (h|⟨i,hi,hi'⟩)|(h|⟨i,hi,hi'⟩)
    · exact (hf (.inl h)).elim
    · exact .inl (by rw [← hi',add_sub_cancel_right]; exact hi)
    · exact (hf (.inr h)).elim
    · exact .inr (by rw [← hi',add_sub_cancel_right]; exact hi)
  refine .inr ⟨f,ha,fun h => hn (mem_union_right _ (mem_image.mpr ⟨f,h,he⟩)),?_⟩
  simpa only [f,chord_slide,sub_add_cancel] using hc

theorem far_small (r : Bool) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ n : ℤ,
      8 * ((protect n R).card:ℝ) *
        prob (fun x => FarChord (protect n R) (pairsAt n L) (x r)) < ε := by
  let K := 32 * ((win R).card:ℝ)
  have hk : 0 < K := by simp only [K,win_card]; positivity
  obtain ⟨L,hL⟩ := ((far_vanish r R).eventually
    (gt_mem_nhds (div_pos hε hk))).exists
  refine ⟨L,fun n => ?_⟩
  let P (x : Sample) := FarChord (win R) (near L) (x r)
  have hp : Test P := test_farChord _ _ _
  have hb : prob (fun x => FarChord (protect n R) (pairsAt n L) (x r)) ≤ 2 * prob P := by
    rw [two_mul]
    conv_rhs => rhs; rw [← hp.preserved (law_shift n)]
    exact prob_le_add (fun x => far_protected _ _ _ _)
  have h1 := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 8*((protect n R).card:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (protect_size n R) (prob_nonneg P)
  have h3 := (lt_div_iff₀ hk).mp (show prob P < ε/K from hL)
  unfold K at h3
  linarith

end
end Noodle

