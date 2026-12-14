import Noodle.Chords
import Noodle.DeleteTerminal

/-!
One-sided excursions supply all matches. The excursions immediately to
the left and right of a matched word supply its parent.
-/
namespace Noodle
open Finset
variable {w : Row} {s L R : ℤ}

theorem Deletion.RightTrip.first_drop (h : Deletion.RightTrip w s R 0) :
    ∃ j, j < R ∧ Dyck w s j ∧ w j = false := by
  obtain ⟨t,hst,htr,ht⟩ := h
  rw [neg_zero] at ht
  have st : s < t := by
    rcases hst.eq_or_lt with e|e
    · simp [e] at ht
    · exact e
  let S := (Ico s t).filter (fun j => inc w s (j+1) < 0)
  have hn : S.Nonempty :=
    ⟨t-1,mem_filter.mpr ⟨mem_Ico.mpr (by omega),by rwa [sub_add_cancel]⟩⟩
  let j := S.min' hn
  obtain ⟨hj,d⟩ := mem_filter.mp (show j ∈ S from S.min'_mem hn)
  obtain ⟨hsj,hjt⟩ := mem_Ico.mp hj
  have pre : ∀ i, s ≤ i → i ≤ j → 0 ≤ inc w s i := by
    intro i hi hi'
    rcases hi.eq_or_lt with e|e
    · simp [e]
    by_contra! hneg
    have him : i-1 ∈ S := mem_filter.mpr ⟨mem_Ico.mpr (by omega),by rwa [sub_add_cancel]⟩
    have : j ≤ i-1 := S.min'_le _ him
    omega
  have h0 := pre j hsj le_rfl
  rw [inc_succ_right w hsj] at d
  have := Deletion.sign_bounds (w j)
  refine ⟨j,hjt.trans_le htr,⟨hsj,by omega,pre⟩,?_⟩
  cases e : w j
  · rfl
  · rw [e,sign_true] at d
    omega

theorem Deletion.LeftTrip.last_rise (h : Deletion.LeftTrip w s L 0) :
    ∃ i, L < i ∧ w i = true ∧ Dyck w (i+1) s := by
  obtain ⟨t,hlt,hts,ht⟩ := h
  let S := (Icc t s).filter (fun i => 0 < inc w i s)
  have hn : S.Nonempty := ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hts⟩,ht⟩⟩
  let i := S.max' hn
  obtain ⟨hi,d⟩ := mem_filter.mp (show i ∈ S from S.max'_mem hn)
  obtain ⟨hti,his⟩ := mem_Icc.mp hi
  have is : i < s := by
    rcases his.eq_or_lt with e|e
    · simp [e] at d
    · exact e
  have post : ∀ j, i+1 ≤ j → j ≤ s → inc w j s ≤ 0 := by
    intro j hj hj'
    by_contra! hpos
    have hjm : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr (by omega),hpos⟩
    have : j ≤ i := S.le_max' _ hjm
    omega
  have h0 := post (i+1) le_rfl (by omega)
  rw [inc_succ_left w is] at d
  have := Deletion.sign_bounds (w i)
  have hz : inc w (i+1) s = 0 := by omega
  refine ⟨i,hlt.trans_le hti,?_,⟨by omega,hz,?_⟩⟩
  · cases e : w i
    · rw [e,sign_false] at d
      omega
    · rfl
  · intro j hj hj'
    have h := post j hj hj'
    rw [inc_split w hj hj'] at hz
    omega

theorem goodRow_of_trips {w : Row}
    (hr : ∀ s : ℤ, ∃ R : ℤ, Deletion.RightTrip w s R 0)
    (hl : ∀ s : ℤ, ∃ L : ℤ, Deletion.LeftTrip w s L 0) : GoodRow w := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨_,trip⟩ := hr (a+1)
    obtain ⟨b,_,d,hb⟩ := trip.first_drop
    exact ⟨b,ha,hb,d⟩
  · intro b hb
    obtain ⟨_,trip⟩ := hl b
    obtain ⟨a,_,ha,d⟩ := trip.last_rise
    exact ⟨a,ha,hb,d⟩
  · intro a b g
    obtain ⟨_,left⟩ := hl a
    obtain ⟨_,right⟩ := hr (b+1)
    obtain ⟨i,_,hi,di⟩ := left.last_rise
    obtain ⟨j,_,dj,hj⟩ := right.first_drop
    have := di.1
    have := dj.1
    have := g.lt
    exact ⟨i,j,⟨hi,hj,(di.append g.dyck).append dj⟩,
      mem_kids.mpr ⟨by omega,by omega,g.1,di⟩⟩

end Noodle
