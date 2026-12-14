import Noodle.Order
import Noodle.AnchorShift

/-! Comparing a fixed anchor with a distant anchor is eventually unaffected
by one active switch, in both spatial directions. -/
namespace Noodle
variable {x y : Sample} {e : Proposal} {r : Bool}

theorem compAt_switch_eventually (hx : Good x) (ux : UniquePath x) (rx : Roams x)
    (hy : Good y) (uy : UniquePath y) (ry : Roams y)
    (he : Active (x r) e) (hey : y = setRow x r (exch (x r) e.1 e.2)) (a : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      compAt x a n = compAt y a n ∧ compAt x a (-(n : ℤ)) = compAt y a (-(n : ℤ)) :=
  compAt_agree_eventually hx ux rx hy uy ry (finite_change hx ux hy uy he hey)
    (fun _ _ => Before.switch hx ux hy uy he hey) a

end Noodle
