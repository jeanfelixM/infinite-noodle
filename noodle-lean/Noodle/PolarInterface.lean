import Noodle.WeightInterface

/-! Increasing paths of unfrozen exchanges in a switch family. -/
namespace Noodle
open Finset

def Upward (S : Row → Finset Proposal) (Frozen : Proposal → Prop) (w z : Row) : Prop :=
  Relation.ReflTransGen (fun v v' => ∃ e ∈ S v,
    ¬ Frozen e ∧ v e.1 = false ∧ v' = exch v e.1 e.2) w z

end Noodle
