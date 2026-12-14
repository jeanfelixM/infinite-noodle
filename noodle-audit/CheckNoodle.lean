import Lean4Lean.Replay

/- Standalone executable for checking one theorem and all its dependencies.
   It is compiled against the external Lean4Lean implementation. It is not
   part of the proof project. No Noodle module is imported at compile time. -/
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := `Noodle
  let target := `Noodle.stationary_noodle
  Lean.withImportModules #[mod] {} (trustLevel := 0) fun env => do
    let some (.thmInfo expected) := env.checked.get.find? target
      | throw (IO.userError "the theorem is missing")
    let ctx : Lean4Lean.Replay.Context := { newConstants := env.constants.map₁ }
    let (n, checked) ← Lean4Lean.Replay.replay ctx (.empty mod (stage₁ := false)) (some target)
    let some (.thmInfo actual) := checked.find? target
      | throw (IO.userError "the theorem was not replayed")
    unless expected.type == actual.type && expected.value == actual.value &&
        expected.levelParams == actual.levelParams do
      throw (IO.userError "changed theorem after replay")
    IO.println s!"Lean4Lean replayed {n} declarations for {target}, including its proof."

