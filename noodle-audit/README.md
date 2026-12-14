# Cross-checking the stationary noodle theorem

The [proof project](../noodle-lean/README.md) is sufficient to verify the theorem with Lean 4.33.1. The checks here allow an independent comparison of **what** was proved and several further checks of the proof object. They are separate from the proof project's import graph.

## Results

* [The exact target](external-target.lean.in) imports only two Mathlib modules. Its declaration is a challenge to be discharged by the solution. Only this separate file declares an obligation as an axiom. It is never imported when compiling the solution. The proof uses the three ordinary axioms `propext`, `Quot.sound` and `Classical.choice`. See the [printed types and axiom lists](../noodle-lean/checks/verify.log).
* [The comparison](logs/compare.log) rebuilds the exports from a second clean project build. With `--verified --compare`, con-leche checked the 34,569-declaration solution and justified the one target obligation in the 27,715-declaration challenge. It rejected the unchanged proof against the otherwise identical challenge with `Set.Finite` replaced by `Set.Infinite`. The rejection explicitly says that the types differ. The same script checked the 26 roots named in [Replay.lean](../noodle-lean/Replay.lean) directly from compiled modules via `--olean`, then replayed the main theorem with a version-matched Lean4Lean kernel. All requested outcomes occurred.
* [The compressed exports](logs/certificates.log) were decompressed and compared again. Five programs distributed with Lean 4.36.0 also returned success on the solution. They were invoked individually, without a wrapper. The programs use different conventions for counting declarations, including their treatment of inductive blocks. Lean's trust-zero replay traverses additional constants and has multiple roots. Declaration counts across formats need not agree.
* [Original six-program run](logs/bundled.log). The sixth program, `lean4lean` bundled with 4.36.0, rejected the 4.33.1 export at `Nat.mod` with `unknown constant 'Decidable.intro'`. A [reduced test](logs/cross-version.log) reproduced this error with **only** the 4.33.1 `Init` export of `Nat.mod`, before importing Mathlib or this project. The [4.33.1 prelude](https://github.com/leanprover/lean4/blob/v4.33.1/src/lean/Init/Prelude.lean#L973) defines a two-constructor inductive `Decidable` and the [4.36.0 prelude](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/Init/Prelude.lean#L1146) uses a structure with `intro`. The [compatible 4.33 Lean4Lean replay](logs/l4l.log) checked all 34,569 declarations for the main theorem, including its body, under Lean 4.33.1.

The checkers share some code or design and are not statistically independent. In particular Lean4Lean describes its relationship to the C++ kernel in [its README](https://github.com/digama0/lean4lean/tree/61ff34ddcc852e9cec61a73f3e688b6b2011b78e). These checks give evidence about proof validity and statement fidelity. They do not authenticate the binaries, establish publication priority, or serve as human peer review.

## Reproduce from source

The pinned versions below refer to the tested builds. Start in this directory with [elan](https://github.com/leanprover/elan), Git and Python 3.8+ available and the proof next door already built. Use a fresh tools directory. The explicit environment selects the proof toolchain even for two utilities with a 4.33.0 toolchain file.

```sh
set -e
here="$PWD"
tools="$(mktemp -d)"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=3
git clone https://github.com/leanprover/lean4export.git "$tools/export"
(
  cd "$tools/export"
  git checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
  lake build lean4export
)
git clone https://github.com/leanprover/con-leche.git "$tools/con-leche"
(
  cd "$tools/con-leche"
  git checkout --detach dae5c6174d398fb0ddb71f50ac37e29fd60ccbe8
  ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lake build con-leche
)
git clone https://github.com/digama0/lean4lean.git "$tools/lean4lean"
(
  cd "$tools/lean4lean"
  git checkout --detach 61ff34ddcc852e9cec61a73f3e688b6b2011b78e
  cp "$here/CheckNoodle.lean" .
  printf '\n[[lean_exe]]\nname = "checkNoodle"\nroot = "CheckNoodle"\nsupportInterpreter = true\n' >> lakefile.toml
  lake build checkNoodle
)
python3 compare.py \
  --proof ../noodle-lean \
  --exporter "$tools/export/.lake/build/bin/lean4export" \
  --checker "$tools/con-leche/.lake/build/bin/con-leche" \
  --matched "$tools/lean4lean/.lake/build/bin/checkNoodle" \
  --out "$tools/exports"
```

The run here used extracted GitHub source archives at these revisions, official macOS arm64 Lean releases, the original Mathlib manifest revisions and local Lake overrides. With local dependencies add `--packages /absolute/path/to/local-deps.json` to the comparison command. The direct export uses `lake env lean4export Noodle -- Noodle.stationary_noodle` with the absolute path to the executable. The verification script separately compiles the specification without the proof project on the Lean module path. The file [CheckNoodle.lean](CheckNoodle.lean) is a standalone executable for the external checker. Its `unsafe def main` loads the compiled modules, runs the external implementation of replay, and checks the resulting name, type, universes and proof body. It does not contribute any proof terms. The upstream replay code was left unchanged.

To repeat the five successful cross-version checks, in a shell with the previous variables set, run

```sh
bin436="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean --print-prefix)/bin"
python3 export-checkers.py "$bin436" "$tools/exports/solution.ndjson"
```

Use `--try-cross-version` to additionally repeat the incompatible Lean4Lean import. The small independent reproduction of that failure is

```sh
LEAN_PATH="$(lean --print-prefix)/lib/lean" \
  "$tools/export/.lake/build/bin/lean4export" Init -- Nat.mod > "$tools/nat-mod.ndjson"
"$bin436/lean4lean" --import "$tools/nat-mod.ndjson"
```

The last command is expected to fail with the diagnostic in [cross-version.log](logs/cross-version.log).

## Export identities

Both project builds gave identical SHA-256 digests for all three uncompressed exports. Other platforms may differ in serialization. Statement comparison and kernel replay are the semantic checks.

| Export | SHA-256 |
|---|---|
| Proof and proof dependencies | `68baeb0b42bfded39adb5f45bc91185a5338e3149ff3022a73d836756a7611a9` |
| Positive challenge | `448a37c01c39d0b1c99f3fc3fd7a2ffb61dcb7d00ef86dda62c49268c3fdc43f` |
| Negative control | `fd9ff1ef201dc8d19723cfe68c324393f89baa9318e874b4a811b6f29785574f` |

Additional logs give the [first positive comparison](logs/con-compare.log), [first negative control](logs/negative.log), and an [earlier direct module check](logs/con-olean.log). The 26-root test in [compare.log](logs/compare.log) supersedes this last subset check.
