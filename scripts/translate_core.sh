#!/usr/bin/env bash
# On the server: translate HAomega's small core (lean-math/haomega-realizability-lean, read only) into AnTT with the
# translator in gate-rattle/rattle, and check the main theorems with AnTT's two kernels. Everything goes to build/core.
#   scripts/translate_core.sh            all steps, from nothing
#   JOBS=8 scripts/translate_core.sh     with fewer threads
# build/core/statements has each theorem's statement and axioms.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
FROM="$ROOT/../lean-math/haomega-realizability-lean"
GATE="$ROOT/../gate-rattle"
TOOLS="$GATE/rattle/antt/mathlib/tools"
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
export PATH="$LEAN_SYSROOT/bin:$GATE/build/cargo-antt/release:$PATH"
export JOBS="${JOBS:-12}" LEAN_STACK_SIZE_KB=2000000
export TR_THREADS="$JOBS"
ulimit -s hard

rm -rf "$ROOT/build/core"; mkdir -p "$ROOT/build/core/"{lean,out,source/HAomega}
W="$(cd "$ROOT/build/core" && pwd)"; S="$W/source"

# The translator reads Lean 4.35, and the core was written for 4.26. It uses one thing of Mathlib, the notation ℕ.
modules=(Syntax Statement Realizability Extraction Soundness Continuity Compilation Collapse)
for m in "${modules[@]}"; do cp "$FROM/HAomega/$m.lean" "$S/HAomega/"; done
sed -i -E '/import Mathlib/d; /linter.concreteInstances/d' "$S"/HAomega/*.lean
for m in Syntax Statement; do sed -i '0,/^module/s//module\n\npublic import HAomega.Nota/' "$S/HAomega/$m.lean"; done
printf 'module\npublic section\nnotation "ℕ" => Nat\nend\n' > "$S/HAomega/Nota.lean"
echo leanprover/lean4:v4.35.0 > "$S/lean-toolchain"
cat > "$S/lakefile.lean" <<'L'
import Lake
open Lake DSL
package core where
  leanOptions := #[⟨`autoImplicit, false⟩]
lean_lib HAomega where globs := #[.submodules `HAomega]
L
for m in "${modules[@]}"; do diff "$FROM/HAomega/$m.lean" "$S/HAomega/$m.lean" | grep '^[<>] .' | sed "s/^/$m: /" || true; done | sort | uniq -c > "$W/changes.txt"
echo "lines that differ from the source ($(git -C "$FROM" rev-parse --short HEAD 2>/dev/null || echo no commit)):"; cat "$W/changes.txt"
(cd "$S" && nice lake build "${modules[@]/#/HAomega.}") > "$W/lake.log" 2>&1 || { grep -A6 error "$W/lake.log" | head -40; exit 1; }

export LEAN_PATH="$W/lean:$S/.lake/build/lib/lean"
(cd "$TOOLS/translate/lean" && lean -c "$W/lean/Dump.c" Dump.lean && leanc -O2 -o "$W/lean/dump" "$W/lean/Dump.c" dump.c)
cp -rL "$TOOLS/translate/base" "$W/base"
(cd "$W/base" && lean -o "$W/lean/TrOv.olean" TrOv.lean)
imports=(); for m in "${modules[@]}"; do imports+=(-i "HAomega.$m"); done
"$W/lean/dump" "$W/overrides.dump" -a TrOv > "$W/dump.log" 2>&1
"$W/lean/dump" "$W/lean.dump" "${imports[@]}" -p HAomega >> "$W/dump.log" 2>&1
TR_OV="$W/overrides.dump" nice "$GATE/build/translate-gates/target/release/tr" run "$W/lean.dump" "$W/out" "$W/base" > "$W/tr.log" 2>&1 \
  || { tail -20 "$W/tr.log"; exit 1; }
tail -3 "$W/tr.log" | cut -c1-300
nice python3 "$TOOLS/check.py" "$W" "$GATE/rattle/antt" HAomega.soundness_closed HAomega.eval_continuous2 \
  HAomega.soundness_continuous2 HAomega.not_decides_zero HAomega.zeroTest_not_derivable 2>&1 | tee "$W/check.log" | tail -30 | cut -c1-400
