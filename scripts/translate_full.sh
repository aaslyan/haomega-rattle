#!/usr/bin/env bash
# On the server, after `scripts/build_haomega.py --port`: translate HAomega's full soundness theorem, the engines' terms
# and their theorems (lean/Engines.lean) into AnTT, with all of Mathlib that they use, and check it with both kernels.
#   scripts/translate_full.sh [NAME ...]      (default: the theorems and terms that the bridge uses)
# Everything goes to build/full, or to $OUT. A declaration gets AnTT's default number of steps, or $STEPS, since the build of
# crate/sound has no more to give.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GATE="$ROOT/../gate-rattle"
TOOLS="$GATE/rattle/antt/mathlib/tools"
M="$ROOT/build/m435/mathlib"
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
export PATH="$LEAN_SYSROOT/bin:$GATE/build/cargo-antt/release:$PATH"
export JOBS="${JOBS:-16}" LEAN_STACK_SIZE_KB=2000000 STEPS="${STEPS:-50000000}"
export TR_THREADS="$JOBS"
ulimit -s hard
OUT="${OUT:-$ROOT/build/full}"
rm -rf "$OUT"; mkdir -p "$OUT/"{lean,out}
W="$(cd "$OUT" && pwd)"
export LEAN_PATH="$W/lean:$ROOT/build/port/olean:$(ls -d "$M"/.lake/packages/*/.lake/build/lib/lean | paste -sd:):$M/.lake/build/lib/lean"

roots=(HAomega.soundness)
REPAIR="$(printf '%s ' HAomega.{zeroPlusD,succPlusD,plusCommD,plusAssocD,spCrossD,spCarryD,spInvD,spernerOf,spernerD,sqrtApproxD,uniContLipD,banachFixedPointD})"
imports=(HAomega.Soundness)
if [ -f "$ROOT/lean/Engines.lean" ]; then
  opt="-Dbackward.isDefEq.respectTransparency=false"
  (cd "$ROOT/lean" && lean $opt -o "$W/lean/Terms.olean" Terms.lean && lean $opt -o "$W/lean/Printed.olean" Printed.lean && lean $opt -o "$W/lean/Plain.olean" Plain.lean && lean $opt -o "$W/lean/Engines.olean" Engines.lean) > "$W/lean.log" 2>&1 || { cat "$W/lean.log"; exit 1; }
  imports+=(Engines)
  while read -r name; do roots+=("$name"); done < <(sed -n 's/^-- root: //p' "$ROOT/lean/Engines.lean")
fi
[ $# -eq 0 ] || roots=("$@")
# The translator, from its own sources, with one list longer. Lean finds the types of these derivations equal by its rule K,
# which AnTT doesn't compute by, and the translator puts casts into the data that base/REPAIR.txt names.
mkdir -p "$ROOT/build/translator"
rsync -aL --delete --exclude=/target "$TOOLS/translate/" "$ROOT/build/translator/"
printf '%s\n' $REPAIR >> "$ROOT/build/translator/base/REPAIR.txt"
(cd "$GATE/rattle/antt" && "$HOME/.cargo/bin/cargo" build --release --offline --quiet --manifest-path "$ROOT/build/translator/Cargo.toml" --target-dir "$ROOT/build/translator/target")
(cd "$TOOLS/translate/lean" && lean -c "$W/lean/Dump.c" Dump.lean && leanc -O2 -o "$W/lean/dump" "$W/lean/Dump.c" dump.c)
cp -rL "$ROOT/build/translator/base" "$W/base"
(cd "$W/base" && lean -o "$W/lean/TrOv.olean" TrOv.lean)
"$W/lean/dump" "$W/overrides.dump" -a TrOv > "$W/dump.log" 2>&1
"$W/lean/dump" "$W/lean.dump" $(printf -- '-i %s ' "${imports[@]}") $(printf -- '-r %s ' "${roots[@]}") >> "$W/dump.log" 2>&1
TR_OV="$W/overrides.dump" nice "$ROOT/build/translator/target/release/tr" run "$W/lean.dump" "$W/out" "$W/base" "${roots[@]}" > "$W/tr.log" 2>&1 \
  || { tail -20 "$W/tr.log"; exit 1; }
tail -3 "$W/tr.log" | cut -c1-600
nice python3 "$TOOLS/check.py" "$W" "$GATE/rattle/antt" "${roots[@]}" > "$W/check.log" 2>&1 || true
grep -E '^\[' "$W/check.log" | cut -c1-300
grep -q ' 0 refused$' "$W/check.log" && grep -q '; 0 weren.t translated or were refused, and 0 more use those' "$W/check.log" \
  || { echo "FAILED: something wasn't translated, or was refused"; exit 1; }

# check.py also wants each statement printed whole, and the datatype of HAomega's terms has a lemma that is too large to
# print. So the verdict is antt-core's own, over the same cache, with hashes in place of the printed text.
mapfile -t shown < <(for r in "${roots[@]}"; do sed -n 's/^"\(ml\.[^"]*\)" : .*/\1/p' "$W/statements/$r.txt" | tail -1; done)
[ "${#shown[@]}" -eq "${#roots[@]}" ] || { echo "FAILED: ${#roots[@]} names, ${#shown[@]} statements"; exit 1; }
antt-core --kernel both -j "$JOBS" --memory-limit 8GiB --step-limit 500000000 --arena-nodes 1073741823 \
  --allow-native-ext nat --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps --hashes \
  $(printf -- '--show %s ' "${shown[@]}") "$W/cache" > "$W/verdict.log" 2>&1 || { tail -5 "$W/verdict.log"; echo FAILED; exit 1; }
grep '^-- it rests on' "$W/verdict.log" | sed 's/.*axioms: //' | sort | uniq -c
[ "$(grep -c '^-- it rests on' "$W/verdict.log")" -eq "${#roots[@]}" ] || { echo "FAILED: a statement is missing"; exit 1; }
if grep '^-- it rests on' "$W/verdict.log" | grep -q 'Prim.Axiom.ac'; then echo "FAILED: a theorem rests on ac"; exit 1; fi
echo "PASSED: both kernels accept ${#roots[@]} translated theorems and terms"
