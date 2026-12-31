#!/usr/bin/env bash
# On the server, after `scripts/dev.sh build //:engines` or `bazel build //:engines`: AnTT's two kernels check, with no
# elaborator, all the files that the build left. That covers Rattle's logic, its standard library and the engines.
#   scripts/recheck.sh [CRATE_FOLDER]     (default: build/crate)
# It fails if any of our theorems uses an axiom. The statements go to build/recheck/new and build/recheck/proved, one for
# each kernel.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CRATE="${1:-$ROOT/build/crate}"
ANTT="$ROOT/../gate-rattle/build/cargo-antt/release"
BIN="$(cd "$CRATE" && "$HOME/bin/bazel" info bazel-bin 2>/dev/null)"
OUT="$ROOT/build/recheck"; mkdir -p "$OUT"

inputs=("$BIN/external/rattle+/bazel/checked_logic")
for crate in core os access heap global alloc std; do
  for step in contracts theorem typing; do inputs+=("$BIN/external/rattle+/library/$crate/$crate.$step.cache"); done
done
for step in contracts theorem typing; do inputs+=("$BIN/engines.$step.cache"); done
for folder in "${inputs[@]}"; do [[ -d "$folder" ]] || { echo "no $folder: build first" >&2; exit 2; }; done

shows=(--show Rattle-engines-crate-link.theorem)
for name in Conserved.step_conserves Conserved.orbit_conserves Bracket.scan_finds Bracket.scan_is RiemannSqr.sound \
  SymplecticStep.sound SymplecticOrbit.sound SqrtIndex.sound; do
  shows+=(--show "Rattle-engines-crate-proofs.$name")
done
# AnTT's base library declares excluded middle and choice, so they have to be allowed as inputs. That none of the
# theorems above uses them is checked below, in what the kernels print.
check() {
  "$ANTT/antt-core" --kernel "$1" -j "${JOBS:-8}" --process-memory "${MEMORY:-30GiB}" --step-limit 400000000000 \
    --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac --allow-native-ext nat,char,string "${shows[@]}" "${inputs[@]}" > "$OUT/$1" 2>&1
}
check new & new=$!
check proved & proved=$!
status=0
wait $new || status=1
wait $proved || status=1
for kernel in new proved; do
  echo "== kernel: $kernel"
  awk '/^passed|^antt-core:/ { print substr($0, 1, 300) } /^"Rattle-engines/ { name = $1 } /^-- it rests on/ { print name ": " $0 }' "$OUT/$kernel"
  shown=$((${#shows[@]} / 2))
  free="$(grep -c '^-- it rests on .*; axioms: none$' "$OUT/$kernel" || true)"
  total="$(grep -c '^-- it rests on ' "$OUT/$kernel" || true)"
  [[ "$(tail -1 "$OUT/$kernel")" == passed && "$free" == "$shown" && "$total" == "$shown" ]] || { echo "not passed: $free of $shown theorems have no axioms"; status=1; }
done
[[ "$status" == 0 ]] && echo "both kernels pass, and all ${shown} theorems have no axioms"
exit "$status"
