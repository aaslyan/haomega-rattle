#!/usr/bin/env bash
# On the server, after `scripts/dev.sh build //:engines` or `bazel build //:engines`: AnTT's two kernels check, with no
# elaborator, all the files that the build left. That covers Rattle's logic, its standard library and the engines.
#   scripts/recheck.sh            the crate `engines`; it fails if any of our theorems uses an axiom
#   scripts/recheck.sh sound      the crate `engines_sound` too, with HAomega's translation. It fails if a theorem uses an
#                                 axiom other than excluded middle and `ml.Base.Choice.eps`, by which the translator states
#                                 Lean's axiom of choice
# The statements go to build/recheck, one file for each kernel.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WHAT="${1:-engines}"
CRATE="$ROOT/build/crate"
ANTT="$ROOT/../gate-rattle/build/cargo-antt/release"
BIN="$(cd "$CRATE" && "$HOME/bin/bazel" info bazel-bin 2>/dev/null)"
OUT="$ROOT/build/recheck/$WHAT"; mkdir -p "$OUT"

inputs=("$BIN/external/rattle+/bazel/checked_logic"); axioms=Prim.Axiom.lem,Prim.Axiom.ac
[[ "$WHAT" == sound ]] && { inputs=("$BIN/sound/logic"); axioms+=,ml.Base.Choice.eps; }
for crate in core os access heap global alloc std; do
  for step in contracts theorem typing; do inputs+=("$BIN/external/rattle+/library/$crate/$crate.$step.cache"); done
done
for step in contracts theorem typing; do inputs+=("$BIN/engines.$step.cache"); done
[[ "$WHAT" == sound ]] && for step in contracts theorem typing; do inputs+=("$BIN/sound/engines_sound.$step.cache"); done
for folder in "${inputs[@]}"; do [[ -d "$folder" ]] || { echo "no $folder: build first" >&2; exit 2; }; done

shows=(--show Rattle-engines-crate-link.theorem)
for name in Conserved.step_conserves Conserved.orbit_conserves Bracket.scan_finds Bracket.scan_is RiemannSqr.sound \
  SymplecticStep.sound SymplecticOrbit.sound SqrtIndex.sound UniCont.sound BanachFixedPoint.sound WeierstrassApprox.sound KmIter.sound \
  ExpTaylor.sound PicardIter.sound NewtonIter.sound CkAdvection.sound HarmonicTrajectory.sound HeatDiffusion.sound; do
  shows+=(--show "Rattle-engines-crate-proofs.$name")
done
if [[ "$WHAT" == sound ]]; then
  shows=(--show Rattle-engines_sound-crate-link.theorem --show Rattle-engines_sound-crate-proofs.Relating.same_value)
  for name in riemann_sqr symplectic_step symplectic_orbit sqrt_index uni_cont banach_fixed_point weierstrass_approx km_iter \
    exp_taylor picard_iter newton_iter ck_advection harmonic_trajectory heat_diffusion; do
    shows+=(--show "Rattle-engines_sound-crate-proofs.Agreeing.$name-returns-clause-haomega")
  done
  for name in uni_cont-returns-clause-modulus banach_fixed_point-returns-clause-settles sqrt_index-returns-clause-root; do
    shows+=(--show "Rattle-engines_sound-crate-proofs.Agreeing.$name")
  done
fi
# AnTT's base library declares excluded middle and choice, so they have to be allowed as inputs. That none of the
# theorems above uses them is checked below, in what the kernels print.
check() {
  "$ANTT/antt-core" --kernel "$1" -j "${JOBS:-8}" --process-memory "${MEMORY:-30GiB}" --step-limit 400000000000 \
    --allow-axioms "$axioms" --allow-native-ext nat,char,string "${shows[@]}" "${inputs[@]}" > "$OUT/$1" 2>&1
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
  allowed='none'; [[ "$WHAT" == sound ]] && allowed='(none|"Prim.Axiom.lem"|"Prim.Axiom.lem", "ml.Base.Choice.eps")'
  free="$(grep -cE "^-- it rests on .*; axioms: $allowed\$" "$OUT/$kernel" || true)"
  total="$(grep -c '^-- it rests on ' "$OUT/$kernel" || true)"
  [[ "$(tail -1 "$OUT/$kernel")" == passed && "$free" == "$shown" && "$total" == "$shown" ]] || { echo "not passed: $free of $shown theorems have only the allowed axioms"; status=1; }
done
[[ "$status" == 0 ]] && echo "both kernels pass, and all ${shown} theorems have only the allowed axioms ($allowed)"
exit "$status"
