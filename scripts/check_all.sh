#!/usr/bin/env bash
# From the Mac: every check. scripts/bench.sh is for the times. It takes about 9 minutes on the server; the first run takes longer.
set -uo pipefail
cd "$(dirname "$0")/.."
bad=0
logs="$(mktemp -d)"
rsync -a --checksum scripts/ server:work/haomega-rattle/scripts/
rsync -a --checksum tests/ server:work/haomega-rattle/tests/
rsync -a --checksum lean/*.lean server:work/haomega-rattle/lean/
generated() { cat lean/Printed.lean crate/src/*.rt crate/specs/*.antt crate/proofs/*.antt | shasum; }

echo "== generated files"; before="$(generated)"
scripts/emit.sh > "$logs/emit" 2>&1 && [[ "$(generated)" == "$before" ]] && echo "the emitter gives the same files again" \
  || { tail -20 "$logs/emit"; echo "the emitter fails, or its files were changed"; bad=1; }
{ scripts/port.sh && ssh server 'JOBS=12 work/haomega-rattle/scripts/translate_full.sh'; } > "$logs/full" 2>&1 & full=$!
out="$(scripts/dev.sh build //:engines //cli:engines_cli //bench:engines_bench)"; echo "== engines, full build"; echo "$out"
wait $full || bad=1; echo "== HAomega on Lean 4.35, and in AnTT"; grep -E 'modules compiled|failed|kept|^ +[0-9]+ |PASSED|FAILED' "$logs/full"
grep -q '^PASSED' "$logs/full" || { tail -20 "$logs/full"; exit 1; }
[[ "$out" == "exit 0"* ]] || exit 1
out="$(scripts/dev.sh build //sound:engines_sound)"; echo "== engines_sound, full build"; echo "$out"
[[ "$out" == "exit 0"* ]] || exit 1

ssh server 'JOBS=6 work/haomega-rattle/scripts/recheck.sh' > "$logs/recheck" 2>&1 & a=$!
ssh server 'JOBS=6 work/haomega-rattle/scripts/recheck.sh sound' > "$logs/sound" 2>&1 & s=$!
scripts/differential.sh > "$logs/differential" 2>&1 & b=$!
ssh server 'JOBS=4 work/haomega-rattle/scripts/translate_core.sh' > "$logs/core" 2>&1 & c=$!
wait $b || bad=1; echo "== differential tests"; cat "$logs/differential"
wait $c || bad=1; echo "== small core"; grep -E '^PASSED|axioms:' "$logs/core" || { tail -20 "$logs/core"; bad=1; }
wait $a || bad=1; echo "== kernels, engines"; cut -c1-300 "$logs/recheck"
wait $s || bad=1; echo "== kernels, engines_sound"; cut -c1-300 "$logs/sound"
# After the kernels, since both use the same build.
echo "== wrong versions"; ssh server 'cd work/haomega-rattle && python3 tests/mutants.py build/crate' || bad=1
[[ $bad == 0 ]] && echo "ALL PASSED" || echo "SOMETHING FAILED"
exit $bad
