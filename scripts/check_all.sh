#!/usr/bin/env bash
# From the Mac: every check of milestone 1. It takes about 5 minutes on the server; the first build takes longer.
set -uo pipefail
cd "$(dirname "$0")/.."
bad=0
rsync -a --checksum scripts/ server:work/haomega-rattle/scripts/
rsync -a --checksum tests/ server:work/haomega-rattle/tests/
echo "== full build"; out="$(scripts/dev.sh build //:engines //cli:engines_cli)"; echo "$out"
[[ "$out" == "exit 0"* ]] || exit 1
logs="$(mktemp -d)"
ssh server 'work/haomega-rattle/scripts/recheck.sh' > "$logs/recheck" 2>&1 & a=$!
scripts/differential.sh > "$logs/differential" 2>&1 & b=$!
ssh server 'JOBS=4 work/haomega-rattle/scripts/translate_core.sh' > "$logs/core" 2>&1 & c=$!
wait $b || bad=1; echo "== differential tests"; cat "$logs/differential"
wait $c || bad=1; echo "== small core"; grep -E '^PASSED|axioms:' "$logs/core" || { tail -20 "$logs/core"; bad=1; }
wait $a || bad=1; echo "== kernels"; cat "$logs/recheck"
# After the kernels, since both use the same build.
echo "== wrong versions"; ssh server 'cd work/haomega-rattle && python3 tests/mutants.py build/crate' || bad=1
[[ $bad == 0 ]] && echo "ALL PASSED" || echo "SOMETHING FAILED"
exit $bad
