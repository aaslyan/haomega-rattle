#!/usr/bin/env bash
# From the Mac: compile lean/haomega with Lean 4.35 on the server, and show the first errors of each module that fails.
#   scripts/port.sh [MODULE ...]
set -uo pipefail
cd "$(dirname "$0")/.."
rsync -a --checksum scripts/ server:work/haomega-rattle/scripts/
rsync -a --checksum --delete lean/haomega/ server:work/haomega-rattle/lean/haomega/
ssh server "cd work/haomega-rattle && (time JOBS=\${JOBS:-16} python3 scripts/build_haomega.py --port $*) > build/port.log 2>&1; cat build/port.log | grep -v '^\$\|user\|sys' | tail -\${TAIL:-12}
for m in \$(sed -n 's/^failed: //p' build/port.log | tr -d ' ' | tr ',' ' '); do echo \"=== \$m\"; grep -A\${CONTEXT:-6} 'error' build/port/olean/\${m//.//}.log | sed 's,/home.*/haomega/,,' | head -\${LINES_MAX:-14} | cut -c1-260; done"
