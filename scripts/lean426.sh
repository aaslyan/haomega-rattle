#!/usr/bin/env bash
# From the Mac: check a file of lean/ against HAomega's own build (Lean 4.26) and show Lean's messages.
set -euo pipefail
cd "$(dirname "$0")/.."
rsync -a lean/*.lean server:work/haomega-rattle/build/emit/lean/
ssh server "cd ~/work/haomega-rattle/build/emit/lean; export LEAN_PATH=\"../olean:\$HOME/work/haomega-rattle/build/haomega/olean:\$(ls -d ~/work/haomega-rattle/build/haomega/src/.lake/packages/*/.lake/build/lib/lean | paste -sd:)\"; ~/.elan/toolchains/leanprover--lean4---v4.26.0/bin/lean $1" | cut -c1-700 | head -80
