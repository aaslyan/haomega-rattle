#!/usr/bin/env bash
# From the Mac: compile Terms, Printed and Engines against the ported HAomega (Lean 4.35) and show Lean's messages.
set -euo pipefail
cd "$(dirname "$0")/.."
ssh server 'mkdir -p work/haomega-rattle/build/engines/{src,olean}'
rsync -a --checksum lean/{Terms,Printed,Plain,Engines}.lean server:work/haomega-rattle/build/engines/src/
ssh server 'bash -s' <<'S' | cut -c1-900 | head -${LINES_MAX:-90}
cd ~/work/haomega-rattle/build/engines/src
M=~/work/haomega-rattle/build/m435/mathlib
export LEAN_PATH="$PWD/../olean:$(cd ../../port/olean && pwd):$(ls -d $M/.lake/packages/*/.lake/build/lib/lean | paste -sd:):$M/.lake/build/lib/lean"
for m in Terms Printed Plain Engines; do
  if [ $m = Engines ] || [ ! ../olean/$m.olean -nt $m.lean ]; then
    ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -Dbackward.isDefEq.respectTransparency=false -o ../olean/$m.olean $m.lean || exit 1
  fi
done
S
