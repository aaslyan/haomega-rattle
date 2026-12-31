#!/usr/bin/env bash
# From the Mac: run lean/Pilots.lean on the server and bring the files that it writes into crate/.
# scripts/build_haomega.py has to have run on the server.
set -euo pipefail
cd "$(dirname "$0")/.."
ssh server "mkdir -p work/haomega-rattle/build/emit"
rsync -a --checksum lean/ server:work/haomega-rattle/build/emit/lean/
ssh server 'bash -s' <<'S'
set -euo pipefail
cd ~/work/haomega-rattle/build/emit
export LEAN_PATH="$PWD/olean:$(cd ../haomega/olean && pwd):$(ls -d ~/work/haomega-rattle/build/haomega/src/.lake/packages/*/.lake/build/lib/lean | paste -sd:)"
LEAN=~/.elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
mkdir -p olean; rm -rf out; mkdir -p out/{src,specs,proofs}
cd lean
$LEAN -o ../olean/EmitRattle.olean EmitRattle.lean &
$LEAN -o ../olean/Terms.olean Terms.lean
wait $!
$LEAN --run Pilots.lean ../out
S
rsync -a --exclude=Printed.lean server:work/haomega-rattle/build/emit/out/ crate/
rsync -a server:work/haomega-rattle/build/emit/out/Printed.lean lean/
