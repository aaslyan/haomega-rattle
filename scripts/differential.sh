#!/usr/bin/env bash
# From the Mac: build //cli:engines_cli and HAomega's Haskell on the server, and compare them with Lean's `Tm.eval`.
# scripts/emit.sh has to have run, for lean/Terms.lean's compiled file.
#   scripts/differential.sh [SEED]
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/dev.sh build //cli:engines_cli
rsync -a --checksum lean/ server:work/haomega-rattle/build/emit/lean/
ssh server 'mkdir -p work/haomega-rattle/build/differential'
rsync -a --checksum tests/ server:work/haomega-rattle/build/differential/
ssh server "SEED=${1:-1} bash -s" <<'S'
set -euo pipefail
cd ~/work/haomega-rattle/build/differential
export LEAN_PATH="$(cd ../emit/olean && pwd):$(cd ../haomega/olean && pwd):$(ls -d ~/work/haomega-rattle/build/haomega/src/.lake/packages/*/.lake/build/lib/lean | paste -sd:)"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.26.0/bin/lean"
$LEAN --run ../emit/lean/Oracle.lean haskell Pilots.hs
# GHC links with -lgmp. The server has the library but not that name for it, which the system's gmp-dev would add.
mkdir -p lib; ln -sf "$(ls /usr/lib/x86_64-linux-gnu/libgmp.so.* | head -1)" lib/libgmp.so
"$HOME/.ghcup/bin/ghc" -v0 -O1 -Llib -o oracle_hs Main.hs
CLI="$(cd ../crate && "$HOME/bin/bazel" info bazel-bin 2>/dev/null)/cli/engines_cli"
time python3 differential.py "$LEAN --run ../emit/lean/Oracle.lean eval" ./oracle_hs "$CLI" "$SEED"
S
