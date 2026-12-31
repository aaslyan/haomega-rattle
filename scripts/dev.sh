#!/usr/bin/env bash
# From the Mac: copy crate/ to build/crate on the server, which Syncthing leaves alone, and run Bazel there.
#   scripts/dev.sh [--only PREFIX]     tries the proofs quickly, with no verdict
#   scripts/dev.sh build [TARGET ...]  the full build
# The log is build/dev.log on the server.
set -euo pipefail
cd "$(dirname "$0")/.."
sed 's,"../../gate-rattle,"../../../gate-rattle,' crate/MODULE.bazel > "${TMPDIR:-/tmp}/MODULE.bazel.$$"
rsync -a --checksum --delete --exclude=MODULE.bazel --exclude=MODULE.bazel.lock --exclude='.syncthing*' --exclude=/sound/ml/src crate/ server:work/haomega-rattle/build/crate/
rsync -a --checksum "${TMPDIR:-/tmp}/MODULE.bazel.$$" server:work/haomega-rattle/build/crate/MODULE.bazel
rm -f "${TMPDIR:-/tmp}/MODULE.bazel.$$"
if [ "${1:-}" = build ]; then shift; cmd="bazel build ${*:-//...}"; else cmd="bazel run //${TARGET:-:engines}.dev -- $*"; fi
ssh server "export PATH=\$HOME/bin:\$PATH; cd ~/work/haomega-rattle/build/crate && ln -sfn ~/work/haomega-rattle/build/full/tree/src sound/ml/src && (time nice $cmd) > ../dev.log 2>&1; echo exit \$?; grep -vE '^(Loading|Analyzing|INFO|Computing|Target|  /home|\[|\$)' ../dev.log | cut -c1-${WIDE:-900} | head -${LINES_MAX:-120}"
