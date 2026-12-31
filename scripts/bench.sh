#!/usr/bin/env bash
# From the Mac: time the engines in Rattle, in GHC's Haskell and in compiled Lean, on the server. It takes about 3 minutes and
# wants an idle machine. scripts/emit.sh and scripts/differential.sh have to have run, for HAomega's Haskell.
#   scripts/bench.sh [ROUNDS] [CPU]
# The tables go to build/bench/out on the server, and to the screen.
set -euo pipefail
cd "$(dirname "$0")/.."
rsync -a --checksum --exclude=__pycache__ bench tests scripts server:work/haomega-rattle/
rsync -a --checksum lean/*.lean server:work/haomega-rattle/lean/
# The proofs of the engines, and the program that times them.
out="$(scripts/dev.sh build //:engines //bench:engines_bench)"
[[ "$out" == "exit 0"* ]] || { echo "$out"; exit 1; }
ssh server "COMMIT='$(git describe --always --dirty --tags)' ROUNDS=${1:-15} CPU=${2:-2} bash -s" <<'S'
set -euo pipefail
cd ~/work/haomega-rattle/build
mkdir -p bench/{hs,count,out}
cp differential/Pilots.hs bench/hs/
python3 ../bench/build_lean.py bench/lean & lean=$!
(cd bench/hs && ~/.ghcup/bin/ghc -v0 -O2 -rtsopts -L../../differential/lib -i. -outputdir . -o ../bench_hs ../../../bench/Bench.hs) & hs=$!
sed 's/^qOf :: /{-# NOINLINE qOf #-}\n&/' bench/hs/Pilots.hs > bench/count/Pilots.hs
(cd bench/count && ~/.ghcup/bin/ghc -v0 -O2 -L../../differential/lib -i. -outputdir . -o ../count_hs ../../../bench/Bench.hs) & count=$!
wait $lean; wait $hs; wait $count
BIN="$(cd crate && ~/bin/bazel info bazel-bin 2>/dev/null)"
cp -f "$BIN/bench/engines_bench" bench/bench_rattle

echo "commit   $COMMIT"
echo "CPU      $(lscpu | sed -n 's/^Model name: *//p'), CPU $CPU (its core's threads: $(cat /sys/devices/system/cpu/cpu$CPU/topology/thread_siblings_list)), at most $(($(cat /sys/devices/system/cpu/cpu$CPU/cpufreq/cpuinfo_max_freq) / 1000)) MHz"
echo "clock    $(cat /sys/devices/system/cpu/cpu$CPU/cpufreq/scaling_driver), $(cat /sys/devices/system/cpu/cpu$CPU/cpufreq/scaling_governor), $(cat /sys/devices/system/cpu/cpu$CPU/cpufreq/energy_performance_preference), boost $(cat /sys/devices/system/cpu/cpufreq/boost)"
echo "memory   $(free -g | awk '/^Mem/{print $2}') GiB"
echo "system   $(. /etc/os-release; echo "$PRETTY_NAME"), Linux $(uname -r)"
echo "Rattle   gate-rattle $(git -C ../../gate-rattle rev-parse --short HEAD 2>/dev/null || echo '(no git here)'), -O3, $(~/bin/bazel --version)"
echo "Haskell  $(~/.ghcup/bin/ghc --version), -O2, its default garbage collector"
echo "Lean     $(~/.elan/toolchains/leanprover--lean4---v4.26.0/bin/lean --version), C at -O3"
echo "load     $(cut -d' ' -f1-3 /proc/loadavg)"
echo
python3 ../bench/bench.py bench/bench_rattle bench/bench_hs bench/lean/bench_lean bench/out --rounds "$ROUNDS" --cpu "$CPU"
echo; echo "Fractions reduced to lowest terms in one call:"; echo
python3 ../bench/reductions.py bench/out bench/count_hs
S
