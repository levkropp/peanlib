#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -B1 .|awk 'NR==2{print $4}')
test "$mem" -ge 8388608; test "$free" -ge 2684354560
export PATH="$PWD/../toolchains/lean-4.33.1-linux/bin:$PATH"
export PEANIS_ROOT="$PWD/../peanis-pinned" PEANIS_FAST_ROOT_V3="$PWD/../peanis-stock-v3"
node verify-reconstructed.mjs "$@"
