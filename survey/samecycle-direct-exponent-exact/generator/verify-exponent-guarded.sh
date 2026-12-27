#!/usr/bin/env bash
set -euo pipefail
own="$(cd "$(dirname "$0")" && pwd)";base="$(dirname "$own")";cd "$own"
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo);free=$(df -B1 .|awk 'NR==2{print $4}')
if [ "$mem" -lt 8388608 ] || [ "$free" -lt 3221225472 ];then echo "HOLD resources: mem_kB=$mem disk=$free";exit 75;fi
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH"
export PEANIS_ROOT="$base/peanis-pinned"
export PEANIS_FAST_ROOT_V3="$base/peanis-stock-v3"
node verify-exponent.mjs
