#!/usr/bin/env bash
# Atomic single-slot Lean 4 CI builder for 8 GB Mac.
# Usage: bash scripts/lean_locked.sh Ram.GenFin [Ram.M09Final ...]
set -euo pipefail

base="$(cd "$(dirname "$0")/.." && pwd)"
cd "$base"
# Optional project hook that sets LEAN_PATH (e.g. prebuilt Mathlib .olean dirs)
[[ -f scripts/local-env.sh ]] && source scripts/local-env.sh
export PATH="$HOME/.elan/toolchains/${LEAN_TOOLCHAIN_DIR:-leanprover--lean4---v4.33.1}/bin:$PATH"

mkdir -p .build logs
LOCKDIR="$base/.build/.lean_ci.lock"

acquire_lock() {
  if mkdir "$LOCKDIR" 2>/dev/null; then
    echo "$$" > "$LOCKDIR/pid"
    date -u +"%Y-%m-%dT%H:%M:%SZ" > "$LOCKDIR/started"
    return 0
  fi
  # Check for stale lock using atomic rename-claim (no TOCTOU race)
  if [[ -f "$LOCKDIR/pid" ]]; then
    oldpid="$(cat "$LOCKDIR/pid" 2>/dev/null || true)"
    if [[ -n "$oldpid" ]] && ! kill -0 "$oldpid" 2>/dev/null; then
      stale="$LOCKDIR.stale.$$"
      if mv "$LOCKDIR" "$stale" 2>/dev/null; then
        rm -rf "$stale"
        if mkdir "$LOCKDIR" 2>/dev/null; then
          echo "$$" > "$LOCKDIR/pid"
          date -u +"%Y-%m-%dT%H:%M:%SZ" > "$LOCKDIR/started"
          return 0
        fi
      fi
      echo "LOCKED: lost stale-lock recovery race at $LOCKDIR" >&2
      exit 75
    fi
    echo "LOCKED: Lean CI slot held by pid=${oldpid:-unknown} (started $(cat "$LOCKDIR/started" 2>/dev/null || echo unknown))" >&2
  else
    echo "LOCKED: Lean CI lock dir exists at $LOCKDIR" >&2
  fi
  exit 75
}

release_lock() {
  if [[ -f "$LOCKDIR/pid" ]] && [[ "$(cat "$LOCKDIR/pid" 2>/dev/null || true)" == "$$" ]]; then
    rm -rf "$LOCKDIR"
  fi
}

acquire_lock
trap release_lock EXIT

# Secondary guard against external (non-locked) lean/lake processes
if pgrep -f '(^|/)(lean|lake)( |$)' >/dev/null 2>&1; then
  echo "BLOCKED: external lean/lake process already running:" >&2
  pgrep -fl '(^|/)(lean|lake)( |$)' >&2
  exit 76
fi

LEAN_VER="$(lean --version | head -1)"
METRICS="$base/logs/ci_metrics.tsv"
if [[ ! -f "$METRICS" ]]; then
  printf "timestamp\tmodule\tsha256\trc\terrors\twall_s\tpeak_gb\tswap_before_mb\tswap_after_mb\tlean_version\n" > "$METRICS"
fi

get_swap_mb() {
  sysctl -n vm.swapusage 2>/dev/null | sed -n 's/.*used = \([0-9.]*\)M.*/\1/p' || echo "0"
}

for m in "$@"; do
  p="${m//.//}"
  src="Lean/$p.lean"
  tmp=".build/$p.olean.tmp"
  mkdir -p "$(dirname "$tmp")"
  sha="$(shasum -a 256 "$src" | awk '{print substr($1,1,12)}')"
  swap0="$(get_swap_mb)"
  echo "$m" > "$LOCKDIR/module"

  set +e
  /usr/bin/time -l lean -DautoImplicit=false -R Lean -o "$tmp" "$src" > "logs/$m.log" 2> "logs/$m.time"
  rc=$?
  set -e

  swap1="$(get_swap_mb)"
  n="$(grep -c ': error' "logs/$m.log" || true)"
  wall="$(grep -E 'real' "logs/$m.time" | awk '{print $1}' || echo "?")"
  peak="$(awk '/peak memory/{printf "%.2f",$1/1e9}' "logs/$m.time" || echo "?")"
  ts="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"

  printf "%s\t%s\t%s\t%d\t%d\t%s\t%s\t%s\t%s\t%s\n" \
    "$ts" "$m" "$sha" "$rc" "$n" "$wall" "$peak" "$swap0" "$swap1" "$LEAN_VER" >> "$METRICS"
  echo "$m sha=$sha rc=$rc errors=$n wall=${wall}s peak=${peak}GB swap=${swap0}M->${swap1}M"

  if [[ $rc -eq 0 ]] && [[ "$n" -eq 0 ]]; then
    mv "$tmp" ".build/$p.olean"
  else
    rm -f "$tmp"
    exit 1
  fi
done
