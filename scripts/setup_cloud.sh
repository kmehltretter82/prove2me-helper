#!/usr/bin/env bash
# Set up a Lean 4 + Mathlib project pinned to the Mathlib revision Prove2Me uses,
# e.g. inside a Claude Code cloud session. Downloads the prebuilt Mathlib cache (no Mathlib rebuild).
# Usage: bash scripts/setup_cloud.sh [DIR] [MATHLIB_REV] [LEAN_TOOLCHAIN]
set -euo pipefail
DIR="${1:-work}"
REV="${2:-0df444a360eaa60ab8c11dca51a86af692955474}"   # Prove2Me pinned rev (check the theorem's mathlib_rev)
TC="${3:-leanprover/lean4:v4.33.1}"

if ! command -v elan >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi
mkdir -p "$DIR" && cd "$DIR"
echo "$TC" > lean-toolchain
cat > lakefile.toml <<EOF
name = "work"
defaultTargets = ["Work"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$REV"

[[lean_lib]]
name = "Work"
EOF
mkdir -p Work && [ -f Work.lean ] || echo "import Mathlib.Tactic" > Work.lean
lake update
lake exe cache get
echo "ready: put files under $DIR/Work/ and check one with: (cd $DIR && lake env lean Work/File.lean)"
