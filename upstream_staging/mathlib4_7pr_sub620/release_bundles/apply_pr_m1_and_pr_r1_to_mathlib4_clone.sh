#!/bin/sh
# Turnkey Local Staging Applicator for mathlib4 Root PRs (PR_M1 and PR_R1).
#

set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
STAGING_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)

MATHLIB4_DIR=""
PR_ID=""
SKIP_BUILD=0

usage() {
  cat <<'EOF'
Usage:
  ./apply_pr_m1_and_pr_r1_to_mathlib4_clone.sh --mathlib4-dir <path> --pr <PR_M1|PR_R1> [--skip-build]

Options:
  --mathlib4-dir <path>   Path to a local `leanprover-community/mathlib4` checkout.
  --pr <PR_M1|PR_R1>      Root PR bundle to stage locally:
                            PR_M1 -> Mathlib.Analysis.Asymptotics.LogPowerSum
                            PR_R1 -> Mathlib.Analysis.Complex.SineAndPhragmenLindelof
  --skip-build            Stage file, branch, and Mathlib.lean import without running `lake build`.
  -h, --help              Show this help text.
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --mathlib4-dir)
      if [ "$#" -lt 2 ]; then
        echo "ERROR: --mathlib4-dir requires a directory argument." >&2
        exit 2
      fi
      MATHLIB4_DIR="$2"
      shift 2
      ;;
    --pr)
      if [ "$#" -lt 2 ]; then
        echo "ERROR: --pr requires PR_M1 or PR_R1." >&2
        exit 2
      fi
      PR_ID="$2"
      shift 2
      ;;
    --skip-build)
      SKIP_BUILD=1
      shift 1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ -z "$MATHLIB4_DIR" ] || [ -z "$PR_ID" ]; then
  echo "ERROR: Both --mathlib4-dir <path> and --pr <PR_M1|PR_R1> are required." >&2
  usage >&2
  exit 2
fi

if [ ! -d "$MATHLIB4_DIR" ] || [ ! -f "$MATHLIB4_DIR/Mathlib.lean" ]; then
  echo "ERROR: '$MATHLIB4_DIR' does not appear to be a mathlib4 root (missing Mathlib.lean)." >&2
  exit 1
fi

MATHLIB4_ABS=$(CDPATH= cd -- "$MATHLIB4_DIR" && pwd)

case "$PR_ID" in
  PR_M1|m1|M1)
    PR_CANON="PR_M1"
    BRANCH_NAME="feat/asymptotics-log-power-sum"
    REL_LEAN="Mathlib/Analysis/Asymptotics/LogPowerSum.lean"
    SRC_LEAN="$STAGING_ROOT/pr_m1_log_power_sum/$REL_LEAN"
    MODULE_NAME="Mathlib.Analysis.Asymptotics.LogPowerSum"
    PR_TITLE="feat(Analysis/Asymptotics): discrete log-power sum asymptotics"
    DOSSIER_FILE="$SCRIPT_DIR/PR_M1_TITLE_AND_BODY.md"
    ;;
  PR_R1|r1|R1)
    PR_CANON="PR_R1"
    BRANCH_NAME="feat/complex-sine-phragmen-lindelof"
    REL_LEAN="Mathlib/Analysis/Complex/SineAndPhragmenLindelof.lean"
    SRC_LEAN="$STAGING_ROOT/pr_r1_sine_and_phragmen_lindelof/$REL_LEAN"
    MODULE_NAME="Mathlib.Analysis.Complex.SineAndPhragmenLindelof"
    PR_TITLE="feat(Analysis/Complex): complex sine lower bounds and anisotropic right-half-plane Phragmén–Lindelöf"
    DOSSIER_FILE="$SCRIPT_DIR/PR_R1_TITLE_AND_BODY.md"
    ;;
  *)
    echo "ERROR: Unsupported --pr value '$PR_ID' (expected PR_M1 or PR_R1)." >&2
    exit 2
    ;;
esac

if [ ! -f "$SRC_LEAN" ]; then
  echo "ERROR: Staged source file not found: $SRC_LEAN" >&2
  exit 1
fi

# 1. Create or switch to local feature branch if inside a git repository
if [ -d "$MATHLIB4_ABS/.git" ] || git -C "$MATHLIB4_ABS" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  if git -C "$MATHLIB4_ABS" show-ref --verify --quiet "refs/heads/$BRANCH_NAME"; then
    git -C "$MATHLIB4_ABS" checkout "$BRANCH_NAME"
  else
    git -C "$MATHLIB4_ABS" checkout -b "$BRANCH_NAME"
  fi
fi

# 2. Copy staged drop-in Lean module
DEST_LEAN="$MATHLIB4_ABS/$REL_LEAN"
mkdir -p "$(dirname -- "$DEST_LEAN")"
cp "$SRC_LEAN" "$DEST_LEAN"

# 3. Idempotently insert sorted `public import <MODULE_NAME>` into Mathlib.lean
IMPORT_LINE="public import $MODULE_NAME"
MATHLIB_ROOT_LEAN="$MATHLIB4_ABS/Mathlib.lean"

if ! grep -Fqx "$IMPORT_LINE" "$MATHLIB_ROOT_LEAN"; then
  TMP_MATHLIB=$(mktemp "${TMPDIR:-/tmp}/mathlib_import.XXXXXX")
  awk -v newline="$IMPORT_LINE" '
    BEGIN { inserted = 0 }
    /^public import / {
      if (!inserted && newline < $0) {
        print newline
        inserted = 1
      }
    }
    { print $0 }
    END {
      if (!inserted) {
        print newline
      }
    }
  ' "$MATHLIB_ROOT_LEAN" > "$TMP_MATHLIB"
  mv "$TMP_MATHLIB" "$MATHLIB_ROOT_LEAN"
fi

# 4. Extract pure GitHub PR body markdown from dossier fence into <mathlib4>/.git/ (or /tmp)
BODY_OUT="${TMPDIR:-/tmp}/${PR_CANON}_GH_BODY.md"
awk '
  /^## 2\. Ready-to-Paste GitHub PR Body/ { in_sec = 1; next }
  in_sec && /^```markdown/ { in_code = 1; next }
  in_code && /^```$/ { exit }
  in_code { print }
' "$DOSSIER_FILE" > "$BODY_OUT"

# 5. Run local `lake build` verification unless `--skip-build` was requested
if [ "$SKIP_BUILD" -eq 0 ]; then
  echo "[BUILD] Running: (cd \"$MATHLIB4_ABS\" && lake build $MODULE_NAME)"
  (cd "$MATHLIB4_ABS" && lake build "$MODULE_NAME")
else
  echo "[SKIP-BUILD] Skipped lake build (--skip-build set)."
fi

cat <<EOF

================================================================================
[STAGED LOCALLY — READY FOR HUMAN INSPECTION]
================================================================================
  PR Bundle   : $PR_CANON
  Module      : $MODULE_NAME
  Target File : $DEST_LEAN
  Branch      : $BRANCH_NAME
  Dossier     : $DOSSIER_FILE
  PR Body     : $BODY_OUT

After human inspection of \`git -C "$MATHLIB4_ABS" diff\`, run manually:

  cd "$MATHLIB4_ABS"
  git add "$REL_LEAN" Mathlib.lean
  git commit -m "$PR_TITLE"
  git push -u origin "$BRANCH_NAME"
  gh pr create \\
    --repo leanprover-community/mathlib4 \\
    --head "$BRANCH_NAME" \\
    --title "$PR_TITLE" \\
    --body-file "$BODY_OUT"
================================================================================
EOF
