#!/bin/sh
# Run inside the environment prepared by check.sh --replay.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/erdos739.XXXXXXXX")
trap 'rm -f "$work/proofs" "$work/check.json" && rmdir "$work"' EXIT

# Export the selected results and their dependencies, including library declarations.
leanexport Erdos739 -- \
  Erdos739.Direct.theoremOne Erdos739.Direct.theoremOneConsistency \
  Erdos739.Direct.relativeConsistency Erdos739.Direct.not_derives_galvin \
  Erdos739.Direct.countermodel Erdos739.Direct.FinalOrder.gap \
  Erdos739.Direct.stage_chromatic Erdos739.Direct.commonLadder > "$work/proofs"

echo 'Replaying the exported declarations in the Lean kernel'
leanchecker --from-export "$work/proofs"

echo 'Checking the same export with Nanoda'
cat > "$work/check.json" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [
    "Erdos739.Direct.theoremOneConsistency",
    "Erdos739.Direct.relativeConsistency",
    "Erdos739.Direct.not_derives_galvin"
  ],
  "pp_options": {"proofs": false},
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
nanoda_bin "$work/check.json" < "$work/proofs"
