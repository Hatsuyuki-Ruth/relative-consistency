#!/bin/sh
# Replay the saved proof without running Lake or rebuilding the project.
set -eu
cd "$(dirname "$0")/.."

case "${1:-}" in
  ''|--checksums) ;;
  *) printf '%s\n' 'Usage: ./verification/verify.sh [--checksums]' >&2; exit 2 ;;
esac
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c verification/SHA256SUMS >/dev/null
elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c verification/SHA256SUMS >/dev/null
else
    echo 'Install sha256sum or shasum to check the proof files.' >&2
    exit 1
fi
echo 'Source and verification checksums match.'
if [ "${1:-}" = --checksums ]; then exit 0; fi

for tool in gzip leanchecker nanoda_bin; do
    command -v "$tool" >/dev/null 2>&1 || {
        echo "Missing $tool. See verification/README.md for the replay requirements." >&2
        exit 1
    }
done

work=$(mktemp -d "${TMPDIR:-/tmp}/erdos739.XXXXXXXX")
trap 'rm -f "$work/theorem-one.export" && rmdir "$work"' EXIT
trap 'exit 1' HUP INT TERM
gzip -dc verification/theorem-one.export.gz > "$work/theorem-one.export"
echo 'Checking the saved export with the Lean kernel'
leanchecker --from-export "$work/theorem-one.export"
echo 'Checking the same proof with Nanoda'
nanoda_bin verification/nanoda.json < "$work/theorem-one.export"
