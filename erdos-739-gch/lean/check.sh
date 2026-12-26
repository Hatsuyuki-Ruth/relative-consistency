#!/bin/sh
set -eu
cd "$(dirname "$0")"

case "${1:-}" in
  '') replay=0 ;;
  --replay) replay=1 ;;
  *) echo 'Usage: ./check.sh [--replay]' >&2; exit 2 ;;
esac

# Use native Lake when available. The offline runner keeps Linux build
# products separate from those of the native toolchain.
if ! command -v lake >/dev/null 2>&1 && [ -x .lake/linux/lean/bin/lake ]; then
  exec ./linux.sh ./check.sh "$@"
fi

lake --wfail build Erdos739 Solution
lake env lean -DwarningAsError=true Check.lean
if [ "$replay" = 1 ]; then lake env sh ./replay.sh; fi
