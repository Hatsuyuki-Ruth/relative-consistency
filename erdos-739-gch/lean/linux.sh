#!/bin/sh
# Run on ARM64 Linux. Only the two Lake caches are writable on the host.
set -eu
cd "$(dirname "$0")"
cache="$PWD/.lake/linux"
toolchain=${LEAN_LINUX_ROOT:-"$cache/lean"}
if [ ! -x "$toolchain/bin/lake" ]; then
    echo 'Set LEAN_LINUX_ROOT to the unpacked Linux ARM64 release for lean-toolchain.' >&2
    exit 1
fi
if [ "$#" -eq 0 ]; then set -- ./check.sh; fi
mkdir -p "$cache/project" "$cache/yes" "$cache/tools" vendor/YesMetaZFC/.lake
exec docker run --rm -i --pull=never --platform linux/arm64 --network none --read-only \
  --user "$(id -u):$(id -g)" --security-opt=no-new-privileges --cap-drop ALL \
  --pids-limit=220 --tmpfs /tmp:rw,nosuid,nodev,size=2g \
  --mount "type=bind,source=$PWD,target=/work,readonly" \
  --mount "type=bind,source=$cache/project,target=/work/.lake" \
  --mount "type=bind,source=$cache/yes,target=/work/vendor/YesMetaZFC/.lake" \
  --mount "type=bind,source=$toolchain,target=/opt/lean,readonly" \
  --mount "type=bind,source=$cache/tools,target=/tools,readonly" \
  --workdir /work --env HOME=/tmp --env LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}" \
  --env PATH=/tools/usr/bin:/opt/lean/bin:/usr/bin:/bin ubuntu:24.04 \
  sh -ec 'test "$(cat lean-toolchain)" = "leanprover/lean4:v$(lean --version | cut -d" " -f3 | tr -d ,)" ||
    { echo "Linux Lean version differs from lean-toolchain." >&2; exit 1; }
    exec "$@"' sh "$@"
