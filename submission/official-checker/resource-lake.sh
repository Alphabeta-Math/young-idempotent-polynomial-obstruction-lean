#!/usr/bin/env bash
# Resource-only adapter: trusted check.sh itself is unchanged.
REAL_LAKE=/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lake
if [[ ${1:-} == env && ${2:-} == lean ]]; then
  shift 2
  exec "$REAL_LAKE" env lean -j1 "$@"
fi
exec "$REAL_LAKE" "$@"
