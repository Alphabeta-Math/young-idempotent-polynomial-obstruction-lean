#!/usr/bin/env bash
set -euo pipefail
project_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
engine_root=${WORKFLOW_ENGINE_REPO:-$(dirname -- "$project_root")/workflow-engines}
cd -- "$engine_root"
exec bash tools/lean-workflow/run-bounded.sh "$project_root"
