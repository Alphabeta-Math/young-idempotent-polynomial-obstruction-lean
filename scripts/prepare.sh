#!/usr/bin/env bash
set -euo pipefail
project_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd -- "$project_root"
lake update
lake exe cache get
python3 scripts/prepare_owner.py
python3 scripts/prepare_type_a_owner.py
