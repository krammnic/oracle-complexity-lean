#!/usr/bin/env bash
# From the project root, run 'lake env bash check.sh'.
set -euo pipefail
cd "$(dirname "$0")"
exec python3 check.py
