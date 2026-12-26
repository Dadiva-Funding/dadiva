#!/usr/bin/env bash
# Builds everything, then checks that no proof is missing and no axiom was added.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .; then
  echo "found an unproved statement or an extra axiom"; exit 1
fi
out=$(lake env lean Axioms.lean)
bad=$(echo "$out" | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$|does not depend on any axioms$" || true)
if [ -n "$bad" ]; then echo "$bad"; exit 1; fi
echo "ok: $(echo "$out" | wc -l) theorems, standard axioms only"
