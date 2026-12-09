#!/bin/bash
# Independent check of the formalization with the external type checker nanoda.
# Usage (from lean/): scripts/check_nanoda.sh <lean4export binary> <nanoda_bin> [work directory]
# lean4export must be built at the tag v4.33.0 (https://github.com/leanprover/lean4export) and
# nanoda_bin from https://github.com/ammkrn/nanoda_lib. The export contains MembraneDetPos.mainTheorem,
# the declarations listed in scripts/CheckArticle.lean and all their dependencies (Mathlib included).
set -e
EXPORTER="$1"; NANODA="$2"; WORK="${3:-$(mktemp -d)}"
[ -x "$EXPORTER" ] && [ -x "$NANODA" ] || { echo "usage: $0 <lean4export> <nanoda_bin> [workdir]"; exit 2; }
mkdir -p "$WORK"
MODS=$(grep "^import" scripts/CheckArticle.lean | awk '{print $2}')
NAMES=$( (echo MembraneDetPos.mainTheorem; grep -h "^#print axioms" scripts/CheckArticle.lean scripts/CheckAxioms.lean | awk '{print $3}') | sort -u)
lake env "$EXPORTER" $MODS -- $NAMES > "$WORK/export.ndjson"
cat > "$WORK/config.json" <<JSON
{
  "export_file_path": "$WORK/export.ndjson",
  "num_threads": 8,
  "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_axioms": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
"$NANODA" "$WORK/config.json"
