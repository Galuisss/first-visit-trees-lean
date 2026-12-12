#!/usr/bin/env bash
set -euo pipefail

lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
goals=(
  Infinitary.representation Infinitary.bridge Infinitary.finite_parameter
  same_four different_fifth three_tests response_depth local_counterexample
  Locality.fixed Locality.active Locality.passive Locality.equal_subtrees
  main realize named_stack named_identity tlca18 read_correct arity response_beta frame_stack frame_identity exact_stack eta_test
)
for goal in "${goals[@]}"; do
  grep -Fxq "Interaction.$goal" .lake/roots
done
lake env leanexport Interaction -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
