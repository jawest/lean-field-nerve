#!/bin/sh
# Build this package, run the kernel audit and regressions, then consume
# only its public root from an independent Lake package.
set -eu
cd "$(dirname "$0")"
python3 verify.py
lake build
lake env lean --tstack=65536 Audit.lean
lake env lean --tstack=65536 Tests.lean
echo "FieldNerve regression tests passed"
(cd downstream && lake build)
echo "Downstream Lake client passed"
