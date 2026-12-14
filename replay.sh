#!/bin/sh
# Run after lake build. The root file only imports these modules.
# Give each proof module its own leanchecker process.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
for src in OpenMultiplication/*.lean
do
    base=${src##*/}
    printf '%s\n' "OpenMultiplication.${base%.lean}"
done | lake env xargs -P "${REPLAY_JOBS:-1}" -n 1 leanchecker -v
