#!/bin/sh
# Request only the transitive dependencies of the Mathlib imports we use.
set -eu
cd "$(dirname "$0")/.."
set -- $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}
             $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' OpenMultiplication/*.lean | LC_ALL=C sort -u)
test "$#" -gt 0
lake exe cache get "$@"
