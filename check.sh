#!/bin/sh
# Install the pinned dependencies with 'sh scripts/cache.sh' on a fresh checkout.
set -eu
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--refresh) ;;
    *) echo "Usage: sh check.sh [--refresh]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build
lake env lean -DwarningAsError=true Examples.lean
if ! lake env lean -DwarningAsError=true Audit.lean > "$out/Axioms.txt"; then
    cat "$out/Axioms.txt" >&2
    exit 1
fi
if ! lake env lean -DwarningAsError=true Statements.lean > "$out/Statements.txt"; then
    cat "$out/Statements.txt" >&2
    exit 1
fi
head -n 1 "$out/Axioms.txt"
for report in Axioms.txt Statements.txt
do
    if [ "${1:-}" = --refresh ]; then
        cp "$out/$report" "$report"
    else
        diff -u "$report" "$out/$report"
    fi
done
echo "Examples and inspection reports checked."
