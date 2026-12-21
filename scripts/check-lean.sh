#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build
lake env lean scripts/CheckAxioms.lean
printf '%s\n' 'The 14- and 18-bit counterexamples each use only propext, Classical.choice, and Quot.sound.'
