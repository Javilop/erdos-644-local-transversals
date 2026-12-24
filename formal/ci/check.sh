#!/usr/bin/env bash
# Use a clean staging directory, including for the deliberately altered claims.
set -euo pipefail
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")/.."
mkdir -p logs
logs="$PWD/logs"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp Spectrum.lean Seven.lean Audit.lean verify.py "$build"
cd "$build"
export LEAN_PATH="$build"
lean --version | grep -F 'version 4.36.0'
lean -j1 -DwarningAsError=true -o Spectrum.olean Spectrum.lean
lean -j1 -DwarningAsError=true -o Seven.olean Seven.lean
lean -j1 -DwarningAsError=true -o Audit.olean Audit.lean 2>&1 | tee audit.log
cp audit.log "$logs/axioms.txt"
python3 -B verify.py 2>&1 | tee "$logs/controls.txt"
cp changed.log "$logs/negative.txt"
leanchecker -v --fresh Audit 2>&1 | tee "$logs/kernel.txt"
grep -Fxq 'replaying Audit with --fresh' "$logs/kernel.txt"
echo 'Fresh replay of Audit including Seven and Spectrum passed.'
