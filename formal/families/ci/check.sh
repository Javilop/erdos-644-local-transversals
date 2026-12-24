#!/usr/bin/env bash
# Build every module from source in a fresh directory, one Lean process at a time.
set -euo pipefail
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.36.0'
out="${OUT_DIR:-$PWD/logs}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp ../Spectrum.lean ../Seven.lean ./*.lean lean-toolchain ci/controls.py ci/affine.py "$build"
cd "$build"
export LEAN_PATH="$build"
lean --version | tee "$out/toolchain.txt" | grep -F 'version 4.36.0'
flags=(-j1 -DwarningAsError=true -DautoImplicit=false)
for module in Spectrum FiniteSets BuildSpectrum SixBins Classes Hall Four Charges Bound Loads Bins Tables Nine; do
  echo "Compiling $module"
  lean "${flags[@]}" -o "$module.olean" "$module.lean"
done
lean "${flags[@]}" -o Audit9.olean Audit9.lean 2>&1 | tee audit.log "$out/axioms.txt"
for module in Family Triples Parts EightLoads TenLoads EightBins TenBins MoreSpectrum Fill MinSet EightClasses EightFour EightSplit Eight TenEdges Ten \
  Seven SevenCore Pooled SevenStar SevenRules SevenBox SevenOrder SevenMiddle SevenBounded \
  SevenMinimum SevenFirst SevenSecond SevenTests SevenData SevenOrientation SevenCharge \
  SevenRows SevenNumbers SevenCompare SevenWitness SevenSupply SevenColour SevenFinal Extended; do
  echo "Compiling $module"
  lean "${flags[@]}" -o "$module.olean" "$module.lean"
done
lean "${flags[@]}" -o Audit.olean Audit.lean 2>&1 | tee additional.log "$out/extended-axioms.txt"
python3 -IB affine.py 2>&1 | tee "$out/affine.txt"
python3 -IB controls.py 2>&1 | tee "$out/controls.txt"
cp ChangedFull.log "$out/negative-full.txt"
cp Changed.log "$out/negative-signatures.txt"
for name in Seven Eight Nine Ten; do
  cp "Broken$name.log" "$out/negative-bin-$name.txt"
done
leanchecker -v --fresh Audit 2>&1 | tee "$out/kernel.txt"
grep -Fxq 'replaying Audit with --fresh' "$out/kernel.txt"
echo 'Fresh kernel replay passed for Audit and its imports.'
