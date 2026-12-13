#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$(pwd -P)
work=$(mktemp -d)
work=$(cd -- "$work" && pwd -P)
trap 'rm -rf -- "$work"' EXIT

check_hash() {
  local file="$1" wanted="$2" got
  got=$(python3 -E -B -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$file")
  if [[ "$got" != "$wanted" ]]; then
    printf 'Unexpected output in %s: %s (expected %s)\n' "$file" "$got" "$wanted" >&2
    cat "$file" >&2
    exit 1
  fi
}

cd "$root/lean"
unset LEAN_PATH
export LEAN_NUM_THREADS=1
pin=0df444a360eaa60ab8c11dca51a86af692955474
version=$(lean --version)
printf '%s\n' "$version"
[[ "$version" == 'Lean (version 4.33.1,'* ]] || { echo 'Expected Lean 4.33.1.' >&2; exit 1; }
deps=$(lake env printenv LEAN_PATH)
actual=$(git -C .lake/packages/mathlib rev-parse HEAD)
[[ "$actual" == "$pin" ]] || { echo 'Unexpected Mathlib revision.' >&2; exit 1; }
export LEAN_PATH="$work:$deps"

for m in TiedPalette Standard TiedBasic TiedRows TiedCols TiedSlow TiedStarts TiedFast TiedDecor TiedBridge Complete; do
  printf 'Checking %s\n' "$m"
  if ! lean -j1 -o "$work/$m.olean" "$m.lean" > "$work/$m.txt" 2>&1; then
    cat "$work/$m.txt" >&2
    exit 1
  fi
  test -s "$work/$m.olean"
  case "$m" in
    Standard) check_hash "$work/$m.txt" 33a16bcb4ce30381f8e49fc7e26b893cd0c3ff7783f44f1a979ee486ac264296 ;;
    Complete) check_hash "$work/$m.txt" e8dad5cb4670a398396a36bb66c1bb5132e345e67a30aca71b9e240f97515f6d ;;
    *) if [[ -s "$work/$m.txt" ]]; then cat "$work/$m.txt" >&2; exit 1; fi ;;
  esac
  cat "$work/$m.txt"
done

for a in AuditCore AuditBridge AuditComplete; do
  lean -j1 "$a.lean" 2>&1 | tee -a "$work/axioms.txt"
done
check_hash "$work/axioms.txt" 1913e2ddb056749488a6100a81024ae6950556ad8d6bd3b768fcffb5d8ab99ac
lean -j1 "$root/verification/Scope.lean" 2>&1 | tee "$work/scope.txt"
check_hash "$work/scope.txt" 3b70ce7c4e30b983acf3ef3b10b89e2ff3abdcf805b78eadb8560cf036b19a36

cd "$root"
python3 -E -B -c 'import sys; sys.exit(0 if __debug__ else 1)'
python3 -E -B verification/rounds.py | tee "$work/exact.txt"
python3 -E -B verification/blocks.py | tee -a "$work/exact.txt"
check_hash "$work/exact.txt" 9191fff136f2295da72fd1ca1076f69b35b895e9b0ef3fec093ce9dff4b300c7
cmp "$work/exact.txt" verification/results.txt
echo 'PASS: 11 Lean modules, 37 + 3 axiom probes, scope and both exact tests.'
