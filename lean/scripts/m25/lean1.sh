#!/bin/bash
# lane single-file compile: LANE pool only (/tmp/hlp-m25-faceonly-w1/pool/lean),
# pinned toolchain leanprover/lean4:v4.32.2, explicit LEAN_PATH, 3-slot semaphore.
set -u
src="$1"; out="$2"
slot=""
while [ -z "$slot" ]; do
  if [ "$PPID" = "1" ]; then echo "[lean1] ORPHAN"; exit 90; fi
  p=$(sysctl -n kern.memorystatus_vm_pressure_level)
  if [ "$p" -ge 2 ]; then sleep 20; continue; fi
  for s in 1 2 3; do
    if mkdir /tmp/lean_slot$s.d 2>/dev/null; then slot=$s; break; fi
  done
  [ -z "$slot" ] && sleep 5
done
trap 'rmdir /tmp/lean_slot$slot.d 2>/dev/null' EXIT
cd /tmp/hlp-m25-faceonly-w1/pool/lean || exit 91
LP=$(cat /tmp/hlp-m25-faceonly-w1/scripts/lean_path.txt)
echo "[lean1] slot=$slot pool=$PWD src=$src"
LEAN_PATH="$LP" nice -n 19 elan run leanprover/lean4:v4.32.2 -- \
  lean -j 1 --threads=1 -o "$out" "$src"
rc=$?
echo "[lean1] rc=$rc"
exit $rc
