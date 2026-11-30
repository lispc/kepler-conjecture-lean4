#!/bin/bash
# Lane wkguesb-scope-pilot-w1: serial 4.32 compile of all 290 case-140 leaves.
# Guard before every compile (lean<=3, RSS<=24GB, pressure<2); PPID orphan check.
# Records rc/wall/RSS per leaf to logs/compile_all.csv.
set -u
LANE=/tmp/wkguesb-scope-pilot-w1
POOL=$LANE/pool432
OUT=$LANE/work/out140
LOGD=$LANE/logs
CSV=$LOGD/compile_all.csv
source $LANE/work/env432.sh
source ~/c17_backup/orch_guard.sh

[ -f "$CSV" ] || echo "leaf,rc,wall_s,rss_gb,bytes" >> "$CSV"

# shared f_gamma def-chain module (closer-0 leaves open it)
if [ ! -f "$POOL/Kepler/Text/TaylorSecond/WkgFGDefs.olean" ]; then
  cp "$LANE/work/WkgFGDefs.lean" "$POOL/Kepler/Text/TaylorSecond/"
  guard_wait
  /usr/bin/time -l "$LEAN" -R "$POOL" -o "$POOL/Kepler/Text/TaylorSecond/WkgFGDefs.olean" \
    "$POOL/Kepler/Text/TaylorSecond/WkgFGDefs.lean" > "$LOGD/cmp_fgdefs.out" 2> "$LOGD/cmp_fgdefs.time"
  echo "shared-defs rc=$? $(grep -E 'real' "$LOGD/cmp_fgdefs.time" | head -1)"
fi

for k in $(seq 0 289); do
  if [ "$PPID" = "1" ]; then echo "[batch] ORPHAN, suicide"; exit 90; fi
  SRC=$OUT/Wkg140L$k.lean
  DST=$POOL/Kepler/Text/TaylorSecond/Wkg140L$k.lean
  OL=$POOL/Kepler/Text/TaylorSecond/Wkg140L$k.olean
  if [ -f "$OL" ]; then echo "[batch] $k skip (olean exists)"; continue; fi
  cp "$SRC" "$DST"
  guard_wait
  T0=$(python3 -c 'import time; print(time.time())')
  /usr/bin/time -l "$LEAN" -R "$POOL" -o "$OL" "$DST" > "$LOGD/cmp_L$k.out" 2> "$LOGD/cmp_L$k.time"
  RC=$?
  T1=$(python3 -c 'import time; print(time.time())')
  RSS=$(awk '/maximum resident/{print $1/1048576}' "$LOGD/cmp_L$k.time" | tail -1)
  WALL=$(python3 -c "print(f'{$T1-$T0:.1f}')")
  BYTES=$(stat -f %z "$SRC")
  echo "$k,$RC,$WALL,$RSS,$BYTES" >> "$CSV"
  if [ "$RC" != "0" ]; then
    echo "[batch] leaf $k FAILED rc=$RC (see cmp_L$k.out)"
  else
    echo "[batch] leaf $k ok wall=${WALL}s rss=${RSS}GB"
  fi
done
echo "[batch] all done"
