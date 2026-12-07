#!/bin/bash
# sync_snapshot.sh — copy the lane delivery into the snapshot (0 symlink).
set -eu
LANE=/tmp/lp-m05-pin-fleet-w1
SNAP=$HOME/c17_backup/lane_snapshots/lp-m05-pin-fleet-w1
mkdir -p "$SNAP"/{out,logs,leaves,batches,gen,docs}
cp "$LANE/docs/DELIVERY.md" "$SNAP/DELIVERY.md"
cp "$LANE/docs/Evidence.md" "$SNAP/Evidence.md"
for f in patch.diff patch-leaves.diff manifest.tsv SHA256SUMS; do
  [ -f "$LANE/delivery/$f" ] && cp "$LANE/delivery/$f" "$SNAP/$f"
done
[ -f "$LANE/delivery/batches" ] && cp -R "$LANE/delivery/batches/." "$SNAP/batches/" || true
cp "$LANE/out/rows.tsv" "$SNAP/out/rows.tsv" 2>/dev/null || true
cp "$LANE/out/leaves.tsv" "$SNAP/out/leaves.tsv" 2>/dev/null || true
cp -R "$LANE/out/done/." "$SNAP/out/done/" 2>/dev/null || true
cp "$LANE/logs/phase0_samples.tsv" "$SNAP/logs/phase0_samples.tsv" 2>/dev/null || true
for f in gen_all.log run_all.log leaves.log supervisor.log lpids.out lpids.err \
         enumerate.out sample2.out watch.log; do
  [ -f "$LANE/logs/$f" ] && cp "$LANE/logs/$f" "$SNAP/logs/$f"
done
cp "$LANE/gen/"*.py "$LANE/gen/"*.sh "$LANE/gen/README.md" "$SNAP/gen/" 2>/dev/null || true
cp "$LANE/leaves/"*.lean "$SNAP/leaves/" 2>/dev/null || true
echo "symlinks in snapshot: $(find "$SNAP" -type l | wc -l | tr -d ' ')"
du -sh "$SNAP"
