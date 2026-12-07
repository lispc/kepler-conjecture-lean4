#!/bin/bash
# supervise.sh v2 — M-05 fleet supervisor with slot-aware worker count.
#
# User order 2026-12-07 evening: TEMPORARY 2 leans (fleet-only).  Slot
# discipline: my workers share the global cap (lean<=3, total RSS<=24GB,
# pressure<2) with pRuleX/dyadic/cayley — so:
#   * 2026-12-07 user order: global lean cap 3->4 (today only; RSS<=24GB and
#     pressure<2 unchanged).  DEMOTE to 1 worker immediately when pressure>=2
#     or foreign leans >=3 (3 foreign + 2 mine = 5 > 4);
#   * PROMOTE back to 2 after two consecutive good cycles (pressure<2,
#     foreign<=1);
#   * fleet end (done>=42889) -> exit with workers.state=0 (1-lane normal).
# In-flight leans are never killed; the driver is restarted only when the
# worker count must change, and only after M05 leans have drained.
LANE=/tmp/lp-m05-pin-fleet-w1
cd "$LANE/gen" || exit 1
export M05_HARD7="${M05_HARD7:-/tmp/lp-m05-pin-fleet-w1/hard7/hard_7.dat}"
mkdir -p "$LANE/logs" "$LANE/work"
log() { echo "$(date '+%F %T') $*" >> "$LANE/logs/supervisor.log"; }
done_count() { ls "$LANE/out/done" 2>/dev/null | wc -l | tr -d ' '; }
meta_count() { ls "$LANE/spool/meta" 2>/dev/null | wc -l | tr -d ' '; }
m05_leans() {
  local n=0
  for p in $(pgrep -x lean 2>/dev/null); do
    c=$(ps -o command= -p $p 2>/dev/null)
    case "$c" in *Kepler/LP/M05/T*) n=$((n+1));; esac
  done
  echo $n
}
foreign_leans() {
  local n=0
  for p in $(pgrep -x lean 2>/dev/null); do
    c=$(ps -o command= -p $p 2>/dev/null)
    case "$c" in *Kepler/LP/M05/T*) ;; *) n=$((n+1));; esac
  done
  echo $n
}
pressure() { sysctl -n kern.memorystatus_vm_pressure_level 2>/dev/null || echo 1; }
drain_m05() {  # wait for M05 leans to exit (max 240s); never kill
  local i=0
  while [ "$(m05_leans)" != "0" ] && [ $i -lt 120 ]; do sleep 2; i=$((i+1)); done
}
start_driver() {  # $1 = workers
  nohup python3 -I m05fleet.py run --workers "$1" >> "$LANE/logs/run_all.log" 2>&1 &
  echo "$1" > "$LANE/work/workers.state"
  log "driver started workers=$1 (done=$(done_count))"
}

log "supervisor v2 start pid=$$"
WANT=2; GOOD=0
while :; do
  d=$(done_count)
  if [ "$d" -ge 42889 ]; then
    log "fleet COMPLETE: all done ($d); supervisor exit"
    echo 0 > "$LANE/work/workers.state"
    pkill -f "m05fleet.py run" 2>/dev/null
    exit 0
  fi
  if ! pgrep -f "m05fleet.py gen" >/dev/null 2>&1 && [ ! -f "$LANE/spool/GEN_DONE" ]; then
    log "gen not running (metas=$(meta_count)), restarting"
    nohup python3 -I m05fleet.py gen >> "$LANE/logs/gen_all.log" 2>&1 &
    sleep 5
  fi

  pr=$(pressure); fl=$(foreign_leans)
  if [ "$pr" -ge 2 ] || [ "$fl" -ge 3 ]; then
    WANT=1; GOOD=0
  else
    GOOD=$((GOOD+1))
    if [ "$GOOD" -ge 1 ]; then WANT=2; fi
  fi
  cur=$(cat "$LANE/work/workers.state" 2>/dev/null || echo 0)
  drv=$(pgrep -f "m05fleet.py run" | wc -l | tr -d ' ')

  if [ "$cur" != "$WANT" ] || [ "$drv" -eq 0 ]; then
    if [ "$drv" -gt 0 ]; then
      log "worker change $cur -> $WANT (pressure=$pr foreign=$fl): stopping driver"
      pkill -f "m05fleet.py run" 2>/dev/null
      drain_m05
    fi
    start_driver "$WANT"
  fi
  sleep 120
done
