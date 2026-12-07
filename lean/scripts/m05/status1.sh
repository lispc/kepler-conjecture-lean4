#!/bin/bash
# status1.sh — one compact status line for monitoring.
L=/tmp/lp-m05-pin-fleet-w1
d=$(ls $L/out/done 2>/dev/null | wc -l | tr -d ' ')
m=$(ls $L/spool/meta 2>/dev/null | wc -l | tr -d ' ')
f=$(python3 -I -c "
import json,glob
n=0
for p in glob.glob('$L/out/done/*.json'):
    try:
        if json.load(open(p))['row'].get('ax_ok')!=1: n+=1
    except Exception: pass
print(n)
" 2>/dev/null)
le=$(pgrep -x lean | wc -l | tr -d ' ')
pr=$(sysctl -n kern.memorystatus_vm_pressure_level 2>/dev/null)
rss=$(for p in $(pgrep -x lean 2>/dev/null); do ps -o rss= -p $p; done | awk '{s+=$1} END {printf "%.1f", s/1e6}')
echo "$(date '+%m-%d %H:%M') done=$d metas=$m fails=$f leans=$le pressure=$pr leanRSS=${rss}GB"
