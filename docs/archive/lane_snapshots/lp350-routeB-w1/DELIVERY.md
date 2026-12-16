# Delivery Report — Lane `lp350-routeB-w1`

**Target:** `Kepler.Assembly.lpIneqStatement_111` (HOL LP #111 `3508342905`, `lean/Kepler/Assembly/LpIneqProps.lean:1294-1302`), wired to `Kepler.Assembly.nliLp_3508342905` (`lean/Kepler/Nli/Assembly/Nli.lean:5559`).  
**Base HEAD:** `d8650510bca8ca61bf675579eaf480d33277fce9` (main repo strictly untouched: `git status --short` empty).  
**Status:** **CLOSED (Pure Standard Three — `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`).**

---

## 1. Exact Leaf Counts & Architecture Summary

Route B reduces the 6D inequality to 4D in two exact monotonicity pins on `{P ≥ 98, y2 ≤ y3}` (using `TaumMonoBridge.taumCombo_wing`, `TaumSlotKit.taumCombo_monoOn_y4`, `TaumSlotKitDirty.taumCombo_monoOn_y1`, and `LP829Res.lp232_proved` for `deltaY > 0`):

| Step | Module Root | Space & Box | Certified Leaves | Breakdown | Wing-Pruned | Atan Forms / Tags | Min Slack |
|---|---|---|---:|---|---:|---|---|
| **Step 1 (`num1_y4`)** | `Taum350B.Num1Y4.NRoot` | 6D y-space, `y4 ∈ [3.01, 3.36]`, `y2 ≤ y3` | **59** | 47 `N` + 12 `P` | 2 | 0 atan / 0 sqrt / 0 inv | `N: 3.123e+01`, `P: 1.730e+01` |
| **Step 2 (`dF/dy1`)** | `Taum350B.DY1.DRoot` | 5D y-space, `y4 = 3.01`, `y2 ≤ y3` | **640** | 621 `D` + 19 `P` | 46 | 100% `orig` (1 sqrt, 1 atan): `(11,)`×619, `(12,)`×2 | `D: 8.263e-04`, `P: 4.347e+00` |
| **Step 3 (`4D F`)** | `Taum350B.F4D.FRoot` | 4D x-space, `x0 = 4, x3 = 90601/10000`, `x1 ≤ x2` | **277** | 268 `F` + 9 `P` | 19 | 100% `orig` (4 sqrt, 3 atan): `(11,11,11)`×267, `(11,12,11)`×1 | `F: 1.225e-04`, `P: 1.433e+01` |
| **Total** | `Taum350B.StmtBridge` | 41 new Lean modules (`Base`, `Py*`, `Num1Y4/*`, `DY1/*`, `F4D/*`, `NegControl`, `StmtBridge`) | **976** | 936 target + 40 `P` | 67 | **0 `half` leaves needed** | — |

Key algebraic bridge (`Taum350B.Base.slotDerivY1_eq_dy1Target`): proves exact equality between `Kepler.Nli.Kc.slotDerivY1 (7573/10000) y1 y2 y3 y4 y5 y6` and the 1-sqrt / 1-atan semi-factored target `dy1Target ![y1, y2, y3, y4, y5, y6]` (verified symbolically in SymPy and to `1.15e-40` at 40-digit precision before Lean proof).

---

## 2. Build Telemetry (Wall Time, Peak RSS, `.olean` Size)

All 42 modules (41 deliverable modules + `AxiomAudit`) compiled sequentially via `/tmp/lp350-routeB-w1/run_lean.sh` (1 Lean process at a time, global 3-slot semaphore + RSS < 22.5 GB + pressure < 2 + PPID=1 orphan guard, ZERO symlinks in `olean/`):

- **Modules compiled:** 42 / 42 (`rc = 0`, `err = 0`)
- **Total compile wall time:** `2,999.06 s` (`49.98 min`)
- **Peak RSS:** `12.168 GB` (`DY1/Shard13`)
- **Total `Taum350B/` `.olean` size:** `54,640 KB` (`53.36 MB`, `du -sh`: `53M`; excluding 4 KB `AxiomAudit.olean`)

### Per-Module Breakdown

| Module | Leaves (`target + P`, `pruned`) | Wall (s) | Peak RSS (GB) | `.olean` (KB) |
|---|---:|---:|---:|---:|
| `Base` | — | 12.91 | 5.610 | 4,864 |
| `Py` | — | 4.01 | 5.458 | 248 |
| `PyAlign` | — | 6.43 | 5.557 | 1,084 |
| `PyCommon` | — | 4.02 | 5.483 | 348 |
| `Num1Y4/N` | — | 4.58 | 5.523 | 2,376 |
| `Num1Y4/NAlign` | — | 6.76 | 5.573 | 1,212 |
| `Num1Y4/NCommon` | — | 6.49 | 5.486 | 400 |
| `Num1Y4/NRoot` | 47 + 12 = 59 (2 pruned) | 52.77 | 9.904 | 1,316 |
| `DY1/D` | — | 31.25 | 5.536 | 2,096 |
| `DY1/AD0` | — | 39.04 | 6.532 | 5,876 |
| `DY1/AD1` | — | 33.83 | 6.539 | 5,876 |
| `DY1/DCommon` | — | 5.55 | 5.533 | 1,040 |
| `DY1/Shard00` | 50 + 6 = 56 (0 pruned) | 190.36 | 11.594 | 968 |
| `DY1/Shard01` | 59 + 5 = 64 (2 pruned) | 206.20 | 11.295 | 1,112 |
| `DY1/Shard02` | 47 + 0 = 47 (0 pruned) | 157.45 | 8.253 | 860 |
| `DY1/Shard03` | 51 + 0 = 51 (0 pruned) | 167.81 | 11.860 | 924 |
| `DY1/Shard04` | 27 + 0 = 27 (19 pruned) | 89.91 | 9.378 | 856 |
| `DY1/Shard05` | 32 + 0 = 32 (0 pruned) | 108.57 | 8.494 | 624 |
| `DY1/Shard06` | 33 + 0 = 33 (0 pruned) | 124.80 | 7.151 | 636 |
| `DY1/Shard07` | 60 + 2 = 62 (1 pruned) | 219.53 | 9.560 | 1,084 |
| `DY1/Shard08` | 26 + 2 = 28 (0 pruned) | 115.07 | 5.759 | 524 |
| `DY1/Shard09` | 49 + 4 = 53 (0 pruned) | 166.65 | 9.747 | 932 |
| `DY1/Shard10` | 57 + 0 = 57 (0 pruned) | 187.82 | 10.923 | 1,020 |
| `DY1/Shard11` | 41 + 0 = 41 (0 pruned) | 130.18 | 10.430 | 768 |
| `DY1/Shard12` | 27 + 0 = 27 (24 pruned) | 87.73 | 9.543 | 936 |
| `DY1/Shard13` | 62 + 0 = 62 (0 pruned) | 198.01 | 12.168 | 1,116 |
| `DY1/DRoot` | — | 9.12 | 5.513 | 436 |
| `F4D/F0` | — | 5.11 | 5.482 | 784 |
| `F4D/AF0` | — | 15.92 | 5.899 | 2,944 |
| `F4D/AF1` | — | 21.16 | 5.899 | 2,944 |
| `F4D/FCommon` | — | 16.34 | 5.523 | 768 |
| `F4D/Shard00` | 50 + 8 = 58 (6 pruned) | 100.40 | 10.262 | 1,256 |
| `F4D/Shard01` | 27 + 1 = 28 (1 pruned) | 54.78 | 7.956 | 648 |
| `F4D/Shard02` | 62 + 0 = 62 (0 pruned) | 119.66 | 10.965 | 1,248 |
| `F4D/Shard03` | 28 + 0 = 28 (0 pruned) | 57.07 | 8.167 | 624 |
| `F4D/Shard04` | 21 + 0 = 21 (12 pruned) | 45.68 | 7.230 | 784 |
| `F4D/Shard05` | 54 + 0 = 54 (0 pruned) | 104.09 | 10.258 | 1,088 |
| `F4D/Shard06` | 26 + 0 = 26 (0 pruned) | 53.52 | 7.923 | 588 |
| `F4D/FRoot` | — | 3.98 | 5.483 | 120 |
| `NegControl` | 3 pos probes + 2 neg controls | 10.40 | 6.155 | 40 |
| `StmtBridge` | — | 20.54 | 5.596 | 1,272 |
| `AxiomAudit` | — | 3.56 | 5.351 | 4 |

---

## 3. Positive 1-Leaf Probes & Negative Controls (`Taum350B.NegControl`)

Compiled and verified **prior** to compiling all DY1/F4D shards (`wall = 10.40s`, `rss = 6.155GB`, `rc = 0`):

- `probe_num1_leaf0`: Step 1 `Num1Y4` leaf 0 positive check — **PASS**
- `probe_dy1_leaf0`: Step 2 `DY1` leaf 0 positive check — **PASS**
- `probe_f4d_leaf0`: Step 3 `F4D` leaf 0 positive check — **PASS**
- `neg_control_dy1_fullbox`: full 5D box single-leaf `pCheckFuseSymK2T ... = false` (`by decide +kernel`) — **PASS**
- `neg_control_f4d_fullbox`: full 4D box single-leaf `pCheckFuseSymK2T ... = false` (`by decide +kernel`) — **PASS**

Verbatim `logs/NegControl.out`:
```text
'Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl.probe_num1_leaf0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl.probe_dy1_leaf0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl.probe_f4d_leaf0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl.neg_control_dy1_fullbox' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Taum350B.NegControl.neg_control_f4d_fullbox' depends on axioms: [propext, Quot.sound]
```

---

## 4. Verbatim `#print axioms` Audit

### `AxiomAudit.lean` (`logs/AxiomAudit.out`):
```text
Kepler.Text.TaylorSecond.NLI6.Taum350B.lpIneqStatement_111_proved : Kepler.Assembly.lpIneqStatement_111
'Kepler.Text.TaylorSecond.NLI6.Taum350B.lpIneqStatement_111_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Standalone `nliLp_3508342905` Wiring Probe (`logs/WiringProbe.log`):
```text
'Kepler.Assembly.nliLp_3508342905_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Patch & Deliverable Files

- **Patch:** `/tmp/lp350-routeB-w1/patch.diff` (3,917,309 bytes; adds 41 new Lean files under `lean/Kepler/Text/TaylorSecond/NLI6/Taum350B/**` + wires `nliLp_3508342905` in `lean/Kepler/Nli/Assembly/Nli.lean`).
- **Verification:** `git -C ~/repos/kepler-conjecture-lean4 apply --check /tmp/lp350-routeB-w1/patch.diff` exited with **`rc = 0`**.
- **Main repo status:** `git -C ~/repos/kepler-conjecture-lean4 status --short` is empty (zero edits to tracked files).
- **Prebuilt `.olean`s:** `/tmp/lp350-routeB-w1/olean/Kepler/Text/TaylorSecond/NLI6/Taum350B/**` (53.36 MB, 0 symlinks).
- **Scripts & logs:** `/tmp/lp350-routeB-w1/run_lean.sh`, `/tmp/lp350-routeB-w1/scripts/{verify_math.py,search_all_routeB.py,emit_all.py,build_phase.sh,make_patch.py,WiringProbe.lean}`, `/tmp/lp350-routeB-w1/out/{step1_num1y4.json,step2_dy1.json,step3_f4d.json,manifest.json}`, `/tmp/lp350-routeB-w1/logs/bench.tsv`.
