# Delivery Report — `slim-certp-certd-w1` (Direction 3A)

## Summary

Replaced all **5 giant 1st-gen `Kepler/Interval/Cases/` Bernstein-peel files** (**91,183 lines / 986.78 MB (941.07 MiB) `.olean`**) — including the **#1 Lean 4.36 blocker `CQITNPEAx3725403817/CertP.lean` (700.13 MB `.olean`)** — with **2 compact Golden-4-Stack modules** (**480 lines / 2.76 MB (2.63 MiB) `.olean`**) under `lean/Kepler/Nli/Slim/`.

- **Files**: 5 legacy files deleted, 2 compact files added (net **-3 files**; git policy: `TRACKED`, `≤ 20 files & ≤ 5,000 lines`)
- **Lines**: **91,183 → 480 lines** (**-90,703 lines / -99.47% / 190.0× smaller**)
- **`.olean` footprint**: **986.78 MB (941.07 MiB) → 2.76 MB (2.63 MiB)** (**-984.03 MB / -938.44 MiB saved / -99.72% / 358.0× smaller**)
- **`CertP.olean` alone**: **700.13 MB → 0.966 MB** (**724.5× smaller**)
- **Total compile time (all 2 new + 4 rewired consumers)**: **67.04 s** (Peak RSS ≤ **5,999 MiB**, single-threaded `--threads=1` under 3-slot guard)
- **Trust**: Zero `sorry` / `admit` / `axiom` / `native_decide`; every replacement theorem and all 4 rewired consumer theorems verified `[propext, Classical.choice, Quot.sound]`; both new modules include kernel-checked negative controls (`= false := by decide`).

## Algorithms & Architecture

1. **`lean/Kepler/Nli/Slim/DeltaXCorners.lean`** (321 lines, 1.79 MB `.olean`, 14.22 s compile, 5,487 MiB peak RSS):
   - Replaces all 4 legacy `CertD.lean` files (`CQITNPEAx3725403817`, `CFWGKMBZ`, `C4717061266`, `C2125338128M` — 64,405 lines / 286.65 MB `.olean` combined).
   - Uses coordinate-wise quadratic concavity of `deltaX` (`coeff(x_i^2) = -x_(i±3) ≤ 0` on the positive orthant) + degree-3 integer scaling (`deltaXZ`) + single kernel `by decide` 64-corner check (`allCornersDeltaXZ`) on tiny-denominator outer boxes:
     - `cqitnpea_certD_pos`: `D=1`, `[5,8] × [4,7]^2 × [4,5] × [4,7]^2` (`min deltaXZ = 120 > 0`)
     - `cfwgkmbz_certD_pos`: `D=4`, `[23/4,29/4] × [16/4,33/4]^5` (`min deltaXZ = 1,914 > 0`)
     - `c2125338128m_certD_pos`: `D=4`, `[16/4,26/4]^5 × [16/4,37/4]` (`min deltaXZ = 962 > 0`)
     - `c4717061266_certD_pos`: `D=1`, `[4,7]^6` (`min deltaXZ = 98 > 0`)
   - Negative control: `neg_ctrl_deltaXZ : allCornersDeltaXZ 4 7 4 7 4 7 4 7 4 7 4 30 = false := by decide` (`min = -4,410`).
   - Imports only `Kepler.Text.SphereKit` (zero dependency on legacy `Interval` / `Has1Family` / `TaylorCert`).

2. **`lean/Kepler/Nli/Slim/QitnpeaCertP.lean`** (159 lines, 0.97 MB `.olean`, 24.37 s compile, 5,999 MiB peak RSS):
   - Replaces `CQITNPEAx3725403817/CertP.lean` (26,778 lines / 700.13 MB `.olean`).
   - Uses `Kepler.Text.TaylorSecond.NLI6.BernPoly` (0 subdivision leaves, single kernel `by decide` over 1,215 unnormalized integer Bernstein terms, max 56-bit integers) on the clean outer box `D=100` (`x1 ∈ [5.75, 7.03]`, `x2,x3,x5,x6 ∈ [4, 6.77]`, `x4 ∈ [4, 4.42]`) with upper constant `1/1250 ≥ 4*(115/8192)^2`:
     `1250 * deltaX4(X)^2 - X1 * deltaX(X) > 0` (`min UB coeff = 5,011,279,260 > 0`), lifted to the exact `certP_pos` inequality using `DeltaXCorners.cqitnpea_certD_pos`.
   - Negative control: `neg_ctrl_certP : allPos (polyToUB (pTrim (mkPolyCertP 100))) = false := by decide`.

## Exact Before / After Metrics

### Deleted Legacy Files (5 files)
| File | Lines | Source | `.olean` (MB / MiB) |
|---|---:|---:|---:|
| `lean/Kepler/Interval/Cases/CQITNPEAx3725403817/CertP.lean` | 26,778 | 7.57 MiB | 700.13 MB (667.70 MiB) |
| `lean/Kepler/Interval/Cases/CQITNPEAx3725403817/CertD.lean` | 16,094 | 1.55 MiB | 100.45 MB (95.80 MiB) |
| `lean/Kepler/Interval/Cases/CFWGKMBZ/CertD.lean` | 16,104 | 1.37 MiB | 81.66 MB (77.88 MiB) |
| `lean/Kepler/Interval/Cases/C4717061266/CertD.lean` | 16,103 | 1.17 MiB | 66.58 MB (63.50 MiB) |
| `lean/Kepler/Interval/Cases/C2125338128M/CertD.lean` | 16,104 | 1.00 MiB | 37.95 MB (36.19 MiB) |
| **Total Deleted** | **91,183** | **12.65 MiB** | **986.78 MB (941.07 MiB)** |

### New Compact Modules & Rewired Consumers (all compiled `rc=0` with all 5 legacy `.olean` absent from `pool_lib`)
| Module | Lines | Wall Time | Peak RSS | `.olean` |
|---|---:|---:|---:|---:|
| `Kepler.Nli.Slim.DeltaXCorners` (NEW) | 321 | 14.22 s | 5,487.06 MiB | 1.79 MB (1,748.0 KiB) |
| `Kepler.Nli.Slim.QitnpeaCertP` (NEW) | 159 | 24.37 s | 5,999.08 MiB | 0.97 MB (943.7 KiB) |
| `Kepler.Interval.Cases.CQITNPEAx3725403817` (rewired, 4 lines) | 416 | 12.49 s | 5,723.14 MiB | 583.1 KiB |
| `Kepler.Interval.Cases.CFWGKMBZ` (rewired, 2 lines) | 225 | 5.29 s | 5,423.95 MiB | 167.1 KiB |
| `Kepler.Interval.Cases.C2125338128M` (rewired, 2 lines) | 152 | 5.05 s | 5,415.89 MiB | 191.3 KiB |
| `Kepler.Interval.Cases.C4717061266` (rewired, 2 lines) | 228 | 5.62 s | 5,425.39 MiB | 218.9 KiB |

> **Follow-up note**: `lean/Kepler/Interval/Cases/CQITNPEAx3725403817/CertA.lean` (3,670 lines / 7.2 MiB `.olean`, out of scope for these 5 targets) is a multidegree `(2,1,1,1,1,1)` polynomial (96 terms) and can trivially be absorbed into `QitnpeaCertP.lean` in a tiny follow-up if desired.

## Landing Procedure (for Orchestrator)

1. Apply `patch.diff` (adds `lean/Kepler/Nli/Slim/{DeltaXCorners,QitnpeaCertP}.lean` and rewires the 4 consumer modules — `git apply --check` verified clean):
   ```bash
   git apply ~/c17_backup/lane_snapshots/slim-certp-certd-w1/patch.diff
   ```
2. Delete the 5 unreferenced legacy files (listed in `delete_legacy.txt`) and their stale `.olean` files:
   ```bash
   xargs git rm < ~/c17_backup/lane_snapshots/slim-certp-certd-w1/delete_legacy.txt
   rm -f lean/.lake/build/lib/lean/Kepler/Interval/Cases/CQITNPEAx3725403817/{CertP,CertD}.olean \
         lean/.lake/build/lib/lean/Kepler/Interval/Cases/{CFWGKMBZ,C4717061266,C2125338128M}/CertD.olean
   ```
   (Optionally also land `gen/gen_slim_certp_certd.py` under `codegen/slim_certp_certd/` and register in `codegen/REGISTRY.tsv`.)
3. Compile in topological order via 3-slot guard (`DeltaXCorners` -> `QitnpeaCertP` -> the 4 `Cases/*.lean` consumers -> `Kepler.Nli.Assembly.Nli` -> `Kepler.Assembly` -> `Kepler.Final`), and re-run `#print axioms Kepler.the_kepler_conjecture_e2e`.

## Verbatim `#print axioms` Logs

### `Kepler.Nli.Slim.DeltaXCorners`
```text
'Kepler.Nli.Slim.DeltaXCorners.neg_ctrl_deltaXZ' does not depend on any axioms
'Kepler.Nli.Slim.DeltaXCorners.cqitnpea_certD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Slim.DeltaXCorners.cfwgkmbz_certD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Slim.DeltaXCorners.c2125338128m_certD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Slim.DeltaXCorners.c4717061266_certD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
### `Kepler.Nli.Slim.QitnpeaCertP`
```text
'Kepler.Nli.Slim.QitnpeaCertP.neg_ctrl_certP' depends on axioms: [propext, Quot.sound]
'Kepler.Nli.Slim.QitnpeaCertP.cqitnpea_certP_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
### `Kepler.Interval.Cases.CQITNPEAx3725403817`
```text
'_private.Kepler.Interval.Cases.CQITNPEAx3725403817.0.Kepler.Interval.Cases.iteTree_eq_atn2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Kepler.Interval.Cases.CQITNPEAx3725403817.0.Kepler.Interval.Cases.evalReal_eq_dihY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Kepler.Interval.Cases.CQITNPEAx3725403817.0.Kepler.Interval.Cases.arctanT1Box' depends on axioms: [propext]
'_private.Kepler.Interval.Cases.CQITNPEAx3725403817.0.Kepler.Interval.Cases.halfPiBox' depends on axioms: [propext]
'_private.Kepler.Interval.Cases.CQITNPEAx3725403817.0.Kepler.Interval.Cases.dyadic_toReal_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Interval.Cases.CQITNPEAx3725403817_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
### `Kepler.Interval.Cases.CFWGKMBZ`
```text
'_private.Kepler.Interval.Cases.CFWGKMBZ.0.Kepler.Interval.Cases.evalReal_eq_yOfX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Kepler.Interval.Cases.CFWGKMBZ.0.Kepler.Interval.Cases.dyadic_toReal_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Interval.Cases.CFWGKMBZ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
### `Kepler.Interval.Cases.C2125338128M`
```text
'_private.Kepler.Interval.Cases.C2125338128M.0.Kepler.Interval.Cases.evalReal_eq_deltaX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Interval.Cases.C2125338128M_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
### `Kepler.Interval.Cases.C4717061266`
```text
'_private.Kepler.Interval.Cases.C4717061266.0.Kepler.Interval.Cases.evalReal_eq_deltaY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Kepler.Interval.Cases.C4717061266.0.Kepler.Interval.Cases.dyadic_toReal_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Interval.Cases.C4717061266_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
