# Delivery Report — `t11-has1-has140-close-w1`

> **Date**: 2026-12-10  
> **Scope**: Close **ALL 14 remaining `T11-has1` open sorrys** (`−14 SORRIED`, completing **33/33 = 100%** of the `7550003505` triple family!) + standalone **29-leaf / 45.6 s / 164 KB** `Has140` replacement proof for `T11Pilot755` (`2_2_2`, replacing 354 files / 288k LOC / 1.35 GB `.olean`).  
> **Trust**: Strictly **Standard Three** (`[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, **0 `native_decide`**, **0 new axioms**, **0 statement edits**).  
> **Main repo**: Strictly untouched (`git status --short` = empty); zero edits to any existing `Has140` file (`Has140Core`, `Has140Align`, `Has140BernPrereqs`, `Has140MonoKit`, `Has140CloseKit`, `Close444`, `CloseW1/W2/W3`, `manifest_has140.sha256` all 100% untouched!).

---

## 1. Key Mathematical Improvement Beyond Upstream Blueprint

The upstream blueprint (`early-nli-lp-accel-audit-w1`, §1.1) projected **3,123 3D leaves / 1.97 CPU·h** across all 14 `T11-has1` debts (1,376 `1lo` + 1,747 `1hi`).

During formalization in `Has140Slot1Kit.lean`, we discovered a further **2.16×** simplification:

1. **Universal `Lmin` annihilation of `1hi` for 12/14 debts**:
   - Define `affLmin a b := 0.68 + 0.59 * (a + b)`. Every active `{0, 3, 4}`-slot satisfies `affLmin a b ≤ y`.
   - Two tiny 75-term `BernPoly` certificates (`cert_P3915_Lmin_{3374,3375}`) prove `targetP3d(3.915^2, affLmin(y1,y3)^2, 3.01^2) > 0` on **ALL** of `[2, 2.52]^3`.
   - Since `targetP3d` is concave in `x4` (`targetP3d_concave_x4'`), positive at `3.01^2`, and increasing in `x5, x6`, **any `1`-slot adjacent to ANY `{0, 3, 4}`-slot unconditionally flattens down to `3.01` across `[2, 2.52]^3` with ZERO `1hi` strips**!
   - This eliminates `1hi` completely for **12 of the 14 debts** (`1_4_4, 1_3_4, 1_3_3, 1_2_4, 1_2_3, 1_1_4, 1_1_3, 0_1_4, 0_1_3, 0_1_2, 0_1_1, 0_0_1`).
2. **Exact `C4` quasiconcavity push for the ONLY 2 debts that enter `1hi` (`1_2_2` and `1_1_2`)**:
   - Outside `C4 = [2.34, 2.52] × [2, 2.26]^2`, four 75-term `BernPoly` certs (`P3915_O1_{3374,3375}`, `P3915_O2_{3374,3375}`) give `targetP3d(3.915^2, 3.01^2, 3.01^2) > 0`, flattening `1`-slots down to `3.01`.
   - Inside `C4`, when `targetP3d(y4^2, 3.01^2, 3.01^2) ≥ 0`, concavity flattens `y4 → 3.01` directly at any `(y5, y6)`. When `< 0`, concavity forces `targetP3d(t^2, 3.01^2, 3.01^2) < 0` on `[y4, 3.915]`, pushing `y4 → 3.915` at `y5 = y6 = 3.01`; one 27-term `BernPoly` (`cert_eulerAX_C4`) proves `eulerAX(3.915^2, 3.01^2, 3.01^2) > 0` on all of `C4`, supplying BOTH `deltaX > 0` (via `deltaSupply782`) and `eulerAX ≥ 0` on `C4`.
   - For `1_1_2`, `C4` and `C6` are disjoint (`y3 ≤ 2.26 < 2.34`), and `swap13` maps `C6` identically onto `C4`, so only **1** `1hi` strip (35 leaves) is needed.
3. **Final realized cost**:
   - **All 14 `T11-has1` debts**: **1,448 total 3D leaves** (1,393 main / 0 euler / 55 sym; only 72 `1hi` leaves total), compiled in **`3,059.6 s = 0.850 CPU·h`** (vs `CUR 12-10` `41.61–53.89 h` = **49×–63×**, vs `HOL` `1,563.27 h` = **1,839×**!), total Cert `.olean` = **`3.05 MB`**!
   - **`2_2_2` bonus (`T11Pilot755` replacement)**: **29 leaves** (21 main / 0 euler / 8 sym), compiled in **`40.1 s` (`Cert222`) + `5.5 s` (`Close222`) = `45.6 s`**, total `.olean` = **`164 KB`** (vs `354` files / `1,354 MB` / `6.9 h` = **545× faster / 8,250× smaller**!).

---

## 2. Per-Module Build Metrics (Lean 4.32.2, `--threads=1`, 5-slot cooperative guard)

| Module | Strips | Leaves (main/eul/sym) | LOC | Compile (s) | Peak RSS (MB) | `.olean` |
|---|---:|---|---:|---:|---:|---:|
| `Has140Slot1Kit.lean` | — | 10 `BernPoly` + 1 NC | 1,124 | 90.5 | 5,952.4 | 8.5 MB |
| `Cert113.lean` | 1 | 29 (27/0/2) | 85 | 57.3 | 4,405.3 | 85.4 KB |
| `Cert123.lean` | 1 | 32 (32/0/0) | 91 | 70.8 | 5,333.1 | 96.1 KB |
| `Cert133.lean` | 1 | 41 (36/0/5) | 109 | 79.8 | 6,043.2 | 96.0 KB |
| `Cert112.lean` | 2 (`1lo`+`1hi`) | 54 (52/0/2) | 146 | 103.2 | 5,619.7 | 125.4 KB |
| `Cert114.lean` | 1 | 58 (52/0/6) | 173 | 107.6 | 5,319.2 | 162.8 KB |
| `Cert144.lean` (+2 NC) | 1 | 66 (58/0/8) | 203 | 125.7 | 5,489.4 | 183.6 KB |
| `Cert134.lean` | 1 | 67 (67/0/0) | 191 | 151.8 | 6,429.4 | 202.3 KB |
| `Cert124.lean` | 2 | 74 (74/0/0) | 186 | 173.6 | 6,648.0 | 153.9 KB |
| `Cert122.lean` (+4 NC) | 4 (`3 lo`+`1 hi`) | 84 (80/0/4) | 256 | 169.8 | 5,467.0 | 193.0 KB |
| `Cert011.lean` | 2 | 88 (76/0/12) | 244 | 152.2 | 4,339.6 | 203.7 KB |
| `Cert012.lean` | 2 | 95 (95/0/0) | 274 | 201.8 | 4,762.9 | 232.4 KB |
| `Cert013.lean` | 4 | 141 (141/0/0) | 372 | 321.1 | 6,491.6 | 302.3 KB |
| `Cert014.lean` | 3 | 188 (188/0/0) | 487 | 411.1 | 6,747.6 | 382.6 KB |
| `Cert001.lean` (+2 NC) | 10 (`m0=4`) | 431 (415/0/16) | 1,096 | 933.5 | 7,100.0 | 638.6 KB |
| `CloseHas1.lean` | 14 debts | — | 641 | 14.3 | 5,640.9 | 1.1 MB |
| **`Cert222.lean`** *(bonus)* | 1 (`ord123`) | 29 (21/0/8) | 85 | 40.1 | 3,351.0 | 68.0 KB |
| **`Close222.lean`** *(bonus)* | 1 debt | — | 41 | 5.5 | 5,514.4 | 96.0 KB |
| `ProbeHas1.lean` | 15+9 axioms | — | 58 | 4.1 | 5,498.6 | — |
| Isolated `Nli.lean` | all 14 wired | — | — | 324.6 | 11,118.6 | — |
| `ProbeNliAxioms.lean` | 14+1 axioms | — | 23 | 5.7 | 9,157.7 | — |

- All 15 `Cert*.lean` files are **strictly zero-Mathlib** (`import Kepler.Nli.Has140.Has140Core` ONLY), enforced by `codegen/lib/emit.py` (`forbid_heavy_imports=True`), `noncomputable def` trees, `≤ 39` main leaves per `by decide`.
- `manifest_has140_has1.sha256` verified `15/15` entries; existing `manifest_has140.sha256` untouched.

---

## 3. Verbatim `#print axioms` Output

### 3.1 Directly on isolated `Kepler.Nli.Assembly.Nli` (`logs/ProbeNliAxioms.log`)

```text
'Kepler.Assembly.nliT11_7550003505_1_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_2_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_1_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_0_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_0_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_0_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_0_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliT11_7550003505_0_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Has140.Close222.mainEstimate_7550003505_2_2_2_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.2 Kernel-Checked Negative Controls (9 total, `logs/ProbeHas1.log`)

All 9 negative controls prove `= false` directly in Lean's kernel via `by decide`:
- `Slot1Kit.nc_bad_P3915_full`: `p3d3915BoxPoly` over unsplit `[2, 2.52]^3` rejected (`= false`)
- `Cert144.nc_bad_thresh_144`, `Cert144.nc_unsplit_root_144`: corrupted threshold (`3212/1000`) & unsplit root box rejected (`= false`)
- `Cert122.nc_bad_thresh_122`, `Cert122.nc_unsplit_root_122`: `1lo` corrupted threshold & unsplit root rejected (`= false`)
- `Cert122.nc_bad_thresh_122_hi`, `Cert122.nc_unsplit_root_122_hi`: `1hi` corner box `C4` corrupted threshold & unsplit root rejected (`= false`)
- `Cert001.nc_bad_thresh_001`, `Cert001.nc_unsplit_root_001`: `0_0_1` corrupted threshold & unsplit root rejected (`= false`)

```text
'Kepler.Nli.Has140.Slot1Kit.nc_bad_P3915_full' depends on axioms: [propext, Quot.sound]
'Kepler.Nli.Has140.Cert144.nc_bad_thresh_144' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert144.nc_unsplit_root_144' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert122.nc_bad_thresh_122' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert122.nc_unsplit_root_122' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert122.nc_bad_thresh_122_hi' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert122.nc_unsplit_root_122_hi' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert001.nc_bad_thresh_001' depends on axioms: [propext]
'Kepler.Nli.Has140.Cert001.nc_unsplit_root_001' depends on axioms: [propext]
```

---

## 4. `Nli.lean` Diff Summary & Landing Checklist

### Tracked Files in `patch.diff` (9 files, `git apply --check` PASS)
1. `lean/Kepler/Nli/Has140/Has140Slot1Kit.lean` *(new, 1,124 L)*
2. `lean/Kepler/Nli/Has140/CloseHas1.lean` *(new, 641 L)*
3. `lean/Kepler/Nli/Has140/Close222.lean` *(new, 41 L — standalone optional `2_2_2` replacement)*
4. `lean/Kepler/Nli/Assembly/Nli.lean` *(+1 import `CloseHas1`, 14 one-line delegations for `1_4_4`, `1_3_4`, `1_3_3`, `1_2_4`, `1_2_3`, `1_2_2`, `1_1_4`, `1_1_3`, `1_1_2`, `0_1_4`, `0_1_3`, `0_1_2`, `0_1_1`, `0_0_1`; `2_2_2` left untouched for coordinator's optional `T11Pilot755` swap/deletion)*
5. `codegen/nli_has140/emit_has140_has1.py` *(new ADR-10 generator)*
6. `codegen/nli_has140/emit_close_has1.py` *(new closure emitter)*
7. `codegen/nli_has140/manifest_has140_has1.sha256` *(new 15-entry sha256 manifest)*
8. `codegen/nli_has140/cert_meta_has1.json` *(new metadata)*
9. `codegen/REGISTRY.tsv` *(+1 row `nli_has140_has1`)*

### Gitignored Generated Certificates (15 files matching existing `.gitignore` rule `lean/Kepler/Nli/Has140/Cert*.lean`)
Reproducible via:
```bash
python3 codegen/nli_has140/emit_has140_has1.py \
  --out-dir lean/Kepler/Nli/Has140 \
  --manifest codegen/nli_has140/manifest_has140_has1.sha256 \
  --meta-json codegen/nli_has140/cert_meta_has1.json
```
And both the 15 generated `Cert*.lean` sources AND their verified `.olean` artifacts are backed up in `~/c17_backup/lane_snapshots/t11-has1-has140-close-w1/` (0 symlinks) for fast landing / reference.
