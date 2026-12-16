# Delivery Report — Lane `ox-rest92-waveB-w1`

**Date**: 2026-12-11
**Verified Against Main Repo HEAD**: `dbc2e59f8` (main repo strictly read-only; `git status --short` clean)
**Result**: **38 / 38 CLOSED (`−38 SORRIED`)** — ALL remaining Wave B Ox debts (`11 W1_F4` + `21 W2_F3` + `6 W0_L0`) proved cleanly with **Standard Three axioms** (`[propext, Classical.choice, Quot.sound]`), **0 `sorryAx`**, **0 `native_decide`**, bringing the **ENTIRE `Ox` family (`Kepler.Assembly.nliOx3q1h`, all 230 / 230 Ox inequalities!) to 100% Standard Three / zero `sorryAx`!**

---

## 1. Executive Summary & Architecture

Completely orthogonal to landed `WaveA/` (`1c83d26da`), all new Wave B artifacts live cleanly under `Kepler.Nli.OxCompact.WaveB.*` with **zero modifications** to `Kepler/Nli/Engines/OxCompact/*`:

1. **Zero-Conflict Linear-Region Schläfli Extension (`WaveB/DerivExtCore.lean` + `WaveB/DerivExt.lean`)**:
   - `DerivExtCore.lean` (`73 L`, **strict zero-Mathlib**, imports ONLY `OxCompact.Y4MonoCore`, compiles in `0.31 s` / `0.39 GiB` RSS): appends 11 nodes onto `mkOxDerivNodes` for linear-`lmfun` derivatives `.d4Lin` (`lmMask 3 = true`) and `.d1Lin` (`lmMask 0 = true`) via `pi/2 + atan(-dX_opp / (2*y_j*sqrt(Delta)))` (valid unconditionally even where `dX_0 < 0`).
   - `DerivExt.lean` (`1,210 L`, compiles in `62.02 s` / `5.93 GiB` RSS): proves `dXPartY4_pos_wingSlab` (valid for all `y4 ∈ [2, 2.6508]` with `y2 ≤ 2.30`), `dXPartY2_pos_y1ge252`, `dXPartY2_pos_y4ge223`, `oxDeriv2_mono_Bb` (zero `dXPartY2` side condition!), `oxDerivD4Lin_mono_B`, `oxGenFCfg_hasDerivAt_y4_lin`, `oxGenFCfg_hasDerivAt_y1_lin`, `oxDerivExtV4_pos_of_compact`, `oxDebt_pin_y4_lin`, `oxDebt_pin_y1_lin`, and **4 genuine kernel negative controls** (`by decide`).
2. **Cross-Debt Shared Derivative Bank (`WaveB/SharedDeriv/`, 60 modules)**:
   - **25 shared derivative certificates** (`5 d4Lin` + `2 d1` + `18 d2`, totaling **`2,206` cert leaves** across 58 zero-Mathlib shards, peak shard RSS `<= 4.13 GiB`), slashing ~1,600+ redundant derivative leaves across all 32 active debts via `boxSubB` + `oxDerivD4Lin_mono_B` + `oxDeriv2_mono_Bb`/`oxDeriv2_mono_B_Bb`!
3. **All 38 Wave B Debts (`WaveB/Ox<debt>/`, 169 modules) + `CloseWaveB.lean`**:
   - **32 active debts** (`3,935` cert leaves + `1,607` mirror leaves across 99 zero-Mathlib shards, `<= 48` leaves/shard, peak shard RSS `<= 5.25 GiB`) using 7-orbit V4 wing-slab collapse + root/per-orbit `y4`/`y1` MVT pinning.
   - **6 zero-leaf L0 dominance closures** (`n2_i8 ← n2_i9`, `n2_i10 ← n4_i8`, `n2_i37 ← n2_i36`, `n1_i35 ← n1_i33`, `n1_i6 ← n1_i4`, `n1_i34 ← n1_i35`), each proved in 6 lines of `linarith` (`~4.5 s` each).
   - **Total Wave B Compile Cost (all 232 modules)**: **`6.73 h` real / `6.58 CPU·h` user** for **`6,141` total cert leaves** (vs `2,933–4,009 h` `CUR 12-10` recost — **`~460×–630×` speedup!**; well below the `8.1 CPU·h` estimate!).
   - **Total `.olean` footprint for all 232 `WaveB/` modules**: **`53.6 MiB`**.
   - **Isolated `Kepler/Nli/Assembly/Nli.lean` compile**: `rc=0` in `317.7 s` (`299.9 s` user, `11.04 GiB` RSS), confirming **`Kepler.Assembly.nliOx3q1h`** (all 230/230 Ox debts) is **100% Standard Three (`0 sorryAx`)**!

---

## 2. Shared Derivative Bank (`WaveB.SharedDeriv`, 60 modules)

| Key | Mode | Cert L | Mirror L | Shards | Meas Real (s) | Meas User (s) | Max RSS (GiB) | Covers |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `d4_n2i9` | `d4Lin` | 183 | 378 | 4 | 725.7 | 716.1 | 4.11 | `n2_i9,n3_i8,n4_i8` |
| `d4_n2i1` | `d4Lin` | 125 | 237 | 3 | 522.8 | 514.8 | 4.05 | `n2_i1,n2_i0,n3_i0,n3_i1,n2_i2` |
| `d4_n2i36` | `d4Lin` | 55 | 98 | 2 | 221.3 | 217.8 | 3.67 | `n2_i36,n2_i11,n3_i11,n4_i14,n2_i14,n3_i14` |
| `d4_n4i6` | `d4Lin` | 53 | 94 | 2 | 211.0 | 207.9 | 3.71 | `n4_i6` |
| `d4_n2i32` | `d4Lin` | 44 | 72 | 1 | 169.3 | 167.0 | 4.00 | `n2_i32` |
| `d1_n2i34` | `d1` | 16 | 21 | 1 | 44.6 | 43.8 | 2.84 | `n2_i34` |
| `d1_n2i14` | `d1` | 8 | 6 | 1 | 21.8 | 21.3 | 2.53 | `n2_i14` |
| `d2_n3i33` | `d2` | 279 | 0 | 6 | 1044.5 | 1031.0 | 4.13 | `n3_i33,n2_i34,n2_i35` |
| `d2_n2i9` | `d2` | 98 | 0 | 3 | 360.2 | 355.1 | 3.85 | `n2_i9,n3_i8` |
| `d2_n4i8` | `d2` | 79 | 0 | 2 | 280.3 | 276.7 | 3.97 | `n4_i8` |
| `d2_n1i33` | `d2` | 92 | 0 | 2 | 336.5 | 332.5 | 4.12 | `n1_i33,n1_i39` |
| `d2_n3i4` | `d2` | 178 | 0 | 4 | 643.8 | 634.7 | 4.10 | `n3_i4,n2_i4` |
| `d2_n3i45` | `d2` | 166 | 0 | 4 | 580.6 | 572.1 | 4.04 | `n3_i45,n2_i22` |
| `d2_n3i3` | `d2` | 126 | 0 | 3 | 432.2 | 426.8 | 4.04 | `n3_i3` |
| `d2_n1i24` | `d2` | 81 | 0 | 2 | 284.6 | 281.0 | 4.05 | `n1_i24` |
| `d2_n2i0` | `d2` | 63 | 0 | 2 | 223.5 | 220.4 | 3.84 | `n2_i0,n3_i0` |
| `d2_n2i1` | `d2` | 61 | 0 | 2 | 218.9 | 216.1 | 3.86 | `n2_i1` |
| `d2_n4i6` | `d2` | 69 | 0 | 2 | 241.6 | 238.4 | 3.90 | `n4_i6` |
| `d2_n2i36` | `d2` | 61 | 0 | 2 | 220.1 | 217.0 | 3.81 | `n2_i36` |
| `d2_n2i11` | `d2` | 64 | 0 | 2 | 223.0 | 220.0 | 3.82 | `n2_i11,n3_i11,n4_i14,n2_i14,n3_i14` |
| `d2_n3i5` | `d2` | 110 | 0 | 3 | 382.1 | 377.0 | 3.99 | `n3_i5,n2_i6` |
| `d2_n2i32` | `d2` | 39 | 0 | 1 | 132.7 | 131.0 | 3.92 | `n2_i32` |
| `d2_n2i2` | `d2` | 36 | 0 | 1 | 136.1 | 134.2 | 3.95 | `n2_i2,n3_i1` |
| `d2_n1i3` | `d2` | 80 | 0 | 2 | 271.7 | 268.3 | 4.01 | `n1_i3` |
| `d2_n1i5` | `d2` | 40 | 0 | 1 | 133.3 | 131.7 | 3.99 | `n1_i5,n1_i4` |
| **SharedDeriv Subtotal (+Cfg/Main)** | **25 certs** | **2,206** | **906** | **58** | **8089.4 (134.8m)** | **7976.7** | **7.28** | **All 32 active debts** |

---

## 3. Complete 38-Debt Triage & Measured Performance Table (`triage_waveB_38.tsv`)

| Debt | Wave | HOL L | Strategy | Dim | Deriv Deps | Cert L | Mirror | Shards | Meas Real (s) | Meas User (s) | Max RSS (GiB) | Status |
|---|---|---:|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `n3_i33` | `W1_F4` | 38,693 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i33` | 365 | 84 | 8 | 1378.6 | 1352.2 | 5.93 | **CLOSED** |
| `n2_i9` | `W1_F4` | 34,919 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i9+d2_n2i9` | 120 | 45 | 3 | 444.2 | 421.6 | 5.61 | **CLOSED** |
| `n3_i8` | `W1_F4` | 33,287 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i9+d2_n2i9` | 127 | 43 | 3 | 508.3 | 498.3 | 5.62 | **CLOSED** |
| `n2_i34` | `W1_F4` | 30,380 | `Y1lo+W7(cut=54/25)+fY4` | 5D | `d1_n2i34+d2_n3i33` | 152 | 59 | 4 | 677.0 | 635.7 | 5.57 | **CLOSED** |
| `n2_i35` | `W1_F4` | 27,817 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i33` | 274 | 55 | 6 | 1126.8 | 1108.0 | 5.79 | **CLOSED** |
| `n4_i8` | `W1_F4` | 26,094 | `Y4lo+W7(cut=57/25)` | 5D | `d4_n2i9+d2_n4i8` | 33 | 13 | 1 | 134.7 | 130.7 | 5.50 | **CLOSED** |
| `n1_i33` | `W1_F4` | 22,261 | `W7(cut=11/5)+fY4/1` | 6D | `d2_n1i33` | 188 | 84 | 5 | 808.0 | 774.8 | 5.71 | **CLOSED** |
| `n3_i4` | `W1_F4` | 17,632 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i4` | 222 | 73 | 5 | 921.9 | 906.0 | 5.73 | **CLOSED** |
| `n3_i45` | `W1_F4` | 17,509 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i45` | 302 | 149 | 7 | 1250.6 | 1229.9 | 5.80 | **CLOSED** |
| `n3_i3` | `W1_F4` | 16,788 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i3` | 312 | 146 | 7 | 1302.6 | 1282.0 | 5.83 | **CLOSED** |
| `n1_i24` | `W1_F4` | 16,730 | `W7(cut=57/25)+fY4/1` | 6D | `d2_n1i24` | 60 | 19 | 2 | 256.9 | 251.0 | 5.53 | **CLOSED** |
| `n2_i22` | `W2_F3` | 15,726 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i45` | 166 | 76 | 4 | 662.4 | 650.9 | 5.69 | **CLOSED** |
| `n2_i0` | `W2_F3` | 15,390 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i1+d2_n2i0` | 75 | 33 | 2 | 306.8 | 300.3 | 5.56 | **CLOSED** |
| `n2_i1` | `W2_F3` | 15,363 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i1+d2_n2i1` | 75 | 33 | 2 | 306.4 | 299.9 | 5.56 | **CLOSED** |
| `n3_i0` | `W2_F3` | 14,931 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i1+d2_n2i0` | 66 | 31 | 2 | 272.9 | 266.7 | 5.55 | **CLOSED** |
| `n4_i6` | `W2_F3` | 12,211 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n4i6+d2_n4i6` | 79 | 49 | 2 | 314.4 | 307.9 | 5.56 | **CLOSED** |
| `n2_i36` | `W2_F3` | 12,197 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i36+d2_n2i36` | 71 | 30 | 2 | 275.5 | 267.6 | 5.55 | **CLOSED** |
| `n3_i5` | `W2_F3` | 11,865 | `W7(cut=56/25)+fY4/1` | 6D | `d2_n3i5` | 59 | 15 | 2 | 230.3 | 225.2 | 5.53 | **CLOSED** |
| `n2_i11` | `W2_F3` | 11,710 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i36+d2_n2i11` | 67 | 30 | 2 | 255.9 | 250.6 | 5.55 | **CLOSED** |
| `n2_i6` | `W2_F3` | 11,545 | `W7(cut=56/25)+fY4/1` | 6D | `d2_n3i5` | 59 | 15 | 2 | 239.6 | 234.1 | 5.53 | **CLOSED** |
| `n2_i32` | `W2_F3` | 11,219 | `Y4lo+W7(cut=54/25)+fY1` | 5D | `d4_n2i32+d2_n2i32` | 123 | 75 | 3 | 497.1 | 479.3 | 5.63 | **CLOSED** |
| `n1_i39` | `W2_F3` | 11,144 | `W7(cut=11/5)+fY4/1` | 6D | `d2_n1i33` | 88 | 38 | 2 | 378.5 | 368.8 | 5.57 | **CLOSED** |
| `n3_i11` | `W2_F3` | 10,565 | `Y4lo+W7(cut=11/5)` | 5D | `d4_n2i36+d2_n2i11` | 70 | 41 | 2 | 302.4 | 276.0 | 5.56 | **CLOSED** |
| `n2_i4` | `W2_F3` | 10,548 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n3i4` | 162 | 41 | 4 | 655.9 | 643.4 | 5.67 | **CLOSED** |
| `n2_i2` | `W2_F3` | 10,323 | `Y4lo+W7(cut=56/25)` | 5D | `d4_n2i1+d2_n2i2` | 29 | 12 | 1 | 118.2 | 114.4 | 5.50 | **CLOSED** |
| `n3_i1` | `W2_F3` | 9,735 | `Y4lo+W7(cut=56/25)` | 5D | `d4_n2i1+d2_n2i2` | 28 | 12 | 1 | 109.6 | 105.7 | 5.50 | **CLOSED** |
| `n4_i14` | `W2_F3` | 9,729 | `Y4lo+W7(cut=11/5)+fY1` | 5D | `d4_n2i36+d2_n2i11` | 72 | 31 | 2 | 280.5 | 274.4 | 5.56 | **CLOSED** |
| `n1_i3` | `W2_F3` | 9,507 | `W7(cut=57/25)` | 6D | `d2_n1i3` | 50 | 13 | 2 | 211.5 | 206.6 | 5.51 | **CLOSED** |
| `n2_i14` | `W2_F3` | 8,581 | `Y4lo+Y1lo+W7(cut=11/5)` | 4D | `d4_n2i36+d1_n2i14+d2_n2i11` | 48 | 26 | 1 | 193.4 | 188.7 | 5.54 | **CLOSED** |
| `n1_i5` | `W2_F3` | 8,553 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n1i5` | 162 | 102 | 4 | 674.1 | 663.0 | 5.67 | **CLOSED** |
| `n3_i14` | `W2_F3` | 8,347 | `Y4lo+W7(cut=11/5)` | 5D | `d4_n2i36+d2_n2i11` | 73 | 42 | 2 | 305.6 | 296.2 | 5.56 | **CLOSED** |
| `n1_i4` | `W2_F3` | 8,345 | `W7(cut=54/25)+fY4/1` | 6D | `d2_n1i5` | 158 | 92 | 4 | 644.2 | 633.9 | 5.67 | **CLOSED** |
| `n2_i8` | `W0_L0` | 26,697 | `L0-dom(n2_i9,linarith)` | 0D | `n2_i9` | 0 | 0 | 0 | 4.6 | 2.5 | 5.38 | **CLOSED** |
| `n2_i10` | `W0_L0` | 18,081 | `L0-dom(n4_i8,linarith)` | 0D | `n4_i8` | 0 | 0 | 0 | 4.5 | 2.4 | 5.38 | **CLOSED** |
| `n2_i37` | `W0_L0` | 11,480 | `L0-dom(n2_i36,linarith)` | 0D | `n2_i36` | 0 | 0 | 0 | 4.6 | 2.6 | 5.38 | **CLOSED** |
| `n1_i35` | `W0_L0` | 7,497 | `L0-dom(n1_i33,linarith)` | 0D | `n1_i33` | 0 | 0 | 0 | 4.5 | 2.5 | 5.38 | **CLOSED** |
| `n1_i6` | `W0_L0` | 2,293 | `L0-dom(n1_i4,linarith)` | 0D | `n1_i4` | 0 | 0 | 0 | 4.5 | 2.4 | 5.38 | **CLOSED** |
| `n1_i34` | `W0_L0` | 0 | `L0-dom(n1_i35,linarith)` | 0D | `n1_i35` | 0 | 0 | 0 | 4.5 | 2.4 | 5.38 | **CLOSED** |
| **38-Debt Subtotal** | **11 F4 + 21 F3 + 6 L0** | **585,692** | — | — | — | **3,935** | **1,607** | **99** | **16071.9 (267.9m)** | **15658.7** | **5.93** | **38/38** |

---

## 4. Verbatim `#print axioms` (`logs/ProbeWaveB.log`, `rc=0`, `5.96 s`)

```text
'Kepler.Assembly.nliOx3q1h' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.oxDerivExtV4_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.oxDerivD4Lin_mono_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.oxDeriv2_mono_Bb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.oxDebt_pin_y4_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.oxDebt_pin_y1_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveB.neg_d4Lin_unsplit_root_rejected' depends on axioms: [propext]
'Kepler.Nli.OxCompact.WaveB.neg_d4Lin_bad_sqrt_rejected' depends on axioms: [propext]
'Kepler.Nli.OxCompact.WaveB.neg_d1Lin_unsplit_root_rejected' depends on axioms: [propext]
'Kepler.Nli.OxCompact.WaveB.neg_d1Lin_oob_leaf_rejected' depends on axioms: [propext, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i33' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i35' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i33' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i24' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i36' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i39' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i37' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i35' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Verification & ADR-10 Static Audit Checklist

- **Top-level `nliOx3q1h` capstone & 38/38 Wave B theorems**: All strictly `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, **0 `native_decide`**.
- **4 genuine kernel negative controls** (`DerivExt.lean`, `by decide`):
  - `neg_d4Lin_unsplit_root_rejected` (`[propext]`)
  - `neg_d4Lin_bad_sqrt_rejected` (`[propext]`)
  - `neg_d1Lin_unsplit_root_rejected` (`[propext]`)
  - `neg_d1Lin_oob_leaf_rejected` (`[propext, Quot.sound]`)
- **Byte-for-byte `Nli.lean` statement match**: 38/38 verbatim match verified against HEAD `dbc2e59f8`.
- **Zero forbidden tokens**: Static comment-stripped audit across all 232 `.lean` files (`32,017 L` total; 230 generated = `30,717 L`; max file = `1242 L` `[Kepler/Nli/OxCompact/WaveB/SharedDeriv/Main.lean]`): **0** `sorry`, **0** `admit`, **0** `axiom`, **0** `native_decide`, **0** unmatched `-/` sequences.
- **Zero-Mathlib split (`forbid_heavy_imports=True`)**: Verified on all **191** zero-Mathlib modules (`DerivExtCore.lean`, 33 `Cfg.lean`, 157 shard files). All generated defs use `noncomputable def`; every shard has `<= 48` leaves.
- **ADR-10 Codegen Policy**: `lean/Kepler/Nli/OxCompact/WaveB/*` gitignored (except tracked hand-written `DerivExtCore.lean` & `DerivExt.lean`) + tracked `codegen/nli_ox_compact/emit_ox_waveB.py` + `codegen/nli_ox_compact/manifest_ox_waveB.sha256` + `codegen/REGISTRY.tsv` + compact `certs/` JSON.
- **Dual-sided patches verified (`git apply --check` PASS on HEAD `dbc2e59f8`)**:
  - `patch.diff` (`236,334 B`): `.gitignore`, `codegen/REGISTRY.tsv`, `emit_ox_waveB.py`, `manifest_ox_waveB.sha256`, `DerivExtCore.lean`, `DerivExt.lean`, and `Nli.lean` (1 import + 38 1-line delegations).
  - `patch_nli_only.diff` (`62,430 B`): `Nli.lean` wiring only.
  - `nli_wiring_waveB.tsv`: 38-row machine-readable wiring manifest.
- **Main repo untouched & 0 symlinks**: `git status --short` clean; 0 symlinks in workspace and backup snapshot.

---

## 6. Fast Landing Instructions (Pre-Compiled `.olean`s Included!)

1. `git apply patch.diff` (applies cleanly on HEAD `dbc2e59f8`).
2. Copy compact JSON certs to `codegen/nli_ox_compact/certs_waveB/` (optional for deterministic rebuild) and copy generated sources `src/Kepler/Nli/OxCompact/WaveB/` into `lean/Kepler/Nli/OxCompact/WaveB/` (verified via `shasum -a 256 -c codegen/nli_ox_compact/manifest_ox_waveB.sha256`).
3. Either copy pre-compiled `.olean`s from `oleans/Kepler/Nli/OxCompact/WaveB/` (`53.6 MiB`, binary-compatible with HEAD `dbc2e59f8` — zero `Engines/OxCompact/` edits!) into `lean/.lake/build/lib/lean/Kepler/Nli/OxCompact/WaveB/`, OR recompile in topological order via 5-slot guard.
4. Recompile `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final` (5-slot guarded, `--threads=1`), and run orchestrator `#print axioms Kepler.Assembly.nliOx3q1h` and `Kepler.the_kepler_conjecture_e2e` diff!
