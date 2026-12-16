# Delivery Report — Lane `ox-rest92-waveA-w1` (Wave A: ALL 54 / 54 Ox Debts Closed)

**Date**: 2026-12-10  
**Base Repo HEAD**: `3421f9fe8` (main repo strictly read-only; `git status` clean)  
**Result**: **54 / 54 CLOSED (`−54 SORRIED`)** — ALL 49 open `W3_F2F1` debts + ALL 5 intra-Wave-A `W0_L0` zero-leaf debts proved cleanly with **Standard Three axioms** (`[propext, Classical.choice, Quot.sound]`), **0 `sorryAx`**, **0 `native_decide`**, **0 deferred debts**, **0 cross-wave dependencies** (100% orthogonal to sibling `WaveB`).

---

## 1. Executive Summary & Measured Performance

- **Total Wave A Modules**: **231 `.lean` files** (`24,461` lines, max file `ExtBridge.lean` = `1454` lines, **`174` strict zero-Mathlib modules** passing `forbid_heavy_imports=True`), **`57.57 MiB`** total `.olean` footprint.
- **Shared Derivative Clustering Dividend**:
  - `d4Lm` (`y4 ≤ 2*h0`, `hasBump = false`): **18 debts** (`382 L` unshared) → **3 shared clusters (`99 L`, −74%)** via `oxDerivD4Lm_mono_B`!
  - `d2` (`y2 ≤ c_w`): **49 debts** (`2,791 L` unshared) → **8 shared multi-debt clusters (`600 L` covering 26 debts) + 23 singleton `d2` (`1,186 L`) = `1,786 L` (−36%)** via `oxDeriv2_mono_B_Bb`!
  - **Grand Total Cert Leaves**: **`3,807` leaves** (`699` SharedDeriv + `15` own `d1` + `1,186` own `d2` + `1,907` face), down **`1,248` leaves (−24.7%)** from `5,055` unshared leaves (`4,994` panorama).
- **Measured Total Compile Time (strictly sequential `≤ 1` lean, 5-slot guarded)**:
  - **Total User**: **`4.11 CPU·h`** (`246.9 min`, **~1.5 CPU·h under the `5.6 CPU·h` estimate!**)
  - **Total Wall**: **`4.22 h`** (`253.2 min`)
  - **Peak Shard RSS**: **`5.07 GiB`** (`< 5.1 GiB`); **Peak WaveA Wrapper RSS**: **`6.10 GiB`** (`ExtBridge`: `5.98 GiB`, `SharedDeriv.Main`: `6.10 GiB`).
- **Isolated `Nli.lean` Compile**: `rc = 0` (`309.1 s` real / `302.0 s` user, `sorry` count `236 → 182`, exact `−54`).
- **Deterministic ADR-10 Rebuild**: `emit_ox_waveA.py` rebuilds all 229 generated files from compact `certs/` JSON (`1.77 MiB`) in **`0.5 s`** with **100% byte-for-byte SHA-256 match** against `manifest_ox_waveA.sha256`!

## 2. Architecture (Zero File Conflict with `WaveB` & `Engines/OxCompact/`)

- **`Kepler.Nli.OxCompact.WaveA.ExtCore`** (`73 L`, tracked, strict zero-Mathlib, `0.27 s / 0.38 GiB`): `mkOxD4LmNodes`, `checkD4LmBatch`, `pinAllWingsBox`.
- **`Kepler.Nli.OxCompact.WaveA.ExtBridge`** (`1,454 L`, tracked, `45.12 s / 5.98 GiB`):
  - 3-term algebraic `dXPartY 4` / `dXPartY 2` positivity on Wave A wide boxes (`wideBoxA_gt`, `wideBoxA_n4i4`, `wideBoxA_n2i3`).
  - `oxDebt_wing_pin_all4`: full-wing pinning (`W7_6D(FULL)`) directly to single 2D face `pinAllWingsBox` (17 debts).
  - `oxGenFCfg_hasDerivAt_y4_lm`, `oxDerivD4Lm_pos_of_compact`, `oxDerivD4Lm_mono_B`, `oxDebt_pin_y4_lm`: full `d4Lm` (`y4 ≤ 2*h0`, `hasBump = false`) soundness & MVT pinning (18 debts).
  - **3 genuine kernel negative controls** (`neg_d4lm_unsplit_root_rejected`, `neg_d4lm_bad_sqrt_rejected`, `neg_d4lm_oob_leaf_rejected`).
- **`Kepler.Nli.OxCompact.WaveA.SharedDeriv`** (`24` modules, `.gitignore` + manifest): 3 shared `d4Lm` + 8 shared `d2` clusters (`699` leaves, `42.6 min`).
- **`Kepler.Nli.OxCompact.WaveA.Ox*`** (`204` modules, `.gitignore` + manifest): 49 active + 5 L0 zero-leaf closures (`3,108` leaves).
- **`Kepler.Nli.OxCompact.WaveA.CloseWaveA`** (`1` module): unified re-export of all 54 `nliOx3q1h_*_proof` theorems → **1 single `import` line** in `Nli.lean`!

## 3. SharedDeriv Clusters (11 Clusters, 699 Leaves)

| Key | Kind | Cert Leaves | Covered Wave A Debts |
|---|---|---:|---|
| `d4_00` | `d4Lm` | 28 | `n4_i11`, `n2_i38` |
| `d4_01` | `d4Lm` | 53 | `n2_i25`, `n2_i26`, `n3_i27`, `n2_i16`, `n3_i41`, `n2_i18`, `n4_i21`, `n3_i21`, `n2_i29`, `n3_i20`, `n2_i43` |
| `d4_02` | `d4Lm` | 18 | `n4_i15`, `n2_i15`, `n3_i39`, `n2_i39`, `n3_i15` |
| `d2_00` | `d2` | 73 | `n2_i25`, `n2_i26` |
| `d2_01` | `d2` | 48 | `n4_i15`, `n2_i15` |
| `d2_02` | `d2` | 60 | `n2_i16`, `n3_i20`, `n4_i21`, `n3_i21` |
| `d2_03` | `d2` | 164 | `n3_i22`, `n2_i45`, `n3_i26`, `n3_i25`, `n2_i24`, `n4_i28`, `n2_i31` |
| `d2_04` | `d2` | 89 | `n2_i41`, `n2_i20`, `n2_i19` |
| `d2_05` | `d2` | 56 | `n1_i23`, `n1_i25`, `n1_i26`, `n1_i29`, `n1_i16` |
| `d2_06` | `d2` | 51 | `n1_i41`, `n1_i42` |
| `d2_07` | `d2` | 59 | `n1_i36`, `n1_i43` |

## 4. All 54 Closed Wave A Debts

| # | Declaration | Weapon | `d4_ref` | `d2` | `d1` | Face Cert | Mirror | Meas User (s) | Status |
|---:|---|---|---|---|---:|---:|---:|---:|---|
| 1 | `nliOx3q1h_n4_i22` | `W7_6D` | — | 122 L | 0 | 57 | 21 | 663.9 | **CLOSED (Std3)** |
| 2 | `nliOx3q1h_n4_i4` | `W7_6D` | — | 86 L | 0 | 56 | 15 | 555.8 | **CLOSED (Std3)** |
| 3 | `nliOx3q1h_n1_i32` | `W7_6D` | — | 54 L | 0 | 43 | 11 | 367.7 | **CLOSED (Std3)** |
| 4 | `nliOx3q1h_n4_i11` | `Y4W7` | `d4_00` | 47 L | 0 | 34 | 15 | 298.6 | **CLOSED (Std3)** |
| 5 | `nliOx3q1h_n2_i38` | `Y4W7` | `d4_00` | 44 L | 0 | 34 | 15 | 283.2 | **CLOSED (Std3)** |
| 6 | `nliOx3q1h_n1_i27` | `W7_6D` | — | 57 L | 0 | 36 | 8 | 366.4 | **CLOSED (Std3)** |
| 7 | `nliOx3q1h_n2_i25` | `Y4W7` | `d4_01` | `d2_00` | 0 | 71 | 46 | 287.5 | **CLOSED (Std3)** |
| 8 | `nliOx3q1h_n2_i26` | `Y4W7` | `d4_01` | `d2_00` | 0 | 73 | 45 | 280.1 | **CLOSED (Std3)** |
| 9 | `nliOx3q1h_n4_i15` | `Y4W7` | `d4_02` | `d2_01` | 0 | 64 | 35 | 260.1 | **CLOSED (Std3)** |
| 10 | `nliOx3q1h_n2_i15` | `Y4Y1W7` | `d4_02` | `d2_01` | 8 | 50 | 26 | 224.9 | **CLOSED (Std3)** |
| 11 | `nliOx3q1h_n3_i39` | `Y4W7` | `d4_02` | 49 L | 0 | 64 | 37 | 428.8 | **CLOSED (Std3)** |
| 12 | `nliOx3q1h_n2_i16` | `Y4W7` | `d4_01` | `d2_02` | 0 | 64 | 42 | 256.9 | **CLOSED (Std3)** |
| 13 | `nliOx3q1h_n3_i15` | `Y4W7` | `d4_02` | 53 L | 0 | 30 | 12 | 309.6 | **CLOSED (Std3)** |
| 14 | `nliOx3q1h_n1_i41` | `W7_6D` | — | `d2_06` | 0 | 43 | 19 | 184.3 | **CLOSED (Std3)** |
| 15 | `nliOx3q1h_n3_i27` | `Y4W7` | `d4_01` | 59 L | 0 | 75 | 46 | 526.4 | **CLOSED (Std3)** |
| 16 | `nliOx3q1h_n3_i22` | `FULL` | — | `d2_03` | 0 | 5 | 0 | 25.1 | **CLOSED (Std3)** |
| 17 | `nliOx3q1h_n3_i41` | `Y4W7` | `d4_01` | 55 L | 0 | 66 | 42 | 453.4 | **CLOSED (Std3)** |
| 18 | `nliOx3q1h_n3_i31` | `W7_6D` | — | 92 L | 0 | 117 | 79 | 776.7 | **CLOSED (Std3)** |
| 19 | `nliOx3q1h_n1_i45` | `W7_6D` | — | 41 L | 0 | 45 | 19 | 335.7 | **CLOSED (Std3)** |
| 20 | `nliOx3q1h_n1_i23` | `FULL` | — | `d2_05` | 0 | 17 | 0 | 72.1 | **CLOSED (Std3)** |
| 21 | `nliOx3q1h_n2_i45` | `FULL` | — | `d2_03` | 0 | 11 | 0 | 48.3 | **CLOSED (Std3)** |
| 22 | `nliOx3q1h_n1_i36` | `FULL` | — | `d2_07` | 0 | 3 | 0 | 16.2 | **CLOSED (Std3)** |
| 23 | `nliOx3q1h_n2_i3` | `W7_6D` | — | 64 L | 0 | 55 | 6 | 463.9 | **CLOSED (Std3)** |
| 24 | `nliOx3q1h_n2_i29` | `Y4W7` | `d4_01` | 49 L | 0 | 65 | 42 | 447.1 | **CLOSED (Std3)** |
| 25 | `nliOx3q1h_n2_i30` | `W7_6D` | — | 77 L | 0 | 102 | 67 | 706.6 | **CLOSED (Std3)** |
| 26 | `nliOx3q1h_n1_i42` | `W7_6D` | — | `d2_06` | 0 | 32 | 12 | 156.3 | **CLOSED (Std3)** |
| 27 | `nliOx3q1h_n3_i20` | `Y4W7` | `d4_01` | `d2_02` | 0 | 62 | 37 | 262.4 | **CLOSED (Std3)** |
| 28 | `nliOx3q1h_n2_i43` | `Y4W7` | `d4_01` | 46 L | 0 | 61 | 36 | 430.5 | **CLOSED (Std3)** |
| 29 | `nliOx3q1h_n4_i21` | `Y4W7` | `d4_01` | `d2_02` | 0 | 62 | 37 | 256.3 | **CLOSED (Std3)** |
| 30 | `nliOx3q1h_n3_i21` | `Y4W7` | `d4_01` | `d2_02` | 0 | 62 | 37 | 256.9 | **CLOSED (Std3)** |
| 31 | `nliOx3q1h_n2_i39` | `Y4Y1W7` | `d4_02` | 29 L | 7 | 14 | 1 | 180.8 | **CLOSED (Std3)** |
| 32 | `nliOx3q1h_n3_i44` | `W7_6D` | — | 40 L | 0 | 151 | 129 | 747.5 | **CLOSED (Std3)** |
| 33 | `nliOx3q1h_n2_i18` | `Y4W7` | `d4_01` | 45 L | 0 | 29 | 15 | 270.2 | **CLOSED (Std3)** |
| 34 | `nliOx3q1h_n1_i29` | `FULL` | — | `d2_05` | 0 | 6 | 0 | 28.1 | **CLOSED (Std3)** |
| 35 | `nliOx3q1h_n1_i21` | `W7_6D` | — | 26 L | 0 | 30 | 12 | 212.4 | **CLOSED (Std3)** |
| 36 | `nliOx3q1h_n2_i24` | `FULL` | — | `d2_03` | 0 | 5 | 0 | 24.3 | **CLOSED (Std3)** |
| 37 | `nliOx3q1h_n1_i31` | `W7_6D` | — | 25 L | 0 | 30 | 11 | 218.7 | **CLOSED (Std3)** |
| 38 | `nliOx3q1h_n1_i44` | `W7_6D` | — | 26 L | 0 | 29 | 11 | 215.5 | **CLOSED (Std3)** |
| 39 | `nliOx3q1h_n3_i25` | `FULL` | — | `d2_03` | 0 | 4 | 0 | 21.6 | **CLOSED (Std3)** |
| 40 | `nliOx3q1h_n2_i41` | `FULL` | — | `d2_04` | 0 | 3 | 0 | 15.6 | **CLOSED (Std3)** |
| 41 | `nliOx3q1h_n1_i25` | `FULL` | — | `d2_05` | 0 | 19 | 0 | 78.0 | **CLOSED (Std3)** |
| 42 | `nliOx3q1h_n3_i26` | `FULL` | — | `d2_03` | 0 | 3 | 0 | 16.1 | **CLOSED (Std3)** |
| 43 | `nliOx3q1h_n1_i16` | `FULL` | — | `d2_05` | 0 | 4 | 0 | 21.3 | **CLOSED (Std3)** |
| 44 | `nliOx3q1h_n1_i26` | `FULL` | — | `d2_05` | 0 | 6 | 0 | 30.6 | **CLOSED (Std3)** |
| 45 | `nliOx3q1h_n4_i28` | `FULL` | — | `d2_03` | 0 | 2 | 0 | 12.9 | **CLOSED (Std3)** |
| 46 | `nliOx3q1h_n2_i20` | `FULL` | — | `d2_04` | 0 | 2 | 0 | 13.0 | **CLOSED (Std3)** |
| 47 | `nliOx3q1h_n2_i19` | `FULL` | — | `d2_04` | 0 | 3 | 0 | 16.9 | **CLOSED (Std3)** |
| 48 | `nliOx3q1h_n2_i31` | `FULL` | — | `d2_03` | 0 | 4 | 0 | 21.6 | **CLOSED (Std3)** |
| 49 | `nliOx3q1h_n1_i43` | `FULL` | — | `d2_07` | 0 | 4 | 0 | 22.1 | **CLOSED (Std3)** |
| 50 | `nliOx3q1h_n2_i13` | `L0(n4_i11)` | — | — | 0 | 0 | 0 | 2.6 | **CLOSED (Std3)** |
| 51 | `nliOx3q1h_n1_i28` | `L0(n1_i27)` | — | — | 0 | 0 | 0 | 2.6 | **CLOSED (Std3)** |
| 52 | `nliOx3q1h_n1_i22` | `L0(n1_i23)` | — | — | 0 | 0 | 0 | 2.7 | **CLOSED (Std3)** |
| 53 | `nliOx3q1h_n1_i40` | `L0(n1_i42)` | — | — | 0 | 0 | 0 | 2.6 | **CLOSED (Std3)** |
| 54 | `nliOx3q1h_n1_i17` | `L0(n1_i16)` | — | — | 0 | 0 | 0 | 2.5 | **CLOSED (Std3)** |

## 5. Verbatim `#print axioms` (`logs/ProbeWaveA.log`, `rc=0`, `7.01 s`, 60 / 60 PASS)

```text
'Kepler.Nli.OxCompact.WaveA.oxDebt_wing_pin_all4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveA.oxDerivD4Lm_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveA.oxDebt_pin_y4_lm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.WaveA.neg_d4lm_unsplit_root_rejected' depends on axioms: [propext]
'Kepler.Nli.OxCompact.WaveA.neg_d4lm_bad_sqrt_rejected' depends on axioms: [propext]
'Kepler.Nli.OxCompact.WaveA.neg_d4lm_oob_leaf_rejected' depends on axioms: [propext]
'Kepler.Assembly.nliOx3q1h_n4_i22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i38' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i26' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i39' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i36' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i30' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i42' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i20' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i43' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i39' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i44' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i24' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i44' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n3_i26' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i26' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n4_i28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i20' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i43' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n2_i13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i40' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliOx3q1h_n1_i17' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Landing Instructions (Zero Conflict with Concurrent Lanes)

1. Apply `patch.diff` (or apply `patch_no_nli.diff` + wire 54 lines in `Nli.lean` from `nli_wiring.tsv` if `Nli.lean` moved concurrently).
2. Copy `certs/` to `codegen/nli_ox_compact/certs_waveA/` and deterministically emit (or copy from `src/Kepler/Nli/OxCompact/WaveA/`):
   ```bash
   python3 codegen/nli_ox_compact/emit_ox_waveA.py \
     --out-src lean/Kepler/Nli/OxCompact/WaveA \
     --certs-dir codegen/nli_ox_compact/certs_waveA \
     --manifest codegen/nli_ox_compact/manifest_ox_waveA.sha256
   shasum -a 256 -c codegen/nli_ox_compact/manifest_ox_waveA.sha256
   ```
3. Copy prebuilt `.olean`s from `oleans/Kepler/Nli/OxCompact/WaveA/` (or compile via 5-slot guarded single-file `lean`), then recompile `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final` and run `#print axioms`.

