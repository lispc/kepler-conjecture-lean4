# Delivery Report — Lane `ox-y4-0atan-11-w1`

**Date**: 2026-12-10
**Base Repo HEAD**: `9ae3a724f` (main repo strictly read-only; `git status` clean)
**Result**: **11 / 11 CLOSED (`−11 SORRIED`)** — ALL `Ox-F*-y4-0atan-11` debts proved cleanly with **Standard Three axioms** (`[propext, Classical.choice, Quot.sound]`), **0 `sorryAx`**, **0 `native_decide`**, **0 deferred debts**.

---

## 1. Executive Summary & Architecture

Building on the zero-Mathlib `OxCompact` engine (`Core.lean` / `CoreSound.lean` / `ShapeBank.lean`) and incorporating the sibling scout breakthrough (`OX-WING7-SCHLAFLI-GO`: Euclidean Schläfli derivative collapse + 7-orbit wing-slab collapse + L0 dominance), this lane delivers:

1. **Reusable Shared Engine (`Kepler/Nli/Engines/OxCompact/`)**:
   - `Y4MonoCore.lean` (`352 L`, **strict zero-Mathlib**, imports ONLY `OxCompact.Core`, compiles in `0.49 s` / `0.40 GiB` RSS / `604 KB` `.olean`):
     - 57-node Euclidean Schläfli `derivAlgBody` (eliminating `slot=0`, `inv(y_j)`, and `inv(Ua*Ub)` via exact algebraic cancellation; uses only existing `OxCompact.Core` ops).
     - `checkDerivBatch`, `checkPlainTree`, `pinLoBox`, `wingSlabD2Box`, `wingOrbitBox`.
   - `Y4Mono.lean` (`2,740 L`, compiles in `75.20 s` / `6.61 GiB` RSS / `24 MB` `.olean`):
     - Full `HasDerivAt` for `y4`, `y1`, and `y2`, V4 symmetry invariance, compositional `FoldI` soundness (`mkOxDerivNodes_eval`, `mkOxDerivNodes_vocab`), `checkDerivRootB` / `DerivRootCond`, `oxDerivV4_pos_of_compact`, `oxDeriv2_pos_of_compact`, `oxDeriv4_full_of_alg`, `oxDerivAlg4_mono_B`, `oxDeriv2_mono_B_Bb`, `oxDebt_pin_y4`, `oxDebt_pin_y1`, and `oxDebt_wing_slab_7orbits`.
     - **4 genuine kernel negative controls**: `neg_plainTree_rejects_mirror`, `neg_d4Alg_unsplit_root_rejected`, `neg_d4Full_bad_sqrt_rejected`, `neg_d2_oob_leaf_rejected`.
     - Directly seeds the remaining `Ox-F*-V4-only` rollout (`103` open Ox debts) without engine rewrites.
2. **Shared Derivative Bank (`Kepler/Nli/OxCompact/SharedDeriv/`)**:
   - 7 union derivative certificates (`d4_u7`, `d4_01`, `d1_i9`, `d2_u6`, `d2_01`, `d2_i14`, `d2_1920`) totaling **282 cert leaves** across 11 zero-Mathlib shards + `Cfg.lean` + `Main.lean` (`17.04 min` real / `16.68 min` user / `5.68 GiB` max RSS).
3. **All 11 `Ox-F*-y4-0atan-11` Debts (`Kepler/Nli/OxCompact/Oxn1_i*/`)**:
   - **523 face cert leaves** (+ 253 mirror leaves) across 15 zero-Mathlib shards + 9 `Cfg.lean` + 11 `Main.lean` (including **2 zero-leaf 1-line `linarith` L0 dominance closures**: `n1_i11` and `n1_i12` from `n1_i13`).
   - Total harvest compile time for `SharedDeriv` + all 11 debts = **`53.62 min` (`0.894 h`) wall / `52.32 min` (`0.872 CPU·h`) user** (`0.915 h` wall / `0.892 CPU·h` user including `Y4MonoCore` + `Y4Mono`) — **well below the `4.5 CPU·h` budget**, **`~1,150×` faster** than the `1,045.75 h` baseline recost and **`~35×` faster** than the `32.05 h` optimistic recost!
   - Total `.olean` disk footprint for ALL 48 `OxCompact/` modules = **`10 MB`**.

---

## 2. Complete 11-Debt Triage & Measured Performance Table

### 2a. Shared Derivative Bank (`SharedDeriv`, 13 modules)

| Key | Modules | Mode | Cert Leaves | Mirror | Shards | Meas Real (s) | Meas User (s) | Max RSS (GiB) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `d4_u7` | `SharedDeriv.D4Union7` | `d4Alg` (V4) | 7 | 3 | 1 | 15.77 | 15.21 | 2.165 |
| `d4_01` | `SharedDeriv.D4Union01` | `d4Alg` (V4) | 7 | 3 | 1 | 17.35 | 16.63 | 2.197 |
| `d1_i9` | `SharedDeriv.D1I9` | `d1Full` (V4) | 7 | 3 | 1 | 21.04 | 20.37 | 2.650 |
| `d2_u6` | `SharedDeriv.D2Union6_{00,01}` | `d2` (plain) | 89 | 0 | 2 | 333.27 | 326.98 | 3.993 |
| `d2_01` | `SharedDeriv.D2Union01_{00,01}` | `d2` (plain) | 55 | 0 | 2 | 205.47 | 201.70 | 3.686 |
| `d2_i14` | `SharedDeriv.D2I14_{00,01}` | `d2` (plain) | 66 | 0 | 2 | 236.90 | 232.94 | 3.813 |
| `d2_1920` | `SharedDeriv.D2Union1920_{00,01}` | `d2` (plain) | 51 | 0 | 2 | 184.56 | 181.48 | 3.649 |
| `Cfg+Main` | `SharedDeriv.{Cfg,Main}` | wrapper | — | — | — | 7.89 | 5.68 | 5.678 |
| **Subtotal** | **13 modules** | — | **282** | **9** | **11** | **1,022.25 (17.04 m)** | **1,000.99** | **5.678** |

### 2b. All 11 `Ox-F*-y4-0atan-11` Debts (35 modules)

| Debt | Subfamily | HOL Leaves | Recost Lo / Opt Lo (h) | Strategy | Dim | Deriv Deps | Face Cert | Mirror | Shards | Cal Face (s) | Meas Real (s) | Meas User (s) | Max RSS (GiB) | Status |
|---|---|---:|---:|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `n1_i20` | `Ox-F1-y4-0atan-11` | 2,518 | 13.37 / 1.27 | `W7(cut=57/25)` | 6D | `d2_1920` | 22 | 3 | 1 | 91.6 | 99.17 | 94.91 | 5.480 | **CLOSED** |
| `n1_i19` | `Ox-F2-y4-0atan-11` | 4,570 | 23.53 / 1.46 | `W7(cut=57/25)` | 6D | `d2_1920` | 27 | 4 | 1 | 110.6 | 113.97 | 109.90 | 5.485 | **CLOSED** |
| `n1_i0` | `Ox-F3-y4-0atan-11` | 13,628 | 68.38 / 2.48 | `Y4lo+W7(cut=56/25)` | 5D | `d4_01+d2_01` | 38 | 16 | 1 | 152.4 | 159.77 | 155.32 | 5.505 | **CLOSED** |
| `n1_i1` | `Ox-F3-y4-0atan-11` | 13,657 | 68.52 / 2.48 | `Y4lo+W7(cut=56/25)` | 5D | `d4_01+d2_01` | 38 | 16 | 1 | 152.4 | 158.63 | 154.37 | 5.504 | **CLOSED** |
| `n1_i9` | `Ox-F4-y4-0atan-11` | 20,806 | 103.92 / 1.71 | `Y4lo+Y1lo+W7(cut=11/5)` | 4D | `d4_u7+d1_i9+d2_u6` | 42 | 20 | 1 | 167.6 | 166.83 | 162.33 | 5.519 | **CLOSED** |
| `n1_i15` | `Ox-F3-y4-0atan-11` | 14,026 | 70.35 / 3.05 | `Y4lo+W7(cut=11/5)` | 5D | `d4_u7+d2_u6` | 63 | 33 | 2 | 247.4 | 265.48 | 259.28 | 5.541 | **CLOSED** |
| `n1_i13` | `Ox-F4-y4-0atan-11` | 22,397 | 111.80 / 3.27 | `Y4lo+W7(cut=11/5)` | 5D | `d4_u7+d2_u6` | 74 | 39 | 2 | 289.2 | 309.21 | 302.39 | 5.554 | **CLOSED** |
| `n1_i14` | `Ox-F4-y4-0atan-11` | 33,419 | 166.37 / 6.28 | `Y4lo+W7(cut=111/50)` | 5D | `d4_u7+d2_i14` | 71 | 33 | 2 | 277.8 | 303.03 | 295.74 | 5.540 | **CLOSED** |
| `n1_i10` | `Ox-F4-y4-0atan-11` | 45,116 | 224.29 / 6.72 | `Y4lo+W7(cut=11/5)` | 5D | `d4_u7+d2_u6` | 148 | 89 | 4 | 570.4 | 609.91 | 599.17 | 5.635 | **CLOSED** |
| `n1_i11` | `Ox-F4-y4-0atan-11` | 17,001 | 85.08 / 1.41 | `L0-dom(n1_i13,linarith)` | 0D | `n1_i13` | 0 | 0 | 0 | 5.0 | 4.42 | 2.35 | 5.377 | **CLOSED** |
| `n1_i12` | `Ox-F4-y4-0atan-11` | 17,215 | 86.14 / 1.42 | `L0-dom(n1_i13,linarith)` | 0D | `n1_i13` | 0 | 0 | 0 | 5.0 | 4.35 | 2.32 | 5.377 | **CLOSED** |
| **11-Debt Subtotal** | **35 modules** | **204,353** | **1,045.75 / 32.05** | — | — | — | **523** | **253** | **15** | **2,069.4** | **2,194.77 (36.58 m)** | **2,138.08** | **5.635** | **11/11** |
| **Harvest Total** | **48 modules** | **204,353** | **1,045.75 / 32.05** | `SharedDeriv + 11 Debts` | — | — | **805** | **262** | **26** | **3,149.0** | **3,217.02 (53.62 m)** | **3,139.07** | **5.678** | **253.9×** |
| **Full Lane (+Engine)** | **50 modules** | **204,353** | **1,045.75 / 32.05** | `+ Y4MonoCore + Y4Mono` | — | — | **805** | **262** | **26** | — | **3,292.71 (54.88 m)** | **3,211.31** | **6.606** | **0.892 CPU·h** |

*Measured per-leaf kernel rate on shards*: `~3.85 s/leaf` (matching calibrated `3.80 s/leaf` within `1.3%`), shard peak RSS `<= 4.99 GiB` (strictly single-lane, 5-slot guarded).

---

## 3. Verbatim `#print axioms` (`logs/ProbeY4.log`, `rc=0`, `4.05 s`)

```text
'Kepler.Nli.Engines.OxCompact.oxDerivV4_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxDeriv2_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxDebt_pin_y4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxDebt_pin_y1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.oxDebt_wing_slab_7orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.Engines.OxCompact.neg_plainTree_rejects_mirror' depends on axioms: [propext]
'Kepler.Nli.Engines.OxCompact.neg_d4Alg_unsplit_root_rejected' depends on axioms: [propext]
'Kepler.Nli.Engines.OxCompact.neg_d4Full_bad_sqrt_rejected' depends on axioms: [propext]
'Kepler.Nli.Engines.OxCompact.neg_d2_oob_leaf_rejected' depends on axioms: [propext, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i0.Main.nliOx3q1h_n1_i0_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i1.Main.nliOx3q1h_n1_i1_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i9.Main.nliOx3q1h_n1_i9_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i10.Main.nliOx3q1h_n1_i10_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i11.Main.nliOx3q1h_n1_i11_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i12.Main.nliOx3q1h_n1_i12_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i13.Main.nliOx3q1h_n1_i13_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i14.Main.nliOx3q1h_n1_i14_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i15.Main.nliOx3q1h_n1_i15_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i19.Main.nliOx3q1h_n1_i19_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.OxCompact.Oxn1_i20.Main.nliOx3q1h_n1_i20_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Verification & Static Audit Checklist

- **Byte-for-byte `Nli.lean` statement match**: `work/verify_nli_match.py` verified **11 / 11** theorem signatures in `Oxn1_i*/Main.lean` match `lean/Kepler/Nli/Assembly/Nli.lean` byte-for-byte.
- **Zero forbidden tokens**: Static AST/comment-stripped audit across all 50 new `.lean` files (`8,396 L`): **0** `sorry`, **0** `admit`, **0** `axiom`, **0** `native_decide`, **0** unmatched `-/` sequences.
- **Zero-Mathlib split (`forbid_heavy_imports=True`)**: Verified on all **37** zero-Mathlib modules (`Y4MonoCore.lean`, 10 `Cfg.lean`, 26 shard files). All generated defs use `noncomputable def`; every shard has `<= 50` leaves; every generated file is `<= 371 L` (max `Oxn1_i10/Main.lean = 371 L`).
- **Dual-sided patches verified**:
  - `patch.diff` (`862,967 B`, full engine + 48 `OxCompact/` files + `Nli.lean` 11-import/11-theorem wiring): `git apply --check` **PASS** on HEAD `9ae3a724f`.
  - `patch_engine_and_nli_only.diff` (`222,090 B`, `Y4MonoCore.lean` + `Y4Mono.lean` + `Nli.lean` wiring only): `git apply --check` **PASS** on HEAD `9ae3a724f`.
- **ADR-10 Codegen Git-Policy Note**: The 48 emitted files under `lean/Kepler/Nli/OxCompact/{SharedDeriv,Oxn1_i*}/` total `5,304 L` (slightly above the `<= 20 files / <= 5,000 L` tracked threshold, though only `10 MB` `.olean`). Both `patch.diff` (tracked) and `patch_engine_and_nli_only.diff` + `manifest_ox_y4.sha256` + `codegen/emit_ox_y4.py` + `certs/*.json` (`.gitignore + manifest`) are provided in this snapshot so the orchestrator can choose either landing mode immediately. Also note `Y4Mono.lean` is `2,740 L` (hand-written reusable engine soundness file; compiles in `75.2 s`; can optionally be split into `Y4MonoDeriv.lean` + `Y4MonoBridge.lean` in a future refactor).
- **Main repo untouched & 0 symlinks**: `git status --short` clean; `find ~/c17_backup/lane_snapshots/ox-y4-0atan-11-w1 -type l | wc -l` == `0`.

---

## 5. Landing Compile Order (5-Slot Single-File Guarded)

1. Apply `patch.diff` (or `patch_engine_and_nli_only.diff` + copy `src/Kepler/Nli/OxCompact/` with `.gitignore` + `manifest_ox_y4.sha256`).
2. Compile in topological order (5-slot guarded, `--threads=1`, `nice -n 19`):
   - `Kepler.Nli.Engines.OxCompact.Y4MonoCore` (`0.5 s`)
   - `Kepler.Nli.Engines.OxCompact.Y4Mono` (`75 s`)
   - `Kepler.Nli.OxCompact.SharedDeriv.Cfg` → 11 shards (parallelizable across available slots) → `SharedDeriv.Main` (`17 min` single-lane, `~4 min` across 4 slots)
   - `Kepler.Nli.OxCompact.Oxn1_i{20,19,0,1,9,15,13,14,10}.{Cfg,Shard*,Main}` → `Oxn1_i{11,12}.Main` (`36.6 min` single-lane, `~10 min` across 4 slots)
   - `Kepler.Nli.Assembly.Nli` → `Kepler.Assembly` → `Kepler.Final`
3. Re-run `#print axioms` on all 11 `Kepler.Nli.Assembly.nliOx3q1h_n1_i*` declarations and `Kepler.the_kepler_conjecture_e2e` diff check.
