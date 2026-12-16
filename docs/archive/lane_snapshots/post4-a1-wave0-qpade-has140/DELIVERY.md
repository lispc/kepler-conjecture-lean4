# Lane A1 — Wave 0A Delivery (`post4-a1-wave0-qpade-has140`)

- **Base HEAD**: `106e5d4dd30b474e301dd3a70423b8346da0b2c9` (`v4.36.0 + module + 5-pillar`)
- **Isolated Workspace (intact for fast `.olean` sync)**: `/tmp/post4-a1-wave0/` (`0` symlinks)
- **Snapshot Dir**: `~/c17_backup/lane_snapshots/post4-a1-wave0-qpade-has140/` (`0` symlinks)
- **Closure Module Count Delta**: **`0`** (`4,365` modules in `Kepler.Final` + `1` `Kepler.Spec` = `4,366`, identical module filenames and public theorem signatures)
- **Tracked Files Changed**: **7 files** (`+410 / -477` lines, net `-67` lines; zero overlap with A2/B1/B2; `module_postprocess.py` & `REGISTRY.tsv` untouched)

---

## 1. Summary of Changes

1. **`codegen/nli_tsk_cell3/emit_tsk_cell3.py`** (`manifest_tsk_cell3.sha256` refreshed, 26/26 OK):
   - Added intra-shard micro-batching inside `emit_rest_family`:
     - `MAX_DECIDE_LEAVES_QPADE = 5` for `QPadeS00..06` (`36–66` leaves/shard → `≤ 5` leaves per `private theorem ... := by decide +kernel`).
     - `MAX_DECIDE_LEAVES_G4 = 8` for `Xll2DS00..04` and `Wkg2DS00..09` (bonus: slayed `10.07 GiB` `Xll2DS04` and `9.77 GiB` `Wkg2DS09` down to `< 1.8 GiB`!).
   - Recombines micro-batches inside each shard using existing zero-Mathlib lemmas (`checkRestTreeFlat56_bisect_eq`, `checkRestTreeFlat56_monoPin_eq`, `checkRestTreeFlat56_concaveSplit_eq`), preserving exact `box_<sh>`, `tree_<sh>`, and `ok_<sh>` exports. `QPadeAll`, `Xll2DAll`, `Wkg2DAll`, and `Cell3Certs` remain bit-identical.
2. **`codegen/nli_has140/emit_has140.py` + `codegen/nli_has140/emit_has140_has1.py`** (`manifest_has140.sha256` 18/18 OK, `manifest_has140_has1.sha256` 15/15 OK):
   - Lowered default `max_chunk_main` from `40` → **`8`** (`<= 8` main leaves per `private theorem chunk*_c* := by decide +kernel`, all 33 generated files `<= 1,536` lines `<= 2,000`).
3. **`lean/Kepler/Nli/Certs/Has140/Cert444.lean`** (tracked W0 certificate):
   - Re-emitted via `emit_has140.py --debt 4_4_4 --neg-controls --max-chunk-main 8` + `module_postprocess.transform_shard` (9 micro-batches `<= 8` main leaves/decide, `425 → 259` lines), preserving all public exports (`params444`, `tree444`, `cert444`, `params444BadThresh`, `nc_bad_thresh_444`, `unsplitRoot444`, `nc_unsplit_root_444`).

---

## 2. Before vs After Peak RSS & Wall Time (Measured `/usr/bin/time -l`, Lean `v4.36.0`)

### 2.1 Heaviest Shards (`lean --threads=1` & Bare C++ `leanchecker`)

| Module | Before Compile Time | After Compile Time | Before Peak RSS | After `lean` RSS | After `leanchecker` RSS | `leanchecker` Time | RSS Reduction |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`TskCell3.Shards.QPadeS03`** (66L) | 149.23 s | **118.37 s** (-20.7%) | ~17.9 GiB (Stage-4 peak) | **1,987.8 MiB (1.94 GiB)** | **2,065.2 MiB (2.02 GiB)** | 125.71 s | **~9.2×** |
| **`TskCell3.Shards.QPadeS00`** (57L) | 132.58 s | **99.97 s** (-24.6%) | ~17.9 GiB (Stage-4 peak) | **1,987.9 MiB (1.94 GiB)** | **2,062.9 MiB (2.01 GiB)** | 107.31 s | **~9.2×** |
| **`TskCell3.Shards.QPadeS05`** (36L) | 80.78 s | **64.87 s** (-19.7%) | **12,083.2 MiB (11.80 GiB)** *(exact lc)* | **1,991.3 MiB (1.94 GiB)** | **2,054.3 MiB (2.01 GiB)** | 70.04 s *(was 74.23 s)* | **5.9×** |
| **`TskCell3.Shards.Xll2DS04`** (62L) | 62.11 s | **52.29 s** (-15.8%) | **10,309.0 MiB (10.07 GiB)** *(exact lc)* | **1,603.2 MiB (1.57 GiB)** | **1,661.2 MiB (1.62 GiB)** | 54.43 s *(was 58.39 s)* | **6.2×** |
| **`TskCell3.Shards.Wkg2DS09`** (62L) | 57.15 s | **48.29 s** (-15.5%) | **10,006.8 MiB (9.77 GiB)** *(exact lc)* | **1,702.5 MiB (1.66 GiB)** | **1,803.8 MiB (1.76 GiB)** | 52.93 s *(was 54.93 s)* | **5.5×** |
| **`Has140.Cert001`** (415m) | 354.63 s | **314.34 s** (-11.4%) | ~6.2 GiB (Stage-4 peak) | **1,776.3 MiB (1.73 GiB)** | **1,599.7 MiB (1.56 GiB)** | 322.23 s | **~3.6×** |
| **`Has140.Cert000`** (369m) | 323.33 s | **285.71 s** (-11.6%) | ~6.0 GiB (Stage-4 peak) | **1,744.3 MiB (1.70 GiB)** | **1,631.6 MiB (1.59 GiB)** | 294.37 s | **~3.5×** |
| **`Has140.Cert444`** (41m, tracked) | 38.44 s | **33.73 s** (-12.3%) | **6,467.4 MiB (6.32 GiB)** *(exact lc)* | **1,396.9 MiB (1.36 GiB)** | **1,484.6 MiB (1.45 GiB)** | 38.90 s *(was 36.14 s)* | **4.4×** |

Every single modified shard across all 4 subfamilies sits strictly at **`≤ 2.02 GiB`** in both `lean` and bare C++ `leanchecker` (well under the `< 2.5 GiB` target).

### 2.2 Aggregate Family Compile CPU Time (All 56 Recompiled Shards)

| Subfamily | Shards | Before CPU (`farm0.tsv`) | After CPU (`lean --threads=1`) | Speedup | Max Compile RSS Across All Shards |
|---|---:|---:|---:|---:|---:|
| `QPadeS00..06` | 7 | 832.34 s | **661.73 s** | **-20.5%** | 1,991.3 MiB (1.94 GiB) [`QPadeS05`] |
| `Xll2DS00..04` | 5 | 144.26 s | **127.49 s** | **-11.6%** | 1,603.2 MiB (1.57 GiB) [`Xll2DS04`] |
| `Wkg2DS00..09` | 10 | 233.11 s | **206.66 s** | **-11.3%** | 1,702.5 MiB (1.66 GiB) [`Wkg2DS09`] |
| `Has140/Cert*` (`Cert444` + 33 gen) | 34 | 3,351.48 s | **3,057.11 s** | **-8.8%** | 1,776.3 MiB (1.73 GiB) [`Cert001`] |
| **TOTAL** | **56** | **4,561.19 s** | **4,052.99 s** | **-11.1% (-508.2 s)** | **1.94 GiB** |

---

## 3. Full Downstream Compilation (`rc = 0`, Lean `v4.36.0`)

All downstream assembly/bridge modules compiled cleanly after shard rebuilds:
- `Kepler.Nli.Certs.TskCell3.Shards.{QPadeAll, Xll2DAll, Wkg2DAll}` (`0.29–0.34 s`, `rc=0`)
- `Kepler.Nli.Certs.TskCell3.WkgXllClose` (`49.18 s`, `rc=0`)
- `Kepler.Nli.Certs.Has140.{Close222, Close444, CloseW1, CloseW2, CloseW3, CloseHas1}` (`4.03–16.83 s`, `rc=0`)
- `Kepler.Nli.Assembly.{NliTskCell3, NliT11, Nli}` (`40.25 s`, `59.40 s`, `5.25 s`, `rc=0`)
- `Kepler.Assembly` (`6.17 s`, `rc=0`) → `Kepler.Final` (`4.28 s`, `rc=0`) + `Kepler.Spec` (`4.38 s`, `rc=0`)

---

## 4. Verification Outputs

### 4.1 `lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 `scripts/materialize_certs.py --verify` (Re-emitted from Scratch + Full Closure)
```text
[PASS] nli_tsk_cell3                26/26 OK  (codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256)
[PASS] nli_has140                   18/18 OK  (codegen/nli_has140/manifest_has140.sha256)
[PASS] nli_has140_has1              15/15 OK  (codegen/nli_has140/manifest_has140_has1.sha256)
MATERIALIZE/VERIFY PASS: 59/59 files verified 100% SHA-256 OK across 3 families (0 skipped, 14.3s)

MATERIALIZE/VERIFY PASS: 3593/3593 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.9s)
```

### 4.3 Static Guards
- `python3 scripts/check_antipatterns.py`: `ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)`
- `python3 scripts/check_codegen.py`: `CHECK-CODEGEN PASS (0 failures, 58 families registered)`
