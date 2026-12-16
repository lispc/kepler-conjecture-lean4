# Lane A2 — Wave 0B Delivery (`post4-a2-wave0-goodlist-m3b-m25b`)

- **Base Commit**: `106e5d4dd30b474e301dd3a70423b8346da0b2c9` (Lean `v4.36.0 + module + 5-pillar`)
- **Isolated Workspace (intact for fast `.olean` sync)**: `/tmp/post4-a2-wave0/` (`0` symlinks)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/post4-a2-wave0-goodlist-m3b-m25b/` (`0` symlinks)
  - `patch.diff` (`223` tracked files: `+3,070 / -5,762` lines, `a/... b/...` format, `--no-renames`, `0` untracked generated shards)
  - `DELIVERY.md` (this file)
- **Main Repo Integrity**: `~/repos/kepler-conjecture-lean4` was **never modified**.
- **Strict File Ownership (Zero Overlap with A1/B1/B2)**:
  - Touched ONLY:
    - `lean/Kepler/Graphs/GoodList/{GoodListCore,GoodListChain,GoodListAll,GoodListShard*}.lean` (`GoodListDefs.lean` left **100% untouched** to avoid invalidating 171 downstream Mathlib modules and keeping `Kepler.Text.Capstone` at exact `615`!)
    - `codegen/lp_densecore/gen_dense_fleet.py`
    - `codegen/lp_densecore/manifest_dense_s7.sha256`
    - `.gitignore`d `lean/Kepler/LP/DenseCore/Fleet/` (rematerialized cleanly via `scripts/materialize_certs.py`; `Checker.lean` left **100% untouched** so all `Sound*` and 125 `MxGG*` `.olean`s remain cache-valid!)
  - Did **NOT** touch `scripts/check_acceptance_targets.py`, `lean/lakefile.toml`, `Kepler/Text/`, `Kepler/Nli/`, `Kepler/Geom/`, `Checker.lean`, `SoundTree.lean`, `LPCert.lean`, `Kepler/LP/Legacy/*`, `Kepler/LP/GeoCore/*`, or `M3CheckSoundBase.lean`.

---

## 1. Exact New Module Closure Counts (for `scripts/check_acceptance_targets.py`)

| Target | Before (`106e5d4dd`) | After (`Wave 0B`) | Delta |
|---|---:|---:|---:|
| **`Kepler.Final`** (`EXPECTED_FINAL_CLOSURE`) | `4,365` | **`4,186`** | **`-179`** (`-199` old `GoodListShard*S*`, `+19` new Zero-Mathlib shards, `+1` `GoodListCore`) |
| **`Kepler.Spec`** (`EXPECTED_SPEC_CLOSURE`) | `4,366` | **`4,187`** | **`-179`** |
| **`Kepler.Text.Capstone`** | `615` | **`615`** | **`0`** (zero Text churn) |

---

## 2. Architecture Summary

### 2.1 Zero-Mathlib `Kepler/Graphs/GoodList/` Consolidation (`199 → 19` shards, `2,412` LOC)
- Created Zero-Mathlib `lean/Kepler/Graphs/GoodList/GoodListCore.lean` (pure `Init`, `0` imports, `0` Mathlib, `0` `PlaneGraphIso`, `0` archives) defining:
  - `listPairsFast`, `listOfDartsFast`, `GoodListProp`, `AllGoodListProp` (definitionally equal to `GoodListDefs.listPairs` / `listOfDarts` / `GoodList` / `AllGoodList`).
  - Linear-time O(|ds|) native-kernel `Nat` bitmask checker `goodListFastB` (computes `listOfDartsFast L` once, tracks `fwd`/`rev` 256-bit dart masks for `u, v < 16` since max vertex across all 19,715 archive graphs is `14`, detects duplicates on insert, and checks symmetry via `Nat.beq fwd rev`), plus full pure-kernel soundness `good_of_goodListFastB`.
- Decoupled `GoodListChain.lean` from `GoodListDefs` (pure `Init`, preserves `all_drop_of_split` verbatim + adds generic `all_of_take_drop_fn`).
- Replaced all **199** Mathlib-contaminated `GoodListShard*S*.lean` files with **19** Zero-Mathlib `farm0` shards (`2,412` total LOC, satisfying `≤ 20` files and `≤ 5,000` LOC tracked in git):
  - `GoodListShardTri.lean` (9 graphs)
  - `GoodListShardQuad.lean` (1,253 graphs, 50-graph micro-batches)
  - `GoodListShardHex.lean` (2,373 graphs, 50-graph micro-batches)
  - `GoodListShardPentC00.lean` .. `GoodListShardPentC15.lean` (16 direct `PentChunks.Chunk00..15` shards, 0 `PentData.drop`, 50-graph micro-batches)
- Updated `GoodListAll.lean` to bridge `goodListFastB → goodListB` locally (preserving all 5 public theorem signatures `allGoodTri`, `allGoodQuad`, `allGoodPent`, `allGoodHex`, `goodListArchiveAll` verbatim; all 5 audit to `[propext, Quot.sound]`).

### 2.2 `M3B00..53` & `M25B00..71` Micro-Batching + Tier-2 Un-Exposed Payloads
- Updated `codegen/lp_densecore/gen_dense_fleet.py` (preserving **all 282 exact Fleet filenames** and public theorem signatures):
  - **`M3B00..53`**: Split each 50-graph batch into **`≤ 8`-graph** `private theorem ok_i : checkDenseM3Batch b{i} = true := by decide +kernel` micro-batches combined via a local `private theorem batch_append`. Emitted `module` + `public section` directly with `@[expose]` ONLY on `graphs` (containing only the 50 face lists, zero dual row words) and `theorem graphs_eq_map : graphs = batch.map Prod.fst := by rfl` (wired in `WM3_00..02Sound`).
  - **`M25B00..71`**: Recursively split every `.quad`/`.pent` tree exceeding **`8` leaves** in `flush_small()` into `≤ 8`-leaf `private theorem sp_* := by decide +kernel` micro-batches assembled via existing `checkDenseFace_quad` / `checkDenseFace_pent` from `Checker.lean`. Emitted `module` + `public section` directly with `@[expose]` ONLY on `L_*` and `graphs` (keeping all `lf_*`, `sc_*`, `cert_*` un-exposed in `.olean.private`).
- Re-materialized via `scripts/materialize_certs.py --family lp_densecore_s7` and updated `codegen/lp_densecore/manifest_dense_s7.sha256` (`129` of `282` entries updated: `54 M3B + 72 M25B + 3 WM3_*Sound`).

---

## 3. Measured Before vs After Peak RSS, Wall Time & `.olean` Shrinkage

All After measurements collected with `/usr/bin/time -l` under Lean `v4.36.0` (`--threads=1`) and bare C++ `leanchecker`.

| Target / Module | Metric | Before (`v4.36.0` Baseline) | After (`Wave 0B`) | Improvement |
|---|---|---:|---:|---:|
| **`GoodList` Family (all 19,715 graphs)** | Total Cold CPU | `~1.31 CPU·h` (`199` `porter2` shards) | **`0.048 CPU·h`** (`~174 s` across `19` `farm0` shards) | **`27.1×` faster** |
| **`GoodListShardPentC00`** (`1,005` graphs) | `lean` max RSS (footprint) / wall | `~6.9 GiB` / `~22 s` (`100` graphs) | **`0.43 GiB`** (`436 MiB`, foot `260 MiB`) / **`8.34 s`** | **`16.2×` lower RSS** |
| **`GoodListShardPentC00`** (`1,005` graphs) | `leanchecker` max RSS (footprint) / wall | — | **`0.54 GiB`** (`552 MiB`, foot `260 MiB`) / **`11.78 s`** | `< 0.6 GiB` |
| **`GoodListShardHex`** (`2,373` graphs, heaviest) | `lean` max RSS (footprint) / wall | `~6.9 GiB` / `~22 s` × `24` files | **`0.47 GiB`** (`482 MiB`, foot `309 MiB`) / **`18.21 s`** | **`14.7×` lower RSS** |
| **`GoodListShardHex`** (`2,373` graphs, heaviest) | `leanchecker` max RSS (footprint) / wall | — | **`0.54 GiB`** (`556 MiB`, foot `251 MiB`) / **`24.08 s`** | `< 0.6 GiB` |
| **`LP.DenseCore.Fleet.M3B00`** (`50` graphs, `8`/decide) | `lean` max RSS (footprint) / wall | `~11.4 GiB` / `52.4 s` clean (`821.8 s` thrash) | **`2.30 GiB`** (`2,351 MiB`, foot `2.13 GiB`) / **`46.72 s`** | **`5.0×` lower RSS**, `11%` faster |
| **`LP.DenseCore.Fleet.M3B00`** (`50` graphs, `8`/decide) | `leanchecker` max RSS (footprint) / wall | `11.38 GiB` (`11,650 MiB`) / `52.85 s` | **`2.26 GiB`** (`2,318 MiB`, foot `1.97 GiB`) / **`46.05 s`** | **`5.0×` lower RSS**, `13%` faster |
| **`LP.DenseCore.Fleet.M3B03`** (heaviest `M3B`) | `leanchecker` max RSS (footprint) / wall | `11.45 GiB` (`11,728 MiB`) | **`2.26 GiB`** (`2,318 MiB`, foot `1.97 GiB`) / **`42.69 s`** | **`5.1×` lower RSS** |
| **`LP.DenseCore.Fleet.M25B42`** (`61` leaves, `#1` lc monster) | `lean` max RSS (footprint) / wall | `~12.0 GiB` | **`0.67 GiB`** (`686 MiB`, foot `0.49 GiB`) / **`55.93 s`** | **`17.9×` lower RSS** |
| **`LP.DenseCore.Fleet.M25B42`** (`61` leaves) | `leanchecker` max RSS (footprint) / wall | `11.99 GiB` (`12,279 MiB`) | **`0.64 GiB`** (`654 MiB`, foot `0.35 GiB`) / **`58.89 s`** | **`18.8×` lower RSS** |
| **`LP.DenseCore.Fleet.M25B44`** (`65` leaves) | `leanchecker` max RSS (footprint) / wall | `11.01 GiB` (`11,277 MiB`) | **`1.37 GiB`** (`1,405 MiB`, foot `1.08 GiB`) / **`50.17 s`** | **`8.0×` lower RSS** |
| **`LP.DenseCore.Fleet.M25B27`** (`62` leaves) | `leanchecker` max RSS (footprint) / wall | `10.60 GiB` (`10,854 MiB`) | **`1.45 GiB`** (`1,485 MiB`, foot `1.14 GiB`) / **`45.66 s`** | **`7.3×` lower RSS** |

### Public `.olean` Shrinkage (Tier-2 Un-Exposed Payloads)

| Family | Old Public `.olean` | New Public `.olean` | Reduction |
|---|---:|---:|---:|
| `M3B00..53` (`54` mods) | `102.16 MiB` | **`3.55 MiB`** (`99.73 MiB` private) | **`-98.61 MiB` (`28.8×` smaller)** |
| `M25B00..71` (`72` mods) | `151.45 MiB` | **`2.11 MiB`** (`153.20 MiB` private) | **`-149.34 MiB` (`71.8×` smaller)** |
| `GoodList/*` (`202 → 23` mods) | `0.99 MiB` | **`0.18 MiB`** (`0.97 MiB` private) | **`-0.81 MiB` (`5.5×` smaller)** |
| **Total Public `.olean` Saved** | `254.60 MiB` | **`5.84 MiB`** | **`-248.76 MiB` (`43.6×` smaller)** |

---

## 4. Full Compilation & Verification Gate Results

1. **Full Topological Compile (`rc = 0`, 0 failures)**:
   - `GoodListCore`, `GoodListChain`, all 19 `GoodListShard*`, `GoodListAll` (`rc = 0`).
   - All `54` `M3B00..53`, all `72` `M25B00..71`, `WM3_00..02GraphsEq`, `WM25_00..03GraphsEq`, `WM3_00..02Sound`, `WM25_00..03Sound`, `S7CoverCheck`, `S7FilterFgraph`, `S7Filter`, `StaticCapstoneBridge`, `LpNodesS7`, `AllHlpS7Static`, `Kepler.Assembly`, `Kepler.Final`, `Kepler.Spec` (`147/147` in DAG build + `4` pre-compiled = `100%` `rc = 0`).
2. **`lean/scripts/AxiomAudit.lean` (5/5 True Standard Three)**:
   ```
   'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
3. **`python3 scripts/materialize_certs.py --family lp_densecore_s7 --verify`**:
   `MATERIALIZE/VERIFY PASS: 282/282 files verified 100% SHA-256 OK across 1 families`
4. **`python3 scripts/materialize_certs.py --verify-only --in-final-only`**:
   `MATERIALIZE/VERIFY PASS: 3593/3593 files verified 100% SHA-256 OK across 24 families`
5. **`python3 scripts/check_antipatterns.py`**:
   `ANTIPATTERN GUARD PASS (0 violations across all 6 static checks; 643 tracked lean/Kepler/**/*.lean files)`
6. **`python3 scripts/check_codegen.py`**:
   `CHECK-CODEGEN PASS (0 failures, 58 families registered)`

---

## 5. Orchestrator Landing Checklist

1. Apply `~/c17_backup/lane_snapshots/post4-a2-wave0-goodlist-m3b-m25b/patch.diff` to main repo.
2. Run `python3 scripts/materialize_certs.py --family lp_densecore_s7 --verify` (or sync `lean/Kepler/LP/DenseCore/Fleet/` from `/tmp/post4-a2-wave0/`).
3. Fast-sync compiled `.olean` / `.olean.private` / `.olean.server` from `/tmp/post4-a2-wave0/lean/.lake/build/lib/lean/` (remembering to delete the 199 retired `GoodListShard*S*.olean*` files in main repo's `.lake/build/lib/lean/Kepler/Graphs/GoodList/`).
4. Update `scripts/check_acceptance_targets.py` (and `lean/lakefile.toml` comments if desired) for the `-179` module reduction (`EXPECTED_FINAL_CLOSURE` `-179`, `EXPECTED_SPEC_CLOSURE` `-179`, `Text` unchanged `615`; combine delta with any sibling Wave 0 lanes).
