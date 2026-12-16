# Lane A3 Delivery — Wave 4a `LP/DenseCore/Checker.lean` Kernel Hot-Loop Optimization

- **Lane**: `post4-a3-wave4a-densecore-hotloop`
- **Base HEAD**: `69d5b22e5` (`leanprover/lean4:v4.36.0`)
- **Isolated workspace (intact for `.olean*` fast-sync)**: `/tmp/post4-a3-wave4a/` (0 symlinks)
- **Snapshot directory**: `~/c17_backup/lane_snapshots/post4-a3-wave4a-densecore-hotloop/` (0 symlinks)
- **Shard re-emission**: **ZERO** (`0` files modified in `Fleet/`, `codegen/`, `lakefile.toml`, `scripts/`, `Kepler/Nli/**`, `Kepler/Graphs/**`, `Kepler/Text/**`)

## 1. Headline Speedup & RSS Impact

| Scope | Baseline (HEAD `69d5b22e5`) | Wave 4a v2 (Measured) | Delta / Speedup | Peak RSS |
|---|---|---|---|---|
| **All `282` `LP.DenseCore.Fleet` modules** | `2.63 CPU·h` (`~9,468s`) | **`0.988 CPU·h` (`3,557.36s`)** | **`-1.642 CPU·h` (`2.66×`)** | `2,448.3 MiB` (`S7ListsA`, untouched) |
| **Checker-invoking Fleet shards (`267` modules)** | `~2.44 CPU·h` | **`0.796 CPU·h` (`2,864.94s`)** | **`-1.64 CPU·h` (`3.06×`)** | **`1,906.3 MiB`** (`MxGG01_65974205892_S00`, ≤ `2.3 GiB`) |
| ↳ `M3B` (`54` shards) | — | `0.243 CPU·h` (`873.33s`) | max wall `17.20s` (`M3B16`) | **`1,045.4 MiB`** (down from `2,377.5 MiB`, **-56%**) |
| ↳ `M25B` (`72` shards) | — | `0.316 CPU·h` (`1,135.93s`) | max wall `18.79s` (`M25B44`) | **`816.7 MiB`** (down from `1,548.9 MiB`, **-47%**) |
| ↳ `MxGG` (`125` shards) | — | `0.232 CPU·h` (`834.76s`) | max wall `11.33s` (`MxGG03_..._S18`) | **`1,906.3 MiB`** |
| ↳ `WM*` + `Waves/*` (`16` modules) | — | `0.006 CPU·h` (`20.92s`) | max wall `2.11s` | `1,772.7 MiB` |
| Non-Checker `S7Lists*` + `S7Cover*` (`15` modules) | `0.192 CPU·h` | `0.192 CPU·h` (`692.42s`) | untouched | `2,448.3 MiB` (`S7ListsA`) |
| Downstream (`14` modules: `S7Filter`, `StaticBridge/*`, `Assembly`, `Final`, `Spec`) | — | `0.054 CPU·h` (`193.48s`) | `0` failures | `2,296.6 MiB` (`Assembly`) |
| **Total rebuilt (`296` modules)** | — | **`1.042 CPU·h` (`3,750.84s`)** | **`296 / 296 rc=0`** | `2,448.3 MiB` |

Exceeds Scout A's `-1.3 to -1.6 CPU·h` target (**`-1.642 CPU·h`** actual savings) with **zero shard edits**.

## 2. 10-Shard Representative Benchmark Gate (`lean --threads=1` & `leanchecker`)

| Shard | Baseline `lean` | v2 `lean` | `lean` Speedup | Baseline `lean` RSS | v2 `lean` RSS | Baseline `lc` | v2 `lc` | `lc` Speedup | v2 `lc` RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `M3B00` | `45.41s` | `16.84s` | **2.70×** | `2,345.0 MiB` | `1,014.6 MiB` | `49.45s` | `17.68s` | **2.80×** | `1,005.1 MiB` |
| `M3B03` | `45.15s` | `16.85s` | **2.68×** | `2,377.5 MiB` | `1,022.8 MiB` | `49.44s` | `17.78s` | **2.78×** | `1,014.3 MiB` |
| `M25B42` | `52.79s` | `17.60s` | **3.00×** | `680.2 MiB` | `525.2 MiB` | `58.27s` | `19.39s` | **3.00×** | `486.6 MiB` |
| `M25B44` | `55.72s` | `18.77s` | **2.97×** | `1,416.8 MiB` | `743.4 MiB` | `60.93s` | `20.39s` | **2.99×** | `725.1 MiB` |
| `M25B27` | `52.28s` | `18.46s` | **2.83×** | `1,513.0 MiB` | `784.5 MiB` | `55.80s` | `20.02s` | **2.79×** | `785.6 MiB` |
| `M25B22` | `53.30s` | `18.36s` | **2.90×** | `1,548.9 MiB` | `785.8 MiB` | `55.63s` | `19.95s` | **2.79×** | `777.6 MiB` |
| `MxGG03_154005963125_S27` | `33.52s` | `10.75s` | **3.12×** | `771.9 MiB` | `508.1 MiB` | `36.23s` | `13.21s` | **2.74×** | `522.9 MiB` |
| `MxGG05_223336279535_S00` | `31.54s` | `10.05s` | **3.14×** | `630.9 MiB` | `456.5 MiB` | `34.56s` | `12.73s` | **2.72×** | `493.0 MiB` |
| `MxGG00_161847242261_S00` | `34.82s` | `10.79s` | **3.23×** | `666.0 MiB` | `493.9 MiB` | `37.48s` | `13.40s` | **2.80×** | `521.0 MiB` |
| `MxGG05_223336279535_S05` | `32.22s` | `10.18s` | **3.17×** | `649.8 MiB` | `457.4 MiB` | `34.85s` | `12.92s` | **2.70×** | `520.0 MiB` |
| **10-Shard Total / Peak** | **`436.75s`** | **`148.66s`** | **2.94×** | **`2,377.5 MiB`** | **`1,022.8 MiB` (-57.0%)** | **`472.64s`** | **`167.47s`** | **2.82×** | **`1,014.3 MiB` (-56.3%)** |

## 3. Core Engine Optimizations (`lean/Kepler/LP/DenseCore/Checker.lean`)

1. **128-bit Limb-Aligned `BigNat` Accumulator (`PNTree8`)**:
   - Replaced 3-level 8-way inductive tree (`PNTree8`/`PN2`/`PN1`/`PN0`, `~185 ms` per 800 updates) with a 4-`Nat` struct (`accP`, `accN`, `totP`, `totN`) packing 512 × 128-bit slots (`Nat.shiftLeft k 7`) reduced natively by C++ GMP primitives (`~9.6 ms` per 800 updates, **19× faster** and zero intermediate AST nodes in kernel WHNF cache).
   - Zero-branch monotone `totP`/`totN` tracking with a single carry-free guard `Nat.blt t1.totP PN_LIMIT && Nat.blt t1.totN PN_LIMIT` in `checkDenseLeaf`.
2. **Single-Pass Bit-Packed `DenseGraphCache` (`buildDenseCache`)**:
   - Specialized 3/4/5-gon arms in `buildRawDartsAll` storing `nextDi`/`prevDi` directly on `RawDart` (eliminating `rot1`/`zip`/`++` and 240 `rawByPair` lookups in `d3Infos`).
   - Replaced depth-4 `L8 Bool` in `checkNodupDartsNat` and `dedupEdgesAndIdx` with 1024-bit `Nat` bitmasks, fusing `edges`, `nEd`, and 8-bit packed `edgeIdxNat` into 1 pass.
   - O(N) 32-bit bitmask `elementsOfFacesFast` (`flattenRev` + `elementsGoFast`, proven list-equal to `elementsOfFaces`).
   - Fused `nodeIdxNat` (256-bit) + `elemMask` into 1 pass; precomputed bitmasks `oldMask`, `supMask`, `flatMask`, `ge3Mask`, `geS8Mask` with zero-fast-path flags (`hasEdgeCls`, `hasGeS8`, `hasGe3`, `hasQuad23`).
   - Replaced `rawByPair : L8 RawDart` with 32-bit/slot packed `rawPairNat` (lazy — untouched on M3B).
   - Built `faceInfos` directly via contiguous dart ranges (`rangeAdd` with 3/4/5-gon fast arms) and `nodeInfos` directly over `elems` (`collectNodeDarts`).
3. **Non-Recursive Bottom-Up MSB-First `L8`**:
   - Replaced recursive `L8.set`-loop `ofList` and `Option`-allocating `L8.get?` with unrolled bottom-up `take8`/`take64` `L8.ofList` and zero-`Option` `L8.getD`.
4. **Non-Recursive 2-Level `decodeDenseFam` + Hoisted Row Coefficients**:
   - Replaced depth-3 recursive `denseFamTable : L8 DenseFam` with 2-level `Nat.shiftRight code 4` / `Nat.land code 15` switch.
   - Rewrote `selP` to check `p == 3` first; hoisted repeated `Nat.mul mult (selP p ...)` per `denseRowStep*` arm.
5. **Contiguous Linear-Sweep `autoCloseBounds`**:
   - Replaced 250 random-access `PNTree8.get3` calls + `subLnRange` with sequential `shiftRight 128` sweeps (`closeSeqYn`, `closeSeqLn` with inline `sRowSub`, `closeSeqConst`, `closeSeqYe`, and `closeSeqZeroLo` with `p == 0 && n == 0` early exit).

## 4. Soundness Proofs & File Ownership (13 files, all ≤ 1,649 LOC)

All modifications are strictly confined to `lean/Kepler/LP/DenseCore/`:
- `Checker.lean` (1,639 LOC) — v2 engine (preserving exact public signatures of `checkDense*`, `DenseFaceState`, `DenseDynState`, `DenseTreeCert`, `buildDenseCache`, `findEdgeIdx`, `findTriFace`).
- `SoundTree.lean` (1,121 LOC) — carry-free 128-bit `PNTree8.Wf` / `pnSlot_add_shift` / `StepBound` / first-order `StepBoundAcc` + `peel_add*` combinators, bottom-up `L8.ofList_getD2`/`getD3`, and linear-sweep `closeSeq*_sound`.
- `SoundPack.lean` (984 LOC, **new helper**) — pure-Init bit-vector, `getByte`, `getWord32`, `elementsOfFacesFast_eq`, `buildRawDartsAll_cons`, `checkNodupDartsNat_sound`, `dedupEdgesAndIdx_spec`, `buildNodeIdxAndMask_spec`, `buildBoolMask_spec`, `buildPairListMask_spec`, `buildRawPairNat_spec`, `buildNodeInfosAux_getElem`, `buildFaceInfosAux_getElem`.
- `SoundCache.lean` (1,637 LOC) — updated `DenseCacheValid` (`edgeIdx_spec`, `rawPair_spec`) and `buildDenseCache_sound`.
- `SoundDyn.lean` (740 LOC) — updated `findTriFace_sound`, `findEdgeIdx_sound`, and `autoCloseBounds_geo_sound` (with inline `sRowSub`).
- `SoundAlignA.lean`..`SoundAlignF.lean` (1,507–1,649 LOC each) — all 142 alignment theorems upgraded to `PNTree8.StepBound` via first-order `peel_add*`.
- `SoundMxGeo.lean` (997 LOC) & `SoundGeo.lean` (1,454 LOC) — threaded `PNTree8.StepBound` through `denseRowStep*_sound`, `runDenseRows_sound`, and `checkDenseLeaf_sound` (extracting carry-free bounds from `Nat.blt t1.totP PN_LIMIT && Nat.blt t1.totN PN_LIMIT`).

## 5. End-to-End Verification Results

- **`Kepler.LP.DenseCore.NegCtl`**: `rc=0` (`1.04s`, all 8 positive + NC-1..NC-7 controls pass).
- **Soundness tower (12 modules)**: all `12 / 12` compiled to `rc=0` in `4m0s` total.
- **Full Phase 2 rebuild (296 modules = 282 Fleet + 14 downstream)**: **`296 / 296` `rc=0`** (`densecore_v2.tsv`).
- **`lean/scripts/AxiomAudit.lean` (`rc=0`, 5/5 True Standard Three)**:
  ```text
  'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **`lean/Kepler/Spec.lean` (`rc=0`, 4/4 True Standard Three)**:
  ```text
  'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **`python3 scripts/check_antipatterns.py`**: **`PASS`** (`0` violations across all `699` tracked files; `0` blanket `import Mathlib` / `import Mathlib.Tactic`).
- **`git apply --check patch.diff` against HEAD `69d5b22e5`**: **`PATCH_APPLY_CHECK_OK`**; main repo clean; `0` symlinks in workspace & snapshot.
