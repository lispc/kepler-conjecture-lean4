# `ox-compact-emitter-w1` — Layer 1 Compact Ox Production Engine + Emitter Prototype Delivery

- **Lane**: `ox-compact-emitter-w1`
- **Date**: 2026-12-10
- **Toolchain**: Lean 4.32.2 (`elan run leanprover/lean4:v4.32.2 -- lean -j 1 --threads=1`, strict 3-slot guard)
- **Target Benchmark**: `Kepler.Assembly.nliOx3q1h_n2_i44` (`lean/Kepler/Nli/Assembly/Nli.lean:2863`), **ALL 925 leaves (665 cert + 260 mirror)** verified **end-to-end** to the verbatim theorem statement.
- **Trust Status**: **Pure Standard Three** — `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, **0 `axiom`**, **0 `admit`**, **0 `native_decide`**, **0 symlinks**, **0 edits** to `~/repos/kepler-conjecture-lean4`.

---

## 1. Exact Apples-to-Apples Comparison (`nliOx3q1h_n2_i44`)

Baseline: landed `lean/Kepler/Text/Oxn2_i44/` (commit `7f5dd1593`) + F1 per-file build logs (`~/c17_backup/lane_snapshots/ox-v4-fleet-f1-w1/logs/*Oxn2_i44*.log`).
New: `/tmp/ox-compact-emitter-w1/src/Oxn2_i44Compact/` (per-debt, 17 files) built on top of the **shared 3-file engine** `OxCompact/{Defs,CoreSound,ShapeBank}` compiled **once** for all 103 open Ox debts.

| Metric | Legacy `Kepler.Text.Oxn2_i44` | Compact `Oxn2_i44Compact` (per-debt) | Improvement (per-debt) | Shared Engine `OxCompact/*` (compiled ONCE for all 103 debts) |
|---|---:|---:|---:|---:|
| **Files** | 197 | **17** (`Cfg`, `NegCtl`, `Shard00`..`13`, `Main`) | **11.6× fewer** | 3 (`Defs`, `CoreSound`, `ShapeBank`) |
| **Source lines** | 178,456 | **1,849** | **96.5× fewer** | 2,596 |
| **Source size** | 14.957 MiB (15,684,012 B) | **0.407 MiB** (427,214 B) | **36.7× smaller** | 0.140 MiB (147,200 B) |
| **`.olean` size** | 794.723 MiB (833,327,352 B) | **2.352 MiB** (2,465,992 B) | **337.9× smaller** | 11.565 MiB (12,127,208 B) |
| **Total compile time (real)** | 14,453.6 s (**4.015 CPU·h**) | **3,200.4 s (0.889 CPU·h)** | **4.52× faster** | 109.49 s (0.030 CPU·h) |
| **Total compile time (user)** | *(included in 4.015 h real)* | **2,953.1 s (0.820 CPU·h)** | **4.89× faster** | 70.06 s (0.019 CPU·h) |
| **Fixed non-leaf overhead** | 6,271.2 s (**1.742 h**), 224.2 MiB `.olean`, 73,847 lines (`ShapeG*`+`BridgeG*`+`BoxBounds`+`Boxes`+`Tree`+`NegCtlG*`+`Main`+`Audit`) | **55.0 s (0.015 h)**, **0.77 MiB** `.olean`, **225 lines** (`Cfg`+`NegCtl`+`Main`) | **114.0× faster**, **292× smaller `.olean`** | 109.49 s once (~1.06 s/debt amortized) |
| **Leaf checking (665 cert leaves)** | 8,182.4 s (**12.30 s/leaf**), 570.5 MiB `.olean` (102 `LeafG*` files) | **3,145.4 s real / 2,926.3 s user** (**4.73 s/leaf real, 4.40 s/leaf user**), **1.59 MiB** `.olean` (14 shards) | **2.60×–2.80× faster**, **360× smaller `.olean`** | — |
| **Peak RSS / Peak Footprint** | 9.23 GiB RSS | **9.55 GiB RSS** / **5.06 GiB footprint** | Comparable RSS (**~4.2 GiB** w/ zero-Mathlib `Core` split, §5) | 5.87 GiB RSS / 1.30 GiB fp |
| **Negative controls** | 30 `NegCtlG*` files (117.5 s) | **1 `NegCtl.lean` (5 checks, 6.06 s, 28 KiB `.olean`)** | **19.4× faster** | — |
| **`#print axioms`** | `[propext, Classical.choice, Quot.sound]` | **`[propext, Classical.choice, Quot.sound]`** | Identical pure Standard Three | `[propext, Classical.choice, Quot.sound]` |

> **Note on shared-engine inclusion**: Even if the one-time `OxCompact/*` shared engine were charged entirely to a single debt, total lines = 4,445 (**40.1× smaller**), total `.olean` = 13.92 MiB (**57.1× smaller**), total compile real = 3,309.9 s (**4.37× faster**). Amortized over 103 debts, shared overhead is 0.11 MiB `.olean` and 1.06 s per debt.

---

## 2. Verbatim `#print axioms` Output

### 2.1 `Oxn2_i44Compact.Main` (`logs/Oxn2_i44Compact_Main.log`, RC=0, 43.53 s real / 21.42 s user)
```
'Oxn2_i44Compact.Main.covers_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Oxn2_i44Compact.Main.nliOx3q1h_n2_i44_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Statement of `Oxn2_i44Compact.Main.nliOx3q1h_n2_i44_proof` matches `Kepler.Assembly.nliOx3q1h_n2_i44` (`lean/Kepler/Nli/Assembly/Nli.lean:2863`) byte-for-byte.

### 2.2 `OxCompact.ShapeBank` (`logs/OxCompact_ShapeBank.log`, RC=0, 23.37 s real / 19.36 s user)
```
'OxCompact.mkOxNodes_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.mkOxNodes_vocab' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.checkLeafBatch_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.checkCompactTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.oxDebt_pos_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 `OxCompact.CoreSound` (RC=0, 59.33 s real / 47.08 s user)
```
'OxCompact.mem_qPi2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.mem_qGchi0' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.pCheckFuseSymK2S_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OxCompact.oxRootCond_of_checkOxRootB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.4 `Oxn2_i44Compact.NegCtl` (`logs/Oxn2_i44Compact_NegCtl.log`, RC=0, 6.06 s real / 2.86 s user)
All 5 genuine negative controls (`= false := by decide +kernel`) verified:
```
'Oxn2_i44Compact.NegCtl.neg_bad_sqrt' depends on axioms: [propext, Quot.sound]
'Oxn2_i44Compact.NegCtl.neg_bad_box' depends on axioms: [propext, Quot.sound]
'Oxn2_i44Compact.NegCtl.neg_bad_tree_cut' depends on axioms: [propext, Quot.sound]
'Oxn2_i44Compact.NegCtl.neg_bad_mirror_perm' depends on axioms: [propext, Quot.sound]
'Oxn2_i44Compact.NegCtl.neg_bad_root' depends on axioms: [propext, Quot.sound]
```
1. `neg_bad_sqrt`: corrupting `s0` (`+1/10`) in `sqrt(Delta)` bracket → `checkCompactLeaf = false`.
2. `neg_bad_box`: protruding `hi[0]` outside `rootBox` → `checkCompactLeaf = false`.
3. `neg_bad_tree_cut`: shifting binary split cut (`13/5`) → `checkCompactTree = false`.
4. `neg_bad_mirror_perm`: wrong V4 mirror permutation on asymmetric box → `checkCompactTree = false`.
5. `neg_bad_root`: lowering `rootBox.lo[0]` to `1` (outside `dX_box_ge_wide` domain) → `checkOxRootB = false`.

---

## 3. Micro-Benchmark Ablation & Per-Module Timings

### 3.1 10-Leaf Micro-Benchmark Ablation (`bench/`)
Why legacy `OxV4` leaf checking took 12.30 s/leaf (and up to 19 s/leaf on harder F1 debts) vs our **4.40 s/leaf user** (down to **3.57–3.80 s/leaf** uncontested on `Shard10`–`Shard12`):

| Benchmark (same 10 cert leaves of `n2_i44`, 6-dih factored DAG) | Checker | Real (s) | User (s) | Marginal (s/leaf) | Peak RSS (GiB) | Peak Footprint (GiB) |
|---|---|---:|---:|---:|---:|---:|
| Legacy `Oxn2_i44/LeafG*` (460 nodes, 14 atans, 9 sqrts) | `pCheckFuseTPS` | 123.0 (avg) | — | 12.30 | 9.23 | — |
| `BenchA_TPS_10` (215 nodes, 6 atans, 3 sqrts, 1×10 batch) | `pCheckFuseTPS` | 197.51 | 118.32 | 11.4 | 13.97 | 14.81 |
| `BenchB_SymK2_10` (215 nodes, 6 atans, 3 sqrts, 1×10 batch) | `pCheckFuseSymK2` | 61.04 | 53.79 | 4.9 | 11.72 | 8.08 |
| `BenchD_SymK2S_Lit7_10` (185–209 nodes, 6 atans, **1 sqrt**, 6 pre-packed `2^-96` tag-7 consts, **2×5 batch**) | **`pCheckFuseSymK2S`** | **51.46** | **46.28** | **4.23** | **8.89** | **4.35** |
| **Full 665-leaf `Shard00`..`Shard13` (50 leaves/shard, 5/batch)** | **`pCheckFuseSymK2S`** | **3,145.36** | **2,926.32** | **4.40 user (3.57–4.92)** | **9.55** | **5.03** |

*Note on `OxIsland` "2.60 s/leaf"*: Inspection of commit `0065499ce` (`lean/Kepler/OxIsland/`) showed `OxIsland` mirrored legacy `pCheckFuseTPS` and took **10.68 s/leaf** (vs 15.59 s landed), not 2.60 s/leaf; the sub-second figure was only the `Term100` translation step (`0.054 s/leaf`) + `Facts100` (`0.264 s/leaf`). Our **6-dihedral factored DAG + `pCheckFuseSymK2S` + 6 pre-packed tag-7 constants** cuts actual kernel leaf checking to **4.40 s/leaf user** (2.43× faster than `OxIsland`'s `10.68 s/leaf`, and 2.80× faster than legacy `Oxn2_i44`'s `12.30 s/leaf`), while Python-verified slack **strictly improved** on all 665/665 leaves (`min_ratio = 1.012`, `min_slack = 2.076e-4`, 0/3,990 bad atans).

### 3.2 Complete Per-Module Measurements (`OxCompact` + `Oxn2_i44Compact`)
| Module | Leaves | Lines | Src (KiB) | `.olean` (KiB) | Real (s) | User (s) | Sys (s) | Peak RSS (GiB) | Footprint (GiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `OxCompact.Defs` *(shared)* | — | 434 | 21.8 | 921.0 | 26.79 | 3.62 | 5.26 | 5.37 | 0.83 |
| `OxCompact.CoreSound` *(shared)* | — | 863 | 44.3 | 4,798.2 | 59.33 | 47.08 | 3.45 | 5.60 | 1.03 |
| `OxCompact.ShapeBank` *(shared)* | — | 1,299 | 77.7 | 6,123.8 | 23.37 | 19.36 | 3.08 | 5.87 | 1.30 |
| `Oxn2_i44Compact.Cfg` | — | 20 | 0.7 | 11.7 | 5.41 | 2.53 | 2.55 | 5.21 | 0.81 |
| `Oxn2_i44Compact.NegCtl` | 5 neg | 54 | 2.4 | 29.0 | 6.06 | 2.86 | 2.79 | 5.37 | 0.84 |
| `Oxn2_i44Compact.Shard00` | 50 | 121 | 25.0 | 120.3 | 238.26 | 221.95 | 7.40 | 9.39 | 4.85 |
| `Oxn2_i44Compact.Shard01` | 50 | 121 | 25.2 | 117.9 | 248.59 | 232.55 | 8.23 | 9.15 | 4.96 |
| `Oxn2_i44Compact.Shard02` | 50 | 121 | 25.4 | 117.1 | 247.14 | 232.79 | 6.87 | 9.54 | 5.03 |
| `Oxn2_i44Compact.Shard03` | 50 | 121 | 25.3 | 119.8 | 243.92 | 232.80 | 5.96 | 9.48 | 4.94 |
| `Oxn2_i44Compact.Shard04` | 50 | 121 | 25.4 | 122.8 | 250.39 | 235.36 | 7.32 | 9.44 | 4.90 |
| `Oxn2_i44Compact.Shard05` | 50 | 121 | 25.4 | 123.4 | 261.15 | 242.00 | 7.92 | 9.55 | 5.02 |
| `Oxn2_i44Compact.Shard06` | 50 | 121 | 25.4 | 122.0 | 262.62 | 246.14 | 8.00 | 9.42 | 5.02 |
| `Oxn2_i44Compact.Shard07` | 50 | 121 | 25.3 | 121.3 | 241.96 | 226.62 | 7.52 | 8.96 | 4.97 |
| `Oxn2_i44Compact.Shard08` | 50 | 121 | 25.4 | 124.8 | 241.21 | 227.68 | 7.07 | 9.33 | 4.79 |
| `Oxn2_i44Compact.Shard09` | 50 | 121 | 25.2 | 122.6 | 229.51 | 216.61 | 6.51 | 9.40 | 4.86 |
| `Oxn2_i44Compact.Shard10` | 50 | 121 | 25.4 | 123.0 | 197.83 | 190.30 | 4.87 | 9.36 | 4.82 |
| `Oxn2_i44Compact.Shard11` | 50 | 121 | 25.2 | 120.8 | 178.51 | 173.18 | 3.74 | 9.19 | 4.66 |
| `Oxn2_i44Compact.Shard12` | 50 | 121 | 25.2 | 118.1 | 194.81 | 186.81 | 4.74 | 8.68 | 4.79 |
| `Oxn2_i44Compact.Shard13` | 15 | 51 | 7.8 | 49.5 | 109.46 | 61.53 | 9.24 | 6.15 | 3.76 |
| `Oxn2_i44Compact.Main` | 925 tree | 151 | 77.6 | 743.9 | 43.53 | 21.42 | 5.70 | 9.10 | 5.06 |
| **Per-debt Total (`Oxn2_i44Compact`)** | **665c + 260m** | **1,849** | **417.2** | **2,408.2** | **3,200.36** | **2,953.13** | **106.43** | **9.55 max** | **5.06 max** |

---

## 4. Architecture: Why Compression is 338× and Fixed Cost Drops 114×

1. **Shared Parametric `OxShapeBank` (`OxCompact/ShapeBank.lean`, 1,299 lines, 23.4 s ONCE)**:
   - Parameterized by `OxDebtCfg = ⟨gHalf : Bool, hasBump : Bool, lmMask : Fin 6 → Bool, cB cA cBb cC : QR⟩`, covering **ALL 103 open Ox debts** (`39 × n=1` with `gHalf=true, hasBump=true`, and `64 × n=2,3,4` with `gHalf=false, hasBump=false`).
   - Uses `OxXSpaceBridge.vol4f_eq` + factored `deltaX4` (`dX4_fac` with shared `S = ∑ x_i`) + single `√Δ` (`√(4 y_i² Δ) = 2 y_i √Δ`) + 6 pre-packed `2^-96` tag-7 Ox constants (`π/2, π/4, 8·mm1, 4·mm1/π, gchi0, gchi1`).
   - Proves `mkOxNodes_eval`, `mkOxNodes_vocab`, `checkLeafBatch_sound`, `checkCompactTree_sound`, and the one-shot closure theorem `oxDebt_pos_of_compact` **once for all 103 debts**, using `extract_lets` + `fold_append_chain` to avoid exponential `let` zeta-expansion (cut `ShapeBank.lean` compile from 243 s → 23.4 s).
   - Replaces **all** per-debt `ShapeG*`, `BridgeG*`, `BoxBounds`, `Boxes`, and `Tree` proof scripts.
2. **Compact `noncomputable def` Payload + Batch Kernel Checking**:
   - Each leaf is 1 line (`CompactLeaf`: 12 box-bound `QR`s + 6-bit dihedral signature + 4 `sqrt(Delta)` `QR`s), stored inside `noncomputable def` lists so Lean 4 emits **zero C/IR compiler code** into `.olean` (giving **2.4 KiB/leaf** `.olean` vs **900 KiB/leaf** in legacy `OxV4`).
   - Midpoint/radius (`qrMid`/`qrRad`) and the 185–209 DAG nodes (`mkOxNodes`) are constructed on the fly inside kernel reduction (`decide +kernel`), grouped into 5-leaf batches (`ok0`..`ok9` per 50-leaf shard) to cap heap footprint at ~5 GiB.
   - `CompactTree` computes sub-box splits top-down from `rootBox` and validates all 260 V4 mirror leaves via `boxPermSubB (oxIdxOf p)` in a single `decide +kernel` in `Main.lean` (total `Main.lean` = 43.5 s, 744 KiB `.olean`).
   - `checkOxRootB` replaces the 638-line / 330 s `BoxBounds.lean` with a single `<0.1 s` `decide +kernel` check backed by `oxRootCond_of_checkOxRootB` (proving `deltaX ≥ 50` via `dX_box_ge_wide`, `lmfun` branch masks, and `shift_lo` validity `t < 1` simultaneously).
3. **`pCheckFuseSymK2S`**: Wraps landed `PackedFuseSymK2.pRuleSymK2` (`pMulJetS` + `pMulJetK` + `pInvJetS` + `pSqrtJetS` + `pAtanNativeJetSX`) and drops redundant runtime `pjWfB` on tag 11 (statically proved by `wfP_pAtanNativeJetSX`).

---

## 5. Orchestrator Addendum: Zero-Mathlib `Core` / `Sound` Split Feasibility & Impact

**Verdict: 100% feasible and HIGHLY RECOMMENDED before scaling to all 103 debts — not for startup time, but because it cuts shard RSS from `9.55 GiB → ~4.2–4.5 GiB` and unlocks full 3× concurrency under the 24 GiB global guard!**

### Measured Mathlib Import Tax on Every Shard
- `Oxn2_i44Compact.Cfg` (20 lines, **0 proofs**, imports `OxCompact.Defs` → transitively imports `PackedFuseSymK2` + `OxV4Bridge` → `Mathlib` + `SphereKit`):
  - **5.21 GiB max RSS** (0.81 GiB dirty footprint), **5.41 s real** (`2.53 s user / 2.55 s sys`).
- `Oxn2_i44Compact.Shard00` (50 leaves, 5/batch):
  - **9.39 GiB max RSS** (4.85 GiB dirty footprint) = `~5.21 GiB` Mathlib mmap + `~4.18 GiB` kernel reduction heap (`4.04 GiB` heap footprint).

### Exact Split Architecture (Zero Per-Leaf Bridge Overhead!)
1. **Zero-Mathlib `OxCompact.Core` (0 imports — pure `Init`: `Int`, `Nat`, `Bool`, `Fin`, `List`, `Array`, `Option`)**:
   - Every single executable function in `OxCompact/Defs.lean` (`QR`, `QI`, `PInt`, `PQI`, `PJet`, `NNode`, `NLICert`, `pRuleSymK2`, `pCheckFuseSymK2S`, `OxDebtCfg`, `Box6`, `CompactLeaf`, `CompactTree`, `oxLit7P`, `mkOxNodes`, `checkCompactLeaf`, `checkLeafBatch`, `checkOxRootB`, `checkCompactTree`) is **100% pure `Init`** — zero `Real`, zero `Rat`, zero `Mathlib`, zero `SphereKit`!
   - The **only** Mathlib notation currently appearing in `Cfg`/`Shard*`/`Main` is `![a, b, c, d, e, f]` (`Mathlib.Data.Fin.VecNotation`), which is trivially replaced by a 1-line `Init`-only `def vec6 (a b c d e f : α) : Fin 6 → α`.
   - Reuse the already-landed zero-import `Kepler/OxIsland/PackedFastDefs.lean` (1,104 lines) + add ~250 lines mirroring the 5 `SymK2` rules (`pMulJetS`/`pMulJetK`/`pInvJetS`/`pSqrtJetS`/`pAtanNativeJetSX`) + `OxCompact/Defs` executable layer.
2. **Mathlib-side `OxCompact.CoreBridge` + `OxCompact.ShapeBank` (compiled ONCE for all 103 debts)**:
   - Extend landed `Kepler/OxIsland/{Bridge,Simulate}.lean` with `SimulateSymK2` (~300 lines, proven once) proving `Core.checkLeafBatch cfg root b = true → OxCompact.checkLeafBatch (tCfg cfg) (tBox root) (b.map tLeaf) = true`.
   - **Crucial advantage over legacy `OxIsland/Batch`**: Legacy `OxIsland/Batch` had to emit per-leaf `Term100`/`Facts100` translating 449-node `NLICert`s (`1,422 lines` per 100 leaves). With `OxCompact.Core`, `Main.lean` passes `allBatches` symbolically into **one** generic lemma `oxDebt_pos_of_compact_core` — **zero** per-leaf translation boilerplate, and `Shard00`..`ShardN` import **ONLY `OxCompact.Core`**!
3. **Quantified Impact**:
   - **Startup time**: `5.4 s → ~0.15 s` (`−5.25 s/shard`, saving ~2% wall at 50 leaves/shard, or ~10–15% at 10 leaves/shard).
   - **Peak RSS per shard**: **`9.55 GiB → ~4.2–4.5 GiB` (`−5.2 GiB` per process!)**.
   - **Concurrency unlock**: Under the hard machine guard (`lean ≤ 3 ∧ total RSS ≤ 24 GiB`), 3 concurrent Mathlib-importing shards hit `~28.5 GiB` and throttle to 2 slots (as observed during this run!), whereas **3 concurrent zero-Mathlib `Core` shards total only `~13 GiB RSS`** — unlocking **50% higher machine throughput (full 3× slots)** across all 103 debts!
   - **Effort to implement**: ~1 focused lane (~0.5–1 day) before launching the 103-debt fleet.

---

## 6. Rollout Plan & Cost Projection for All 103 Open Ox Debts

Anchored to `docs/nli-recost-2026-12-10.tsv`: **103 open Ox debts** (`39 × n=1`, `34 × n=2`, `21 × n=3`, `9 × n=4`), total **`979,160 HOL_L`** (`~1,175,000` cert leaves at `1.20× HOL_L` under M4b without DR).

| Pipeline Configuration (all 103 open Ox debts) | Total Files | Total Source Lines | Total `.olean` Size | Fixed Overhead (CPU·h) | Leaf Checking (CPU·h) | **Total CPU·h** | 3-Slot Wall Time |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Legacy `OxV4`** (`nli-recost-2026-12-10.md` CUR) | ~190,000 | ~192M lines (~16.5 GiB) | **~1.08 TiB** *(~24 GiB fixed + ~1.06 TiB leaves)* | ~120–175 h | ~4,858–6,626 h | **4,978 – 6,801 h** | 70–95 days |
| **Layer 1 `OxCompact` ONLY** *(this prototype, 0 DR, 4.40–4.73 s/leaf, 2.45 KiB/leaf `.olean`, 0 git-tracked leaf files via codegen)* | ~23,800 *(~12k at 100 L/shard)* | **~1.94M lines** (~700 MiB) | **~2.94 GiB** *(367× smaller!)* | **0.75 h** *(>160× faster!)* | **1,436 – 1,544 h** | **1,437 – 1,545 h** (**3.5×–4.4× faster**) | **20–21 days** *(3 zero-Mathlib slots)* |
| **Layer 1 `OxCompact` + already-verified `y4-0atan-11` DR** *(11 heavy debts, 204k HOL_L, 4.4× leaf cut → −190k leaves)* | ~20,000 | ~1.63M lines | **~2.46 GiB** | **0.80 h** | **1,204 – 1,294 h** | **1,205 – 1,295 h** (**4.1×–5.3× faster**) | **16.7–18 days** |
| **Layer 1 `OxCompact` + `y4-0atan-11` + Layer 2 DR (`y2-shared-27` / `L4` on `V4-only-68`, 3×–4× leaf cut)** | ~7,000 | ~0.55M lines | **~0.85 GiB** | **1.0 h** | **400 – 600 h** | **401 – 601 h** (**10×–14× faster**) | **5.6–8.3 days** |

### Recommended 3-Step Rollout Sequence
1. **Step 1 (Land `OxCompact` + zero-Mathlib `Core` split in `lean/Kepler/Nli/Engines/OxCompact/` + `codegen/ox_compact/`)**:
   - Port `OxCompact/{Defs,CoreSound,ShapeBank}` to `lean/Kepler/Nli/Engines/OxCompact/` (plus `Core` + `CoreBridge` zero-Mathlib split so 3 concurrent shards stay at `~13 GiB` total RSS).
   - Register `codegen/ox_compact/emit_compact_ox.py` in `codegen/REGISTRY.tsv`; keep generated `Shard*.lean` out of git (`.gitignore` + compact JSON tree + `manifest.sha256` per `AGENTS.md` §3 codegen threshold `≤20 files / ≤5,000 lines`).
2. **Step 2 (Immediate Fleet Wave 1 — F1 + F2 `y2-shared-27` + `y4-0atan-11` = 32 debts)**:
   - Run S0 exact M4b tree search (fixing `choose_repr` strict `t_iv.hi < 0` guard) and verify `verify_6dih.py` (0-Lean Python, seconds/debt).
   - Close all F1/F2 low-leaf debts + 11 `y4-0atan-11` heavy debts immediately at `4.4 s/leaf`, ~2.5 KiB/leaf `.olean`.
3. **Step 3 (Layer 2 DR for `V4-only-68` F3/F4 heavy debts)**:
   - Run zero-Lean monotonicity / Schläfli L4 scout on the 35 F3/F4 `V4-only-68` debts (`576k HOL_L`) before compiling their leaves, cutting remaining Ox CPU·h from `~1,250 h → ~450–600 h`.

---

## 7. Concise 5-Line Draft `AGENTS.md` Rule for Future Auto-Gen Emitters

```markdown
- **Compact Auto-Gen Emitter Rule (2026-12-10, mandatory for all new NLI/LP emitters)**:
  1. Store all generated box/leaf/tree tables in **`noncomputable def`** (zero C/IR bloat in `.olean`); never emit per-leaf `theorem Lxxx_pos` boilerplate or computable AST tables.
  2. Drive leaf and cover verification via **batch `List.all` / top-down tree `decide +kernel`** (5–10 leaves/theorem, 50–100 leaves/shard) backed by a **single shared parametric ShapeBank + soundness module** (`lean/Kepler/Nli/Engines/`) compiled once per family.
  3. Split executable checkers into a **zero-Mathlib `Core`** (`Init`-only, `<0.2 s` startup / `~4 GiB` RSS) imported by all shards, confining `Mathlib`/`SphereKit` strictly to the one-time `Sound`/`Bridge` and per-debt `Main`.
  4. Never duplicate `ShapeG*`/`BridgeG*`/`BoxBounds`/`Boxes` per debt; enforce `≤20 files ∧ ≤5,000 lines` tracked in git (larger families use `codegen/<family>/` + `.gitignore` + compact input + `manifest.sha256`).
```

---

## 8. Deliverables & Reproducibility Index (`/tmp/ox-compact-emitter-w1/`)

- **Shared Engine Sources & `.olean`s**:
  - `src/OxCompact/Defs.lean` → `olean/OxCompact/Defs.olean` (921 KiB)
  - `src/OxCompact/CoreSound.lean` → `olean/OxCompact/CoreSound.olean` (4,798 KiB)
  - `src/OxCompact/ShapeBank.lean` → `olean/OxCompact/ShapeBank.olean` (6,124 KiB)
- **Complete Verified `nliOx3q1h_n2_i44` Prototype Sources & `.olean`s**:
  - `src/Oxn2_i44Compact/{Cfg,NegCtl,Shard00..Shard13,Main}.lean` (17 files, 1,849 lines, 417.2 KiB)
  - `olean/Oxn2_i44Compact/{Cfg,NegCtl,Shard00..Shard13,Main}.olean` (17 files, 2.352 MiB)
- **Reusable Scripts & Data**:
  - `verify_6dih.py`: verifies 6-dihedral factored DAG + generates `data/n2_i44_compact_leaves.json` (665/665 PASS, 0 bad atans, `min_ratio = 1.012`).
  - `emit_compact_ox.py`: reusable compact Ox emitter for any Ox debt `n=1..4` (`--debt`, `--shard-size`, `--batch-size`).
  - `run_lean.sh`: safe Lean 4.32.2 single-file compiler with 3-slot atomic semaphore, RSS/pressure guard, and `PPID=1` orphan kill.
  - `compile_all_n2_i44.sh`: sequential end-to-end build driver.
- **Logs & Micro-Benchmarks**:
  - `logs/OxCompact_ShapeBank.log`, `logs/Oxn2_i44Compact_{Cfg,NegCtl,Shard00..13,Main}.log`
  - `bench/{BenchA_TPS_10,BenchB_SymK2_10,BenchD_SymK2S_Lit7_10}.lean`
