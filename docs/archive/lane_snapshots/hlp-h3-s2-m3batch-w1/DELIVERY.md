# DELIVERY — `hlp-h3-s2-m3batch-w1` (Phase H3-S2: M3 Zero-Mathlib $O(\text{nnz}\log V)$ `checkM3Batch` Unconditional Kernel Closure)

- **Date**: 2026-12-10
- **Toolchain**: Lean `leanprover/lean4:v4.32.2`, standalone `nice -n 19 lean --threads=1` under 5-slot cooperative guard (`lean <= 5 ∧ RSS <= 24 GB ∧ vm_pressure < 2`, `/tmp/lean_slot{1..5}.d`, `PPID=1` guard, no `exec`, no `lake build`)
- **Scope**: Pure addition of zero-Mathlib `M3CheckCore` + one-time modular `M3CheckSound` + generators + 3 S1 pilots (`P0`, `R1`, `R3`) + exact S1 median benchmark (`P3`) + 20-record batch (`Batch20`) + 9 negative control attacks + compile-fail probe. Main repo tracked files and `.lake` strictly untouched.
- **Trust**: **ZERO** `sorry` / `admit` / `axiom` / `native_decide`. Pure Standard Three (`[propext]` for zero-Mathlib `Core` theorems; `[propext, Classical.choice, Quot.sound]` for unconditional `Sound` theorems). **ZERO unproven hypotheses** (`0` `RecordFacts`, `0` `hasm`, `0` `hbox119`/`hbox120`, `0` M05 pin imports!).

---

## §0 Executive Verdict — **`HLP-H3-S2-M3BATCH-GO`**

1. **All targets crushed**:
   - **Amortized M3 per-record cost (`Batch20Core`, 20 records, mean 729.5 rows / 1,495 nnz — heavier than corpus mean 695.0 rows / 1,434.7 nnz)**:
     - **`2.688 s real / 2.625 s CPU` per record** (target: `< 3 s/rec real`),
     - **`1.34 GB` peak RSS** (target: `< 4 GB/proc`, 5 parallel slots = `6.7 GB` total vs `24 GB` guard),
     - **`20.9 KB` `.olean`/record** (`418.8 KB` for 20 records).
   - **Full 19,237-graph unconditional M3 fleet projection (962 batches × 20 rec/batch)**:
     - **Total CPU**: **`14.03 CPU·h`** raw conservative (**`13.46 CPU·h`** nnz-adjusted) — **beats `< 16 CPU·h` target**, **133× faster** than S1 full-kernel (`1,870 CPU·h`), **>290× faster** than S1 literal (`>4,100 CPU·h` NO-GO), and **4.9× faster** than even S1's *conditional* fleet (`68.4 CPU·h` which still carried unproven `RecordFacts` + `hasm` + `hbox119/120`!).
     - **Wall clock @ 5 slots**: **`2.87 h`** (vs S1 full-kernel `1,870 h = 78 days` @ 1 slot — **650× wall-clock speedup!**).
     - **Total `.olean` footprint**: **`~403 MB`** for all 19,237 graphs (vs M05 `3.64 GB` + S1 `~1.2 GB`).
   - **100% Unconditional Mathematical Closure**: Every M3 record proves `LpGraphCertifiedR2 ⟨rec.faces⟩` and `TreeOKR2 bc cg ⟨rec.faces⟩ (fun P => MainSatX ⟨rec.faces⟩ P) (.terminal term)` directly with **ZERO extra hypotheses** — eliminating `RecordFacts`, `hasm`, `hbox119`/`hbox120` (via `LpGeoG8Box`), and M05 pin imports all at once.

---

## §1 Root-Cause Diagnosis of S1's `350 s/rec` & `15.7 GB RSS` Bottleneck

Profiling S1 (`hlp-m25-m3-build-w1`) and our initial v1 prototype revealed **6 compounding bottlenecks**:

| # | S1 Bottleneck | Measured Impact in S1 | Fix in H3-S2 (`M3CheckCore` v2) |
|---|---|---|---|
| 1 | **Mathlib import tax** (`M3KitPerm` → `LpModelSatX` → `Mathlib`) | ~5 s startup + **6.2 GB RSS** × 2 modules/rec (`12.8 s/rec` even with 0 kernel proofs) | **Zero-Mathlib pure-`Init` `M3CheckCore`** (`LEAN_PATH` excludes Mathlib entirely; baseline RSS ~487 MB) |
| 2 | **Rational `Int.floor`/`Int.ceil` in kernel `decide`** (`RecordFacts.cols` ran `rowOfDatX` directly on 55-digit `Rat` constants 699×) | **265.8 s CPU / 12.4 GB RSS** on median P3 | Pre-rounded exact `Nat` constants parsed from `LpLitP3..P7`, proved sound ONCE in `M3CheckSoundRows{A,B}` |
| 3 | **Repeated $O(\|F\|\cdot\|D\|)$ graph scans + quadratic `List.mem`/`List.Perm`** (`subsetAG + hidx + hln`) | **80.8 s CPU / 11.2 GB RSS** on median P3 | Precomputed `GraphCache` (`LTree` O(log n) tables built ONCE per graph, `<0.1 s`); direct `subLnElems` eliminates `List.Perm` entirely |
| 4 | **Quadratic column-major transposition (`cmOfMapped`, $O(\text{ncols}\times\text{nnz})$)** (`literal payload`) | **>13 min CPU / 12+ GB RSS (NO-GO)** | Direct row-major dual accumulation in $O(\text{nnz}\log V)$ — eliminates `LPCM`, `hasm`, and M05 pin imports |
| 5 | **Kernel `Int` arithmetic + radix-2 depth-15 `ZTree` + `by decide` double-eval** (measured in our own v1 prototype: `P3 = 11.81 s`) | `by decide` runs twice (elaborator `3.92 s` + kernel `3.65 s`); `Int.add/mul` are non-primitive; depth-15 = 15 steps/nnz | Pure-`Nat` `(pos, neg)` 4-way radix `PNTree` (depth 8, `4^8=65536`, direct C++ GMP `Nat.add/mul/div/mod/ble/blt/beq`) + **`decide +kernel`** (1× kernel eval only!) → `P3` drops `11.81 s → 3.89 s` |
| 6 | **Single-theorem batch WHNF cache growth** (measured in v1 `Batch20`: `12.65 GB RSS / 559 s`) | Kernel retains WHNF cache across all 20 records in one `decide` | Per-record `theorem ok_i : checkM3Record rec_i = true := by decide +kernel` assembled into `batch_ok` in term mode (<1 ms) → `Batch20` drops `559 s / 12.65 GB → 53.76 s / 1.34 GB`! |

---

## §2 Architecture (`Core / Sound` Physical Split)

### Zero-Mathlib Pure-`Init` Engine (imports NOTHING; compiled with `LEAN_PATH=$POOL_LIB` only)
- `Kepler/Text/LP/M3/M3CheckCore.lean` (567 lines, `forbid_heavy_imports=True`):
  - `PNTree` (4-way sparse `(pos, neg) : Nat × Nat` accumulator, depth 8, `4^8 = 65536 > 32768`)
  - `LTree` (binary lookup tree for O(log n) `GraphCache` tables & pre-built depth-7 `famTable`)
  - `buildGraphCache` (validates `faces.length < 32`, `0 < f.length`, `x < 32`, `darts.length < 128`, `elems.length < 32`, `checkNodupDarts`, builds O(log n) dart/face/node lookup tables ONCE per graph)
  - `m3Row` (all 100 M3 families = 97 `root97` + `ineq106` with `3 < di.flen` check + `ineq119` + `ineq120`, exact pure-`Nat` constants across `p ∈ {3,4,5,6,7}` directly generated from `LpLitP3..P7`)
  - `checkM25Leaf`, `checkM3Record`, `checkM3Batch` (chunked 16-row `Nat` unpacking for strictly linear GMP limb cost)

### One-Time Soundness Bridge (compiled ONCE; all 4 files `< 2,000` lines)
- `Kepler/Text/LP/M3/M3CheckSoundBase.lean` (1,056 lines): `decodeVar`, `PNTree` soundness, `LTree` soundness, `buildGraphCache_sound` (incl. `Nodup` ⇒ exact `faceOf`/`posInFace`/`nextDart`/`prevDart`), `toFamX`, `rowSatXR_of_m3Fam` (consuming `LpGeoG8Box.mSatRX_ineq119/120_of_modelSatR2` unconditionally!).
- `Kepler/Text/LP/M3/M3CheckSoundRowsA.lean` (1,811 lines): `m3Row_sound` for families 0..49 across `p ∈ {3..7}` (250 cases).
- `Kepler/Text/LP/M3/M3CheckSoundRowsB.lean` (1,894 lines): `m3Row_sound` for families 50..99 across `p ∈ {3..7}` (250 cases).
- `Kepler/Text/LP/M3/M3CheckSound.lean` (303 lines): `runChunk_sound`, `runChunks_sound`, `runExtra_sound`, `checkM25Leaf_sound`, **`checkM3Record_sound : checkM3Record rec = true → LpGraphCertifiedR2 ⟨rec.faces⟩`**, **`checkM3Record_treeOKR2`**, **`checkM3Batch_sound`**.

---

## §3 Measured Benchmarks & Apples-to-Apples Speedup Table

### 3.1 Engine & One-Time Modules

| Module | Zero-Mathlib? | rc | Real (s) | CPU u+s (s) | Peak RSS (MB) | `.olean` size |
|---|---|---:|---:|---:|---:|---:|
| `M3CheckCore.lean` (567 lines) | **YES** | 0 | 3.35 | 2.88 | 487.0 | 5.83 MB |
| `LpGeoG8Box.lean` (from H1a, 275 lines) | No (one-time) | 0 | 7.12 | 5.13 | 5,893.8 | 298 KB |
| `M3CheckSoundBase.lean` (1,056 lines) | No (one-time) | 0 | 12.52 | 12.16 | 6,043.9 | 4.29 MB |
| `M3CheckSoundRowsA.lean` (1,811 lines) | No (one-time) | 0 | 15.48 | 15.24 | 6,160.3 | 5.19 MB |
| `M3CheckSoundRowsB.lean` (1,894 lines) | No (one-time) | 0 | 14.58 | 14.46 | 6,158.7 | 4.06 MB |
| `M3CheckSound.lean` (303 lines) | No (one-time) | 0 | 5.02 | 4.99 | 5,916.3 | 795 KB |
| **Total one-time engine build** | — | **0** | **58.07** | **54.86** | — | **20.46 MB** |

### 3.2 Pilot & Batch Comparison (S1 vs H3-S2 v2)

| Pilot / Benchmark | Hypotheses Carried | S1 Fleet (conditional) | S1 Full-Kernel (`--facts-kernel`) | S1 Literal (`payload`) | **H3-S2 Zero-Mathlib `Core` (`decide +kernel`)** | **H3-S2 Thin `Sound` Assembly** | **Speedup vs S1 Full-Kernel** |
|---|---|---|---|---|---|---|---|
| **`P0`** (`105844038257_t0000`, 95 rows / 229 nnz) | **0 hypotheses** (`LpGraphCertifiedR2` + `TreeOKR2`) | — | 35.7 s CPU / 7.5 GB | 35.7 s / 7.5 GB | **1.13 s real / 1.01 s CPU / 497 MB / 16.2 KB** | 4.17 s real / 4.13 s CPU / 9.9 KB | **35.3× CPU**, **15.1× RSS** |
| **`P3`** (`10034667184_t0000`, 699 rows / 1,387 nnz — **exact S1 median!**) | **0 hypotheses** (`LpGraphCertifiedR2` + `TreeOKR2`) | 12.8 s CPU / 6.3 GB *(+`RecordFacts`+`hasm`+`hbox120`)* | **352.8 s CPU / 15.7 GB** *(+`hasm`+`hbox120`)* | **>780 s NO-GO / 12+ GB** | **3.89 s real / 3.59 s CPU / 960 MB / 30.8 KB** | 4.01 s real / 3.97 s CPU / 9.9 KB | **98.3× CPU**, **16.4× RSS** (**>217× vs literal!**) |
| **`R1`** (`46026013883`, 5 leaves, 3,854 rows) | 0 `RecordFacts`, 0 `hasm`, 0 `hbox119/120`; only genuine M2 `ExtraRowsSat` (3–10 rows/leaf) | 64.0 s CPU / 6.3 GB *(10 modules)* | ~1,750 s / 15.7 GB | >3,900 s NO-GO | **15.93 s real / 15.45 s CPU (3.09 s/leaf) / 1.15 GB / 174 KB** | 4.44 s real / 4.41 s CPU / 16.9 KB | **~113× CPU**, **13.6× RSS** |
| **`R3`** (`211486284142`, 11 leaves, 8,254 rows) | 0 `RecordFacts`, 0 `hasm`, 0 `hbox119/120`; only genuine M2 `ExtraRowsSat` (1–14 rows/leaf) | 140.8 s CPU / 6.3 GB *(22 modules)* | ~3,850 s / 15.7 GB | >8,580 s NO-GO | **34.61 s real / 33.51 s CPU (3.05 s/leaf) / 1.08 GB / 311 KB** | 4.36 s real / 4.33 s CPU / 30.0 KB | **~115× CPU**, **14.6× RSS** |
| **`Batch20`** (20 M3 records from `easy_6.dat`, mean 729.5 rows / 1,495 nnz) | **0 hypotheses** (`∀ r ∈ batchRecs, LpGraphCertifiedR2 ⟨r.faces⟩`) | 256 s CPU / 6.3 GB *(conditional)* | ~7,056 s / 15.7 GB | >15,600 s NO-GO | **53.76 s real / 52.50 s CPU = 2.69 s real (2.63 s CPU)/rec / 1.34 GB / 419 KB (20.9 KB/rec)** | 4.24 s real / 4.21 s CPU (0.21 s/rec) / 27.1 KB | **134× CPU**, **11.8× RSS** |

---

## §4 19,237-Record M3 Fleet Projection (NOT LAUNCHED — Ready for Approval)

Using the measured `Batch20` rate (`2.688 s real / 2.625 s CPU` per record at `K = 20` records/batch; 962 zero-Mathlib `Core` batch files + ~10 wave-level thin `Sound` assembly modules):

| Metric | S1 Conditional Fleet (leaves `RecordFacts`+`hasm`+`hbox` open!) | S1 Full-Kernel (`--facts-kernel`, still leaves `hasm`+`hbox` open!) | **H3-S2 `checkM3Batch` (100% UNCONDITIONAL, 0 hypotheses!)** | Target |
|---|---:|---:|---:|---:|
| **Per-record CPU** | 12.8 s | ~350 s | **2.625 s** (2.52 s nnz-adjusted) | `< 3 s` |
| **Total CPU (19,237 graphs)** | 68.4 CPU·h | ~1,870 CPU·h | **14.03 CPU·h** (13.46 CPU·h nnz-adj) + 0.02 h Sound | **`< 16 CPU·h` ✓** |
| **Wall clock** | 22.8 h @3 slots | ~1,870 h @1 slot | **2.87 h @5 slots** (2.76 h nnz-adj) | — |
| **Peak RSS / process** | 6.3 GB | 15.7 GB (1-slot max) | **1.34 GB** (5 slots = 6.7 GB ≪ 24 GB) | **`< 4 GB` ✓** |
| **Total `.olean` size** | ~1.0 GB (+3.64 GB M05) | ~1.2 GB (+3.64 GB M05) | **~403 MB** (0 M05 pin imports!) | — |
| **Total source size** | ~1.0 GB | ~1.0 GB | **~142 MB** (`.gitignore` + generator + `manifest.sha256`) | ADR-10 ✓ |

---

## §5 Verbatim `#print axioms` & Negative Controls

### Verbatim `#print axioms` (0 `sorryAx`, 0 `Lean.ofReduceBool`)
```text
'Kepler.Text.LP.M3.Sound.checkM25Leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Sound.checkM3Record_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Sound.checkM3Record_treeOKR2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Sound.checkM3Batch_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.P0Core.rec_ok' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.P0Sound.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.P0Sound.treeOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.P3Core.rec_ok' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.P3Sound.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.P3Sound.treeOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.R1Core.ok_t0' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.R1Core.ok_t4' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.R1Sound.leaf_t0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.R1Sound.leaf_t4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.R3Core.ok_t0' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.R3Core.ok_t10' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.R3Sound.leaf_t0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.R3Sound.leaf_t10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.Batch20Core.batch_ok' depends on axioms: [propext]
'Kepler.Text.LP.M3.Pilots.Batch20Sound.batch_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.Batch20Sound.cert_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.M3.Pilots.Batch20Sound.cert_19' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Negative Control Probes (`NegControls.lean` + `NegCtlMustFail.lean`)
- **`NegControls.lean`** (`rc=0`, 1.65 s, 817 MB RSS, zero-Mathlib): All **9/9** attack vectors proved `= false` by `decide +kernel`:
  1. `neg_bad_prec_low` (`p = 2`)
  2. `neg_bad_prec_high` (`p = 8`)
  3. `neg_corrupted_row` (dropped chunk 0 → negative dual residual)
  4. `neg_bad_bound_G` (inflated multiplier → `G ≥ 12*D`)
  5. `neg_out_of_range_idx` (`idx = 200 ≥ nDarts`)
  6. `neg_ineq106_tri_face` (`ineq106` on 3-face dart, violates `3 < faceLen`)
  7. `neg_dup_dart_graph` (duplicated face, violates `checkNodupDarts`)
  8. `neg_wrong_graph` (missing face / wrong graph id)
  9. `neg_unknown_fam` (`famCode = 100`) & `neg_bad_batch` (`[rec, recCorruptedRow]`)
- **`NegCtlMustFail.lean`** (`rc=1`, 0.63 s, zero-Mathlib): Kernel rejects `checkM3Record recCorruptedRow = true := by decide +kernel`.

---

## §6 Deliverables & Snapshot (`~/c17_backup/lane_snapshots/hlp-h3-s2-m3batch-w1/`)

- `DELIVERY.md` (this report)
- `patch.diff` (`a/lean/Kepler/Text/LP/M3/{M3CheckCore,M3CheckSoundBase,M3CheckSoundRowsA,M3CheckSoundRowsB,M3CheckSound}.lean`, pure addition, 5 files, all `< 2,000` lines; depends on `LpGeoG8Box.lean` from `hlp-h1a-g8-geocorex-w1`)
- `src/` — all 5 engine modules + all 12 pilot/batch/negative-control `.lean` files
- `gen/` — `gen_m3_core.py`, `gen_m3_sound.py`, `gen_m3_batch.py`, `gen_neg_controls.py`, `compile1.py`
- `logs/` — all compilation logs with `/usr/bin/time -l` metrics and verbatim `#print axioms`
- `SHA256SUMS` — sha256 checksums for every file in the snapshot (0 symlinks verified)
