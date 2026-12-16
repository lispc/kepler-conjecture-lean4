# `prodcert-v2-hex-m3-w1` — `ProdCert` v2 Engine & Hex (`p = 3`) 165-Shard Pure-Kernel Closure

## 1. Executive Summary (`HEX-V2-SWITCH-GO` COMPLETE)

- **Versioned pure-addition `ProdCert` v2 engine** landed in `lean/Kepler/Graphs/ProdCert/V2/{Checker,Sound,NegTest}.lean` with **zero edits to existing `ProdCert` v1 files** (`TriIsoCert` and `QuadIsoCert` `.olean`s require **0 recompilation**).
- **All 165 Hex (`p = 3`) shards + `HexArchTree` + `Roots00..07` + `ArchCheck00..03` + `Asm00..07` + `Main` (187 Lean files)** compiled `rc = 0` under pure kernel reduction (`by decide +kernel`, **zero `native_decide`, zero `sorryAx`**).
- **Wired `TameClassification.lean`** in the isolated pool (`rc = 0`):
  - `Kepler.Graphs.HexIsoCert.same_3_tame` = **`[propext, Classical.choice, Quot.sound]`**
  - `Kepler.Graphs.HexIsoCert.Main.same_3_tame` = **`[propext, Classical.choice, Quot.sound]`**
  - `Kepler.Graphs.tame_classification` `native_decide` count dropped **`488 → 198` (`−290` axioms eliminated; remaining 198 are strictly `pent_*`, 0 `hex_*`, 0 `sorryAx`)**.
- **Measured 165-shard total CPU**: **`6.081 CPU·h`** (beating the `6.86 CPU·h` C++ Mode B projection by **11.4%**), with **Peak RSS median `3.288 GiB`**, **p99 `4.665 GiB`**, **max `5.051 GiB`** (`S155`, peak memory footprint `4.492 GiB`).
- **Key operational discovery (`set_option Elab.async false`)**: Lean 4.32 enables `Elab.async = true` by default even under `--threads=1`, queuing hundreds of `decide +kernel` theorems in RAM simultaneously on high-root shards (`S000` with 318 roots hit `16.75 GiB` RSS / `24.16 GB` footprint). Adding `set_option Elab.async false` in `gen_isodag_cert_v2.cc` dropped `S000` to **`1.042 GiB` RSS (`16.1×` lower)** / **`0.530 GiB` footprint (`42.5×` lower)** and sped it up `108.5s → 97.0s`.

---

## 2. `ProdCert` v2 Engine (`lean/Kepler/Graphs/ProdCert/V2/`)

Tracked files (zero edits to `ProdCert` v1):
- `lean/Kepler/Graphs/ProdCert/V2/Checker.lean` (1,041 lines, `rc=0`, `3.54s`, `0.820 GiB` RSS; imports ONLY `ProdCert.Checker`, zero Mathlib, zero `ArchiveData.*`):
  - `ArchTree` (`toListAux`, `getAt`)
  - `M2_simple`: `minimalVertexFast2` (concentric `minH` with `maxDeg` tie-break)
  - `strongB2`: `faceStatsV2`, `minBGenCap`, `b2RowInfoV2` (`n=15` forced 3-gons + `deg + maxDegInc ≤ 4` + `vNoNewExc`), `b2SingleFast`, `b2PairFast`, `b2FarkasCheckV2`, `b2FarkasCheckForPolyV2`
  - `enhPre`: `buildBdStatsV2`, `checkDegAddV2`, `projDegExceedsV2`, `expandSplitFastV2`
  - `checkRootPathV2`, `checkPackedIsoDagV2`, and `checkPackedIsoDagChunkV2_eq_decode`
- `lean/Kepler/Graphs/ProdCert/V2/Sound.lean` (3,536 lines, `rc=0`, `19.34s`, `1.860 GiB` RSS):
  - Zero-sorry, pure Standard Three soundness proofs for all V2 primitives and `same_p_tame_of_packed_isodag_v2`.
- `lean/Kepler/Graphs/ProdCert/V2/NegTest.lean` (44 lines, `rc=0`, `0.53s`, `0.718 GiB` RSS):
  - 6 pure-kernel negative controls (`= false := by decide +kernel`): `neg_truncated_seed`, `neg_fake_b1_seed`, `neg_fake_b2_single_seed`, `neg_fake_b2_pair_seed`, `neg_fake_final_seed`, `neg_tampered_rootpath`.

Independent C++ mirror verification (`verify_prodcert_mirror` on `hex_v2_bundle.bin`, `11.78s`):
- `15,231/15,231` root certs PASS, `15,230/15,230` rootPaths PASS, `165/165` shards PASS, `5/5` mirror negative controls REJECTED.

---

## 3. Pilot Gate & `Elab.async false` Calibration

Before running the 165-shard fleet, the strict pilot compiled `HexArchTree` + `Roots00..07` + 3 representative shards (`S000` light Wave-1 / 318 roots, `S128` heaviest `max_root_words = 1,306`, `S163` highest predicted RSS `5.004 GiB` / `max_root_splits = 500` / `max_live_slots = 351`):

| Target | Mode | Wall (s) | CPU (s) | Peak RSS (GiB) | Peak Footprint (GiB) | Notes |
|---|---|---:|---:|---:|---:|---|
| `S000` | default (`Elab.async=true`) | 108.47 | 138.24 | 16.748 | 22.503 | 636 async tasks queued simultaneously |
| `S000` | `Elab.async false` | **97.00** | **96.36** | **1.042** | **0.530** | **16.1× lower RSS, 42.5× lower footprint** |
| `S128` | default (`Elab.async=true`) | 119.38 | 119.51 | 7.038 | 7.194 | heaviest `max_root_words = 1,306` |
| `S128` | `Elab.async false` | **117.96** | **116.64** | **4.483** | **3.880** | strictly ≤ 5.5 GiB gate |
| `S163` | `Elab.async false` (full run) | **155.82** | **154.60** | **3.668** | **3.070** | highest `est_rss=5.004`, `maxLive=351` |

---

## 4. Full Hex (`p = 3`) Build Metrics & Empirical `ms/B2` Calibration

### 4.1 Phase Breakdown (187 Lean Files + `plan.tsv`, All `rc = 0`)

| Phase | Files | Total CPU (s) | Total CPU (h) | Max Peak RSS (GiB) |
|---|---:|---:|---:|---:|
| `HexArchTree` | 1 | 37.4 | 0.010 | 3.010 |
| `Roots00..07` | 8 | 232.1 | 0.064 | 1.821 |
| **`S000..S164` (165 shards)** | **165** | **21,890.3** | **6.081** | **5.051** |
| `ArchCheck00..03` | 4 | 457.9 | 0.127 | 1.829 |
| `Asm00..07` | 8 | 1,566.5 | 0.435 | 2.244 |
| `Main` | 1 | 2.6 | 0.001 | 1.634 |
| **Total Hex v2** | **187** | **24,186.8** | **6.719** | **5.051** |

- `TameClassification.lean` (isolated pool): `rc=0`, `wall=5.39s`, `rss=1.757 GiB`.

### 4.2 Peak RSS Distribution Across All 165 Shards (`S000..S164`)

- **Peak RSS (GiB)**: `min = 1.132`, **`p50 = 3.288`**, `p90 = 4.449`, `p95 = 4.504`, `p99 = 4.665`, **`max = 5.051`**
- **Peak Memory Footprint (GiB)**: `min = 0.548`, `p50 = 2.705`, `p95 = 3.903`, **`max = 4.492`**
- **164 / 165 shards** had Peak RSS `≤ 4.667 GiB`; only 1 shard (`S155`) nudged `5.051 GiB` (footprint `4.492 GiB`).
- Top 5 RSS shards:
  1. `S155`: `5.051 GiB` (est `4.720`, fp `4.492`, `166.7s`, `roots=72`, `maxRW=1080`, `maxLive=211`)
  2. `S140`: `4.667 GiB` (est `3.266`, fp `4.068`, `126.5s`, `roots=24`, `maxRW=802`, `maxLive=60`)
  3. `S139`: `4.665 GiB` (est `3.696`, fp `4.066`, `143.1s`, `roots=21`, `maxRW=1040`, `maxLive=43`)
  4. `S150`: `4.611 GiB` (est `3.824`, fp `4.012`, `124.4s`, `roots=26`, `maxRW=1077`, `maxLive=57`)
  5. `S114`: `4.607 GiB` (est `3.715`, fp `4.011`, `144.7s`, `roots=34`, `maxRW=1107`, `maxLive=42`)

### 4.3 Empirical `ms/B2` Calibration & Pent M4 Readiness

Across all 165 shards (`574,833` sharded splits, `53,928` B1, `924,185` B2 [`681,627` `k=1` (73.8%), `230,542` `k=2` (24.9%), `12,016` LP (1.3%)], `34,585` merges, `3,508` finals):
- **OLS fit across 165 shards ($R^2 = 0.8515$)**:
  - `b2SingleFast` (`k=1`): **`8.79 ms/B2`** (vs v1 `22.59 ms/B2` → **2.57× faster**)
  - `b2PairFast` (`k=2`): **`16.79 ms/B2`**
  - `b2FarkasCheckV2` (`LP`, 1.3%): **`32.25 ms/B2`**
  - `merge`: **`34.19 ms`** (vs v1 `90.25 ms` → **2.64× faster**)
  - Implied blended `ms/B2` holding v1 split/B1/merge constants fixed: **`2.94 ms/B2`**
  - Per-shard CPU: `min = 67.5s`, `med = 135.1s`, `mean = 132.7s`, `max = 218.8s`
- **Pent M4 (`p = 2`, 526 shards) projection**:
  - Scaling `20.8 CPU·h` by Hex's actual/predicted ratio (`6.081 / 6.86 = 0.886`) yields **`~18.4 CPU·h`** total shard CPU, with max Peak RSS **`~5.0–5.2 GiB`** (with `set_option Elab.async false` already baked into `gen_isodag_cert_v2.cc`).
  - **Pent M4 optimization tip**: `Asm07` took `1,288s` due to `simp only [List.mem_cons]` + `rcases he with rfl | ...` being quadratic in `extDeps.size()` for top roots (~400+ deps). For Pent M4, replacing that with a 3-line linear `forall_mem_cons` helper (zero engine change needed!) will keep every `AsmXX` file under ~15 seconds.

---

## 5. Verbatim `#print axioms` Evidence

From `logs/audit_final_axioms.log` (run directly via Lean 4.32.2 on the compiled isolated pool):

```text
'Kepler.Graphs.HexIsoCert.same_3_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.HexIsoCert.Main.same_3_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.checkPackedIsoDagV2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.minimalVertexFast2_mem' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.b2SingleFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.b2PairFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.enhPre_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.strongB2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.same_p_tame_of_packed_isodag_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_truncated_seed' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_fake_b1_seed' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_fake_b2_single_seed' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_fake_b2_pair_seed' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_fake_final_seed' depends on axioms: [propext]
'Kepler.Graphs.ProdCert.V2.NegTest.neg_tampered_rootpath' depends on axioms: [propext]
```

And for `Kepler.Graphs.tame_classification`:
- Standard axioms: `propext`, `Classical.choice`, `Quot.sound`
- Remaining `native_decide` axioms: **198 total** (`198` `pent_shard_*` / `pent_r*`, **`0` `hex_*`**, **`0` other**, **`0` `sorryAx`**) — down from `488` (`−290`).

---

## 6. Orchestrator Landing & Legacy Hex Cleanup Checklist

### 6.1 Landing Steps
1. Verify snapshot integrity (`0` symlinks, `SHA256SUMS` check).
2. Apply `patch.diff` to main repo (`git apply --check patch.diff && git apply patch.diff`) — adds tracked `ProdCert/V2/{Checker,Sound,NegTest}.lean`, `codegen/prodcert/{gen_isodag_cert_v2.cc,manifest_hex.sha256}`, updates `.gitignore`, `codegen/REGISTRY.tsv`, and wires `lean/Kepler/Graphs/TameClassification.lean`.
3. Copy gitignored generated sources `src/Kepler/Graphs/HexIsoCert/` → `lean/Kepler/Graphs/HexIsoCert/` (and verify `(cd lean && shasum -a 256 -c ../codegen/prodcert/manifest_hex.sha256)`).
4. Copy prebuilt `.olean`s from `oleans/Kepler/Graphs/{ProdCert/V2,HexIsoCert,TameClassification.olean}` into `lean/.lake/build/lib/lean/Kepler/Graphs/` (or recompile `ProdCert/V2/*`, `TameClassification.lean`, `Kepler.Assembly`, `Kepler.Final` under the 5-slot guardrail; **`TriIsoCert` and `QuadIsoCert` `.olean`s need 0 recompilation**).
5. Run `make check-codegen` and `#print axioms Kepler.the_kepler_conjecture_e2e` to confirm `488 → 198` (`−290` `native_decide` axioms, `0` `sorryAx`).

### 6.2 Post-Acceptance Legacy Hex Cleanup List (NOT Deleted in `patch.diff`)

Once main-repo `#print axioms Kepler.the_kepler_conjecture_e2e` confirms `488 → 198`, the following **388 legacy Hex files** have zero remaining importers and can be cleanly `git rm`'d in a follow-up cleanup commit:
- **290 legacy `native_decide` Hex shard files**:
  - `lean/Kepler/Graphs/CertShards/Hex/*.lean` (66 files)
  - `lean/Kepler/Graphs/CertShards/HexR/*.lean` (219 files)
  - `lean/Kepler/Graphs/CertShards/HexR2/*.lean` (5 files)
- **1 legacy Hex assembly wrapper**:
  - `lean/Kepler/Graphs/CertHex.lean` (1 file)
- **97 legacy Hex top/pre kernel shard files** (only imported by `CertHex.lean` / each other):
  - `lean/Kepler/Graphs/ArchivePreHex*.lean` (25 files)
  - `lean/Kepler/Graphs/TopBoundsHex*.lean` (15 files)
  - `lean/Kepler/Graphs/TopReplayHex*.lean` (56 files)
  - `lean/Kepler/Graphs/CertData/HexTop.lean` (1 file)
- (Optional note: `lean/scripts/{e2e_reach_map,orphan_histogram,export_e2e_tree}.lean` contain string heuristics referencing `"CertHex"`, which are harmless string filters.)
