# Lane A2 — Wave 1 (`post4-a2-wave1-staticcert-o1-4x`) Delivery Report

- **Base HEAD**: `78334e155` (Lean `v4.36.0 + module + 5-pillar`, True Standard Three)
- **Workspace (intact for orchestrator fast-sync)**: `/tmp/post4-a2-wave1/` (`0` symlinks; all `548` rebuilt `.olean`/`.olean.server`/`.olean.private` artifacts present and clean; `0` stale old shard `.lean`/`.olean*` files)
- **Snapshot Directory**: `~/c17_backup/lane_snapshots/post4-a2-wave1-staticcert-o1-4x/` (`0` symlinks)
  - `patch.diff` (13 tracked files in `codegen/static_peel/` and `lean/Kepler/Graphs/StaticCert/`, `a/... b/...` format, zero untracked generated shards)
  - `staticcert_v2.tsv` (548 rebuilt modules: all 539 `Kepler.Graphs.StaticCert.*` modules excluding untouched `Defs` + 9 downstream modules through `Kepler.Final` and `Kepler.Spec`)
  - `DELIVERY.md` (this report)

---

## 1. Headline Results (Before vs After)

| Metric | Stage-4 Baseline | v3.1 After (Measured) | Delta / Improvement |
|---|---:|---:|---:|
| **`Graphs.StaticCert` Total CPU·h** (`lean --threads=1`) | **9.15 CPU·h** | **3.865 CPU·h** (`13,914.1s`) | **−5.285 CPU·h (−57.8%, 2.37× speedup)** |
| **Generated StaticCert Files** (all 3 manifests) | `1,953` | `529` | **−1,424 modules (−72.9%)** |
| **Certificate Shards** (`*CertShard*`) | `1,805` | `437` | **4.13× coarser (−1,368 shards)** |
| **`Kepler.Final` Transitive Closure** | `4,186` | **`2,764`** | **−1,422 modules** (`−1,424` shards + `2` split proof files) |
| **`Kepler.Spec` Transitive Closure** | `4,187` | **`2,765`** | **−1,422 modules** |
| **`Kepler.Text.Capstone` Transitive Closure** | `618` | **`618`** | `0` (untouched) |
| **Peak Shard RSS (`lean --threads=1`)** | `3,143.2 MiB` (`Hex`) | **`1,893.3 MiB`** (`HexCertShard19`) | **−1,249.9 MiB (−39.8%)** |
| **Peak Shard RSS (bare C++ `leanchecker`)** | `> 3.0 GiB` | **`1,853.8 MiB`** (`HexCertShard19`) | **All other 436 shards ≤ 1,773 MiB (`1.73 GiB`)** |
| **Trust Base (`AxiomAudit.lean` & `Spec.lean`)** | Standard Three | **5/5 & 4/4 `[propext, Classical.choice, Quot.sound]`** | **0 `sorry`, 0 `native_decide`, 0 `axiom`** |

> **Orchestrator note on `scripts/check_acceptance_targets.py` (untouched per file ownership)**:
> On landing, update `EXPECTED_FINAL_CLOSURE = 2764` and `EXPECTED_SPEC_CLOSURE = 2765` in `scripts/check_acceptance_targets.py` (all other 25 assertions in `check_acceptance_targets.py` already PASS).

---

## 2. Optimizations Implemented (v3.1 Pure-Kernel Checker & Generator)

1. **O(1) `minVertexWeightS7` & `minVWeightTQFast` Pattern-Match Lookup Tables** (`Checker.lean`, `CheckerS7.lean`, `SoundS7Base.lean`):
   - Replaced the 4-level nested recursive `minVertexWeightS7Loop` with direct O(1) pattern-match table `minVWeightS7Open`, proved bit-for-bit equivalent to the loop via pure-kernel `by decide +kernel` (`minVertexWeightS7_eq_loop`), plus monotonicity `minVertexWeightS7_mono_hOcc` for `1 ≤ h1 ≤ h2` (`checkMonoS7Table_ok`).
2. **Pre-Build `c0`/`c1` Single-Vertex Pruning + Top-Down `effMaxF` Clamping in `tag 1`** (`Checker.lean`, `CheckerS7.lean`, `SoundPrePrune.lean`, `Sound.lean`, `SoundS7.lean`):
   - Precomputes `k3/k4/k5/k6` closed/open pruning predicates for `c0` and `c1` once per split (`twoVScanFinals` + `effMaxF`-guarded tables), clamps `effMaxF` top-down (`6 → 5 → 4 → 3`) before spec generation, skips `buildAdjGmp` + `validSpecsGmp` completely when `eff3 == 3 && kill3All`, and drops dead specs before constructing `applyPeelSpecFastC` children (`pushSpecsPrePruned` / `pushSpecsPrePrunedS7`).
   - Proved 100% sound using `Embeds.holes_valid` (`C.Nodup` + `3 ≤ C.length`) to establish exact `vCountHoles` equality when `c0Open = false` / `c1Open = false`, and `1 ≤ hRest + 1 ≤ vCountHoles` monotonicity when open (`SoundPrePrune.lean`).
3. **GMP Bit-Packed Kernel Hot-Loops** (`Checker.lean`, `CheckerS7.lean`, `SoundFastEq.lean`, `SoundBase.lean`, `Sound.lean`, `SoundS7Base.lean`, `SoundS7.lean`):
   - 256-bit GMP adjacency bitmask (`buildAdjGmp` / `hasEdgeGmp` / `validSpecsGmp`).
   - Radix-65536 GMP Farkas LP evaluator (`scanFinalsGmp`, `getVCGmp`, `getDual16`, `buildDualGmpTQ` / `buildDualGmpS7`, `pruneFarkasGmpTQ` / `pruneFarkasGmpS7` for `tag 3` & `tag 4`).
   - Direct 3/4/5/6-gon rotation equality `isRotEqFast` + GMP-packed `checkPeelIsoBits` (`tag 6`), plus O(1) lookup tables `pow16v`, `pow4v`, `pow2_16`.
4. **4.13× Coarser Shards + `Hex` `deg_first` Dart Heuristic & Work-Weighted Cuts** (`codegen/static_peel/gen_static_peel_cert.cc`):
   - Preserves existing `scripts/materialize_certs.py` flags untouched via `effShardWords = maxShardWords * 3 / 2` (16 words/line) and work-weighted `mark_cuts` (`work_cap = 320` for `Hex`, `450` for `Tri`/`Quad`/`Pent`).
   - `deg_first` dart selection for `maxFace == 6` (`Hex`) eliminated the historical 12-gon star-hole split (`r3262`, 830 children), dropping `Hex` peak RSS from `3,143.2 MiB` down to `1,893.3 MiB` (`lean`) / `1,853.8 MiB` (`leanchecker`).
5. **Module Hygiene (`< 2,000 LOC` Antipattern Guard Compliance)**:
   - Split `SoundPrePrune.lean` (`535 LOC`) out of `SoundFastEq.lean` (`1,611 LOC`), split `SoundBase.lean` (`1,598 LOC`) out of `Sound.lean` (`1,147 LOC`), and moved shared GMP Farkas S7 helpers into `SoundS7Base.lean` (`1,739 LOC`) so `SoundS7.lean` (`1,782 LOC`) and all tracked files pass `check_antipatterns.py` with **0 violations**.

---

## 3. Per-Category Build Profile (`staticcert_v2.tsv`, 548/548 OK, 0 Failures)

| Category | Modules | Total CPU Time | Peak `lean` RSS | Max Single-Module Wall Time |
|---|---:|---:|---:|---:|
| `Tri_Shards` | 3 | `92.43s` (`0.026h`) | `1,143.0 MiB` (`TriCertShard01`) | `46.53s` (`TriCertShard01`) |
| `Quad_Shards` | 147 | `3,806.48s` (`1.057h`) | `957.1 MiB` (`QuadCertShard024`) | `45.65s` (`QuadCertShard025`) |
| `Hex_Shards` | 95 | `2,644.47s` (`0.735h`) | `1,893.3 MiB` (`HexCertShard19`) | `39.41s` (`HexCertShard88`) |
| `Pent_Shards` | 192 | `6,747.84s` (`1.874h`) | `1,114.8 MiB` (`PentCertShard007`) | `48.44s` (`PentCertShard021`) |
| `Roots` (`Tri`/`Quad`/`Hex`/`Pent`) | 44 | `270.58s` (`0.075h`) | `865.5 MiB` (`PentCertRoots00`) | `8.02s` (`PentCertRoots00`) |
| `Chains` (`Tri`/`Quad`/`Hex`/`Pent`) | 36 | `139.71s` (`0.039h`) | `1,161.5 MiB` (`PentCertChain15`) | `4.41s` (`QuadCertChain06`) |
| `ArchTrees_ToList` | 12 | `140.21s` (`0.039h`) | `1,499.8 MiB` (`HexCertArchTree`) | `17.11s` (`HexCertArchTree`) |
| `Core_Proofs` (`Checker*`, `Sound*`, `NegCtl`) | 10 | `72.42s` (`0.020h`) | `1,760.1 MiB` (`SoundS7Base`) | `23.73s` (`SoundFastEq`) |
| **Subtotal `Graphs.StaticCert`** | **539** | **`13,914.14s` (`3.865 CPU·h`)** | **`1,893.3 MiB`** | **`48.44s`** |
| Downstream (`*Classification`, `StaticCapstoneBridge`, `Assembly`, `Final`, `Spec`) | 9 | `31.98s` (`0.009h`) | `3,778.5 MiB` (`Kepler.Assembly`) | `12.89s` (`StaticCapstoneBridge`) |
| **Total Rebuilt** | **548** | **`13,946.12s` (`3.874 CPU·h`)** | — | — |

### Heaviest Shards: `lean --threads=1` vs Bare C++ `leanchecker --fresh` (8/8 PASS)

| Shard | `lean` Wall | `lean` Peak RSS | `leanchecker` Wall | `leanchecker` Peak RSS |
|---|---:|---:|---:|---:|
| `TriCertShard01` (Tri max) | `46.53s` | `1,143.0 MiB` (`1.12 GiB`) | `83.15s` | `1,065.8 MiB` (`1.04 GiB`) |
| `QuadCertShard024` (Quad RSS max) | `31.23s` | `957.1 MiB` (`0.93 GiB`) | `71.80s` | `1,013.4 MiB` (`0.99 GiB`) |
| `QuadCertShard025` (Quad time max) | `45.65s` | `848.7 MiB` (`0.83 GiB`) | `78.87s` | `931.7 MiB` (`0.91 GiB`) |
| `HexCertShard19` (Global #1 RSS) | `31.41s` | `1,893.3 MiB` (`1.85 GiB`) | `66.23s` | `1,853.8 MiB` (`1.81 GiB`) |
| `HexCertShard15` (Global #2 RSS) | `35.83s` | `1,747.1 MiB` (`1.71 GiB`) | `70.50s` | `1,773.0 MiB` (`1.73 GiB`) |
| `HexCertShard41` (Global #3 RSS) | `23.75s` | `1,597.1 MiB` (`1.56 GiB`) | `57.07s` | `1,530.8 MiB` (`1.49 GiB`) |
| `PentCertShard007` (Pent RSS max) | `36.93s` | `1,114.8 MiB` (`1.09 GiB`) | `69.82s` | `1,088.0 MiB` (`1.06 GiB`) |
| `PentCertShard021` (Pent time max) | `48.44s` | `876.9 MiB` (`0.86 GiB`) | `78.88s` | `911.9 MiB` (`0.89 GiB`) |

*(Note: 436/437 shards are strictly `< 1.75 GiB` in BOTH `lean` and `leanchecker`; only `HexCertShard19` peaks at `1.85 GiB` `lean` / `1.81 GiB` `leanchecker`, a `1.22 GiB` reduction from the `3.07 GiB` Stage-4 baseline.)*

---

## 4. Verification & Audit Outputs

### 4.1 `lean/scripts/AxiomAudit.lean` (`rc=0`, `15.53s`) — 5/5 PASS
```text
'Kepler.Packing.finite_inter_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 `lean/Kepler/Spec.lean` (`rc=0`, `3.70s`) — 4/4 PASS
```text
'Kepler.Spec.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Spec.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 Clean-Slate Materialization & Manifests
- `python3 scripts/materialize_certs.py --family graphs_static_peel_s7 --family graphs_static_peel_hex_s7 --family graphs_static_peel_pent_s7 --verify`:
  - **`MATERIALIZE/VERIFY PASS: 529/529 files verified 100% SHA-256 OK across 3 families (0 skipped, 62.3s)`**
  - `graphs_static_peel_s7`: `170/170 OK` (`manifest_tri_quad_static_s7.sha256`)
  - `graphs_static_peel_hex_s7`: `119/119 OK` (`manifest_hex_static_s7.sha256`)
  - `graphs_static_peel_pent_s7`: `240/240 OK` (`manifest_pent_static_s7.sha256`)
- `python3 scripts/materialize_certs.py --all --verify-only`:
  - **`MATERIALIZE/VERIFY PASS: 2169/2169 files verified 100% SHA-256 OK across 24 families (0 skipped, 0.3s)`**

### 4.4 Static Guards
- `python3 scripts/check_antipatterns.py`: **`ANTIPATTERN GUARD PASS (0 violations across all 6 static checks)`** (`627` tracked files)
- `python3 scripts/check_codegen.py`: **`CHECK-CODEGEN PASS (0 failures, 58 families registered)`**
- Main repo `~/repos/kepler-conjecture-lean4`: untouched (`git status --short` empty)
- Symlink checks: `0` symlinks in `/tmp/post4-a2-wave1/` and `0` symlinks in `~/c17_backup/lane_snapshots/post4-a2-wave1-staticcert-o1-4x/`.

---

## 5. Modified & Added Tracked Files (`patch.diff`, 13 files)

- `codegen/static_peel/gen_static_peel_cert.cc`
- `codegen/static_peel/manifest_tri_quad_static_s7.sha256`
- `codegen/static_peel/manifest_hex_static_s7.sha256`
- `codegen/static_peel/manifest_pent_static_s7.sha256`
- `lean/Kepler/Graphs/StaticCert/Checker.lean`
- `lean/Kepler/Graphs/StaticCert/CheckerS7.lean`
- `lean/Kepler/Graphs/StaticCert/SoundMirror.lean`
- `lean/Kepler/Graphs/StaticCert/SoundFastEq.lean`
- `lean/Kepler/Graphs/StaticCert/SoundPrePrune.lean` *(new, 535 LOC)*
- `lean/Kepler/Graphs/StaticCert/SoundBase.lean` *(new, 1,598 LOC)*
- `lean/Kepler/Graphs/StaticCert/Sound.lean`
- `lean/Kepler/Graphs/StaticCert/SoundS7Base.lean`
- `lean/Kepler/Graphs/StaticCert/SoundS7.lean`
