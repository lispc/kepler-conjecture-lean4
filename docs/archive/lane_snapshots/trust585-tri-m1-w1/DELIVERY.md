# Delivery Report — Milestone 1 Stage 1B (`trust585-tri-prod-w1`)

**Status**: **COMPLETE — 100% PURE-KERNEL TRI (`p = 0`) PROOF, `tame_classification` AXIOMS REDUCED 585 → 580 (−5 `tri_shard_0..4`, +0 NEW, 0 `sorryAx`)**

- **Base HEAD**: `0d32d668d29d7d5e20c59af33256e02bfe03be65`
- **Lean toolchain**: `leanprover/lean4:v4.32.2`
- **Workspace**: `/tmp/trust585-tri-m1-w1/` (isolated copy-style olean pool; `find /tmp/trust585-tri-m1-w1/olean -type l | wc -l` = `0`)
- **Main repo cleanliness**: `git status --short` = **EMPTY** (ZERO edits to tracked files; `.lake` untouched)
- **Patch verification**: `git apply --check /tmp/trust585-tri-m1-w1/patch.diff` = **RC 0** (45 files: 44 new + 1 modified `TameClassification.lean`, statement 100% byte-identical)
- **Compiler diagnostics**: **0 errors, 0 warnings** across all 45 build/audit logs

---

## 1. Full Tri (`p = 0`) Certificate Metrics (`emit_tri.cc`)

Emitted and double-verified in Pass 2 by `/tmp/trust585-tri-m1-w1/emit_tri.cc` in **0.75 s** wall time, matching `Kepler.Graphs.KernCertChecker` (`next_tame_v2b 0`, `pruneB1`, `greedyB2Duals 0`, `b2FarkasCheck 0`, `checkIsoWitness`) bit-for-bit:

| Metric | Value |
|---|---:|
| Total certificate steps | 72,999 |
| `.split` steps | 23,855 |
| `.prunedB1` steps | 6,335 |
| `.prunedB2Greedy` steps (0-payload `D = 1`) | 29,743 (70.2% of B2 prunes) |
| `.prunedB2` steps (explicit integer Farkas dual) | 12,643 (`maxD = 8`, `avgNz = 4.19`) |
| `.final` steps (explicit iso witnesses) | 423 |
| Archive hit histogram (`Tri[0..8]`) | `Tri[0]=66, Tri[1]=72, Tri[2]=33, Tri[3]=36, Tri[4]=0, Tri[5]=72, Tri[6]=72, Tri[7]=66, Tri[8]=6` |
| Max DFS stack depth | 94 |
| Shards / sub-chunks | 40 shards (`M00..M39`, 504–650 splits, 6–8 sub-chunks each) |
| Inter-module boundary stacks (`Stacks.lean`) | 39 stacks, 996 graphs total (avg 25.5 graphs/boundary) |
| Total generated Lean source (`TriCert/`) | 16 MiB (`Stacks.lean` 1.2 MiB, `Main.lean` 4.2 KiB, 40 shards) |

Note: `Tri[4]` (non-tame entry in `TriData`) is pruned directly by B2 Farkas duals (`Tri[4]=0` finals).

---

## 2. Build & Resource Metrics

Compiled strictly serially (`<= 1` Lean process at a time, `nice -n 19`, slot-guarded via `/tmp/lean_slot2.d` / `3.d`, `kern.memorystatus_vm_pressure_level < 2` before every module). Full per-module log in `/tmp/trust585-tri-m1-w1/tri_build.tsv`.

| Component | Modules | Wall Time | CPU User Time | Peak RSS | Peak Footprint | Olean Size |
|---|---:|---:|---:|---:|---:|---:|
| `KernCertChecker` (Stage 1A) | 1 | 1.18 s | — | 0.84 GiB | — | 3.35 MiB |
| `KernCertSound` (Stage 1A) | 1 | 3.57 s | — | 1.91 GiB | — | 4.66 MiB |
| `TriCert.Stacks` | 1 | 30.01 s | 39.63 s | 2.12 GiB | 1.53 GiB | 16.05 MiB |
| `TriCert.M00..M39` | 40 | 4,228.79 s (70.48 min) | 7,586.62 s (126.44 min) | **7.97 GiB** (`M03`) | **7.39 GiB** (`M03`) | 326.82 MiB |
| `TriCert.Main` | 1 | 1.30 s | 0.72 s | 1.49 GiB | 0.25 GiB | 0.01 MiB |
| `TameClassification` (updated) | 1 | 1.36 s | 0.76 s | 1.62 GiB | 0.32 GiB | 0.11 MiB |
| **Total `TriCert/*`** | **42** | **4,260.10 s (71.00 min)** | **7,626.97 s (127.12 min)** | **7.97 GiB** | **7.39 GiB** | **342.88 MiB** |
| **Total New Modules (`Checker`+`Sound`+`TriCert`)** | **44** | **4,264.85 s (71.08 min)** | — | **7.97 GiB** | **7.39 GiB** | **350.89 MiB** |

Per-shard statistics across `M00..M39`:
- Wall time: min `70.05 s` (`M30`), avg `105.72 s`, max `155.92 s` (`M03`)
- Olean size: min `4.72 MiB` (`M39`), avg `8.17 MiB`, max `11.32 MiB` (`M10`)
- Swaps across all 42 builds: **0**

Existential chunk packaging (`theorem chunk : ∃ cs, runCertChunk next_tame_v2b 0 TriData cs stack_i = some stack_{i+1}` with `private def s_j`, `private def mid_j`, `private theorem h_j`) kept `Main.lean` at **1.30 s** compile time and **0.01 MiB** `.olean`.

---

## 3. Verbatim `#print axioms` Audit (`585 → 580`)

Audit probe: `/tmp/trust585-tri-m1-w1/AuditTameClassification.lean`
Full verbatim log: `/tmp/trust585-tri-m1-w1/logs/audit_tame_classification.log`
Note: `CertTri.olean` was removed from `/tmp/trust585-tri-m1-w1/olean/Kepler/Graphs/` prior to compiling `TameClassification.lean` and running the audit.

### 3.1 `Kepler.Graphs.TriCert.same_0_tame` (Verbatim)
```text
'Kepler.Graphs.TriCert.same_0_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- Standard three only: **YES**
- `Lean.ofReduceBool` / `native_decide`: **0**
- `sorryAx`: **0**

### 3.2 `Kepler.Graphs.tame_classification` Diff vs `docs/trust-base.tsv` (585 Baseline)
```text
same_0_tame axioms (3): ['propext', 'Classical.choice', 'Quot.sound']
baseline trust-base.tsv native axioms: 585
tame_classification total axioms: 583 (std3=3, non-std=580)
sorryAx present: False
Lean.ofReduceBool present: False
ADDED (0): []
REMOVED (5):
  - Kepler.Graphs.tri_shard_0._native.native_decide.ax_1_1
  - Kepler.Graphs.tri_shard_1._native.native_decide.ax_1_1
  - Kepler.Graphs.tri_shard_2._native.native_decide.ax_1_1
  - Kepler.Graphs.tri_shard_3._native.native_decide.ax_1_1
  - Kepler.Graphs.tri_shard_4._native.native_decide.ax_1_1
VERIFICATION PASSED: EXACT 585 -> 580 (-5 tri_shard_0..4, +0 new, 0 sorryAx)!
```

---

## 4. Deliverables & Verification Artifacts

- **Patch**: `/tmp/trust585-tri-m1-w1/patch.diff` (16,459,278 bytes; `a/lean/...` / `b/lean/...` headers; `git apply --check` PASS, 45 files:
  - `lean/Kepler/Graphs/KernCertChecker.lean` (new)
  - `lean/Kepler/Graphs/KernCertSound.lean` (new)
  - `lean/Kepler/Graphs/TriCert/{Stacks,M00..M39,Main}.lean` (new, 42 files)
  - `lean/Kepler/Graphs/TameClassification.lean` (modified, statement byte-identical))
- **Compiled oleans** (ready for direct copy-back if orchestrator lands the patch):
  - `/tmp/trust585-tri-m1-w1/olean/Kepler/Graphs/KernCertChecker.olean`
  - `/tmp/trust585-tri-m1-w1/olean/Kepler/Graphs/KernCertSound.olean`
  - `/tmp/trust585-tri-m1-w1/olean/Kepler/Graphs/TriCert/{Stacks,M00..M39,Main}.olean`
  - `/tmp/trust585-tri-m1-w1/olean/Kepler/Graphs/TameClassification.olean`
- **Build telemetry**: `/tmp/trust585-tri-m1-w1/tri_build.tsv`
- **Emitter source & logs**: `/tmp/trust585-tri-m1-w1/emit_tri.cc`, `/tmp/trust585-tri-m1-w1/logs/emit_tri.log`, `/tmp/trust585-tri-m1-w1/logs/compile_*.log`, `/tmp/trust585-tri-m1-w1/logs/audit_tame_classification.log`
