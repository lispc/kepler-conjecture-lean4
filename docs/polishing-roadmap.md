# Kepler Conjecture in Lean 4 — Post-Standard-Three Polishing & Long-Term Stewardship Roadmap

> **Status**: Updated & aligned with user decisions on **2026-12-11** (reflecting the 7-lane parallel sprint that pulls Phase 2 Tier 1 Diet, `FlatCore (flat56)`, `Pilot 1`, `Pilot 2 S7`, and unified `DenseCore` hLP directly into the `v1.0-std3` window).
> **Evidence Base**: Read-only codebase audit + ecosystem literature survey in `~/c17_backup/lane_snapshots/post-std3-roadmap-scout-w1/REPORT.md`, plus live benchmarks from `lp-flatcore-kit-w1`, `pilot2-s7-tametight-bridge-w1`, `mixed16-v2-speedup-scout-w1`, `kepler2-pilot1-ox-quad-w1`, and `tier1-diet-prep-w1`.
> **Guiding Principle**: Proving Kepler once on the author's machine is only Milestone 1. To meet top academic and Lean community standards, this repository must be **cleanly reproducible from a fresh `git clone` by third parties on commodity hardware**, **independently auditable**, **fast & compact to rebuild (`~30–38 CPU·h`)**, and **sustainable to maintain long-term**.
> **Public Submission Readiness**: Platform-by-platform audit and checklist for SAIR Mathathon P15, `leanprover/lean-eval`, `Prove2Me`, `Left to Solve`, and `Sphere-Packing-Lean` live in [`docs/submission-readiness.md`](submission-readiness.md).

---

## 1. User-Confirmed Strategic Decisions (2026-12-11)

| Topic | Decision |
|---|---|
| **Execution Sequence (Confirmed 2026-12-11 14:58)** | **Stage 1** (7-lane landing + 3 unified backports + optional S7 LP dead/rare-cut pruning → `~27–35 CPU·h`) → **Stage 2** (freeze & tag **`v1.0-std3`**) → **Stage 3** (Kepler 2.0 R&D: **Route B2 `StaticPeel`** `155k`-LOC bypass [in flight!] + `Rest/T11` masters [in flight!]; Rational SOS closed `NO-GO`) → **Stage 4** (upgrade **Lean 4.37+** + `module` + `lake shake` + **Text Part 1** structural refactoring & Part 2 small-module pilot) → **Stage 5** (triple-kernel audit + **`v2.0`** community release). |
| **P0 `codegen/` Self-Containment** | **FIXED / ENFORCED** — zero hardcoded local paths (`/Users/`, `c17_backup`, `/tmp/`, checked by `scripts/check_codegen.py`), compact seeds stored directly in git (`≤ 100 MB` budget), 1-command `scripts/materialize_certs.py --verify` + bounded-RAM `scripts/verify.py`. |
| **Legacy `.olean` Diet & Unified Engines** | **Executed upfront** — Tier 1 Core Diet (77 whales + `Interval/Cases` + `W6 wt1 1,056×`), `Pilot 1` (`230 → 4` Ox masters), `DenseCore` unified `S7` hLP (`31.2 → ~1.1 CPU·h`), `FlatCore (flat56)` on LP & Rest, plus the 3 Stage-1 backports before tagging `v1.0-std3`. |
| **4 Single-File RAM Bombs** | **Pragmatic**: fix easy high-ROI ones in Stage 1 (`Nli.lean` 6-file split `14.4 → ≤4 GB`, `ArchiveData/Pent.lean` 16-chunk `noncomputable` `20.6 → ≤2 GB`); document/label hard ones (`Text/PackingAuto21` `16.5 GB`, `Text/LocalAuto35` `10.0 GB`) in `docs/AUDIT.md` (optionally split in Stage 4 Text Part 1). |
| **Toolchain & Entry-Point Consistency** | **MUST FIX in Stage 2** (`lakefile.toml` aligned to `v4.32.2`, committed `lake-manifest.json`, `Statement.lean:126` stale `sorry` removed, unconditional 3-in-1 exports for Flyspeck + `SAIR/Sphere-Packing-Lean` + `lean-eval`). |
| **Text Refactoring Depth (Stage 4)** | **Part 1 first** (structural T3 `Defs`/`Proofs` split + HOL-chapter reorganization + `module` + `lake shake`), then **pilot Part 2** (deeper Mathlib-idiomatic rewrite on 2–3 sample modules) before deciding whether to scale Part 2. |
| **Public Release Cadence** | **Two-stage release**: **`v1.0-std3`** immediately after Stage 2 (locks priority with an already-slimmed `~30–38 CPU·h` reproducible snapshot), followed by **`v2.0`** after Stages 3–5 (Lean 4.37+, modernized Text, triple-kernel verified). |
| **Top-Level 5-Pillar Layout (Confirmed 2026-12-14)** | **Delete-first, move-at-Stage-4** (zero extra rebuild cost during Lean 4.37+ rebuild): new modules in `B1`/`B2`/`B4a`/`B6a` land directly in final target homes; after `B1`+`B2/R1` delete legacy dirs, Stage 4 consolidates into **4 entry files** (`Statement`, `DensityBridge`, `Assembly`, `Final`) + **5 pillars**: `Kepler/Geom/`, `Kepler/Text/` (`Hypermap/`, `Fan/`, `Trig/`, `Packing/`, `Local/` — 0 LP/NLI/JCAJYDU), `Kepler/Graphs/` (`StaticPeel/` + `StaticCert/`), `Kepler/LP/` (`DenseCore/` + `StaticBridge/`), and `Kepler/Nli/` (`Spec.lean`, `Engines/`, `Masters/`, `Certs/`, `Assembly/`). |
| **Deferred Decisions** (revisit at Stage 5) | Triple-kernel verification details (`nanoda` + `lean4lean`), `LICENSE` choice, `leanblueprint` granularity, and paper publication strategy. |

---

## 2. Quantitative Trajectory Across the 5 Stages

| Metric | Old `v1.0` Projection *(pre-sprint)* | After Current 7 Lanes | **Stage 1–2 (`v1.0-std3`)** | **Stage 4 (Lean 4.37+ & Arch)** | **Stage 5 (`v2.0` Release)** |
|---|---:|---:|---:|---:|---:|
| **Axioms / Kernels** | Std3 (1 kernel) | **Std3** (0 `sorryAx`, 0 `native_decide`) | **Std3** + `leanchecker` + `SafeVerify` | **Std3 on Lean 4.37+** *(post-v4.34 hardened)* | **3 Independent Kernels** (`leanchecker` C++, `nanoda` Rust, `lean4lean`) |
| **Fresh-Clone Reproducible?** | No | Partial *(new manifests pending registration)* | **YES (`materialize_certs` + `verify.py`)** | YES (`lake` + `verify.py` + CI cache) | YES (+ Docker + Zenodo DOI) |
| **Tracked LOC (`lean/Kepler`)** | ~3.85M | ~1.4–1.6M | **~1.1–1.3M (−68%)** | **~1.0–1.2M** | ~1.0–1.2M |
| **`Kepler.Final` `.olean`** | ~15.0 GiB | ~3.0–3.5 GiB | **~2.5–3.0 GiB (−82%)** | **~1.8–2.5 GiB** (`module`) | ~1.8–2.5 GiB (+ Release cache) |
| **Cold-Build CPU·h** *(excl. Mathlib)* | ~188–230 h | ~55–65 h | **~30–38 h (`~6×` faster!)** *(3–5 h on 8–12 cores)* | **~25–35 h** *(or `< 22 h` if SOS/PB hits)* | ~25–35 h |
| **Peak Single-Proc RAM** | 20.6–24.5 GB | ≤ 5–6 GB *(easy bombs fixed)* | **≤ 5–6 GB** *(2 Text files labeled)* | **≤ 4–5 GB** *(16 GB laptop clean)* | ≤ 4–5 GB |

---

## 3. Five-Stage Execution Plan (Post-7-Lanes)

### Current 7-Lane Wave Completing Right Now (Pre-Stage 1)
1. `pent-m4-s7-80shards-close-w1` — **LANDED (`1e132ea1b` + `f25cc98d0`)**: `PentIsoCertS7` 80 shards (`4.24 CPU·h`), **`native_decide 198 → 0`** verified on `the_kepler_conjecture_e2e`!
2. `lp-flat56-all85-close-w1` *(in flight)* — `flat56` closes all 85 `nliLpIneqs` (reusing 153 compiled W1/W2 shards for speed).
3. `hlp-densecore-unified-w1` *(in flight)* — unified zero-Mathlib `DenseCore` engine + full `S7` hLP switch (`M3 S7` + `M2.5 S7` + `Mixed16` Track 2A `1,786` leaves = `~1.0–1.4 CPU·h` / `~35–45 MB`).
4. `rest-flat56-all36-close-w1` *(in flight)* — `RestCompact/Flat56` bridge closing all 36/36 open `Rest + Tsk` debts (`~2.5–4.0 CPU·h`).
5. `tier1-diet-exec-w1` — **LANDED pure-additive (`7befbb4d9`)**: 53/53 Wave D2–D4 whales + all `Interval/Cases` (`3.04 GiB → 72.4 MiB = 43.0×`, eliminates Lean 4.33+ `#13956` blocker).
6. `tier1-diet-w64b5b-exec-w1` — **LANDED pure-additive (`042cab8a3`)**: `W6` (`wt1` `2,028×` shards, `wt0`, `Qitnpea`) + `W4b` + `W5b` (15/15 Std3, `3.37 GiB → 84.2 MiB = 41.0×`).
7. `pilot1-ox-4masters-close-w1` — **LANDED pure-additive (`58ca2d406`)**: replaces all 230 `OXLZLEZ` debts (`2.62 GiB`) with 4 Master Parametric Theorems (`55.8 MiB = 48.1×`, 246/246 Std3).

---

### Stage 1 — 7-Lane Landing, Legacy Purge & Three Unified Backports (`~1 day`, `55–65 h → ~30–38 CPU·h`)
1. **Land All 7 Lanes & Delete Obsolete Legacy Assets**:
   - Verify every landed theorem & `Kepler.the_kepler_conjecture_e2e` with orchestrator `#print axioms` = **`[propext, Classical.choice, Quot.sound]`** (0 `sorryAx`, 0 `native_decide`).
   - `git rm` all verified 0-importer legacy files: `CertPent` (198 files), `Interval/Cases` + `CertTM` (762 files), legacy `Ox` forest (964 files), `T11Pilot` + `T11Pilot755` (`2_2_2`), `W6` old `wt1`/`wt0`/`Qitnpea`, legacy `M3All19237` + `M25All462` + `LP/M05` + `U2Asm` (44,537 files / `8.75 GiB`), and `lean/legacy/`. Purge ~39.2 GiB of stale local `.json`/`.c` IR artifacts.
   - Apply the two ready low-effort RAM-bomb fixes: `Nli.lean` 6-file split (`14.4 → ≤ 4 GB`) and `Graphs/ArchiveData/Pent.lean` 16-chunk `noncomputable` refactor (`20.6 → ≤ 2 GB`).
2. **Three High-ROI Mechanical Backports (Zero R&D Risk — Using Engines Already Built)**:
   - **Backport 1 — Unified `FlatCore (flat56)` LP Re-Emit (`−10 CPU·h`)**: Re-emit and recompile the reused W1 (95 shards), W2 (58 shards), and earlier W0 `CoreL2Plus` LP shards under `flat56`, retiring redundant `CoreL2Plus` paths.
   - **Backport 2 — `TameTight S7` Backport to `Tri` / `Quad` / `Hex` Graph Enumeration (`−7.5 CPU·h`)**: Run `codegen/prodcert/gen_isodag_v2_s7.cc` on `Tri`, `Quad`, and `Hex` (`Hex` `6.72 → 1.76 CPU·h`, `Quad` `~3.3 → ~0.9 CPU·h`), unifying all 4 graph families under `S7` and retiring old non-`S7` `QuadIsoCert`/`HexIsoCert`.
   - **Backport 3 — Residual Earlier `Rest` & Legacy NLI Sweep (`−2–4 CPU·h`)**: Audit and migrate any remaining *earlier already-closed* `Rest` / residual NLI modules still using legacy `CoreL2Plus` (`2^96` `PJet 6`) or pre-Tier-1 `TaylorSecond`/`TaylorCert` engines onto `flat56` / `BernPoly` / `Has140`, retiring dead legacy engines completely.
   - **Stage 1 Exit Target**: Cold-build time **`~30–38 CPU·h`**, `.olean` **`~2.5–3.0 GiB`**, zero obsolete legacy engines before tagging `v1.0-std3` or touching Lean 4.37+.

---

### Stage 2 — Credibility Freeze & Reproducible `v1.0-std3` Release (`~0.5 day`)
1. **Toolchain & Unconditional 3-in-1 Entry Point**:
   - Apply `patch_phase1_toolchain_entry.diff` (from `codegen-self-contain-w1`): align `lean/lakefile.toml` with `lean/lean-toolchain` (`v4.32.2`), commit `lean/lake-manifest.json`, wire `Kepler.Final` cleanly, delete the stale `:= by sorry` at `Statement.lean:126`, and export **unconditional** theorems for all 3 standard formulations: Flyspeck (`the_kepler_conjecture_e2e`), `SAIR/Sphere-Packing-Lean`, and `lean-eval`.
2. **Full Clean-Clone Materialization & Bounded-RAM Verification**:
   - Register all newly landed Stage-1 manifest families (`PentIsoCertS7` / `S7` graph certs, `LpCompact` `flat56`, `RestCompact` `flat56`, `DenseCore` `S7` hLP, `Tier1Diet`, `Pilot1` Ox masters) in `scripts/materialize_certs.py` with all compact seeds tracked in git (`≤ 100 MB` budget).
   - Run an end-to-end clean-clone verification test (`materialize_certs.py --verify` + `scripts/verify.py` DAG check + `check_codegen.py` 0 local paths).
3. **Independent Statement/Axiom Audit & Milestone Tag `v1.0-std3`**:
   - Run `leanchecker` + `SafeVerify` against a minimal ~40-line standalone `Spec.lean`.
   - Publish a crisp, English-first `README.md` + 5-page referee guide `docs/AUDIT.md` (documenting trust base, exact cold-build timing `~30–38 CPU·h`, hardware requirements including labeled `PackingAuto21` / `LocalAuto35`, and 1-command reproduction steps) and sync `docs/priority-queue.md`.
   - Tag **`v1.0-std3`** on `main`!

---

### Stage 3 — Optional `Kepler 2.0` Research Pilots *(Post-`v1.0-std3`, Strictly Time-Boxed & ROI-Gated)*
> **Reality Check (Tier C — Open Math, Not Targeted)**: Global 2-point Cohn–Elkies LP (`~0.77978`, Rupert Li 2024) and 3-point/$k$-point SDP (`0.77308`, Cohn–de Laat–Salmon 2022) remain strictly above $\Delta_3 = \pi/\sqrt{18} \approx 0.74048$; Marchal cells (2011) remain the cleanest known spatial partition (Hales 2024).

1. **Route B2 `StaticPeel` + `ProdCert V3` — `155k`-LOC `JCAJYDU` Bypass (`kepler2-jcajydu-bypass-scout-w1` Completed → `STRONG GO`; `kepler2-staticpeel-b2-proto-w1` IN FLIGHT)**:
   - **SAT/PB (`Pilot 4` / `VeriPB`) closed `NO-GO`**: Graph-only A1 is provably unsound on 2-connected `Hex S7` (Whitney flip on `Hex[1540]`), $\chi=2 + \text{GoodList}$ without single-cycle links admits a Pinched 2-Sphere counterexample (`NC-4`), and Rotation-System PB hits 5M-node caps on `Tri n=14` / `Quad n=13`.
   - **Route B2 `StaticPeel` (`STRONG GO`, zero SAT)**: Combines two pillars *already proved* in our repo — `RXOKSKC` (`Hypermap → fgraph ℕ`, `3.1k` LOC) and Gonthier's Jordan Curve Theorem (`Hypermap/Part01.lean:4939` `not_exists_isMoebiusContour_of_planar`) — to peel open planar holes directly on `fgraph`, bypassing `491/518` `JCAJYDU` files (`115.3k` LOC) + `Hypermap.Part02` (`6.7k` LOC) + Bauer–Nipkow `Kepler/Graphs/` (`~30k` LOC) = **`~150k–160k` LOC eliminated** for `~5.0k–7.5k` LOC! Machine-verified `19,715/19,715` archive replay (`0` violations) and `3,016/3,016` exact `S7` enumeration from scratch in `26.72 s` C++ (`~6.5–8.5 CPU·h` est. Lean, `Quad S7` smaller than `ProdCert V2`). Active prototype `kepler2-staticpeel-b2-proto-w1` executing `Tri + Quad S7` right now.
2. **`Rest/QITNPEA` & `T11` Parametric Master Collapse (`kepler2-t11-qitnpea-collapse-scout-w1` Completed `GO` → `kepler2-rest-t11-masters-w1` IN FLIGHT, 0 Text edits)**:
   - **`RM1 + RM2` (Pilot 1 Joint Reuse)**: Absorb `8` `Rest` debts (`5814/BIX9455/6206/5653/ZTG_0000/3848` + `GLFVCVK4a8328/5400790175b`) into Pilot 1's `M1`/`M3` (`~28×` speedup, `−1.39–1.88 CPU·h`, retires `SH_DFERM_MSSMSS`).
   - **`RM5` (`GLFVCVK4y4supercrit`) & `RM3b` (`M_Q1_SUB` `3→1`)**: `4.48×` + `2.60×` speedup (`−1.08–1.46 CPU·h`).
   - **`TM1` (`M_T11_BOXB13` `13→1`) + `TM3` (`T11-DIH5` `5→4`) + `TM4` (`4010←7881`) + `RM9` (`QITNPEA3725403817`+`FWGKMBZ` `1.17M → 2` `BernPoly` L)**: Collapse `T11Pilot` Box B (`13 → 1` via one 431-leaf 3D master) & eliminate remaining legacy G4/T11 whales.
3. **LP Rational SOS (`M0`) & `S7` Dead/Rare-Cut Pruning (`kepler2-lp-sos-deadcuts-scout-w1` Completed, 8/8 NegCtl PASS)**:
   - **Axis A — Rational Putinar SOS vs `flat56`: `SOS-NO-GO` (KEEP `flat56`)**: Although exact 0-subdivision rational SOS succeeded live on 3D $\sqrt{u}, 1/\sqrt{u}$ (6/6) and 6D `cos(dihY)` Form C `k=3` (`0` subdiv vs `2,944` `K2T` leaves), **81.7% (`10.40/12.73 CPU·h`)** of LP NLI is transcendental (`taum` 52.2%, `solY` 8.2%, `rhazim` 5.6%), capping total LP speedup at `1.04×–1.07×` (far below the `> 3×` gate).
   - **Axis B — `S7` Dead & Heavy-Rare LP-Cut Pruning: `PRUNE-GO` (`127 → 101` cuts, `−2.911 CPU·h` = `−22.9%`, `~300×` ROI)**:
     - **Tier 0 (`DEAD_GLOBAL`, `0` hLP edits)**: `−16` globally unused cuts (`−0.401 h`, `0` leaf delta).
     - **Tier 1 (`Tier 0` + FREE WHALE KILL `5451229371`)**: `−17` cuts (`−1.265 h`, **`0` extra splits!**).
     - **Tier 3 (`Tier 0` + `TOP10_RARE_WHALES`)**: `mixed16_sb_fast` rebranching (`+1,217` L ≈ `30 s` hLP, `3,003/3,003` exact-int PASS) drops **`−26` cuts (`127 → 101`, `−2.911 h` tot / `−1.896 h` unc)** while preserving all `8` `Text/Local`-consumed cuts (`9563139965 d/e/f`, etc.). Queued cleanly for post-Std3 / Stage 1–3 cleanup (`~27–35 CPU·h` total cold build!).
4. **Quickest Community Releases (Post-`v1.0-std3` Window)**:
   - Surgical Mathlib 4 PR **U01** (`AtanHalf` + Padé `[3/2]` `arctan` bounds, `~200 L`), standalone Reservoir packages **`lean-bernpoly` (L01, `~1.4k L`)** & **`lean-farkas-lp` (L03, `~1.8k L`)**, and open `SpherePacking` definition alignment (**U05**) with `SAIR/Sphere-Packing-Lean` / `lean-eval` / `Formal Conjectures`.

---

### Stage 4 — Coordinated Upgrade to Lean 4.37+ & Text Architecture Modernization
1. **Lean 4.37.0+ Upgrade (Post-v4.34 Hardened Kernel)**:
   - Move from frozen `v4.32.2` to `v4.37.0+` (crucial for long-term credibility post-v4.34 kernel hardening; all `Interval/Cases` `#13956` blockers are already deleted in Stage 1, and rebuilding the slimmed `~30–38 CPU·h` tree takes only ~6–7 h wall on 5 slots!).
   - Enable Lean 4's graduated **`module` system** (`.olean` / `.olean.private` / `.olean.server` splitting → `.olean` shrinks further to `~1.8–2.5 GiB` and incremental builds accelerate).
   - Run **`lake shake`** to eliminate all 109 blanket `import Mathlib` files.
2. **Text Refactoring & Aggressive LOC Compression Waterfall (`612.5k` Pure Text → `342k` / `183k` / `~90k` Floor)**:
   > Evidence base: `text-mathlib-synergy-scout-w1/REPORT.md` & `text-moonshot-loc-slash-scout-w1/REPORT.md` (non-overlapping 3-tier waterfall).
   - **Part 1 — Tier 1 Surgical & Structural (`612.5k → ~342.5k`, `−44.1%`, Low Risk)**:
     - **Mini-Pilot M1 (`0.5–1d`, 0 risk)**: Purge `11` dead orphan files (`4.5k L`, incl. `VectorAngleLemmas.lean`) + `110` dead modules pulled in by `TextCapstone.lean`'s blanket import (`19.6k L`) + `64.0k L` unreachable decls (incl. `115` dead `sorry`s) + `21.9k L` reachable verbatim duplicate clones + `41.5k L` stale worker diaries/HOL pastes.
     - Decouple T3 93 modules into `Defs`/`Proofs`, reorganize flat `*Auto<N>` files into HOL-aligned chapters (`Text/{Hypermap,Fan,Trig,Packing,Local,Tame}/`), add `Geom.Coplanar ↔ Mathlib Coplanar` bridge, adopt Lean 4.37 `grind`/`fun_prop`/`lake shake` (`−98k L`) + direct Mathlib drop-ins (`−25k L`), and evaluate splitting `PackingAuto21` (`16.5 GB`) / `LocalAuto35` (`10.0 GB`) for 16 GB laptop builds.
   - **Part 2 — Golden Pilots & Tier 2 Sweet Spot (`→ ~183.5k`, `−70.0%` / `3.3×`)**:
     - Run **5 Golden Mathlib Pilots (`2,269 L → ~685 L`, `3.3×`, 0 T2/T3 blast)**: `Geom.SimplexVolume` (using Mathlib 4.36 `Affine.Simplex.volume` → births **PR U02 Cayley-Menger**), `P22EdgeFacets`, `LocalFanStepBW3bI`, `ConformingAuto5`, `Tame.Reduction.Reduction1W1d` (template for 150 `T0` Tame files).
     - Run **Mini-Pilot M2 (`1d`)**: Offload heavy manual Text geometry inequalities (`real_model_ox3q1h_merge` `786→45 L`, `Gamma4Env+Atoms` `678→55 L`, `pm12w4cb2JointX_p35` `323→55 L`) to Pilot 1 / `BernPoly` / `FlatCore` + $D_k/S_4$ symmetry factoring (`−63k L` across Tier 2), plus `TameSpine`/`Reduction` collapse (`−40k L`) and `Fin k → V3`/`Convex`/`Affine` unification (`−56k L`).
   - **Part 3 — Tier 3 Moonshot (`→ ~90.2k` Floor, `−85.3%` / `6.8×`)**:
     - Powered by **Route B2 `StaticPeel` (`kepler2-staticpeel-b2-proto-w1` in flight)**: bypassing `PlaneGraphs` (`~150k–160k` LOC total across `JCAJYDU` + `Hypermap.Part02` + `Kepler/Graphs/` → `~5.0k–7.5k` LOC) + Gonthier `Equiv.Perm` `Hypermap` (`~1.8k L`) + modernized $S^2$ `LocalFan` (`~38k L`) + streamlined `Marchal/Rogers` (`~28k L`).
3. **5-Pillar Directory Consolidation (`Geom / Text / Graphs / LP / Nli`) & CI**:
   - During the Lean 4.37+ full-rebuild window (zero extra rebuild cost, after `B1` + `B2/R1` have already purged ~1,500+ legacy files), perform the one-shot `git mv` into the confirmed 5-pillar layout:
     - `Kepler/{Statement,DensityBridge,Assembly,Final}.lean` (4 top-level entry files)
     - `Kepler/Geom/` (3D geometry/volume/solid-angle foundation)
     - `Kepler/Text/{Hypermap,Fan,Trig,Packing,Local}/` (pure text proof only — zero LP, NLI, or JCAJYDU)
     - `Kepler/Graphs/{StaticPeel,StaticCert}/` (Phase 2 planar graph classification + certificates unified; absorbs `Text/Tame/Static/`)
     - `Kepler/LP/{DenseCore,StaticBridge}/` (Phase 3 unified hLP; absorbs `Text/LP/DenseCore/`)
     - `Kepler/Nli/{Spec.lean,Engines/,Masters/,Certs/,Assembly/}` (Phase 4 unified NLI; absorbs `NliKit/`, `OxIsland/`, `Interval/`, residual `Text/Taylor*`)
   - Enable GitHub Actions CI (`check_codegen`, `materialize_certs --verify`, lint, incremental checks) and GitHub Releases prebuilt `.olean` cache.

---

### Stage 5 — Triple-Kernel Verification & `v2.0` Academic/Community Release *(Specific Choices to Reconfirm With User)*
1. **Multi-Kernel Independent Verification**: Run **`leanchecker`** (C++), **`lean4export` → `nanoda`** (Rust), and **`lean4lean`** (Lean self-hosted kernel) across the entire slimmed Lean 4.37+ `Kepler.Final` proof tree.
2. **Documentation & Blueprint**: Deploy **`leanblueprint`** (bridging Hales's *Dense Sphere Packings* via `docs/text-hol-index.tsv`) + **`doc-gen4`** API docs on GitHub Pages.
3. **Ecosystem & Upstreaming**: Connect the unconditional $d=3$ proof with `SAIR/Sphere-Packing-Lean` ($d=8, 24$), `lean-eval`, and Google DeepMind `Formal Conjectures` (**PR U05**); submit Mathlib 4 PRs **U02–U04** (Cayley-Menger, Dihedral/Girard solid angle, Schläfli differential formula) & **U06–U07** (Polytope facets, Hypermaps); publish standalone zero-Mathlib Reservoir libraries **`lean-bernpoly` (L01)**, **`lean-flatjet` (L02)**, **`lean-farkas-lp` (L03)**, **`lean-isodag` (L04)** (plus optional Mathlib incubators `lean-hypermap` / `lean-sphere-geom-3d`).
4. **Archival & Publication**: Add `LICENSE`, `CITATION.cff`, companion paper (venue TBD), and permanent **Zenodo DOI** artifact bundle (git repo + in-git seeds + Dockerfile + `verify.py` + multi-kernel verification logs), and tag **`v2.0`**.

---

## 4. End-to-End Boundary Redesign Opportunities Beyond `JCAJYDU` (`kepler2-e2e-boundary-redesign-scout-w1`, 2026-12-14)

> Full quantitative report: `~/c17_backup/lane_snapshots/kepler2-e2e-boundary-redesign-scout-w1/REPORT.md` (strict 0-Lean audit; all savings non-overlapping with Stage 1 purge & `StaticPeel`).

| Rank | ID | Boundary Redesign | Est. LOC Saved | Est. `.olean` Saved | Est. CPU·h Saved | Verdict |
|---:|---|---|---|---:|---:|---|
| **1** | **B3** | **`noncomputable def` Certificate Data Boundary** (`DenseCore/Fleet` `M3B*`/`M25B*`/`S7Lists*` + `StaticCert` shards + `ArchiveData` — eliminates 118×–165× IR `.olean` inflation) | `~0` *(3-line codegen)* | **`−3.0–3.4 GiB`** *(−5+ GiB w/ Pent+Hex)* | **`−1.5–3.0 h`** | **STRONG GO** *(0.5–1d, 0 risk)* |
| **2** | **B1** | **Direct `StaticFgraph → DenseCore` (101 Axis-B cuts)**: bypasses 6-hop legacy stack (`ArchiveData(19,715)` `20.6 GB` bomb + `GoodListAll` + `199 NodesShard` + `M25` + `SoundAlignA..F` + `GeoCore` stack) | **`−78k–100k`** | **`−0.65–1.85 GiB`** | **`−3.5–5.5 h`** | **STRONG GO** *(2–3w)* |
| **3** | **B2** | **Unified `NLI ↔ Text` Contract**: zero-Text `Kepler/Nli/Spec.lean` (breaks `PackingAuto21` `16.5 GB` coupling) + 1 unified `FlatJet56` engine replacing 3× copies + direct Pilot-1 4-Master wiring | **`−48k–72k`** | **`−0.28–0.42 GiB`** | **`−5.0–8.5 h`** | **STRONG GO** *(2–4w)* |
| **4** | **B4a** | **Direct $S^2$ `PolarFan` (`49` files `15.5k → 0.8k` L)** + prune zero-consumer `JEJTVGB_pent_pro_concl` + `FlatCore` `std3` | **`−15k–18k`** | `−0.02 GiB` | `−0.05 h` | **STRONG GO** *(1w)* |
| **5** | **B6a** | **`Packing` `OXLZLEZ` 4-Master Direct Wiring + `PackConcl`/`PA2` Shim Elimination + `PackingAuto21` Split** *(Marchal cells kept)* | **`−28k–36k`** | `−0.10 GiB` | `−0.15 h` | **GO** *(2–3w)* |

Executing Tier 1 (`B3`+`B1`+`B2`+`B4a`+`B6a`) on top of Stage 1 + `StaticPeel` projects a **`~14–19 CPU·h` / `~1.8–2.5 GiB` `.olean` / `≤ 5–6 GB` peak RSS** end-state (`−170k–225k` additional LOC).

---

## 5. Post-Polish NLI Leaf-Count Leaderboard & Reduction Plan (`kepler2-nli-leaf-leaderboard-scout-w1`, 2026-12-14)

> Full report & 229-row CSV: `~/c17_backup/lane_snapshots/kepler2-nli-leaf-leaderboard-scout-w1/{REPORT.md,leaderboard.csv}` (strict 0-Lean audit of the exact post-Stage-1 `Kepler.Final` graph).

- **Active Post-Polish NLI Baseline**: **`83,062` certified eval leaves** (`+ 6,014` prune leaves, `1,488` algebraic `BernPoly`/`Bern2D` boxes) across **`1,136` shards**, **`40.84 CPU·h`** shard cold-build (`~43.5 CPU·h` incl. engines/closers), **`359.7 MiB`** shard `.olean`s.
- **Pareto Concentration**: Top 10 = **`37.9%`** leaves (`37.8%` CPU) | Top 20 = **`53.0%`** leaves (`54.6%` CPU) | Top 50 = **`76.5%`** leaves (`79.1%` CPU).

| Priority | ID | Optimization | Est. Leaf Reduction | Est. CPU·h Saved | Risk / Math |
|---:|---|---|---:|---:|---|
| **1** | **R1** | **Unified `flat56` Sweep + 18 Superseded-Import Trim**: prune 18 superseded umbrella imports (`−3,902` dead L / `−1.78 h`) + migrate remaining `L2+`/`K2`/`OxI` whales (`W5b` 7,022 L, `D3/D4` 4,388 L, `Ox4M Wing` 3,307 L, `T11Direct` 9,139 L) onto `FlatCore flat56` + `DualChol` | `−4,500` active *(+`3,902` dead)* | **`−12.5 h`** *(−30.6%)* | **Zero new math** |
| **2** | **R2** | **Axis-B `S7` Tier-3 Pruning (+ `9251360200` check)**: drop 16 `DEAD_GLOBAL` + `TOP10_RARE` cuts (`5451229371` `3,079 L` 0-split free kill, `7761782916` `900 L`, `7043724150` `727 L`, etc.) at `+30 s` hLP cost | **`−8,476 to −9,487`** | **`−2.80 to −3.47 h`** | **Zero new math** *(pairs w/ B1!)* |
| **3** | **R3** | **`0-sqrt` Polynomial / Monotone-Pin Fermat Engine (`#1, #2, #4, #5`)**: global 6D→3D/4D mono-pin (`7931` `2,677→~150 L`, `C1_std6` `3,413→~450 L`) + `0-sqrt` S-lemma `F_pc + α·G_poly` (`8248508703` `4,196→~800 L`) | **`−10,500 to −12,500`** | **`−4.2 h`** | Low *(live Python proto verified)* |
| **4** | **R4** | **`Ox4M` `deg=5` `c0_0000` Upgrade (`#3` & `#9`)**: bump `Bern2DCore` `(3,3)→(5,5)` on `c0_0000` (`10.1×` tighter $L_\infty$, `2,355→~250 L`; paired w/ R1 `flat56` Wing cuts all 230 Ox `5.14 → ~1.0 h`) | **`−2,100`** | **`−0.85 h`** *(incr. to R1)* | Low *(live proto verified)* |
| **5** | **R5** | **Parametric Masters Wave 2 (`LM1_LP829` + `RM6_Gamma4` + `Tsk`)**: unify 5 `LP829` siblings (`4,548→~1,200 L` w/ corner quad-form) + merge `5400790175a`/`FHBVYXZv2a` + `RIBCYXU`/`IYOUOBF` | **`−6,300`** | **`−2.1 h`** *(post-R1)* | Low–Med |

**Combined R1–R5 Target**: Active NLI leaves **`83,062 → ~50,200` (`−39.6%`)**, shards **`1,136 → ~620` (`−45%`)**, cold NLI shard CPU **`40.84 → ~17.7 CPU·h` (`−56.7%`, `2.3×` faster)**! Combined with Tier 1 `B3+B1+B2`, the entire end-to-end Kepler cold build approaches **`~10–15 CPU·h`** (~2–3 hours wall on a laptop!).

---

## 6. Pure-Text Cleanup Execution Log & Deferred Queue (Updated 2026-12-14)

### Completed & In-Flight Pure-Text Knockouts (Post-Std3)
- **`B6a` (`eb984aab4` + `a6ecf36eb`) — LANDED**: Killed `PackingAuto21` `16.5 GiB` RAM bomb (`→ 5.52 GiB`, `160.0 → 22.3 MiB` `.olean`), shrunk `PackConcl` `2,819 → 194` L, net `−3,548` LOC.
- **`B4a` (`bacdd8e83`) — LANDED**: Direct $S^2$ `PolarPerimeter` + `FullySurroundedSlice`, `git rm` `89` files (`LocalAuto7*`, `LocalFan*`), net `−11,082` LOC.
- **`B1` (`b746dee85` + `5869e8a33`) — LANDED**: Wired `StaticPeel` all-4-families directly into `Assembly`/`TextCapstone` (`784 → 235` modules), purged `1,231` retired files (`~1.091M` LOC / `0.81 GiB`, 0 `JCAJYDU`/`Hypermap.Part02`/`TameSpine` imports!).
- **`LocalAuto35` Split (`dca997d51`) — LANDED**: Killed last single-file RAM bomb (`10.0 → 5.72 GiB` RSS, `1,093 s → 37.3 s` max single file), net `−4,593` LOC.
- **`M1` (`04e5e74b0`) — LANDED**: Purged `20` dead files, `84` stale diaries, `1,295` dead decls, `TextCapstone` imports `173 → 5`, net `−37,445` LOC, and **0 literal code `sorry`/`admit`/`native_decide`/`axiom` across all `4,514` files in `lean/Kepler/`**.
- **`B5` Pilot (`kepler2-b5-s2-gauss-bonnet-pilot-w1`) — `STRONG GO` (Orchestrator-Verified Std3)**: Proved all 5 `Planarity*` + `Conforming*` contracts (`42,046` LOC) directly in `5,997` lines / `140 s` via spherical Tietze–Nakajima convexity + Frankel $S^2$ 2nd-variation (`C = 1`) + Girard + Discrete Gauss–Bonnet (`0` `Planarity*`/`Conforming*`/`TopologyFan` imports).
- **`B5` Full Replacement (`kepler2-b5-planarity-conforming-replace-w1`) — LANDED (2026-12-14)**: Split into 8 modular `≤ 1,786`-LOC files (`9,391` L) under `Kepler/Text/Fan/GaussBonnet/`, rewired all 17 external consumers + `Kepler.lean`, deleted all **42** legacy `Planarity*` (17) + `Conforming*` (24) + `AffGtCut` (1) files (`−42,836` gross / **net `−33,631` LOC**), shrinking `TextCapstone` closure **`254 → 219`** and tracked `Kepler.Final` closure **`1,015 → 981`** (`4,375` total incl. materialized shards)!
- **Candidate A (`B4b` `Local` 4-gon Pilot, `kepler2-b4b-local-4gon-pilot-w1`) — COMPLETED (`STRONG GO` for 3/4-gon & `LocalAuto7`, `CONDITIONAL-GO` for full 199k `Local*`, 2026-12-14)**:
  - Proved ALL FOUR 3-gon & 4-gon `JEJTVGB` contracts (`std3`, `std4`, `quad_pro`, `quad_diag`) end-to-end in True Standard Three (`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 `native_decide`, 0 banned imports) with **ZERO variational calculus** (`5` theory files = `4,326` LOC + `93` 0-Mathlib cert shards; Exact Parabolic `y4`-Unimodality Collapse `6D → 5D` + 4-tri Lagrange telescoping).
  - 5/6-gon sweep: low-diagonal (`d ≤ 3.01`) closes globally via 6D certs (`std5` `0.48367 > 0.4819`, `pent_diag` `0.66975 > 0.616`, `std6` `0.8046 > 0.712`); high-diagonal (`d > 3.01`) genuinely requires a compact `Fin 5 / Fin 6 → V3` variational reduction to drive minimizers to `d ≤ 3.01`, unlocking **`~170k+` LOC net savings** over the 76-file / `199,236`-LOC `Local*` stack.
  - Bonus catches: `LocalAuto7.lean` (`7,674` L, 5 importers) retires cleanly for `~515` L (`−7,159` L net); `LpCompact.CoreSound` can decouple from 29 `LocalAuto*` files in `~10` lines via `CertSoundAnalytic.taum_mono_y4/y5/y6`.
  - **User-Approved Option A Execution (2026-12-14)**:
    - **`B4b-Phase1` (`kepler2-b4b-phase1-quad-la7-decouple-w1`) — DISPATCHED**: Register `codegen/quad_direct/` (`.gitignore`d shards + compact seed + `manifest.sha256`), land 3/4-gon `JEJTVGB` contracts wired into live `TextCapstone`/`Assembly`, retire `LocalAuto7.lean` (`−7,159` L), and decouple `LpCompact.CoreSound` from `LocalAuto*`.
    - **`B4b-Phase2-Pilot` (`kepler2-b4b-phase2-penthex-var-pilot-w1`) — DISPATCHED**: Pure-additive pilot designing & proving the minimal `Fin 5 / Fin 6 → V3` variational reduction driving high-diagonal (`d > 3.01`) minimizers into the `d ≤ 3.01` 6D-certifiable regime (`std5`, `pent_diag`, `std6`), gating full retirement of `~190k` LOC `Local*`.
- **Approved Shortcut Wave 2 (`Packing` + `Polytope`, User-Approved 2026-12-14)**:
  - **Lane 2A (`kepler2-b6b-packing-ox4m-polytope-w1`) — LANDED (`883eb9126`, 2026-12-14)**: **`−22,165` net LOC** (`42,404 → 20,239`, −52.3%): `Polytope + PA22` slashed `20,513 → 4,491` L (`−78.1%`, 7-file `Packing/CountSpheres/`), `OXLZLEZ/PA3/4/25` slashed `21,825 → 15,684` L (`−28.1%`, 9-file `Packing/Ox3q1h/`, all `≤ 1,956` L). Pure Text dropped below 400k (`~391.3k` LOC).
  - **Lane 2B Tier A (`kepler2-b6b-packing-tierA-pa23-pa24-w1`, `T3 = 0`) — IN FLIGHT (2026-12-14)**: Guided by Scout #3 blueprint (`text-wave2b-3ab-surgical-plan-w1`), de-clone, slim, and modularize `PackingAuto23` (`5,184` L) + `PackingAuto24` (`11,653` L) under `Kepler/Text/Packing/` (`−5k–11k+` LOC). Tier B (`PA2/15/18/20/21`, `T3 > 0`, `−12.3k` LOC + 6-file `PA18` split) scheduled for Stage 4 4.37+ window.
- **Approved Shortcut Wave 3 (`B5` Aftermath + `B7` Circularity Removal, Audited by Scout #3 `text-wave2b-3ab-surgical-plan-w1`, 2026-12-14)**:
  - **Lane 3A (`TopologyFan` / `FanBaseKit` / `Hypermap.Part01`) — DEFERRED TO STAGE 4**: Scout #3 proved `FanBaseKit` (`3,828` L) is 99.8% live (Local symmetry chain), while `TopologyFan` (`T3 = 56`) and `Hypermap.Part01` dead tail `L5924–7602` (`−2,350` L, `T3 = 59`) hit frozen T3 modules; defer to Stage 4 4.37+ window.
  - **Lane 3B / `B7` (`kepler2-b7-tamelp-tight-kc-merge-w1`, `T3 = 0`) — QUEUED (immediately after `B2+R1+R4` lands)**: Eliminate `KcblrqcIneqDef` boomerang circularity across `TameLp` + `Tame/Tight` + `Nli/Kc` (`−5,351` to `−5,851` verified net LOC; preserve shared `TaumMonoBridge`/`TaumSlotKit`).
- **`R3` (`kepler2-r3-fermat-leaf-slash-w1`) — LANDED (`05363168a`, 2026-12-14)**: Built 0-Mathlib pure-kernel `Kepler.Nli.Engines.FermatPoly` (`21 KiB` seed), retired 96 heavy `Flat56` shards (`12,104` L / `32.14 MiB` / `~4.55 CPU·h`) → 21 shards (`627` L `19.3×` / `5.38 MiB` `5.97×` / `1.456 CPU·h`, max RSS `4.64 GiB`).
- **Next-Wave NLI & `R2` Blueprint (`kepler2-r2-puy-nextwave-scout-w1`) — COMPLETED (2026-12-14, QUEUED post-`B2+R1+R4`)**:
  - **`R2` Safe Tier-3 (`127 → 105` cuts, keeping 4 `Nli/Kc`-used cuts)**: `−8,303 L / −92 shards / −2.67 CPU·h` (`−9,480 L / −3.39 CPU·h` w/ bonus `103` cuts).
  - **`LP829` 5-Sibling Spherical-Triangle 0-Leaf Collapse**: 5-line `nlinarith` proof collapses $y_5, y_6 \to 2$ across all 5 whales (`4,548 → ~120 L`, **`~38×`**, `−1.82 CPU·h`).
  - **Direct `FermatPoly` NextWave (`C1_225` + `3296257235` + `1611600345x`)**: `−2,787 L / −1.11 CPU·h`.
  - **`CosPoly`/`SolPoly` `RecPoly 6`**: Honest economic `NO-GO` vs `flat56`. Combined NLI cold build drops `40.84 → 12.82 CPU·h` (`3.19×`), Full E2E `Kepler.Final` `~55.9 → ~27.8 CPU·h` (`2.01×`).

### Deferred Text & Full-Stack Ideas Backlog (Recorded 2026-12-14 — Execute After Above Waves / In Stage 4)
1. **`B4b` Full `Local*` Replacement (`216k → ~25k–45k` LOC)** — gated on `kepler2-b4b-local-4gon-pilot-w1` verdict (4-gon + 5/6-gon diagonal-split / `tau3` separator sweep).
2. **`Text/LP/M25` + `LP/M3` Legacy Tree Purge (`22.6k` LOC pool → `−10k–18k` LOC)**:
   - Prune dead legacy `LP/M25/Trees.lean` (`8,238` L, only 2 callers) and redundant `M25`/`M3` bridge plumbing not needed by `DenseCore`.
3. **Post-In-Flight NLI/LP Queue (Zero Merge Conflicts Once `B2+R1+R4` & `R3` Land)**:
   - **`Text/TaylorSecond` (`38.5k` L) + `Text/TaylorCert` (`23.0k` L) = `61.6k` LOC Legacy Engine Purge**: Sweep and `git rm` all 0-importer legacy NLI engines after `B2+R1+R4` and `R3` land.
   - **`R2` (`S7` 101-Cut Pruning, `−8.5k–9.5k` L / `−2.9 CPU·h`)** + optional **`R5` (`LM1_LP829` + `RM6_Gamma4` + `Tsk` Masters, `−6.3k` L / `−2.1 CPU·h`)**.
4. **Stage 2 Credibility Freeze (`v1.0-std3` & SAIR Mathathon P15)**:
   - Fix the 4 clean-clone `v4.32.2` landmines caught by `stage4-lean437-compat-scout-w1` (`LocalAuto17:176` & `LocalAuto38:1385` `.out 1 3 → 0 2`, recompile 5 Dec-1 4.36-patched files, compile `Interval.TskPrelude`, expose `KeplerLegacyRoots`), commit `v4.32.2` `lake-manifest.json`, add `Kepler/Spec.lean` + 5-slot `scripts/run_leanchecker.py` + `docs/AUDIT.md`, run `materialize_certs.py --verify` on fresh clone, tag `v1.0-std3`.
5. **Stage 4 Window (Zero Extra Rebuild Cost During Lean 4.37+ Full Rebuild)**:
   - **`M1b/M1c` Remaining 58 Zero-Sorry `T3` Foundation Files** (`~3k` L diaries + `~22k` L dead decls) + **`Kepler.Text.V3CoeAttr` `import Mathlib` instant kill** (307 transitive importers!).
   - **`B8` Global Unification** (`V3`/`distSq`, `dartDecEq2/3` removal, `lake shake` across 116 `import Mathlib` files, Lean 4.37 `module` system with `B3` Tier-1 `@[expose]` / Tier-2 unexposed leaf shards, `−30k–50k` LOC) + **one-shot 5-pillar `git mv`** via `rewrite_imports_5pillar.py` (`Geom / Text / Graphs / LP / Nli`).
6. **Post-Cleanup / Stage 5 (`v2.0`) — Reusable OSS Lib Extraction & Final Mathlib Substitution Audit (Recorded 2026-12-14, execute after polishing finishes)**:
   - Run `mathlib-and-oss-lib-extract-scout` once the post-polish skeleton stabilizes (`B4b`, `B7`, `Taylor*` extinction, 5-pillar layout): inventory the cleanest reusable components worthy of standalone Lean 4 Reservoir libraries / Mathlib PRs (0-Mathlib pure-kernel interval/polynomial certifiers `FlatJet56`/`BernPoly`/`FermatPoly`, spherical Discrete Gauss–Bonnet `Fan/GaussBonnet`, spherical Voronoi + measure-zero conic-cap volume `Packing/CountSpheres`/`ConicCapVolume`, pure-kernel `StaticPeel` Iso-DAG framework, `noncomputable def` 14× `.olean` diet pattern) AND final sweep of remaining Text modules replaceable with Mathlib lemmas.
