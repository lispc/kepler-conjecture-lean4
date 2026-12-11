# Kepler Conjecture in Lean 4 — Post-Standard-Three Polishing & Long-Term Stewardship Roadmap

> **Status**: Updated & aligned with user decisions on **2026-12-11** (reflecting the 7-lane parallel sprint that pulls Phase 2 Tier 1 Diet, `FlatCore (flat56)`, `Pilot 1`, `Pilot 2 S7`, and unified `DenseCore` hLP directly into the `v1.0-std3` window).
> **Evidence Base**: Read-only codebase audit + ecosystem literature survey in `~/c17_backup/lane_snapshots/post-std3-roadmap-scout-w1/REPORT.md`, plus live benchmarks from `lp-flatcore-kit-w1`, `pilot2-s7-tametight-bridge-w1`, `mixed16-v2-speedup-scout-w1`, `kepler2-pilot1-ox-quad-w1`, and `tier1-diet-prep-w1`.
> **Guiding Principle**: Proving Kepler once on the author's machine is only Milestone 1. To meet top academic and Lean community standards, this repository must be **cleanly reproducible from a fresh `git clone` by third parties on commodity hardware**, **independently auditable**, **fast & compact to rebuild (`~30–38 CPU·h`)**, and **sustainable to maintain long-term**.

---

## 1. User-Confirmed Strategic Decisions (2026-12-11)

| Topic | Decision |
|---|---|
| **Execution Sequence (Confirmed 2026-12-11 14:58)** | **Stage 1** (7-lane landing + 3 unified backports → `~30–38 CPU·h`) → **Stage 2** (freeze & tag **`v1.0-std3`**) → **Stage 3** (optional Kepler 2.0 R&D pilots: `Pilot 4` SAT/PB & `Pilot 3a` Rational SOS) → **Stage 4** (upgrade **Lean 4.37+** + `module` + `lake shake` + **Text Part 1** structural refactoring & Part 2 small-module pilot) → **Stage 5** (triple-kernel audit + **`v2.0`** community release). |
| **P0 `codegen/` Self-Containment** | **FIXED / ENFORCED** — zero hardcoded local paths (`/Users/`, `c17_backup`, `/tmp/`, checked by `scripts/check_codegen.py`), compact seeds stored directly in git (`≤ 100 MB` budget), 1-command `scripts/materialize_certs.py --verify` + bounded-RAM `scripts/verify.py`. |
| **Legacy `.olean` Diet & Unified Engines** | **Executed upfront** — Tier 1 Core Diet (77 whales + `Interval/Cases` + `W6 wt1 1,056×`), `Pilot 1` (`230 → 4` Ox masters), `DenseCore` unified `S7` hLP (`31.2 → ~1.1 CPU·h`), `FlatCore (flat56)` on LP & Rest, plus the 3 Stage-1 backports before tagging `v1.0-std3`. |
| **4 Single-File RAM Bombs** | **Pragmatic**: fix easy high-ROI ones in Stage 1 (`Nli.lean` 6-file split `14.4 → ≤4 GB`, `ArchiveData/Pent.lean` 16-chunk `noncomputable` `20.6 → ≤2 GB`); document/label hard ones (`Text/PackingAuto21` `16.5 GB`, `Text/LocalAuto35` `10.0 GB`) in `docs/AUDIT.md` (optionally split in Stage 4 Text Part 1). |
| **Toolchain & Entry-Point Consistency** | **MUST FIX in Stage 2** (`lakefile.toml` aligned to `v4.32.2`, committed `lake-manifest.json`, `Statement.lean:126` stale `sorry` removed, unconditional 3-in-1 exports for Flyspeck + `SAIR/Sphere-Packing-Lean` + `lean-eval`). |
| **Text Refactoring Depth (Stage 4)** | **Part 1 first** (structural T3 `Defs`/`Proofs` split + HOL-chapter reorganization + `module` + `lake shake`), then **pilot Part 2** (deeper Mathlib-idiomatic rewrite on 2–3 sample modules) before deciding whether to scale Part 2. |
| **Public Release Cadence** | **Two-stage release**: **`v1.0-std3`** immediately after Stage 2 (locks priority with an already-slimmed `~30–38 CPU·h` reproducible snapshot), followed by **`v2.0`** after Stages 3–5 (Lean 4.37+, modernized Text, triple-kernel verified). |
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
1. `pent-m4-s7-80shards-close-w1` — `PentIsoCertS7` 80 shards (`3.75 CPU·h`), drops `native_decide 198 → 0`.
2. `lp-flat56-all85-close-w1` — `flat56` closes all 85 `nliLpIneqs` (reusing 153 compiled W1/W2 shards for speed).
3. `hlp-densecore-unified-w1` — unified zero-Mathlib `DenseCore` engine + full `S7` hLP switch (`M3 S7` + `M2.5 S7` + `Mixed16` Track 2A `1,786` leaves = `~1.0–1.4 CPU·h` / `~35–45 MB`).
4. `rest-flat56-all36-close-w1` — `RestCompact/Flat56` bridge closing all 36/36 open `Rest + Tsk` debts (`~2.5–4.0 CPU·h`).
5. `tier1-diet-exec-w1` — 62 pre-solved legacy whales + all 31/31 `Interval/Cases` (eliminates sole Lean 4.33+ `#13956` blocker).
6. `tier1-diet-w64b5b-exec-w1` — `W6` (`wt1` `792 → 0.75 MiB` `1,056×`, `wt0`, `Qitnpea`) + `W4b` + `W5b`.
7. `pilot1-ox-4masters-close-w1` — replaces all 230 `OXLZLEZ` debts (`2.62 GiB`) with 4 Master Parametric Theorems (`~12–15 MiB` / `~35 MB` incl. engines).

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

1. **Pilot 4 + `JCAJYDU` 135k-LOC Bypass (`kepler2-jcajydu-bypass-scout-w1`, In Flight 0-Lean)**:
   - Tame graphs have `13 ≤ |V| ≤ 15` (`≤ 105` edge vars) and `tame13a` + `S7` are natively pseudo-Boolean. Test whether direct **`Hypermap → SAT/PB` (`LeanSMS` + `PBLean`/`VeriPB`)** or a direct static-axiom `fgraph` enumerator can bypass Bauer–Nipkow's 2006 `PlaneGraphs` inductive construction — potentially collapsing the **`135k`-LOC (`518`-file) `JCAJYDU` bridge → `~2.5k–4.5k` LOC**!
2. **`Rest/QITNPEA` & `T11` Parametric Master Collapse (`kepler2-t11-qitnpea-collapse-scout-w1`, Completed 0-Lean — `GO` / `PARTIAL-GO`, 0 Text edits)**:
   - **`RM1 + RM2` (Pilot 1 Joint Reuse)**: Absorb `8` `Rest` debts (`5814/BIX9455/6206/5653/ZTG_0000/3848` + `GLFVCVK4a8328/5400790175b`) into Pilot 1's `M1`/`M3` (`~28×` speedup, `−1.39–1.88 CPU·h`, retires `SH_DFERM_MSSMSS`).
   - **`RM5` (`GLFVCVK4y4supercrit`) & `RM3b` (`M_Q1_SUB` `3→1`)**: `4.48×` + `2.60×` speedup (`−1.08–1.46 CPU·h`).
   - **`TM1` (`M_T11_BOXB13` `13→1`) + `TM3` (`T11-DIH5` `5→4`) + `RM9` (`QITNPEA3725403817`+`FWGKMBZ` `1.17M → 2` `BernPoly` L)**: Collapse `T11Pilot` Box B (`13 → 1` via one 431-leaf 3D master) & eliminate remaining legacy G4/T11 whales.
3. **Pilot 3a Follow-Up — Rational SOS & `S7` Dead/Rare-Cut Pruning (`kepler2-lp-sos-deadcuts-scout-w1`, In Flight 0-Lean)**:
   - Evaluate exact rational Putinar SOS ($P - \sum s_i g_i = v^T L D L^T v$) for the 6 deg-5 `cos(dihY)` envelopes (`M0` → `M1` → `M2` strictly gated on `> 3×` speedup over `flat56` `~7–9 CPU·h`), plus `S7` 3,011-graph dead/rare LP cut pruning.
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
   - **Part 3 — Optional Tier 3 Moonshot (`→ ~90.2k` Floor, `−85.3%` / `6.8×`)**:
     - Gated strictly on **Mini-Pilot M3 / `kepler2-jcajydu-bypass-scout-w1`**: bypassing `PlaneGraphs` (`135k L` `JCAJYDU` bridge → `~2.5k–4.5k L`) + Gonthier `Equiv.Perm` `Hypermap` (`~1.8k L`) + modernized $S^2$ `LocalFan` (`~38k L`) + streamlined `Marchal/Rogers` (`~28k L`).
3. **NLI Engine Consolidation & CI**:
   - Consolidate all active NLI engines cleanly under `lean/Kepler/Nli/Engines/` (ensuring zero legacy engines remain).
   - Enable GitHub Actions CI (`check_codegen`, `materialize_certs --verify`, lint, incremental checks) and GitHub Releases prebuilt `.olean` cache.

---

### Stage 5 — Triple-Kernel Verification & `v2.0` Academic/Community Release *(Specific Choices to Reconfirm With User)*
1. **Multi-Kernel Independent Verification**: Run **`leanchecker`** (C++), **`lean4export` → `nanoda`** (Rust), and **`lean4lean`** (Lean self-hosted kernel) across the entire slimmed Lean 4.37+ `Kepler.Final` proof tree.
2. **Documentation & Blueprint**: Deploy **`leanblueprint`** (bridging Hales's *Dense Sphere Packings* via `docs/text-hol-index.tsv`) + **`doc-gen4`** API docs on GitHub Pages.
3. **Ecosystem & Upstreaming**: Connect the unconditional $d=3$ proof with `SAIR/Sphere-Packing-Lean` ($d=8, 24$), `lean-eval`, and Google DeepMind `Formal Conjectures` (**PR U05**); submit Mathlib 4 PRs **U02–U04** (Cayley-Menger, Dihedral/Girard solid angle, Schläfli differential formula) & **U06–U07** (Polytope facets, Hypermaps); publish standalone zero-Mathlib Reservoir libraries **`lean-bernpoly` (L01)**, **`lean-flatjet` (L02)**, **`lean-farkas-lp` (L03)**, **`lean-isodag` (L04)** (plus optional Mathlib incubators `lean-hypermap` / `lean-sphere-geom-3d`).
4. **Archival & Publication**: Add `LICENSE`, `CITATION.cff`, companion paper (venue TBD), and permanent **Zenodo DOI** artifact bundle (git repo + in-git seeds + Dockerfile + `verify.py` + multi-kernel verification logs), and tag **`v2.0`**.
