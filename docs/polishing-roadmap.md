# Kepler Conjecture in Lean 4 — Post-Standard-Three Polishing & Long-Term Stewardship Roadmap

> **Status**: Drafted & aligned with user decisions on **2026-12-11** (right before True Standard Three completion).
> **Evidence Base**: Read-only codebase audit + ecosystem literature survey in `~/c17_backup/lane_snapshots/post-std3-roadmap-scout-w1/REPORT.md` (at `HEAD dbc2e59f8`).
> **Guiding Principle**: Proving Kepler once on the author's machine is only Milestone 1. To meet top academic and Lean community standards, this repository must be **cleanly reproducible from a fresh `git clone` by third parties on commodity hardware**, **independently auditable**, **fast & compact to rebuild**, and **sustainable to maintain long-term**.

---

## 1. User-Confirmed Strategic Decisions (2026-12-11)

| Topic | Decision |
|---|---|
| **P0 `codegen/` Self-Containment** (external `git clone` materializing `.gitignore`d certs) | **MUST FIX (P0)** — eliminate all hardcoded local paths (`/Users/...`, `/tmp/...`) and ship 1-command `scripts/materialize_certs.py --verify`. |
| **Certificate Seed Hosting** | **Store compact seeds directly in git** (target ≤ 100 MB compressed under `codegen/` or `certificates/seeds/`) so a fresh offline `git clone` is 100% self-contained. |
| **75% Legacy `.olean` Diet** (`Kepler.Final` 10.26 / 13.59 GiB legacy NLI whales) | **MUST FIX** — execute **Phase 2 Tier 1 Core Diet**. Record **Tier 2** (`ByteArray`/bit-packed `M3`/`Mixed16`/`ProdCert`) in backlog for later. |
| **4 Single-File RAM Bombs** (`Pent` 20.6 GB, `PackingAuto21` 16.5 GB, `Nli.lean` 14.4 GB, `LocalAuto35` 10.0 GB) | **Pragmatic**: fix the easy ones (`Nli.lean` split, `ArchiveData/Pent.lean` chunked `noncomputable`); document/label any hard ones (`PackingAuto21`, `LocalAuto35`) rather than over-investing. |
| **Toolchain & Entry-Point Consistency** (`lakefile.toml` vs `lean-toolchain`, `Statement.lean:126`, unconditional `SAIR`/`lean-eval` exports) | **MUST FIX (P0/P1)**. |
| **Text Refactoring Depth (Phase 3)** | **Part 1 first** (structural T3 `Defs`/`Proofs` split + HOL-chapter reorganization + `module` + `lake shake`), then **pilot Part 2** (deeper Mathlib-idiomatic rewrite on a few sample modules) before deciding whether to scale Part 2. |
| **Public Release Cadence** | **Two-stage release**: **`v1.0-std3`** immediately after Phase 1 (locks priority + clean reproducible snapshot), followed by **`v2.0`** after Phases 2–4 (slimmed, Lean 4.37+, modernized). |
| **Deferred Decisions** (revisit at Phase 3/4 entry) | Triple-kernel verification timing (`nanoda` + `lean4lean`), `LICENSE` choice, `leanblueprint` granularity, and paper publication strategy. |

---

## 2. Baseline Diagnosis (Day 0 at True Standard Three)

### 2.1 Six Concrete Blockers for External Verifiers
1. **`codegen/` Self-Containment Gap (P0)**: Active generators for `.gitignore`d manifest families (`lp_m3`, `lp_m25`, `nli_has140`, `nli_ox_compact`, `nli_lp_compact`, `prodcert`) reference author-local paths (`~/c17_backup/...`, `/tmp/<lane>/...`, local `reference/`), and some compact seeds live outside git. A fresh `git clone` cannot currently materialize `.gitignore`d `.lean` certificates.
2. **Toolchain & Entry-Point Drift**: `lean/lean-toolchain` pins `v4.32.2`, while `lean/lakefile.toml` still pins a `v4.36.0` Mathlib revision (`fc4f59e5...`), `lake-manifest.json` is gitignored, and `defaultTargets = ["KeplerText"]` excludes `Kepler.Final`. `Statement.lean:126` still carries an old `:= by sorry`, and `DensityBridge.lean` exports `SAIR` / `lean-eval` statements conditionally rather than unconditionally alongside `the_kepler_conjecture_e2e`.
3. **No Safe Third-Party Verifier**: Raw `lake build` fans out across all cores and OOMs; `make build` exits 1; local `.lake/build` holds ~39.2 GiB of stale `.json`/`.c` IR artifacts alongside ~15 GiB of `.olean`s.
4. **4 Single-File Peak-RAM Outliers**: `Graphs/ArchiveData/Pent` (**20.6 GB RSS / 344.8 MB `.olean`**, computable `def PentData`), `Text/PackingAuto21` (**16.5 GB**), `Nli/Assembly/Nli.lean` (**14.4 GB** / 407 s, 6,200 L / 149 imports), `Text/LocalAuto35` (**10.0 GB**).
5. **75% Legacy `.olean` Whales**: Just 6 early legacy NLI groups account for **10.26 / 13.59 GiB (75%)** of `Kepler.Final` and ~80–100 CPU·h of cold-build cost:
   - `T11Pilot` (`3.78 GiB`)
   - 3 early Ox whales (`Oxn2_i44`, `Oxn1_i7`, `Oxn3i30` — `2.50 GiB`)
   - `T11Pilot755` (`2_2_2` — `1.26 GiB`, **already superseded by our 29-leaf / 45.6 s / 0.4 MB `Has140/Close222`!**)
   - `W1DC` / `Wt0W` (`1.06 GiB`)
   - Early LP-NLI 9 families (`0.94 GiB`)
   - `Interval/Cases` + `CertTM` (`0.72 GiB`, 745 modules — **sole Lean 4.33+ `#13956` recursion-depth blocker**).
6. **Major Structural Win Already Achieved — `LP/M05` Is Obsolete**: Static import-closure audit confirms `M3All19237` has **0** `LP/M05` imports and `M25All462` has only **30** (all from two legacy pilot files: `LpM25SplitPilots.lean` = 29, `PinKit.lean` = 1). Once `Mixed16` lands and those 2 pilot files are detached, the entire 43,561-file `LP/M05` + `U2Asm` + `M25/Pins` + `LPLeaf*` stack (~6.4 GiB / 4.81M generated LOC) drops to 0 refs in `Kepler.Final` — **no `M05 v2` rewrite is required!**

---

## 3. Four-Phase Polishing Roadmap & Quantitative Targets

| Metric | Day 0 (True Std3) | Phase 1 (`v1.0-std3`, Wk 1–2) | Phase 2 (Tier 1 Diet, Wk 3–8) | Phase 3 (4.37+ & Arch, Mo 2–3) | Phase 4 (Community & Paper, Mo 2–4) |
|---|---:|---:|---:|---:|---:|
| **Axioms / Kernels** | Std3 (1 kernel) | Std3 + `leanchecker` + `SafeVerify` | Same | Std3 on **Lean 4.37+** | Multi-kernel (C++, `nanoda` Rust, `lean4lean` — TBD) |
| **Fresh-Clone Reproducible?** | No | **YES (`materialize_certs` + `verify.py`)** | YES (~2× faster) | YES (`lake` + `verify.py`) | YES (+ Docker + Zenodo DOI) |
| **Tracked LOC (`lean/Kepler`)** | ~3.85M | ~3.85M | **~1.3–1.5M (−65%)** | **~1.1–1.3M** | ~1.1–1.3M |
| **`Kepler.Final` `.olean`** | ~15.0 GiB | ~14.5 GiB | **~3.5–4.5 GiB (−72%)** | **~2.0–3.0 GiB** (`module`) | ~2.0–3.0 GiB (+ release cache) |
| **Cold-Build CPU·h** *(excl. Mathlib)* | ~188–230 h | ~188–230 h | **~95–125 h** *(Tier 2 stretch: 65–85 h)* | **~60–90 h** | ~60–90 h |
| **Peak Single-Proc RAM** | 20.6–24.5 GB | 20.6 GB | **≤ 5–6 GB** *(easy bombs fixed; hard ones labeled)* | **≤ 4–5 GB** | ≤ 4–5 GB |

---

### Phase 1 — Credibility Freeze & Third-Party Verification Kit (`v1.0-std3`, Weeks 1–2)
1. **Milestone Tag & Clean Top-Level Entry**:
   - Tag `v1.0-std3` at exact True Standard Three (`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 `native_decide`).
   - Provide a single crystal-clear entry point (`Kepler/Final.lean` / `Kepler/Main.lean`) exporting **unconditional** theorems for all 3 standard formulations: Flyspeck (`the_kepler_conjecture_e2e`), `SAIR/Sphere-Packing-Lean`, and `lean-eval`.
   - Remove the stale `:= by sorry` at `Statement.lean:126`.
2. **P0 `codegen/` Self-Containment & In-Git Compact Seeds**:
   - Eliminate every hardcoded local path (`~/c17_backup/...`, `/tmp/...`, external `reference/`) from all active generators in `codegen/`.
   - Store all compact certificate seeds (JSON / C++ archive inputs) directly in git (compressed/compact, verified ≤ 100 MB budget).
   - Ship 1-command `scripts/materialize_certs.py --verify` that regenerates every `.gitignore`d manifest family and verifies 100% SHA-256 parity on a completely clean `git clone`.
3. **Toolchain Consistency & Bounded-RAM Verifier**:
   - Reconcile `lean/lakefile.toml` with `lean/lean-toolchain` (`v4.32.2`), commit `lean/lake-manifest.json`, and ensure acceptance target `Kepler.Final` is cleanly wired.
   - Ship portable `scripts/verify.py --max-jobs N --max-ram-gb M [--use-prebuilt-cache]` enforcing safe per-process concurrency and RAM budgets on macOS and Linux.
   - Purge ~39.2 GiB of stale `.json`/`.c` IR artifacts from local build caches.
4. **Independent Statement & Axiom Audit**:
   - Run Lean's built-in `leanchecker` plus `SafeVerify`/`Comparator` against a minimal ~40-line standalone `Spec.lean`.
   - Publish a crisp, English-first `README.md` + 5-page referee guide `docs/AUDIT.md` documenting trust base, hardware requirements (including any remaining high-RAM single files), and reproduction steps.

---

### Phase 2 — Tier 1 Core Diet: 75% `.olean` Shrinkage & Easy RAM Fixes (Weeks 3–8)
1. **Instant Wins (~2 days)**:
   - Detach `LpM25SplitPilots.lean` / `PinKit.lean` and retire the obsolete 43,561-file `LP/M05` + `U2Asm` + `M25/Pins` + `LPLeaf*` stack (−6.4 GiB, −5.5M generated LOC; no `M05 v2` rewrite needed).
   - Swap `T11Pilot755` (`2_2_2`, `1.26 GiB` / `6.9 h`) to our already-proved 29-leaf / 45.6 s / 0.4 MB `Has140/Close222`.
2. **Pragmatic RAM Bomb Cleanup (2–3 days)**:
   - **Fix (easy, high ROI)**: Split `Nli/Assembly/Nli.lean` (`14.4 GB` / 407 s) into 6 clean per-family assembly files; refactor `Graphs/ArchiveData/Pent.lean` (`20.6 GB` / `344.8 MB` `.olean`) into chunked `noncomputable`/packed data.
   - **Label (defer unless trivial)**: Document peak RAM requirements for `Text/PackingAuto21` (`16.5 GB`) and `Text/LocalAuto35` (`10.0 GB`) in `docs/AUDIT.md` (they can optionally be split during Phase 3 Text reorganization).
3. **Lean 4.37+ Unblocker (1–1.5 weeks)**:
   - Re-prove and retire all 745 `Interval/Cases` + `CertTM` modules (`0.72 GiB`), eliminating the sole Lean 4.33+ `#13956` recursion-depth blocker.
4. **Legacy NLI Whale Replacement (3–4 weeks)**:
   - Replace `T11Pilot` (`3.78 GiB`), 3 early Ox whales (`2.50 GiB`), `W1DC`/`Wt0W` (`1.06 GiB`), and early LP-NLI 9 families (`0.94 GiB`) with our modern zero-Mathlib `BernPoly` / `Has140` / `OxCompact` / `LpCompact` engines.
   - **Target outcome**: `Kepler.Final` `.olean` drops `~15.0 → ~3.5–4.5 GiB` (−72%), tracked LOC `~3.85M → ~1.3–1.5M` (−65%), cold build `~188–230 → ~95–125 CPU·h`.

#### Backlog (Tier 2 — Recorded for Later, Not Scheduled in Phase 2)
- **Unified `FlatCore (flat56)` Re-Emit & Cleanup of Legacy LP & Earlier Rest/NLI Shards (User-Recorded 2026-12-11)**:
  - For LP: To reach True Standard Three fastest, `lp-flat56-all85-close-w1` reuses already-compiled `CoreL2Plus` `.olean`s from W1 (95 shards) and W2 (58 shards) while compiling all remaining W1/W2/W3 shards with `FlatCore (flat56)` (`7aff1bc84`). After Standard Three, re-emit and recompile those reused W1/W2 (and earlier `W0`) shards under `flat56`.
  - For earlier Rest / residual NLI: While all 36 remaining open `Rest + Tsk` debts are now being closed directly on `flat56` (`rest-flat56-all36-close-w1`), any *earlier already-closed* `Rest` / residual NLI modules still using legacy `CoreL2Plus` (`2^96` `PJet 6`) or pre-Tier-1 engines should also be audited and migrated to `flat56` (or `BernPoly`/`Has140`), retiring older `CoreL2Plus` paths where superseded.
- **Unified `TameTight S7` Backport to Earlier Graph Families & LP Archive (User-Recorded 2026-12-11)**: After reaching True Standard Three (where `S7` is first applied to `Pent M4` for `524 → 80` shards / `20.33 → 3.75 CPU·h`, and `DenseCore` is already switching the full `S7` hLP archive `M3 S7 + M2.5 S7 + Mixed16 2A` in `hlp-densecore-unified-w1`), backport `TameTight S7` to the remaining earlier graph enumeration families (`Tri`, `Quad`, `Hex` Iso-DAG certificates), cutting `Hex` `6.72 → 1.76 CPU·h` and `Quad` `~3.3 → ~0.9 CPU·h`.
- Data/code separation (`ByteArray` / bit-packed `Array Nat` literals) for `ProdCert` (stretch target: cold build `~30–38 CPU·h`).
- Splitting `Text/PackingAuto21` (`16.5 GB`) and `Text/LocalAuto35` (`10.0 GB`) if not already resolved by Phase 3.

---

### Phase 3 — Toolchain Upgrade (Lean 4.37+) & Architecture Modernization (Months 2–3)
1. **Coordinated Lean 4.37.0+ Upgrade**:
   - Move from frozen `v4.32.2` to `v4.37.0+` (post-v4.34 hardened kernel; Text cone 886 modules already proven 4.36-clean in `docs/MIGRATION-436.md`).
   - Adopt Lean 4's graduated **`module` system** (`.olean` / `.olean.private` / `.olean.server` splitting → further reduces `.olean` footprint to `~2.0–3.0 GiB` and cuts incremental rebuild time).
   - Run **`lake shake`** to eliminate all 109 blanket `import Mathlib` files.
2. **Text & NLI Architecture Cleanup**:
   - **Structural Text Refactoring** (1–2 weeks): decouple T3 93 modules into `Defs`/`Proofs` and reorganize flat `*Auto<N>` files into HOL-aligned chapters (`Text/{Hypermap,Fan,Trig,Packing,Local,Tame}/`) without rewriting internal proofs. *(Deeper Mathlib-idiomatic proof rewriting remains optional/long-term.)*
   - Consolidate all active NLI engines cleanly under `lean/Kepler/Nli/Engines/`, retire `TaylorCert` / legacy engines, and delete `lean/legacy/`.
   - Enable GitHub Actions CI (lint, `check_codegen`, `materialize_certs`, incremental checks) and GitHub Releases `.olean` caching.

---

### Phase 4 — Academic & Community Standards (`v2.0`, Months 2–4) *(Specific Choices to Reconfirm With User)*
1. **Multi-Kernel Independent Verification**: Run `leanchecker` (C++), `lean4export` → `nanoda` (Rust), and `lean4lean` (Lean self-hosted kernel) on the slimmed `v2.0` tree.
2. **Documentation & Blueprint**: Deploy `leanblueprint` (bridging Hales's *Dense Sphere Packings* via `docs/text-hol-index.tsv`) + `doc-gen4` API docs on GitHub Pages.
3. **Ecosystem & Upstreaming**: Connect unconditional $d=3$ proof with `SAIR/Sphere-Packing-Lean` ($d=8, 24$), `lean-eval`, and Google DeepMind `Formal Conjectures`; consider upstreaming reusable libraries (`BernPoly`, `M3CheckCore`, Schläfli/Padé bounds).
4. **Archival & Publication**: Add `LICENSE`, `CITATION.cff`, companion paper (venue TBD), and permanent **Zenodo DOI** artifact bundle (git repo + seeds + Dockerfile + `verify.py` + kernel verification logs).

---

## 4. Kepler 2.0 Algorithmic & Mathematical Simplification Pilots (Post-2014 Advances)

> **Evidence Base**: `~/c17_backup/lane_snapshots/kepler-modern-math-scout-w1/REPORT.md` (2012–2026 sphere-packing & formalization survey).
> **Reality Check (Tier C — Open Math, Not Targeted)**: Global 2-point Cohn–Elkies LP (`~0.77978`, Rupert Li 2024) and 3-point/$k$-point SDP (`0.77308`, Cohn–de Laat–Salmon 2022) remain strictly above $\Delta_3 = \pi/\sqrt{18} \approx 0.74048$; Marchal cells (2011) remain the cleanest known spatial partition (Hales 2024).
> **User Scope Priority**: Try Pilots 1–4 in order of immediate skip/diet payoff; defer **Text-side deep mathematical rewrites** (`local`/`packing`/`hypermap`) until after Phase 3 Part 1 structural cleanup.

| Priority | Pilot | Target & Mechanism | Potential Payoff | Scheduling Window |
| :---: | :--- | :--- | :--- | :--- |
| **P1** | **Pilot 3a — Master Polynomial Envelopes for LP Cuts** (+ 3b SOCP on `Mixed16`) | Completed (`kepler2-pilot3a-lp-envelopes-w1`, verdict **`PILOT3A-V2-ONLY`**): 6 deg-5 $\cos(\mathrm{dihY})$ envelopes (`48.6×` sharper than direct `dihY`) cover `58/97` (`85.5%` `dihY`), collapsing `127 → ~53–75` **if** paired with a `v2.0` SOS/high-order backend (2nd-order `K2T` hits $O(\varepsilon^{-2})$ wall). Bonus: `nliLp_5451229371` quadratic-concavity shift cuts `3,079 → 1,610 L` (`1.91×`). Pilot 3b proved `taum` is a saddle surface so global convex SOCP gives `0` gain (needs sparse chordal deg-2 Moment/SDP). | `v2.0` LP `127 → ~53` (needs SOS backend below); `−1,469 L` bonus usable in `LP W3`. | **Completed (0-Lean); `v2.0` SOS roadmap below** |
| **P2** | **Pilot 1 — Parametric Quadratic `OXLZLEZ` Collapse (`230 → 4`)** | Completed (`kepler2-pilot1-ox-quad-w1`, verdict **`PILOT1-DROPIN-230-GO`**): 0-`atan`, 0-`sqrt` 2nd-order Euclidean Schläfli wing concavity collapses 6D→2D/1D, and 4 Master Parametric Theorems (`M1..M4`) derive ALL `230/230` verbatim `nliOx3q1h_*` (`1.00` leaf/corner 2D `BernPoly`, **0 Text edits!**). | Deletes `2.63 GiB` Ox forest → `~45–60 MiB` (`45×–60×` smaller, `~2.5–2.9 CPU·h` with `PJet 2`). | **In Flight (`pilot1-ox-4masters-close-w1`)** |
| **P3** | **Pilot 2 — Tighter `tame` Local Vertex Bounds (`19,715 → 3,011`, `S7`)** | **100% FULL `S7` Bridge Complete (`pilot2-s7-tametight-bridge-w1`, 0 new NLI, 0 edits to `Tame`/`TextCapstone`)**: pure-additive `Kepler/Graphs/TameTight/` + `Kepler/Text/Tame/Tight/` (`textCapstoneTight` + 235 `decide +kernel` vertex-star Farkas certs) + `gen_isodag_v2_s7.cc` (110 files, 80 shards). | Cuts `Pent M4` `524 → 80` shards (`20.33 → 3.75 CPU·h`, immediate Std3 win); post-Std3 backport to `Tri`/`Quad`/`Hex` & `M3`/`M25` cuts Archive `19,715 → 3,011` (`−84.7%`) and total `39.39 → 7.13 CPU·h` (`5.52×`). | **Bridge Landing Now → 80-Shard `PentIsoCertS7` Next; Backport Recorded in Tier 2** |
| **P4** | **Pilot 4 — `LeanSMS` + `PBLean` SAT/PB Graph Enumeration** | Tame graphs have `13 ≤ |V| ≤ 15` (`≤ 105` edge vars) and `tame13a` is natively pseudo-Boolean. Benchmark `LeanSMS` + `PBLean` (`arXiv:2602.08692`) VeriPB trace size & pure-kernel checking on `Quad` (1,253 graphs). | Potential `v2.0` replacement for `next_tame` Iso-DAG + 400 KB AFP graph-generation invariants (pure-kernel std3 required). | **Post-`v1.0-std3` (`v2.0` R&D, ~1 day)** |
| **Later** | **Text-Side Conceptual Shortcuts** | Mathlib 4 `MeasureTheory`/`Convex` for `packing`, Gonthier-style combinatorial hypermaps for `hypermap`/`planarity`, spherical convexity + Schläfli/KKT for `LocalFan`. | `2.5×–3.5×` Text LOC reduction (`612k → ~180k–240k`). | **Deferred** (after Phase 3 Part 1 structural cleanup & small-module Part 2 pilot) |

### 4.1 `v2.0` Rational SOS / High-Order Polynomial Envelope Roadmap (Post-Lean 4.37+)
Because 6-variable deg-6 dense polynomials have 924 monomials, a heavy generic 6D high-order Taylor Model in pure kernel is unlikely to beat L2+; instead, any `v2.0` follow-up to `Pilot 3a` will follow a lean **Rational SOS-first** 3-step plan (evaluated only **after** Phase 3 upgrades to Lean 4.37+):
1. **`M0` (0-Lean Feasibility)**: Test offline SDP → exact rational Putinar SOS decomposition $P(x) - \sum s_i g_i = v^T L D L^T v$ (combined with `Pilot 3a`'s 3D factored $\sqrt{u}$ master envelope of only 11 orbits) to certify the 6 deg-5 $\cos(\mathrm{dihY})$ master envelopes with 0 or minimal subdivision — kernel verification reduces to exact polynomial identity + $D > 0$, ~10× simpler than generic 6D Taylor models.
2. **`M1` (Lean 4.37+ Prototype)**: Implement ~300 lines of zero-Mathlib `Kepler/Nli/Engines/SosCert/` (reusing `BernPoly` & `Dual-Cholesky` primitives) and measure real cold-build time on the 6 `cos(dihY)` master envelopes.
3. **`M2` (ROI Gate)**: Replace `LP W1/W2/W3` (`~25 CPU·h`) **only if** `M1` proves `> 3×` net cold-build speedup (`< 5–8 CPU·h`, `< 30 MB` `.olean`); otherwise keep the already-fast `LpCompact` L2+ stack.

