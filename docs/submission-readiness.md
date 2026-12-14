# Public Lean Evaluation & Formalization Submission Readiness

> **Created:** 2026-12-14 (immediately following True Standard Three milestone `bd14a8c26`).
> **Companion roadmap:** [`docs/polishing-roadmap.md`](polishing-roadmap.md) (Stages 1–5).

## 1. Executive Summary

With commit `bd14a8c26` (`2026-12-14`), our end-to-end formalization of the Kepler Conjecture has passed the **foundational mathematical bar** required by every major Lean 4 benchmark and formalization platform:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Zero `sorryAx`**, **zero `Lean.ofReduceBool` / `native_decide`**, **zero custom or cross-prover axioms**.
- **3-in-1 statement coverage** proved under Standard Three:
  1. **Flyspeck counting formulation**: `Kepler.the_kepler_conjecture_e2e` ([`lean/Kepler/Final.lean`](../lean/Kepler/Final.lean))
  2. **Caltech × SAIR Mathathon P15 / `Sphere-Packing-Lean` (`ENNReal`)**: `SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)` (including unconditional FCC lower bound, [`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean))
  3. **`lean-eval` (`ℝ`)**: `Δ 3 = Real.pi / Real.sqrt 18` ([`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean))

What remains before clean third-party submission is **purely packaging, reproducibility, toolchain alignment, and resource-envelope engineering** — tracked across Stages 1–4 of [`docs/polishing-roadmap.md`](polishing-roadmap.md).

---

## 2. Platform-by-Platform Audit & Readiness Matrix

| Platform | Target Statement / Scope | Core Acceptance Rules | Current Readiness | Concrete Engineering Gaps to Close |
|---|---|---|---|---|
| **1. Caltech × SAIR Mathathon (P15)** (`competition.sair.foundation`, Round 2 deadline **2027-01-31**) | **`Mathathon.P15.kepler`**: `SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)` | Standard Three (0 `sorry`, 0 `native_decide`, 0 custom axioms); public webpage/writeup + Git repo + LLM logs; asynchronous judge verification in pinned toolchain | **~90% Ready (Target #1 — Immediate!)** | 1. Export **unconditional** `Kepler.spherePackingConstant_three_eq` & `Kepler.leanEval_delta_three_eq` directly in `Kepler.Final` + delete `Statement.lean:126` placeholder `sorry`<br>2. Pin `lean/lakefile.toml` (`v4.32.2`) + commit `lean/lake-manifest.json`<br>3. Complete Stage 1 legacy cleanup & register all active codegen families in `scripts/materialize_certs.py --verify` (clean-clone reproducibility)<br>4. Run `leanchecker` + `SafeVerify` against standalone ~40-line `Spec.lean`, publish `docs/AUDIT.md` & public showcase page, and verify thin adapter against SAIR's exact `MathathonProblems/P15_Kepler.lean` revision |
| **2. `leanprover/lean-eval` & `openchallengelist.com`** (Lean FRO, curated by Kim Morrison) | **Kepler Conjecture track**: `Δ 3 = Real.pi / Real.sqrt 18` | Automated **Comparator**: exact match to upstream statement, Standard Three (0 `sorry`, 0 `native_decide`), reproducible fresh-clone build under `lean-eval`'s pinned Lean/Mathlib toolchain | **Needs Stage 2 + Stage 4 Toolchain Alignment (Target #2)** | 1. All Stage 2 items above (unconditional export + clean-clone `materialize_certs.py` + `verify.py`)<br>2. Align Lean/Mathlib version to `lean-eval`'s pinned toolchain (coordinated in Stage 4 **Lean 4.37+** upgrade)<br>3. Eliminate all single-file RAM bombs (`Nli.lean` 14.4 GB, `ArchiveData/Pent.lean` 20.6 GB, plus `PackingAuto21` 16.5 GB and `LocalAuto35` 10.0 GB) so standard cloud evaluation runners do not OOM |
| **3. `Prove2Me` (`prove2.me`)** | Multi-file Mission / DAG (`Definitions/`, `Theorems/`, `Solutions/`) | Strict platform `lean-toolchain` & exact `mathlib_rev` pinning; `autoImplicit := false`; Standard Three; **120–300 s server-side verification timeout per submission node** | **Requires DAG Mission Upload (Target #3)** | 1. Cannot submit as a single monolithic file (total cold build ~30–38 CPU·h > 300 s)<br>2. Must upload as a **multi-node DAG Mission** (via `prove2me_workspace`), ensuring **every individual shard/module compiles in < 180 s** (our sharded architecture already fits well, except a handful of slow modules that need splitting)<br>3. Align `mathlib_rev` and enforce `autoImplicit := false` |
| **4. `Left to Solve` (`lefttosolve.com` / `lefttosolve2/open-math-agents`)** | Primarily **open problems & conjectures** (Formal Conjectures, OEIS, Erdős, Clay) | GitHub PR verified by automated CI: Standard Three, 0 `sorry`/`native_decide`, **strict ~30-minute CI wall-clock window** and runner RAM caps | **Not suited for full cold-from-scratch CI check** | 1. Even after Stage 1 polish (`~30–38 CPU·h`), cold compilation on a 4-core GitHub runner takes ~8–10 h (≫ 30 min window) unless submitted as incremental reductions or backed by prebuilt `.olean` caches<br>2. Verify whether Kepler (already solved classically & in Flyspeck) is listed as an active target vs. open higher-dimensional sphere-packing problems |
| **5. `Sphere-Packing-Lean` (`thefundamentaltheor3m/Sphere-Packing-Lean`) & Community Release** | $d=8, 24$ already formalized; our $d=3$ completes all known sharp dimensions $\{1, 2, 3, 8, 24\}$ | `sorry`-free, `lake`-buildable, aligned Mathlib & `SpherePacking` definitions | **Stage 2 for announcement; Stage 4 for downstream integration** | 1. Tag `v1.0-std3` after Stage 2 (`leanchecker` + `SafeVerify` + `docs/AUDIT.md`) for Lean Zulip `#announce` & community review<br>2. Align `SpherePacking` definitions & Lean 4.37+ toolchain in Stage 4–5 (PR U05) + Zenodo DOI + triple-kernel audit (`leanchecker` + `nanoda` + `lean4lean`) |

---

## 3. Target #1 Execution Checklist (`v1.0-std3` → SAIR Mathathon P15 Ready)

The fastest, highest-impact submission path is **Target #1 (SAIR Mathathon P15 + `v1.0-std3` public release)**, followed by **Target #2 (`lean-eval` / `openchallengelist.com`)** after Stage 4's Lean 4.37+ upgrade.

### Phase A — Unconditional 3-in-1 Entry & Zero-Sorry Surface (Done / In Progress)
- [x] Export unconditional 3-in-1 theorems directly in [`lean/Kepler/Final.lean`](../lean/Kepler/Final.lean):
  - `Kepler.the_kepler_conjecture_e2e` & `Kepler.the_kepler_conjecture` (Flyspeck)
  - `Kepler.spherePackingConstant_three_eq` (SAIR Mathathon P15 / `Sphere-Packing-Lean`)
  - `Kepler.leanEval_delta_three_eq` (`lean-eval`)
- [x] Update [`lean/scripts/AxiomAudit.lean`](../lean/scripts/AxiomAudit.lean) to audit all 3 unconditional theorems (all `[propext, Classical.choice, Quot.sound]`).
- [x] Eliminate `lean/Kepler/Statement.lean:126` placeholder `sorry` (`theorem the_kepler_conjecture ... := by sorry` → `def TheKeplerConjectureStmt : Prop := ...`), verifying zero downstream breakage.
- [ ] Align `lean/lakefile.toml` (`rev = "v4.32.2"`) and commit `lean/lake-manifest.json` (un-ignored in `.gitignore`) after verifying `.lake/packages/mathlib` clean-clone alignment.

### Phase B — Stage 1 Polish Completion & Clean-Clone Reproducibility
- [ ] Land active Stage 1 lanes: `polish-s1-nli-unified-swap-w1` (6-file `Nli.lean` split + all-5 diet/masters swap + mass ~4,000-file legacy NLI purge), `polish-s1-lp-backport1-flat56-w1` (144 reused LP shards → `flat56`), `kepler2-staticpeel-hex-pent-s7-w1` (`Hex+Pent S7` StaticPeel).
- [ ] Split `lean/Kepler/Graphs/ArchiveData/Pent.lean` (`20.6 GB → ≤ 2 GB`).
- [ ] Register all active certificate manifests & in-git compact seeds (`≤ 100 MB`) in `scripts/materialize_certs.py`, and pass end-to-end `materialize_certs.py --verify` + `scripts/verify.py` + `scripts/check_codegen.py` + `make acceptance-check`.

### Phase C — Independent Verification & Submission Package (`v1.0-std3`)
- [ ] Create minimal standalone ~40-line `Spec.lean` matching `Mathathon.P15.kepler`, `lean-eval`, and Flyspeck statements; run **`leanchecker`** + **`SafeVerify`**.
- [ ] Write 5-page referee & reproduction guide [`docs/AUDIT.md`](AUDIT.md) (exact cold-build CPU·h, peak RAM per module, trust base, 1-command verification).
- [ ] Sync [`docs/priority-queue.md`](priority-queue.md), tag **`v1.0-std3`**, and prepare SAIR Mathathon P15 submission repo/webpage + thin adapter matching `MathathonProblems/P15_Kepler.lean`.

### Phase D — Target #2 (`lean-eval`) & Target #3 (`Prove2Me`) Readiness (Stage 4–5)
- [ ] Upgrade toolchain to **Lean 4.37+** (aligning with `lean-eval`'s pinned Mathlib) + `module` + `lake shake`.
- [ ] Split `PackingAuto21.lean` (`16.5 GB`) and `LocalAuto35.lean` (`10.0 GB`) plus any module compiling > 180 s (satisfies both `lean-eval` cloud runner RAM and `Prove2Me` per-node 300 s cap).
- [ ] Execute **Stage 5 triple-kernel audit** (`leanchecker` C++ + `nanoda` Rust + `lean4lean`), add `LICENSE`, `CITATION.cff`, `leanblueprint`, and Zenodo DOI, and tag **`v2.0`**.
