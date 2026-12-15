# Independent Audit & Reproducibility Dossier (`v1.0-std3` / SAIR Mathathon P15)

> **Audited Base Commit**: `fd0610885` (Post-Extinction: `0` `TaylorSecond`, `0` `TaylorCert`, `0` `LocalConcl`, `0` `LocalAuto11..38`, `0` `CellSound`, `0` `M05/T*`)
> **Toolchain**: `leanprover/lean4:v4.32.2` + pinned `mathlib@v4.32.2` (`905b95818eb32af7874a58b427f50c1711a5e96c`, committed in `lean/lake-manifest.json`)
> **External Benchmarks**: Flyspeck (`1ce0353`), **Caltech × SAIR Mathathon P15 (`Sphere-Packing-Lean`)**, **`lean-eval`**

---

## 1. Executive Attestation & Trusted Computing Base (TCB)

The full end-to-end formal proof of the **Kepler Conjecture** in `lean/Kepler/Final.lean` (re-exported in `lean/Kepler/Spec.lean` once landed by Stage 2 Lean lane) is verified in a **single Lean 4 kernel** under **True Standard Three**:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.the_kepler_conjecture
-- 'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### TCB Audit Checklist

| TCB Property | Status (`fd0610885`) | Verification Method |
|---|---|---|
| **Standard Axioms Only** | `propext`, `Classical.choice`, `Quot.sound` ONLY | Live `#print axioms` on all 4 root theorems (`lean/Kepler/Final.lean`, `lean/scripts/AxiomAudit.lean`) |
| **Zero `sorryAx` / `admit`** | **0** across all `801` tracked `lean/Kepler/**/*.lean` & `Kepler.Final` closure | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`)** | **0** (all 585 historical graph shards replaced by pure-kernel `StaticPeel`/`StaticCert` Iso-DAG) | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero Custom / Cross-Prover Axioms** | **0** (single Lean 4 prover; no Isabelle cross-prover import axiom) | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero `unsafe` / `implemented_by` / `@[extern]` Soundness Escapes** | **0** across all `801` tracked `lean/Kepler/**/*.lean` | `scripts/check_antipatterns.py` (`0` violations) + bare-kernel `leanchecker` replay |
| **Untrusted External Generators** | Generators & solvers (Python / C / C++17 / GLPK) are **100% outside TCB** | Lean's kernel re-checks every emitted certificate via `decide +kernel` / `rfl` / soundness theorems |
| **Independent Bare-Kernel `.olean` Replay** | `[PENDING_REPLAY]` (`4,367` modules in `Kepler.Final`; 6-slot runner dry-run verified with `5` auto-isolated prefix collisions) | `python3 scripts/run_leanchecker.py --max-workers 6 --resume` (`Lean.Environment.replay`) |

### Comparison with Original Flyspeck (Hales et al., 2014 / *Forum Math. Pi* 2017)

| Property | Original Flyspeck (2014) | This Lean 4 Proof (`fd0610885` / `v1.0-std3`, 2026) |
|---|---|---|
| Proof assistant(s) | Two provers (HOL Light + Isabelle/HOL) with external cross-prover assumption `import_tame_classification` | **Single prover (Lean 4 + Mathlib)**, zero cross-prover axioms |
| Tame graph enumeration | Isabelle `by eval` (SML codegen evaluation; `19,715` tame graphs) | **Pure-kernel `decide +kernel`** `StaticPeel` Iso-DAG + `TameTight S7` (`3,129` graphs, `6.3×` fewer; `1,953` zero-Mathlib shards) |
| Linear programming (`hLP`) | ~50k LPs in HOL Light (~30–100+ CPU·h) | Zero-Mathlib **`DenseCore`** exact integer Farkas checker (`3,129` `S7` graphs / `8,603` leaves, **`2.87 CPU·h`**) |
| Nonlinear inequalities (`NLI`) | Uniform 1st-order Taylor intervals (~5,000 CPU·h) | Multi-paradigm pure-kernel stack (`BernPoly`, `FlatCore`/`FlatJet56`, `FermatPoly`, `FhbM0Core`, `Has140`, Parametric Masters, `QuadDirect`, `PentHexDirect`) |
| Legacy surface | — | **0** `TaylorSecond`, **0** `TaylorCert`, **0** `LocalConcl`, **0** `LocalAuto11..38`, **0** `CellSound`, **0** `M05/T*` |
| Compiled `.olean` footprint (excl. Mathlib) | — | **`3.61 GiB`** (`Kepler/**/*.olean`, `4,375` files; `3.78 GiB` total incl. top-level `Lp*.olean`) |

---

## 2. Statement Fidelity (3-in-1 Audit)

1. **Flyspeck Counting Statement (`Kepler.the_kepler_conjecture_e2e`)**:
   - Fully unfolded using **only Mathlib primitives** (`EuclideanSpace ℝ (Fin 3)`, `dist`, `Metric.ball`, `Set.ncard`, `Real.pi`, `Real.sqrt 18`):
     ```lean
     ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
       (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
       ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
         ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
           Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2
     ```
   - Item-by-item correspondence with `reference/flyspeck` (`1ce0353`, `text_formalization/general/the_main_statement.hl:19-24`) is audited in [`docs/statement-fidelity.md`](statement-fidelity.md), including the unconditional finiteness lemma `Kepler.Packing.finite_inter_ball` eliminating any `Set.ncard`-on-infinite-set degeneracy.
2. **SAIR Mathathon P15 / `Sphere-Packing-Lean` (`Kepler.spherePackingConstant_three_eq`)**:
   - Proves `SpherePackingBridge.SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)` (`lean/Kepler/DensityBridge.lean`).
   - Combines the upper bound from `the_kepler_conjecture_e2e` (via scaling invariance of `SpherePacking 3`) with an **unconditional FCC lattice lower bound** (`fcc_density_ge`) proved directly via elementary brick-covering without extra lattice axioms.
3. **`lean-eval` (`Kepler.leanEval_delta_three_eq`)**:
   - Proves `LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18` directly from `the_kepler_conjecture_e2e` + `fcc_density_ge`.

---

## 3. Clean-Clone 100% Deterministic Reproduction

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.32.2` from `lean/lean-toolchain`)
- Python `>= 3.11` (stdlib only — zero pip dependencies)
- C / C++17 compiler (`clang`/`clang++` or `gcc`/`g++`) + **GLPK** (`brew install glpk` on macOS / `apt install libglpk-dev` on Ubuntu/Debian) for regenerating `StaticPeel` and `PentHexDirect` certificate shards
- Recommended hardware: `>= 16 GiB` RAM (32–36 GiB for 4–6 concurrent workers), ~20 GiB free disk (including Mathlib `.olean` cache)

### Step-by-Step Verification Protocol

```bash
# 1. Clone and check out the release commit/tag
git clone <REPO_URL> kepler-conjecture-lean4
cd kepler-conjecture-lean4

# 2. Fetch prebuilt v4.32.2 Mathlib .olean cache (deterministic via committed lean/lake-manifest.json)
(cd lean && lake exe cache get)

# 3. Materialize ALL 24 active gitignored certificate families from compact in-git seeds (39.3 MiB total)
#    and verify 100% bit-for-bit SHA-256 compliance against every manifest*.sha256 (~2m 45s on Apple Silicon)
python3 scripts/materialize_certs.py --all --verify

# 4. Run all 3 static governance & trust-hygiene gates (0 Lean, < 2s)
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 5. Compile the complete Kepler.Final DAG (4,367 modules) under bounded RAM & run Standard-Three axiom gate
#    (NOTE: do NOT run raw `lake build`, which spawns unrestricted workers and can OOM 32 GiB machines)
python3 scripts/verify.py --max-jobs 4 --max-ram-gb 24 --check-axioms \
  --theorem Kepler.the_kepler_conjecture_e2e \
  --theorem Kepler.the_kepler_conjecture \
  --theorem Kepler.spherePackingConstant_three_eq \
  --theorem Kepler.leanEval_delta_three_eq \
  --log-tsv verify_build.tsv

# 6. Independent bare-kernel replay of 100% of Kepler.Final .olean modules via leanchecker
python3 scripts/run_leanchecker.py --max-workers 6 --max-ram-gb 24 --resume \
  --state-file leanchecker_state.json \
  --progress-jsonl leanchecker_progress.jsonl \
  --report-tsv leanchecker_report.tsv \
  --report-json leanchecker_summary.json
```

---

## 4. Certificate Seed Inventory (100% In-Git, `39.3 MiB` Budget)

All `3,575` `.gitignore`d Lean certificate shards in `Kepler.Final` are regenerated offline by `scripts/materialize_certs.py --all --verify` from compact in-git seeds (`39.3 MiB` deduplicated total across `24` active families — **`39.3%` of the `100 MiB` budget**, `2.5×` headroom, zero external clones or network access):

| Pillar | Family | Generator | In-Git Seed Size | Manifest Entries | Clean-Clone Time | Manifest |
|---|---|---|---:|---:|---:|---|
| Graphs | `graphs_static_peel_s7` | `codegen/static_peel/gen_static_peel_cert.cc` | `309.2 KiB` | `589` | `18.2s` | `codegen/static_peel/manifest_tri_quad_static_s7.sha256` |
| Graphs | `graphs_static_peel_hex_s7` | `codegen/static_peel/{gen_arch_trees.py,gen_static_peel_cert.cc}` | `555.4 KiB` | `417` | `11.8s` | `codegen/static_peel/manifest_hex_static_s7.sha256` |
| Graphs | `graphs_static_peel_pent_s7` | `codegen/static_peel/{gen_arch_trees.py,gen_static_peel_cert.cc}` | `3.7 MiB` | `947` | `28.8s` | `codegen/static_peel/manifest_pent_static_s7.sha256` |
| hLP | `lp_densecore_s7` | `codegen/lp_densecore/gen_dense_fleet.py` | `28.3 MiB` | `282` | `37.5s` | `codegen/lp_densecore/manifest_dense_s7.sha256` |
| NLI | `nli_has140` | `codegen/nli_has140/emit_has140.py` | `26.9 KiB` | `18` | `8.1s` | `codegen/nli_has140/manifest_has140.sha256` |
| NLI | `nli_has140_has1` | `codegen/nli_has140/emit_has140_has1.py` | `19.6 KiB` *(shared)* | `15` | `4.4s` | `codegen/nli_has140/manifest_has140_has1.sha256` |
| NLI | `nli_t11_direct` | `codegen/nli_t11_direct/gen_all.py` | `60.1 KiB` | `121` | `32.0s` | `codegen/nli_t11_direct/manifest_t11_direct.sha256` |
| NLI | `nli_ox_4masters` | `codegen/nli_ox_4masters/emit_ox_4masters.py` | `1.2 MiB` | `151` | `0.5s` | `codegen/nli_ox_4masters/manifest_ox_4masters.sha256` |
| NLI | `nli_tier1_diet` | `codegen/nli_tier1_diet/emit_*.py` | `222.4 KiB` | `72` *(54 ign + 18 trk)* | `0.4s` | `codegen/nli_tier1_diet/manifest_tier1_diet.sha256` |
| NLI | `nli_tier1_w64b5b` | `codegen/nli_tier1_w64b5b/{emit_w6,emit_w4b_w5b}.py` | `651.7 KiB` | `47` | `0.3s` | `codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256` |
| NLI | `nli_masters_rest_t11` | `codegen/nli_masters/emit_all.py` | `883.7 KiB` | `83` | `0.5s` | `codegen/nli_masters/manifest_nli_masters.sha256` |
| NLI | `nli_backport3` | `codegen/nli_backport3/emit_*.py` | `1.1 MiB` | `17` | `0.5s` | `codegen/nli_backport3/manifest_backport3.sha256` |
| NLI | `nli_tsk_cell3` | `codegen/nli_tsk_cell3/emit_tsk_cell3.py` | `58.8 KiB` | `26` | `0.2s` | `codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256` |
| NLI | `nli_lp_w1` / `w2` / `w3` | `codegen/nli_lp_compact/emit_lp_l2plus.py` | `1.4 MiB` *(shared)* | `52 + 78 + 49 = 179` | `3.0s` | `codegen/nli_lp_compact/manifest_lp_w{1,2,3}.sha256` |
| NLI | `nli_lp_fermat_r3` | `codegen/nli_lp_compact/emit_fermat_poly.py` | `20.9 KiB` | `21` | `0.1s` | `codegen/nli_lp_compact/manifest_lp_r3.sha256` |
| NLI | `nli_lp_fermat_nextwave` | `codegen/nli_lp_compact/emit_fermat_poly.py` | `3.8 KiB` | `3` | `0.1s` | `codegen/nli_lp_compact/manifest_lp_nextwave.sha256` |
| NLI | `nli_lp_w3_7863_fermat` | `codegen/nli_lp_compact/emit_fermat_poly.py` | `4.0 KiB` | `2` | `0.1s` | `codegen/nli_lp_compact/manifest_lp_w3_7863_fermat.sha256` |
| NLI | `nli_lp_w3_7863_flat56` | `codegen/nli_lp_compact/emit_w3_7863_y4_3.py` | `75.3 KiB` | `19` | `0.1s` | `codegen/nli_lp_compact/manifest_lp_w3_7863_flat56.sha256` |
| NLI | `nli_rest_compact` | `codegen/nli_rest_compact/emit_rest_all36.py` | `197.4 KiB` | `153` | `9.4s` | `codegen/nli_rest_compact/manifest_rest_all36.sha256` |
| NLI | `nli_rest_fhb_m0` | `codegen/nli_rest_compact/emit_fhb_m0.py` | `131.1 KiB` | `26` | `0.1s` | `codegen/nli_rest_compact/manifest_fhb_m0.sha256` |
| Local | `local_quad_direct` | `codegen/quad_direct/emit_quad_direct.py` | `425.4 KiB` | `90` | `0.4s` | `codegen/quad_direct/manifest_quad_direct.sha256` |
| Local | `penthex_direct` | `codegen/penthex_direct/emit_penthex_direct.py` | `56.3 KiB` | `315` | `8.4s` | `codegen/penthex_direct/manifest_penthex_direct.sha256` |
| **Total** | **24 active families** | **Offline Python + C/C++17/GLPK** | **`39.3 MiB`** *(dedup)* | **`3,593`** (`3,575` ign + `18` trk) | **`165.0s`** (`2m 45s`) | **100% SHA-256 PASS (`0` mismatches)** |

---

## 5. Measured Post-Extinction Baseline (`fd0610885`) & Release Gates

| Metric | Measured Value (`fd0610885`) |
|---|---|
| Audited commit SHA | `fd0610885623e2b39863405b03137ef6a80f44fa` |
| Tracked `lean/Kepler*.lean` (`Kepler.lean` + `Kepler/**`) | **`802` files**, **`478,464` LOC** |
| `Kepler.Final` DAG total modules (`tracked / generated`) | **`4,367` total** = **`792` tracked** (`484,411` LOC, incl. `20` top-level `Lp*.lean`) + **`3,575` generated** (`1,356,735` LOC) = **`1,841,146` total LOC** (depth `86`) |
| Legacy extinction status (`lean/Kepler/`) | **`0` `TaylorSecond`**, **`0` `TaylorCert`**, **`0` `LocalConcl`**, **`0` `LocalAuto11..38`**, **`0` `CellSound`**, **`0` `M05/T*`** |
| Compiled `.olean` disk size (excl. Mathlib) | **`3.61 GiB`** (`Kepler/**/*.olean`, `4,375` files) / **`3.78 GiB`** (total `4,470` `.olean`s) |
| Registered codegen families (`codegen/REGISTRY.tsv`) | **`58` families** (`scripts/check_codegen.py`: **PASS**, `0` failures) |
| Pristine clean-clone `materialize_certs.py --all --verify` | **`3,593 / 3,593` (100% SHA-256 PASS)** in **`165.0s` (`2m 45s`)**, **`0` missing `Kepler.Final` sources**, **`0` dirty tracked files**, `shasum -a 256 -c` **24/24 PASS** |
| `scripts/check_antipatterns.py` (`801` tracked `lean/Kepler/**/*.lean`) | **PASS (`0` violations)**: `0` forbidden trust tokens, `0` stray `-/`, `0` author-local paths |
| `scripts/check_acceptance_targets.py` | **PASS (`0` failures)** (`Kepler.Final = 4,367`, `TextCapstone = 615`) |
| `#print axioms` on all 4 root theorems (`Kepler.Final`) | `[propext, Classical.choice, Quot.sound]` (4/4 exact) |
| `scripts/run_leanchecker.py --max-workers 6` full-DAG bare-kernel replay | **`[PENDING_REPLAY]`** *(dry-run verified: `4,367` DAG modules, `5` prefix-colliding modules auto-isolated; live 6-slot replay runs immediately after Stage 2 Lean lane `S2-A` lands)* |

### Independent Multi-Kernel Roadmap (Stage 5)
`scripts/run_leanchecker.py` accepts `--checker-bin <path>`, making it drop-in compatible with external Lean 4 kernels sharing `leanchecker`'s CLI (such as `lean4lean`) once the repository upgrades to Lean `4.37+` in Stage 4, followed by independent Rust (`nanoda_lib`) kernel verification.
