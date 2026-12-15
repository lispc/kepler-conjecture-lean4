# The Kepler Conjecture, Re-Proven in Lean 4

[中文版 README](README.zh.md)

An end-to-end formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib**,
rebuilt from the ground up with a certificate-based computation paradigm:

> The supremum of the density of congruent sphere packings in Euclidean 3-space
> is **π / √18 ≈ 0.74048**.

**Milestone (`v1.0-std3`, `c749be94c`): True Standard Three + 100% Legacy Extinction + Clean-Clone Reproducibility!**
The full end-to-end theorem `Kepler.the_kepler_conjecture_e2e` (`lean/Kepler/Final.lean`)
and standalone specification entrypoint [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean)
have been verified in Lean 4's kernel with **zero `sorryAx`**, **zero `native_decide`**,
and **zero custom axioms** (`791` tracked live Lean files / `479,649` LOC;
`4,367`-module `Kepler.Final` closure + `Kepler.Spec` = `791` tracked + `3,575` materialized shards;
`3.61 GiB` `.olean` footprint; `0` `TaylorSecond`/`TaylorCert`/`LocalConcl`/`LocalAuto11..38`):

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The mathematical blueprint is Hales' *Dense Sphere Packings* (Cambridge, 2012),
with the original Flyspeck project (HOL Light / Isabelle, 2014) used as a read-only
reference. Every computational claim (tame graph enumeration, linear programs,
nonlinear inequalities) is verified by a **small kernel-sound checker** inside a
single Lean 4 kernel; no external generator, solver, or second proof assistant is trusted.

## Comparison: Original Flyspeck (HOL Light / Isabelle) vs. This Lean 4 Proof

| Dimension | Original Flyspeck (Hales et al., 2014 / *Forum Math. Pi* 2017) | This Lean 4 Proof (`kepler-conjecture-lean4`, 2026) |
|---|---|---|
| **Proof Assistant & Architecture** | Split across **two** provers: **HOL Light** (text, LP, NLI) + **Isabelle/HOL** (tame graph enumeration `Flyspeck-Tame`) | **Single unified prover (Lean 4 + Mathlib)** covering all 4 pillars (Text, Graphs, LP, NLI) + 3-in-1 external statement bridges |
| **Soundness / TCB Assumptions** | • HOL Light OCaml kernel + Isabelle/HOL kernel<br>• **Cross-prover interface assumption**: Isabelle's tame-graph classification is imported into HOL Light as an external assumption (`import_tame_classification`)<br>• Isabelle archive checking relies on reflection / SML code evaluation | • **Single Lean 4 kernel** (`[propext, Classical.choice, Quot.sound]`)<br>• **Zero `sorryAx`**, **zero `native_decide` (`Lean.ofReduceBool`)**, **zero custom or cross-prover axioms**<br>• Planned Stage 5 triple-kernel audit (`leanchecker` C++ + `nanoda` Rust + `lean4lean`) |
| **Codebase Size (LOC)** | • **~701.6k LOC** hand-written formal proof (`~686.4k` LOC HOL Light `.hl` across `403` core files: `text_formalization` `620.0k` + `formal_ineqs` `43.3k` + `formal_lp` `21.2k` + `formal_graph` `1.9k`; plus `15.1k` LOC Isabelle/HOL `Flyspeck-Tame` `.thy` across `35` files)<br>• Plus `~586.7k` LOC `.ml` archive/cloud glue (`formal_graph` `404.8k`, `azure` `178.4k`) & external C++/GLPK scripts | • **479.6k LOC** tracked Lean 4 proof (`791` live files in `Kepler.Spec` / `Kepler.Final` closure — **`~32%` smaller** than Flyspeck's hand-written formal code)<br>• Plus **47.1k LOC** untrusted certificate generators (`75` files in `codegen/` + `39.3 MiB` seeds)<br>• Materializes **1.36M LOC** (`3,575` gitignored zero-Mathlib certificate shards) in `2m 45s` on a clean clone |
| **Total Verification Speed (Cold Build)** | **~5,000+ CPU·hours** (primarily nonlinear inequalities on Microsoft Azure cloud cluster) | **~23–28 CPU·hours** *(excl. prebuilt Mathlib; ~4–6 h wall on 6–12 cores — **>180× faster**)* |
| **Phase 2: Tame Graph Enumeration** | Bauer–Nipkow `PlaneGraphs` executable generator in Isabelle/HOL (`19,715` tame graphs; `23,509` pre-symmetry) | • Pure-kernel Route B2 **`StaticPeel`** Iso-DAG + **`TameTight S7`** tighter admissibility filter (**`19,715 → 3,129` graphs, `6.3×` fewer**; `1,953` zero-Mathlib shards across Tri/Quad/Hex/Pent), 0 `native_decide`, 0 `PlaneGraphs`/`JCAJYDU` imports |
| **Phase 3: Linear Programming (`hLP`)** | ~50,000 GLPK-generated LPs verified in HOL Light over `19,715` tame graphs (~30–100+ CPU·h) | Zero-Mathlib **`DenseCore`** exact integer Farkas dual checker + Strong Branching (`Mixed16` Track 2A): all **`3,129` `S7` graphs / `8,603` leaves** verified in **`2.87 CPU·h`** (0 `native_decide`) |
| **Phase 4: Nonlinear Inequalities (`NLI`)** | Uniform **1st-order affine Taylor intervals** (`m_taylor_interval`) with full-box Hessian bounds in HOL Light (~985 inequalities, millions of subdivision leaves, ~5,000 CPU·h) | **Multi-paradigm certificate stack** tuned to mathematical structure:<br>• **`BernPoly`**: 0-leaf exact integer multivariate Bernstein tensor positivity<br>• **`FlatCore (flat56)`**: 56-bit fixed-point flat-array kernel Taylor evaluator (`4×–18×` faster than 96-bit rationals)<br>• **Parametric Master Theorems**: collapse `230` `OXLZLEZ` debts → **`4` masters** (`48×` smaller), `31` `Rest+T11` debts → `7` masters (`34×` smaller)<br>• **Dimension reduction / Schläfli / Möbius / `Has140` / `K2T`** |
| **Representative NLI Head-to-Head** | • `8293089898`: `598.3 CPU·h` / `2.79M` leaves<br>• `WKGUESB`: `383.3 CPU·h` / `636,861` leaves<br>• `OXLZLEZ` (230 cases): `1.60M` leaves<br>• `QITNPEA3725403817`: `1.17M` leaves | • `8293089898`: **`23.8 min`** / `1,356` leaves (**`1,500×` faster**)<br>• `WKGUESB`: **`44.6 s`** / `330` leaves (**`30,900×` faster**)<br>• `OXLZLEZ`: **4 parametric masters** (`55.8 MiB` `.olean`)<br>• `QITNPEA3725403817` + `FWGKMBZ`: **`2` `BernPoly` leaves** |
| **Top-Level Statement Coverage** | Flyspeck counting inequality (`the_kepler_conjecture`) | **3-in-1** ([`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean)): Flyspeck `the_kepler_conjecture_e2e` + **SAIR / `Sphere-Packing-Lean`** (`SpherePackingConstant 3 = ENNReal.ofReal (π / √18)`, with unconditional FCC lower bound) + **`lean-eval`** (`Δ 3 = π / √18`) |

## Design principles

- **Pure Standard Three (`[propext, Classical.choice, Quot.sound]`).**
  **Zero `sorryAx` and zero `native_decide`** across the entire end-to-end proof.
  All 585 transitional `native_decide` graph shards have been eliminated via pure-kernel
  Iso-DAG certificates (`Kepler/Graphs/ProdCert/*`). Adding any new `axiom`, `sorry`,
  `admit`, or `native_decide` is strictly forbidden.
- **Certifying algorithms.** Untrusted generators/solvers produce compact
  certificates (Iso-DAG proof steps, exact integer Farkas duals, multivariate integer
  Bernstein tensors, 56-bit fixed-point flat Taylor trees); Lean's kernel checks them.
- **Statement fidelity & top-level bridges.** The core statement
  `Kepler.the_kepler_conjecture_e2e` aligns with Flyspeck's
  `the_kepler_conjecture` (audited in [`docs/statement-fidelity.md`](docs/statement-fidelity.md)).
  In addition, [`lean/Kepler/DensityBridge.lean`](lean/Kepler/DensityBridge.lean)
  proves the exact statements of both **SAIR / Sphere-Packing-Lean**
  (`SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`,
  including the unconditional FCC lower bound) and **lean-eval**
  (`Δ 3 = Real.pi / Real.sqrt 18`) directly from `the_kepler_conjecture_e2e` under
  Standard Three.
- **Honest accounting & active polishing.** Post-Standard-Three polishing (legacy NLI
  cleanup, reproducible clean-clone packaging for `v1.0-std3`, Route B2 `StaticPeel`,
  Lean 4.37+ upgrade, and Text refactoring) is tracked in
  [`docs/polishing-roadmap.md`](docs/polishing-roadmap.md) and
  [`docs/priority-queue.md`](docs/priority-queue.md).

## Repository layout

```
kepler-conjecture-lean4/
├── README.md / README.zh.md
├── AGENTS.md                 # active rules for agents & contributors
├── DECISIONS.md              # Active ADRs summary + append-only decision log
├── lean/                     # Lean 4 project (default toolchain v4.32.2; 4.36 Text pool archived in .lake-436/)
│   ├── Kepler/Statement.lean       # Phase 1: Flyspeck-aligned statement
│   ├── Kepler/DensityBridge.lean   # 3-in-1 bridge to SAIR / Sphere-Packing-Lean & lean-eval + FCC lower bound
│   ├── Kepler/Spec.lean            # Standalone single-page human-auditable specification & rfl bridges
│   ├── Kepler/TextCapstone.lean    # Pure-Text entry (`textCapstone`: Standard Three, 0 sorryAx)
│   ├── Kepler/Assembly.lean        # Phase 6: assembly spine
│   ├── Kepler/Final.lean           # Phase 6: end-to-end root `the_kepler_conjecture_e2e`
│   ├── Kepler/Graphs/              # Phase 2: tame graph enumeration + ProdCert pure-kernel Iso-DAG engine
│   ├── Kepler/LP/                  # Phase 3: LP certificate checkers
│   ├── Kepler/Nli/                 # Phase 4: NLI assembly, banks, kernels, and new engines (`Nli/Engines/`)
│   ├── Kepler/Interval/            # Legacy 1st-gen interval/TM checkers (frozen)
│   ├── Kepler/Geom/                # Volume, measure, and azimuth foundations
│   ├── Kepler/Text/                # Phase 5: text-proof formalization (indexed in `docs/text-hol-index.md`)
│   ├── legacy/                     # Read-only archive of zero-ref retired modules
│   └── scripts/                    # AxiomAudit.lean, gates, generators
├── pipeline/                 # Untrusted generators/solver wrappers
├── certificates/             # Certificate registry (SHA-256 + reproduction metadata)
├── reference/                # Read-only reference clones (Flyspeck, AFP Flyspeck-Tame)
└── docs/
    ├── README.md                    # Documentation map
    ├── priority-queue.md            # ★ Single live ledger (SORRIED counts, in-flight lanes, log)
    ├── nli-algorithm-playbook.md    # ★ NLI algorithm decision tree & best practices (BernPoly, K2T, Has1, etc.)
    ├── nli-checker-inventory.md     # ★ Golden 4 NLI checker stack & frozen legacy inventory
    ├── text-hol-index.md            # ★ Kepler.Text <-> HOL Light .hl index & blast-radius tiers
    ├── archive/                     # Read-only historical plans, strategies, campaigns, snapshots
    └── history/                     # Monthly lane logs & archived handoffs
```

## Verifying & compiling

Requirements: [elan](https://github.com/leanprover/elan) (**Lean v4.32.2**,
pinned by `lean/lean-toolchain`).

> **Important (do NOT run raw `lake build`):** `lake` fans out across all CPU
> cores without a concurrency cap; compiling heavy certificate shards in
> parallel exhausts 36 GB RAM. `make build` / `make check` / `make reprove` are
> intentionally gated (`exit 1`) to prevent accidental full-tree builds.

Use the sanctioned verification and single-module build commands instead:

```sh
# 1. Materialize all 24 active Kepler.Final certificate families from 39.3 MiB in-git seeds (~2m 45s) & verify 3,593/3,593 SHA-256
python3 scripts/materialize_certs.py --all --verify

# 2. Static governance, acceptance target, and trust-hygiene gates (0 Lean)
python3 scripts/check_codegen.py               # 58 registered codegen families
python3 scripts/check_acceptance_targets.py    # 22 assertions (Kepler.Final = 4,367 modules)
python3 scripts/check_antipatterns.py          # 0 forbidden trust tokens / -/ / author-local paths

# 3. Bounded-RAM DAG build & live Standard-Three axiom audit (or bare-kernel leanchecker replay)
python3 scripts/verify.py --max-jobs 4 --max-ram-gb 24 --check-axioms
python3 scripts/run_leanchecker.py --max-workers 6 --max-ram-gb 24 --resume --state-file /tmp/lc_final.json
```

See [`docs/AUDIT.md`](docs/AUDIT.md) for the complete clean-clone audit dossier, [`docs/tools.md`](docs/tools.md), and [`AGENTS.md`](AGENTS.md) §4–5 for the guarded compilation protocol.

## Status

> **Toolchain:** Default pool is **Lean 4.32.2** (`lean/.lake`). The earlier
> Lean 4.36.0 Text-only build (`Kepler.TextCapstone`, 885/885 `.olean`s,
> Standard Three) is archived in `lean/.lake-436/` — see
> [`docs/MIGRATION-436.md`](docs/MIGRATION-436.md). Coordinated upgrade to
> **Lean 4.37+** (post-v4.34 hardened kernel) is scheduled in Stage 4 of
> [`docs/polishing-roadmap.md`](docs/polishing-roadmap.md).

The end-to-end theorem `Kepler.the_kepler_conjecture_e2e` is **complete under
True Standard Three** (`bd14a8c26`). Its sole objective meter is:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Polishing roadmap & detailed logs live in
[`docs/polishing-roadmap.md`](docs/polishing-roadmap.md) and
[`docs/priority-queue.md`](docs/priority-queue.md).**

| Phase | Scope | Status (`v1.0-std3` / `c749be94c`) |
|---|---|---|
| 1 | Statement & external bridges | ✅ Flyspeck-aligned `Statement.lean` + Standard-Three `DensityBridge.lean` + standalone [`Spec.lean`](lean/Kepler/Spec.lean) (SAIR + `lean-eval` + unconditional FCC lower bound) |
| 2 | Tame plane graph enumeration | ✅ **True Standard Three (0 `native_decide`)** — pure-kernel Route B2 `StaticPeel` Iso-DAG + `TameTight S7` (`3,129` graphs, `1,953` shards, `0` `PlaneGraphs`/`JCAJYDU`) |
| 3 | Linear programming (`hLP`) | ✅ **True Standard Three (0 `sorryAx`)** — zero-Mathlib `DenseCore` + `Mixed16` Track 2A covering all `3,129` `S7` graphs in `2.87 CPU·h` (`282` shards) |
| 4 | Nonlinear inequalities (`nli*`) | ✅ **True Standard Three (0 `sorryAx`)** — `BernPoly` + `FlatCore`/`FlatJet56` + `FermatPoly` + `FhbM0Core` + `Ox4M`/Masters + `Has140` + `TskCell3` (`0` `TaylorSecond`/`TaylorCert`) |
| 5 | Text proof formalization | ✅ **True Standard Three (0 `sorryAx`)** — `Kepler.Assembly.textCapstoneTight` + `QuadDirect`/`PentHexDirect` (`0` `LocalConcl`/`LocalAuto11..38`) |
| 6 | Integration & reproducibility | ✅ **True Standard Three (`4,367` modules + `Spec`, `479.6k` tracked LOC, `3.61 GiB` `.olean`s)** — 100% clean-clone `materialize_certs.py --all --verify` (`3,593/3,593` in `165.0s`), `lean/lake-manifest.json` pinned, [`docs/AUDIT.md`](docs/AUDIT.md) |

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- Flyspeck: `flyspeck/flyspeck`, `flyspeck/kepler98`; AFP Flyspeck-Tame; mathlib4
