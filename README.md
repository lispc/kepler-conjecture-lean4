# The Kepler Conjecture, Re-Proven in Lean 4

[中文版 README](README.zh.md)

An end-to-end formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib**,
rebuilt with a certificate-based computation paradigm:

> The supremum of the density of congruent sphere packings in Euclidean 3-space
> is **π / √18 ≈ 0.74048**.

The mathematical blueprint is Hales' *Dense Sphere Packings* (Cambridge, 2012),
with the original Flyspeck project (HOL Light / Isabelle, 2014) as a read-only
reference. Every computational claim (tame graph enumeration, linear programs,
nonlinear inequalities) is verified by a **small kernel-sound checker** inside
Lean 4; no external generator or solver is trusted.

## Design principles

- **Pure Standard Three target (`[propext, Classical.choice, Quot.sound]`).**
  The project's end-state goal is **zero `sorryAx` and zero `native_decide`**
  (user ruling 2026-12-10). The 585 Phase 2 graph-enumeration `native_decide`
  shards frozen in November 2026 are a transitional base currently being
  eliminated family-by-family via the pure-kernel Iso-DAG engine
  (`Kepler/Graphs/ProdCert/*`). Adding any new `axiom`, `sorry`, `admit`, or
  `native_decide` is strictly forbidden.
- **Certifying algorithms.** Untrusted generators/solvers produce compact
  certificates (Iso-DAG proof steps, sparse LP duals, multivariate integer
  Bernstein tensors, Taylor/interval trees); Lean's kernel checks them.
- **Statement fidelity & top-level bridges.** The core statement
  `Kepler.the_kepler_conjecture_e2e` aligns with Flyspeck's
  `the_kepler_conjecture` (audited in [`docs/statement-fidelity.md`](docs/statement-fidelity.md)).
  In addition, [`lean/Kepler/DensityBridge.lean`](lean/Kepler/DensityBridge.lean)
  proves the exact statements of both **SAIR / Sphere-Packing-Lean**
  (`SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`,
  including the unconditional FCC lower bound) and **lean-eval**
  (`Δ 3 = Real.pi / Real.sqrt 18`) directly from `the_kepler_conjecture` under
  Standard Three.
- **Honest accounting.** Live debt counts are never hand-copied across docs —
  they live in exactly one ledger:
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
# 1. Static acceptance & target integrity check (22 assertions)
make acceptance-check          # python3 scripts/check_acceptance_targets.py

# 2. Live axiom audit of the end-to-end theorem (uses prebuilt .lake pool)
cd lean && lake env lean scripts/AxiomAudit.lean

# 3. Single-module guarded compilation (replace path as needed)
cd lean && nice -n 19 lake env lean --threads=1 -o .lake/build/lib/lean/Kepler/DensityBridge.olean Kepler/DensityBridge.lean
```

See [`docs/tools.md`](docs/tools.md) and [`AGENTS.md`](AGENTS.md) §4–5 for the
3-slot compilation guard and island verification protocol.

## Status

> **Toolchain:** Default pool is **Lean 4.32.2** (`lean/.lake`). The earlier
> Lean 4.36.0 Text-only build (`Kepler.TextCapstone`, 885/885 `.olean`s,
> Standard Three) is archived in `lean/.lake-436/` — see
> [`docs/MIGRATION-436.md`](docs/MIGRATION-436.md).

The end-to-end theorem `Kepler.the_kepler_conjecture_e2e` stands. Its sole
objective meter is:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
```

**Live numbers (remaining `sorryAx` debts, in-flight lanes, recent landings)
live in exactly one place: [`docs/priority-queue.md`](docs/priority-queue.md).**

| Phase | Scope | Qualitative Status |
|---|---|---|
| 1 | Statement & external bridges | ✅ Flyspeck-aligned `Statement.lean` + Standard-Three `DensityBridge.lean` (SAIR + lean-eval + FCC lower bound) |
| 2 | Tame plane graph enumeration | 🟡 19,715 graphs + completeness proved; **585 → 0 pure-kernel `ProdCert` Iso-DAG elimination in progress** (`TriIsoCert` landed, `Quad` running, `Hex`/`Pent` next) |
| 3 | Linear programming (`hLP`) | 🟡 43,078 terminal LP records registered; kernel checkers & GeoCore bridges actively closing (see [`docs/lp-campaign.md`](docs/lp-campaign.md)) |
| 4 | Nonlinear inequalities (`nli*`) | 🟡 **Main front** — rapidly closing & slimming via `BernPoly` (0-leaf integer Bernstein), `K2T`, `Has1`, and compact emitters (see [`docs/nli-campaign.md`](docs/nli-campaign.md) & [`docs/nli-recost-2026-12-10.md`](docs/nli-recost-2026-12-10.md)) |
| 5 | Text proof formalization | ✅ **Zero cone sorries** (`Kepler.Assembly.textCapstone` = Standard Three) |
| 6 | Integration & verification | 🟡 End-to-end assembly proved; `make acceptance-check` green |

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- Flyspeck: `flyspeck/flyspeck`, `flyspeck/kepler98`; AFP Flyspeck-Tame; mathlib4
