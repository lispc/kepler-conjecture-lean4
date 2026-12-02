# The Kepler Conjecture, Re-Proven in Lean 4

[中文版 README](README.zh.md)

An end-to-end formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib**,
rebuilt with a certificate-based computation paradigm:

> The supremum of the density of congruent sphere packings in Euclidean 3-space
> is **π / √18 ≈ 0.74048**.

This is not a re-invention of the proof. The blueprint is Hales'
*Dense Sphere Packings* (Cambridge, 2012) — the book that was written to be
formalized — with the Flyspeck project (HOL Light/Isabelle, 2014) as a
read-only reference, not an input. Every computational claim (graph
enumeration, linear programs, nonlinear inequalities) is backed by a
**certificate checked by a small verified checker**; no generator or solver
code is ever trusted.

## Design principles

- **Certifying algorithms.** Untrusted generators (plantri/nauty, SoPlex /
  QSopt_ex, dReal, Arb/FLINT) produce certificates; Lean-side checkers verify
  them inside the kernel. The trusted base is the Lean kernel plus small
  checkers — nothing else.
- **`native_decide` is banned project-wide** (it would pull the compiler into
  the trusted base), with one chartered, scoped exception: the Phase 2 graph
  enumeration shards (**585 shard axioms as of 2026-11-09** — declared trust
  base, frozen; footprint in `DECISIONS.md` / `docs/trust-base.md`).
- **Statement fidelity is the single quality valve.** The final statement is
  semantically aligned with Flyspeck's `the_kepler_conjecture`; all deviations
  are registered in `docs/statement-fidelity.md`, and statement changes only
  land through the SF channel (`docs/statement-fix-proposals.md`).
- **Honest accounting.** Sorries carry `-- NEEDS` annotations; the live
  operational ledger (`docs/priority-queue.md`) and the live axiom face of the
  end-to-end theorem are the objective progress meters. Unverifiable evidence
  is downgraded, not kept. Numbers are either measured (with a commit and date)
  or marked stale — never hand-copied between documents.

## Repository layout

```
kepler-conjecture-lean4/
├── README.md / README.zh.md
├── PLAN.md                 # 2026-10-10 plan snapshot (not current status)
├── DECISIONS.md            # decision log (the only current root-level doc)
├── lean/                   # the Lean 4 project (toolchain v4.36.0 default; v4.32.2 legacy in .lake-432/)
│   ├── Kepler/Statement.lean     # Phase 1: the theorem statement
│   ├── Kepler/Final.lean         # Phase 6: end-to-end theorem `the_kepler_conjecture_e2e`
│   ├── Kepler/Assembly.lean      # Phase 6: assembly spine (four interfaces)
│   ├── Kepler/Graphs/            # Phase 2: tame graph enumeration checkers
│   ├── Kepler/LP/                # Phase 3: LP certificate checkers
│   ├── Kepler/Interval/          # Phase 4: interval/Taylor certificate checkers
│   ├── Kepler/Geom/              # volume/measure/azimuth foundations
│   ├── Kepler/Text/              # Phase 5: text-proof porting modules
│   └── scripts/                  # gates, debt ledger, generators
├── pipeline/               # untrusted generators/solver wrappers (never trusted)
├── certificates/           # certificate registry (SHA-256 + reproduction commands)
├── reference/              # read-only clones (flyspeck et al., LOCK.md pins hashes)
└── docs/
    ├── README.md           # navigation: what to read for what
    ├── priority-queue.md   # the live ledger: in-flight + queue + recent log
    ├── archive/            # history (scouts / handoffs / projects / lane-archives /
    │                       #   root docs). Read-only testimony, not current state.
    ├── assets/             # artifacts/drafts/probe logs
    └── statement-fix-proposals-patches/  # SF-channel patch archive (active)
```

## Building and verifying

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain,
currently **Lean v4.32.2**, is pinned by `lean/lean-toolchain`).

```sh
make build     # cd lean && lake build
make check     # build + axiom audit (no sorryAx, no self-introduced axioms
               # beyond the chartered shard exceptions)
make reprove   # clean rebuild from scratch + audit — the Definition of Done
```

Note: heavy recomputation (LP re-run, nonlinear certificate replays) is
currently deferred pending a strong machine; see the compute-constraint table
in `PLAN.md` §5. Pure Lean compilation work runs on the baseline laptop.

## Status (as of 2026-11-16)

> **2026-11-27 toolchain switch (user ruling)**: the repo now defaults to
> **Lean 4.36.0 + Mathlib `fc4f59e`**, with a **Text-only** default target
> (`KeplerText`, root `Kepler.TextCapstone`, 885-module closure). The **Text cone
> is fully compiled (885/885 oleans)** and
> `#print axioms Kepler.Assembly.textCapstone` =
> `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no native). The
> 589-face / 48-sorry figures below are the **4.32 legacy artifact** (preserved in
> `lean/.lake-432/`); NLI/LP/Tsk/CertShards no longer build by default. See
> [`docs/MIGRATION-436.md`](docs/MIGRATION-436.md).
>
> **2026-12-02 update**: the live NLI debt ledger is kept in exactly one place —
> the file head of [`docs/priority-queue.md`](docs/priority-queue.md) — currently
> **SORRIED 370** declaration-level (Assembly 370 + Text 0; chain
> 472→471→466→465→462→459→457→456→453→445→443→442→370). The same day's non-LP
> `True`-fallback DEF-FIX retired three out-of-cone VACUOUS shadow interfaces,
> the FHB sym23 split derived `nliRestFHBVYXZa` from `nliRestFHBVYXZv2a`,
> three LP debts were closed by same-id T11 shared proofs, 8 declarations were
> derived (3 LP `181212899` revpairs + 5 Ox box-subsumption), 2 Kc azim atoms
> were closed by the `azimDart → dihY` geometric bridge (`kc-geom-bridge-w1`),
> `nliT11_OMKYNLT_3336871894` was closed by the sharp-corner +
> monotonicity + 144-leaf TM-hull proof (`sharp-exact-pilot-w1`), and 72 Ox
> declarations were derived by `ox-derive-72-w1` (28 alias-only to upstream
> still-sorry representatives, per the user's 2026-12-02 ledger ruling);
> the file-stub ledger is 367 (367 + 3 = acceptance cone 370). The
> **48-sorry / 47-`nli*` figures below are the 2026-11-26/27 snapshot** — read
> them as historical, not current.

The end-to-end object `Kepler.the_kepler_conjecture_e2e` stands. Its live axiom
face is **589 lines** = **585 `native_decide` graph shard axioms** (the declared
trust base, frozen 2026-11-09: 580 shard-range + 5 tri-single-seed, two shapes
only) + `propext` + `Classical.choice` + `Quot.sound` + `sorryAx` (**48 cone
sorries = 47 `nli*` + 1 hLP, all in Assembly; Text layer 0** — the only real
debt; baseline AO `06285994`, 2026-11-15).

**Terminal standard (user ruling 2026-11-06, `AGENTS.md` §1)**: no worse than
Flyspeck/Isabelle — i.e. the 585 declared shard axioms (same class and same
data as Isabelle's `by eval`) + a zero-`sorryAx` goal. **Not** "standard three
alone" — "true standard-three" is explicitly out of scope (the 23 goodList
facts are already kernel-proved, matching HOL).

Phase-level status (qualitative — **live numbers live in one place only**):

| Phase | Content | Status |
|---|---|---|
| 1 | Theorem statement | ✅ statement fixed |
| 2 | Tame plane graph enumeration | ✅ 19,715 graphs + completeness proved; 585 shard axioms = declared trust base (data three-way reconciled SAME with the original) |
| 3 | Linear programming | ✅ 43,078 terminal LP certificates checked; LP checkers kernel-proved; fill debt = `lpArchiveCertificatesDebt` (in cone) |
| 4 | Nonlinear inequalities | 🟡 **47 `nli*` cone sorries (the main front; 2026-12-01: sub-debt bookkeeping, live SORRIED 443 = 398 open named sub-debts + direct-hangers + hLP — see pq file head)**: wt1 full-box DC certificate **closed** (`nliCell3QZECFICwt1`, 2026-11-26; 221 boxes + 10 assembly modules, all standard-three); TSKAJXY full-box assembly **landed** (6,612 leaves + 202 assembly modules; `nliTskXLLIPLS` proved standard-three, SORRIED 52→51), math5 five-debt lane (item 1 corner closed, item 2 suspended), CertTM2 engine route closed by measured Gate-0 NO-GO; sqrt/atan-tier heavy farm replay deferred (the original used a farm too) |
| 5 | Text proof porting | ✅ **zero cone sorries in Text** (baseline AQ, 2026-11-18); 5 out-of-cone file-level sorries (TameLp 1 + LA23 4) kept honestly, not deleted |
| 6 | Integration & delivery | 🟡 e2e stands, assembly chain proved; root face 589; SORRIED 48 = 47 `nli*` + 1 hLP (all Assembly; wt1 full-box DC certificate closed 2026-11-26; **2026-12-01: live figure is SORRIED 443, see pq file head**); trust-base manifest `--check` green |

**Where to read the numbers.** There is exactly one live ledger:
[`docs/priority-queue.md`](docs/priority-queue.md) — in-flight lanes, queue,
recent landings, and the tower dashboard. Metric definitions and the cone /
union reachability baselines are in
[`docs/e2e-reachability-map.md`](docs/e2e-reachability-map.md). Older
dashboards (`STATUS.md`, `HANDOFF.md`, `DEBT.md`) are archived under
[`docs/archive/root/`](docs/archive/root/) as read-only testimony frozen at
2026-10-23. Decisions are in
[`DECISIONS.md`](DECISIONS.md); the phase plan (a 2026-10-10 snapshot, not
current status) is in [`PLAN.md`](PLAN.md).

The live debt graph of the main theorem is still one command:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
```

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- T. Hales, *Some algorithms arising in the proof of the Kepler conjecture*, arXiv:math/0205209
- Flyspeck: `flyspeck/flyspeck`, `flyspeck/kepler98`; mathlib4: `leanprover-community/mathlib4`
- Tools: plantri/nauty, SoPlex, QSopt_ex, VIPR, dReal, Arb/FLINT
