# DELIVERY — lane `nli-p1-core-w1` (P1 safe subset: Core extraction, no moves/renames)

- Worktree: `/tmp/nli-p1-core-w1` (git worktree of `cd560ca2`, branch detached); main repo untouched.
- Lane base: `cd560ca2` (main, clean at start).
- Patch: `~/c17_backup/lane_snapshots/nli-p1-core-w1/patch.diff` (`git apply --check` PASS against main `cd560ca2`).
- Scope done: P1 (A1–A5 Core extraction) + P1c pilot (TextCapstone dead imports).
- **Not** done (per work order): no module moves, no module renames, no FQN changes, `NliBanks21`, `Core/W1a`, `Core/Concave`, `Core/Matan`, `Gamma4SharpRoute`, generated modules — untouched.

## 0. Result in one line

5/5 clusters extracted (5 canonical declarations moved into 2 new Core files with their original
fully-qualified names preserved); 5 source modules lost exactly their merged copy and gained one
import; all compiles RC=0 / 0 errors; every `#print axioms` = `[propext, Classical.choice, Quot.sound]`;
P1c **kept** (TextCapstone closure 892 → 885 Kepler modules, `Kepler.Assembly.textCapstone` standard three).

## 1. Per-cluster decision table

Canonical copies were chosen so that the **full name (namespace + name) is preserved** —
this is what lets the source module drop the copy and keep every internal/external reference
resolving (P1 forbids proof-body edits, so a retarget of `nb10_*` → `nb12_*` was not allowed).

| # | Cluster (copies) | Canonical copy moved to Core | Core file / full name | Action | Copies kept (why) |
|---|---|---|---|---|---|
| A1 | `nb10/nb11/nb12_nonneg_of_deriv` (3) | `NliBanks12.lean:46` (public) | `Kepler/Nli/Core/Monotone.lean` — `Kepler.NliBanks12.nb12_nonneg_of_deriv` | **unified**: decl deleted from `NliBanks12`, `import Kepler.Nli.Core.Monotone` added | `NliBanks10.lean:33`, `NliBanks11.lean:32` — `private`, each used by that module's own `nb1X_arctan_le_self` / `nb1X_arctan_ge_sub` proof bodies (`:47`, `:67` / `:46`, `:66`); deleting would require proof-body edits |
| A2 | `nb10/nb11/nb12_arctan_ge_sub` (3) | `NliBanks12.lean:79` (public) | `Monotone.lean` — `Kepler.NliBanks12.nb12_arctan_ge_sub` | **unified**: deleted from `NliBanks12` (its own `:279` use now resolves via the import) | `NliBanks10.lean:65` (used at `:112`), `NliBanks11.lean:64` (used at `:111`) — same reason |
| A3 | `hasDerivAt_quad` (×2) + `hasDerivAt_quad_s2a` (3) | `Text/Gamma4Deriv.lean:105` (`private` → public) | `Monotone.lean` — `Kepler.Text.hasDerivAt_quad` | **unified**: deleted from `Gamma4Deriv` (8 internal uses at `:125…:212` resolve via import) | `Gamma4Deriv3.lean:191` (3 internal uses), `Ox3q1hS2aBox5Y4.lean:22` (`hasDerivAt_quad_s2a`, 9 internal uses; also not present in the 4.32 build) |
| A4 | `sqrt2` bracket (3) | `NliBanks22.lean:10` (public, `wt2a_sqrt2`) | `Kepler/Nli/Core/Sqrt2.lean` — `Kepler.NliBanks22.wt2a_sqrt2` | **unified**: deleted from `NliBanks22` (31 internal refs + `NliBanks23/24/25/26` external refs resolve unchanged) | `nb18_sqrt2` (14 refs, all in NliBanks18), `nb20_sqrt2` (9 refs, all in NliBanks20) — `private` + locally used |
| A5 | `*_dlt_eq` (3) | `NliBanks19.lean:144` (public, `nb19_dlt_eq`) | `Sqrt2.lean` — `Kepler.NliBanks19.nb19_dlt_eq` | **unified**: deleted from `NliBanks19` (internal `:199/:228`, external `NliBanks20:887`, `NliBanks21` resolve unchanged) | `nb18_s8_dlt_eq` (1 use in NliBanks18), `s8_dlt_ups_eq` (1 use in NliSqrt8) — `private` + locally used |

Rollbacks: none (no cluster was reverted; every edit compiled).
Skipped clusters: none of A1–A5. Skipped **copies**: 10 of 15 (the 10 "kept" rows above) — all blocked by
"no proof-body edits", not by signature/body mismatch (all 5 clusters were verified body-identical).

Verbatim evidence: `evidence-verbatim.txt` — for each cluster, the Core declaration equals **all three**
copies after stripping `private`, mapping the cluster's own names to a placeholder and collapsing
whitespace (same normalisation the scout used).
`ALL_CORE_VERBATIM_OK = True`.

## 2. Files changed (patch.diff, +154 / −61)

| File | +/− | Change |
|---|---|---|
| `lean/Kepler/Nli/Core/Monotone.lean` | +90 / 0 | **new**; A1+A2 (ns `Kepler.NliBanks12`) + A3 (ns `Kepler.Text`); `set_option autoImplicit false`; imports: `Mathlib.Analysis.Calculus.Deriv.MeanValue`, `…Deriv.Pow`, `…Trigonometric.ArctanDeriv`, `Mathlib.Tactic`; tail audits |
| `lean/Kepler/Nli/Core/Sqrt2.lean` | +57 / 0 | **new**; A4 (ns `Kepler.NliBanks22`) + A5 (ns `Kepler.NliBanks19`); `set_option autoImplicit false`; imports: `Kepler.Text.SphereKit` (`deltaX`/`upsX`), `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Tactic`; tail audits |
| `lean/Kepler/NliBanks12.lean` | +4 / −36 | `import Kepler.Nli.Core.Monotone`; A1+A2 docstring+decl deleted; §0 header note |
| `lean/Kepler/NliBanks19.lean` | +1 / −7 | `import Kepler.Nli.Core.Sqrt2`; A5 docstring+decl deleted |
| `lean/Kepler/NliBanks22.lean` | +1 / −6 | `import Kepler.Nli.Core.Sqrt2`; A4 decl deleted |
| `lean/Kepler/Text/Gamma4Deriv.lean` | +1 / −10 | `import Kepler.Nli.Core.Monotone`; A3 docstring+decl deleted |
| `lean/Kepler/TextCapstone.lean` | +0 / −2 | P1c: `import Kepler.NliBanks11` / `import Kepler.NliBanks5` removed (lines 47/48) |

No axiom / sorry / admit / native_decide added; no statement, definition or proof body edited
(the only in-proof change is *removal* of whole duplicate declarations; all surviving proof bodies are byte-identical).

## 3. Compile results (1 lean at a time, `nice -n 19`, guard checked before each run)

Pools are copy-based islands (APFS clone, `find <pool> -type l | wc -l` = 0):
`/tmp/nli-p1-pool32/Kepler` (7.7 G clone of `.lake-432/build/lib/lean/Kepler`),
`/tmp/nli-p1-pool36/Kepler` (1.7 G clone of `.lake/build/lib/lean/Kepler`).
New/edited oleans are written **into the pools only**; nothing was copied into the main repo.

| # | Toolchain | Target | RC | errors | log |
|---|---|---|---:|---:|---|
| 1 | 4.32.2 | `Kepler/Nli/Core/Monotone.lean` | 0 | 0 | `logs/32_1_Monotone.log` |
| 2 | 4.32.2 | `Kepler/Nli/Core/Sqrt2.lean` | 0 | 0 | `logs/32_2_Sqrt2.log` |
| 3 | 4.32.2 | `Kepler/NliBanks12.lean` | 0 | 0 | `logs/32_3_NliBanks12.log` |
| 4 | 4.32.2 | `Kepler/NliBanks19.lean` | 0 | 0 | `logs/32_4_NliBanks19.log` |
| 5 | 4.32.2 | `Kepler/NliBanks22.lean` | 0 | 0 | `logs/32_5_NliBanks22.log` (no warnings) |
| 6 | 4.32.2 | `Kepler/Text/Gamma4Deriv.lean` | 0 | 0 | `logs/32_6_Gamma4Deriv.log` |
| 7 | 4.32.2 | probe `probe32.lean` | 0 | 0 | `logs/32_7_probe.log` |
| 8 | 4.36.0 | `Kepler/Nli/Core/Monotone.lean` | 0 | 0 | `logs/36_1_Monotone.log` |
| 9 | 4.36.0 | `Kepler/Text/Gamma4Deriv.lean` | 0 | 0 | `logs/36_2_Gamma4Deriv.log` |
| 10 | 4.36.0 | `Kepler/TextCapstone.lean` | 0 | 0 | `logs/36_3_TextCapstone.log` (warnings only, pre-existing lints) |
| 11 | 4.36.0 | probe `probe36.lean` | 0 | 0 | `logs/36_4_probe.log` |

`grep -c error` over all logs = **0**. Verification driver: `tools/verify_all.sh` (regenerates all of the above).

## 4. Probes (verbatim, `logs/32_7_probe.log` and `logs/36_4_probe.log`)

4.32 / lane acceptance set (`#check` confirms the preserved FQNs):

```
@Kepler.NliBanks12.nb12_nonneg_of_deriv : ∀ {f : ℝ → ℝ},
  Continuous f → Differentiable ℝ f → f 0 = 0 → (∀ (x : ℝ), 0 ≤ x → 0 ≤ deriv f x) → ∀ (s : ℝ), 0 ≤ s → 0 ≤ f s
@Kepler.NliBanks12.nb12_arctan_ge_sub : ∀ {s : ℝ}, 0 ≤ s → s - s ^ 3 / 3 ≤ Real.arctan s
Kepler.Text.hasDerivAt_quad : ∀ (a b c x : ℝ), HasDerivAt (fun q => a * (q * q) + (b * q + c)) (a * (x + x) + b) x
Kepler.NliBanks22.wt2a_sqrt2 : 1.41421356 ≤ √2 ∧ √2 ≤ 1.4142136
Kepler.NliBanks19.nb19_dlt_eq : ∀ (a b c : ℝ),
  Kepler.Text.deltaX (a * a) 2 (b * b) 2 (c * c) 2 =
    2 * Kepler.Text.upsX (a * a) (b * b) (c * c) - a * a * (b * b) * (c * c)
'Kepler.NliBanks12.nb12_nonneg_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks12.nb12_arctan_ge_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hasDerivAt_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks22.wt2a_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks19.nb19_dlt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks18.nb18_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks27.bank_wt2A' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks21.bank_QZECFICwt1_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliCell3CIHTIUM' depends on axioms: [propext, Classical.choice, Quot.sound]
```

4.36 / P1c:

```
'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hasDerivAt_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks12.nb12_nonneg_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` anywhere. `nb18_bank` / `bank_wt2A` / `bank_QZECFICwt1_of_core` / `nliCell3CIHTIUM`
were read from the pre-existing (unchanged) oleans of those modules, loaded against the new
`NliBanks12/19/22` + Core oleans — this is exactly the property the move is supposed to have
(same constant names, same values, different defining module).

## 5. P1c (TextCapstone dead imports) — KEPT

- Zero-reference check (`evidence-p1c-zeroref.txt`): `NliBanks11` (25 decls) and `NliBanks5` (9 decls) —
  **0** symbol hits in `Kepler/TextCapstone.lean`; the only mentions were the two import lines.
  Only importer of TextCapstone is `Kepler/Assembly.lean`; its only cross-refs into these modules are
  `nliRestZTGIJCF4_0_1_1_1` / `nliRestMKFKQWUhalfwt` (both `NliBanks5:351/:280`) and `Assembly.lean`
  imports `Kepler.NliBanks5` directly (`:47`), so nothing relies on TextCapstone's transitive import.
- Deleted `TextCapstone.lean:47/48`; 4.36 recompile RC=0, 0 errors; probe PASS (above).
- Closure (`tools/closure.py`, source import graph, Kepler modules only):
  **892 → 885** (−8 modules: `NliBanks11` + `NliBanks5` subtrees; +1: `Nli.Core.Monotone`, which enters
  the Text cone via `Kepler.Text.Gamma4Deriv`). All-module count 920 → 917.
- Caveat for the orchestrator: `Assembly.lean` was **not** rebuilt (out of P1c scope); it imports
  `Kepler.TextCapstone` (`:97`) and `Kepler.NliBanks5` (`:47`) directly, so a future Assembly rebuild
  is expected to be unaffected, but the full-root gate must confirm it (`#print axioms` on `assembly`/`e2e`).
- Downstream rebuild set (direct importers of the 5 touched modules, for gate planning; none of these
  were rebuilt here, and their old oleans still load against the moved constants):
  `NliBanks12` → `NliBanks13`, `Text.TaylorSecond.LeafKit` (2);
  `NliBanks19` → `NliBanks20`, `Text.TaylorSecond.W1DCAssembly15866…15874` (10);
  `NliBanks22` → `NliBanks23` (1);
  `Text.Gamma4Deriv` → `Text.Gamma4Deriv2`, `Text.ZTGDgrad0011`, `TextCapstone` (3);
  `TextCapstone` → `Assembly` (1).
  The 4.32 acceptance probes above already exercised `NliBanks18/20/21/27` + `Assembly` oleans against
  the new `NliBanks12/19/22` oleans (all standard three).

## 6. Invariants

1. **Declaration-name multiset per modified module** (`evidence-declmultiset.txt`): only the merged
   copies disappear, nothing else added/removed.
   - `NliBanks12.lean`: 11 → 9; removed exactly `nb12_nonneg_of_deriv`, `nb12_arctan_ge_sub`; added none.
   - `NliBanks19.lean`: 19 → 18; removed exactly `nb19_dlt_eq`.
   - `NliBanks22.lean`: 12 → 11; removed exactly `wt2a_sqrt2`.
   - `Text/Gamma4Deriv.lean`: 28 → 27; removed exactly `hasDerivAt_quad`.
   - `Text/TextCapstone.lean`: 231 → 231; removed/added none (P1c is imports only).
2. **Core decl == all copies** (`evidence-verbatim.txt`): `ALL_CORE_VERBATIM_OK = True`
   (strip `private` + placeholder for the cluster's own names + whitespace collapse).
3. Generated modules untouched: `NliKit/BoxTreeS*`, `Interval/Cases/*`, `Text/TaylorSecond/W1DC_*` — zero diff.

## 7. Operator notes / gotchas hit

- **PR-9/36 confirmed again**: the first `LEAN_PATH` entry containing a `Kepler/` top dir owns *all*
  `Kepler.*` resolution (a partial `Kepler/` tree in front produces
  `object file '…/Kepler/…/X.olean' of module … does not exist` instead of falling through).
  Hence the copy-based pools; a plain `OUT32` with only the new oleans **cannot** be used.
- **4.36 path order matters for Batteries**: `lean/.lake/packages/batteries/.lake/build/lib/lean/Batteries`
  only holds `Tactic/`; the real Batteries oleans live in
  `lean/.lake/packages/mathlib/.lake/packages/batteries/.lake/build/lib/lean`. Put the nested
  `mathlib/.lake/packages/*` entries **before** the top-level ones (the helper uses `sort -r`),
  otherwise `import Batteries.Logic` fails. 4.32 has the same shape of issue only if the packages
  list is truncated.
- `cp -Rc` (APFS clone) makes the two pools in ~2 s / 0.1 s with zero extra disk and **no symlinks**.

## 8. Paths

- Patch: `~/c17_backup/lane_snapshots/nli-p1-core-w1/patch.diff`
- Logs: `~/c17_backup/lane_snapshots/nli-p1-core-w1/logs/`
- Evidence: `evidence-verbatim.txt`, `evidence-declmultiset.txt`, `evidence-p1c-zeroref.txt`
- Scripts: `~/c17_backup/lane_snapshots/nli-p1-core-w1/tools/` (`verify_all.sh` re-runs everything)
- Olean pools (kept, not copied into the repo): `/tmp/nli-p1-pool32/Kepler`, `/tmp/nli-p1-pool36/Kepler`
- Worktree (index staged, no commit): `/tmp/nli-p1-core-w1` (HEAD `cd560ca2`)
