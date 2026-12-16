# DELIVERY — vasmove-w3 (VASYYAU DEF-FIX, V3)

**Verdict: GO**

- Base: `815775f6` (worktree `/tmp/vasmove-w3-wt`, detached)
- Charter: `docs/def-fix-charters/vas-cluster-move/README.md` (user-approved
  2026-11-13 21:14); scope: pure move only
- Patch: `patch.diff` — **2 files, +265/−225, 516 lines**
  (`lean/Kepler/Text/LocalAuto23.lean` +6/−225,
  `lean/Kepler/Text/LocalAuto23Vas.lean` +259/−0)

## 1. Moved block

Donor `LocalAuto23.lean` **lines 427-646** at HEAD (427 =
`/-- HOL \`MOD_4_CASES\``; 646 = `LEMMA_PWE4_p23`'s `  sorry`; 647 blank and
648 Section B preserved). 220 lines, **14 declarations (2 proved + 12 sorry)**,
pasted byte-for-byte into `LocalAuto23Vas.lean` lines 38-257.

| # | declaration | in Vas | in LA23 after | axioms |
|---|---|---|---|---|
| 1 | `MOD_4_CASES_p23` | yes | no | `[propext, Quot.sound]` (standard subset; same as HEAD) |
| 2 | `ab4_assumption_reduction_p23` | yes | no | std + `sorryAx` |
| 3 | `ab4_assumption_reduction2_p23` | yes | no | std + `sorryAx` |
| 4 | `ab4_assumption_reduction_sym_p23` | yes | no | std + `sorryAx` |
| 5 | `PERIODIC_INJ_MOD_p23` | yes | no | `[propext, Quot.sound]` (standard subset; same as HEAD) |
| 6 | `deform_azim_sum_p23` | yes | no | std + `sorryAx` |
| 7 | `NEHXMWH_p23` | yes | no | std + `sorryAx` |
| 8 | `BZQNDMN_p23` | yes | no | std + `sorryAx` |
| 9 | `JOTSWIX_p23` | yes | no | std + `sorryAx` |
| 10 | `LEMMA_PWE1_p23` | yes | no | std + `sorryAx` |
| 11 | `LEMMA_PWE2_p23` | yes | no | std + `sorryAx` |
| 12 | `LINDIH_11_p23` | yes | no | std + `sorryAx` |
| 13 | `LEMMA_PWE3_p23` | yes | no | std + `sorryAx` |
| 14 | `LEMMA_PWE4_p23` | yes | no | std + `sorryAx` |

(Table order matches donor order; charter §3 numbering differs slightly, all 14
accounted for.)

## 2. Byte-check

`b/bytecheck.sh`, log `logs/bytecheck.log` — **RESULT: PASS**

- block HEAD 427-646 vs Vas 38-257: `cmp` EQUAL, 220 lines, md5 both
  `e04bda9c1d98dc28495ce9a8eaab6cd9`.
- 14 declaration signature lines: multiset EQUAL.
- block `sorry`: HEAD 12 / Vas 12.
- global `^\s*sorry\s*$` over `lean/Kepler/Text/*.lean`: HEAD **43381** = WT
  **43381**.
- LA23 `^import` lines: 8 lines, byte-identical.
- new module imports exactly: `LocalAuto1`, `LocalAuto21`, `LocalAuto22`,
  `LocalAuto23`, `Mathlib`.
- `patch.diff` added lines: 12 `sorry` (the moved lines) / removed 12; no
  `axiom` / `admit` / `native_decide`.

## 3. Shadow compilation (island protocol, 1 lean at a time)

Farm hardlink mirror: 7,259 oleans; each target olean `rm`'d before compile so
main `.lake` was never written. Guard passed before every run
(`[guard] go (lean=0 rss=0.0GB p=1)`).

| module | RC | errors | notes |
|---|---|---|---|
| `LocalAuto23` (patched donor) | 0 | 0 | 18.29 s / 6.39 GB peak RSS / 0 swaps |
| `LocalAuto23Vas` (new) | 0 | 0 | 12 `sorry` warnings (expected); 3.80 s / 5.80 GB |
| `LocalAuto25` (consumer) | 0 | 0 | 7.88 s / 6.07 GB |

No import-inconsistency error; LA22/LA21 rebuild contingency not triggered.

## 4. Probes

Post-move probe (imports `LocalAuto23Vas` + `LocalAuto25`) RC=0. HEAD baseline
was rebuilt from the pre-move blob in a separate farm and probed with the same
16 `#print axioms` lines; RC=0, and the two output sets are **line-for-line
identical** (`cmp` on `logs/probe_wt.ax` vs `logs/probe_head.ax`, 16 lines,
13 with `sorryAx`).

- 2 moved proved items: standard-three subset, no `sorryAx`
  (`MOD_4_CASES_p23`, `PERIODIC_INJ_MOD_p23` — both `[propext, Quot.sound]`,
  identical to HEAD).
- 12 moved sorry items: `[propext, sorryAx, Classical.choice, Quot.sound]`.
- `TUAPYYU1_p25`: `[propext, sorryAx, Classical.choice, Quot.sound]` (unchanged).
- `ASSWPOW_p25`: `[propext, Classical.choice, Quot.sound]`.

## 5. Zero-change attestation

- **Zero sorry delta:** global Text count identical (43381 = 43381); 12 moved,
  not added.
- **Zero statement/proof-body edits:** whole 220-line block byte-identical.
- **Zero forbidden items:** no new `axiom` / `admit` / `native_decide` / `sorry`.
- **No existing import line changed:** LA23 `^import` byte-identical; no other
  tracked file touched.
- **Doc-only donor edit:** FILE MAP Section A description (+6/−5 comment lines)
  lists the 14 names as moved to `LocalAuto23Vas`; remaining Section A entries
  (`taum_attains_inf_p23`, `TAUM_EXTREMAL_p23`, `TAUM_STD_POS_p23`,
  `LFLACKU_p23`, `s_init_list_alt_p23`, `JEJTVGB_case_breakdown_p23`) kept.
  No code line changed.
- LocalConcl untouched.

## 6. Charter §5 invariant table

| # | invariant | result |
|---|---|---|
| 1 | statements byte-identical | PASS — block md5 equal |
| 2 | sorry zero delta | PASS — block 12/12; global 43381=43381 |
| 3 | zero forbidden items | PASS — added lines none |
| 4 | import surface | PASS — LA23 8 import lines equal; new module upstream-only |
| 5 | no consumer breakage | PASS — zero code refs; LA25 compiles RC=0; new module is sink |
| 6 | root face md5 `246e952c...` | NOT RUN in lane (charter §6.3 = orchestrator); structural argument: zero references + import surface unchanged, so e2e cone constants unchanged |

## 7. Patch apply validation

- `git apply --check -p1` on clean worktree @`815775f6`: RC=0.
- `git apply --check -p1` on clean worktree @current main HEAD `d0838027`: RC=0.
- Applying in the clean tree reproduces both files `cmp`-identical to the tested
  worktree.

## 8. Anomalies / UNRESOLVED

- Main repo HEAD advanced `815775f6 -> d0838027` mid-lane; the delta is docs-only
  (`docs/handoff-2026-11-13.md`, `docs/priority-queue.md`), no `lean/` changes.
  Patch was checked against both bases.
- Charter status flip to `LANDED` is intentionally **not** in this patch: the
  lane cannot commit, so the orchestrator sets it at commit time (charter §6/§8,
  pq §1/§8 land together per AGENTS §5).
- No other anomalies. **UNRESOLVED: none.**
