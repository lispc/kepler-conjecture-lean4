# PA25 leaf-rank lane — DELIVERY (2026-10-22)

Workspace: /tmp/p4p5 @ main HEAD 6014bf6d.
Lane file (only tracked file touched): `lean/Kepler/Text/PackingAuto25.lean`.
Diff: 3 hunks, +207/−3; each hunk deletes exactly one `  sorry` line; no statement,
docstring or existing proof line was changed. No `admit` / `native_decide` / new axiom
/ new `sorry` was added (verified on the diff).

## Axiom-audit caveat (important)

Lean's `#print axioms` traverses statement types and unfolds `def` bodies
(Lean/Util/CollectAxioms.lean:60-62). This project's `cc_data_v8` literally contains
`ccCell`, whose definition reaches `ccUh = Classical.choose (cc_uh_exists ...)`, and
`cc_uh_exists`'s proof consumes the pre-existing sorried `cc_pe_exists`. Therefore
**any** theorem whose statement mentions `cc_data_v8`/`s_leaf` reports `sorryAx` even
for `fun h => h`; machine evidence:

```
theorem probe_cc_id : cc_bool_prep_v11 (cc_data_v8 V f u0 u1) →
    cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := fun h => h
#print axioms probe_cc_id
-- [propext, sorryAx, Classical.choice, Quot.sound]
```

So for `cc_bool_model_data` (and `cc_prep_model_data`) the literal "#print axioms =
standard three" gate is unsatisfiable at statement level, independently of the proof.
As the operational criterion matching the e2e source map, we used a proof-call-graph
audit (`/tmp/valax3.lean`): traverse the proof value, unfold *theorem* values, treat
`def`s as atoms (they belong to the frozen statement), and report axiom constants.
The audit scripts and raw outputs are in this snapshot (`valax3.lean`,
`proof_call_axioms_final.log`).

## Targets

### 1. `cc_prep_model_data` (PA25:3845) — BLOCKED (no edit)
- Still a direct source (`sorry` at :3851).
- HOL proof (OXLZLEZ3.hl:4021-4105) proves `cc_4 (i+1)` unconditionally using
  witness `cc_uh V [u0,u1,f (i+1)]` and a `CC_KE_34` case split:
  k=4 branch → `K4_CC_WI_ALT`; k=3 branch → `K4_CC_WIM` (after flipping the stem).
- Lean `K4_CC_WI_ALT` (:3450) / `K4_CC_WIM` (:3460) are direct e2e sources and are
  themselves built on `CC_CELL_SUBSET_WEDGE` (:3395), `LEAF_RANK4_CHI_MSB_ALT`
  (:3428), `CC_CELL_WEDGE_MATCH_UH` (:3438), `MCELL4_REPARAM` (:3360) and
  `K4_CHI_MSB_POS` (PA18) — all open. Closing `cc_prep_model_data` therefore requires
  the whole K4/K3 wedge edge-rigidity kit (~6+ upstream proofs), not a lane-sized gap.
- No debt-moving edit was made.

### 2. `cc_bool_model_data` (PA25:3727) — CLOSED (proof-call clean)
- Proof: 107 lines after the statement (block :3727-:3841).
- Structure (HOL OXLZLEZ3.hl:3926-4020 mirrored):
  card ≠ 0; six periodicities via `cc_bool_data` + `hr.2.1`; three mutual exclusions
  (`crit∧super`/`crit∧sub` by linarith, `super∧sub` via `mi_hminus_lt_h0` + `hplus`);
  `4cell → crit ∨ subcrit ∨ supercrit` by real trichotomy; `small_eta → small` by
  symmetry reduction + **`JSPEVYT_EXPLICIT`** (not `JSP_BOUNDS`) + `Packing.dist_ge_two`.
- Axioms:
  - `#print axioms` → `[propext, sorryAx, Classical.choice, Quot.sound]`.
    The `sorryAx` is statement-level only (see caveat above; identical for `fun h => h`).
  - proof-call-graph audit → `[propext, Classical.choice, Quot.sound]` (no sorryAx),
    19858 theorem nodes visited.
- New sources: none. `cc_bool_model_data` leaves the direct-source list; every theorem
  it calls is either clean or was proved in this lane. (`JSPEVYT_EXPLICIT` was a latent
  non-reachable sorry and is now clean; `JSP_BOUNDS` likewise.)

### 3. `real_model_sum_azim` (PA25:6585) — BLOCKED (no edit)
- Reduction is fully mapped and would be short: `ORDER_AZIM_SUM2Pi0` (clean:
  `[propext, choice, Quot.sound]`) applied to `g := f`, with
  `g n = g 0` from `hr.2.1 0`, strict order from `hr.2.2`, non-collinearity from
  `LEAF_RANK_COLLINEAR`; the only missing input is the pointwise identity
  `azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i+1))`, i.e. target 4.
- Using `pkLeafRankAzimPointwise` as-is would move debt (it is a direct source), so no
  edit was made.

### 4. `pkLeafRankAzimPointwise` (PA25:6647) — BLOCKED (no edit)
- HOL proof (OXLZLEZ3.hl:1407-1445) is a single invocation of `REUHADY`; there is no
  alternative HOL route.
- Candidate circuments all fail the no-new-debt rule:
  - `c_4_azim_mcell_dih_y` (:5918) calls `LEAF_RANK_REUHADY` itself (circular) and
    `CC_4_PROPS` (proof-tainted; :5568).
  - `CC_3_PROPS` (:6464) has the identity in its conclusion but its proof consumes
    `K3_CC_WI_ALT`/`K3_CC_WIM_ALT` (direct sources) via `NO_4CELL_IMP_K3`.
  - PA24 bridge: `REUHADY_p24` and `REUHADY1` still print `sorryAx` at this HEAD
    (`/tmp/probe_pa24.log`), so importing PA24 would introduce a new sorry dependency.
- `LEAF_RANK_REUHADY` (:2409) remains a direct source; its only known proof is
  `REUHADY` (itself still `sorry` at PA25:1797).

## Verification

```
cd /tmp/p4p5/lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 19 lake build Kepler.Text.PackingAuto25    # EXIT=0, 8711 jobs, real 26.68 s
```

Sorries (bare `  sorry` bodies): 86 → 83 (three removed: JSPEVYT_EXPLICIT,
cc_bool_model_data, JSP_BOUNDS). No other tracked file modified.
`git status --porcelain` in /tmp/p4p5: only `M lean/Kepler/Text/PackingAuto25.lean`.

Raw evidence in this directory:
- `pa25_lane.diff` — full read-only `git diff` (3 hunks).
- `per_target/JSPEVYT_EXPLICIT.diff`, `per_target/JSP_BOUNDS.diff`,
  `per_target/cc_bool_model_data.diff` — hunk split.
- `pa25_build_final.log` — final forced rebuild (artifacts deleted first).
- `print_axioms_final.log` — `#print axioms` raw output.
- `proof_call_axioms_final.log` — proof-call-graph audit raw output.
- `probe_ax.log`, `probe_ax3.log`, `probe_pa24.log` — pre-work probes
  (statement-taint evidence, PA24 status).
- `valax3.lean` — the proof-call-graph checker source.
- `SCOUT.md`, `PROGRESS.md`.
