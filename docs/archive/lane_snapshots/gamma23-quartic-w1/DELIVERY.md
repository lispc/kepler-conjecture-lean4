# DELIVERY — lane `gamma23-quartic-w1`

**Date:** 2026-11-30.  **Toolchain:** Lean 4.36.0 (`leanprover--lean4---v4.36.0`),
Mathlib `fc4f59e577fe`.  **Workdir:** `/tmp/gamma23-quartic-w1`.
**Snapshot:** `~/c17_backup/lane_snapshots/gamma23-quartic-w1/`.
**Main repo: zero changes by this lane** (`git status --porcelain` = 0 entries at
gate time, HEAD `9d5398e1`; the lane started at `852f204d`).  **Not landed, not pushed.**

## 1. Verdict

* **NO-GO — the decisive gate fails, pinned to the method** (AGENTS §7.2):
  *independent per-slot `dihXf` enclosures consumed by
  `Pocket.pocket_g23_of_data` / `Cell3.gamma3X_000_lb`, on the window-feasible
  set of the Gate box, without subdivision.*  Rigorous: whatever produces the
  per-slot data (univariate quartics included), the assembled bound is at most
  `−0.48` per cell on the `m = 1` slice and `−1.78` on `m = 0`, against the
  required `> +0.0094` (`PLAN.md` §2.1).  Per the workorder's stop clause the
  lane stopped the per-slot route at Phase 0; the slot-level gaps are in
  `PLAN.md` §2.3.
* **The workorder's premise is confirmed and sharpened (exact):** every slot
  tangent `R = −Δ4/√(4·x1·D6)` is monotone in at least two of `(U,V,W)` on the
  Gate box — the three spoke slots in **all three** (single-box Bernstein
  certificates), the three edge slots in the two non-own variables (the own
  variable has an exact sign change inside `D6 > 0`).  So each slot's extreme
  *is* a univariate problem.  It does not help: the assembly's loss comes from
  discarding the correlations *between* slots, not from loose slot extremes.
* **Phase 2 (`pocket_g23_of_data` instantiated ⇒ `pocketG23`)** was not
  reached and cannot be reached by this route.  Additionally the theorem as
  stated by the previous lane is **not instantiable for `y1 > 2.52`** at all
  (ERRATA E3; the missing half is supplied as `Cell3LbM0`).
* **Phase 1 delivered, standard three** — five new modules, 20 audited
  declarations, all `[propext, Classical.choice, Quot.sound]`, no `sorryAx`,
  under the default heartbeat limit (no `maxHeartbeats` option in the sources).  The gate's *logic* is kernel-checked
  (`GateWitness.hL_false`); its numeric premises are explicit hypotheses.
* **Three ERRATA on lane `gamma23-solidangle-w1`** (§4) and two new measured
  facts that change the target: the leaf as stated has margin `≤ 0.0024`, not
  `0.0135`; the pocket leaf (with the `eta`/`rad2` hypotheses) has `≈ 0.0217`.
* **Cover interface:** `PocketIface` states the leaf to target for
  `txqtpvcClosed` (the pocket leaf) and proves it yields the six-way
  disjunction.

## 2. The decisive gate (the workorder's Phase 2 question)

"Can `pocket_g23_of_data` be instantiated with per-slot univariate-quartic
extreme data so that `hL` holds?"

| `h0cut` slice | best per-cell bound the method can reach (est.) | rigorous upper bound | needed per cell | outcome |
|---|---:|---:|---:|---|
| `m = 1` | −1.177 | `≤ −0.482` | +0.0099 | **`hL` false** |
| `m = 0` | −2.731 | `≤ −1.784` | +0.0106 | **`hL` false** (and the previous lane's theorem is not instantiable there: E3) |

Totals: `≤ −0.949` (m = 1), `≤ −3.553` (m = 0) versus `> 0.0171`.

**Where it is stuck, precisely** (`PLAN.md` §2.3): at the feasible minimizer of
`gamma3` the two spoke slots `a1`, `a3` are exactly `π/2` but their suprema
over the admissible set are `2.19–2.92`; with `a2` they account for
`0.90` (m = 1) resp. `2.25` (m = 0) of the `1.05` / `2.38` loss.  No single
slot's monotonicity fails; what fails is independence.  What would be needed:
a *joint* certificate (coupling the slots with each other and with the
window) — see §5.

**Pinning per AGENTS §7.2.**

* *Original proposition (the leaf):* **not judged false.**  Measured true on
  the admissible set with margin `≤ 0.002448` as stated (L1) resp. `≈ 0.021688`
  as the pocket leaf (L2).  Whether `inf (L1) > 0.0171` is **UNRESOLVED**
  (search-based evidence: structured scan + 402-start hill-climbing).
* *Method (independent per-slot enclosures, no subdivision):* **NO-GO**,
  rigorous, "current statement of the assembly", any engine.
* *Optimisation target (univariate-quartic slot extremes):* achieved in
  Phase 0; immaterial to closing.
* *Subdivision:* measured to `sub = 8` (512 cells): `−1.30`.  Finer subdivision
  **UNRESOLVED** (current budget; not extrapolated).

## 3. Machine evidence

All numbers live in `PLAN.md` (§1 checklist, §2 budget, §3 leaf thinness,
§5 joint budget); raw outputs in `logs/p0_mono.out`, `logs/p0_gate.out`,
`logs/p0_thin.out`, `logs/p0_thin2.out`, `logs/p0_joint.out`; scripts in
`gen/`.  The checklist is exact rational arithmetic; the gate's witness points
are exact rationals re-verified at 50 digits; the "best" numbers are
hill-climbed estimates and are labelled so.

## 4. ERRATA

Against lane `gamma23-solidangle-w1` (unlanded; for the orchestrator's ledger —
this lane did not write to the main repo):

* **E1 — leaf margin.**  `DELIVERY.md` §2.2 / `Pocket.pocketG23` docstring:
  "min `γ23 = 0.030633` … margin `+0.0135`".  That is a sampled minimum.  On the
  same admissible set (Gate box ∧ window) `γ23 = 0.019548` at
  `y = (2.64862, 2, 2.25946, 2.82581, 2.38601, 2)`, `dihY = 1.94600` — margin
  `≤ 0.002448`.  Mechanism: cell `135` degenerates there (`γ3(135) = 0.000034`),
  and `eta135² = 2.0 > 1.34²`, i.e. the point is outside the pocket.
* **E2 — slot monotonicity.**  `DELIVERY.md` §5 / `PLAN.md` §5: "`a1↔U`,
  `a3↔U` non-monotone; only `a2` is monotone in all three".  Exactly:
  `a1` and `a3` are increasing in all three variables on the Gate box
  (`logs/p0_mono.out`, single-box certificates).
* **E3 — assembly not instantiable for `y1 > 2.52`.**
  `Pocket.pocket_g23_of_data` requires `0 ≤ lU ≤ lfun (√(y1²)/2)`; for
  `y1 > 2·h0` the right-hand side is negative (`Cell3LbM0.not_exists_lU`).
  The `m = 0` twin without `lU` is `Cell3LbM0.pocket_g23_of_data_m0`.
* **E4 — `Gate box ⊂ {D6 > 0}` is false** (implicit in the previous lane's
  use of `dlo ≤ D6` on the box): `D6 (2.6508², 5.76, 5.76) = −8.088`.
  Window-feasible points had `D6 > 0` in 154,418 of 154,418 samples; a proof
  is still needed before `gamma3X_000_lb`-type lemmas apply off the eta-set.

Against this lane's own intermediate states (already corrected in the sources;
recorded so the wrong explanations are not reused):

* an early `CurveKit` attributed a failing `ring` to "ℝ instance-path
  divergence" and to `π·π⁻¹`; the real cause was a **variable-shadowing bug**
  (`curveG3` parameterised by `mm1 mm2` and compared with `gamma3X`, which
  uses the constants `Kepler.Text.mm1/mm2`);
* early `CurveKit` drafts defined `dtA`, `dtB`, `dt2` with the sign pattern of
  `+(p/s)'`; the final definitions are `(−p'·s + p·s')/s²` (checked against
  the analytic values `A'(4h0²) = 0.11411`, `B' = −0.18113`, `a2' = 0.30889`);
* a first `GateWitness` tried to derive `lo ≤ π` (it is a validity hypothesis);
  the kernel rejected it — now a `CellData` field.

Also: the workorder's base `c1b0210d` was 17 commits behind the HEAD at lane
start.

## 5. Lean — delivered modules (all standard three; `GATE.md` for the audit)

| module | lines (total / code) | declarations | what it proves |
|---|---:|---:|---|
| `QuadKit` | 124 / 71 | 4 | `bern4_pos`, `bern3_pos` (all-nonnegative Bernstein coefficients ⇒ polynomial ≥ 0 on `[a,b]`), `bern4_bracket`, `bern3_bracket` (`F ≥ lo`) — the parameterized univariate half of Phase 1 |
| `CurveKit` | 471 / 323 | 68 | `curveG3_eq` (**the `(4,4)`-curve is `gamma3X m 0 0 0 U 4 4`**), `deriv_curveG3` (derivative as a linear form in six atoms), `curve_antitone`, `curve_mono` (sign of `deriv` on `Ioo a b` ⇒ monotone on `Icc a b`; continuity/differentiability from `0 < U ∧ 0 < dC U`), `le_of_curve_antitone`, `le_of_curve_mono`, plus the slot congruences on the curve (`a1 = a3 = π/2`) |
| `GateWitness` | 251 / 161 | 8 | `asmCell_le` (assembly monotone in its data; slack `lo/ dlo/ λ/ m` maximised), `asmUB_le` (rational bound under constant enclosures), `asmC_le_levels` (per-cell `≤ −0.489` on the witness levels, slice `m = 1`), **`hL_false`** (no valid data satisfy `hL`) |
| `Cell3LbM0` | 185 / 143 | 4 | `not_exists_lU` (E3), `gamma3X_000_lb_m0`, `pocket_g23_of_data_m0` |
| `PocketIface` | 85 / 42 | 3 | `pocketLeafG23` (the pocket leaf), `pocketLeafG23_of_pocketG23`, `pocket_disjunct_of_pocketLeafG23` (cover interface) |
| **total** | **1,116 / 740** | **87** | |

Carried unchanged from lane `gamma23-solidangle-w1` (prerequisites, unlanded):
`Atn2Kit`, `Cell3`, `Pocket` (816 lines).

**What is conditional.**  `GateWitness.hL_false` is the only place where the
NO-GO touches Lean.  It proves the *logic*; its numeric premises are
hypotheses: (i) `mm1 ∈ [1.0120, 1.0121]`, `0 ≤ mm2 ≤ 0.0255`, `π ≤ 3.14160`
(true at 30 digits; no rational bounds of `mm1/mm2` exist in the Text tree),
(ii) the witness levels `1.1445 ≤ sup dih_A`, … over the admissible set
(feasible rational points in `gen/p0_gate.py`, verified at 50 digits; each is
twelve `dihXf` evaluations plus window feasibility, not yet proved in Lean),
(iii) `dlo ≤ 23.44` (`D6`'s vertex maximum, exact).  So the NO-GO is
*rigorous numerically* and *kernel-checked conditionally*; discharging
(i)–(ii) in Lean would need the constants kit.

**Not built** (moot after the gate): per-slot rational data certificates, a
generated `CurveCert`, the `pocketG23` instantiation.

## 6. The joint route — measured budget for the next lane (not a verdict)

`PLAN.md` §5 lists (J1)–(J3) and the six obligations (a)–(f).  Headline:
`γ3 ≥ ℓ = 0.009363` per cell on the eta-set, `sup (d126 + d135) ≈ 2.0890` on the
pocket, uniform bound `0.017582` (margin `0.000482`), true pocket minimum
`0.038788` (margin `0.021688`).  `CurveKit` is the univariate piece of (b).
The binding cost is (c): a `≥ 1e-4`-accurate enclosure of
`γ3(4h0², 4, 4)` (`π, mm1, mm2, √, arctan`; `mm1` contains `arccos(1/3)`).

## 7. Costs and process notes

* Builds: `GATE.md` §1 (≤ 9.9 s and ≤ 5.52 GB per module, one `lean` at a
  time).  About 45 single-file compiles over the lane, including probes and
  iteration; the authoritative build is the last clean one.
* **Stop-loss exceeded on one file (honest):** `CurveKit` went through ≈ 20
  patch rounds before the root causes were found (variable shadowing; `simpa`
  vs `exact` on `HasDerivAt` chains; `unfold` order; `AntitoneOn` argument
  order) — AGENTS §7's "3 rounds" was passed.  What finally worked, and is the
  reusable lesson: write a *probe* that pins every Mathlib signature, then
  rewrite the file whole with `have h : HasDerivAt (fun x => …) (value) U :=
  term` steps (clean explicit types, no `simpa`).
* Pitfall-register candidates (not added by this lane; main repo read-only):
  the eight items above, plus "a `have h : 0 ≤ 1 / 3.14160 := by positivity`
  without a type ascription elaborates the numeral as `Float`", "`norm_num`
  does not evaluate products containing `1 / 3.14160` — cross-multiply with
  `le_div_iff₀`", "zsh does not word-split `set -- $var`", and the
  `gate_collect.sh` backtick incident (`GATE.md` §6).

## 8. Files

| path | what |
|---|---|
| `PLAN.md` | object / method / original proof object; the exact 12-slot checklist; the budget (rigorous bound, slot-level gaps, subdivision); the two leaf statements; the joint budget |
| `DELIVERY.md` | this file |
| `GATE.md` | build table, verbatim `#print axioms`, token check, main-repo status, pool shadow check, incident note |
| `patch.diff` | 8 new modules (3 prerequisites + 5 new), both sides `a/lean/… b/lean/…`, `git apply --check` PASS at `9d5398e1` |
| `patch-own.diff` | the 5 new modules only (use if the prerequisites land first) |
| `src/Kepler/Nli/Gamma23/*.lean` | the five new modules (byte-identical to `patch-own.diff`) |
| `gen/` | `p0lib.py`, `p0_mono.py` (exact checklist), `p0_gate.py` (decisive gate), `p0_thin.py`, `p0_thin2.py` (leaf thinness), `p0_joint.py`, `mirror.py` (previous lane's), `gate_collect.sh`, `default_hb_test.sh`; `exploratory/` = superseded first-pass scans (`p0_a…j.py`) |
| `logs/` | authoritative build logs, `gate_collect.txt`, `axioms_verbatim.txt`, `apply_check.txt`, numeric outputs, `default_hb/`, `iter/` (superseded build logs) |
| `env.sh`, `build.sh` | lane harness (island `lean -o`, guard, no `exec`, no `lake`) |
| `SHA256SUMS` | every snapshot file; 0 symlinks |

The pool (588 MB, copy-style, 0 symlinks) is not in the snapshot; rebuild it
by `cp -R /tmp/gamma23-solidangle-w1/pool` (or the `txqtpvc-6d-w1` pool) and
running `build.sh` in dependency order.
