# lflacku-w1 DELIVERY — JOTSWIX twin module + LA16 rewire

Lane: `lflacku-w1` (worktree `/tmp/lflacku-w1` @ `b5d73ee9`, detached).
Date: 2026-11-14.  No commit / no push (orchestrator lands).

## 0. Bottom line

| item | state |
|---|---|
| `lean/Kepler/Text/LocalAuto23Jotswix.lean` (new, 548 lines) | **rc=0 / 0 errors**, 0 forbidden tokens |
| `TAUM_EXTREMAL_p23'` | **PROVED**, `#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| `TAUM_STD_POS_p23'` | **PROVED**, standard three |
| `LFLACKU_p23'` | **PROVED**, standard three |
| `LocalAuto16` rewire (+1 import, `:497` rename) | **rc=0 / 0 errors**; `JEJTVGB_case_breakdown_p16` axioms = standard three + `sorryAx` (expected: the other 22 arrows) |
| `taum_attains_inf_p23'` (ORDERS phase A headline twin) | **UNRESOLVED — NOT DELIVERED**. See §2: the LA23 statement is *not* the HOL statement (HOL's six box hypotheses are missing), so the planned continuity+compactness route does not apply. Hole closed by a **private box-bounded** version (`taum_attains_inf_box_jx`, proven) that feeds `TAUM_EXTREMAL_p23'`. |
| LA23 original 4 declarations | untouched (0 diff lines), still orphans |

Cone effect: `LocalAuto16:497` no longer consumes `LFLACKU_p23` (LA23 `sorry`); it consumes
`LFLACKU_p23'` whose axiom face is standard three.  The `sorryAx` still visible on
`JEJTVGB_case_breakdown_p16` comes from the other 22 terminal arrows (OCBICBY et al.), not
from this lane.  Expected SORRIED delta: Text 2 → 1 (orchestrator's map decides the cone
membership of the LA23 orphans).

## 1. What is in the patches

### `patch_AD_newmodule.diff` (pure addition: +548 / −0)

New module `Kepler.Text.LocalAuto23Jotswix` (imports LA1 + SphereKit + LA22 + LA21 + LA38;
**no** `LocalAuto16` edge — verified, the only `LocalAuto16` occurrences are in the header
comment).  Contents:

* 19 `private` helpers:
  * continuity kit ported from `LocalAuto16:1012-1247` and renamed `_jx`
    (`atn2_eq_arctan_div_jx`, `continuousAt_atn2_comp_jx`, `continuousAt_dihXf_wrt{4,5,6}_jx`,
    `continuousAt_dihY_wrt{4,5,6}_jx`, `deltaY_rot{231564,312645}_jx`, `upsX_swap12_jx`,
    `real_continuous_dih_y_wrt{4,5,6}_jx`, `real_continuous_taum_jx`, `UPS_X_STD_POS_jx`);
  * `taum_attains_inf_box_jx` — HOL `JOTSWIX.hl:9` **with its six box hypotheses**
    (continuity from registry `4717061266` `deltaY > 0` + `UPS_X_STD_POS`, then
    `IsCompact.exists_isMinOn`);
  * `taum_rot_jx` / `taum_rotInv_jx` — the `(123)(456)` and `(132)(465)` rotations of `taum`
    derived from LA38 `taum_sym2`.
* 3 public theorems, statements byte-identical to LA23 (only the name primed; checked by a
  name-normalized structural diff — `logs/sigdiff.log`): `TAUM_EXTREMAL_p23'`,
  `TAUM_STD_POS_p23'`, `LFLACKU_p23'`.

Route provenance: B is HOL `JOTSWIX.hl:48` verbatim (attain-inf + interior-point contradiction
via LA22 `LEMMA_1834976363_p22`, `xrr_simple_lower/upper_bound_p22`, `UPS_X_STD_POS`);
C is `JOTSWIX.hl:108` (three `TAUM_EXTREMAL` rounds + registry `5541487347` and
`OMKYNLT 3336871894` + `taum_sym2`); D is `JOTSWIX.hl:191`
(`pos_imp_scs_arrow_empty_p22` + `taustar_taum_dfun` at
`scs3I1 = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2h0)) (csAdj 3 (2h0) 6)`, `isEarV39` false
because `dTame 3 = 0 ≠ 0.11`, empty `J` kills the `0.1*(±1)*(...)` term, residue =
`TAUM_STD_POS`).

### `patch_E_rewire.diff` (rewire: +2 / −1, single file, single hunk + one import line)

```
@@ -106,6 +106,7 @@
 import Kepler.Text.LocalAuto23
+import Kepler.Text.LocalAuto23Jotswix
@@ -493,7 +494,7 @@
-  · exact (scs_arrow_sing_empty_p22 scs3I1).1 (LFLACKU_p23 h)
+  · exact (scs_arrow_sing_empty_p22 scs3I1).1 (LFLACKU_p23' h)
```

Deletion face = exactly 1 line (the old call site); no declaration removed, no statement
touched, LA23 untouched.

## 2. Phase A blocker (why `taum_attains_inf_p23'` is not in the module)

**The LA23 statement is not the HOL statement.**  HOL `JOTSWIX.hl:9` proves

```
main_nonlinear_terminal_v11 ==> (!y1..y6. 2<=y1 /\ y1<=2*h0 /\ ... /\ 2<=y6 /\ y6<=2*h0 ==>
   ?y4'. 2<=y4' /\ y4'<=2*h0 /\ (!y4. 2<=y4 /\ y4<=2*h0 ==> taum y1 y2 y3 y4' y5 y6 <= taum ...))
```

i.e. **all six** slots carry the box hypotheses.  The LA23 transcription (`LocalAuto23:273`)
keeps only `(y1 y2 y3 y5 y6 : ℝ)` as parameters and puts **no hypotheses at all** on them, so
it asserts strictly more.

Consequences (machine-checked / numeric):

1. The HOL proof route is unavailable: `deltaY` has no known sign, so `real_continuous_taum`
   (which needs `0 < deltaY`, `0 < y1,y2,y3`, `0 < upsX ...`) cannot be applied, and
   `taum` genuinely fails to be continuous in the `y4` slot.  Witness
   (`logs/witness_A_discontinuity.log`): at `y = (10, √20, √30, √32, √30)` the function
   `q ↦ taum y1 y2 y3 q y5 y6` is piecewise constant with a jump
   `2.069585 → 13.692495` at `q = √5.9 = 2.4289915603` (inside `[2, 2.52]`).
   Mechanism: `dihXf = π/2 + atn2 (sqrt (4 x1 deltaX)) (-deltaX4)`; when `deltaX ≤ 0` the
   first `atn2` argument is 0, and `atn2` jumps along the ray `{y = 0, x ≤ 0}`, i.e. wherever
   `deltaX4 = 0`.  Each of the three `taum` summands is a `0 / π` step there, weighted by
   `w(y) = 1 + const1·(y−2)/0.52`, so `taum` is a step function of `y4`.
2. This does *not* refute the LA23 statement (in the witness the minimum is still attained on
   the constant pieces), but it does mean the statement needs a jump-structure analysis that
   the work order's route (`IsCompact.exists_isMinOn` + `δY>0`/`upsX>0` side conditions)
   cannot supply.  Structural facts established while scoping it (for whoever picks this up):
   * all three summands share the same `deltaX` value (they are diagonal `S3` permutations of
     one tuple), so `q ↦ deltaX(y1²,y2²,y3²,q²,y5²,y6²)` is a downward parabola in `u = q²`;
     `{deltaX > 0}` is a single interval `(α, β)`;
   * on `{deltaX < 0}` every summand is locally constant (`0` or `π`, with a `3π/2` spike at
     its own `deltaX4`-zero); on `{deltaX > 0}` every summand is smooth;
   * the slot-4 summand is nondecreasing with upward jumps (its `deltaX4`-zero is the parabola
     vertex: `dθ/dx4 = 2x1(r + E²/r)/(r²+E²) > 0`); the slot-5/6 summands are not monotone;
   * therefore the only non-attainment candidates are the one-sided limits at the two
     boundaries `α, β` where two of the three `deltaX4`-zeros coincide with `deltaX = 0`
     (codimension-2 configurations, mixed-sign weights).  A complete proof needs this finite
     sign analysis; estimate 300–450 lines of case work, over the lane's stop-loss;
   * a numeric Newton solve for exactly that codimension-2 locus (fix `y1,y3`, solve
     `deltaX = E2 = E3 = 0` in `(α,y5,y6)`, weights `w(y2)<0<w(y3)`) converged 12 times and in
     **every** case the left-hand signs of `E2`/`E3` agreed — which is precisely the condition
     under which the boundary one-sided limit is *not* a strict unattained infimum
     (`v2 = v3 = 0` ⇒ `L- = 0` is attained; `v2 = v3 = π` ⇒ `L+ = L-`).  So the statement is
     plausibly true, but a proof must establish that same-sign structural lemma for slots 5/6,
     i.e. it is a genuine research-grade case analysis, not a compactness argument.
3. HOL's *actual* statement is proven here as the private `taum_attains_inf_box_jx` and is what
   `TAUM_EXTREMAL_p23'` consumes, so the cone-relevant chain is complete.

**Recommendation (SF channel, not done here):** add the six box hypotheses to
`LocalAuto23.taum_attains_inf_p23` (restoring the verbatim HOL `JOTSWIX.hl:9` shape).  With
them the twin is a ~40-line continuity+compactness proof — the "with box" version already in
this module (`taum_attains_inf_box_jx`) becomes the public twin by just renaming.  That would
also clear the last LA23 Section A unproved placeholder.

## 3. Verification performed in the lane

* Module direct compile (single `nice -n 19 lean`, `-R /tmp/lflacku-w1/lean -o ...`):
  **RC=0, 0 errors** — `logs/module_compile.log`.
* `LocalAuto16` direct compile after the rewire: **RC=0, 0 errors** — `logs/la16_compile.log`
  (log also carries LA16's own trailing `#print axioms` lines: the kit lemmas are standard
  three).
* Probes (symlink pool `/tmp/lflacku-w1/pool`, never the main pool):
  * `logs/probe_module.log`: `TAUM_EXTREMAL_p23'` / `TAUM_STD_POS_p23'` / `LFLACKU_p23'` all
    `[propext, Classical.choice, Quot.sound]`.
  * `logs/probe_rewire.log` (after importing the rewired `LocalAuto16`):
    `LFLACKU_p23'` standard three; `JEJTVGB_case_breakdown_p16` standard three + `sorryAx`
    (expected — the other 22 arrows); `LFLACKU_p23` still `sorryAx` (LA23 untouched).
* Patches: `git apply --check` PASS for both against a clean worktree at `b5d73ee9`, then
  applied in a scratch worktree `/tmp/lflacku-check` and `cmp`-verified **byte-identical** to
  the lane's files.
* Patch headers: `a/lean/Kepler/Text/...` / `b/lean/Kepler/Text/...`
  (new file: `--- /dev/null`, `+++ b/lean/...`).
* Forbidden tokens in added lines: 0 (`axiom|admit|native_decide|sorry` — grep clean).
* Main repo tracked files: unchanged (all work in `/tmp/lflacku-w1`); LA23 diff = 0 lines.

## 4. Files

```
~/c17_backup/lane_snapshots/lflacku-w1/
  DELIVERY.md  Evidence.md  STATUS.md
  patch_AD_newmodule.diff   (+548/−0, new module)
  patch_E_rewire.diff       (+2/−1, LA16 rewire)
  b/LocalAuto16.lean.base  b/LocalAuto23.lean.base
  logs/{module_compile,la16_compile,probe_module,probe_rewire,sigdiff,witness_A_discontinuity}.log
```

## 5. Not done / out of scope

* `taum_attains_inf_p23'` — see §2 (UNRESOLVED; SF recommendation).
* No `lake build`, no `auto_gate.sh`, no map instruments, no root probe (orchestrator's).
* No commit / no push; main repo untouched.
