# DELIVERY — `hlp-h1a-g8-geocorex-w1` (Phase H1a: G8 Closure + `LpGeoCoreR2` / `LpGeoCoreX` Assembly)

- **Date**: 2026-12-10
- **Toolchain**: Lean `leanprover/lean4:v4.32.2`, standalone `nice -n 19 lean --threads=1` under cooperative slot guard
- **Scope**: Pure addition of two modules (`LpGeoG8Box.lean`, `LpGeoCoreXBody.lean`); zero edits to main repo tracked files or `.lake`; zero new `axiom` / `sorry` / `admit` / `native_decide`.

---

## §0 Executive Verdicts

1. **Task 1 — G8 (`dartStd4Box`, incl. `y5/y6 ≤ 2.52` half): 100% CLOSED UNCONDITIONALLY (`rc=0`, Standard Three)**
   - **Module**: `lean/Kepler/Text/LP/GeoCore/LpGeoG8Box.lean` (205 lines; imports ONLY lightweight `LpModelSatR2` (~383 KB `.olean`), safe for all 19,237 M3 leaves!).
   - **Key breakthrough (Certificate half)**: Earlier M1/M3 lanes looked at `y5_hi`/`y6_hi` (rhs = `3`), overlooking that `isClosedRootFam97` ALREADY contains:
     - `.yy10` (`isStdExactHeadFam`, `LpSemFamX.lean:398`): `P (ye (dr g k)) ≤ 63/25 = 2.52`;
     - `.inl .y5_def` (`isUncondHeadFam`, `LPRecipeG5Bridge.lean:618`): `P (y5 (dr g j)) ≤ P (ye (g.prevDart (dr g j)))`;
     - `.inl .y6_def` (`isUncondHeadFam`, `LPRecipeG5Bridge.lean:622`): `P (y6 (dr g j)) ≤ P (ye (dr g j))`.
   - Combined with pure `GraphData` membership (`dk_mem_darts`, `prevDart_mem_darts` — valid for ANY `g : GraphData`, no `GoodList` needed!) and `dartStd4Box_hi89_of_modelSatR2`, we prove:
     - `G8Box.dartStd4Box_of_modelSatR2 : ModelSatR2 g true P → i ∈ dartKIdx g 4 → dartStd4Box g P i`
     - `G8Box.famGuard2_ineq119_of_modelSatR2` / `G8Box.famGuard2_ineq120_of_modelSatR2`
     - `G8Box.mSatRX_ineq119_of_modelSatR2` / `G8Box.mSatRX_ineq120_of_modelSatR2`
     - **Impact**: Eliminates `hbox119`/`hbox120` completely from ALL 19,237 M3 leaves with ZERO extra hypotheses and ZERO per-graph `decide` witnesses!
   - **Geometric half**: `G8Box.dartStd4Box_of_ctx : LpGeoCtx → ctx.E = ESTD ctx.V → i ∈ dartKIdx ctx.gdata 4 → dartStd4Box ctx.gdata ctx.P i` directly from `y5_hi_std2`/`y6_hi_std2`/`y8_hi_std`/`y9_hi_std` (HOL `lp_ineqs_quads.vhl:63-67`, `lp_ineqs_proofs2.vhl:970`).

2. **Task 2a — `LpGeoCoreR2` (`Kepler.Text.LP.GeoCore.GeoCoreR2.LpGeoCoreR2`): 100% CLOSED UNCONDITIONALLY (`rc=0`, Standard Three)**
   - **Module**: `lean/Kepler/Text/LP/GeoCore/LpGeoCoreXBody.lean` (451 lines).
   - Combines `G8Box.dartStd4Box_of_ctx` + `LpGeoD1Assembly.ineq119TauVEF_uncond` / `dart4_tauVEF_eq_tauq` to close `ineq119` and `ineq120` unconditionally (`mSatRX_ineq119_uncond`, `mSatRX_ineq120_uncond`), then closes ALL 226 `FamX` arms of `ModelSatR2` (`modelSatR2_of_ctx`) and proves:
     - **`GeoCoreXBody.LpGeoCoreR2_closed : LpGeoCoreR2`** (closes the UNRESOLVED geo core at `LpGeoCoreR2.lean:50`!)
     - Direct 1-line M4 wiring corollaries for `Kepler.Assembly.lpArchiveCertificatesDebt`:
       - `lpArchiveCertificates_of_coverR2_closed` (consumes `LpArchiveCertifiedR2`)
       - `lpArchiveCertificates_of_coverR2G_closed` (consumes `∀ hlpineq hmain, LpArchiveCertifiedR2G hlpineq hmain`)
       - `lpArchiveCertificates_of_coverR2G_of_R2_closed` (M3-compatible R2G path)
   - Note: `lpCoverBridgeR2` and `lpCoverBridgeR2G` BOTH consume `LpGeoCoreR2` directly (the certificate half `TreeOKR2` uses `ModelSatR2`, NOT `ModelSatX`!), so the entire geometric half for the R2 / R2G M4 bridge is now **100% CLOSED**.

3. **Task 2b — `LpGeoCoreX` (`Kepler.Text.LP.GeoCore.GeoCoreR2G.LpGeoCoreX`): 222 / 226 CLOSED UNCONDITIONALLY; EXACT 4-FAMILY DEF-FIX BUG IDENTIFIED IN FROZEN `LpModelSatX.lean:350-353`**
   - `GeoCoreXBody.modelSatX_222_of_ctx` proves **222 / 226** `FamX` constructors of `ModelSatX` unconditionally:
     - 116 / 116 M1 arms (`isM1TrueGuardArm`, via `modelSatR2_of_ctx`, including `ineq119` and `ineq120`),
     - 1 / 1 `.main` (vacuous),
     - 5 / 5 `.splitRow` arms (`crossdiag`, `yapex_sup_flat`, `tau5h`, `tauB4h`, `ineq118`),
     - 1 / 1 `.perimZ` (`Box4PerimZ.lo1 = 3` contradicts `y1Fan ≤ 2.52` on `V ⊆ ballAnnulus`),
     - 99 / 99 `dart3`/`dart3Big` M2 arms (`ineq0..70`, `ineq75..86`, `ineq88..103` via `LpModelSatXM2d3` + `ineq_tau3_tauVEF_std`).
   - **Exact 4-family residual (MATHEMATICALLY FALSE under frozen `LpModelSatX.lean:350-353`)**:
     - `LpModelSatX.lean`'s own header (`:25-35`) and `shapeOf` docstring (`:310-312`) explicitly specify that ALL 10 split-only families return `.splitRow` because `y4'_fan` is NOT a component of `LpVarX`.
     - However, lines `350-353` left 4 split-only arms returning `.dart4`/`.dart` instead of `.splitRow`:
       - `.ineq73` (`181212899 3`, HOL `lp_ineqs_proofs2.vhl:837-844` requires `sqrt8 ≤ y4'_fan d`): counterexample on standard quad `(y1..y3=2, y4'=2.52, y5=2.52, y6=2)` gives `azim = 1.448830 < 1.677778`.
       - `.ineq74` (`181212899 2`, HOL `lp_ineqs_proofs2.vhl:882-889` requires `sqrt8 ≤ y4'_fan d`): symmetric counterexample `1.448830 < 1.677778`.
       - `.ineq104` (`9995621667`, HOL `lp_ineqs_proofs2.vhl:927-931, 962-966` requires `3 ≤ y4'_fan d`): counterexample on standard quad `(2,2,2, y4'=2.52, 2,2)` gives `azim = 1.629230 < 2.090000`.
       - `.ineq105` (`9414951439`, HOL `lp_ineqs_proofs2.vhl:983-987` requires `sqrt8 ≤ y4'_fan d`): runs on ALL `dartIdx g` (including 3-faces!); regular simplex `(2,2,2,2,2,2)` gives `azim = arccos(1/3) = 1.230959 < 1.910000`.
   - `GeoCoreXBody.modelSatX_of_ctx_of_split4` and `GeoCoreXBody.LpGeoCoreX_of_split4` close full `LpGeoCoreX` conditional ONLY on `Split4DiagHyp` (via `LpModelSatXM2split`).
   - **Recommended next action**: Either (a) consume `LpGeoCoreR2_closed` directly in `lpCoverBridgeR2` / `lpCoverBridgeR2G` (needs **0 DEF-FIX**!), OR (b) approve a 5-line DEF-FIX deleting `LpModelSatX.lean:349-353` so `shapeOf` matches its own docstring (`:310-312`), making `LpGeoCoreX_closed : LpGeoCoreX` an immediate 3-line corollary of `modelSatX_222_of_ctx`.

---

## §1 Verification Summary

| Target | rc | Time | Errors / Warnings | Axioms |
|---|---:|---:|---|---|
| `LpGeoG8Box.lean` | `0` | 49.3 s | 0 / 0 | 13/13 Standard Three (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`) |
| `LpGeoCoreXBody.lean` | `0` | 44.0 s | 0 / 0 | 11/11 Standard Three (`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`) |
| `ProbePositive.lean` | `0` | 9.0 s | 0 / 0 | 24/24 Standard Three, 0 `sorryAx` |
| `ProbeNegCtl.lean` | `1` | 55.6 s | Expected type mismatch (`LpGeoCoreR2` ≠ `GeoCoreR2G.LpGeoCoreX`) | N/A |

Verbatim `#print axioms` logs:
- `logs/LpGeoG8Box.log`
- `logs/LpGeoCoreXBody.log`
- `logs/ProbePositive.log`
- `logs/ProbeNegCtl.log`

---

## §2 Snapshot Contents (`~/c17_backup/lane_snapshots/hlp-h1a-g8-geocorex-w1/`)

- `DELIVERY.md` (this file)
- `patch.diff` (`a/lean/Kepler/Text/LP/GeoCore/{LpGeoG8Box,LpGeoCoreXBody}.lean`, pure addition)
- `src/Kepler/Text/LP/GeoCore/{LpGeoG8Box,LpGeoCoreXBody}.lean`
- `probes/{ProbePositive,ProbeNegCtl}.lean`
- `logs/{LpGeoG8Box,LpGeoCoreXBody,ProbePositive,ProbeNegCtl}.log`
- `SHA256SUMS`
