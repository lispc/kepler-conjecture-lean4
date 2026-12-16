# DELIVERY — ox-atan2-encoding-w1

Zero-Lean lane, 2026-12-02.  Main repo tracked files unchanged (`HEAD
59e22a216`).  Snapshot: `~/c17_backup/lane_snapshots/ox-atan2-encoding-w1/`.

## Headline

1. **atan2 needs no new tag.**  All 564 atn2 nodes (42 debts) are
   `atn2 (sqrt (4*x1*deltaX)) (-deltaX4)`.  For `x = sqrt(...) > 0` the landed
   `Kepler.Nli.Gamma23.atn2_eq_arctan` (`Atn2Kit.lean:50`) gives
   `dihY = pi/2 + atan((-deltaX4)/x)`.  The only question is which 1-arg atan
   tag, not a 2-arg atan2 tag.
2. **tag-10 narrow is not a whole-box route for any of the 42.**
   * 42/42 have at least one atn2 whose `Delta4` changes sign on the box
     (exact rational corner witnesses, `data/exact_signs.json`); tag-10's
     `dAtanOK` requires `dPos lo || dNeg hi` (`AtanN.lean:368-378`).
   * 24/42 have exact corner witnesses `|t| > 1` (max `10.000063`; sampled
     max `69.3368`).
   * 7/42 have exact `Delta <= 0` witnesses (`sqrt` clamps to 0).
   * 5 single-positivity debts with no `|t|>1` witness (BIXPCGW945,
     QITNPEA384/565/581/620) are definitively blocked by the `Delta4` sign
     change.
3. **Verdict: the unified checker is required for the general 42.**  But it is
   only **`nliRuleWith` + tag 11 (`dAtanWide`) + the existing arbitrary
   tag-7 table**, not a new checker: tag 11 is landed and gate-free
   (`AtanN.lean:1486`, soundness `S1Ox.lean:330`).  No tag 8/9 arms 2–12, no
   new `dih` tag.

## Class distribution (landed tag surface, whole-box definition)

| class | count |
|---|---:|
| `NliKit_OK` | 0 |
| `S1Ox_OK` | 1 (`nliRestRQWUDDU`, pi-only tag-7, tag 11) |
| `BOTH_OK` | 0 |
| `NEITHER` | 41 |
| `UNKNOWN` | 0 |

`NEITHER` split: 24 `|t|>1` certified, 17 `Delta4`-sign-change only, 7
`Delta<=0` (all 7 inside the 24).

**Under the recommended rule (tag 11 + lit7):** 35 `OK`, 7
`OK+DELTA_CASE`, 0 blocked.  (`unified_status` in `atan2_map.tsv`.)

## Minimal new rule list

1. `nliRuleWithX lit7`: tag 7 -> `lit7 nd`; tags 0–6/10/11 -> `evalStep`;
   else `none`.  (~10 lines; mirrors `NliKit.lean:93-97` with tag 11.)
2. `nliCheckNodeWithX` / `nliCheckTraceWithX` / `nliCheckWithX`: same induction
   as `NliKit.lean:130-152`.
3. `nliCheckWithX_sound`: copy `nliCheckTrace_sound`; tag 11 hstep =
   `s1encl_atanWide` (`S1Ox.lean:330`); tag 7 = `s1encl_constReal`
   (`NliKit.lean:338`).  ~60–100 lines, no new math.
4. Semantic bridge (outside checker): `atn2_eq_arctan` + `dihRadicand_pos`;
   `Delta<=0` constant branches for 7 debts; `lmfun(2.52)` cell splits for 36
   debts (rational threshold); `h0cut` 5 / `bump` 1 covers.

## Correction to the audit / SCHEMA_GAPS

* G4's "op=11 dih" is unnecessary; S1Ox's 11 is wide atan, not dih.
* The audit's escape "if atan2 all tag-10 narrow then 41 NliKit_OK" is
  **refuted** on the whole box (42/42 sign change; 24/42 `|t|>1`; 7/42
  `Delta<=0`).
* G2/arms: `u * matan(u^2) = atan u` for both signs of `u`; `dMatanOK` only
  needs `u^2 > 0`.  Arm 1 suffices; arms 2–12 are not needed for this shape.
* The tag census omits 216 `call:lmfun` (36 debts, 6 each); `lmfun` is a
  rational-threshold piecewise at `y_i = 2.52`, not a new tag.
* RQWUDDU is `S1Ox_OK` via tag 11 (not tag-8 transform); whole-box
  `|t| <= 1.4417`, T2 corner branch `|t| ~ 0.2–0.35`.

## Evidence files

* `ATAN2_ENCODING.md` — full analysis + decision tree + UNRESOLVED.
* `atan2_map.tsv` — 42 rows.
* `data/exact_corners.json`, `data/exact_signs.json` — certified corner
  witnesses.
* `sample/` — RQWUDDU tag-10/11 and BIXPCGW727 tag-11 DAG drafts; rejection
  nodes 71 (RQWUDDU tag 11), 71 (RQWUDDU tag 10 gate), 79 (BIXPCGW727 tag 11),
  54 (BIXPCGW727 mm1 tag-7 vs S1Ox fixed pi).
* `scripts/`, `logs/`, `REPRO.md`, `SHA256SUMS`.
