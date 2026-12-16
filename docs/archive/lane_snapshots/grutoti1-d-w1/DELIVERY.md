# DELIVERY — lane grutoti1-d-w1

Route (d) executed: re-point the last two term-level consumers of the PA2
sorried interface `GRUTOTI1_concl` (SORRIED 135 member, cone-direct source)
to the PA23 proved capstone `GRUTOTI`. Kit: `kit.diff` (this dir), relative
to HEAD `3e8e0663`; `git apply --check` PASS against latest HEAD `1c8a1c0f`
(mid-flight orchestrator queue commits touched `docs/priority-queue.md`
only). Evidence: `Evidence.md` + `logs/`.

## 1. Re-point detail (before → after)

### PA16 (`lean/Kepler/Text/PackingAuto16.lean`) — inside `KIZHLTL4` (decl :2035)

- Import: +`import Kepler.Text.PackingAuto23` (after `import
  Kepler.Text.PackingAuto17`, before `import Mathlib`; numeric convention).
- Term (was :2228, now :2229, one line):
  - before: `        GRUTOTI1_concl V m n {m, n} hs hp hm.1 hn.1 hne`
  - after:  `        GRUTOTI V m n {m, n} hs hp hm.1 hn.1 hne`
    (continuation line `(by rw [HL_2]; linarith [H0_LT_SQRT2, hdist]) rfl,`
    unchanged; argument order shape-verified against PA23:6396.)
- Comment sync per facts:
  - :105→:105-108 header: "PA2 `GRUTOTI1_concl` directly" → "PA23 `GRUTOTI`
    directly (re-pointed from the sorried PA2 `GRUTOTI1_concl` interface,
    2026-11-04, lane grutoti1-d-w1)".
  - :2019→:2022-2023 KIZHLTL4 docstring: "by `GRUTOTI1_concl` (the
    PackingAuto2 interface shim, discharged by PackingAuto23's `GRUTOTI`)"
    → "by PackingAuto23's `GRUTOTI` (term re-pointed from the PA2
    `GRUTOTI1_concl` interface, 2026-11-04)".
  - :2026→:2029-2030 consumed-pieces list: "PA2 `GRUTOTI1_concl`" →
    "PA23 `GRUTOTI` (re-pointed from the PA2 `GRUTOTI1_concl` interface,
    2026-11-04)".

### PA24 (`lean/Kepler/Text/PackingAuto24.lean`)

- Import: +`import Kepler.Text.PackingAuto23` (after `import
  Kepler.Text.PackingAuto17`, before `import Kepler.Text.ConicCapVolume`).
- Term (was :13330, now :13332, one line):
  - before: `  exact GRUTOTI1_concl V u0 u1 e hs hp hu0 hu1 hne hhl he`
  - after:  `  exact GRUTOTI V u0 u1 e hs hp hu0 hu1 hne hhl he`
- NEEDS annotation (:13316-13317) → executed record (was :13316, now
  :13317-13326): `NEEDS (Auto23, …) already sorried in PackingAuto2` →
  `DONE (Auto23, GRUTOTI.hl:48-58; was NEEDS) … proved in PackingAuto23 as
  GRUTOTI, GT-5/GT-6 waves, 2026-10-10 … 2026-11-04 (lane grutoti1-d-w1):
  the body re-points to PackingAuto23.GRUTOTI (exact GRUTOTI …) … no longer
  a shim of the sorried PA2 interface`.
- `GRUTOTI1_concl_p24_pub`: ZERO consumers verified at HEAD (island wave
  moved PackingConcl's discharge to `GRUTOTI` on 2026-11-03) → **untouched**
  (zero-touch; delete-at-merge docstring stays).

### PA2 / PA23

- PA2: zero changes — the now consumer-free sorried declaration
  `GRUTOTI1_concl` (PA2:5843) stays and exits the cone naturally.
- PA23: zero changes (read-only reference to `GRUTOTI`, PA23:6396).

## 2. `#print axioms` (before → after)

| target | before | after |
|---|---|---|
| `Kepler.Text.KIZHLTL4` (PA16:2228 host) | [propext, **sorryAx**, Classical.choice, Quot.sound] | [propext, Classical.choice, Quot.sound] |
| `Kepler.Text.GRUTOTI1_concl_p24_pub` | [propext, **sorryAx**, Classical.choice, Quot.sound] | [propext, Classical.choice, Quot.sound] |
| `Kepler.Text.GRUTOTI` (PA23 capstone) | [propext, Classical.choice, Quot.sound] | [propext, Classical.choice, Quot.sound] |

(`GRUTOTI1_concl_p24` is `private`; footprint observed via its public twin
`:=`-linked to the same proof term. Taint source switched from the PA2
interface to the PA23 chain; PA23's chain is itself standard-three clean.)

## 3. Verification summary

- Standalone compiles (lean 4.32.2, nice -n 19, serial, LEAN_PATH from
  /tmp/lfainteg/asm_check/leanpath.txt, oleans to /tmp only, no lake):
  PA16 baseline RC=0 / 0 err / 0 sorry; PA24 baseline RC=0 / 0 err / 0
  sorry; PA16 work RC=0 / 0 err / 0 sorry; PA24 work RC=0 / 0 err / 0
  sorry — identical to baselines.
- Consumer-zero: term-level `GRUTOTI1_concl` references = 0 repo-wide
  outside PA2's declaration and comments (kit state greps in Evidence.md §4).
- `git apply --check`: PASS vs latest HEAD `1c8a1c0f` (and valid vs
  `3e8e0663` — no `.lean` delta between the two HEADs).
- auto_gate / official map: NOT run here (orchestrator drops the cone
  ledger at landing).

## 4. Dual-expectation for the ledger (orchestrator run)

- Cone SORRIED: **135 → 134** (−1): `GRUTOTI1_concl` loses its last two
  term consumers and leaves the cone.
- K_REACH: **2,079,940 + ~2,0xx**: PA23's `GRUTOTI` subtree enters the cone
  through the PA16 chain (`PA16 → PA23` new import edge; PA23 closure
  {PA2, ConicCapVolume, PA6, PA12, PA15, PA17} — ConicCapVolume/PA6 add the
  fresh reachable mass, PA24's new import edge is shadowed within the same
  closure). Exact number awaits the official map.

## 5. Kit statistics

- `kit.diff`: 94 lines; PA16 +10/−6; PA24 +12/−9; total +22/−15 (content
  +20/−15 after headers).
- Deletion surface, line by line:
  - PA16 −6: two header-comment lines (:105 area), two docstring lines
    (:2019 area), one consumed-pieces comment line (:2026 area), one term
    line (:2228 `GRUTOTI1_concl V m n …`).
  - PA24 −9: the nine-line NEEDS docstring block (:13316-13324) plus the
    term line (:13330 `exact GRUTOTI1_concl …`).
  - No Lean statement deleted anywhere; both re-points are single-token
    renames on the term lines; all other changed lines are comments/imports.

## 6. Deviations

- None material. Note (not a deviation): HEAD advanced `3e8e0663` →
  `1c8a1c0f` mid-flight (orchestrator queue commits, `docs/` only); the
  kit applies cleanly to both. Note (decision): PA24:123-126 header
  changelog ("SHIMMED 2026-09-19") left untouched as a dated historical
  record — its "still `sorry`ed there" clause remains true (PA2 unchanged);
  live state carried by the updated :13317 docstring.
