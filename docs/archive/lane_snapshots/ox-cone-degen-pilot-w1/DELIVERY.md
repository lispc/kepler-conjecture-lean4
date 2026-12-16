# DELIVERY — `ox-cone-degen-pilot-w1`

**One line.** Degenerate B′ leaves do **not** buy per-leaf cost: measured
`T(d≥1)/T(d=0) = 0.93 wall / 0.96 user` (4 % gain, permutation p = 0.098)
against the **0.749 ratio (7.856 s/leaf)** needed for 1.93× HOL ⇒
**NO-GO** on the "per-leaf 降本 by degeneracy" route; the object is pinned to
the `pCheckXT` unit price on degenerate B′ leaves of this 413-node DAG family.

## 1. Step 1 (zero Lean) — degeneracy histogram (13,797 aware cert leaves)

| d | 0 | **1** | 2 | 3 | 4 | ≥1 |
|---|---:|---:|---:|---:|---:|---:|
| leaves | 12,301 | **0** | 1,350 | 134 | 12 | 1,496 |
| share | 89.16 % | **0 %** | 9.78 % | 0.97 % | 0.09 % | 10.84 % |

* `d = 1` is empty on all 13,797 leaves: the degenerate sets take exactly 7
  shapes, all containing y2 plus ≥1 of y3/y5/y6 (472 (2,3), 465 (2,5),
  413 (2,6), 47 (2,3,5), 44 (2,5,6), 43 (2,3,6), 12 (2,3,5,6)).
* **ERRATA for `OX-CONE-AWARE.md` §6.2**: its "50.1 % degenerate" is the
  fraction with `B′ ⊊ B` (`vr < 1`), not `lo_i = hi_i`. True degeneracy is
  10.84 %. (Campaign doc not edited here — 文档纪律: 数字只引用不抄; the lane
  reports the corrected figure and its derivation.)
* degenerate dims: y2 / y3 / y5 / y6 = 1,496 / 574 / 568 / 512; y1, y4 never.
* `B′` recomputation validated: `bp` matches the campaign JSONL 13,797/13,797;
  `vr` mismatches 0; selected 20/20 match.
* sample: 20 leaves (4 d=0 + 4 d=0 controls + 4 d=2 + 4 d=3 + 4 d=4; d=1 has
  no members), seed `ox-cone-degen-pilot-w1`, pick = min `sha256(seed|id)`
  inside stable `(level, id)` rank-buckets — `scripts/select_sample.py`,
  `out/sample.json`.

## 2. Step 2 (Lean) — 20 leaf certificates, one `decide +kernel` each

* emitter: the landed `emit_gamma4.build_dag` (exact QI replica,
  `roundB = 2^256` = Lean `roundB`) on `B′`; 413 nodes 20/20; python slack ==
  campaign `slack_aware` **exactly** 20/20 ⇒ the Lean path reproduces the
  campaign numbers.
* **the emitter accepts arbitrary rational endpoints** (no BLOCKED): boxes are
  data; `wq_i = 0` on degenerate dims; `dBoxOK` non-strict; `pCheckXT` never
  divides by `wq`. First Lean execution of the degenerate shape.
* all 20 closed (`rc = 0`), `#print axioms check = [propext]` 20/20,
  `vocab = [propext]`, `w_le` = standard three, **zero `sorryAx`**, f2c
  fallback splits **0/20**.
* unit price (`mwall`/`muser` = raw − import-only 4.48/2.09):
  d=0 **10.485 / 10.215**; d=2 10.405 / 10.360; d=3 10.130 / 10.105;
  d=4 9.010 / 9.055; **d≥1 9.790 / 9.810** (medians, n=8/4/4/4/12).
* 20-leaf bundle `OxDegenPilot20`: 195.05 wall / 203.76 user / 9.28 GB
  ⇒ 9.75 / 10.19 per leaf vs the `4744a38f1` anchor 9.55 / 10.02.
* leaf-00 decomposition: data 0.64 user, `vocab` 0.10, `pCheckXT` 9.39
  ⇒ > 93 % of the price is the kernel decision, so no data/emitter lever.
* Stage B (d=4, `OxDegenLeaf16Sound`): `pCheckXT → nliCheckWithX` closed,
  `nliCheck` = standard three (13.63 wall / 11.62 user).
* mechanism: `wq`-zero ablation on the same leaf = −0.09 s (0.9 %) ⇒ widths
  are not the lever; the d=4 subgroup is ≈11 % cheaper but is 12/13,797 =
  0.09 % of the population and confounded with level ≤ 2.0 (UNRESOLVED, n=4);
  even pricing all leaves at the d=4 rate gives 2.23× HOL.
* projection (arithmetic only): measured d≥1 median 9.79 s ⇒ 37.52 CPU·h =
  2.405× HOL; population-weighted 10.227 ⇒ 39.20 h = 2.513×; target 1.93×
  requires 7.856 s/leaf (8.00 s ⇒ 1.965×).

## 3. Discipline / evidence

`pgrep -x lean ≤ 2` (the two LP lanes) before every compile; Σ lean RSS
+ 10 GB ≤ 24 GB; pressure < 2 — never violated, no LEAN killed
(`logs/timing.jsonl` `guard` field, `Evidence.md` §2). No `lake build`, no
`auto_gate.sh`, no map instruments. Main-repo tracked files untouched by this
lane (pre-existing dirty docs in `git status` are other lanes').

## 4. Deliverables

* `patch.diff` — 22 new files, 19,579 lines (`a/lean/... b/lean/...`,
  `git apply --check` PASS):
  `lean/Kepler/Text/TaylorCert/OxDegenLeaf00..19.lean` (20 × 477 lines,
  data + `vocab` + `check`), `OxDegenPilot20.lean` (the 9,472-line bundle),
  `OxDegenLeaf16Sound.lean` (d=4 + `nliCheck`). **Orchestrator decides
  landing; nothing tracked is modified.**
* snapshot `~/c17_backup/lane_snapshots/ox-cone-degen-pilot-w1/`:
  this file, `PILOT.md`, `Evidence.md`, `EXPERIMENT_CARD.md`, `patch.diff`,
  `SHA256SUMS`, `logs/` (per-leaf `.log`/`.time`, `timing.jsonl`,
  `bundle20.*`, `importonly.*`, `sound16.*`, `data00.*`, `datavocab00.*`,
  `ablation00.*`, `input_sha256.txt`), `out/` (histogram, sample, leafdata,
  fallback proxy, timing summary), `scripts/` (all reproducible),
  `src/` (21 patch files + 4 probe files), 0 symlinks.
* probe files in the snapshot only (NOT in the patch):
  `OxDegenImportOnly` (cost baseline), `OxProbeData00`,
  `OxProbeDataVocab00` (decomposition), `OxProbeWqAblation00`
  (**deliberately not a valid certificate** — box unchanged, `wq` zeroed;
  cost-only).

## 5. Not done / out of scope

`coneEnv_spec` (the assembly bridge `x ∈ B ∧ ribCone x → x ∈ B′`) is not
proved here; the campaign verified `B′ ⊇ C ∩ B` numerically/exactly by
construction. No cover, no leaf count, no fleet, no total-cost verdict beyond
the arithmetic in `PILOT.md` §5.
