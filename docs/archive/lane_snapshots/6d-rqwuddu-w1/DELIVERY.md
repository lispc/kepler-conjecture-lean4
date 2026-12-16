# DELIVERY — lane `6d-rqwuddu-w1` (debt `nliRestRQWUDDU`)

**Status: NO-GO for closing the debt; one verified half-asset landed.**

The lane was asked to decide, before any Lean, whether `bank_RQWUDDU`
(`dihY > 0.76 ∨ etaY y1 y2 y6 ² > 2 ∨ etaY y1 y3 y5 ² > 2` on
`[2hminus, 2hplus] × [2, √8]⁵`) can be closed with the sanctioned envelope
(“1 dih value terminal + 3-way cover”).  It cannot, and the reason is measured
rather than stylistic.

## What is true

* `bank_RQWUDDU` **is true** on its closed box: the global minimax of
  `max(dih−0.76, eta126²−2, eta135²−2)` is **+1.965703e-3** at
  `(2.463508844, 2, 2.726963896, 2, 2, 2.726963896)` — three branches strictly
  equioscillating, identical to the campaign's independent `+1.9657e−3`.
  No SF / DEF-FIX is needed.  The `[2.4635, 2.4635088)` “spurious slice” of
  `nli-campaign.md` lies **outside** the bank's domain (`2·hminus = 2.463508844`;
  the slice exists only in the case box that `537ed78d` clamps to
  `2645162983/2^30 = 2.4634999996`), and the statement holds inside it too.
* The two `eta_y … ^ 2 > 2` disjuncts are **purely rational** after one
  `Real.sq_sqrt` (`x1x2x6/upsX > 2 ⟺ upsX > 0 ∧ 0 < x1x2x6 − 2·upsX`), monotone
  in all three arguments on the cell, with an exact-rational corner margin
  `837590342657/8000000000000`.
* `Kepler.NliBanks7.hminus_ge_123175 : 1.23175 ≤ hminus` resolves from the 4.36
  pool, so `y1lo = 2.4635` is a legitimate cell edge.

## What is not

* `dihYAt` (the value-only `DInterval` terminal, already sound in-tree) **cannot**
  certify the corner box: `deltaI`'s natural extension loses the sign of Δ at
  y-width ≈0.2 and yields the enclosure `[-1530.6, 3194.2]` for the required
  cell (guard false, no enclosure).  At width 0.05 the slack is already 0.27 vs
  the true corner-box margin of 4.6e-3.
* A **3-cell** cover is *mathematically* false (2 vertices of its A-box have
  `dih = 0.6908 < 0.76`); the minimal cover has **5 cells** (4 eta cylinders +
  the corner box), and the corner box is exactly the blocked dih half.
* The only Lean-feasible certificate there is the `GCKBQEA` polynomial stack
  (`4x1Δ − tan²(0.76)Δ4² > 0`, concavity in `x2…x6,x4`, exact rational vertex
  table), ≈**900–1200 lines** plus a `Kepler/`-complete lane pool (≈2.2 GB) and
  a `NliBanks8` + `Interval.Sqrt` island rebuild — 2–3× the single-item stop
  line, i.e. outside the sanctioned envelope.

## Files

| path | what |
|---|---|
| `PLAN.md` | Phase-0 four answers, GO/NO-GO, measured numbers, costed GO path |
| `GATE.md` | `#print axioms` (asset + why not the target), measurements, pool friction, main-repo `git status`, cost table |
| `lean/Kepler/Nli/Rqwuddu/EtaBranch.lean` | **verified** (`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`): `etaY y1 ya yb ^ 2 > 2` on the two eta cylinders — disjuncts 2 and 3 of `bank_RQWUDDU` |
| `gen/num_rq.py` | faithful high-precision mirror of `atn2`/`dihY`/`etaY` (Truth source for every margin quoted) |
| `gen/opt_rq.py`, `gen/search_rq.py` | global minimax search (156 starts + refining) |
| `gen/ivl_rq.py` | interval mirror of `dihYAt` (same op order) — the enclosure evidence |
| `gen/region_rq.py` | `FailB` boundary + A-margin over the complement |
| `logs/` | every Lean run (`tc_eta` RC=0), the blocked pool probes, and the guard lines |
| `env.sh`, `env_nopool.sh`, `tc.sh`, `build.sh` | lane harness (island protocol, guard, no `exec`) |

No `patch.diff`: nothing was proven that could replace `nliRestRQWUDDU`
(`lean/Kepler/Nli/Assembly/Nli.lean:1581` still `:= sorry`), and §2 forbids
inventing one.  Main repo tracked files: **zero changes**.

## Recommended next step (orchestrator's call)

1. Dedicated lane `rqwuddu-P-w1`, budget ≈1200 lines, runbook:
   (i) lane pool = complete `Kepler/` tree (copy `nli436-base/pool/Kepler` +
   repo `.lake/Kepler`, rsync, 0 symlinks); (ii) islands `Kepler/Interval/Sqrt`,
   `NliBanks6`, `NliBanks8` (`dihXf_*` branch lemmas), `QitnpeaTableCore/Poly`
   if the interval route is wanted anywhere; (iii) translate `gckbP`'s
   concavity to `c² = 9034/10000` (the defect is `c²·A·(t−a)(b−t)` with `A ≥ 0`
   independent of `c²`, so the `P_concave_*` proofs carry over verbatim);
   (iv) 6-cell split of the corner box to park the single `Δ4 < 0` vertex
   (`P = −665`, `dih = 2.47`) in a box where `dihXf_gt_pi_div_two` applies;
   (v) vertex table (63 `norm_num` facts + 1) then `Or.inl/inr`.
2. Or park RQWUDDU until the G1/G2/G4 6D-jet stack exists.  Do **not** dispatch
   it to an interval-engine lane.
