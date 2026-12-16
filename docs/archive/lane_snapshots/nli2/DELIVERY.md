# nli N2 DELIVERY — rest 1 `6096597438 b` closed; rest 10/62 blocked

> Lane: nli N2 (background sub-agent). Work dir: `/tmp/p4n2`
> (clone of main HEAD `b403c17b`; main repo advanced to `20748bee` but its
> `lean/Kepler/Assembly.lean` was byte-identical, md5 `c29ae85f…`).
> Started 2026-10-23 07:07, finished 2026-10-23 ~10:40 local.
> No `git add/commit/push`, no `auto_gate.sh`.
> **Result: rest 1 `nliRest6096597438b` fully proved (standard three
> axioms, no `sorryAx`). rest 10 and rest 62 are NOT closed: their
> historical pipeline records are stale and the current encodings do not
> solve at 4M–20M nodes.**

## 0. Verification summary

| Check | Result |
|---|---|
| `lake build Kepler.Interval.Cases.C6096597438b` | exit 0, 8667 jobs, **~37 min** cold (Shard1 kernel `decide`) |
| `lake build Kepler.Assembly` | exit 0, 10042 jobs, **20.5 s** |
| `#print axioms Kepler.Assembly.nliRest6096597438b` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms Kepler.Interval.Cases.C6096597438b_pos` | `[propext, Classical.choice, Quot.sound]` |
| `#check @Kepler.Assembly.nliRest6096597438b` | `: Kepler.Text.bank_6096597438b` |
| `sorryAx` in either probe | none |
| Assembly direct `:= sorry` count | 85 → **84** (exactly one closed) |
| main-repo `git status` | `M lean/Kepler/Assembly.lean`, `?? …/Cases/C6096597438b.lean`, `?? …/Cases/C6096597438b/` |
| e2e reachability map | SORRIED **141 → 140**; `nliRest6096597438b` absent from SORRIED; `AXIOMS 624 → 624` (no new axioms) |
| `TOTAL_REACHABLE_KEPLER_DECLS` | 215,561 → 215,840 (certificate decls added; no axiom added) |

## 1. rest 1 — idv / case / certificate

- idv: `6096597438 b` (HOL `ineq.hl:1661`), bank `bank_6096597438b`,
  declaration `Kepler.Assembly.nliRest6096597438b`
  (`Assembly.lean:553` in the baseline, now replaced in place).
- case: original `pipeline/interval/out/cases/6096597438_b.json` (77 leaves)
  **cannot be emitted** (see §4 #452). Delivered case:
  - `6096597438_b_hybrid.json` (78 leaves, hybrid sin encoding);
  - `6096597438_b_hybrid_disj.json` (same tree + `disj` entry `0 < -1`,
    used only to route through `BBTreeGD`; mathematically `main ∨ False`).
- certificate module: `Kepler/Interval/Cases/C6096597438b.lean` +
  `C6096597438b/Base.lean` + `C6096597438b/Shard1.lean`
  (`BBTreeGD`, 1 shard, 78 leaves, `prec 64`).
- solver: `bb_arb` rc=0, 78 leaves / 155 nodes (union=1), <1 s.
- stage A: `FillParams` rung `N=12 out=-64`, **0/78 failures**.
- build: Shard1 olean 10:19:19, root olean 10:19:28 (root 8.5 s);
  wall from launch 09:42 ≈ **37 min**; RSS peak ≈10 GB.
  Per-leaf kernel cost ≈23 s (the 3 hybrid sin `ite`s + `sqrt`/`atan`).
- glue: +121/−3 lines in Assembly (4 `private` helper lemmas + proof).
  Proof route: destruct the certificate's
  `∃ g ∈ [main, false], g.eval ρ`, rule out the false goal by `norm_num`,
  then `evalReal` identity:
  - `4·atan 1 = π` (`Real.arctan_one`);
  - the 3 hybrid sin nodes collapse to `Real.sin (π/x1)` by
    `Real.cos_abs` + `Real.cos_pi_div_two_sub`;
  - `2·atan (u/(1+√(1−u·u))) = arcsin u` via `Real.two_mul_arctan` +
    `Real.arcsin_eq_arctan`;
  - `asn797k`, `lfun 1 = 1`, `h0 = 63/50`, numeral normalization.
- probe (verbatim):
  ```
  'Kepler.Assembly.nliRest6096597438b' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Interval.Cases.C6096597438b_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
  Kepler.Assembly.nliRest6096597438b : Kepler.Text.bank_6096597438b
  ```
- e2e map (`lake env lean scripts/e2e_reach_map.lean`, 25 s):
  baseline `docs/e2e-reachability-map.tsv` has
  `Kepler.Assembly.nliRest6096597438b parent=Kepler.Assembly.nliPackNonlinearRest`
  under SORRIED (141 total); the new map has SORRIED 140, the name absent,
  57 `nliPackNonlinearRest` children (was 58), and `AXIOMS 624` unchanged.
  Evidence: `final/reachmap.out`.

## 2. rest 10 / rest 62 — status: BLOCKED (do not schedule from old numbers)

| rest | idv | old record (9/28) | current case (10/16) | result |
|---:|---|---:|---:|---|
| 10 | `QITNPEAv2 4003532128` | rc=0, 16 leaves | 24,692 ops, 86 ite, disj 6 | **not closed**: 4M nodes (plain, `--tm`, `--tm --ite-hull2 --gsplit2`) → 19 unclosed; projecting out unused `hminus` (6 vars) → 15 unclosed at 4M; no close |
| 62 | `RQWUDDU` | rc=0, 46 leaves | 1,345 ops, 3 ite, disj 2 (main `dih_y > 0.76`, 1,067 ops) | **not closed**: 20M nodes 5 m 35 s → 17 unclosed; TM 4M → 11; TM+ite-hull2 4M → 15; TM+gsplit 4M → 15 |

Single-disjunct tests (1M nodes, out/nli2/tests): `R_eta126` / `R_eta135` /
`Q_eta126` / `Q_eta135` do not close; `Q_rad2` is a genuine counterexample
(not globally true); no single disjunct is a cheap global proof.

Cause: `bbarb_results2.txt` is dated **2026-09-28**, while
`out/cases/*.json` were regenerated **2026-10-16**. The 16/46 leaf counts
refer to an older case encoding and are not reproducible. This is a
pipeline-record landmine, not a Lean-glue problem.

## 3. Second / third wave

- **Second wave (rest 39/40/31/37/38): not attempted.** Beyond the stale
  record risk, kernel cost is prohibitive: these cases are ~19–20k ops with
  60–63 `ite` and 79–150 `atan` per expression and 6,424–29,975 leaves.
  A 141-op / 78-leaf certificate already costs ~37 min; the smallest second
  wave case is ~80× more leaves and ~100× more ops per leaf (≈10^4× kernel
  work). This is a hard scaling blocker, not a scheduling choice.
- **Third wave (`pipeline/nli/emit_glue.py`): not attempted.** Skipped to
  protect the B-batch close; the reusable pieces are the four helper lemmas
  and the `dsimp`/`zpow`/`toReal_def` recipe recorded in #457–#459.

## 4. New landmines (#450–#459)

- **#450 CertG is broken at HEAD.** SF-42 changed `checkPosTM`; the old
  sqrt/TM pilot examples at `CertG.lean:248` and `:420` now fail `decide`
  (`checkPosTM … = true` is false). Any module importing `CertG` forces a
  full rebuild and fails. `CertGD` imports only `CertBool` and rebuilds
  green (30 s). Do not put CertG back in the closure; do not hand-copy old
  oleans.
- **#451 Stale pipeline records.** `out/bbarb_results2.txt` (Sep 28)
  predates `out/cases/` (Oct 16). `QITNPEAv2` 16 leaves and `RQWUDDU`
  46 leaves are not reproducible. Re-solve before scheduling; never quote
  old leaf counts.
- **#452 `sinGen` coverage gap.** `Trans.lean` covers
  `[-1,1] ∪ [2.25,4.1]` only. `π/x1` near `x1=3` lies in `(1,2.25)`, so
  `sin(π/x1)` is not interval-evaluable on the bank's lower box edge.
  Workaround (used): mathematically identical hybrid encoding
  `ite (t<3/4) (sin t) (cos |π/2−t|)` at each sin node. The identity is
  `Real.cos_abs` + `Real.cos_pi_div_two_sub`.
- **#453 `atan 1` at N=2048 is too coarse.** The FillParams closed-trans
  policy (`2048, -64`) leaves a 2.4e-4 Taylor remainder; `2π` then has
  width 3.9e-3, which alone made leaf 14 fail. Use the new
  `--fill-atan1-box` flag (closed `atan(1)` → `TKind.atan1K`, whose wrapper
  returns the certified `pi4D`). It is a real, used flag, not dormant.
- **#454 Plain `BBTree` cannot carry per-leaf sqrt mantissas.**
  `--fill` stage B is `BBTreeG` (CertG); there is no plain-BBTree fill
  target. With CertG unavailable, the no-CertG route is `BBTreeGD`
  (`CertGD`): wrap the goal as `main ∨ false-pos`, emit `--fill --bbg
  --disj-gd`, and project the main branch in Lean. A plain per-leaf module
  plus a hand cover tree is the only alternative.
- **#455 Kernel cost of these certificates.** 78 leaves × 141 ops with 3
  hybrid `ite`s ≈ 37 min / ~10 GB. Do not extrapolate old "seconds per
  leaf" from polynomial cases; budget by ops and `ite`/`atan` count.
- **#456 A failed solver run can fill the disk.** `Q_gamma` with
  `--max-nodes 1000000` and no `--cert` wrote a **186 GB** log and made the
  Bash tool fail with `ENOSPC` (free space 116 MiB). Always pass `--cert`
  or redirect/limit logs; check `ls -lh` after solver runs.
- **#457 Unfolding recipe for `evalReal` certificates.**
  `simp only [IExpr.evalReal, transReal]` may stop before `transReal`;
  use `dsimp only [CaseExpr, CaseMkExpr, IExpr.evalReal, transReal]`, then
  `Dyadic.toReal_def`, `Matrix.cons_val_*`, `pow_zero`/`zpow_zero`/
  `zpow_neg`/`zpow_ofNat`, and `Int.cast_one`. This exposes the raw real
  expression; `rw` with `4·atan 1 = π` then matches.
- **#458 Strict `cos` bounds.** `Real.neg_one_le_cos` is non-strict;
  for `|cos 0.797| < 1` use `Real.cos_pos_of_mem_Ioo` for the lower side
  and `Real.cos_lt_one_div_sqrt_sq_add_one` + `div_lt_one` + `Real.lt_sqrt`
  for the upper side.
- **#459 Syntactic mismatches.** The emitter writes `u*u` (not `u^2`) and
  `797/1000` (not `0.797`); state the half-angle lemma with `u*u` and
  rewrite `0.797` only after unfolding `asn797k`. `mul` association also
  prevents `ring_nf` from matching the half-angle pattern; rewrite first,
  normalize last.

## 5. Files and md5 (three-way identical)

| file | md5 |
|---|---|
| `lean/Kepler/Assembly.lean` | `90f7bb790e0575bc9212b8a6b7b70a36` |
| `lean/Kepler/Interval/Cases/C6096597438b.lean` | `0472acd0ad0663197e637b24749f1f06` |
| `…/Cases/C6096597438b/Base.lean` | `9de768461012ef4b10948aeb45de7e18` |
| `…/Cases/C6096597438b/Shard1.lean` | `010458290d320fe4aec8cb0fcc4a23f5` |

Worktree, main repo, and snapshot all match (`md5_three_way.txt`).
The main repo copy is source-only (no `.olean`, no commit).

## 6. Reproducible commands

```sh
cd /tmp/p4n2
# hybrid case + false-pos disj wrapper already in out/nli2/cases/
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb \
  pipeline/interval/out/nli2/cases/6096597438_b_hybrid_disj.json \
  --max-nodes 4000000 --cert pipeline/interval/out/nli2/certs/6096597438_b_hybrid_disj.cert.json

python3 pipeline/interval/emit_lean.py \
  pipeline/interval/out/nli2/cases/6096597438_b_hybrid_disj.json \
  pipeline/interval/out/nli2/certs/6096597438_b_hybrid_disj.cert.json \
  pipeline/interval/out/nli2/stageA/C6096597438bhybD.lean \
  --fill --stage-a --fill-atan1-box

(cd lean && lake env lean --run \
  /tmp/p4n2/pipeline/interval/out/nli2/stageA/C6096597438bhybD.lean \
  > /tmp/p4n2/pipeline/interval/out/nli2/stageA/C6096597438bhybD.params.txt)

python3 pipeline/interval/emit_lean.py \
  pipeline/interval/out/nli2/cases/6096597438_b_hybrid_disj.json \
  pipeline/interval/out/nli2/certs/6096597438_b_hybrid_disj.cert.json \
  lean/Kepler/Interval/Cases/C6096597438b.lean \
  --fill --bbg --disj-gd \
  --params=pipeline/interval/out/nli2/stageA/C6096597438bhybD.params.txt \
  --manifest=pipeline/interval/out/nli2/stageA/C6096597438bhybD.manifest.json \
  --fill-atan1-box

(cd lean && lake build Kepler.Interval.Cases.C6096597438b)
(cd lean && lake build Kepler.Assembly)
(cd lean && lake env lean /tmp/p4n2/pipeline/interval/out/nli2/probe_rest1.lean)
```

`pipeline/interval/emit_lean.py` has +19/−4 (new `--fill-atan1-box` and
`atan1_box` threading through the fill RPN factories). Patch in
`final/emit_lean.patch`.

## 7. Next steps

1. Orchestrator: review/copy the four files; the certificate cold build is
   ~37 min and the default `lake build` parallelism will not shorten a single
   shard. Do not run the gate concurrently with other heavy Lean builds.
2. For rest 10/62: re-scout the 10/16 case JSONs first; the 9/28 leaf counts
   are invalid. If a re-solve is required, budget 20M+ nodes and consider a
   domain split (the residual is near regular-tetra, not a shallow leftover).
3. For any further nliRest*: use CertGD (`--disj-gd` with a false-pos wrapper
   for non-disj goals) until #450 (CertG/SF-42 pilot) is fixed in the repo.
4. Second wave: do not schedule by leaf count alone; estimate kernel cost
   from `stats.ops`, `ite`, and `atan`. The smallest case is ~10^4× this
   certificate's kernel work.
