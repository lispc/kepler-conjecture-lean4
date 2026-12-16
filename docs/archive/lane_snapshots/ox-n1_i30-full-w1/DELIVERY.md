# DELIVERY — `ox-n1_i30-full-w1`

> Lane 2026-12-05 (orchestrator dispatch; user 2026-12-05 explicitly approved
> the D5 OVER-BAND «批»). Work dir `/tmp/ox-n1_i30-full-w1/`; snapshot
> `~/c17_backup/lane_snapshots/ox-n1_i30-full-w1/` (SHA256SUMS, 0 symlink).
> Baseline HEAD **`f6f83f95b`**; the patch was built at the current HEAD
> `0e30e92cc` (docs-only drift; `Nli.lean` is byte-identical over that range),
> `git apply --check` **PASS**. Lean 4.32.2 (`leanprover/lean4:v4.32.2`);
> one lane lean at a time, `nice -n 19`; no `lake build` / `auto_gate.sh` /
> map instruments; no agent timeout. **Main repo tracked files: zero changes**
> at delivery (`git status --porcelain` empty).

## §0 判词：**FULL-OK**

`Kepler.Assembly.nliOx3q1h_n1_i30` (`lean/Kepler/Nli/Assembly/Nli.lean:2458`,
`:= sorry`) is proved, **statement verbatim** (the `Nli.lean` diff touches only
the import list and the `:= sorry` body), by a 660-leaf x-space cover:

| item | result |
|---|---|
| leaf certificates | **660/660** `pCheckFuseTPS = true` (kernel `decide`), 0 skipped — axioms `[propext]` |
| leaf y-positivity | **660/660** `L<id>_pos : ∀ y ∈ box, 0 < f<R> y` — standard three |
| leaf x-positivity | **660/660** `L<id>_xpos : ∀ x ∈ xLeafBox, 0 < xOxF x` — standard three |
| axioms census | 1,980 declarations: 660 × `[propext]` + 1,320 × `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`** |
| split tree | `tree.coversB = true` by the exact structural `rfl` (660 leaves), `covers_i30RootBox` |
| **final theorem** | `nliOx3q1h_n1_i30_proof` axioms = `[propext, choice, Quot.sound]`, **zero `sorryAx`** |
| Nli-surface probe | `Probe.lean` `example` at the exact `Nli.lean` statement type-checks against the landed `Nli` olean |
| negative controls | tag-11 tamper ⇒ `pCheckFuseTPS = false`; wrong cut ⇒ `coversB = false`; tampered cert ⇒ shape `¬eq` (all kernel) |

SORRIED 367→366 is the orchestrator's bookkeeping (the lane does not edit the
main repo).

## §1 交付文件（`patch.diff`，10,026,846 B，85 new + 1 modified）

| file | lines | content |
|---|---:|---|
| `lean/Kepler/Text/OxN1I30Full/BoxBounds.lean` | 659 | `deltaX_ge_50_b0`; `dX4_fac`; `dX4_ge_neg34_p*`/`dX4_ge_neg28_p*` (14 HOL perms); `t_lt_one_34`/`_28`; `lmfun_eq_zero_of_le` |
| `.../Lift.lean` | 107 | `lift_pos` — the x→y lifting |
| `.../ShapeA1.lean` | 897 | auto shape `llpppplllppppp` (429 nodes) |
| `.../ShapeA2.lean` | 861 | auto shape `pppppppppppppp` (411 nodes) |
| `.../ShapeA3.lean` | 921 | auto shape `pppllllpplllpp` (441 nodes) |
| `.../ShapeA4.lean` | 897 | auto shape `ppllppppppppll` (429 nodes) |
| `.../BridgeP.lean` | 1345 | `bridge_P : f448 x = FnI30 x` on `b0` (641 leaves) |
| `.../BridgeA1.lean` | 1280 | auto-shape bridge (5 leaves) |
| `.../BridgeA2.lean` | 1224 | auto-shape bridge (11 leaves) |
| `.../BridgeA3.lean` | 1319 | auto-shape bridge (1 leaf) |
| `.../BridgeA4.lean` | 1280 | auto-shape bridge (2 leaves) |
| `.../PBatch0..64.lean` | 107,173 | 641 pilot-shape leaves (10 per module) |
| `.../A1Batch0, A2Batch0-1, A3Batch0, A4Batch0.lean` | — | 19 auto leaves |
| `.../Tree.lean` | 122 (76 KB literal) | 660-leaf `PosTree6` + `coversB` + `covers_i30RootBox` |
| `.../Main.lean` | 30 | the statement-verbatim proof |
| `.../Probe.lean` | 21 | `Nli.lean`-surface type unification |
| `.../NegControls.lean` | 58 | three kernel negative controls |
| `lean/Kepler/Nli/Assembly/Nli.lean` | +2/−1 | one import + the target body |

Reused landed assets (unchanged): `Kepler.Text.OxN1I30X.Shape1261` (the pilot
449-node shape, **641 leaves**), `Kepler.Text.TaylorCert.QitnpeaTermSoundX`
(`pCheckFuseTPS_pos`), `Kepler.Text.OxN1I30BridgeB` (`xOxF_sqB_FnI30`),
`Kepler.Text.OxN1I30CoverProto` (`tree` literal, `b<id>`, `i30RootBox_le_b0`),
`Kepler.Text.TaylorCert.OxAtanBridge` (`dihY_eq_atn`, `lmfun_div_two_eq_lin`,
`lmfun_eq_zero`), `Kepler.Nli.Banks.Rest.NliBanks5.dX_box_ge_wide`.

## §2 660 叶实测（`logs/fleet_stats.tsv`，第二轮 = 交付口径）

| metric | value |
|---|---|
| batch modules | **70 / 70 rc=0** (65 × PBatch + A1Batch0 + A2Batch0-1 + A3Batch0 + A4Batch0), **0 FAIL** |
| leaves | **660** (641 pilot-shape + 19 auto: A1 5, A2 11, A3 1, A4 2) |
| wall (sum of module `dt`, `nice -n 19`) | **7,316 s** |
| per leaf (incl. per-module import base) | **11.08 s** |
| per 10-leaf module | 108–116 s |
| max RSS (single module) | **8,511 MB** (8.31 GB) |
| axioms | 660 × `[propext]` (pcheck) + 1,320 × standard three (pos, xpos), 0 `sorryAx` |

Per-module `dt` distribution: min 13 s (1-leaf A2Batch1), max 116 s (PBatch1),
median 113 s. Full table `logs/fleet_stats.tsv`; raw `/usr/bin/time -l` in
`logs/PBatch*.log`, `logs/A*Batch*.log`.

## §3 Phase 0-1（形状、桥、数字核算）

| module | wall / RSS | axioms |
|---|---|---|
| `BoxBounds.lean` (659 l) | 47.16 s / 6.58 GB | 19 declarations, standard three |
| `Lift.lean` (107 l) | 12.88 s / 5.77 GB | `lift_pos`, standard three |
| `BridgeP.lean` (1345 l, 449 nodes) | 81.57 s / 6.38 GB | `bridge_P`, standard three |
| `BridgeA1.lean` (1280 l, 429 nodes) | 75.00 s / 6.34 GB | standard three |
| `BridgeA2.lean` (1224 l, 411 nodes) | 71.95 s / 6.28 GB | standard three |
| `BridgeA3.lean` (1319 l, 441 nodes) | 80.78 s / 6.37 GB | standard three |
| `BridgeA4.lean` (1280 l, 429 nodes) | 75.00 s / 6.33 GB | standard three |
| `Tree.lean` (122 l, 76 KB literal) | 8.53 s / 6.60 GB | `tree_coversB`, `covers_b0`, `covers_i30RootBox`, standard three |
| `Main.lean` (30 l) | 3.89 s / 5.94 GB | `nliOx3q1h_n1_i30_proof`, `[propext, choice, Quot.sound]` |
| `Probe.lean` (21 l) | 18.90 s / 10.56 GB | type-unification `example`, rc=0 |
| `NegControls.lean` (58 l) | 13.51 s / 7.74 GB | 3 controls (see §4) |

1. **Shape census** (`gen/census.py` → `gen/leaves_census.tsv`): the DAG
   topology is a function of the `reprs` vector only (builder memo keys are AST
   tuples; the hint literals are not in the node shape). 660 leaves ⇒
   **641 uniform-PASS** (one 449-node shape) + **19 uniform-SLACK**, and the 19
   need exactly **4** auto shapes (`llpppplllppppp` ×5, `pppppppppppppp` ×11,
   `pppllllpplllpp` ×1, `ppllppppppppll` ×2). `gen_leaves.py` re-checks the
   shape signature of **every** leaf against its representative (mismatch ⇒
   abort).
2. **Bridges** = the qitnpea `Fcert_eq_target` pattern: one `have` per DAG node
   (449/429/411/441), the `deltaX`/`deltaX4` polynomial identities
   (`unfold; ring`), the 13 dihedral DAG forms with `= dihY` lemmas
   (`dihY_eq_atn` for `plain`; `arctan_shift_lo` for `shift_lo`, with `t < 1`
   from `BoxBounds.t_lt_one_34/28`), the `lmfun` branch split
   (`lmfun (x0/2) = lmfun (x3/2) = 0`; the other four linear), one closing
   `ring_nf`.
3. **`Δ ≥ 50` / `Δ4` bounds.** `deltaX_ge_50_b0` delegates to the landed
   `dX_box_ge_wide`.  `dX4_ge_neg*` use
   `Δ4 = -(x3−x5)(x2−x6) + x1(x2+x3+x5+x6−x1−2x4)` (product bound + linear
   bound); raw-quadratic `nlinarith` failed for 8/14 perms, the factored proof
   closes all 14.
4. **Lifting.** `lift_pos`: `0 < f y` (leaf terminal) + `f y = FnI30 y`
   (bridge) + `x = y ⊙ y` ⇒ `0 < xOxF x`; the last step is the landed
   `xOxF_sqB_FnI30`, the y-bounds come from `sqrt` monotonicity on the leaf
   x-box, the y-box enclosure from `(yl i)^2 ≤ x i ≤ (yh i)^2`.

## §4 负控与信任

| control | content | result |
|---|---|---|
| `pcheck_bad` | leaf 1261 node 80 (first tag-11) demoted to tag-10 | `pCheckFuseTPS … certBad = false` (kernel) — `[propext]` |
| `badTree_coversB_false` | `b0` split at cut `62933280/12500000` (off by 1e-8) | `coversB = false` (`rfl`) — standard three |
| `shape_bad` | tampered cert vs the shape template | `¬ (… = …)` (kernel) — `[propext]` |

Trust: no `axiom` / `sorry` / `admit` / `native_decide` in any new file
(`grep` transcript in `Evidence.md` §E7); the only kernel-decision primitives
are `decide +kernel` on closed `Bool`/`Prop` facts (the 660 packed certificates,
vocabularies, `no89`, shape alignments, `posOkSB`, the three controls).

## §5 D5 对照（实测 vs 卡片 3.56× / 4.21×）

卡片口径（`PARITY-CARD.md` §0 D5，引自 pilot DELIVERY）：HOL `n1_i30` =
**1,913.666 s**；3× 线 = 8.698 s/叶（不含生成）/ 6.826 s（含生成）；pilot 投影
660 × 10.32 s = 6,811 s = **3.56×**（不含生成），+1,236 s 生成 = 8,047 s =
**4.21×**。

本车道实测：

| quantity | measured | vs card |
|---|---|---|
| per leaf (wall, incl. module import base) | **11.08 s** | 1.074× the 10.32 s marginal |
| 660 leaves, no generation | **7,316 s = 3.823× HOL** | +7.4 % vs 3.56× |
| generation (`gen_leaves.py`, 660 leaves, single-thread Python) | **≈1,320 s** | 1.068× the card's 1,236 s |
| with generation | **8,636 s = 4.513× HOL** | +7.2 % vs 4.21× |

即实测比 D5 投影高约 7 %，来源 = 每模块 import base ≈ 4.5 s ÷ 10 叶
≈ 0.45 s/叶 + 各 shape 的 pcheck 略慢于 pilot 两叶；仍在用户 2026-12-05 明批的
D5 OVER-BAND 车道上（>3× 由用户批，编排者不得自批）。ERRATA-4。
