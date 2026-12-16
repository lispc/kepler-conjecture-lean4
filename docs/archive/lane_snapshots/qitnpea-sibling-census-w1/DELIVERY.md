# DELIVERY — qitnpea-sibling-census-w1

Zero-Lean exact B&B leaf/cost census for the three unclosed `bank_QITNPEA1tmpl`
boxes. Lane `qitnpea-sibling-census-w1`, 2026-12-03. Work dir
`/tmp/qitnpea-sibling-census-w1`; snapshot
`~/c17_backup/lane_snapshots/qitnpea-sibling-census-w1` (**0 symlink**).
Baseline HEAD `41b02711e` (Lean land point `c9b00f80c`). Main repo tracked
**zero changes**; no `lake build` / `auto_gate.sh` / map instrument / Lean
compile was run (zero-Lean lane).

Objects (`lean/Kepler/Text/PackingAuto21/Part01.lean:617-638`,
`lean/Kepler/Nli/Assembly/Nli.lean:1401/1414/1420`):

| box | statement | g4 denominator `w` | g4 target `γ4 > w·0.0057` |
|---|---|---:|---:|
| `(i3,i4) = (1,1)` | `nliRestQITNPEA1_1_1` | 3 | **0.0171** |
| `(i3,i4) = (1,0)` | `nliRestQITNPEA1_1_0` | 2 | **0.0114** |
| `(i3,i4) = (2,0)` | `nliRestQITNPEA1_2_0` | 1 | **0.0057** |

Disjunction each time: `gamma4fgcy y lmfun / w > 0.0057 ∨ yOfX rad2X y > 2`.
`(1,2)` was closed by the landed 4,270-leaf cover (`c9b00f80c`); `(2,1)/(2,2)`
have legacy true proofs.

## 0. Headline

| box | leaves (exact) | rad2 / g4 | depth | CPU·h (base 12.4 s/g4 + 3.39 s/rad2) | wall@3 | verdict |
|---|---:|---|---:|---:|---:|---|
| **(1,1)** | **3,478** | 855 / 2,623 | 5–16 | **≈9.9** | ≈3.3 h | **GO** |
| **(1,0)** | **12,547** | 739 / 11,808 | 8–24 | **≈41.5** | ≈13.9 h | **CONDITIONAL** (>10k leaves) |
| **(2,0)** | **7,841** | 3,769 / 4,072 | 9–19 | **≈17.6** | ≈5.9 h | **GO** |
| **total** | **23,866** | 5,363 / 18,503 | — | **≈68.9** | ≈23.1 h | — |

(Exact-corrected totals; the exact verify+refine step is authoritative and can
move a guide count by a few leaves. All three projections sit under the
80 CPU·h gate; `(1,0)` exceeds the 10k-leaf GO threshold ⇒ CONDITIONAL.)

Key findings:

0. **ERRATA (work order)**: the order's `2*hminus = 2.4627328` is not this
   repo's constant. The landed standard-three bounds are
   `2*hminus ∈ [2.4635, 2.46352]` (`NliBanks17.lean:184`), and an independent
   60-digit solve of `marchalQuartic h = lmfun h` gives
   `2*hminus = 2.463508844180608…` (`logs/hminus_root.txt`). All boxes and all
   H-corner values below use the proved bounds. (The work order's number would
   need `hminus = 1.2313664`, outside the landed `[1.23175, 1.23176]`.)
1. **The g4 branch must be evaluated with the true `lmfun` (kink at `y=2.52`),
   not the all-linear form.** `lmfun (y/2) = 0` for `y > 2.52`, while the
   linear form is *negative* there. The landed `(1,2)` box has all
   `y ≤ 2.46352 < 2.52`, so its single-DAG all-linear evaluation was sound; the
   sibling boxes have `y3` (and `y4` for `(1,1)`) up to `2.6508` and `√8`, and
   the all-linear DAG under-estimates `γ4` badly enough that the naive
   all-linear B&B does **not converge** for `(2,0)` (and reports spurious
   "both disjuncts false" points). The census therefore splits at `y_i = 2.52`
   (exact rational `63/25`) into kink cells — inside a cell the 413-node DAG is
   the *exact* `gamma4fgcy`, no conservatism. Cells: 8 / 4 / 2 for
   `(1,1) / (1,0) / (2,0)`.
2. **No single-branch shortcut**: `H_mono` lower-corner values (at the
   statement box's `y1 = 2.46352` bound) are `−68.87 / −119.03 / −40.93`
   (all < 0) ⇒ rad2 fails at a corner of every box;
   every kink cell needs ≥111 leaves, so no cell is closed by g4 in one leaf
   either. A genuine cover is required for each box.
3. **No reuse from the landed 4,270-leaf tree**: the positive-volume
   intersection with each sibling box is exactly **0** (the y4 intervals only
   share the face `y4 = 2.6508`; `(2,0)`'s y3 also only touches `2.6508`).
4. **Calibration — full bit-for-bit reproduction of the landed `(1,2)` corpus**:
   * float-guide stage: 4,204 leaves = 3,736 rad2 + 468 g4, box set **identical**
     to `qitnpea-112-pilot-w1/work/cover_single_float.json`;
   * exact stage: 452 pass / **16 bad** (identical to the landed classification),
     16 parents → 32 children = 21 rad2 + 11 g4, total **4,220 = 3,757 rad2 +
     463 g4**, and both exact sets are **element-for-element identical** to
     `qitnpea-rad2-fleet-w1/work/exact_rad2_leaves.json` (3,757) and
     `exact_g4_leaves.json` (463) (`logs/repro_setcmp.txt`).
   The landed 4,270-leaf MTree additionally splits 50 g4 boxes by terminal
   slack (a Lean-side detail, not a census quantity). The census machinery is
   therefore the landed one, end to end.

## 1. Method (reproducible, zero Lean)

* Exact rational mirror of the NLI6 jet semantics (`src/jet6_v2.py`, 2^-256
  directed rounding) over the emitter's 413-node `gamma4fgcy` value DAG
  (14 tag-11 wide `atan`, 9 sqrt, 9 inv) and the 92-node `rad2 − 2` DAG; linear
  program order identical to the emitted node list (`prog.py`). Copied
  verbatim from the landed rad2-fleet lane snapshot.
* Split rule = the landed `cover2.search`: test rad2 first, else g4; split the
  axis `argmax_i w_i·Σ_j w_j|e_ij|` (fallback widest); midpoint bisection; DFS.
* Search uses the 112-pilot float guide (`fguide.py`); **every leaf is
  re-verified with the exact rational engine**, and any float-optimistic leaf
  is re-searched with the exact backend (the landed pipeline's exact-correction
  step).
* Depth cap 200, per-cell wall budget 3,600 s, per-box leaf cap 20,000 —
  no box hit any cap (`stopped=false` everywhere, 0 failed boxes).

## 2. Results (exact, per box)

### 2.1 Per-box

| box | guide n | exact n | rad2 | g4 | depth max | bad | refine kids | min rad2 margin | min g4 margin | volume | recheck |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|
| (1,1) | 3469 | **3478** | 855 | 2623 | 16 | 9 | 18 | 1.106e-04 | 1.838e-05 | OK | 122/122 ok |
| (1,0) | 12547 | **12547** | 739 | 11808 | 24 | 0 | 0 | 1.330e-05 | 7.754e-06 | OK | 63/63 ok |
| (2,0) | 7836 | **7841** | 3769 | 4072 | 19 | 5 | 10 | 1.664e-06 | 1.359e-05 | OK | 32/32 ok |
| **total** | | **23866** | 5363 | 18503 | | | | | | | |

### 2.2 Volume conservation and per-branch volume share

| box | leaves | volume sum == box | pairwise disjoint | rad2 volume share | g4 volume share |
|---|---:|---|---|---:|---:|
| (1,1) | 3478 | true | true | 0.2970 | 0.7030 |
| (1,0) | 12547 | true | true | 0.0642 | 0.9358 |
| (2,0) | 7841 | true | true | 0.5134 | 0.4866 |

### 2.3 Depth histograms (exact leaves)

| box | depth:count |
|---|---|
| (1,1) | 5:1, 6:85, 7:218, 8:558, 9:834, 10:811, 11:517, 12:269, 13:122, 14:49, 15:10, 16:4 |
| (1,0) | 8:30, 9:269, 10:1043, 11:2349, 12:3048, 13:2664, 14:1539, 15:666, 16:365, 17:255, 18:150, 19:77, 20:58, 21:18, 22:9, 23:5, 24:2 |
| (2,0) | 9:50, 10:386, 11:1351, 12:2153, 13:2043, 14:1216, 15:421, 16:153, 17:37, 18:25, 19:6 |

Margins: every leaf margin in the table above is an exact rational `slack`.
For a g4 leaf,
`slack = (certified lower bound of γ4) − w·0.0057`; for a rad2 leaf,
`slack = (certified lower bound of rad2) − 2`. Both branches are certified by
the same interval semantics the Lean terminals check (`pCheckTerm` /
`pCheckTermH` / `pCheckXT`).

## 3. Coverage / volume conservation

Each box is partitioned by its kink cells; each cell's leaves are checked to be
inside the cell, pairwise disjoint, and to sum **exactly** to the cell's
6-dimensional rational volume; the global sum is checked against the box
volume. Results: see `work/cover_<i3>_<i4>.json` and §2 table
(`volume_sum_eq_box = true`, `global_disjoint = true`, 0 problems for all
three boxes).

## 4. Independent re-verification

Per box, ≥16 leaves (first 4, middle 4, last 4, deepest 4, plus 4 evenly
spread per cell) were re-checked two independent ways:

1. **path B exact**: the emitter's own AST→jet traversal
   (`qeval.eval_box` + `emit_gamma4.Builder`, the path kernel-validated by
   `Fcert_eq_target`) must reproduce the path-A exact slack **bit for bit**;
2. **60-digit Decimal point value** of the direct mathematical formula
   (`dec_math.py`: own `atan`, own `π` via Machin, own `sol0/mm1/mm2`; no
   interval kit) at the leaf centre must fall inside the tight value interval
   of the point jet at the same point (the point jet's interval width is the
   `atan` truncation bound, ~1e-4 here), and the direct value at both box
   corners must exceed the target.

Results: `work/recheck_<i3>_<i4>.json` — **217 sampled leaves, 0 failures**
(122 + 63 + 32; see the §2 table). A rerun of the `(1,1)` recheck is
byte-identical (`work/recheck_1_1_rerun.json`), so the check is deterministic.

A further cross-check runs the B&B with the **exact backend and no float
guide** on selected cells of `(1,1)`: cell 0 gives 111 leaves (guide+verify:
117) and cell 5 gives 594 (guide+verify: 651) — `work/exactcell_1_1_0.json`,
`work/exactcell_1_1_5.json`. The guide-based count is thus a slight
*over*-estimate (5–9 % on these cells), not an under-estimate.

## 5. Cost projection (measured anchors, explicit extrapolation)

Anchors (measured, cited):

| anchor | value | source |
|---|---|---|
| rad2 leaf (92-node DAG, packed `pCheckTerm`) | **3.39 s/leaf** (235 modules, 12,721.6 s CPU / 3,757) | `c9b00f80c`, `qitnpea-rad2-terminal-close-w1/DELIVERY.md` §5.1 |
| g4 leaf, tag-11 tight (`pCheckXT` marginal) | **10.96 s/leaf** (+1.4 s soundness ⇒ **12.4**) | `4744a38f1`, pq §8 `tag11-halfatn-packed-w1` row |
| g4 leaf, tag-11 tight 16-leaf pilot (incl. fixed cost) | **9.55 s/leaf** | same row |
| g4 leaf, hybrid `pCheckTermH` | **12–14 s/leaf** | `1ea9e6d94`, pq §8 `qitnpea-packed-terminal-w1` row |
| 4,270-leaf MTree | **69.4 s / 18.2 GB** | `c9b00f80c` §5.2 |
| 7,532-probe axiom audit | **9.3 s** | `c9b00f80c` §5.3 |
| Nli island compile | **95.8 s** | `c9b00f80c` §5.4 |

Extrapolation assumptions (stated explicitly): g4 cost is linear in leaf count
and independent of the kink-cell `lin` pattern (the DAG is 413 nodes; cells
with `f_i = 0` fold to 407–410 nodes, ≤1.5 % cheaper — ignored); rad2 cost is
linear; tree/audit scale linearly in leaf count from the 4,270-leaf /
7,532-probe anchors; tree/audit/Nli are single serial modules. Wall@3 assumes
3 Lean slots with leaf modules parallelising perfectly (the rad2 fleet's
16-leaf modules); tree/audit/Nli stay serial.

| box | g4 | rad2 | total | leaf CPU·h | tree+audit+Nli | **CPU·h (base)** | band 9.55–14 s/g4 | wall@1 | wall@3 |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| (1,1) | 2623 | 855 | 3478 | 9.84 | 0.04 | **9.88** | 7.81–11.05 | 9.88 | 3.32 |
| (1,0) | 11808 | 739 | 12547 | 41.37 | 0.09 | **41.46** | 32.11–46.71 | 41.46 | 13.88 |
| (2,0) | 4072 | 3769 | 7841 | 17.57 | 0.07 | **17.64** | 14.42–19.45 | 17.64 | 5.93 |
| **total** | 18503 | 5363 | 23866 | 68.78 | 0.15 | **68.93** | **54.29–77.16** | 68.93 | 23.08 |

Band and sensitivity: using 9.55 s/g4 (best measured, all 14 tag-11 nodes
inside the tight guard) the total is **53.9 CPU·h**; at the 12.4 base,
**69.0 CPU·h**; at 14 s/g4 (hybrid upper), **77.5 CPU·h**; at 18.51 s/g4
(the landed *wide* `pCheckX` marginal — the worst case where every tag-11 node
falls back to delegated evaluation), **100.6 CPU·h**.

That last row would breach the *aggregate* 80 h line, so it matters whether
the tight tag-11 guard applies. Measured over the exact cell corners
(`work/atan_args.json`, `logs/atan_args.log`): the 14 atan arguments satisfy
`|t| ∈ [0, 1.17]` and **26–35 % of the (point, permutation) samples have
`|t| > 1/2`** — i.e. a mixed situation, so a g4 leaf costs between the tight
marginal 10.96 s and the wide 18.51 s; the 12.4 base (= 10.96 + 1.4 soundness)
and the 12–14 hybrid band are the defensible planning numbers. **Per box, even
the all-wide 18.51 s/g4 worst case stays under 80 CPU·h**
((1,1) 14.2 h, (1,0) 61.4 h, (2,0) 24.5 h).

## 6. Verdicts

| box | leaves | CPU·h (base) | gate | verdict |
|---|---:|---:|---|---|
| `(1,1)` | 3,478 | 9.9 | ≤10k leaves, ≤80 h | **GO** |
| `(1,0)` | 12,547 | 41.5 | ≤10k / ≤80 h | **CONDITIONAL** — 12.5k leaves (25 % over the GO leaf line), 41.5 CPU·h (52 % of the hour gate); same terminal/assembly, so it batches with the other two |
| `(2,0)` | 7,841 | 17.6 | ≤10k / ≤80 h | **GO** |

None is `PAUSE_COST`: coverage has no gap (0 failed boxes, exact volume
conservation), and all three are inside the 80 CPU·h hour gate. The
CONDITIONAL on `(1,0)` is purely the 10k-leaf GO threshold; it does **not**
imply any mathematical obstruction. **This is a cost census, not a NO-GO on
anything**: no statement is refuted, no route is closed.

Recommended split if a Lean lane is launched: `(1,1)` + `(2,0)` in one lane
(11,319 leaves ≈ 27.7 CPU·h, both GO) and `(1,0)` in a second (12,547 leaves ≈
41.5 CPU·h), or all three in one lane ≈ 69 CPU·h / ≈ 23 h wall at 3 slots.

## 7. What a follow-up Lean lane needs (all landed; no new mathematics)

1. New `stmtBox_1_1 / _1_0 / _2_0` + containment into the cover roots — only
   `nb17_two_hminus_bounds`, `hplus_eq`, `sqrt8_le_cover`
   (`QitnpeaAlignKit.lean:171/174/180`), i.e. the same bridge as `(1,2)`.
2. Per-box `assembly_bank` wrapper (`1 + bankGenMid i3 + bankGenMid i4 = w`,
   `norm_num`) around the generic `assembly_bank_of_cover`
   (`QitnpeaTermCover.lean:1124`).
3. Leaf emission: rad2 leaves reuse `QitnpeaRad2Common` / `pCheckTerm` /
   `f91_eq_target` (all generic in the box); g4 leaves reuse
   `QitnpeaTermHybrid.pCheckTermH` (landed) or the tag-11 tight
   `OxLeafTight.pCheckXT` (landed `4744a38f1`).
4. One merged KD-tree file per box (the `(1,2)` instance is 4,079 lines for
   4,270 leaves; `(1,0)` would be ~12.5k leaves ⇒ ~12k lines) — mechanical
   emitter output.
5. `Nli.lean` proof swap for the three theorems (statements frozen).

No statement/definition change, no new axiom, no `native_decide`. The only
non-mechanical item is the kink-cell `lin` pattern per leaf (a fixed 6-bit
tag, already part of the emitter's `target_ast`).

## 8. Limitations / UNRESOLVED

* The census is a *cost* census. It does **not** prove any of the three
  statements; it proves that an exact rational B&B of the landed shape closes
  each cover root with the stated leaf counts (0 failed boxes, exact volume
  conservation, independent sampled re-checks).
* The exact-corrected counts are produced by guide-search + exact-verify +
  exact-refine (the landed pipeline). The exact-backend-only cross-check on
  `(1,1)` cells 0 and 5 gives 5–9 % *fewer* leaves (111 vs 117; 594 vs 651),
  so the reported counts are not under-estimates.
* The `(1,2)` reproduction is bit-identical at the float-guide stage and
  reaches the landed exact box set; the landed MTree's 4,270 leaves include a
  further 50-box terminal-slack split that is a Lean-side detail, not a census
  quantity.
* **ERRATA**: the work order's `2*hminus = 2.4627328` is not the repo's
  `hminus`; the landed bounds give `2*hminus ∈ [2.4635, 2.46352]` and an
  independent 60-digit root solve gives `2.463508844180…`
  (`logs/hminus_root.txt`). The census uses the proved bounds; the `H_mono`
  corner sign is unchanged.
* Wall-clock projections are extrapolations from the cited measured anchors,
  not new Lean measurements (zero-Lean lane). They assume the tag-11 tight
  terminal (`4744a38f1`) is available for the g4 leaves; with the hybrid
  `pCheckTermH` the band is 12–14 s/g4 (total ≤77.5 CPU·h).

## 9. Snapshot layout

```
DELIVERY.md  Evidence.md  census.tsv  SHA256SUMS
(per-leaf dump: work/leaves.tsv, 23,866 rows)
scripts/     (boxes, cells, census, census2, recheck, dec_math, probe_*, exact_cell,
              quick_judge, negctl, project, report, make_tsv, sanity, validate_dec, src/)
work/        (guide/exact/cover/recheck/probe/negctl/repro/projection/summary JSONs, census.tsv)
logs/        (every run's stdout; hminus_root.txt; git_status.txt; repocheck.txt)
```

Reproduce from `scripts/` with the commands in `Evidence.md` §4 (all
`python3 -I`, no Lean, no network).
