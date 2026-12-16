# DELIVERY — `qitnpea-v4-concave-w1` (QITNPEA V4 concavity pieces)

Lane `qitnpea-v4-concave-w1`, 2026-11-28. Baseline `eb17f51f` (worktree
`/tmp/qitnpea-v4-concave-w1/repo`). Main repo tracked: **zero changes**.
Toolchain 4.32.2, single `lean` process, copy-style olean pool in
`/tmp/qitnpea-v4-concave-w1/pool` (APFS clone, `find -type l | wc -l` = 0 after
replacing the four pre-existing dangling `shadow/` links with nothing).

## 0. 判词（一句话）

**PARTIAL / 条件式**: the roster is corrected (11 → **12** pieces, ERRATA §1),
all six slot-level second-derivative closed forms are now **proven** to be the
genuine second derivatives of `gamma4fgcy · lmfun` (this is the "C.2
real-valued identity" the y6 pilot never reached), and the 12 `ConcaveOn`
pieces are reduced to **one explicit pointwise curvature inequality each**.
The **unconditional** 11/12 `ConcaveOn` are **UNRESOLVED**: their residual
obligation is a certified *sign* of a closed-form transcendental expression
over 5 free coordinates, not an algebraic identity (evidence in §4).

## 1. ERRATA — the "11 片" is 12 for the first wave

Sources: `holparity-qitnpea-corner-w1/PARITY_CARD_qitnpea_corner.md:83-87`
("11 片 = y1:2 + y2:1 + y3:3 + y4:3 + y5:1 + y6:1"),
`qitnpea-scout-w1/QITNPEA-SCOUT.md` §2, `qitnpea-table-probe-w1/TABLE-PROBE.md`
§9 (V5).

The first wave is `QITNPEA1_1_2` / `1_2_0` / `1_1_1` with boxes

| debt | y1 | y2 | y3 | y4 | y5 | y6 |
|---|---|---|---|---|---|---|
| `1_1_2` | `L1` | `L2` | `L1` | `HPL` | `L2` | `L2` |
| `1_2_0` | `L1` | `L2` | `HPL` | `L2` | `L2` | `L2` |
| `1_1_1` | `L1` | `L2` | `L1` | `L1` | `L2` | `L2` |

with `L1=[2hmin,2hplus]`, `L2=[2,2hmin]`, `HPL=[2hplus,√8]` (rationalised:
`[2.4635,2.6508]`, `[2,2.4635]`, `[2.6508,2.8285]`), kink at `2.52`.

Per-slot intervals occurring in the wave:

* `y1`: `L1` split at the kink → **2**
* `y2`: `L2` → **1**
* `y3`: `L1` split → 2, plus `HPL` → **3**
* `y4`: `L2` (**present in `1_2_0`**), `L1` split → 2, plus `HPL` → **4**
* `y5`: `L2` → **1**
* `y6`: `L2` → **1**

Total **12**, not 11. The card's `y4:3` omits the `y4 ∈ L2` slice required by
`1_2_0` (`Assembly.lean:1614`, `bank_QITNPEA1tmpl 2 0`). The card's own
`battery_census` line for `1_2_0` gives `axes 3,2,2,2,2,2` = 96 corners, whose
`y4` axis is the two-candidate `L2` axis — the missing slice is exactly the
concavity of that axis. `QITNPEA-SCOUT.md` §9.1 also lists the axis as
`y4 ∈ [2,2hmin]` for `1_2_0`.

The `2 γ3 debts` exclusion (scout §0 item 1) is unchanged: `5400790175b` carries
`+γ3` in its main branch; the second exception in the campaign text
(`nliRestQITNPEAv24003532128`) is **not** a γ3 debt (it is γ4-based with six
algebraic disjuncts) — that part of the campaign sentence is a separate口径
issue, not used here.


## 1b. 花名册（12 条，定理名）

| # | 定理 | slot | 区间 | 分支 | 用于 |
|---|---|---|---|---|---|
| 1 | `g4cp_piece_y1_L1a` | y1 | `[2.4635,2.52]` | left | `1_1_2`/`1_2_0`/`1_1_1` |
| 2 | `g4cp_piece_y1_L1b` | y1 | `[2.52,2.6508]` | right | 同上 |
| 3 | `g4cp_piece_y2_L2` | y2 | `[2,2.4635]` | left | 同上 |
| 4 | `g4cp_piece_y3_L1a` | y3 | `[2.4635,2.52]` | left | `1_1_2`/`1_1_1` |
| 5 | `g4cp_piece_y3_L1b` | y3 | `[2.52,2.6508]` | right | `1_1_2`/`1_1_1` |
| 6 | `g4cp_piece_y3_HPL` | y3 | `[2.6508,2.8285]` | right | `1_2_0` |
| 7 | `g4cp_piece_y4_L2` | y4 | `[2,2.4635]` | left | `1_2_0` ← **卡里缺的片** |
| 8 | `g4cp_piece_y4_L1a` | y4 | `[2.4635,2.52]` | left | `1_1_1` |
| 9 | `g4cp_piece_y4_L1b` | y4 | `[2.52,2.6508]` | right | `1_1_1` |
| 10 | `g4cp_piece_y4_HPL` | y4 | `[2.6508,2.8285]` | right | `1_1_2` |
| 11 | `g4cp_piece_y5_L2` | y5 | `[2,2.4635]` | left | 三债 |
| 12 | `g4cp_piece_y6_L2` | y6 | `[2,2.4635]` | left | 三债 |

（每条 = `g4cp_concaveOn_y{k}` 的一个实例；`slot` 定理本身对任意同分支区间成立。）

## 2. What is proved in `Gamma4ConcavePieces.lean` (new file)

Namespace `Kepler.Text` (same as the sibling `Gamma4Concave.lean`), all names
prefixed `g4cp`.

1. **Closed forms** `g4cpV2_k`, `g4cpS2_k`, `g4cpD2_k`, `g4cpCurv_k` for
   `k = 1..6`: the second derivative of the `y_k` slice of
   `gamma4fgcy · lmfun`, assembled only from on-disk atoms
   (`volY_hasDerivAt2_yk`'s value, `ztgDihY2_y*`, `g4dDDihY*`, `lmfun` slope
   `L`). No unfolding of the atoms is ever required.
2. **Correctness** `g4cp_hasDerivAt2_y1..y6`: each `g4cpCurv_k` is the
   derivative of the proven first derivative `g4dDVolY_k − g4dDVol4f_k`.
   This closes the "real-valued identity" step that the y6 pilot
   (`qitnpea-wave1-y6-w1`, `Budget_EXHAUSTED`) listed as `C.2`.
3. **Concavity** `g4cp_concaveOn_y1..y6`: for any interval `[lo,hi]` inside one
   `lmfun` branch, from
   * the other five coordinates' box bounds (`2 ≤ y_j ≤ 2.8285`),
   * `hcont : ContinuousOn` of the slice on the **closed** interval (only used
     to reach a kink endpoint),
   * `hΔ : ∀ t ∈ Ioo lo hi, 0 < deltaY` (domain non-degeneracy),
   * `hcurv : ∀ t ∈ Ioo lo hi, g4cpCurv_k … L ≤ 0`,
   conclude `ConcaveOn ℝ (Icc lo hi)`. Uses
   `Mathlib.ConcaveOn_of_hasDerivWithinAt2_nonpos` via the in-tree bridge
   `Kepler.Text.concaveOn_of_hasDerivAt2_nonpos`'s Mathlib source.
4. **The 12 pieces** `g4cp_piece_y*`: the roster of §1, each an instantiation
   of §2.3 with the concrete interval and slope (`−1/(h0−1)` on the left of
   the kink, `0` on the right).

## 3. 未闭合 / 缺什么（精确）

* **`hcurv` (the real gap).** `g4cpCurv_k` contains `√Δ` and `arctan`-derived
  atoms; its sign is **not** an algebraic consequence of the box. Numerical
  maxima of `∂²γ4/∂y_k²` per piece are all ≤ −0.13 (§4), i.e. the certificates
  are true with 2.6–6.8× margin over the pilot's `−0.05` threshold, but a
  proof needs a certified numeric bound over the 5 free coordinates. The
  on-disk envelopes (`g4w_D*`, `g4w_deltaX*`) are 106×/500–5000× loose and
  cannot discharge it; the IExpr/Dyadic/`arctanI` kit from
  `qitnpea-table-probe-w1` is the only known carrier (the y6 pilot hit 16 GB
  on one such certificate).
* **`hcont`.** `gamma4fgcy` is continuous (the `lmfun` kink is continuous), but
  `ContinuousOn` of the slice is not formalized here. For the 6 pieces whose
  interval is strictly inside one branch (`[2,2.4635]`, `[2.6508,2.8285]`)
  the original bridge `concaveOn_of_hasDerivAt2_nonpos` applies without
  `hcont` (the `HasDerivAt` data holds at the endpoints too); only the 6
  kink-adjacent pieces genuinely need it.
* **`hΔ`.** `0 < deltaY` on the slice. For the actual first-wave boxes this is
  a polynomial-positivity fact (`g4w_deltaX_bounds` gives `96 ≤ Δ` on
  `g4wBox`, which covers the `[2.4635,2.6508]⁶` sub-boxes but not the
  `2.8285` coordinates); it is taken as a domain hypothesis, exactly as every
  on-disk `volY/dihY` derivative lemma does.

No new `axiom`/`sorry`/`admit`/`native_decide`; no existing statement or
definition touched.

## 4. 证据（数值，导航）

`∂²γ4/∂y_k²` over each piece, other coordinates sampled in the wide
`[2,2.8285]⁵` superset box (1500 samples, `scratch/piece_curv.py`):

| piece | max ∂²γ4 | piece | max ∂²γ4 |
|---|---|---|---|
| `y1 [2.4635,2.52]` | −0.3193 | `y4 [2,2.4635]` | −0.1938 |
| `y1 [2.52,2.6508]` | −0.2818 | `y4 [2.4635,2.52]` | −0.3173 |
| `y2 [2,2.4635]` | −0.1322 | `y4 [2.52,2.6508]` | −0.2936 |
| `y3 [2.4635,2.52]` | −0.3235 | `y4 [2.6508,2.8285]` | −0.3350 |
| `y3 [2.52,2.6508]` | −0.2950 | `y5 [2,2.4635]` | −0.1611 |
| `y3 [2.6508,2.8285]` | −0.3104 | `y6 [2,2.4635]` | −0.1496 |

Component decomposition (same script `curv_decomp.py`): on the first-wave
boxes `∂²volY/∂y_k² ∈ [−1.64,−0.26]`, `−Σ C_j ∂²D_j ∈ [−0.07,+0.99]`,
`−2C'∂D ∈ [0,+0.14]`; the negative sign of the total is a genuine cancellation,
not a termwise fact — which is why `hcurv` cannot be discharged by coarse
bounds.

## 5. 编译 / 公理 / patch（实测）

* `nice -n 19 <lean 4.32.2> --threads 1 -o <lane pool>/…/Gamma4ConcavePieces.olean <src>`
  → **RC=0 / 0 error**（仅 6 条 `hlohi` unused-variable warning）；单进程，峰值 RSS ≈ 6.1 GB，
  全程 `pressure=1`；olean 2,485,720 B **只写车道池**，主仓 `.lake-432` 无此文件。
* `#print axioms`（7 条抽检，原文见 `logs/compile_final.log`）：
  `g4cp_upsX_sq_pos` / `g4cp_hasDerivAt2_y1,y4,y6` / `g4cp_concaveOn_y6` /
  `g4cp_piece_y6_L2` / `g4cp_piece_y4_HPL` 全部 = `[propext, Classical.choice, Quot.sound]`；
  零 `sorryAx`、零新公理、零 `native_decide`。
* `patch.diff`（1 文件 / +1,736 行）：sha256 `db4382e5…`；在独立 pristine
  `eb17f51f` worktree 上 `git apply --check` **PASS**，apply 后文件 sha256
  `b63a03d5…` 与车道文件逐字节一致；主仓 `git status --porcelain` **0 行**。

## 5b. 文档口径勘误（本轮实测 vs 任务书指针）

任务书指向 `docs/nli-campaign.md` §1.10 / §8.9，但该文件 §1.10 是
“Bernstein 代表定标”、§8 是“下一步清单”（无 §8.9）；QITNPEA 单表路线的现行判词
在 `docs/nli-campaign.md` §8 第 9 条（`nli-campaign.md:972-1006`）与
`docs/priority-queue.md` 续1573（`:786-812`）。这不是数字冲突，是**章节号漂移**；
按 AGENTS §6.1 只记在本车道交付，不改账本层。

## 6. 下一步（给后续车道，不含糊）

1. **`hcurv` 的证书**：对每一片，把 `g4cpCurv_k` 的符号化为
   `Dyadic`/`Kepler.Interval.arctanI`/`sqrtDI` 的可判定布尔检查（`qitnpea-table-probe-w1`
   的 `T1..T4` 路径），用一次 `by decide` 覆盖 5 个自由坐标的盒。数值最大
   `∂²γ4` 已给（§4），余量 2.6–6.8×；风险是 IExpr 的 **大小**（y6 pilot 单片 16 GB），
   必须先做**拆文件 + 逐原子白名单**的 pilot（`qitnpea-wave1-y6-w1/DELIVERY.md` 的
   续作路线 1）。
2. **`hcont`**：对 6 个 kink 邻接片，或（a）证 `ContinuousOn`（lmfun 在 2.52 连续 +
   `volY/dihY` 的连续性），或（b）把 `ConcaveOn` 换成
   `Kepler.NliBanks9.min_of_piecewise_concave` 的两片假设（其证明只用
   `concaveOn_min_endpoints`，仍需闭端点）。对 6 个非邻接片，用
   `Kepler.Text.concaveOn_of_hasDerivAt2_nonpos`（`HasDerivAt` 在闭区间端点也成立）
   即可去掉 `hcont`。
3. **`hΔ`**：对第一波三个盒，`g4w_deltaX_bounds` 覆盖 `[2.4635,2.6508]⁶` 子盒；
   `HPL` 坐标（`≤2.8285`）需要一次独立的多项式正性（`nlinarith` + 端点单调性），
   或直接作为域假设保留（与库内所有 `volY/dihY` 导数引理同型）。
4. **接线**：`boxInf_le_of_piecewise_concave` 的 `hconc` 对**任意**其余坐标量化，
   不能直接吃局部盒内凹性（`qitnpea-wave1-prep-w1/ERRATA.md` §7）；接债时用
   `boxInf_le_of_slice_min`（`hstep` 带盒内 `hx`），或先把每个片的 `ConcaveOn`
   加上"其余五坐标盒内"前提再逐点应用。
