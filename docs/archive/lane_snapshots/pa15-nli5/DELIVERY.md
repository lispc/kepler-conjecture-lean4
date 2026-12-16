# DELIVERY — lane pa15-nli5 (PA15 五件 e2e 直源收尾)

- 主仓 `~/repos/kepler-conjecture-lean4`，HEAD = `1c0b328f`
- 目标文件 `lean/Kepler/Text/PackingAuto15.lean`（HEAD 5198 行 / own-sorry 11）
- 交付态 `Work.lean` = HEAD + 本 diff（5890 行 / own-sorry 5）
- 零新 import、零 `open Classical` 新增、零新 `sorry/admit/native_decide`、主仓 tracked 零改动（仓内无本车道未跟踪文件）

## 1. 闭合件（6 件，全部公理面 = `[propext, Classical.choice, Quot.sound]`）

| # | 件（HEAD 行号） | 证法一句 | 规模 |
|---|---|---|---|
| 1 | `SUM_PAIR_2_SET` (:5022 陈述 :5024) | PA18 `p18_sum_pair_2_set` 体逐字自拷贝：`Finset.sum_fiberwise_of_maps_to` 把有序对和按 `{p.1,p.2}` 纤程化，每纤程恰两条序（`(m,n)`/`(n,m)`），和 = `2 * f e` | ~105 行 |
| 2 | `BOUNDARY_VOLUME` (:481)【bonus，为 3 的前置】 | `measureReal_sdiff`（`k1+k2 ≥ 0` 时内球⊆外球；`k1+k2 < 0` 支为空）+ `volume_ball_fin_three` + `toReal(ofReal c)=max c 0`；立方差 `u³-l³ ≤ max(k1+k2,0)·3u²`（`u=max(r+k1,0)`、`l=max(r-k2,0)`、`u ≤ (|k1|+1)r`），`C = (4π/3)·3·max(k1+k2,0)·(|k1|+1)²` | ~95 行 |
| 3 | `PACKING_BALL_BOUNDARY` (:496) | 环带点集的单位球两两不交且落在加厚壳 `ball p (r+k1+1) \ ball p (r-k2-1)`；`measureReal_biUnion_finset` 给 `|A|·(4π/3) ≤ 壳体积 ≤ BOUNDARY_VOLUME p (k1+1) (k2+1) · r²`，取 `C = Cv/(4π/3)` | ~85 行 |
| 4 | `BOUNDS_VGEN_klemma` (:5105) | `Packing.finite_inter_ball` 的 `key` 体积计数论证平移心到 `u0`：单位球不交且 ⊆ `ball u0 (r+1)` ⇒ `|T|·(4π/3) ≤ (r+1)³·(4π/3)`；再反证有限性、`Nat.card = ncard = hfin.toFinset.card` | ~60 行 |
| 5 | `MCELL_SUBSET_BALL_4` (:525) | 五 case：`i=0/1` 走 `mcell0/1 ⊆ rogers`，rogers = `{ω_j}` 凸包、顶点都在 `closedBall (hdV ul) 2`（`p15_omega_dist_hdA`）⇒ `⊆ ball 4`；`i=3` 取 hull(trunc2 ∪ {mxi})：list 点由 `p15_barV3ImpFinite2`、`mxi` 由 `MXI_EXPLICIT`（`dist = √2`）；`i≥4` hull(list) ⊆ `ball 4`；`i=2` 两锥成员不等式相加 = `‖u1-u0‖² ≥ (d(x,u0)+d(x,u1))·d(u0,u1)·a`，`a = hl(trunc 1)/√2 = d(u0,u1)/(2√2)` ⇒ `d(x,u0)+d(x,u1) ≤ 2√2 < 4`；`u0≠u1` 由 `barV` 的 `voronoiNondg [u0,u1]`（`affDim=2`）对 `p15_volPosAffDim3`（若 `u0=u1` 则 `voronoiClosed` 正体积 ⇒ `affDim=3`）反证 | ~110 行 + 3 助件 |
| 6 | `CARD_MCELL_CONTAINS_POINT_klemma` (:5117) | `c = 5 * 125^4`：`p15_cellParams_exists_of_mcellSet` + `VX ⊆ setOfList` 给参数表 4 点全在 `ball u0 4` 内（`p15_barV3ImpFinite2`）⇒ 细胞集 ⊆ `(i ≤ 4) × (V∩ball u0 4 上的 4-表)` 的像；`CARD_LIST_4_klemma` + `BOUNDS_V4_klemma` + `ncard_prod`/`ncard_image_le` 收口 | ~110 行 |

新增私有助件（都放在首个消费者之前、同一 `namespace Kepler.Text` 内，前缀 `p15_`）：

- `p15_hl_pair2`（`hl [u,v] = dist u v / 2`，`HL_2` 体的前置私有拷贝——`HL_2` 在文件中声明于 :730，晚于 `MCELL_SUBSET_BALL_4`:525）；
- `p15_omega_dist_hdA`（omega 点到 head 距离 < 2，`p15_omega_dist_hd`:533 的前置私有拷贝，同因）；
- `p15_volPosAffDim3`（AJRIPQN.hl:42-60，PA17 `volPosLtAffDim3_p17` private 不可 import，自拷 ~40 行）；
- 复用既有 `p15_barV3ImpFinite2`（:246）、`p15_cellParams_exists_of_mcellSet`（:4767）、`CARD_LIST_4_klemma`（:5045）、`BOUNDS_V4_klemma`（:5109，其 sorry 链经 `BOUNDS_VGEN_klemma` 本波已真）。

> 助件为何是"拷贝"而非"前移"：`p15_omega_dist_hd`/`HL_2` 的既有行若前移会产生非 sorry/非注释的删除行，违反 kit 闸 rule 2。后续合并波可在闸外做一次去重（把 `p15_hl_pair2`/`p15_omega_dist_hdA` 各自并回 `HL_2`/`p15_omega_dist_hd`，并让 `p15_cone_pair_bound` 复用给 `MCELL_SUBSET_BALL_4` 的 `i=2` 支）。

## 2. 计数与验收读数

- own-sorry（`declaration uses \`sorry\`` 警告数，standalone 日志）：**11 → 5**（Δ −6 = 5 目标 + bonus `BOUNDARY_VOLUME`）
- 整文件 standalone：`RC=0`、`grep -c ': error:' = 0`、`grep -c 'declaration uses \`sorry\`' = 5`（命令与日志见 `Evidence.md` §1）
- 闭合件 `#print axioms`：全部 `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`，原文见 `Evidence.md` §2）
- 既有 12 件公理面漂移核：HEAD 与 Work 逐字相同（`AXIOM_FACE_NO_DRIFT`，`Evidence.md` §3）
- 陈述冻结：6 件签名（到 `:=` 前）HEAD/Work 逐字相等（`Evidence.md` §4）
- kit：`+707 / −15`，删除行 15 = 7 行 docstring + 8 行 `… := sorry`/`sorry`（签名文本在 `+` 侧逐字保留）；`git apply --check` 对 HEAD **PASS**
- 残件：**0**（5 件全闭；故无 `Kit-draft-pa15-nli5.lean`）

## 3. 搬债审计（以 `docs/e2e-reachability-map.tsv` 为准）

`grep` 读数（该 tsv 共 754 行，头部 `SORRIED 123` / `AXIOMS 624`）：

```
SUM_PAIR_2_SET                    0
MCELL_SUBSET_BALL_4               0
PACKING_BALL_BOUNDARY             0
BOUNDS_VGEN_klemma                0
CARD_MCELL_CONTAINS_POINT_klemma  0
BOUNDARY_VOLUME                   0
BOUNDS_V4_klemma                  0
PackingAuto15                     0      (整文件不在该图)
KIZHLTL                           0
```

⇒ 按地图行口径，这 6 件**不在当前 e2e 锥**（PA15 整文件不足图）。闭环后本文件的 5 个残留 sorry 全部是既有非目标件，未引入新债；本波未新增任何对 sorried 件的体内引用（新体内引用的 `HL_2` 由 `p15_hl_pair2` 本地化、`ROGERS_EXPLICIT`/`MCELL_EXPLICIT`/`MXI_EXPLICIT`/`VORONOI_LIST_3_SINGLETON_EXPLICIT`/`SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`/`TRUNCATE_SIMPLEX_EXPLICIT_1`/`BARV_3_EXPLICIT`/`CLOSED_VORONOI_CLOSED`/`VORONOI_SET_SING`/`CARD_LIST_4_klemma`/`BOUNDS_V4_klemma`/`BOUNDARY_VOLUME` 均已在库真证）。
**不做 K-REACH / K-SORRIED 上升声明**：本波只把 PA15 的 own-sorry 从 11 压到 5；地图口径下 K-REACH/COVERAGE 不变。

## 4. 残件与缺口表

无残件。文件余下 5 个 sorry（本波不碰，供下波排期）：

| 件 | HEAD 行 | 缺口 |
|---|---|---|
| `CARD_BOUNDARY_INT_BALL_BOUND_1` | :463 | `intBall` 格点环带计数；`BOUNDARY_VOLUME`（本波已真）可作体积输入，格点需用半径 1/2 球（整数点间距 ≥ 1）做不交计数 |
| `CARD_BOUNDARY_INT_BALL_BOUND` | :468 | 同上，无 `0<k1/0<k2` 假设版 |
| `MCELL_ID_MXI` | :1812（Work） | 需 `MCELL_ID_*` 刚性 + `mxi` 唯一性（GIANT 级） |
| `CARD_EDGEX_LE_16` | :5500（Work） | `edgeX` 对 `VX` 的计数（`VX ≤ 4` 点 ⇒ 至多 16 边），需 `VX` 基数界 |
| `BOUND_GAMMA_X_lmfun` | :5521（Work） | `gammaX` 常数界（PA18 有 `p18_BOUND_GAMMA_X_lmfun` 同名真证可转正） |

## 5. 下波工单建议

1. **`CARD_BOUNDARY_INT_BALL_BOUND(_1)`**（~60–90 行/件）：用本波 `BOUNDARY_VOLUME` + "整数点 `x` 的 `ball x (1/2)` 两两不交（`dist ≥ 1`）且落在加厚环带" ⇒ `|格点|·(4π/3)·(1/2)³ ≤ C·r²`。两件可共享同一私有引理。
2. **`CARD_EDGEX_LE_16`**（~40–80 行）：`edgeX V X = { {u,v} | u,v ∈ VX V X, u≠v }`，`VX` 是 `truncateSimplex (k-1)` 的点集，长度 ≤ 4 ⇒ `Nat.card ≤ Nat.card (Sylvester 2-子集)`；`NAT_CARD_EDGE ≤ 16` 走 `Nat.card` 的 `Finset.powersetCard` 计数。
3. **`MCELL_ID_MXI`**：PA18/PA14 已有 `MCELL_ID_OMEGA_LIST_N` 真证；`mxi` 认同需要 `MCELL_ID_*` 与 `mxi` 的 `Classical.epsilon` 唯一性，建议先做 `mxi` 在等细胞下的 `dihV`/`segment` 认同子件。
4. **`BOUND_GAMMA_X_lmfun`**：直接消费 PA18 `p18_BOUND_GAMMA_X_lmfun`（同陈述真证，private，转正/别名即可，0–30 行；本波未动 PA18，待编排者批准可见性方案）。
5. **去重清理**（闸外一次做）：`p15_hl_pair2` → 并回 `HL_2`、`p15_omega_dist_hdA` → 并回 `p15_omega_dist_hd`、`p15_cone_pair_bound` 复用到 `MCELL_SUBSET_BALL_4` 的 `i=2`；需允许"移动声明"的 kit 规则例外。

## 6. 预算自报

- 工具调用 ~75 次（≤120）；墙钟 ~1h40m（≤3h）
- 未在 ~55 调用处发中途简报：55 调用时 6 件中已有 4 件闭合、余下 2 件在单一 probe 内推进且无需要裁定的分叉，故未打断；如需过程留痕，本轮 `logs/` 有 w1–w7 + baseax/workax2 全序列。
- 未用 `lake`、未写 `/tmp/lfainteg/`、未动其它车道 scratch；所有草稿在 `/tmp/pa15-nli5/`。
