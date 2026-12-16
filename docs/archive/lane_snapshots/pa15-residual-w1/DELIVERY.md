# DELIVERY — lane pa15-residual-w1 (PA15 残余 own-sorry 直源清仓)

- 主仓 `~/repos/kepler-conjecture-lean4`，起工 HEAD = `ae1374ee`（基线 cone K_REACH 2,079,707 / SORRIED 135 / AXIOM 624）
- 目标文件 `lean/Kepler/Text/PackingAuto15.lean`（HEAD 5890 行 / bare-sorry 5）
- 交付态 `Work.lean` = HEAD + 本 diff（7048 行 / bare-sorry **0**）
- 零新 import、零 `open Classical` 新增、零新 `sorry/admit/native_decide`、主仓 tracked 零改动（起工中途一个本车道误落的未跟踪文件 `kit_histo.diff` 已当场删除，收工 `git status --porcelain` 净）

## 1. 逐条 GO/NO-GO 表（5/5 全 GO，0 NO-GO；全部公理面 = `[propext, Classical.choice, Quot.sound]`，零 sorryAx）

| # | 件（HEAD 行号） | 判定 | 闭法一句 | axioms |
|---|---|---|---|---|
| 1 | `CARD_BOUNDARY_INT_BALL_BOUND_1` (:463) | **GO** | 新短证（~95 行）：格点环带 `A := intBall x (r+k1) \ intBall x (r-k2)` 有限（`p15w1_intBall_finite`＝PA1 `finite_int_ball` :115 逐字自拷，PA1 olean 本 checkout 不可 import）；半径 1/2 球两两不交（`p15w1_intBall_dist_ge` 新证：异格点坐标差为非零整数 ⇒ dist ≥ 1）且落在加厚壳 `ball x (r+k1+1/2) \ ball x (r-k2-1/2)`；`measureReal_biUnion_finset` 给 `|A|·(π/6) ≤ 壳体积 ≤ BOUNDARY_VOLUME x (k1+1/2) (k2+1/2) · r²`（壳界由 `p15w1_BOUNDARY_VOLUME`＝文件内 :484 已证件的顺序前置逐字拷贝），取 `C = Cv/(4π/3·(1/2)³)` | 标准三 |
| 2 | `CARD_BOUNDARY_INT_BALL_BOUND` (:468) | **GO** | _1 版 ~25 行推论：`k1,k2` 无正性时平移到正窗 `max k1 0 + 1 / max k2 0 + 1`（sdiff 单调 `intBall` 随半径单调），卡片数 `Nat.card_coe_set_eq`+`Set.ncard_le_ncard`+`Nat.cast_le` 收口 | 标准三 |
| 3 | `MCELL_ID_MXI` (:2070) | **GO** | self-copy：其体即 `p15w1_mxi_2_main`＝同文件 `p15_mxi_2_main`（:4685-:4765，`MCELL_ID_MXI_2` :4768 的既有真证）逐字前移拷贝链（:4336-:4763 共 10 个私有助件，`p15_`→`p15w1_`；`p15_rogers_common` :1780 在插入点之前、复用不拷）；新体一行 `exact p15w1_mxi_2_main …`——与 `MCELL_ID_MXI_2` 同理 `hhd : hdV ul = hdV vl` 假设未被使用 | 标准三 |
| 4 | `CARD_EDGEX_LE_16` (:5865) | **GO** | self-copy：PA18 :9594-:9677 的 `p18_vx_card_le4`+`p18_card_edgex_le16` 逐字拷入（`p18_`→`p15w1_`），其中 `p18_cellParams_spec` 以 PA15 自有已证的 `p15_cellParams_exists_of_mcellSet`（:5029，同陈述）替代；新体一行转调 | 标准三 |
| 5 | `BOUND_GAMMA_X_lmfun` (:5885) | **GO** | self-copy：PA18 :9399-:9779 的整套真证 kit 逐字拷入（sol0/tau0/mm1/mm2 数值件 + setSum 微件 + sol/totalSolid 非负 + `p15w1_gammaE` + `p15w1_edgex_finite`，`p18_`→`p15w1_`）；组装体仅在 `hcard` 处改引本文件已上移为真证的 `CARD_EDGEX_LE_16 V X hp hs hm'`（PA18 版用的是它自己的私有拷贝） | 标准三 |

无 NO-GO。上一波工单建议的 4 条路线（BOUNDARY+1/2 球计数 / VX≤4 计数 / PA18 gamma 转正 / MXI 刚性链）全部按建议落地；`BOUND_GAMMA_X_lmfun` 因 PA18 件为 `private`（跨模块不可见）且本车道只写 PA15，采用"拷体不搬债"——未改 PA18 一字。

新增私有件 27 个（全部 `p15w1_` 前缀、插在首个消费者之前、同一 `namespace Kepler.Text` 内）：
- kit D（:462 前）：`p15w1_finite_of_injOn_image`、`p15w1_norm_sq_eq_sum_three(_sub)`（PA1 :94/:99/:109 拷）、`p15w1_intBall_finite`（PA1 :115 拷，`int_ball`≡`intBall`）、`p15w1_coord_sq_le_norm_sq`+`p15w1_intBall_dist_ge`（新证）、`p15w1_BOUNDARY_VOLUME`（本文件 :484 顺序前置拷）；
- kit A（:2069 前）：`p15w1_leftActionList_four_explicit`、`p15w1_symm_mem_lt`、`p15w1_trunc1/2_leftAction`、`p15w1_trunc_set_eq`、`p15w1_voronoiList_subset`、`p15w1_equidist_of_set`、`p15w1_mxi_eq_of_lt`、`p15w1_mxi_mixed_contra`、`p15w1_mxi_2_main`（本文件 :4336-:4763 逐字前移拷）；
- kit B（:5865 前）：`p15w1_vx_card_le4`、`p15w1_card_edgex_le16`（PA18 :9594-:9677 拷）；
- kit C（:5885 前）：`p15w1_sol0_nonneg`、`p15w1_sol0_lt_pi_div_five`、`p15w1_tau0_pos`、`p15w1_mm1_nonneg`、`p15w1_mm2_nonneg`、`p15w1_setSum_nonneg`、`p15w1_setSum_le_card_mul`、`p15w1_sol_nonneg`、`p15w1_totalSolid_nonneg`、`p15w1_gammaE`（def）、`p15w1_gammaE_le`、`p15w1_edgex_finite`（PA18 :9399-:9705 拷）。

## 2. census 前后对照

bare-sorry（`grep -E '(by sorry|:= sorry|^[[:space:]]*sorry[[:space:]]*$)'`）：

```
HEAD:  5（:465 CARD_BOUNDARY_INT_BALL_BOUND_1 / :470 CARD_BOUNDARY_INT_BALL_BOUND
         / :2074 MCELL_ID_MXI / :5867 CARD_EDGEX_LE_16 / :5888 BOUND_GAMMA_X_lmfun）
Work:  0（全部闭合；文件内仅剩 :67 既有 header 注释里的 `sorry` 一词，非 bare sorry）
standalone 编译 `declaration uses 'sorry'` 警告：5 → 0
```

## 3. 预期 cone / union 增量（双口径分列）

| 口径 | K_REACH | SORRIED | AXIOM |
|---|---|---|---|
| cone | **+0**（无新源；5 件均在 PA15 现有文件内闭合） | **−5**（135 → 130 预期；PA15 在锥内，5 条 own-sorry 直源清除） | 624 不变（闭合件公理面全部标准三，无新 axiom 面；5 条源由 sorryAx 链改为零 sorryAx，若计数器按 sorryAx 实例计则 −5，待编排者官方地图对账定谳） |
| union | +0 | −5（同上，PA15 单文件双口径同计） | 同上 |

消费者链核对（本波闭合不引起任何下游面变化）：
`grep` 全仓显示 `BOUND_GAMMA_X_lmfun`/`CARD_EDGEX_LE_16` 的下游（PA18 :9378/:9707、PA19 :550 注释）消费的是 PA18 自己的私有拷贝/垫片，不引 PA15 源；`MCELL_ID_MXI` 无跨文件消费者（PA21 :5945 用的是已证的 `MCELL_ID_MXI_2`）；`CARD_BOUNDARY_INT_BALL_BOUND(_1)` 零消费者。⇒ 本波为纯 cone SORRIED 直源下降，不触碰任何 KIZHLTL/PA18 接口。

## 4. 验收读数（命令与原文见 Evidence.md）

- kit 后 PA15 整文件 standalone：`RC=0`、`grep -c ': error' = 0`、`grep -c "declaration uses 'sorry'" = 0`（`logs/work_lean6.log`）
- `#print axioms`（`logs/workax_lean.log`）：5 闭合件 + 7 邻件/输入件（`MCELL_ID_MXI_2`、`MCELL_ID_OMEGA_LIST_N`、`gamma_y_lmfun_bound2`、`PACKING_BALL_BOUNDARY`、`BOUNDARY_VOLUME`、`FINITE_VX`、`MCELL_SUBSET_BALL8_2`）全部 `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**（含 `MCELL_SUBSET_BALL8_2` 链——PA10 的 `HDTFNFZ`/`MEASURABLE_MCELL` 实为已证，PA18 注释中 "still sorry" 说法过时）
- 陈述冻结：5 件签名（到 `:=` 前）HEAD/Work 逐字相等（python 比对，`Evidence.md` §3）
- kit：`+1163 / −5`（histogram diff），删除面 = 恰好 5 行 `… := sorry`（签名文本在 `+` 侧逐字保留）
- `git apply --check` 对起工 HEAD `ae1374ee` **PASS**；apply 后与 `Work.lean` 逐字节相等（scratch 验证）
- 编译告警 41 条全为既有 linter 类（unusedVariables/simp-arg 等，多数来自冻结陈述本身未用的假设与被拷贝的原有代码），无 error/无 sorry 相关

## 5. 残件与缺口表

无残件。PA15 own-sorry 清零。后续合并波可在闸外做去重（kitA 链并入 :4336-:4763 原位、`p15w1_BOUNDARY_VOLUME` 并回 `BOUNDARY_VOLUME`、kitB/kitC 与 PA18 私有件对表），不在本波范围。

## 6. 预算自报

- 工具调用 ~66（≤120）；墙钟 ~2h10m（≤3h）
- 编译迭代 6 轮（round1 9 err → round6 0 err），全部改动只在 /tmp，主仓 tracked 零改动
- 未跑 auto_gate.sh、未跑官方地图（按工单留给编排者落库时统一跑）；未用 lake；未动其他车道快照
