# DELIVERY — fanchain-w6（W6 波：LocalAuto9 `CONTINUOUS_ON_RHO_FUN_AND_AZIM_p9` 填体，S8 全闭）

日期：2026-11-02。基线 HEAD = **b6b62ace**（W2+W5+W34 均已落）。主仓
tracked 零改动（收尾 `git status --porcelain | wc -l` = 0）。scratch =
/tmp/fanw6/。禁止项合规：零 `lake` 子命令、未触 `lean/.lake/`（LEAN_PATH
复用 /tmp/lfainteg/asm_check/leanpath.txt 只读）、未写 /tmp/lfainteg、
/tmp/pm12_oleans、/tmp/orch_*、/tmp/lane_*、/tmp/sweep*、/tmp/pm12b2、
/tmp/sf9*、/tmp/fanw1、/tmp/fanw2、/tmp/fanw5、/tmp/fanw34、/tmp/fanrecon。

## 1. 交付物（$S/fanchain-w6/）

| 文件 | 内容 |
|---|---|
| kit-fw6.diff | 单文件 LocalAuto9.lean 补丁，**净 +187 行**（+189/−2）；头形 `--- a/lean/Kepler/Text/LocalAuto9.lean` / `+++ b/…`；`git apply --check` 对 HEAD 干净通过；apply 回环 byte-identical；双 hunk 均限于 S8 区（a:928–944 → b:928–1131），与 W2/W5/W34 已落区零重叠 |
| Evidence.md | HOL 236 行 ↔ Lean 装配提纲、fw6 七件清单、11 发探针日志、EV32 实账、工具链陷阱 +8 条 |
| DELIVERY.md | 本件 |

fw6 服务件 7 件（全 private `fw6` 前缀，S8 紧邻其前）：`fw6_row_vecmats`/
`fw6_row_fin`/`fw6_fin_inj`/`fw6_eeCore`/`fw6_card_ee`/`fw6_cycRow`/
`fw6_azim_eq`；S8 体 = `continuousOn_finsetSum` 分项 + ρ 全直线连续 +
azim 项经 `fw6_azim_eq`（S6 + 分支条款 + cycle=前驱行）归约为行三元组
`dihV`，`fw5_continuousAt_dihV`（W5）在 S4/S5 非共线点处逐点 `ContinuousAt`
复合收尾。

## 2. 落库清单（编排者）

1. `git apply` kit-fw6.diff → lean/Kepler/Text/LocalAuto9.lean（单文件）；
2. 重建 olean（lake 侧，本车道未执行）：`Kepler.Text.LocalAuto9` 及下游
   （LA9 仓内零 importer，下游面 = 空集，GATE_ROOTS=Kepler.Text.LocalAuto9
   自根即全覆盖）；
3. 复跑归因探针（Evidence §2 att2 配方）：预期
   `TOTAL_REACHABLE_KEPLER_DECLS 250 / SORRIED 0 / AXIOMS 0`——S8 出清，
   **本链 LA9 侧 8/8 载体全绿**（S1 空洞真豁免，链不依赖）；
4. W7（S9 CHANGE_SUM + S10 CONTINUOUS_ON_TAU_FUN）可直接接力：S10 的 HOL
   路线 = CHANGE_SUM + S8 + CARD_F_SY_EQ，三件输入全部标准三在库
   （CHANGE_SUM 仍 sorry，归 W7）。

## 3. EV32 实账（W6 完成判据，全数达标）

- 整文件 standalone 编译（HEAD 拷贝打 kit + 尾追
  `#print axioms Kepler.Text.CONTINUOUS_ON_RHO_FUN_AND_AZIM_p9`）：**RC=0**；
- 公理面 = **`[propext, choice, Quot.sound]` 标准三**（`choice` =
  `Classical.choice` 在文件既有 `open Classical` 下的打印缩写）——
  **零 sorryAx、零其它新根**；
- 工单预期「仅经 S4/S5/S6 继承 sorryAx」未发生：W34 于本车道开发中途落地，
  S4/S5/S6 已标准三，S8 直接零债务继承（优于预期）；
- sorry token 账 12 → 11（裸 `  sorry` 11 → 10），恰 −1 = S8；其余逐字
  同位（声明级警告 11 → 10，被移除的恰为 S8 声明行，零新增）；
- 陈述冻结逐字（signature diff = 空，STATEMENT-BYTE-IDENTICAL 机检）；
  docstring 末段追加 fanchain-w6 注记（纯注释，repo 惯例，W34 先例）；
- 新件零 sorry/admit/native_decide/open Classical/set_option；零新 import；
  全部 private；`fw6` 前缀全仓无撞名；
- 主仓 tracked 零改动；`git apply --check` + 回环 byte-identical 双 PASS。

## 4. 诚实边界

- **S8 全闭，无缺口**。工单估 120–250 行，实交净 +187。
- **S7 陈述本体（`SEQUENTIALLY_DIVH_p9`）未被 S8 消费**：装配直接用 W5 的
  private 服务件 `fw5_continuousAt_dihV`（S7 证明的 ContinuousAt 核）——
  HOL 的序列连续性路线（CONTINUOUS_ON_SEQUENTIALLY → SEQUENTIALLY_DIVH）
  被逐点 ContinuousAt 组合吸收。`SEQUENTIALLY_DIVH_p9` 本身仍标准三在库；
  若 W7 按链图消费其陈述，直接可用（链依赖形态变化已记 Evidence §6）。
- **LOFA_DETERMINE_AZIM_IN_FA 未消费**：`azimInFan_p2` 分支条款由
  `fw6_card_ee`（EE 二元组 + `ncard = 2`）直接判定；p2/p4 hypermap 双渲染
  之间无 localFan_p2 桥件，故不走 LOFA——与 W34 在 S6 的诚实等价替代同型。
- **`fw6_eeCore` 内联复刻 LA4 private `ee_eq_setOfEdge_p4`** 六行体
  （`FAN.1` 侧），零 import 变更、零 LA4 改动。
- att「落库后 SORRIED 0」的最终确认需编排者重建 olean 后复跑 att2（本车道
  lake 禁用；EV32 公理面为等价证据）。
- 遗留非本波域：JBDNJJB3_p9（recon 判死端）、CHANGE_SUM_TAU_FUN_p9 与
  CONTINUOUS_ON_TAU_FUN_p9（W7）、MINIMUM_IN_B_SY_p9 及 Section 2 各件。

## 5. 预算实账

- lean 进程 11 发（att ×2、min1、dev ×6、ev32_a ×1；全串行 + nice -n 19 +
  script pty）；整文件（LA9 规模）1 发，配额 ≤4 余 3。
- 调用账 ≈ 52 / ≤120；墙钟 ≈ 1.8 h / ≤2.5 h；60 发中途简报阈值未触发
  （EV32 一次全绿，绿件闭环）。
