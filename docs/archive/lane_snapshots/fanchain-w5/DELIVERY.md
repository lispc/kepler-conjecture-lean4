# DELIVERY — fanchain-w5（W5 波：LocalAuto9 `SEQUENTIALLY_DIVH_p9` 填体，S7 全闭）

日期：2026-10-28。主仓 ~/repos/kepler-conjecture-lean4 tracked 零改动
（收尾 `git status --porcelain` = 0）。基线 HEAD = 78c4aba0。scratch = /tmp/fanw5/。
禁止项合规：零 `lake` 子命令、未触 `lean/.lake/`（LEAN_PATH 复用
/tmp/lfainteg/asm_check/leanpath.txt）、未写 /tmp/lfainteg、/tmp/pm12_oleans、
/tmp/orch_*、/tmp/lane_*、/tmp/sweep*、/tmp/pm12b2、/tmp/sf9*、/tmp/fanw1、
/tmp/fanw2、/tmp/fanrecon。

## 1. 交付物（$S/fanchain-w5/）

| 文件 | 内容 |
|---|---|
| kit-fw5.diff | 单文件 LocalAuto9.lean 补丁，**净 +102 行**（+106/−4）；头形 `--- a/lean/Kepler/Text/LocalAuto9.lean` / `+++ b/lean/Kepler/Text/LocalAuto9.lean`；`git apply --check` 对 HEAD 干净通过；与 W2 kit 无 hunk 重叠（可 3way） |
| Evidence.md | HOL 846 行 ↔ Lean 步骤提纲、压缩比、12 发探针日志、祖先集、API 陷阱实录 |
| DELIVERY.md | 本件 |

5a/5b 拆分：**同一 kit 内一次交清**（5a = private `fw5` 服务件六件：
`fw5_proj` def + `fw5_cont_dot`/`fw5_cont_smul`/`fw5_cont_sub` +
`fw5_proj_ne_zero` + `fw5_dihV_eq` + `fw5_continuousAt_dihV`；5b = 定理体 6 行
装配），无需二次接力。

## 2. 落库清单（编排者）

1. `git apply` kit-fw5.diff → lean/Kepler/Text/LocalAuto9.lean（单文件）；
2. 重建 olean（lake 侧，本车道未执行）：`Kepler.Text.LocalAuto9` 及下游。
   与 W2 kit 合并时无需改编排顺序（两 diff 无重叠；若 W2 的
   `+import LocalAuto11` 在途，直接叠加即可）；
3. 复跑归因探针（Evidence §2 att 配方）：预期
   `TOTAL_REACHABLE_KEPLER_DECLS 4 / SORRIED 0 / AXIOMS 0`（S7 出清；cone 内
   4 声明数不变——S7 是叶，本件不新增任何可达声明）；
4. W6（S8 装配波）可直接接力：本件把 `fw5_continuousAt_dihV`（ ContinuousAt
   形）留在文件内（private），W6 若需要 Tendsto 形/其它投影连续件可直接
   复用 fw5 件或按 Evidence §4 的组合子表重排。

## 3. EV32 实账（W5 完成判据，全数达标）

- 整文件 standalone 编译（HEAD 拷贝打 kit + 尾追
  `#print axioms Kepler.Text.SEQUENTIALLY_DIVH_p9`）：**RC=0**；
- 公理面 = `[propext, choice, Quot.sound]`（标准三；`choice` =
  `Classical.choice` 短显）——**无 sorryAx，零其它新根**；
- 截断探针（head 至 S7 尾）：RC=0，区内唯一 sorry 警告 = JBDNJJB3_p9
  （a:570，非本波域，全仓零消费者死端）；
- sorry 账：文件 18 → 17（恰 −1 = S7）；其余 17 处逐字同位；EV32 警告 16 条
  全部既有，fw5 区零命中；
- 陈述冻结逐字（signature diff = 空）；新件零 sorry/admit/native_decide、
  零新 import、零新 set_option、全 private；
- 归因探针（HEAD olean 视角）：TOTAL 4 / SORRIED 1 = 自身（parent=自身，叶）
  / AXIOMS 0 —— 与 recon S7 行「叶 sorry」逐字一致；落库重建后预期出清。

## 4. 诚实边界

- **全闭，无 5b 缺口**。工单预期「最难单波 150–350 行、允许拆 5a/5b 两波」
  实际一次成绿，净 102 行。
- 工单预期「仅经 S6 继承 sorryAx」未发生：证明走 `dihV` def 的 arccos 闭式 +
  `Real.arccos` 全直线连续，完全不经 azim/S6。这使 S7 与 W4 彻底解耦。
- `_hn`（逐 n 非共线）在本路线未进入——是 arccos 全域连续带来的证明自由度，
  陈述按冻结未动；消费链（S8/W6）不受影响。
- 遗留非本波域：JBDNJJB3_p9 仍 sorry（recon 判死端，零消费者）；LA9 其余
  16 处 sorry 归 W1–W4/W6/W7 与 wedge 车道。
- 「落库后 SORRIED 0」的最终确认需编排者重建 olean 后复跑 att（本车道 lake
  禁用，EV32 公理面为等价证据）。

## 5. 预算实账

- lean 进程 16 发（全串行 + nice -n 19 + script pty）：mini×4、fw5_probe×7、
  btrunc×1、ev32_b×1、att×1（见 Evidence §2 明细）；整文件编译 1 发
  （EV32 主验证）+ 截断 1 发，远低于配额 ≤4。
- 调用账 ≈ 40 / ≤120；墙钟 ≈ 40 min / ≤2.5h；60 发中途简报阈值未触发
  （绿件已闭环，无需中途汇报）。
