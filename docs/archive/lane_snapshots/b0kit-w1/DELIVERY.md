# DELIVERY — b0kit-w1（B0 校准首两案执行包）

日期：2026-10-28。车道性质：**纯预备车道，零执行**（零发射/零求解/零 emit_rpn
全量；探查仅限文件只读、JSON 解析、`memory_pressure -Q` 采样一次、脚本
`bash -n` + dry-run 打印）。

## 交付物

| 文件 | 内容 |
|---|---|
| `B0-FIRE.md` | 执行包正本：两案参数表（§1）→ 逐步命令序列 步0-步10（§2，每步预期输出样例 + 异常分支）→ 决策树门级检查清单 T1-T7/G1-G3（§3）→ 资源与并行纪律 + 内存暂停脚本（§4）→ VERIFY-AT-FIRE 清单（§5）→ 参数拼写源码实证附录（§6）→ 与上游文档的差异勘误 6 条（§7） |
| `b0_fire.sh` | 命令序列脚本化（步 = g1/g2/g3/t1/t2/t3/t4/bare/stagea/t4a1/prep/memguard）。**默认 dry-run 只打印**；`DRY=0 bash b0_fire.sh <step> [1|2] [tag]` 真执行。rc 捕获经 pipefail + PIPESTATUS，断点 = rc 非零即停 |
| `PROGRESS.md` | 车道记账 |

## 两案参数表摘要

- **案 1** `ZTGIJCF4 0 0 0 0 1821661595`（case 文件 `ZTGIJCF4_0_0_0_0_1821661595.json`）：
  `ineqs_tmpl_ast.json` records[0]（ineq.hl:468-484 mk_ineq_F4(0,0,0,0)）；7 维
  （hminus 第 0 维 [1.2,1.3] 外扩盒）；预期 ~20,941 ops / 63 ite；预期边际
  +1.2e-3（全波最薄）；prep 兜底 = 2 条 split。
- **案 2** `QITNPEA1 1 1 9063653052 A`（`QITNPEA1_1_1_9063653052_A.json`）：
  records[17]（ineq.hl:827-862 add_QITNPEA1(1,1)）；预期 ~19,867 ops / 60 ite；
  边际 +1.5e-2；prep 兜底 = 8 条 split。
- TM 旗标：`--ite-hull2 --tm-div2`（T2/T3 档）；T6.3 最后一组加
  `--tm-tight --gsplit2`（--gsplit2 须配 --ite-hull2：bb_arb.c:2843-2849 硬校验）。

## 命令序列结构（12 步）与 VERIFY-AT-FIRE 项

序列 = G1 工具链自举（A0 原文 + TSKAJXY 冒烟）→ G2 emit_rpn 一条命令两案
→ G3 case 核查 → T1 bare 64k → T2 TM 4M → T3 TM 20M（nohup + rc 落日志）
→ T4a/T4b/T4c 质检三连 → （分支）bare 同预算重跑 → Stage A 产 params
→ T7 案 2 重入 → T6 归因（残叶解剖 + 最后一组旗标）→ prep 最小启动包。

VERIFY-AT-FIRE 6 项（V1 ops 实值对照 / V2 T1 时长 / V3 20M 峰值内存 /
V4 Stage A 时长与 params 对账 / V5 克隆 FillParams olean 在位 / V6 残叶手工
cert 端点填法），每项附验证命令，见 B0-FIRE.md §5。

## 资源与并行

- 机时锚：T1 秒-分钟级（15 min 上限）；T2 1-3 h；T3 4-12 h（nohup，预算耗尽
  即弃）；prep 包 <0.5 h。两案 T1/T2 层面 ≤2h = MASTER-PLAN S2 排程预算；
  20M 深档不占排程。
- 并行：B0 求解器与 lp/lake 抢核不抢锁；`memory_pressure -Q` 空闲 <50% →
  `kill -STOP` 求解器（不停 lp），≥60% → `kill -CONT`（守望脚本
  `b0_memguard.sh`，输出格式已实测采样）。Stage A 的 FillParams 构建走
  `/tmp/kepler_build_lock.sh` 段间窗。不碰 A2 进程/锁。
- 日志约定：`/tmp/b0w1/{cases,certs,logs,pids,cases_prep}`，判定回写本目录
  `RUNLEDGER.tsv`（台账行格式见 B0-FIRE.md §4）；/tmp 易失，收波拷回快照。

## 与 RUNBOOK/DECISION-TREE 不一致的发现（详 B0-FIRE.md §7）

1. **rc 捕获缺陷**：DECISION-TREE T1/T2 的 `… | tee` 命令 `$?` 取的是 tee 的
   rc（恒 0），bb_arb 真实 rc 丢失——本包全部命令以 `set -o pipefail`/
   `${pipestatus[1]}`/`sh -c '…; echo rc=$?'` 修正。
2. **G3/A2 首断言对 tmpl 族必假**：`assert d['id']==p.split('/')[-1]` 必失败
   （case JSON 的 id = idv 含空格；文件名才是 safe_name 下划线形，
   emit_rpn.py:1110/:1411/:1529 实证）——照抄会把健康 case 误判「全线停」。
   本包步 2 改为显式传 idv 对桩。
3. **`--gsplit2` 前置约束**：必须与 `--ite-hull2` 同给、与 `--gsplit` 互斥
   （bb_arb.c:2846/2849 硬 die），上游旗标组恰好满足，仅显式标注防拆用。
4. **emit_rpn「全部通过」措辞**：实际汇总为 `中点冒烟求值: OK/ERR/straddle`，
   ERR>0 可为合法（中点奇异 EvalError）；硬判据应是 emitted/skipped 计数。
5. **MASTER-PLAN「B0 ≤2h」vs DECISION-TREE「20M 4-12h」**：前者是排程预算，
   20M 为 nohup 深档「预算耗尽即弃」，口径不冲突但需记账时区分。
6. **flint 头位置**：`/opt/homebrew/include/flint.h` 不存在（头在
   `include/flint/` 子目录）——A0 配方本就正确，防排障误判。

## 风险与边界

- P3（y-空间直配闭合性）仍未知——本包的全部目的就是把它的判决机械化；
  最坏分支（T6 F1 切界层）的最小启动包（prep 2/8 split 发射 + 64k）已封装
  为 `prep` 步，半小时内可出「剖分可闭与否」实证。
- Stage A/Stage B 的 Lean 侧依赖（工作克隆、FillParams、CertG demo 债）超出
  B0 判决所需，仅 Stage A 落位命令入包（步 7），Stage B 留发射波 farm。
- 本包未验证项全部显式标 VERIFY-AT-FIRE；未做任何 ssh/远程/主仓写。
