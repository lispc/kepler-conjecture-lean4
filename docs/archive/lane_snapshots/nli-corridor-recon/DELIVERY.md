# DELIVERY — nli-corridor-recon（2026-10-28）

## 交付物

| 文件 | 内容 |
|---|---|
| `WORKORDER.md` | 80 直源五桶工单：R(rest 56)/T(tsk 8)/C(cell3 7)/COMP(5)/IF(4)，六波执行序 + HOLD-HW 清单 + A2/N2 分界判据 |
| `Evidence.md` | 全枚举表（源 × Assembly.lean 行 × PA21 def 行 × HOL ineq.hl 锚）、A11 链拓扑与 axiom probe 实测、Phase 4 边界证据、口径警告 |
| `DELIVERY.md` | 本文件 |

## 核心结论（三句话）

1. **80 = 56 rest + 8 tsk + 7 cell3 + 5 接口分量 + 4 接口散件**；71 叶的闭合 = G4 证书（HOLD-HW）
   + A2 式粘合（ACTION，样板已两验：A1 605 分片、A2 964,984 叶，公理均标准三）。
2. **锥刻度的诚实现状**：纯 Lean 现在能动的真实 −N ≈ 0-7（常数算术/单调筛余，先例命中率 5/71 ≈ 7%）
   + TADIAMB −1（需强机器一次证书重发射）；6 枚 Ids 注册表骨架不在锥内，注册表走廊扩表不移动 151。
3. **语句级雷**：5 枚主骨架中 2 个依赖 sorry-opaque def（ox3q1hP25@PA25:89、main_nonlinear_terminal_v11@LA1:975）
   ——证书到库前必须先做 P-W2 语句移植，否则灌装无承接面。

## 预算实账

- 工具调用：**33 次**（上限 70），未触发 55 次简报线。
- 耗时：单会话内完成（上限 2h 内）。
- 主仓改动：**零**（全只读；探针在 /tmp/nlirecon/，未重建 olean）。

## 诚实边界

1. **pm12 oleans 陈旧**：Assembly.olean（10-28 11:13）早于 A2 提交（10-30 21:49），
   probe 中 `nliRestQITNPEA3725403817` 的 sorryAx 系伪影；其真证以 HEAD 源面 + TSV 781 行 +
   commit `de8707da` 三方一致证实。**下次 `lake build` 后应重跑探针复核**（一条命令，
   已写入 Evidence.md §2 口径警告）。
2. **probe 未覆盖**：5 枚主骨架/62 rest 叶的 sorryAx 状态来自源面静态读取（`:= sorry` 字面），
   未逐枚 #print（陈旧 olean 下无增益）；TSV 2026-10-26 刻度为其内核级佐证。
3. **R-W2 筛余产出未知**：常数算术判据的机械化筛查（python 数值）本程未执行
   （属下一车道 0.5 天工作量），0-5 的预期区间是先例外推非实测。
4. **HOL 行号精度**：未逐一展开的 bank def（约 20 枚）其 ineq.hl 行号以 PA21 docstring 为准
   （已 grep 存册 109 个独立锚）；表中标注"——"者需接线波顺手回填。
5. **工作树在途车道**：la1concl-reroute-w1（Assembly.lean +18/LocalConcl.lean +82 未提交）
   与本面无交集，但其落地会改变 Assembly olean——本报告行号以 HEAD `6eb839bd` 源面为准。

## 给下一车道的移交清单

- 立即可开：R-W1 粘合工厂化（A2QITNPEAGlue 模板化）+ P-W1（idsLpIneqs 接线 + 3397113841 对账裁决）。
- 需用户决策：TADIAMB 证书重发射是否挤占强机器窗口（一次 ~101s 求解 + 持久化发射）。
- 需强机器日：HOLD-HW 四项（WORKORDER.md §2）。
