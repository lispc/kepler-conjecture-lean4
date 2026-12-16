# DELIVERY — farm-ops-w1（农场 / LP 统一排产表，零 lean 规划车道）

日期：2026-11-18。车道：`farm-ops-w1`。工作区 `/tmp/farm-ops-w1`；快照本目录。
**主仓 tracked 零改动**（`git status --porcelain` 全程空；提交前复验）。

## 0. 结论（可被引用的硬数字）

| 项 | 数字 | 证据 |
|---|---|---|
| 当前锥内债（HEAD `4b0b86fe`） | **51** = 50 `nli*` + 1 hLP | MEA：`rg ":= sorry" lean/Kepler/Assembly.lean` = 56 处（含 1 注释）− 5 条锥外 `*Ids` |
| **Gate-0 冻结 43 条** | **43 条待办 / 0 已消** | 本文件 §1；`nli-campaign.md` §1.7 + pq 续1222 |
| 43 构成 | FARM-BB 27 / ANALYTIC 6 / ANALYTIC? 6 / BLOCKED 2 / LP 2 | `DEBTS.tsv` |
| 无 gate 9 条 | **已消 2**（`cell3-…wt0corner` `83144d4d`；`nliTskXLLIPLS` `58ade83a`+`c940aae7`+`e4c384e6`）/ **余 7**（解析 2、农场 3、BLOCKED 2） | MEA git log + Assembly 面 |
| math5 四债 | **0 已消**；可解析 3（wt2A / wt1 / iyou-sharpv2）；BLOCKED 1（sqrt8，数学不可能性已定量） | `math5-w4/sqrt8_route_map.md` §9；census 续1193 |
| 农场批次 | **6 批**（F1 / F2a / F2b / F2c / F3 / F4）+ 1 条件批 F5 | §3 |
| 农场总核时 | **27,000 CPU·h 中心，区间 13,500–54,000** | `recost` total_h 求和（脚本机器计算） |
| 墙钟 | 17.6 天 @64 并发 / 8.8 天 @128（理想；实际 ×1.3） | §4 |
| 内存 / 磁盘 | 12 GB per lean（Rule P 叶实测 10.2–10.3 GB）；scratch 1.7 TB 中心 / 3 TB 上限（LP 占 0.83–0.95） | MEA + DOC |
| **非农场可闭** | **8 条**（N1 iyou 1 + N2 cell3 2 + N3 ZTG 4 + N4 ox3q1h 1），0 解冻 | §2 |
| 需用户解冻 | **5 项**（农场批 / Rule P 规模化 / certtm 特性开发 / LP 层 / 磁盘算力） | `FARM_PLAN.md` §6 |

**没有 `#print axioms` 输出可贴**——本车道零 lean、零落库，不声称任何债已闭。

## 1. 43 条对账（核心交付的一半）

- **43 = 52 − 9**（2026-11-16 `nli-map52-w1` 的挂分支算术，`NLI52_MAP.tsv` 53 行）。
- 9 条无 gate = `nliTskXLLIPLS` + 纯 MATH 3（cell3corner / cell3sqrt8 / iyou-sharpv2）
  + 现行引擎 4（IXPOTPA / PEMKWU / TEWNSCJ / QITNPEAv2）+ `nliOx3q1h`。
- 2026-11-17/18 消掉的 2 条**都在 9 条里**：
  `nliCell3QZECFICwt0corner`（`83144d4d`，math5 件 1，SORRIED 53→52）、
  `nliTskXLLIPLS`（kernel 波 5,212/5,212 + 装配三笔，SORRIED 52→51）。
- ⇒ **43 冻结债 0 条已消**。`ox3q1h` S2b Batch1（`8326ca5e`）是该债前置件不是 −1；
  `sqrt8` 是挂起；`math5` 件 2 交付的是"不可能性定量 + 4 条零 sorry 基石"。
- 当前 51 债的机器对账见 `b/START.md` §1 与 `FARM_PLAN.md` §1.3。

## 2. 非农场捷径（8 条 + 6 条待侦察，0 解冻）

| 单 | 债 | 估时 | 收益 | 主要风险 |
|---|---|---|---|---|
| N1 `iyou-sharpv2-slots-w1` | `nliTskIYOUOBFsharpv2` | 3–5 车道日 | −1 | h2d 上方区域 30–80 叶 2D 证书（Rule P 已 opt-in） |
| N2 `cell3-wt-mono-w1` | `nliCell3QZECFICwt1`、`…wt2A` | 5–8 车道日 | −2 | wt1 余量仅 +4.514e-5 |
| N3 `ztg-g4corner-build-w1` | ZTG 解耦 4 | 4–7 车道日 | **−4** | R1 宽盒包络精度（fallback 全凹性 +50–100%） |
| N4 `ox3q1h-close` | `nliOx3q1h` | 余 20–80 lean-h，1–2 周 | −1 | 288 槽包络 + 依赖 SF 111（在飞） |
| N5 `ztg-joint-scout-w1` | ZTG joint 6 | 1 车道日，零 lean | 决定 6 条去向 | 无明显风险（纯数值侦察） |

## 3. 农场排产（摘要，细节见 `FARM_PLAN.md` §5）

| 批 | 债数 | 核时中心 | 解冻 |
|---|---:|---:|---|
| F1 便宜档 pilot（TEWNSCJ / PEMKWU / QITNPEAv2 / TXQTPVC / 5400790175b / BIXPCGW7274） | 6 | 418 | ①② |
| F2a QITNPEA 家族 | 11 | 12,619 | ①② |
| F2b GLFVCVK4 / FHBVYXZ / tsk sym | 8 | 8,118 | ①② |
| F2c audit ENGINE 4 | 4 | 4,400 | ①② |
| F3 TerminalV11（85 支 + 3 MATH + 补粘） | 1 | 600 | ①② |
| F4 LP（`nliLpIneqs` + `Kcblrqc` + hLP） | 2 | 845 | ④⑤ |
| **合计** | **32** | **27,000** | |
| F5（条件）ZTG joint 6 | 6 | 3,000 | ①② |

## 4. 需用户解冻（仅请求）

1. **nli 农场证书批**（30 条 FARM-BB 债，仅 nli 叶级，不触 585 基座）；
2. **Rule P 规模化解冻**（bounded opt-in → 批量叶；不批则叶全走 Rule C = 12× 核时）；
3. **certtm 特性开发**（sqrt8 区间细分 / wt0 的 log 规则 / IXPOTPA mixed-tm；
   不是 TM3 量产，Mono\* 与 D 层仍 hold）；
4. **LP 证书层解冻**（42,889 bound 叶）；
5. **磁盘/算力**（LP ≥1.2 TB，nli scratch ≥3 TB，64–128 并发内核）。
   附：请求对 AGENTS §1「明确不做：证书农场」做**口径限定裁定**（585 shard vs nli/LP）。

## 5. 工件清单（全部在本快照）

| 文件 | 内容 |
|---|---|
| `FARM_PLAN.md` | 主文档（8 节：对账 / 逐债判定 / 优先级与依赖 / 非农场工单 / 农场批 / 解冻 / 风险 / 复现） |
| `DEBTS.tsv` | **52 行 × 21 列**机器可读表（43 冻结 + 7 无 gate + 1 hLP + 1 已闭参考行），按 priority 排序 |
| `gen_debts.py` | DEBTS.tsv 的唯一生成器（含数与来源标签；`python3 -I gen_debts.py DEBTS.tsv` 重出全表+合计） |
| `boxwidths.py` | 盒宽实测（30 个 case JSON）：6 维自由 + 1 钉死 hminus 槽；wmax 0.46–2.37 |
| `b/START.md` | 开场理解 + 执行序 + 纪律自检 |

## 6. 诚实边界（评审请先读）

- **核时是 EST**：叶数全部是 `bb_arb` TRUNC@100k 的**下界**；recost 的 poly 档假设
  已被 `IXPOTPA` 实测推翻（1.2+ s/叶，差 60–240×）。本计划只沿用 recost 的
  TM/plain 档，并给 ×0.5–×2 区间；**F1 是唯一校准点，F1 未跑前 F2 数字不可当预算**。
- **olean 体积第二未知**：0.2 MB/叶来自 TSKAJXY；若 nli 叶检查项更大（`c_sqrt=3112`
  两条），磁盘可能 3–6 TB。
- **Gate-0 NO-GO 的正确读法**：是"CertTM2 叶数效率未达自身 GO 线（p3 248 vs 64）"，
  不是"不可证"。若日后复活 CertTM2，判词应改写为"贵 4×但可跑"。
- **TerminalV11 是合取债**：85 支缺一不减 SORRIED；正确顺序 = 3 MATH → 补粘 →
  21 支进锥 → 85 支农场。
- **sqrt8 不可回头**：`route_map §9` 是数学不可能性（a-矩形损失 = 8× 角点余量），
  任何"再试分项矩形"的工单都是重复已证负结果。

## 7. 交接点

1. 编排者把 §3 的非农场 N1–N5 按序发车（N3 的 R/C 双车道 + N1/N2 可并行；N4 等 SF 111）。
2. §4 的 5 项打成**一次性裁决包**呈用户；F1 单独立项（pilot，允许小预算先跑）。
3. 若用户批 F1：先出 `F1_CALIB.md`（s/叶、olean/叶、叶档分布），再回填 F2a/F2b 的真实预算。
4. `DEBTS.tsv` 建议作为后续所有 nli 排产工单的机器底册（避免再手抄 43 条）。
