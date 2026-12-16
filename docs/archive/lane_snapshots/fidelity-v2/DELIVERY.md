# DELIVERY — fidelity-v2（保真度审计 v2：NEEDS 指针接入）

车道基线 `d0cb83fd`（开工时 HEAD；车道内并行车落库 4 笔纯 docs/scripts 件至
`c200dac9`，`d0cb83fd..HEAD -- lean/` 零变更，数字对两基线同有效）。
主仓零改动（v1 正本 `lean/scripts/fidelity_check.py` 未动，v2 为本目录独立脚本，
importlib 加载正本作回归锚）；零构建零锁；全部产出入本快照目录。

## 文件清单

| 文件 | 说明 |
|---|---|
| `fidelity_check_v2.py` | v2 扫描器（804 行，独立可运行，`--help` 有用法；`--selftest` 全绿 rc=0） |
| `fidelity-audit-v2.md` | 全库审计报告（方法/881 口径对账/配对率对账/新增配对/UNRESOLVED/AMBIGUOUS/冲突抽查/Top-5 复核/自检） |
| `fidelity-audit-v2.tsv` | 全库逐件 11331 行（lean 锚/paired_v2/pair_src/route/HOL 锚/findings） |
| `PROGRESS.md` | 车道进度快照（3 笔） |
| `explore_needs.py` `explore2-4`(内联) | 普查脚本（881 口径对账、归属切分实验的留档） |

## 配对率 v1 → v2

- v1 报告（e21a568e 时点）：7779/11201 = **69.4%**
- v1 逻辑在本基线复算（= v2 锚，逐件与 v1 一致）：7806/11331 = **68.9%**
  （波次间 +130 声明/+27 配对，基线漂移）
- **v2（NEEDS/注释指针接入）：7811/11331 = 68.9%（+5 件）**
- v1 :1024「~90%+」预估不成立，机理见报告：882 条 NEEDS `.hl` 提及中带行号
  指针仅 604 且绝大多数躺在已配对件的 docstring 里（v1 已消费）；未配对 3525 件
  中 2987 件无任何指针线索；宽松归属可虚增 ~67 对但逐例核验多为假配对
  （段头/前向注记/浮动块注），v2 按任务书「不许假配对」原则排除，弃用指针
  5 条入 AMBIGUOUS 表、解析失败 167 条入 UNRESOLVED 表。
- NEEDS 解析率（普查口径）：`.hl` 提及 882（≈任务书 881）；带行号指针 604，
  其中 536 条经 v1 语义（包含±2 → 最近≤6）可解析（88.7%），basename 大小写/
  连字符变体由 v2 增强兜住（`Ajripqn.hl`→`AJRIPQN.hl` 等 8 个变体 basename）。

## 新 H 级计数

**0 条**。全库 H 级从 v1 时点的 2（SF-53 两处）降为 0——SF-53 已修
（`PackingAuto4.lean` 现为 `Icc 0 (ccCardP4 cc - 1)`，与 HOL 对齐），v2 正确不报；
v2 新增 5 对及全量重扫均无新 H。过程中曾出现的一条候选 H
（`p3g_SUM_NUMSEG4` ← `OXLZLEZ2.hl:403`）经人审定性为**段头指针误归属产生的
假配对**，已修复归属规则后消失。全量发现 H=0 / M=3282 / L=3035
（噪声类型沿用 v1 七类）。

## Top-5 人审复核四行（§6 第 7 项）

| 项 | v2 结论 |
|---|---|
| SphereKit `num1` | **RESOLVED**（SF-58 `956d75ec`）；HEAD 现文与 HOL 正本逐项同号同构，v2 扫描零发现 |
| ContraFanDeep:3598 `cf4_etaP_box` | **FALSE-POSITIVE 维持**，机理修正：条目引用正确（ETA_Y_4_POINTS_INEQ 证法母体），Lean 件是其盒式内核重述，数值不等是「内核 vs 命题」编码差非误植 |
| LocalAuto11:192 `dartStd4_p11` | **截断移植嫌疑不成立**：刻意不透明签名桩（真锚 Ineq.hl 不在语料）；v1 三常数缺失系 `docname:quad_4240815464_a` 路由错配伪影 |
| PA21 `bank_BIXPCGW9455898160` docstring | **确认注释级**：陈述 `> -0.00569` 与 HOL `-- #0.00569` 一致（零发现）；docstring 括注「双重负号 = 0.00569」仍错（`--` 是一元负号），维持注释勘误 SF 候选 |

## 复算命令

```
python3 fidelity_check_v2.py --selftest          # rc=0
python3 fidelity_check_v2.py                     # 重生成 TSV+MD（~35s）
```
