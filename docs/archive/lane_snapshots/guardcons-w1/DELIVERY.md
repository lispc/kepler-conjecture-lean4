# DELIVERY — guardcons-w1

> TSKAJXY 族 B（1,400 叶）`iteHullTM2` guard 跳变：分支一致性判定 + 规则原型量化。
> 基线 `faba29b1`（= `06285994` + pq docs）；工作区 `/tmp/guardcons-w1`；
> 快照 `~/c17_backup/lane_snapshots/guardcons-w1/`。
> 本单是研究/判定车道：**Phase 0 零 Lean**；Phase 1 未触发（判定一致）。

## 0. 给编排者的一句话

**分支一致性 = YES，且是精确恒等式**：六个触发 ite 的树逐 token 是 HOL `atn2`，
`N>0`（族 B 全部盒上由嵌套守卫严格定号保证）时整棵树 collapse 到
`π/2 − atan(S/N)`。`jumpBound` 在族 B 是 100% 区间松弛；整式真最小值 **+0.0312…+0.0334**，
证书 `loBound` 为 −0.029…−0.112。**不需要 guard 超平面切分**；需要的是
`iteHullTM2` 的一个规则臂（或 emitter 的 atn2 collapse）——四条原型已全 1,400 叶量化。

## 1. 工单问题逐条回答

| 工单问题 | 回答 |
|---|---|
| 分支一致性是否成立？ | **YES（精确）**。两支是同一函数；见 `CONSISTENCY.md` §0/§3/§4。 |
| 数值 | 729 节点 × 4 内部点：`max|t−e| = 1.6e−61`；75 个零集点：`t=e=π/4`，`|t−e| ≤ 7.8e−62`。 |
| 反例点？ | **无**（>1e−40 的行 0；75/75 零集点 t=e）。 |
| 引理陈述？ | Lemma 1 = 本仓 `A2QITNPEAGlue.iteTree_eq_atn2`（可复用）；Lemma 2 = 新 collapse，~12 行；`Real.arctan_inv_of_pos` 已在 import 链内。见 `CONSISTENCY.md` §4。 |
| 规则原型效果？ | 全 1,400 叶：E 1386/1400、**meet_e/PE/P 均 1400/1400**；PE 最小余量 +0.0064、P +0.0031、E −0.00067。见 §3。 |
| Phase 1 切分数值？ | **不触发**（`SPLIT_PROBE.md`）：guard 区间宽 12.2–16.2、零集只在部分盒内真实穿过（另有盒 `gmin>0`）；切"假零集"零收益。 |
| 下一步建议？ | 规则原型 P/E/PE 全量已量化（`CONSISTENCY.md` §5）；推荐 E（最便宜）+ P/PE 兜底，成本 ≈ 1,400 叶 × 25.5 s ≈ 9.9 CPU·h（不含 PASS 叶重编）。 |

## 2. 关键数据

- 重统计（全 1,500 NEG 叶）：`ite_hull = 0/3/6` → **100 / 385 / 1,015** ⇒ 族 B = **1,400**
  （与 CALIB2 的 100 + 1,400 逐数一致）。
- 六个触发全局 ite 索引 `0/9/18/27/37/49`，签名统一 **223/223/611**；
  `guard = |E| − S (S=sqrt P)`、`then = atan((−E)/S)`、`else = atn2 嵌套`、最内层 `4·atan1`。
- gate：**7,245/7,245** ite-hull 节点（全 1,400 叶）的嵌套守卫严格定号（`E<0` ⇒ `N>0`）。
- 全族 B（1,400 叶）规则扫描：见 §3。
- 真实最小值：4471 `+0.0332`、4495 `+0.0334`、5091 `+0.0316`、5348 `+0.0312`。

## 3. 规则原型（复刻内，非 Lean；全 1,400 叶）

（`logs/familyB_all.tsv`，全 **1,400** 叶；列 base / E(else) / meet_e / PE / P(point)，
point rung 8192。base 与 `b/scan_full.tsv` 逐叶一致，fidelity 失配 0。）

| 规则 | PASS | 最小余量 | 中位 | 最大 |
|---|---|---|---|---|
| base（现状） | **0/1400** | −0.1120 | −0.0874 | −0.0291 |
| E（返回嵌套臂模型） | **1386/1400** | −0.00067 | +0.0118 | +0.0184 |
| meet_e（fB 交 + 嵌套臂 dfB/err） | **1400/1400** | +0.00354 | +0.01218 | +0.01839 |
| **PE（点锚定 fB + 嵌套臂 dfB/err）** | **1400/1400** | **+0.00640** | +0.01210 | +0.01824 |
| **P（纯点锚定，无数学引理）** | **1400/1400** | +0.00306 | +0.00728 | +0.01515 |

- E 的成本比现状**低**（straddle 时省 then 支求值）；残余 14 叶缺口 ≤6.7e−4。
- P 无条件 sound（不需要分支恒等），只要 point 求值证书；余量 min +0.0031。
- PE 余量最大（min +0.0064）；point 求值的 rung 需 ≥4096（native 128 不够），
  8192 舒适（`CONSISTENCY.md` §5.2）。rung 的真实成本来源是 `halfPiI`（|arg|>1 的
  π/2 包络），不是参数 Taylor 和；可用 pi4D 的 π/2 + 按 |arg| 自适应 rung 降本。

## 4. 交付物

```
CONSISTENCY.md   判定 + 全部数值 + 引理陈述/证明思路 + 规则原型 + 成本
SPLIT_PROBE.md   Phase 1 未触发说明（含"为何切分无收益"的天敌数据）
DELIVERY.md      本文件
Evidence.md      原始数据、复现命令、日志摘要
STATUS.md        阶段状态与纪律核对
b/               工单输入（tm.py/parse_expr.py/scan_full.tsv/full.cert.json/…）
scripts/         全部分析脚本（count_ites/identity_scan/zero_multi/gate_scan/
                 variants/scan_full_familyB/true_min/…）
logs/            全部原始日志与 TSV
```

## 5. 纪律

- 未 commit / 未 push；主仓 tracked 文件零改动；worktree `/tmp/guardcons-w1` 仅作 AST/只读用。
- 未跑 `lake build` / `auto_gate` / 地图仪器 / root 探针；未改 certtm / D 层 / BBTree。
- 内核检查 **0 次**（≤20 额度未用）；新增 `axiom`/`sorry`/`admit`/`native_decide` = **0**。
- 未起 Lean 编译，全局单 lean 锁不涉及。

## 6. 下一步（编排者决策项）

1. **bounded hold release 评估**：Rule E 需要动 `evalTMHullD2` 的 ite-straddle 臂
   （certtm，D 层）。改动最小、证明 ~30 行（Lemma 1 抄 A2 + Lemma 2 + plumbing）。
2. 若要"零数学引理"方案：Rule P（证书格式新增 point-eval sqrt mantissas +
   point 求值 rung ≥4096）。**全 1,400/1,400 通过，余量 ≥0.0031**（rung 8192）。
3. 落地批次建议：只重跑 **1,400 族 B 叶**；5,012 PASS 叶是否重编取决于
   checker 定义是否变更（若变，+≈35 CPU·h）。
4. 不建议：guard 超平面切分（Phase 1）、改 585 信任基座、动 D 层其他 hold 项。
