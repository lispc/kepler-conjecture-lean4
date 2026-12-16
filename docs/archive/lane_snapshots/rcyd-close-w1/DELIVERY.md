# DELIVERY — rcyd-close-w1（PAUSE_COST + face 证书件；2026-12-01）

> **PAUSE_COST**（工单止损条款触发）。**`nliTskRIBCYXUsym` 仍 sorry，
> 锥口径 472→471 未达成**（Nli.lean 直挂 442 不变、全树 472 不变）。
> 主仓 tracked 零改动；patch.diff = **纯新增** 18 个文件（2D face 值证书链，
> 工单明批解冻范围），不改任何既有文件、不接线。
> 按工单原话：「若严格化后余量不存 ⇒ PAUSE_COST 如实报（限定当前方法），不硬凑」。

## 0. 一句话判词

侦察路线（等速对角压 + 和槽 + face 值证书）**严格化在 3–4 轮实测为负**
（活性对 pair/single 在 pinned slab 上全部变号，§2），而**一切可证的
盒级证书替换形状在当前 6 宽维盒上全是农场级战役**：全盒 6D 值证书
实测收敛于 **≈19,000 叶**、每叶 kernel decide 实测 **24 s**（12/12 真叶
kernel 通过）⇒ **V6 ≈ 127 CPU·h ≈ 5.3 天单 lean 波**——恰落在侦察
[EST] 60–450 CPU·h 带内、但超出单车道规模；S4 和槽与 V5 slab 值证书
同样实测千叶级自持前沿（§3）。本车道按 PAUSE_COST 收线，交付
**可落库的 2D face 值证书链**（工单解冻明批的唯一发射用途；
186 叶 / 0 failcap / 标准三）与全套续作基建。

## 1. 三槽各自治与证明形态（工单验收项）

| 槽 | 状态 | 证明形态 |
|---|---|---|
| **hface**（2D face 值证书 `0 < γ4·lmfun @ (y1,2,2,y4,2,2)`） | **CLOSED（本车道落库件）** | `rcysFace_hface`：186 叶 `checkPosTMHullC` 覆盖树（`RcysFaceTree.rcysFace_pos`）+ `tsk_atan1_eval`（rfl 桥）+ `tsk_eval`（表达式 = `gamma4fgcy·lmfun`）+ 盒 mem glue。`#print axioms` = **标准三**（车道亲跑；编排者复核 = tools/orchestrator_probe.lean） |
| **hsum**（方向和槽 `g2+g3+g5+g6 ≥ 0` 全盒） | **PAUSED（成本实测）** | 表达式 = `IysD2/3/5/6Expr` 的 `.add` 组合（零新发射表达式、`iys_eval_D2/3/5/6` 桥逐字复用）；覆盖战役实测自持前沿（M1：4,000 evals → 1,993 叶 / 15 pending）⇒ 千叶级 [EST ≥ 5k 叶 ≈ ≥ 33 CPU·h] |
| **press 引理**（等速对角压 ≤4 轮） | **BLOCKED（数学实况）** | 轮 1–2 可证（quad +0.179、triple +3.7e-3 全盒正），**轮 3–4 死**：pair 和全盒 −0.167..−0.098、single 在 1-pinned slab −0.088、active pair 在 2-pinned slab g2+g3 = −0.098（§2 表）。已探活替代：cross-pair 在 2-pinned slab 正（+0.037..+0.063）⇒ 存在「R1+R2+cross-R3 + 3-wide V3 值证书」的替代表示，但其 S3/S2 证书仍是宽盒千叶级，总成本与 V6 同量级 |

## 2. 严格化实测（probe_sums，60 dps kit，2026-12-01）

全盒 = [2.001, 2.46352] × [2, 2.46352]⁵（bank 盒外扩超集）：

| 事实 | 数字 |
|---|---|
| 单轴 g2/g3/g5/g6 全盒 min | **−8.842e-2**（四轴同值——V4 对称轨道） |
| pair 和全盒 min（6 条全负） | g2+g5 = **−1.666e-1**、g2+g3/g5+g6 = −9.777e-2、g2+g6/g3+g5 = −9.836e-2、g3+g6 = −1.666e-1 |
| triple 和全盒 min（4 条全正、薄） | **+3.7358e-3** |
| quad 和全盒 min | **+1.7936e-1** |
| {y6=2} slab：active 三元 g2+g3+g5 | +3.7358e-3（= 全盒 triple 最小，即 triple 极小点在此类 slab 上） |
| {y6=2} slab：active pair g2+g3 / g2+g5 / g3+g5 | **−9.777e-2 / −1.666e-1 / −9.836e-2（全死）**；带 pinned 的 pair 正（g2+g6 = +3.681e-2 等，不可用于压） |
| {y5=y6=2} slab：active pair g2+g3 | **−9.777e-2（死）**；cross pair g2+g5/g2+g6/g3+g5/g3+g6 = +6.31e-2/+3.68e-2/+3.68e-2/+6.31e-2（正） |
| {y3=y5=y6=2} slab：single g2 | **−8.842e-2（死）**；pair g2+g3 = +3.70e-2（正） |
| γ4 短轴置换对称 | V4 Klein 群 {id,(23)(56),(25)(36),(26)(35)} 不变（|Δ|≤4.3e-61）；单换位变换（~2.7e-3）——对称性不可用于 Lean 侧 WLOG（带 lmfun 权重项） |
| deltaY 全盒 min | +128.06 |
| 分支纯度（slab 300 点抽样 ×4） | 0 off-branch-1（与侦察 9⁶ = 0/531,441 一致） |
| 分支余量（最坏 instance，800 点） | ≈ **1.8e-2 > 0**（守卫面在盒外，细分收敛） |
| atan 节点参数最大模（800 点） | **0.6833**（远离 ±1 ⇒ 无 rung-128 包络墙） |
| face/角点值 | (2.001,2⁵) = **+8.2338e-5**（全局最小）；y1 远端 (2.46352,2⁵) = +9.7051e-5（第二薄区）；盒内随机 min +2.93e-2 |

## 3. 证书成本实测（replica = tm_leaf_lean（tsk-l23-reemit-w1 校准版）；kernel = 4.32 decide +kernel）

| 测量 | 结果 |
|---|---|
| **V6** 全盒 6D 值证书（零压路线） | 18,850 accepted / 18,871 internal（终止于 3,600 s，快照 163 MB）；深度直方 15–21 主体、max 22（前沿收敛中）⇒ **总计 ≈ 19k 叶** |
| **M1** S4 和槽（IysD2+D3+D5+D6 组合表达式，全盒） | 4,000 evals → 1,993 accepted / 15 pending，自持前沿 ⇒ 千叶级 [EST ≥ 5k] |
| **M2fix** V5 slab 值证书（{y6=2}，5 宽维） | 4,000 evals → 1,993 accepted / 15 pending，自持前沿 ⇒ 千叶级（与 M1 同型） |
| **face**（2D，修 pad 后） | **186 叶 / 371 evals / 30 s / 0 failcap** |
| 每叶 kernel decide | 12 叶真 6D 探针模块 **289 s 全模块**（≈24 s/叶 含 import）；**12/12 `decide +kernel` PASS**（发射链 kernel 级验证） |
| **face 波（终版，已跑完）** | 17 模块（16 叶批 + 树）**全 rc=0 / 0 FAIL**（每批 ~285 s；树 decide 5 s）；日志 logs/wave_face_main.log + logs/wave_face/ |
| **槽定理 axioms（亲跑）** | `Kepler.Text.rcysFace_hface` depends on axioms: **[propext, Classical.choice, Quot.sound]**（本车道编译日志 logs/rcysfaceslot.log 尾行；编排者复核位 = tools/orchestrator_probe.lean） |
| V6 波预算 | 19k × 24 s ≈ **127 CPU·h ≈ 5.3 天**（单 lean 串行）——在侦察 [EST] 60–450 CPU·h 带内，超出车道规模 ⇒ PAUSE |
| 机理注 | 失败单元的真值并不薄（内点真值 ~0.2、盒级薄区仅在两处贴角）：成本由 **TM 模型松散度（二阶 err ~0.1 @ 宽 0.06）× 6 宽维**驱动，非值余量驱动——换更紧证书表达式（因子化/rung 级重排）属 DEF-FIX 级资产决策，本车道不越权 |

## 4. 落库件（patch.diff = 纯新增 18 文件）

```
lean/Kepler/Interval/Cases/RcysFaceLeavesN00..N15.lean   (16 模块，186 叶)
lean/Kepler/Interval/Cases/RcysFaceTree.lean             (PosTree 覆盖树 + rcysFace_pos)
lean/Kepler/Nli/Banks/Tsk/RcysFaceSlot.lean              (rcysFace_hface 槽定理)
```

- 陈述面零变化；bank 未接线（`nliTskRIBCYXUsym` 保持 `:= sorry`，472 不变）；
- 零 sorry / 零 axiom / 零 native_decide 新增；每叶 `decide +kernel`；
- 桥链全部复用在库件：`tsk_eval`（PackIneqTskXLLIPLS）、`tsk_atan1_eval`
  （PackIneqTskXLLIPLSClose）、`checkPosTMHullC_sound`（CertTM）；
- face 盒 = y1∈[2.001⁻,2.46352⁺] × y4∈[2,2.46352⁺] × shorts [2, 2+2⁻⁴⁰]（L1 式 filler）；
  `rcysFace_hface` 陈述 = 侦察 press 路线的 hface 槽逐字（y1/y4 上界用 `2*hminus`）。

## 5. 续作选项（供编排者/用户裁决；全部基建已就绪）

| 选项 | 内容 | 成本 [实测锚] |
|---|---|---|
| **A. V6 全盒波**（推荐最短路径） | 发射 19k 叶 + 树 + closer + 接线；发射器/树/closer 生成器全部现成（`propose_rcys.py`/`emit_rcys.py` 需按 §6 清单重跑终版战役） | 127 CPU·h（5.3 天单 lean）+ ~100 MB 生成码入仓——**仓库规模决策**（现为最大在库证书 6,612 叶的 3×），需用户明批 |
| **B. 压+值混合**（R1+R2+cross-R3 + V3） | S4（≥5k）+ 4×S3（薄余量 3.7e-3，宽盒，未单独实测）+ cross-S2 + V3（3 宽维，[EST] 数百叶）| 总量与 A 同量级，件数更多，仅在 A 被否时再评估 |
| **C. 更紧证书表达式** | 因子化/rung 重排降 TM 松散度（叶数可降 5–50×） | DEF-FIX 级资产决策（rung-2048 先例同族），需明批 |
| **D. F2b 农场分片** | 19k 叶按模块天然分片并行 | 农场预算口径，编排者调度 |

## 6. 续作操作手册（一步重建）

1. 池：`pool_copy.sh`（快照内）→ /tmp/rcyd-close-w1/pool（16 min）。
2. 全盒战役：`python3 work/propose_rcys.py`（MAXDEPTH=48、ACCEPT=1e-9、
   60 s 快照；本车道快照含 18,850 叶半成品可直接续）→ `work/emit_rcys.py`
   → `wave_face.sh` 改模块清单（波分片：12 叶/模块 ≈ 5-6 min/模块）。
3. 接线三行：import + `Nli.lean:740` `:= Kepler.Text.<closer>` + closer 模块
   （模板已在本车道 `/tmp/rcyd-close-w1/lean/.../PackIneqRIBCYXUsym.lean` 草稿，
   指向 `RcysTree.rcs_pos`）。
4. 双闸：岛编译 + 编排者亲跑 `#print axioms nliTskRIBCYXUsym`。

## 7. 纪律核查

- ≤1 lean（本车道）；guard_wait 每次编译前；全程 `nice -n 19`；
- 禁 `lake build`/`auto_gate.sh`/地图仪器——未触碰；
- certtm/bb_arb 解冻边界：**仅 face 2D 值证书发射**（186 叶），TM3/Mono*/D 证书层未触碰；
- 主仓 tracked 零改动（patch 生成用 staging 双目录，未触碰工作树）；
- 工具链 Lean 4.32.2；池 = `.lake-432` 复制式克隆（`find -type l` = 0）；
- 永不超时：全程无 timeout 限制；两个后台件（face 波 + M2fix）为 checkpoint 可续跑；
- 探针全为纯 Python（mpmath 60 dps / Fraction 精确），nice 单进程，无 lean 并发。

## 8. pq 日志建议文案

> rcyd-close-w1 PAUSE_COST（2026-12-01）：侦察压路线严格化在轮 3–4 实测为负
> （active pair/single 在 pinned slab 全变号：pair −0.167..−0.098、single −0.088；
> quad +0.179、triple +3.7e-3 正），零压替代 = 全盒 6D 值证书实测 ≈19k 叶
> （24 s/叶 kernel 实测，12/12 真叶过）≈127 CPU·h——在侦察 [EST] 带内但为
> 农场级战役（现最大在库证书 6,612 叶的 3×），按工单止损条款 PAUSE；
> 落库件 = 工单明批解冻范围内的 2D face 值证书链（186 叶/0 failcap/标准三，
> 纯新增 18 文件，bank 未接线、472 不变）；续作 A–D 四选项与一步重建手册见
> 快照 DELIVERY §5–§6。
