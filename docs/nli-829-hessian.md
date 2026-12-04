# 8293089898：数学、算法与 Lean 实现总览

> **LIVE 技术专题（2026-12-04）**。本文是 829 的数学理解、算法路线、实现结构、
> 实验证据与剩余缺口的集中入口。实时债务计数、在飞状态和排产仍以
> [`priority-queue.md`](priority-queue.md) 为唯一账本；本文数字均为注明日期的实验快照，
> 不是实时指标。族级导航见 [`nli-campaign.md`](nli-campaign.md)。

## 0. 当前结论

829 的研究对象不是一条尚未解决的数学猜想：HOL Flyspeck 已经证明了它。
我们的目标是用**更短、更快、可由 Lean 内核复核的证书**重新证明同一陈述。

截至本专题日期：

- **数学结构**：829 是一个四面体六边长上的析取不等式，左支为 Cayley–Menger
  代数量，右支为含三个二面角的截断 `taum` 下界。
- **数值搜索**：M4b 结构化稀疏 Hessian 已使全部 **333/333** 个 prep 子盒闭合，
  零错误、零预算耗尽；研究引擎全量扫描约 **1.52 CPU·h**（2026-12-03，
  `829-sparse-hessian-w1`）。
- **Lean soundness**：M4b 全闭式检查器和一张真实 `f2` 闭叶已端到端证明，
  关键定理只有标准三公理，零 `sorryAx`、零新增公理、零 `native_decide`。
- **当前最佳实测**：Dyadic 后端真实叶 **29.89 s / 8.59 GB**（2026-12-04，
  编排者独立复验）。相对最初 95.64 s 约 3.20×，但仍不是量产成本。
- **尚未完成**：全量 Lean 证书车队、`f2F < 0` 到 `taum > -0.026` 的根桥、
  `lpIneqStatement_099` 装配。829 的债务状态不因此改变，实时口径见 pq。
- **代码收拢**：生产链为 `lean/Kepler/Text/TaylorSecond/Hess829/` 下 34 个模块，
  加统一入口 `lean/Kepler/Text/TaylorSecond/Hess829.lean`。历史对照臂和
  未完成的 proof-replay 生成物不进入生产链，仍保留在车道快照。

## 1. 数学命题与几何意义

原命题在 `reference/flyspeck/text_formalization/nonlinear/ineq.hl:2422-2439`，
Lean 陈述在 `lean/Kepler/Assembly/LpIneqProps.lean:1161-1170`。

六条边长满足：

- \(y_1,y_2,y_3,y_4,y_6\in[2,2h_0]=[2,2.52]\)；
- \(y_5\in[3.01,3.9]\)，即专门处理含较长边的构型。

令 \(X_i=y_i^2\)，\(\Delta\) 为 Cayley–Menger 型多项式，
\(\Delta_4=\partial\Delta/\partial X_4\)。829 断言：

\[
\boxed{
4X_1\Delta<0.833\,\Delta_4^2
\quad\lor\quad
\taum(y_1,\ldots,y_6)>-0.026
}
\]

在实现中记：

- `f1 = 4X1Δ − 0.833·Δ4²`，左支为 `f1 < 0`；
- `f2 = −0.026 − taum`，右支等价于 `f2 < 0`。

`taum` 不是体积或堆积密度，而是按边长修正的局部角度分数。
若三个二面角为 \(\alpha_1,\alpha_2,\alpha_3\)，可写为

\[
\taum
=(1+c_1)(\alpha_1+\alpha_2+\alpha_3-\pi)
-c_1\sum_i\ell(y_i)\alpha_i
=\sum_i\rho(y_i)\alpha_i-(1+c_1)\pi .
\]

其中 \(\alpha_1+\alpha_2+\alpha_3-\pi\) 是球面角盈余，
\(\rho(y_i)>0\) 是边长相关权重。定义见
`lean/Kepler/Text/SphereKit.lean:98-115,162-178`。

### 1.1 两支的逻辑关系

左支不是“四面体退化”的同义词。真正有用的是其失败提供的约束。
在 \(\Delta_4>0\) 的正常分支上：

\[
f_1\ge0
\Longrightarrow
\Delta\ge\frac{0.833\,\Delta_4^2}{4X_1}>0
\Longrightarrow
\alpha_1\ge\arctan\sqrt{0.833}
\approx0.7397811\ \mathrm{rad}
\approx42.38^\circ .
\]

因此，当 `f1` 在一个盒内尚未定号时，不应直接丢掉 `f1 ≥ 0`，而应把它转成
右支可用的 \(\Delta\) 与二面角下界。这是假设感知 B&B 的数学依据。

### 1.2 在开普勒证明中的作用

829 属于 `lp_ineqs` 和四边形局部构型的非线性辅助约束。
它把不可能的六边长组合排除在后续线性规划可行域之外，是局部到全局证明中的
一块筛网，而不是开普勒猜想本身。

## 2. HOL 原版对象与成本

原版锚点：

- `reference/flyspeck/text_formalization/nonlinear/prep.hl:5339-5363`；
- `reference/flyspeck/text_formalization/nonlinear/break_case_log.hl:29803-30246`。

输入是 **333 个终端子盒 = 222 facet + 111 leaf**。两批原始 stdout 重新机器解析：

| 批次 | pass | CPU |
|---|---:|---:|
| output | 2,780,536 | 457.215 h |
| urban | 2,787,684 | 598.305 h |

HOL 的搜索单位是 Taylor/区间证书 pass 箱。Lean 侧叶数、HOL pass 数和最终
内核证明对象不是同一单位，比较时必须分列，不能拿“叶数少”直接推出“证明更快”。

索引勘误：早期 recon 所称 HOL 最慢 `sub278` 对应 `subboxes_829.json` 的
**idx 2**，不是 idx 278；后续实验同时区分了这两个箱子，不混用名字和数组下标。

### 2.1 333 箱怎么来的，能否减少？

`break_case_log` 中的 `Iarg` 树从六维根盒
\(x_1,x_2,x_3,x_4,x_6\in[4,6.3504]\)、\(x_5\in[3.01^2,3.9^2]\) 出发：

- `Iarg_bisect` 在一个坐标中点二分，产生两个子盒；
- `Iarg_facet` 按给定比例切出一个已验证的侧面盒，并在剩余盒上继续；
- 解析器复算得到 **110 次 bisect + 222 次 facet**，故终端盒数
  \(1+110+222=333\)，最大深度 16；其中 222 个 facet 终端、111 个 leaf 终端。

因此 333 是 HOL 原版预处理策略的产物，不是 829 的数学常数，也不是 M4 必须
沿用的最优切分。只要新切分仍精确覆盖根盒，改变预处理不改变 829 的陈述或信任面。
但**不能只删箱或直接合并**：每个更粗的新盒必须重新通过 M4 检查。

更要区分两个数量：333 是预处理起始盒数，224,317 是 M4 在这些盒上继续 B&B
后的总叶数。若目标是降低 Lean 证书成本，后者以及每叶内核成本更重要。
可检验的压缩方法包括：截断预处理树从不同深度启动 M4、自根盒完全取消预处理、
以及对已完成的兄弟盒尝试父盒闭合后自底向上合并。`829-coarse-prep-w1` 已于 2026-12-04 发车验证这些方案，
实验完成前不能声称 333 或 224,317 已可安全减少。

## 3. 数值算法路线

### 3.1 M2a：紧 atan 有效，但不是主墙

M2a 用 π/4 与倒数归约、交错级数和闭式二阶界替换原 atan 通道：
四个固定硬箱合计减叶 **11.7%**，单叶成本基本持平，atan 值宽度不超过
约 \(2.2\times10^{-11}\)（2026-12-03，`829-dih-envelope-w1`）。

更重要的诊断是：深度前沿包络宽度的 **72–79% 来自二阶项**。
继续提高 atan 值精度不会解决主墙，必须处理结构化 Hessian。

### 3.2 假设感知与三件套

假设感知把 `f1 ≥ 0` 转成定量 \(\Delta\) 下界和 `dih1` 阈值，四个硬箱合计
减叶 **27.6%**，增益全部来自约束收紧而非 guard 解除
（`829-disj-constraint-w1`）。

统一 R0 的 8 配置 ablation 表明：

- aware、M2a、polysafe 零抵消；
- aware×M2a 的增益有 0–9.2% 重叠，百分比不能直接相加；
- polysafe 与另外两项近似正交；
- 三件套四箱合计 **21,882 → 13,508 叶，−38.3%**
  （`829-aware-m2a-polysafe-w1`）。

这些结果验证逻辑组合，但**不能与 M4 的降幅继续相加**。合理的后续组合是
M4 + aware，目前没有其实测结果。

### 3.3 切分和表示层负结果

- 朴素梯度/误差贡献选轴会在 `f2` 上严重退化；M4 的 gaware 选轴四箱合计也
  净变差约 1.1%。widest 仍是强默认。
- 浅层 Bernstein 只适合粗层闭大区，证书过大，不宜替代逐叶 Taylor 证书。
- min-range 一阶/二阶 affine + 共享噪声符号在五箱全面更差，合计至少 3.2×
  叶数，不纳入 829（`829-affine-jet-w1`）。
- HOL 忠实多目标 corner-collapse 在测试盒零触发，是通用 sound 资产，但不是
  829 减叶杠杆（`mvt-collapse-checker-w1`）。

## 4. M4 结构化稀疏 Hessian

M4 的核心不是更细数值逼近，而是重新组织导数恒等式，消除通用 jet 乘积膨胀：

1. \(A=\mathrm{ups}\cdot\mathrm{ups}\) 因子化；
2. 远槽导数 \(E\) 项坍缩；
3. 基底槽 \(Q\) 项坍缩；
4. Euler 齐次归约消去大轴槽表达式；
5. 21 个 Hessian 元改用小尺度原子求值。

四个试点箱中，同箱二阶项较 M2a 缩小 **6.5–37×**，同树叶数合计
**19,401 → 1,431，−92.6%**。M4b 全闭式单次 `f2` 包络约 3.9–5.0 ms，
而原 kit 为 37–45 ms（研究引擎，2026-12-03）。

展开多项式单项式 IA 和通用 N-形式均不作主路线：前者相消爆炸，后者在近-近块
比 kit 更松。ups 未认证时，当前 Lean 检查器选择**拒绝闭叶**，未实现 N-form
回落；这是不完备性限制，不影响已闭叶的 soundness。

### 4.1 全 333 箱扫描

`829-sparse-hessian-w1` 的全量 M4b/widest 扫描结果（2026-12-03）：

| 指标 | 结果 |
|---|---:|
| 状态 | **333/333 DONE，0 ERROR，0 BUDGET_EXHAUSTED** |
| 总叶数 | 224,317 |
| evals / guards | 448,301 / 30,878 |
| 闭叶构成 | f1 39% / f2 61% |
| 研究引擎总 CPU | **5,477.8 s ≈ 1.52 h** |
| 单箱 median / p95 / max | 16.8 / 29.4 / 38.3 s |

验证包括：333 箱根盒有理体积恰好为 1、333/333 闭叶体积守恒、29 箱确定性
零差异、8 个新箱的 3,753 个闭箱 50-dps 零违例、缩 Hessian 负控 126/126 检出。

旧 packed 标尺给出的 119.6–186.9 CPU·h 只是投影，后来被真实 Lean 单叶成本
证明不能直接沿用。**数值搜索本身已不是瓶颈，内核证书成本才是。**

## 5. Lean soundness 与真实叶

### 5.1 M4b 检查器

初版 21 个模块建立：

- 多项式与导数：`Poly/Tables/Identities/HExpr`；
- 一阶、二阶 dih：`Dih/GForms/GAxis/Hess2/Hess2Slot/Hess2Axis`；
- `f2F` 与 `f2` 组装：`F2`；
- QR/QI 区间、Taylor-1、atan、sqrt：`Ival/PolyEnc/DihVal/HEval`；
- 梯度、Hessian、值通道与检查器：`AsmG/AsmH/VChan/Checker`；
- 真实叶和负控：`Leaf0/NegCtl`。

关键定理：

```lean
checkLeaf_sound : … → ∀ x ∈ bx.set, f2F x < 0
leaf0_sound     : ∀ x ∈ leafBox.set, f2F x < 0
```

初版真实叶由 `decide +kernel` 闭合，编排者独立重编 84.17 s，
15 条关键 `#print axioms` 全为标准三公理（2026-12-03，
`829-hessian-lean-w1`）。

### 5.2 当前最佳等价链

生产实现保持同一 `f2F`、盒、树、atan 和 guard，最终有：

```text
checkLeafF = checkLeafS = checkLeafA = checkLeafH = checkLeaf
```

均为定理级或无条件字面等式；Dyadic 版本返回证书逐字相同，**ub 漂移为 0**。
最终真实叶定理为：

```lean
leaf0F_sound : ∀ x ∈ leafBox.set, f2F x < 0
```

统一入口：

```lean
import Kepler.Text.TaylorSecond.Hess829.Leaf0F
```

也提供 `lean/Kepler/Text/TaylorSecond/Hess829.lean` 作为生产导入面。

## 6. 内核降本实验

以下均为真实 sub0、f2 叶 0 的实测。不同日期的绝对 wall 受机器负载影响，
加速比只取同窗口或交错对照；不要把不同窗口的绝对值混成单次实验。

| 阶段 | 编排者独立 wall | 峰值 RSS | 同窗口结论 |
|---|---:|---:|---|
| 原始检查器 | 95.64 s | 17.14 GB | 基线 |
| 共享原子环境 DAG | 62.44 s | 12.53 GB | 1.53× |
| + 多项式专用化 | 45.15 s | 10.08 GB | 累计 2.12× |
| Phase 2 同窗口复测 | 39.72 s | 10.08 GB | Dyadic 对照 |
| Dyadic 生尾数后端 | **29.89 s** | **8.59 GB** | **1.33×；最初累计约 3.20×** |

### 6.1 已理解的成本机理

- Lean 4.32.2 内核 whnf 缓存已对相同闭子项去重；操作普查显示文本朴素约
  197 万区间 op，实际 distinct 计算约 4.5 万，缓存已消约 43× 重复。
- 显式原子环境仍有收益，因为缓存命中也需要遍历大型子项并做 hash/比较。
- `qmulS` 符号快捷乘法与 `pevT1S` 按实际次数选择 Taylor 燃料有效。
- Dyadic 只有走**生尾数直写**才有效：`Nat.log2` 守卫是 4.8× 负优化，
  结构包装也只有 0.91×。
- 当前主要成本单位是 **whnf/elaboration 归约步数**，不是 GMP 大整数运算。
  Lean 的闭合 `Nat` 本身已有高效任意精度实现。

### 6.2 96-bit：证书缩小，但不提速

96/128/256-bit 在 sub0 的 124 张 `f2` 叶上全部 124/124 闭合；
96-bit bracket 数据减少 62%，最大 ub 漂移约 \(1.529\times10^{-26}\)。
但相对原基线 wall 基本持平，RSS 不降。结论是：可保留为证书压缩选项，
不是主降本路线（`829-hessian-precision-w1`）。

### 6.3 Proof replay：架构可行，当前粒度不提速

`Replay.lean` 证明 QR 交叉积整数证书、区间成员和 Taylor 胶均可用，
emitter 不受信任，终端是语义 enclosure，不必重新执行 Bool checker。

但独立复验 `FullH2` 为 **24.48 s / 7.51 GB**，4,258 张证书、2.77 MB，
user+sys 约 92.4 s。相对 Phase 2 的 h2 份额仅 wall 平价，CPU 更高；
瓶颈转为 elaboration/解析。整叶 guard/dih/g2/v 和总装未完成，因此没有
触发 124 叶复核，也没有形成 829 根证明（`829-proof-replay-w1`）。

NormNum/IsRat 在 256-bit 微基准约 4.2 s/节点，主要受 `Rat` gcd 归一化影响，
不采用。当前不继续按该粒度扩张整叶生成物。

## 7. 生产代码地图

`lean/Kepler/Text/TaylorSecond/Hess829/` 共 34 个模块，按职责收拢：

| 层 | 文件 |
|---|---|
| 数学与多项式 | `Poly`, `Tables`, `Identities`, `HExpr`, `Dih`, `GForms`, `GAxis`, `Hess2`, `Hess2Slot`, `Hess2Axis`, `F2` |
| 区间与检查器 | `Ival`, `PolyEnc`, `DihVal`, `HEval`, `AsmG`, `AsmH`, `VChan`, `Checker` |
| DAG 与等价证明 | `Hoist`, `DagA`, `PevS` |
| Dyadic 后端 | `Dyad`, `DAdapt`, `PevF`, `CheckF` |
| 真实叶与负控 | `Leaf0`, `Leaf0A`, `Leaf0S`, `Leaf0F`, `NegCtl`, `NegCtlA`, `NegCtlS`, `NegCtlF` |

`Hoist.lean` 虽不是最终最快路线，但 `DagA` 的等价证明依赖它，故保留。
`Leaf0H/NegCtlH` 没有消费者，已剔除。

以下内容只在车道快照，不进入生产链：

- `Leaf0H/NegCtlH` 历史对照叶；
- proof-replay 的 `Replay.lean` 及 `Slice/FullH2/Emit` 生成物；
- 数值研究脚本、探针和大批量日志；
- min-range affine、朴素梯度选轴等已判负实现。

## 8. 信任与验证边界

当前证据分三层，不能互相替代：

1. **研究级数值证据**：float + nextafter、50-dps 抽查、精确有理镜像、
   确定性、体积守恒和扰动负控；用于选算法和估计成本。
2. **真实 Lean 叶证明**：`leaf0_sound` / `leaf0F_sound`、`checkLeaf_sound` /
   `checkLeafF_sound` 及负控，标准三公理、零 `sorryAx`。
3. **829 根定理**：尚未装配。真实叶证明不等于
   `nliLp_8293089898` 已关闭，更不等于 `Kepler.the_kepler_conjecture_e2e`
   的 `sorryAx` 已减少。

Dyadic 独立复验（2026-12-04）包括：两张真实叶 RC=0、29 条关键公理输出
（27 条标准三，内舍/错指数负控仅 `[propext]`）、独立镜像 124/124、
六个负控、36 文件 patch apply-check。当前生产收拢为其中 34 个必需模块。
本次主仓收拢后，34/34 模块已按依赖序岛编 RC=0，统一入口另行编译通过，
编排者再次亲跑上述 29 条公理探针，输出逐条一致。

## 9. 剩余缺口与下一步

按依赖顺序，而非按“看起来容易”排序：

1. **根桥**：证明 `f2F = -0.026 - taum`，处理 `dihXf/atn2`、`rho/ly` 和
   `solY 2⁶ = sol0r`，再接 `lpIneqStatement_099` 的右支。
2. **生产发射器**：为全量叶生成 Correct/Covers 数据、sqrt bracket 和最终检查
   输入；目前 Correct/Covers 只有真实叶 decide 供给。
3. **成本分层定标**：当前 29.89 s 是一张 `f2` 叶，全量叶中 39% 是 `f1` 叶，
   不能把 224,317 全部按同一单价外推；需分别测 `f1/f2` 和代表性深度。
4. **进一步 kernel 降本**：Dyadic 尚未覆盖 `t1radG/s1Of/s2Of` 与少量 c1/π/atan
   回落；可评父盒 Hessian 引用、数据驱动反射和证书瘦身。proof-replay 当前
   粒度不作为提速路线继续扩张。
5. **可选组合**：M4 + aware、逐节点精度、父级二阶界引用均未实测，不能预先
   把收益相乘。
6. **量产闸**：只有在根桥、代表叶成本和发射器均实测后，才决定是否做全
   333 箱 Lean 证书。当前最佳单叶仍未达到直接量产条件。

## 10. 复现与证据索引

主仓生产入口：

```lean
import Kepler.Text.TaylorSecond.Hess829
```

单文件岛编示例（guard 满足时）：

```bash
cd lean
lake env lean \
  -o .lake/build/lib/lean/Kepler/Text/TaylorSecond/Hess829/Leaf0F.olean \
  Kepler/Text/TaylorSecond/Hess829/Leaf0F.lean
```

主要快照（均位于 `~/c17_backup/lane_snapshots/`）：

- `829-disj-constraint-w1`：假设感知与析取约束；
- `829-dih-envelope-w1`：M2a 与二阶主墙诊断；
- `829-poly-split-w1`：polysafe/Bernstein 与切分负结果；
- `829-affine-jet-w1`：min-range affine 负结果；
- `829-aware-m2a-polysafe-w1`：统一 ablation；
- `829-sparse-hessian-w1`：M4 推导、全 333 扫描、Lean 规格；
- `829-hessian-lean-w1`：初版 M4b Lean 与真实叶；
- `829-hessian-dag-w1`：DAG 与多项式专用化；
- `829-hessian-precision-w1`：96/128/256-bit A/B；
- `829-dyadic-backend-w1`：当前最佳 Dyadic 实现；
- `829-proof-replay-w1`：证明重放引理层、h2 实测与负结果。

外部方法参考：

- [Solovyev–Hales：Taylor Interval Approximations](https://arxiv.org/html/1301.1702)
- [lean-smt：proof replay 与 verified checker 的取舍](https://arxiv.org/html/2505.15796v1)
- [Mathlib NormNum Core](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/NormNum/Core.html)
- [Lean 自然数的高效内核表示](https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers.html)
- [Coq Interval](https://coqinterval.gitlabpages.inria.fr/)
- [LeanCert 与 Dyadic 后端](https://github.com/alerad/leancert)
