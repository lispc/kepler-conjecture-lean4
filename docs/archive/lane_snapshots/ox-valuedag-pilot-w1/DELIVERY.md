# DELIVERY — `ox-valuedag-pilot-w1`

> Ox 107 新路线（值 DAG + Hessian/单调归约，不用 432）的单债 pilot：
> `nliOx3q1h_n1_i30`（`lean/Kepler/Nli/Assembly/Nli.lean:2453`，陈述逐字节未改）。
> 车道 `ox-valuedag-pilot-w1`，2026-12-03。工作目录 `/tmp/ox-valuedag-pilot-w1`。
> 主仓 **tracked 零改动**（只临时落 5 个新文件，交付时删除；见 §7）。
> 编译：Lean 4.32.2，池 `.lake`，单文件岛编译 + 3 槽信号量 + 护栏（lean ≤3 / RSS ≤24 GB / pressure <2）。

## §0 判词

**两端都拿到了实测判据，但端到端未闭；STOP 在「值 DAG 的盒级包络」这一层，不是数学。**

1. **4 个角点点值证书全部真证**（4 个文件、`checkNLI6 = true`、
   `0 < sRoot.f 角点`，`#print axioms` = `[propext]` / 标准三，无 `sorryAx`）。
   **口径**：`sRoot.f` 是**带 π/4 移位**的那个表达式；它 = 数学 `F` 只差
   §5.2 的 `Real.arctan_add` 恒等桥（9 处改写，未接线）——证书本身不 vacuous
   （点盒 slack = 根值下界 `4.1757e-4`），但「= `F`」这一句要靠那座桥。
2. **对齐 kit 已落库**：`T11Pilot.AlignKit` 的 `sRoot_f_eq_shape` / `leaf_ff_pos`
   已覆盖 Ox 的 tag 集（0–7/10/11）。**recon 说的「0 条对齐模板」需勘误**：
   缺的是 (a) 451 节点 `PShape6` 实例 + `f0..f451` 链，(b) 链 → 数学表达式的
   `Fcert_eq_target` 型桥——不是机器不存在。
3. **atan 表示层墙命中且给出最小修复件**：本盒 9 个 `dihY` 的 atan 自变量在
   `[-1.055,-0.306]`，`c01` 角点 `t = -0.98656`，landed 19/17 阶 Taylor 包络宽
   `≈4e-2`（是 4.18e-4 裕度的 137×）⇒ **点证书在原表示下必失败**。用
   **精确恒等式 `atan t = -π/4 + atan((t+1)/(1-t))`**（`t<1`，`Real.arctan_add` 一步）
   做**数据层**（非库层）π/4 移位后，角点值区间收窄到 `1.5e-7`，4/4 角点通过。
4. **Δ 的均值型包络墙**：盒上 `dVB(Δ) = [-12.75, 597.5]`（真值 `[10.0, 488.9]`），
   `sqrt` guard 需正下界 ⇒ **全盒值 DAG 连构造都不成**（`sqrt`/`inv` guard 亦挂）；
   Euler 重排无效（更差）；四宽轴 `k` 等分下值 slack `-4.30 (k=4)`、`-0.083 (k=8)`、
   `-0.0183 (k=16)` ⇒ 正 slack 需 `k≳50`（≈10⁷ 叶）。**值槽不可能来自盒覆盖**。
5. **10 槽归约有一处必须修正**：`∂²F/∂y4² > 0`（凸）且 `∂F/∂y4` 变号，
   「y4 端点最小」不能由凸性推出；正确形式
   `min φ ≥ min(φ a, φ b) − M(b−a)²/8`，`M = 0.3298`、`b−a = 0.0327` ⇒ 亏 `≤ 4.41e-5`，
   四角仍留 `≥ 3.73e-4 > 0`。
6. **6 个符号槽（4 单调 + 2 曲率）：值通道 GO、二阶通道 NO-GO —— 本轮最硬的负结果**：
   checker 要求根值 slack > 0，`F` 本身在任何可行覆盖上都不行；target `F + 10`
   （加常数不改梯度/Hessian 通道）在 **`k = 4`（256 盒）实测 256/256 全部通过、最差 slack
   `+7.13879`**（`k = 2`：15/16 guard 挂、最差 `-9773.59`）[`logs/12`]——**值通道没问题**。
   但**同一批证书的二阶通道爆掉** [`logs/14`]：
   `max H11.hi = +89.52`（要求 `< 0`）、`min H44.lo = -96.76`（要求 `> 0`）、
   `∂F/∂y4` 的盒级下界 `-23.43`（要求 ~`+0.1` 级正；真值 `H11 ∈ [-1.23,-0.85]`、
   `H44 ∈ [0.12,0.33]`、`∂F/∂y4 ∈ [-0.117,0.115]`）⇒ **依赖膨胀在二阶通道不可控**
   ——节点级诊断（`logs/15`）把放大器钉在 **`dMul` 的 `PB_a·PB_b` 交叉项**上
   （两个 mul 节点的中间 Hessian 通道达 `≈10⁴`；atan/sqrt 不是元凶），
   修法应是二阶的 centered/affine 规则。
   ⇒ **本表示（packed 区间 Taylor 模型）下 6 个符号槽不可证**；要救需要
   `k` 再提高约 75×（≈8×10⁹ 盒，且 `Δ` guard 已在 `k=4` 边缘）或换二阶包络机制，
   两者都超出本车道，属 UNRESOLVED（限「当前表示 / 当前预算」）。

## §1 值 DAG 实例（单盒 n1_i30，不用 432）

| 项 | 值 |
|---|---|
| 节点数 | **451**（tag 直方图 `{0:19, 1:6, 2:128, 3:136, 4:120, 5:18, 6:9, 7:2, 11:13}`；含 1 个哨兵节点；CSE 使 14 个 dih 里两个共享同一 atan 参数 AST） |
| `dihY` | 13 个 tag-11 wide atan 节点（14 个 dih 表达式，CSE 合并 1 对）；9 个经 π/4 移位（`|u| ≤ 0.54`），5 个原样（`|t| ≤ 0.54`） |
| `lmfun` 分支 | `f(y1/2)=0`, `f(y4/2)=0`, `f(y_i/2)=(h0−y_i/2)(50/13)`（i=2,3,5,6）——逐字取自陈述盒 |
| `mm1`/`mm2` | 由 `sol0`/`pi` 字面量重建（与 `PackingAuto2.lean:469/472` 的 `rfl` 定义同式） |
| Python 侧角点值区间 | `c00 [4.075404886e-3, 4.075432486e-3]`，`c01 [4.175666e-4, 4.177163e-4]`，`c10 [4.168264e-3, 4.168314e-3]`，`c11 [4.174546e-4, 4.177477e-4]` |
| 值 DAG 生成器 | `probe/emit_f.py`（AST）+ `probe/emit_tight.py`（π/4 移位）+ `probe/emit_gamma4.py`/`src/jet6_v2.py`（landed 精确有理镜像；复算 C0 cell 413 节点 / slack 0.31282974691753207 逐位一致） |

## §2 落地文件（5 个，全部新文件，纯新增）

| 文件 | 行 | 内容 | 编译 |
|---|---:|---|---|
| `lean/Kepler/Text/TaylorCert/OxValN1i30Corner0.lean` | 551 | 451 节点 cert + `c00Check` + `c00Pos` + `c00NegBoxInverted` | rc=0 |
| `...Corner1.lean` | 551 | 同上（c01 = 全局最小角点） | rc=0 |
| `...Corner2.lean` | 551 | 同上（c10） | rc=0 |
| `...Corner3.lean` | 551 | 同上（c11） | rc=0 |
| `OxValN1i30Neg.lean` | 1436 | 3 个语义负控（符号翻转 / 盒外推出 / 单调方向取反），全部 `checkNLI6 = false` | rc=0 |

每个角点文件的核心三行：
```lean
theorem c0xCheck : checkNLI6 preC c0xCert = true := by decide +kernel
theorem c0xPos : 0 < (sRoot c0xCert c0xCtx (sStepOf c0xCtx)).f c0xCtx.c :=
  leaf_pos_of c0xCert c0xCtx c0xCheck c0xCtx.c c0xCtx.hc
theorem c0xNegBoxInverted : checkNLI6 preC { c0xCert with lo := c0xBadLo } = false := by decide +kernel
```

### §2.1 对齐折叠的数据级验证（`probe/aligncheck.py`，`logs/11`）

按 `T11Pilot.AlignKit.sRoot_f_eq_shape` 需要的三件数据逐件核过：

| 需要 | 验证 | 结果 |
|---|---|---|
| `hshape : cert.nodes.map nodeShape = pshapes.map PShape6.src` | `pshapes` 由数据直接投影 | 构造即真 |
| `hpos : posOkS 0 pshapes` | 全 451 节点 bool 形 `posOkS` 逐项 | **True** |
| `hfoldF` 的头函数值 | 按 `fStepPS` 语义（tags 0–7/10/11 位置查找）在 c01 角点数值折一次 | **0.000417685774615811**，落在证书核验区间 `[4.175666e-4, 4.177163e-4]` 内，且与 50-dps AD 独立值 `4.17685774615811e-4` 15 位一致 |

即：**位置折叠加法链的语义是对的**，缺的只是把它写成 Lean（`hstp_k := rfl` ×451 + `FoldPS_step` 平衡树）
和链→数学表达式那一段桥。

### §2.2 编译过程与一次勘误

首轮 `run_all.sh` 里 Corner0/Corner1 直接 rc=0；**Corner2/Corner3 的负控 `NegBoxInverted`
首版用的是 `lo 0 = 2.53635`**——对 `y1` 取上端点的那两个角点这等于 `hi 0`，`dBoxOK` 仍通过，
`decide` 反证「= false」为假（`sorryAx` 污染）。改成统一 `lo 0 = 53/20 = 2.65 > hi 0`
后四个文件全部 rc=0（`logs/run_fixed.txt`）。这条同时是「点盒上 lo/hi 互换是恒等」的实证。

### §2.3 10 槽逐槽状态（n1_i30）

| 槽 | 命题 | 实测裕度（数值） | Lean 证书 |
|---|---|---|---|
| S1–S4 | `∂F/∂y2, ∂F/∂y3, ∂F/∂y5, ∂F/∂y6 > 0` | 盒内最小 `0.192759`（64 角点+中心采样；`logs/01`） **未实现（本表示不可证）**：`k=4` `F+10` 覆盖的值 slack 256/256 通过，但二阶通道 `∂F/∂y_i` 下界 `≈ -22`（真值 `+0.19…+0.37`）——见 §0.6 |
| S5 | `∂²F/∂y1² < 0` | `max H11 = -0.851868`（同上采样） | **未实现**：`max H11.hi = +89.52`（真值 `-1.23`），二阶通道爆掉（`logs/14`） |
| S6 | `∂²F/∂y4² > 0`（配 `M·L²/8` 修正） | `min H44 = +0.123674`；`M = 0.329763`，`L = 0.0327` ⇒ 亏 `≤ 4.41e-5` | **未实现**：`min H44.lo = -96.76`（真值 `+0.12`），同上 |
| S7–S10 | 4 角点值 | `4.0754257e-3 / 4.1768577e-4 / 4.1683034e-3 / 4.1768710e-4` | **已实现**：4 个文件 × 551 行，`rc=0`，标准三 |

## §3 `#print axioms` 原文

逐字在 `logs/OxValN1i30Corner{0,1,2,3}.out` / `logs/OxValN1i30Neg.out`；汇总在 `logs/13_axioms.txt`。
每类证书的原文形状（实测）：

```
'Kepler.Text.OxValN1i30.c00Check' depends on axioms: [propext]
'Kepler.Text.OxValN1i30.c00Pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OxValN1i30.c00NegBoxInverted' depends on axioms: [propext]
...
'Kepler.Text.OxValN1i30.n1NegSignRejected' depends on axioms: [propext]
```

`Check` 只带 `propext`（纯数据核验 + `decide`）；`Pos` 走 `leaf_pos_of`
（`sRoot`/`Fold`/`S1Encl` 链）故为标准三；**全部无 `sorryAx`、无 `native_decide`**。

## §4 负控（≥3，全部被拒）

| 负控 | 改动 | Python 值区间 | Lean |
|---|---|---|---|
| `n1NegSignRejected` | c01 角点目标取负 | `[-4.17716e-4, -4.17567e-4]` | `= false` |
| `n1NegPushedRejected` | 点推到盒外 `y4 = 2.70 > 2·hplus` | `[-4.8161e-3, -4.8138e-3]` | `= false` |
| `n1NegMonoRejected` | 四个 `0.098535` 系数取反（单调方向翻转） | `[-1.57614, -1.57614]` | `= false` |
| `c0xNegBoxInverted` | 第一坐标 `lo > hi`（`dBoxOK` 挂） | — | `= false` |

附注：**点盒上 `lo`/`hi` 互换是恒等**（本车道实测：`decide` 反证「= false」为假），
所以结构负控必须用真不对称（inverted box），这一条已记入坑。

## §5 缺口（精确，按可执行性排序）

1. **451 节点 `PShape6` + `f0..f451` 链 + `hfold` 组合**（对齐实例，机械生成约 1,400 行/证）：
   模板 `T11Pilot/AlignP<id>.lean`（`ps<k>` / `fK` / `hstp_<k> := rfl` / 平衡 `FoldPS_step` 树）。
2. **链 → 数学表达式桥**（`Fcert_eq_target` 类比）：逐字展开 `mm1/mm2`（由 `sol0`/`π`）、
   内联的 `lmfun` 三支、π/4 移位的 `Real.arctan_add`、9 个 `sqrt` 括号、
   `dihY/vol4f/gamma4fgcy` 展开 + 有理部分 `ring`。**这是 107 路线真正的“第一块砖”还缺的一半**。
3. **6 个符号槽**：`k ≥ 4` 覆盖（256 盒）+ target `F + 10`（实测 256/256 通过）；≈3.7 CPU·h/债 的 checker 时间 + 6 个取界引理。
4. **y4 槽的正确版式**：`≥ min(端点) − M L²/8`（数学上已在 §0.5 给出，未写成 Lean）。

## §6 与 107 全批的外推关系（只陈述，不排产）

- **角点证书可批量**：每债 4 个 451 节点 cert，单证 ≈50 s / 11 GB（本车道实测
  `compile` 段 08:57:20→08:58:12）⇒ 107 债 × 4 ≈ 6 CPU·h，**在带内**（HOL `ox3q1h`
  银行 46 record ≈6.2 CPU·h 同量级）。但需要每债自己的值 DAG 生成器（本车道已给单债样式）+ 对齐实例。
- **符号槽实测 GO、但要 256 盒**：见 §0.6（3.7 CPU·h/债 ⇒ 107 债 ≈400 CPU·h），
  是 HOL 全批的 ~64× ⇒ 按 §7.3 属 **OVER-BAND**，只能用户明批。
- **π/4 移位是通用件**：本盒 9/14 个 dih 命中 `|t| > 0.3`-级区；107 批若沿用同一
  几何区域，同类墙会复现——建议把它做成发射器的默认选项（数据层，无库改动）。
- **Δ 墙与 432 无关**：任何「值 DAG 覆盖宽盒」的路线都会撞上它；只有
  「角点 + 单调/曲率槽」能把值问题压到点上。

## §7 纪律核对

- 主仓 tracked 零改动；5 个新文件交付后删除（`git status --porcelain` 只剩
  车道前既有的 ` M docs/priority-queue.md`，与本车道无关）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；单文件岛编译 + `/tmp/lean_slot{1,2,3}.d` 信号量；
  护栏实测（`logs/*.guard`：lean ≤2 / RSS ≤11.9 GB / pressure 1）。
- 无 `axiom` / `sorry` / `admit` / `native_decide` 新增；未动 certtm / D 层 /
  `AtanN` / 任何既有定义（π/4 移位只在**数据**里，库一字不改）。
- 未设 agent 超时。
