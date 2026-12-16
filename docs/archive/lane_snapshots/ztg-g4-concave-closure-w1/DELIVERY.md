# DELIVERY — ztg-g4-concave-closure-w1

日期：2026-11-21 · 车道：`ztg-g4-concave-closure-w1` · 起点/读到的主仓 HEAD：
`f54dcaad133e583dad448dc1fd51e1decf9937d2`（收车时主仓已被其它 agent 前移到
`99a57c82`，本车道未写任何 tracked 文件；全程未 commit）· 工作区
`/tmp/ztg-g4-concave-closure-w1/` · 快照 `~/c17_backup/lane_snapshots/ztg-g4-concave-closure-w1/`

## Verdict: **UNRESOLVED（Phase 0(c) 无 sound 方法可过）/ SORRIED −0**

四债的 hstep/hG **一条也没有闭合**。没有 Assembly 改动、没有删除任何 `sorry`、
没有 `patch.diff` 里的真证定理、没有四个目标的 `#print axioms` 终验。以下结论全部
有机器证据（`Evidence.md`、`logs/`）。

按工单 Day-1 硬闸：0011 规范 cell 的 sound 有理包络 + Lean `ConcaveOn` 定理未通过，
故停手交回，未烧第 2–4 天；未重试 mono 路线，未启用通用 Bernstein 农场，未采样充证，
未改任何陈述。

## 1. 逐债表

| 债 | hG | hstep | 片顶点角点（216 点） | bank | Assembly | `#print axioms` |
|---|---|---|---|---|---|---|
| `1_1_0_0` | 未证 | 未证 | 数值 216/216 全 > target（min 0.0655350464），**未发射证书** | 条件件仅 `*_of_steps`（既有） | 未改（`:= sorry` 原样） | 无 |
| `0_1_1_0` | 未证 | 未证 | 同上（min 0.0655350464） | 同上 | 未改 | 无 |
| `0_1_0_1` | 未证 | 未证 | 同上（min 0.0655350464） | 同上 | 未改 | 无 |
| `0_0_1_1` | 未证 | 未证 | 数值 216/216 全 > target（min 0.0862670300），**未发射证书** | 同上 | 未改 | 无 |

`SORRIED` 不变（49 = Assembly 49 + Text 0），`AXIOM` 不变（585）。**不得**把本车道
的数值侦察、精确闭式、区间包络实验误记为任何减债或任何无条件定理。

## 2. Phase 0 三件套的实际结果

### (a) 精确 f'' 闭式 — **完成（数值验证，未 Lean 化）**

0011 第一坐标（y1）第一片 `[2.4635, 2.52]`（规范 cell）的 1-D 截面二阶导闭式，
逐项取自树内原子：

- `volY''_i = ((Δ_i − 4·x_i·x_{π(i)})·Δ − x_i·Δ_i²) / (12·(√Δ)³)`，
  `π=(1 4)(2 5)(3 6)`（`Gamma4Concave.volY_hasDerivAt2_y1..y6` 的 RHS）；
- 每个 `dihY(τ)` 的切片二阶导 `2·D_a + 4·x_k·D_aa`，`a` = y_k 在 τ 中的槽，
  `D_a` 取 `Gamma4Deriv3.g4dDihX1..6`，`D_aa` 取 `Gamma4DerivSecond.dihXf_hasDerivAt2_x{i}_x{i}`
  的 RAW 商形；
- 加权棱 `ℓ_e(y_e/2)·dihY_e` 在 `e=k` 时加 `4·λ_k·y_k·D_1`，`λ = −25/13`（左片）；
- `f'' = volY'' − A1c·Σ_{4 面}Σ_{3 棱}(2D_a+4x_kD_aa) + A2c·[Σ_{6 棱}ℓ_e(...) + 4λ_k y_k D_1]`，
  `A1c = 2mm1/π`、`A2c = 8mm2/π`。

验证：与 `gamma4fgcy` 的直接 50 dps 有限差分（独立实现，`probe/g4eval.py`）对比，
轴 y1/y5 两片共 24 个随机点最大误差 **5.5e-36**（`logs/verify_closed_form.log`）。
该闭式**不是 Lean 定理**，也没有 Lean 语法对象；它只用于包络/证书可行性判断。

### (b) sound 有理区间包络 — **失败（决定性）**

规范 cell（0011 y1 左片；base y2..y4∈[2,2.46352]、y5,y6∈[2.4635,√8]）上：

1. **自然区间包络（整 cell）**：`Δ` 的自然区间为 `[−746.58, 1784.79]`（真值
   `[253.60, 526.30]`），`√Δ` 节点无法建立正下界 ⇒ 包络无定义（sound 失败）。
2. **R1 有界剖分（每 6 个 y 坐标均匀 n 等分 + 2.52 断点）**：

| n | 子盒数 | 最坏 f'' 上界 | 失败盒 |
|---:|---:|---:|---:|
| 3 | 1296（含断点） | **+2.44713e6** | 623 |
| 4 | 6400 | **+342.112** | 0 |
| 5 | 22500 | **+55.765** | 0 |

   即 **22500 子盒（远超工单上限 4^5=1024）仍给不出负上界**；所需子盒数按趋势
   估算 ≥10^8。自然包络宽度与裕度（真值 ~−0.38）相差 2–7 个数量级。
3. **树内 Taylor-model（CertTM，sound，内核 `decide`）**：
   - 单原子 `Δ−200`（22 单项式）：整 cell `checkPosTMHullC` **false**（6.6 s）；
     `Δ−250` **false**（17.9 s）。fill 镜像给出 cell 级 `fB=174.71`、`err=417.18`、
     `loBound=−418.00`；64 子盒（每坐标二等分）时 `fB=94.26`、`err=84.76`、
     `loBound=−63.92` —— 仍远不能证 `Δ>0`，更不用说 `Δ>250`。
   - `volY'' ≤ −0.3`（只含 sqrt/div 的最小二阶导组件）：整 cell fill **none**
     （sqrt 节点要求 `fB.lo − W > 0`，不成立）；点盒成功。
   - **完整 f'' 表达式**（275 KB IExpr，98 sqrt / 60 div，A1c/A2c 作两个额外变量；
     点盒值 −0.44037 与闭式 −0.44054 一致，验证了发射器）：整 cell fill **none**；
     2^6=64 子盒 `ok=0/64`、最坏 `loBound=−1.73e12`。fill 本身耗时 350 s
     （仅 64 盒、编译态），内核 `decide` 每叶只会更慢。
   结论：**CertTM 一阶 TM 在本 cell 的二阶导符号上不可用**（wrap 远大于裕度，
   且 sqrt 节点的正下界前提不成立）。

### (c) Lean `ConcaveOn` 定理 — **未产出**

因 (b) 无 sound 证书，`concaveOn_of_hasDerivAt2_nonpos` 的 `f''≤0` 前提无法供给；
未写任何条件/假 hstep 版本，未接 Assembly。

## 3. 数学事实本身（只作选路，不作证明）

- 36/36 cell（四债 × 6 轴 × 片，共 36 个 1-D 截面类别）的 60 dps 采样最大
  `f''` 全部严格负：范围 `[−0.5118, −0.2565]`（最坏 cell = `0_1_1_0` 轴 y3）。
  规范 cell 采样范围约 `[−0.577, −0.361]`。
- 216 片顶点角点：trio 三债 min = `0.0655350464007961933`（三债到 20 位同值，
  S4 置换可共用证书；target 0.05，裕度 `0.0155350`），0011 min =
  `0.0862670300490674491`（target 0.065，裕度 `0.0212670`）；argmin 仍是原 8 角附近。
  **角点值层不是阻塞点；阻塞点纯粹是 f'' 的 6 变元符号证书。**

## 4. 窄阻塞点与需要的新数学（交下一轮）

**阻塞点**：一维截面 `t ↦ γ4(update x i t)` 的 `f''(t;base)` 是
`√Δ · (低次多项式 / u₁₂₆^m u₁₃₅^m Δ^m)` 型有理函数，`t` 次数 ~180、每个 base 坐标
次数 ~60；在 cell 上真值 ~−0.4、裕度 ~0.25，但：

- 自然区间/TM 的依赖误差在 cell 级是 10^2–10^3 倍裕度；
- 需要 ≤10^-1 相对精度的 **sound** 6 变元符号证书；
- 树内可用于第二导数的 sound 引擎只有：plain IA（太松）、CertTM 一阶 hull
  （太松 + sqrt 前提不成立）、Bernstein 张量（f'' 多重度 ~(60,60,60,60,60,180)，
  张量 ≥10^11 系数，不可行）。

**需要的新数学/新引擎（任一）**：
1. 一个 **二阶（或 df-hull 带曲率）Taylor model** 内核规则，使 cell 级 `err`
   从 ~4e2 降到 ≤0.1（相对精度 1e-3–1e-2），且 sqrt 节点能用 `fB.lo−W>0`
   （或在 cell 上先证 `Δ ≥ 250` 的独立 Bernstein 叶，将其作为 sqrt 的常数下界）；
2. 或 `γ4''` 的结构分解（把 `volY''`、12 个 solY dih、6 个加权 dih 的**相关和**
   化成 manifest 非正的若干块；单项凹性已实测为假：sol0_0 ∈ [+0.12,+0.29]、
   edge4 ∈ [+0.013,+0.101]，故必须保留交叉项）；
3. 或对 cell 做 **CAD-lite 剖分**（沿 ∂²Q=0 超曲面）——但这是工单明禁的无界细分方向，
   且 18 个 cell × 4 lmfun 分支的成本未定。

**唯一未测的 sound 变体**：不手工装配 f'' 闭式，而是把 `gamma4fgcy` 本体编成 IExpr，
用 `MonoCorner.derivExpr` 自动求两次导（链式法则在良标度表达式上，可能比手工闭式
条件数好）。本车道未做：需要先把 gamma4 的 atan/lmfun 分支编成 IExpr（点盒 glue 可
`rfl`/simp），且 TSKAJXY 的先例（gamma4 值层 19,614 节点、454–480 s/叶、atan rung
饱和）表明代价只会更高；不建议在没有新 TM 规则时重试。

## 5. 资产与去向

- 侦察/验证脚本（只读、可复跑）：`probe/g4eval.py`（Lean 定义的 60 dps 独立实现）、
  `probe/verify_closed_form.py`（闭式 vs FD）、`probe/iv_closed_form.py`（sound 区间包络 +
  剖分计数）、`probe/corners_and_cells.py`（216 角点 + 36 cell 扫描）、
  `probe/emit_fpp_expr.py` + `probe/emit_tm_delta.py`（CertTM 探针发射器）。
- Lean 探针（**不入库**，仅快照）：`lean/TMDeltaProbe*.lean`、`lean/TMDeltaDiag.lean`、
  `lean/TMVolYProbe.lean`、`lean/TMFppProbe*.lean`。这些文件的 `decide`/`#eval`
  只用于引擎定标；没有一条是本车道的交付定理。
- 日志：`logs/`（全部原始输出，含失败轮次）。
- `patch.diff`：**空的 0 字节文件**——没有任何真证定理可交付，不得 apply。
- `MANIFEST.sha256` 覆盖以上全部文件。

## 6. 合规

主仓 tracked 零改动（`git status` 只有既有 untracked `IysL23*` 与 `.DS_Store`）；
未 commit/push；未 `lake build`/`auto_gate`/地图仪器；单 lean（全局 guard ≤3/24，
本车道一次一个）；未新增 `axiom`/`sorry`/`admit`/`native_decide`；未改陈述；
未触 certtm/585/hold 项；未派子 agent。
