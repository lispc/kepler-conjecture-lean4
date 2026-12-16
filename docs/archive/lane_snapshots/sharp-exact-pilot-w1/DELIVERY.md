# DELIVERY — sharp-exact-pilot-w1（2026-12-01，收线定稿）

> 车道：`sharp-exact-pilot-w1`（Lean pilot：两条 SHARP_EXACT 债；Phase A OMKYNLT P0–P3，Phase B IYOUOBF S1 有界 Rule P）
> 主仓开工 HEAD：`ef18366b7`（lean 源态 = `ff5de5459`，SORRIED 443；车道执行中主仓
> 漂移到 `791b97127`，`lean/` 侧仅新增 `Kepler/Nli/KcArithKit.lean` 一个无关文件，
> `Nli.lean` 字节未动 ⇒ patch 对 `791b97127` `git apply --check` PASS）
> 工具链：Lean 4.32.2（`~/.elan/toolchains/leanprover--lean4---v4.32.2`），主池 `lean/.lake`（4.32.2）
> 车道工作区：`/tmp/sharp-exact-pilot-w1/`（src/ + 复制式池 pool/ + work/ + logs/）
> 产物快照：`~/c17_backup/lane_snapshots/sharp-exact-pilot-w1/`

## 0. 一句话判词

**Phase A 全闭**（P0/P1/P2/P3 逐件标准三；`nliT11_OMKYNLT_3336871894` 真证，
落库后 SORRIED 443→442）；**Phase B S1 未闭**：8 槽中 7 槽已由落库 TM-hull 族
无条件证明并接线成 `bank_TSKAJXYIYOUOBFsharpv2_of_l23 (hL23)`，**精确缺口 =
`hL23` 一条**（L23 2 维值带；旧 403 叶证书处 replica↔kernel 语义暗区 + 单肥叶
78.7 GB 资源墙，均在本工单资源圈外）。

## 1. Phase A（mandatory，零 certtm）

### P0 `taum_at_regular : taum 2 2 2 2 2 2 = 0`

- 文件：`lean/Kepler/Text/TaumAtRegular.lean`（新）
- 证法：**纯代数**。`const1 = solY 2…2 / π`（定义即此），`solY 2…2 = 3·D − π`
  （`D = dihY 2…2`，三个 dihY 项在 all-2s 下是同一表达式），`ly 2 = 1`。
  于是 `taum 2…2 = (3D−π)(1+c) − 3cD = (3D−π) − cπ = 0`。
  **不需要** recon 预估的 `π·const1 = sol0` + `arccos(1/3)` 三角链（`LocalAuto19.taugen_pi_mul_const1`
  的路线在本件里被绕开；corner 值只是 `const1` 定义的代数后果）。
- 证据：#print axioms = 标准三（EVIDENCE §A1）。

### P1 `taum_hasDerivAt_y1` + `taumDerivY1`

- 复用 `Gamma4Deriv4.dihY_hasDerivAt_y{1,2,3}`（三个 cycled 参数元组 `(a1,a2,a3)`、
  `(a2,a3,a1)`、`(a3,a1,a2)`）+ `ly` 的线性导数 `taumTaperSlope = −1/(63/25−2)`。
- `taumDerivY1 a1 a2 a3` 是闭式导数值（`dihY` 槽值 `g4dDDihY{1,2,3}` + `ly` 项）。
- 数值核对：解析式 vs `taum` 中心差分 6 点 diff ≤ 1.4e-10；全盒扫描
  `∂taum/∂y1 ∈ [+0.179698, +0.291120]`（与 recon 的 [+0.1797,+0.2911] 逐位一致）。

### P2 `mainEstimate_OMKYNLT_3336871894_of_mono`

- `(hpos : ∀ y1 y2 y3 ∈ [2,63/25]³, 0 < taumDerivY1 y1 y2 y3) → mainEstimate_…`
- 组件：`deltaY_reg_box_pos`（Δ = 16Σa²−64−2Σ(a²−b²)² ≥ 128−33.15 > 0）、
  `deltaY_cycle`/`deltaY_cycle'`（`g4d_deltaX_p231564`/`_p312645`）、
  `taum_cycle`（`unfold taum solY lnazim; ring`——3-cycle 是纯交换律）、
  `taum_mono_y1`（`strictMonoOn_of_hasDerivWithinAt_pos`）。
- 收口：`taum y1 y2 y3 ≥ taum 2 y2 y3 = taum y2 y3 2 ≥ taum 2 y3 2 = taum y3 2 2 ≥ taum 2 2 2 = 0`。

## 2. Phase A P3（1 个导数符号证书 + 接线）

- `TaumD1Expr : IExpr 3`：`taumDerivY1` 的 TM-hull 编码（AST 由车道生成器从同一
  Python 结构 emit 后再 parse 回 replica，AST 单源）。
  - 代数化简：`taumDerivY1 = Σᵢ dᵢ·(1 + c·(yᵢ−2)·25/13) + c·(25/13)·D1`（`taumDerivY1_eq`）。
  - `dihY` 用 `atn2` 的 **arctan 分支**（`dihY_reg_box_atn`，经 `T11Pilot.Common.atn2_eq_arctan`
    ——`A>0 ⇒ atn2 A B = arctan(B/A)` 对全部分支成立），无 ite/hull。
  - `const1` 编码为 `(3·dihY(2…2) − π)/π`（`dihY_222_atn` 桥），**不引入 acos(1/3)**。
- 身份：`TaumD1Expr_eval : TaumD1Expr.evalReal ρ = taumDerivY1 (ρ 0) (ρ 1) (ρ 2)`
  （box 内；`unfold` 导数套件 + `dsimp evalReal` + `ring_nf`），标准三。
- 叶：144 叶（replica 自适应二分，盒 `[2, ceil(63/25)]³`，root lb=None，
  叶 min lb +1.37e-3）；12 个 `TaumD1LeavesA..L` 模块，每叶
  `checkPosTMHullC TaumD1Expr kBox kParams = true := by decide +kernel` ——
  **12/12 模块 RC=0**（单叶 20–30 s，峰值 RSS 10.32–10.76 GB，合计 ≈58 min
  内核时间；逐模块数据见 Evidence §A3）。
- 覆盖：`TaumD1Tree`（PosTree 3，`coversB` 单次 decide）+ `taumD1_box_pos`。
- 槽：`TaumD1Slot.taumDerivY1_pos`；无条件
  `mainEstimate_OMKYNLT_3336871894_proof`。
- 接线：`Nli.lean` +1 import +1 body（`nliT11_OMKYNLT_3336871894 := Kepler.Text.mainEstimate_OMKYNLT_3336871894_proof`）。
  车道内 Nli.lean 源编译 **RC=0**（4m20s / 11.84 GB），探针原文：
  `'Kepler.Assembly.nliT11_OMKYNLT_3336871894' depends on axioms: [propext, Classical.choice, Quot.sound]`
  ⇒ **`nliT11_OMKYNLT_3336871894` = 真证（标准三、零 sorryAx）**；落库后 SORRIED
  **443 → 442**（−1；其余零变化）。

## 3. Phase B（S1）— 条件闭包 + L23 精确缺口

### 3.1 已证明的 7/8 槽（新落库件 `Kepler.Text.IysSlotsCond`）

`IyouSharpV2.bank_TSKAJXYIYOUOBFsharpv2_of_slots` 的 8 个 slot 里，7 个由**已落库**的
TM-hull 认证族无条件证明（D1–D6 = 6 条导数符号族、L1 = 左侧值带）：

| slot | 认证族（源/olean 状态） | 叶数 | 车道动作 |
|---|---|---|---|
| hS2/hS3/hS5/hS6 | `IysD2/D3/D5/D6Tree`（legacy 源码 + 池 olean，landing `9d8061de9`） | 17 叶/族 | 从 `lean/legacy/` 拉回 Kepler 路径 + 源编译复验 |
| hS1 | `IysD1Tree`（`(.neg IysD1Expr)`） | 3 叶 | 同上 |
| hS4 | `IysD4Tree` | 1 叶 | 同上 |
| hL1 | `IysL1Tree`（`TskXLLIPLSAtan1Expr` 值带） | 61 叶 | 同上 |

`IysSlotsCond.iysS2/iysS3/iysS5/iysS6/iysS1/iysS4/iysL1'` 经 `IysClose.iys_eval_D1..D6`
的 `evalReal` 身份把各族 positivity 转成 slot 陈述（与 `iyou-sharpv2-slots-w1` 快照
`IysSlots.lean` 的 7 个槽逐字同形），并给出
`bank_TSKAJXYIYOUOBFsharpv2_of_l23 (hL23) : bank_…`（8 槽接口的条件收口）。

**编译实测**（`logs/compile_phaseB.log`）：`IysClose` RC=0（61 s / 8.36 GB）；
`IysD1..D6Tree` + `IysL1Tree` 各 RC=0（3–4 s / ~5.7 GB）；`IysSlotsCond` RC=0
（源修正 2 处 linarith 后；`simpa` 矩阵归约 + 有理端点）。axioms 探针
（`logs/probe_phaseB.log`）9 名全 `[propext, Classical.choice, Quot.sound]`。

### 3.2 唯一剩余 slot = hL23（BLOCKED，本车道实测复核）

冻结陈述：

```
hL23 : ∀ y1 y4 : ℝ, 2*hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
        2.05 ≤ y4 → y4 ≤ 2*hminus → 0 < gamma4fgcy y1 2 2 y4 2 2 lmfun
```

本车道复核证据（`work/probe_l23_d2c.py`、`work/probe_l23.py`）：

1. **D2C-faithful replica 复现旧数据**：把 replica 的 `.div` 失败路径改成与
   `evalTMHullD2C` 一致（去掉 invCore salvage）后，403 叶 / min lb
   **+4.72347e-05**（与 `iyou-build-w1` 的 20:15 数据逐位同值）；对 N00 leaf 0 的
   盒复算 55 条 sqrt triple **逐位相同**（`work/n00_leaf0_triples.txt` 对表）。
2. **旧数据的 kernel 判假是 replica↔kernel 语义暗区**（`iyou-build-w1` §6：
   N00 的 12 叶中 8 叶 `decide +kernel` 判假）；单肥叶 kernel 成本
   **1,097 s / 78.7 GB 峰值**（PR-53），超出本车道 24 GB 硬护栏 ⇒
   403 叶的 kernel-in-the-loop 验证不在本工单资源圈内。
3. **无单调捷径**（`work/probe_l23.py`，FD 网格）：L23 盒上
   `∂γ4/∂y4 ∈ [−0.166, +0.176]`（[2.65,√8]×[2.05,2hminus]）、
   `∂γ4/∂y1 ∈ [−4.19e-2, +6.27e-3]`（[2.80,√8]×[2.05,2hminus]；全 y1 带 max +5.61e-2）
   ——非单调，不能由 hS1/hS4/hL1 推出；值余量 `γ4(2hplus,2.05)=+8.315e-3`、
   `γ4(√8,2.05)=+9.525e-3`、`γ4(2.80,2.05)=+9.852e-3`（角点 (√8,2) 值 0）。

⇒ **S1 精确缺口 = hL23 一条**（2 维活盒，值余量 8.3e-3，认证口径
`checkPosTMHullC`/`TskXLLIPLSAtan1Expr` 的 403 叶在 kernel 语义暗区 +
单叶 78.7 GB 资源墙，均未解）；`nliTskIYOUOBFsharpv2` 收线时仍 sorry。

## 4. 与 HOL 对比（CARD A 回填；数字实测于本车道）

| 维 | HOL 原值（`reference/flyspeck/`） | 我方实测 | 倍率 | 判定 |
|---|---|---|---|---|
| **D1 义务数** | 8：1 exact（`sharp_theorems.hl:83-100`）+ 4 子案（`sharp_ineqs.hl:408/416/424/432`）+ 3 劈分（`:460/462/464`） | **3**：`taum_at_regular`（exact）+ `taumDerivY1` 导数槽 + `_of_mono` 粘合 | **0.375×** | `PARITY` |
| **D2 证书单位** | `Result_pass` 序列 + `pp = 8`（0 磁盘数值；3 段 pass=55） | 1 棵 PosTree + 144 叶 `checkPosTMHullC`（8 sqrt triples/叶，几何合批） | — | `STRUCTURAL-DIFF`（SD-2） |
| **D3 源码字节** | 4,666 B（exact 732 + prep 3,934） | 手写 **20,065 B**（TaumAtRegular 10,915 B + TaumD1Base 5,021 B（剔 31,782 B 生成 AST 行）+ TaumD1Tree 1,750 B（剔 28,476 B 生成树行）+ TaumD1Slot 2,379 B）；生成件（AST 28 KB + 12 叶模块 313 KB）计入 D2 | **4.30×** | **`OVER-BAND`（如实报）**：我方以「导数套件 + 单调装配 + AST 身份」替代 HOL 的 8 阶 Taylor 偏导界 + 4 子案；消除路径 = 把 3 件压成泛型 `taum_mono_bank`（[EST] −30%），复测点 = 收线量测 |
| **D4 产物字节** | ≈0（LCF；2 行 Hash） | 16 个 olean = **10,197,632 B**（Base 3,225,280 + Regular 1,134,088 + 12 叶 4,545,640 + Tree 1,073,920 + Slot 218,704） | — | `STRUCTURAL-DIFF`（SD-1） |
| **D5 计算成本** | `UNRESOLVED`（sharp 批无计时） | **~1.0 CPU·h**（144 × `decide +kernel`，12 模块 58 min 墙钟、单线程；峰值 10.76 GB；Tree/Slot 8 s；Nli 复编 4m20s 另计）；见 Evidence §A3 实测表 | — | 我方实测；HOL 侧仍 `UNRESOLVED` |
| **D6 信任类别** | HOL Light 内核 + `verify_ineq` | 标准三 + 内核 `decide`（`checkPosTMHullC`）；**零** `native_decide`/新公理 | — | `PARITY` |

CARD B（IYOUOBF）：7/8 槽为已落库资产的接线（D1 义务数 8 不变）；hL23 未闭
⇒ 本卡不新增达标声明（与 recon 卡的 D3 `OVER-BAND` 判词一致，边际源码
~0.3–1 KB 仍在）。

## 5. 落库形态

- `patch.diff`（Phase A + Nli 接线）：**17 文件 / 4,555+ / 1−**（16 新文件 + Nli.lean 2 hunk）；
  `git apply --check` PASS（对 `791b97127` 只读执行）。
- `patch_phaseB.diff`（Phase B 条件闭包，可选应用）：**9 文件 / 671+**；
  `git apply --check` PASS。应用后 `Kepler.Text.IysSlotsCond` 提供 7/8 槽 + `of_l23`。
- 快照：`~/c17_backup/lane_snapshots/sharp-exact-pilot-w1/`（patch×2、DELIVERY、Evidence、
  logs、pool_oleans、src、work、SHA256SUMS 116 文件 / 0 symlink）。
- 主仓 tracked 零改动、无未跟踪文件（`git status --porcelain` 空，收线时点）。

## 6. 残件与 UNRESOLVED

1. **`nliTskIYOUOBFsharpv2` 仍 sorry**（Phase B S1 精确缺口 = `hL23` 一条；
   见 §3.2）。不宣称 SORRIED 变化。
2. **`hL23` 证书路线的 kernel 语义暗区**未解（replica 与 `evalTMHullD2C` 在
   宽盒 regime 的 divergence 未定界；旧叶数据 kernel 假率 8/12）。
3. **单肥叶资源**：旧 forensics 实测 1,097 s / 78.7 GB（>24 GB 硬护栏）；
   本车道未重跑（资源圈外）。若要翻案，先做「2 维 AST + 粗粒度证书」的
   单叶定标（本车道 `taumD1` 3 维、8 triple/叶、2.7k 节点 → 24 s/10.6 GB
   的实测可作为上限外推锚）。
4. **D3 OVER-BAND 4.30×**（CARD A）：见 §4，编排放行需用户明批或接受消除路径。
5. `TaumD1Base` 依赖 `T11Pilot.Common`（`atn2_eq_arctan`）与
   `TskXLLIPLSLemmas`（`tsk_pi4`）：两者均已在 `Kepler.Final` 闭包内
   （Nli.lean 已 import `T11Pilot.Root` / `PackIneqTskXLLIPLSClose`），
   **不扩大验收闭包**；BFS 无环（新件无上游 importer）。
