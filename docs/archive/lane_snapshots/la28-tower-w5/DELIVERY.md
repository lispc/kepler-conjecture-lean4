# DELIVERY — 车道 `la28-tower-w5`（LA28 `_MK` 塔波 5：`EQ_IN_FF` TW 两支 + `AZIM` TW 族）

## 0. 一句话结论

W5 主目标 **`EQ_IN_FF` TW 两支全闭**（`V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28` /
`_MK_SYM_TWO_CASES_p28`，证明体与已证非 TW 版逐字同源、`hl1` 实测零使用），
并顺收 **`AZIM` TW 族一支**（`DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28`，HOL 5620）：
**own-sorry 42 → 39（共闭 3 件）**，3/3 `#print axioms` **恰标准三**；
kit +327（删除面恰 3 条裸 `sorry`，零搬移、零新增声明），`git apply --check` **PASS @ `a59b9df4`**
（= 开工 HEAD `d0e72096`，`LocalAuto28.lean` 两版逐字节相同），主仓 tracked 零改动。
**AZIM 余 4 件（V1/SUB/SUC/AT_ALL）未闭**：堵塞点已定位到「azim 框架几何」三件新私助件，
且上游 LA34 的同族 AZIM（含 `DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34`）与
`AZIM_COND_FOR_COPLANAR` 均仍 `sorry`，无可复用件 —— 详见 §5 W6 工单。

## 1. 基线

| 项 | 值 |
|---|---|
| 开工 HEAD | `d0e72096`（W4 落库后） |
| 收工 HEAD | `a59b9df4`（他道并发落库；`git diff d0e72096..HEAD -- LocalAuto28.lean` **空**） |
| 文件 | `lean/Kepler/Text/LocalAuto28.lean`，3325 行，42 条裸 `sorry` |
| 工作区 | `/tmp/la28-tower-w5/`（`base.lean` = HEAD 副本，`Work.lean` = 收工态 3649 行） |
| 模板来源 | W2 `logs/hol_blocksizes.txt`（块长表）、W3/W4 有限半径族 min 模板、W4 `DELIVERY.md §5` |

## 2. W5 闭件表（3/7 工单件）

| # | 件（Lean） | HOL 锚 | 块长 | 证明行数 | 机制 | 公理面 |
|---|---|---|---:|---:|---|---|
| 1 | `V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28` | NUXCOEA.hl:4388 | 90 | 60 | 非 TW `MK` 证明体**逐字复制**（`hl1` 只出现在签名，证明零引用） | 标准三 |
| 2 | `V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28` | NUXCOEA.hl:4478 | 87 | 48 | 非 TW `MK_SYM` 证明体**逐字复制**（同 `hl1` 零引用） | 标准三 |
| 3 | `DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28` | NUXCOEA.hl:5620 | 106 | 220 | 逐点边集不变（`hmem1`/`hmem2`）+ 有限半径族 min 的 ε + ε 同余 | 标准三 |

### 2.1 EQ_IN_FF TW 两支为何零成本

实测（`logs/hl1_usage.txt`）：非 TW `V3_DEFOR_EQ_IN_FF_MK_p28`（HOL 1347）与
`_MK_SYM_p28`（HOL 1438）的证明体对 `hl1 : w (l+k-1) = v1` **零引用**；
TW 版只把该假设换成 `hl1 : w (l+1) = v1`，结论逐字相同。
故两支 = 证明体整段搬入（不改一个 token），`Work.lean` 一次过（RC=0）。

### 2.2 AZIM NOT TW：本波真正的新工位

`DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES` 的 `v` 被三重排除
（`v ≠ w (l+k-1)`、`v ≠ v2`、`v ≠ v1`），因此**不需要任何 azim 角度几何**，
只需三件事：

1. **逐点边集不变**（局部 `have hmem1/hmem2`）：
   `v ∉ {v2, w(l+k-1)}` 时 `(v,y) ∈ dFF t ↔ (v,y) ∈ FF`；
   `v ∉ {v2, v1}` 时 `(y,v) ∈ dFF t ↔ (y,v) ∈ FF`。
   关键副件 = `dFF` 只改与 `v2` 相邻的边（`v5` 除 `v2` 外不动点，`v5apply_p28`），
   而「`v2` 的出边终点必是 `w(l+1)`、入边源点必是 `w(l+k-1)`」由
   `W_IN_BB_FUN_EQ_p28` + `EQ_SUC_K_SUB3_p28` + `modPeriodic_p28` 给出
   （NOT 证明内联为局部 `hpred`/`hsucc`，未新增全局私助件）。
2. **有限半径族 min 的 ε**：对每个残基 `r ∈ range k` 且 `r%k ≠ l%k` 取
   `notInVAuxTC_p28` 的 ε_r；`r%k = l%k` 的残基（即 `v2` 自己）用占位 `1`
   （同 W4 超集技巧），min 只保证 `≤ 每个合法 ε_r`。
   `d(t) ≠ v2`（`t ≠ 0`）另由 `deforEval_p28` 的两条距离
   `‖deform‖² = x5 - t`、`‖deform+v1‖² = x2 = ‖v2‖²` 反证。
3. **ε 同余**：`rhoNode1`/`epPair_p28` 都是 `Classical.epsilon`，
   逐点 ⇔ 直接 `funext` + `propext` 改写（不需要专门的 epsilon 引理）。

`t = 0` 分支单独处理（`deforId_p28` ⇒ `v5 · 0 = id` ⇒ `dFF 0 = FF`，两边恒等）。

## 3. 公理面原文（`logs/axioms_r1.log`）

```
'Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
```

3/3 恰标准三（零 `sorryAx`）。

## 4. own-sorry 与剩余面

- `lean/Kepler/Text/LocalAuto28.lean`：42 → **39**（删除面恰 3 条 `  sorry`，零搬移；
  新增证明体零 `sorry`，零新声明）。
- 剩余 39 条（`logs/own_sorry_after_w5.tsv`）：
  - **AZIM 族 9 条**：非 TW `V1`/`SUB`/`SUC`/`NOT`/`V1_AT_ALL`（5）+ TW
    `V1`/`SUB`/`SUC`/`V1_AT_ALL`（4）（TW `NOT` 已在 W5 闭）；
  - **EQ_IN_FF 族 12 条**：非 TW `SUB`/`SUB_SYM`/`SUC`/`SUC_SYM`/`NOT`/`NOT_SYM`（6，
    含 1 支 MIS-PORT `SUB_MK`）+ TW `SUB`/`SUB_SYM`/`SUC`/`SUC_SYM`/`NOT`/`NOT_SYM`
    （6，含 1 支 MIS-PORT `SUC_MK_SYM_TW`）；
  - **INTERIOR_ANGLE1×2 / LUNAR / CONVEX / CARD / DSV / INTERIOR_ANGLE_SAME / TAUSTAR** 共 14 条（TW 与非 TW 各 7/7）；
  - **注册表 4 条**：`NUXCOEA` / `NUXCOEAv2` / `IMJXPHRv2` / `ODXLSTCv2`。
- 2 支 KNOWN MIS-PORT 继续冻结未碰。

## 5. AZIM 余 4 件定位（W6 工单核心）

W5 实测结论：`AZIM` 的 `V1`/`SUB`/`SUC`/`AT_ALL` 四支**不再可机械化**，堵塞点明确为
「azim 框架几何」。四支共用同一套三件私助件（建议前缀 `w5cD5_`）：

### 5.1 三件必需私助件（新数学）

**(a) π 引理** `w5cD5_azim_pi_of_pos_combo`：

```
x = r • u + s • v  (0 < r, 0 < s)  ⇒  azim 0 x u v = Real.pi
```

配方（W5 已推完，未落地）：`azim_eq_of_spec` + θ = π，
`h1 = (u ⬝ᵥ x)/‖x‖²`、`h2 = (v ⬝ᵥ x)/‖x‖²`；对任意正交标架取
ψ = `Complex.arg (zOf e1 e2 u)`、r1 = `‖zOf e1 e2 u‖`、r2 = `(r/s) * r1`、
h2' = `1/s - (r/s) * h1`，用 `rep_of_zOf` / `zOf_of_rep` / `Complex.exp_mul_I`
把 `v = (x - r•u)/s` 的垂直分量写成 `-(r/s)` 倍（`cos(ψ+π) = -cos ψ`、`sin(ψ+π) = -sin ψ`）。

**(b) 轴移 + 正缩放不变** `w5cD5_azim_smul_axis_left/right`：

```
azim 0 w (c • z + h • w) z' = azim 0 w z z'      -- c > 0；第三参数同理
```

理由：`azim` 只看投影方向；共线退化分支两边的 `Collinear3 0 w ·` 等价
（`c z + h w ∈ span w ↔ z ∈ span w`），非退化分支把 `AzimSpec` 的 `∃ h1` 换成
`c*h1 + h`、`r1` 换成 `c*r1`。SUB/SUC 两支全靠它。

**(c) 锥内正性** `w5cD5_cone_pos`：把运动点写成

```
d(t) = A_t • v1 + B_t • v2,
B_t = Real.sqrt (upsX x1 (x5 - t) x2 / upsX x1 x5 x2)      -- > 0（B_0 = 1）
A_t = 1 - (x1 + (x5 - t) - x2)/(2*x1) - (g/x1) * B_t,
g = (x1 + x2 - x5)/2                                        -- A_0 = 0（deforId_p28）
```

再由 `haff : v2 ∈ affGt {0}{v1, ep}` 拆出 `v2 = r₀ • v1 + s₀ • ep`（r₀,s₀ > 0），
得 `d(t) = (A_t + B_t r₀) • v1 + (B_t s₀) • ep`；`A_t + B_t r₀` 对 t 连续且
t = 0 处 = r₀ > 0 ⇒ 邻域正。**这是 V1/SUB/SUC/AT_ALL 唯一的实分析工位**
（`EYYPQDW_CONTINUOUS_AT_X_p17` 的 x3 连续性 + `ContinuousAt.eventually`，
或显式估计；`upsX_pos_seg_p28` 已给 upsX 正区间）。

### 5.2 已就绪、无需再证的部分

- `rhoNode1 (dFF t) d(t) = v1`、`epPair (dFF t) d(t) = ep`：
  直接吃 W5 已闭的 `EQ_IN_FF` TW 对（本波 #1/#2）+ FF 的 successor/pred 唯一性
  （W5 NOT 证明里的 `hpred`/`hsucc` 局部版，提为 `w5cD5_` 私助件即可）。
- RHS 值：`azim 0 v2 (rhoNode1 FF v2) (epPair FF v2) = Real.pi` 就是 `haz`
  （`hl`/`hl1` + 上述唯一性改写）。
- ε 侧：`notInVAuxTC_p28` + `Finset.exists_min_image` 的超集模板（W4/W5 已验证）；
  V1 还需 `upsX_pos_seg_p28` 的 ε 与 (c) 的 ε 取 min。

### 5.3 上游阻塞（W5 实测，务必先看）

| 上游件 | 位置 | 状态 | 影响 |
|---|---|---|---|
| `DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34` | LocalAuto34:4103 | **sorry** | LA34 同族 AZIM 全家（`_V1`/`_AT_V1`/`_AT_W`/`_AT_V_ANY`/`_AT_ALL` 及 TWO_CASES 孪生）**全部仍 sorry** → LA28 无可复用件 |
| `AZIM_COND_FOR_COPLANAR` | LocalAuto6:1117 | **sorry** | 「共面 ⇒ azim ∈ {0,π}」若上游闭合，可一次替掉 (a) 的 π 引理 |
| `V3_DEFOR_EQ_IN_FF_{SUB,SUC,NOT}` 非 TW/TW | 本文件 | 部分 sorry | 不影响 AZIM（W5 已证明 AZIM NOT 可绕开 EQ_IN_FF NOT 独立成立） |

> 结论：**AZIM 四支的性价比拐点在 (c)**。建议 W6 先只做 (a)+(b) 两件私助件并把
> `AZIM V1`（HOL 133）作为验证站点；(c) 若不落地，V1/SUB/SUC/AT_ALL 全部挡死。

## 6. 波 6 工单（按可机械化性）

1. **`V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28` / `_SYM`（HOL 109 / 107）**：
   与 W5 的 `hmem1`/`hmem2` 同构，只需把结论形状从 `(v,y) ∈ · ↔ (v,y) ∈ FF`
   改成 `∀ a', (v,a') ∈ · ↔ (v,a') ∈ FF`（去掉 `v ≠ v2/v1/ep` 之外的排除项，
   由 `hni` 前提给 `d(t) ∉ V`）。预计 1-2 轮。
2. **`DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28`（HOL 104，非 TW）**：
   W5 NOT TW 的孪生（`hl1 : w (l+k-1) = v1`，排除 `v ≠ w (l+1)`），
   依赖第 1 项的非 TW EQ_IN_FF_NOT（或同样绕开）。预计 1 轮。
3. **azim 私助件 (a) + (b)**（§5.1）：两件都是纯 `azim`/`zOf` 代数，与变形无关，
   可在 scratch 里独立验证。**建议先做 (a)**（最大不确定性）。
4. **`DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28`（HOL 133）**：吃 (a)+(c)+§5.2。
5. **`_SUC`（140）/ `_SUB`（147）**：吃 (b)+§5.2（两件都只需「同一射线的正倍数」）。
6. **`_V1_AT_ALL`（77）**：= V1 + SUC + SUB + 一般 v 段（W5 NOT 的 `hmem` 逻辑），
   ε 取三者 min。最后做（虽然 HOL 最短，逻辑最全）。
7. 非 TW 镜像（`V1`/`SUB`/`SUC`/`NOT`/`V1_AT_ALL`，HOL 1527/1859/2201/2560/2664）
   与 TW 同构，仅 `hl1` 与排除项互换；建议 TW 全闭后整批镜像。

## 7. kit 与 apply-check

| 项 | 值 |
|---|---|
| `kit-w5.diff` | 单文件 `lean/Kepler/Text/LocalAuto28.lean`；**+327 / −4**（含 1 行 `---` 头 ⇒ 删除面 = **3 条 `  sorry`**） |
| 净行数 | base 3325 → Work 3649（净 +324） |
| 陈述冻结 | 3 支签名段 base vs Work 逐字 `SIGNATURE_IDENTICAL`（`ALL_FROZEN(3)`） |
| `git apply --check` | **PASS @ `a59b9df4`**（`logs/applycheck.log`，RC=0；亦 PASS @ `d0e72096`） |
| 应用复验 | 干净 HEAD 文件 `patch -p1` 后与 `Work.lean` **逐字节相同**（`cmp` OK） |
| 新增 `sorry` | `grep '^+' kit-w5.diff \| grep -c sorry` = **0** |
| 新增声明 | `grep '^+' kit-w5.diff \| grep -cE '^(private )?theorem '` = **0** |
| sha256 | `kit-w5.diff` = `a9dc33b0d551787f3f8110e0d9ab803da8d196700cd5aac3c8d84a083b53514e`<br>`Work.lean` = `5feb577b8cf5286fb6b53e307409237576936393296621137931f4a109a8bc58`<br>`AxiomsProbe.lean` = `0b81464acff5c040e52727b66929a8e31ba96b202d2531adebffe578bc1117bf` |
| import 面 | **零变更**（LA1 / LA17 / LA34 / Mathlib） |
| 私助件 | **零新增**（AZIM NOT 的三件套全部内联为局部 `have`） |
| 主仓 status | 收工 `git status --porcelain` **空**（`logs/git_status.log` 0 行） |

## 8. 预算

| 项 | 用量 |
|---|---|
| 墙钟 | ≈ 1 h 50 min（预算 3 h） |
| 工具调用 | ≈ 78 / 120 |
| standalone `lean` | 8 轮（r1 全量 + r2 全量 + 6 轮 NOT 迭代），**并发 1**，全程 `nice -n 19` |
| 禁用项 | 零 `lake build`、零 `auto_gate`、零官方地图 |

## 9. 风险与注记

1. **NOT 证明的 `d(t) ∉ V` 依赖 `notInVAuxTC_p28`（吃 LA34 `HYPER_MM_COLLINEAR_p34`，
   已净）**；若该上游再动，只需重跑 `AxiomsProbe.lean`，kit 的 apply 不受影响（只改 LA28）。
2. **NOT 的 ε 只在 `t ≠ 0` 段需要**；`t = 0` 分支用 `deforId_p28` 恒等闭合 ——
   后续镜像非 TW 时同样要保留这个分支（否则 `notInVAuxTC` 在 t = 0 处给出假命题）。
3. **`v5apply_p28`/`deFFmem_p28` 是 private**：证明体必须落在本文件内；
   不要把这段 proof 搬到 scratch 文件里复用（`private` 名字跨文件不可见）。
4. **`d(t) = A v1 + B v2` 的系数公式**（§5.1(c)）W5 已数值双点校验
   （x1=x2=1, x5=2, t=0.5/-0.5 与手算一致），可直接作为 W6 起点；
   但 `A_t + B_t r₀ > 0` 必须走连续性，**不能**用显式估计（r₀、s₀ 由 `haff` 抽象给出，无下界）。
5. **AT_ALL 的 HOL 块最短（77）但逻辑最全**：它是 V1+SUC+SUB+一般 v 的合成，
   不要按块长排序把它排在第一位做（W5 已按此判断跳过它）。
