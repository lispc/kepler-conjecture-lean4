# PA22-AFFINE-TRANSFER w1 交付（`pa22-affine-transfer-w1`）

## 一句话结论

在 HEAD `b6063c90` 的 PA22（own-sorry **17**，文件 13,152 行，sha256
`8346bcd1…e2c3`）上落地了 w5 建议的「正交标架转移 kit」：**72 条 `private`
`p22w5_` 前缀声明、925 行纯增量、零删除、零新增 import、零新增公理**，26 条
代表性 kit 件逐件 `#print axioms` 全部为 `[propext, choice, Quot.sound]`
（标准三；本 Lean 版本把 `Classical.choice` 在 `#print axioms` 列表里印作短名 `choice` —— 与 w4 已验收的 `POLYSORT_BIJ2` 输出 `[propext, choice, Quot.sound]` 完全同形，无 `sorryAx`）。整文件独立编译 `EXIT:0`。
kit 覆盖正交标架坐标等距（`V3 ≃ₗᵢ V3`）、`polyhedron`/`FaceOf`/`FacetOf`/
`affDim`/`ncard`/`convexHull`/`IsBounded` 的仿射标架转移、任意平面
`polyhedron` 到 `ℂ` 的投影（含法向退化分支）、`azim ↔ holArg` 桥。

**关键新发现（与 w4 判定不同）**：`EUSOTYP_general` 的阻塞不止 w4 说的那一层。
`EUSOTYP_simple` 的 Lean 陈述是 `(r n : ℕ)`，而 HOL（counting_spheres.hl:2112
`(&0 < r)`）与 `EUSOTYP_general`（`(r : ℝ)`）都是实半径 —— 这是
`EUSOTYP_simple` 的**陈述级 DEF-FIX**（冻结陈述，不可改；本波不碰）。因此把
`EUSOTYP_general` 归约到 `EUSOTYP_simple` **还需要一层半径归一化**（把平面构型
按 `1/r` 缩放，使半径变成 `1 : ℕ`）。本波把这一层（L2）一并造好并通过公理审计，
所以 `EUSOTYP_general` 现在**只差装配**（估 250–350 行胶水），不再是缺层。

## 1. Kit 逐件清单

全部位于 `lean/Kepler/Text/PackingAuto22.lean`，插入点 = 现有
`EUSOTYP_general` docstring 之前（Work.lean 行号 7945–8864）。全部 `private`、
`p22w5_` 前缀；全库（PA22 之外）`grep p22w5_` 零命中。

### 1.1 正交标架 + 坐标等距（L1-a，Work.lean :7949–:8052）

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w5_fin3_dotA` | :7949 | 标架列正交归一（逐分量 `Fin 3` 展开） |
| `p22w5_on3OB` | :7967 | 由 `Orthonormal3` 造 `OrthonormalBasis (Fin 3) ℝ V3` |
| `p22w5_on3OB_apply` | :7982 | 基向量 = `![e1,e2,e3] i` |
| `p22w5_F` | :7987 | **坐标等距** `V3 ≃ₗᵢ[ℝ] V3`（`OrthonormalBasis.repr`） |
| `p22w5_v3_eq` | :7992 | `V3` 分量外延 |
| `p22w5_F_apply_apply` | :7995 | `(F x) i = x ⬝ᵥ e_i` |
| `p22w5_F_apply` | :8003 | `F x = toLp ![x·e1, x·e2, x·e3]` |
| `p22w5_ez` / `p22w5_F_e` / `p22w5_ez_apply` | :8015/:8017/:8023 | 标准单位向量与 `F e_i = ez_i` |
| `p22w5_F_axis` | :8027 | `F (c • e3) = c • ez 2`（轴对齐） |
| `p22w5_F_inner` / `_norm` / `_dist` | :8032/:8037/:8040 | 内积/范数/距离保持 |
| `p22w5_dropout_F` | :8044 | **`dropout3 (F x) = zOf e1 e2 x`**（桥的坐标接口） |

### 1.2 仿射标架转移（L1-b，Work.lean :8054–:8292）

`p22w5_aff F t x = F x + t`（`F` 任意线性等距、`t` 任意平移）：

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w5_aff` / `_injective` / `_surjective` / `affMap` | :8054–:8076 | 仿射双射 + `AffineMap` |
| `p22w5_aff_dot` / `dot_symm` / `dot_add` / `dot_sub` | :8078–:8095 | 半空间法向搬运的 dot 代数 |
| `p22w5_image_openSegment` / `convex_image` | :8097/:8102 | 开线段精确像 / 凸性 |
| **`p22w5_faceOf_image`** | :8106 | `FaceOf` 正向转移 |
| **`p22w5_affDim_image`** | :8120 | `affDim` 不变（`AffineMap.map_vectorSpan` + `finrank_map_eq`） |
| **`p22w5_image_halfspace`** | :8134 | 半空间像 = `{y | (F a)·y ≤ b + (F a)·t}` |
| `p22w5_image_sInter` | :8156 | `sInter` 与像交换（含空族分支） |
| **`p22w5_polyhedron_image`** | :8183 | `polyhedron` 正向转移（H-表示逐半空间搬运） |
| **`p22w5_isBounded_image`** | :8196 | 有界性转移 |
| `p22w5_aff_inv_comp` / `_comp_inv` / `image_aff_inv` / `_fwd` | :8209–:8230 | 逆映射恒等 |
| **`p22w5_facetOf_image`** | :8232 | `FacetOf` **双向** iff |
| **`p22w5_facet_ncard`** | :8250 | facet 族 `Finite ∧ ncard` 不变 |
| **`p22w5_convexHull_image`** | :8276 | `convexHull` 与像交换 |

### 1.3 平面投影：`polyhedron → polyhedronC`（L1-c，Work.lean :8294–:8490）

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w5_dot2_one` / `_neg_one` / `rho` / `dot_pad` / `rho_zero_iff` | :8294–:8319 | 平面法向 `ρ a = (a₀,a₁)` 与 `a·pad z = dot2 (ρ a) z` |
| `p22w5_dropout_inj_plane` / `dropout_sInter` | :8321/:8328 | `dropout` 在 `z=0` 平面上的单射 / `sInter` 交换 |
| **`p22w5_polyhedronC_of_polyhedron_plane`** | :8357 | `P ⊆ {z=0}` 且 `polyhedron P` ⇒ `polyhedronC (dropout '' P)`；**含 `ρ a = 0` 退化分支**（约束为 `univ` 则剔除、为 `∅` 则整体 `= ∅`，用 `{A,B}` 见证） |

### 1.4 `azim ↔ holArg` 桥（L1-d，Work.lean :8493–:8585）

| 声明 | 行 | 作用 |
|---|---|---|
| **`p22w5_holArg_pos_mul_exp`** | :8493 | `holArg (r * exp (θ i)) = θ`（`0<r`、`θ∈[0,2π)`）；复用现有 `p22_holArg_cos_sin`/`p22_cos_sin_eq`/`p22_holArg_nonneg`/`_lt_two_pi`，未复制 |
| **`p22w5_azim_eq_holArg`** | :8528 | `azim v w y1 y2 = holArg (zOf(y2-v)/zOf(y1-v))`（轴对齐标架 + 非零） |
| **`p22w5_azim_eq_holArg_dropout`** | :8562 | 目标形式：`azim u0 u1 y1 y2 = holArg (dropout(G y2) / dropout(G y1))`，`G = F(·-u0)` |

### 1.5 径向/球转移（L1-e，Work.lean :8587–:8633）

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w5_aff_dist` / `p22w5_aff_anchor` | :8587/:8594 | 仿射标架保持距离 / `G u0 = 0` |
| `p22w5_dot2_selfC` / **`p22w5_norm_pad`** | :8598/:8601 | `‖pad z‖ = ‖z‖` |
| **`p22w5_zOf_ne_zero_of_plane`** | :8607 | 平面内非顶点 ⇒ `zOf ≠ 0`（`u2 ≠ u0` 的桥前提） |

### 1.6 半径归一化层（L2，Work.lean :8637–:8870）

`EUSOTYP_simple` 是 `r : ℕ`（HOL 为实半径），故归约需把平面构型按正实数缩放：

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w5_scaleLin` / `_scaleEquiv` | :8637/:8644 | `z ↦ d * z`（`d : ℂ`）与其线性等价 |
| `p22w5_mul_dot2C` | :8658 | 实标量：`dot2 a (c•z) = c * dot2 a z` |
| `p22w5_image_sInter_inj` | :8666 | 双射下 `sInter` 与像交换（generic） |
| `p22w5_convex_mul_imageC` / `image_openSegment_mulC` | :8694/:8699 | 凸性 / 开线段像 |
| **`p22w5_faceOfC_mulC`** | :8703 | `faceOfC` 转移 |
| **`p22w5_affDimC_mulC`** | :8720 | `affDimC` 不变 |
| `p22w5_mulC_inv_comp` / `_comp_inv` / `image_mulC_inv` / `_fwd` | :8734–:8754 | 复合恒等 |
| **`p22w5_facetOfC_mulC`** | :8756 | `facetOfC` **双向** iff |
| `p22w5_mulC_injective` / `_surjective` | :8778/:8785 | 双射性 |
| **`p22w5_polyhedronC_scale`** | :8792 | `polyhedronC` 缩放转移：半空间**法向不变**、偏移 `b ↦ c*b`（无退化分支） |
| **`p22w5_facet_ncardC_scale`** | :8823 | facet 族 `Finite ∧ ncard` 缩放不变 |
| **`p22w5_isBoundedC_scale`** | :8854 | 有界性缩放不变 |

## 2. 新发现：`EUSOTYP_simple` 的半径类型 DEF-FIX

- HOL 源（本仓 `reference/flyspeck/text_formalization/packing/counting_spheres.hl:2112`）：
  `!(P s r n u2). (polyhedron P) /\ ... /\ (&0 < r) /\ ...`，`MP_TAC (... `r:real` ...)`
  （同文件 :2416 的调用点显式标注 `r:real`）。
- Lean（PA22:7907）：`theorem EUSOTYP_simple (P : Set ℂ) (s : Set (Set ℂ)) (r n : ℕ) (u2 : ℂ)`。
- `EUSOTYP_general`（PA22:7942）：`(r : ℝ)`，结论 `dist (g i) u0 = r`。

**结论**：`EUSOTYP_simple` 的冻结陈述**弱于** HOL（半径被限制为自然数），
`EUSOTYP_general` 不能直接 `SPECL` 它；即使选 `r' = ⌊r⌋` 也拿不到半径 `r` 的点。
补救路径只有一条（不改陈述的前提下）：**半径归一化** —— 把平面多边形按 `1/r`
缩放，使内切半径变成 `1 : ℕ`，调用 `EUSOTYP_simple (r := 1)`，再把输出的
`g,h` 按 `r` 放大回去。`azim`/`holArg` 的比值在缩放下不变，故桥不受影响。
本波已把该层（1.6 节）全部造好并审计通过。**建议**：下游若允许 DEF-FIX，
可考虑把 `EUSOTYP_simple` 的 `(r n : ℕ)` 修为 `(r : ℝ) (n : ℕ)`（需重跑其证明，
或按本 kit 的 L2 直接绕过）。

## 3. `EUSOTYP_general` 是否解锁

**kit 层面：是（两层缺口都已补齐）；证明层面：还差装配（~250–350 行胶水）。**
逐前提对照 `EUSOTYP_simple` 的入参（`P' := dropout3 '' (G '' P)`，
`G := p22w5_aff (p22w5_F hON) (-(p22w5_F hON u0))`）：

| `EUSOTYP_simple` 前提 | 供给件 |
|---|---|
| `polyhedronC P'` | `p22w5_polyhedronC_of_polyhedron_plane` + `p22w5_polyhedron_image`（`hPA`/`hA` 给 `P ⊆ A`，`p22w5_F_apply_apply` 给 `(G x)₂ = (x-u0)·e3`） |
| `Bornology.IsBounded P'` | `p22w5_isBounded_image`（+ 平面对 `dropout` 有界性） |
| `s = {c | facetOfC c P'}` / `hsize` | `p22w5_facet_ncard` + 既有 `pad2d3d_facet` |
| `0 < r`（归一化后 `r=1`） | L2 缩放：`p22w5_polyhedronC_scale` / `facetOfC` / `ncard` / `IsBounded` |
| `u2' ≠ 0` | `p22w5_zOf_ne_zero_of_plane` + `p22w5_dropout_F` |
| `∀ p2, ‖p2‖ < r → p2 ∈ P'` | `p22w5_aff_dist` + `p22w5_aff_anchor` + `p22w5_norm_pad` + `pad_in` |
| 结论回填（9 个合取） | `p22w5_azim_eq_holArg_dropout`（排序、半角、`< π`）+ `p22w5_aff_dot`/`p22w5_dot_symm`（正交）+ `p22w5_norm_pad`/`p22w5_aff_dist`（半径）+ L2 的反向缩放 |

装配的实质工作只有两类：(a) `G`/`G⁻¹` 与 `pad`/`dropout` 的逐点 bookkeeping；
(b) 9 个结论合取的逐项搬运。**没有新的数学缺口**。

## 4. 计数

| 指标 | 基线 `b6063c90` | 本波后 |
|---|---|---|
| PA22 文件 sha256 | `8346bcd1…e2c3` | `9ca10d5a…5e37`（Work.lean） |
| 行数 | 13,152 | 14,077 |
| own-sorry（`^\s+sorry\s*$`） | **17** | **17**（不变；本波不闭件） |
| 文件内裸 `grep -c sorry` | 26 | 26 |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0 |
| 新增声明 | — | 72（全 `private`、`p22w5_` 前缀） |
| 删除行 | — | **0**（`patch.diff` 925 insertions / 0 deletions） |
| 公理面（26 条代表件） | — | 全部 `[propext, choice, Quot.sound]` |

## 5. 剩余件与阻塞更新（3 件）

| 件 | 原阻塞（w4） | 本波后 |
|---|---|---|
| `EUSOTYP_general`（基线 :7942；Work.lean :8867） | 缺正交标架转移 kit | **kit 已齐（L1+L2）**；余装配 ~250–350 行；**并新增记录**：`EUSOTYP_simple` 半径 `ℕ` 的陈述级 DEF-FIX（§2） |
| `EUSOTYP2_general`（:9545→Work 内平移） | 传递 ← `EUSOTYP_general` | 仍为传递阻塞；`EUSOTYP_general` 一旦装配完，HOL :3482 的 `SPECL` 链可直接收口（前置 `RDISK_R`/`FCHANGED_AFFINE`/`affine_facet_hyper` 已绿） |
| `GOTCJAH` | 传递 ← `EUSOTYP2_general` | 同上；装配件 `gotcjah_sol_lemma`/`convex_sum_corollary`/`ORDER_AZIM_SUM2Pi`/`WEDGE_ORDER_DISJOINT`/`SOL_SUBSET` 均已绿 |

**其他链（无变化）**：`polyhedron_edge_sum` 需 fan 接线（`BIJ_FACET_HYPERFACE`/
`BIJ_DART_POLYEDGE` 在现桩下为假，`POLYHEDRON_TGJISOK` 空洞）；YSSKQOY 三条 +
`EXISTS_M_POLYHEDRON` 需 PA18 上游；8 条 stub-blocked 件需换桩；
`POLYHEDRON_FACET_SUM_4Pi` 需 ConformingAuto6 fan 接线。本波**未碰**这些。

## 6. 纪律与仓库状态

- 主仓 `lean/Kepler/Text/PackingAuto22.lean` **零改动**：`git status` 无该文件，
  sha256 仍为 `8346bcd1…e2c3`；`git diff b6063c90..HEAD --` 该文件为空
  （HEAD 已推进到 `20c8dd5a`，`patch.diff` 在其上 `git apply --check` 通过）。
- 施工全部在 `/tmp/pa22-affine-transfer-w1/`；并发 ≤ 2（`lake env lean` 串行）；
  未跑 `lake build` / `scripts/auto_gate.sh` / 地图仪器。
- 陈述逐字冻结；未新增 import；未使用 `axiom`/`sorry`/`admit`/`native_decide`；
  未删除任何 `sorry`；未消费任何仍-sorry 件。
- kit 内**没有**复制 PA22 已有的 `p22_holArg_cos_sin`/`p22_cos_sin_eq`/
  `p22_holArg_nonneg`/`p22_holArg_lt_two_pi`（桥直接复用它们；Dev 迭代期的临时
  副本已在拼接前删除）。

## 7. 下一波建议

1. **`pa22-eusotyp-assembly`**（单件，估 250–350 行）：按 §3 的对照表把
   `EUSOTYP_general` 的 `sorry` 换成装配证明（kit 已就位，含 L2；`r` 先归一化到 1
   再放大回填）。成功后 `EUSOTYP2_general`（HOL :3482）与 `GOTCJAH`（HOL :4377）
   可连收，预计 3 件一波，own-sorry 17 → 14。
2. 若要更彻底：评估 `EUSOTYP_simple` 半径 `ℕ` 的 DEF-FIX（改回实半径需重证其
   1200 行证明，或保留 L2 绕过）。
3. 其余链按 w4 §7 的建议不变。

## 8. 产物

目录 `~/c17_backup/lane_snapshots/pa22-affine-transfer-w1/`

- `patch.diff`（sha256 `06e37762…7f4`；相对 `b6063c90` 的 PA22，925 insertions /
  0 deletions；在当前 HEAD `20c8dd5a` 上 `git apply --check` 通过）
- `Work.lean`（sha256 `9ca10d5a…5e37`；`Base.lean` + kit，14077 行，
  `lake env lean` EXIT:0）
- `logs/compile_baseline.log`（基线 EXIT:0，1:44）
- `logs/compile_work.log`（Work.lean EXIT:0，1:40）
- `logs/compile_full.log`（Work2.lean = Work + 26 条 `#print axioms`，EXIT:0）
- `logs/axioms_w5.log`（26 条，全部标准三）
- `logs/apply_check.log`、`logs/sorry_counts.txt`
- 迭代日志：Dev.lean（kit 单文件可复现编译，含 dev-only 临时副本区，**不**进 patch）
