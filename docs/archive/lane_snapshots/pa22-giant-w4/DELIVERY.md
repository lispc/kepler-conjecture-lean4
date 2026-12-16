# PA22-GIANT w4 交付（`pa22-giant-w4`，A 队）

## 一句话结论

在 HEAD `02369c06` 的 PA22（own-sorry **19**，文件 12,119 行）上，按 GOTCJAH 链
依赖序完成 **2/5 件**：`gotcjah_sol_half`、`gotcjah_sol_lemma` 真证关闭
（`#print axioms` 恰为标准三，无 `sorryAx`）；并一并清掉链上两处 DEF-FIX
`POLYSORT_BIJ2`、`EUSOTYP_simple`（同样真证、标准三，计入本波）。第一件
`EUSOTYP_general` **未闭**：其 HOL 证明用 `GEOM_ORIGIN_TAC` +
`GEOM_BASIS_MULTIPLE_TAC` + `PAD2D3D_TAC` 把 `EUSOTYP_simple` 搬到任意 facet
平面，而 PA22 导入闭包内只有 `z = 0` 平面的 `pad2d3d` facet 转移，缺一般
仿射等距（正交标架）下的 **polyhedron / facet / affDim / ncard 转移**与
**azim↔holArg 桥**；这是新的接线缺口，不是三处 DEF-FIX 的问题。
`EUSOTYP2_general` 与 `GOTCJAH` 传递阻塞（前者 HOL 直接 `SPECL ... EUSOTYP_general`，
后者直接 `SPECL ... EUSOTYP2_general`）。

own-sorry **19 → 17**；裸 `grep -c sorry` **30 → 26**；DEF-FIX sorry **3 → 1**
（余 `insert_v`，经核实不在五件证明路径上）。全文件独立编译 `EXIT:0`；
`patch.diff` 在 `02369c06` 上 `git apply --check` 通过、并精确复现 `Work.lean`；
删除面恰为 4 行 `sorry`（无陈述/docstring 改动）。

## 1. 逐件清单

| # | 声明 | Work.lean 行 | 状态 | 证明要点 | 公理面 |
|---|---|---|---|---|---|
| 1 | `EUSOTYP_general` | :7942 | **BLOCKED**（非 DEF-FIX；缺仿射等距转移 kit，见 §3.1） | HOL 走 `EUSOTYP_simple` + 平移/正交标架/`pad2d3d` 归约；PA22 无该归约层 | — |
| 2 | `EUSOTYP2_general` | :9545 | **BLOCKED**（传递：HOL :3482 直接 `SPECL ... EUSOTYP_general`） | 其余前置（`RDISK_R`/`FCHANGED_AFFINE`/`affine_facet_hyper`/`sloc2_ortho` 等）已绿 | — |
| 3 | `gotcjah_sol_half` | :9980 | **CLOSED** | 由 `azim∈{0,π}`（复刻 Planarity 的 `azim_eq_0_or_pi_of_coplanar`）+ `azim_dihv_same/compl` 得 `¬Coplanar`；`CONE0_FCHANGED_SCALE` 给 `X⊆W`；`OPEN_AFF_GT_1_3` 给可测；`AFF_GT_1_3` 系数给出正锥对正数乘封闭（radialNorm）；`sol_spec` + **`Geom.SolidAngle.volume_solid_triangle`** + `dih_dot` + `sloc2_ortho` + `arcsin = π/2 - arccos` 计算 `sol`。**不消费** false-under-stub 的 `vol_solid_triangle_ortho` | propext, Classical.choice, Quot.sound |
| 4 | `gotcjah_sol_lemma` | :10195 | **CLOSED** | `azim_dihv_same` 把两半的 `azim` 化为 `dihV = bet`；`azim(w0,w2)=0` 退化支取 `X=∅`（`sol ∅ = 0`）；非退化支两次 `gotcjah_sol_half`，`X=X₁∪X₂`，`WEDGE_SPLIT` 给大楔形包含与两半不交，`sol` 可加（新私件）与 radial 并封闭收口 | propext, Classical.choice, Quot.sound |
| 5 | `GOTCJAH` | :10668 | **BLOCKED**（传递：HOL :4377 `EUSOTYP2_general`；`:4394` 的 `gotcjah_sol_lemma` 本波已绿） | 装配套件（`convex_sum_corollary`/`ORDER_AZIM_SUM2Pi`/`WEDGE_ORDER_DISJOINT`/`SOL_SUBSET`）均已在文件内绿 | — |

本波额外关闭的 DEF-FIX（计入）：

| 声明 | Work.lean 行 | 证明要点 | 公理面 |
|---|---|---|---|
| `POLYSORT_BIJ2` | :7355 | 用 `p22_enum_sorted` 对 `holArg(â c / u)` 排序（单射性走 `poly_sort_antisym`）；`ARG_ORDER` 给循环不等式；`facet_arg_lt_pi` + 反证给每个相邻比值 `< π` | 标准三 |
| `EUSOTYP_simple` | :7907 | 取 `g = r • facet_rep_a ∘ f`、`h = bisector_point`；`POLYSORT_BIJ2` 定 `f`；`bisector_point_props` 给 `h` 的范数与角度；新 dot2 极坐标 kit 给两条正交；`1<n` 由最小半空间表示抽一个 facet + `facet_arg_lt_pi` 反证（facet 存在性用 `p22_minrep_skolem` + `facetOfCPolyhedronExplicit`） | 标准三 |

新增私件（全 `private`、`p22w4_` 前缀、全库无撞名；共 19 条）：
平面 kit `p22w4_holArg_real_mul/smul`、`p22w4_dot2_smul_smul/cosI/polar/eq_norm_sq`、
`p22w4_facet_exists_planar`、`p22w4_cos_diff_of_holArg_div(_symm)`、
`p22w4_EUSOTYP_simple_set`（Set.Icc 核，公开定理用 `simpa` 转 `Finset.Icc`）；
V3 kit `p22w4_cexp_sin_im`、`p22w4_exists_combo_of_mem_affineSpan3`、
`p22w4_complex_mul_of_span_two`、`p22w4_azim_eq_0_or_pi_of_coplanar`、
`p22w4_dihV_mem_Icc`、`p22w4_notCoplanar_of_orth`、
`p22w4_radial_union`、`p22w4_sol_empty`、`p22w4_sol_disjoint_union`。
后四条 `azim`/`sol` kit 从 `Planarity.lean`/`ConformingAuto5.lean` 的**已证**
私有件逐字复刻改名（不从主仓 import 走私）；`volume`/`Measure.real_def`/
`measureReal_union` 由新增的一行 `open Complex MeasureTheory` 引入，未加 import。

## 2. 三处 DEF-FIX 的判定结论

| DEF-FIX | 是否在本波证明路径上 | 能否在 PA22 内真证 | 结论 |
|---|---|---|---|
| `insert_v`（:1980） | **否**。`EUSOTYP_simple` 只用 `bisector_point_exists`；其 SF30 refill 已把 `insert_v` 的核心（`POLYHEDRON_MEMBER` + 逐 facet `dot2` 界）内联，并明确不依赖 `insert_v`。`gotcjah_sol_half/lemma` 也不经过它 | —（未尝试改陈述） | **离路径，保持原 sorry 不动**；无需 DEF-FIX |
| `POLYSORT_BIJ2`（:7355） | **是**。`EUSOTYP_simple` 的 `f` 来自它，故在 `EUSOTYP_general`→`EUSOTYP2_general`→`GOTCJAH` 链上 | **能**。在既有 `holArg` 冻结陈述下真证（见 §1 表） | **已闭**（标准三），无陈述/定义改动 |
| `EUSOTYP_simple`（:7907） | **是**。HOL `EUSOTYP_general` 的 `PAD2D3D_TAC` 后直接调用它 | **能**。在既有 `holArg` 冻结陈述下真证（见 §1 表） | **已闭**（标准三），无陈述/定义改动 |

**结论**：三处 DEF-FIX 均**不需要**改陈述/定义。两处在链上且已真证关闭；
`insert_v` 不在本波任何证明路径上，保持原状。`EUSOTYP_general` 的剩余阻塞
与这三处无关，见下节。

## 3. 未闭件与如实标记（3）

### 3.1 `EUSOTYP_general`（:7942）— 缺仿射等距转移层，BLOCKED

- HOL 证明（counting_spheres.hl:2336）路线：`GEOM_ORIGIN_TAC u0` 把 `u0`
  平移到 0 → `GEOM_BASIS_MULTIPLE_TAC 3 u1` 把轴转到第三基向量 →
  `A = {v | v$3 = 0}` → `PAD2D3D_TAC` 投影到 `real^2` → 调用
  `EUSOTYP_simple`（:2416）→ `pad2d3d` 回填。
- Lean 侧现状：`pad2d3d` 的 facet 转移（`p22_facetOfC_of_FacetOf` /
  `p22_FacetOf_of_facetOfC` / `pad2d3d_facet`）**只对 `z = 0` 平面**成立；
  导入闭包内没有 `POLYHEDRON_LINEAR_IMAGE` / `FACET_OF_LINEAR_IMAGE` 的
  一般版本。要把任意平面 `A = {v | (v-u0)·(u1-u0)=0}` 归约到 `z = 0`，
  需要新 kit：
  1. 由 `exists_on3_eq_smul (u1-u0)` 构造右手正交标架 `e1,e2,e3` 与坐标
     线性等距 `C(x) = (x·e1, x·e2, x·e3)`（`on3_expand`/`on3_axis_change` 可用）；
  2. `polyhedron` / `FaceOf` / `FacetOf` / `affDim` / `ncard` 在线性等距下的
     双向转移（含半空间 `{x | a·x ≤ b}` 限制到 `A` 后退化为 ℂ 半空间的
     `a' = C(a)`，以及 `a' = 0` 的退化约束处理）；
  3. `azim u0 u1` 与 ℂ 侧 `holArg` 的桥（`AZIM_ARG` 未移植）。
- 估计新增 400–600 行；建议单开 `pa22-affine-transfer` 车道先落地 1–3，
  再回填本件。**本波不做伪证、不消费任何仍-sorry 件**；`EUSOTYP_general`
  的 `sorry` 原样保留。

### 3.2 `EUSOTYP2_general`（:9545）— 传递阻塞

- HOL 证明（:3411）在建立 `u0/u1/u2`、`RDISK_R`、`FCHANGED_AFFINE`、
  `affine_facet_hyper` 等前置后，:3482 `MP_TAC (ISPECL [...] EUSOTYP_general)`。
- Lean 侧这些前置均已绿（`RDISK_R`:7960 前、`FCHANGED_AFFINE`、`affine_facet_hyper` 等），
  唯一缺口是 `EUSOTYP_general`。本件 `sorry` 保留。

### 3.3 `GOTCJAH`（:10668）— 传递阻塞

- HOL 证明（:4366）在 `gotcjah_prep` 后 :4377 调 `EUSOTYP2_general`，
  :4394 调 `gotcjah_sol_lemma`（本波已绿），其余装配件
  `convex_sum_corollary`（:9587 区域）、`ORDER_AZIM_SUM2Pi`、
  `WEDGE_ORDER_DISJOINT`、`SOL_SUBSET` 均已在文件内为真证。
- 因此本件在 `EUSOTYP2_general` 解锁后即可按 HOL 原链收口（预计 200–300 行装配）；
  本波 `sorry` 保留。

## 4. 计数

| 指标 | 基线 `02369c06` | 本波后 |
|---|---|---|
| PA22 文件 sha256 | `0f88e255…4754` | `8346bcd1…e2c3` |
| 行数 | 12,119 | 13,152 |
| own-sorry（`^\s+sorry\s*$` 口径） | 19 | **17** |
| 文件内裸 `grep -c sorry` | 30 | **26** |
| DEF-FIX `sorry` 行 | 3（`insert_v`/`POLYSORT_BIJ2`/`EUSOTYP_simple`） | **1**（`insert_v`） |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0 |
| 新增私件 | — | 19（全 `p22w4_` 前缀） |
| `patch.diff` | — | 1037 insertions / 4 deletions |

交付时主仓 HEAD 已被其他车道推进到 `3b072604`，但
`lean/Kepler/Text/PackingAuto22.lean` 的 sha256 仍为 `0f88e255…4754`
（`git diff 02369c06..HEAD --` 该文件为空），`patch.diff` 在该 HEAD 上
再次 `git apply --check` 通过。

4 行删除逐行为 `POLYSORT_BIJ2`、`EUSOTYP_simple`、`gotcjah_sol_half`、
`gotcjah_sol_lemma` 的 `sorry`；无陈述/docstring 改动。`git apply --stat`
与逐行删除清单见 `logs/apply_check.log`。

## 5. 验收命令与日志

- 基线：`nice -n 19 lake env lean /tmp/pa22-giant-w4/Work.lean` →
  `logs/compile_baseline.log`，EXIT:0（约 1:55）。
- 最终：`nice -n 19 lake env lean /tmp/pa22-giant-w4/Work2.lean` →
  `logs/compile_full.log`，EXIT:0（约 1:55）。
- olean/axioms：`lake env lean -R /tmp/pa22-giant-w4 -o Work2.olean Work2.lean`
  → `logs/compile_olean.log`，EXIT:0；
  `#print axioms` 四条 → `logs/axioms_w4.log`：

```
'Kepler.Text.POLYSORT_BIJ2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.EUSOTYP_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.gotcjah_sol_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.gotcjah_sol_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `git apply --check` + 复现：`logs/apply_check.log`，EXIT:0；临时副本
  `git apply patch.diff` 后与 `Work.lean` 逐字节相同。
- 逐件开发在 `Work2` 之前的增量模块（Base0/W1/W2/W3/BaseHS/W4/W5/W6）中完成；
  每件均独立 `#print axioms` 验收后才拼接，拼接后再次整文件编译与复核。

## 6. 纪律与仓库状态

- 主仓 `lean/Kepler/Text/PackingAuto22.lean` 零改动（本 lane 未写主仓；
  当前 `git status` 只出现其他车道的 `M lean/Kepler/Text/LocalAuto16.lean`）。
- 施工全部在 `/tmp/pa22-giant-w4/`；产物在
  `~/c17_backup/lane_snapshots/pa22-giant-w4/`。
- 未跑 `lake build`、`scripts/auto_gate.sh`、官方地图仪器；只跑独立
  `nice -n 19 lake env lean`（本 lane 并发 ≤2）。
- 陈述逐字冻结；未新增 import；未消费任何仍-sorry 件；
  未使用 `axiom`/`sorry`/`admit`/`native_decide` 造边。

## 7. 下一波（w5）建议

1. **新开 `pa22-affine-transfer`**：按 §3.1 的三项 kit（正交标架坐标等距、
   polyhedron/facet/affDim/ncard 转移、`azim`↔`holArg` 桥）落地后，
   `EUSOTYP_general`（1 件）可直接按 HOL 归约收口；随后
   `EUSOTYP2_general`（HOL :3482）与 `GOTCJAH`（HOL :4377 装配）两件可连收，
   预计 3 件一波。
2. `polyhedron_edge_sum`：仍需 fan 接线 / polyhedron Euler 公式（`BIJ_FACET_HYPERFACE`/
   `BIJ_DART_POLYEDGE` 在现桩下为假，`POLYHEDRON_TGJISOK` 空洞）。
3. YSSKQOY 三条 + `EXISTS_M_POLYHEDRON`：先清 PA18 上游 5 处 sorry（跨车道）。
4. 8 条 stub-blocked 件：必须先换桩（`pa22-stub-wiring`），不得再证。
5. `POLYHEDRON_FACET_SUM_4Pi`：fan lane（ConformingAuto6 接线）。

## 8. 产物路径

`~/c17_backup/lane_snapshots/pa22-giant-w4/`

- `Work.lean`（sha256 `8346bcd1b483f8a77a1c9a55063819b5e1ddd017ffb2c31702dd4fb3a0eae2c3`）
- `patch.diff`（sha256 `586947908f5f5d1738383f07c932c8ee673a2f7fc9d41549975b8703e6244fab`；
  在 `02369c06` 的 PA22 文件上 `git apply --check` 通过）
- `logs/compile_baseline.log`、`logs/compile_full.log`、`logs/compile_olean.log`、
  `logs/axioms_w4.log`、`logs/apply_check.log`、`logs/sorry_warnings.txt`
  （+ `.time` 计时）
