# PA22-EUSOTYP-ASSEMBLY w1 交付（`pa22-eusotyp-assembly-w1`）

## 一句话结论

在 HEAD `3ece5c55` 的 PA22（own-sorry **17**，文件 14,077 行，sha256
`9ca10d5a…5e37`）上把上一波（`pa22-affine-transfer-w1`）落库的 925 行
`p22w5_*` 标架转移 kit **装配成 `EUSOTYP_general`**：新增 7 条 `private`
`p22w6_*` bookkeeping 引理（81 行）+ 目标定理证明体（277 行），
**359 行纯增量 / 1 行删除（被替换的 `sorry`）**，零新增 import、零新增公理。
`EUSOTYP_general` 逐件 `#print axioms` = `[propext, choice, Quot.sound]`
（标准三，无 `sorryAx`），整文件独立编译 `EXIT:0`（1:51），
PA22 own-sorry **17 → 16**（裸 `grep sorry` 26 → 25）。

**同时推翻两个上游判断（重要，供编排者记账）**：

1. **`EUSOTYP2_general` 不是「投影/一行 SPECL」**。HOL `counting_spheres.hl:3411–3570`
   的证明是 ~160 行战术：构造 `u0 = (b/(v·v)) • v`、`u1 = u0 + v`、
   `u2 = u + ((b - u·v)/(v·v)) • v`，先证 `u0 ∈ rcone_gt 0 v t` 与
   `u0 ∈ affine hull c3`（需要 HOL `affine_facet_hyper` 的 **V3** 版；本仓只有
   ℂ 孪生件 `affine_facet_hyper`, PA22:722），再用 `FCHANGED_AFFINE` 得
   `u0 ∈ c3`，最后调 `EUSOTYP_general` 并做 10 个合取的逐一搬运
   （含 `cos (arcV 0 u0 w) = t ⇒ cos (arcV 0 v (g i)) = t`、`azim` 的
   base/axis 转移）。
2. **`GOTCJAH` 传递依赖 `EUSOTYP2_general`**：HOL `:4377` 显式
   `MP_TAC (ISPECL [...] EUSOTYP2_general)`，因此 `GOTCJAH` 在
   `EUSOTYP2_general` 落地前不可装配（HOL 证明 189 行，还依赖
   `gotcjah_prep`）。

本波据此**只闭 `EUSOTYP_general` 一件**（诚实止损），把 `EUSOTYP2_general`
的**已起草资产 + 精确阻塞点**写进 `WORKORDER-w6.md`（含本波实测到的 3 类编译
报错，下一波可直接续）。

## 1. 本波新增（全部 `private`、`p22w6_` 前缀，插在 `EUSOTYP_general` 之前）

位置：`lean/Kepler/Text/PackingAuto22.lean` Work.lean 行 **8866–8946**（81 行，
7 条），全部在 w5 kit 之后、`EUSOTYP_general` docstring 之前。

| 声明 | 行 | 作用 |
|---|---|---|
| `p22w6_aff_apply` | :8875 | `p22w5_aff F (-(F u0)) x = F (x - u0)`（定心标架写成差） |
| `p22w6_second_eq_dot` | :8881 | 标架第二坐标 `(F x)₂ = x ⬝ᵥ e3` |
| `p22w6_zOf_F_symm_pad` | :8887 | `zOf e1 e2 (F⁻¹ (pad z)) = z`（平面嵌入的左逆） |
| `p22w6_dot_F_symm_pad_e3` | :8896 | `F⁻¹(pad z) ⊥ e3`（用 `rho (ez 2) = 0`） |
| `p22w6_zOf_inj` | :8913 | `zOf e1 e2` 在 `e3` 正交平面上单射（`on3_expand`） |
| `p22w6_F_symm_pad_zOf` | :8933 | `F⁻¹ (pad (zOf x)) = x`（`x ⊥ e3`） |
| `p22w6_dot2_smul_left` | :8939 | `dot2 ((c:ℂ)*a) z = c * dot2 a z`（第一参数实缩放） |

**未复制**任何既有引理：`p22_holArg_cos_sin` / `p22_cos_sin_eq` /
`p22_holArg_nonneg` / `p22_holArg_lt_two_pi` / `pad2d3d_*` /
`p22_facetOfC_of_FacetOf` / `p22_FacetOf_of_facetOfC` / `pad2d3d_facet` /
`FCHANGED_AFFINE` 等全部直接复用。

## 2. `EUSOTYP_general` 装配结构（Work.lean :8947–:9247，301 行 = docstring 1 + 陈述 23 + 证明 277）

陈述**逐字未改**（`cmp` 见 §6；与 `3ece5c55` 的 24 行切片 byte-for-byte
相同）。证明按 14 个编号段组织：

| 段 | 内容 | 消费的 kit 件 |
|---|---|---|
| 1–2 | 由 `¬ u1 = u0` 造右手 ON 标架 `e1 e2 e3`（`e3 ∥ u1-u0`）；`A` 是 `⊥ e3` 的平面 | `exists_on3_eq_smul` |
| 3 | 定心标架 `G x = F x - F u0`；`G` 在 `A` 上第二坐标为 0 | `p22w5_aff_anchor` + 新 `p22w6_*` |
| 4 | `P' = dropout (G '' P)`（ℂ 平面多边形）、`P'' = (1/r) • P'`（半径归一化） | `p22w5_polyhedronC_of_polyhedron_plane`、`p22w5_polyhedronC_scale` |
| 5 | `P''` 有界 | `p22w5_isBounded_image`、`p22w5_isBoundedC_scale`（+ 平面上 `‖dropout u‖ = ‖u‖`） |
| 6 | facet 族基数不变 | `p22w5_facet_ncard` → `pad2d3d_facet` → `p22w5_facet_ncardC_scale` |
| 7 | 参考射线 `u2'' = (1/r) · dropout (G u2)`（**随半径一起缩放**，使比值免缩放引理） | `p22w5_zOf_ne_zero_of_plane` |
| 8 | 归一化后的半径假设 `∀ p2, ‖p2‖ < 1 → p2 ∈ P''` | `hrad` + `p22w5_norm_pad` + `pad2d3d_dropout` |
| 9 | 调 `EUSOTYP_simple`（`r := 1 : ℕ`） | 既有 `EUSOTYP_simple` |
| 10 | 平面逆映射 `H z = F⁻¹(pad z) + u0` 与两个往返恒等式 `G(H z) = pad z`、`H(dropout(G v)) = v` | 新 `p22w6_F_symm_pad_zOf` |
| 11 | `azim ↔ holArg` 桥：`azim u0 u1 (H(s·a)) (H(s·b)) = holArg (b/a)` | `p22w5_azim_eq_holArg_dropout` |
| 12–13 | 缠绕点 `i+1 = n+1` 的索引记账；`dist`/范数/点积/非零的逐点搬运 | 新 `p22w6_dot2_smul_left` |
| 14 | 10 个合取逐项装配 | 上述全部 |

**关键设计点**：`EUSOTYP_simple` 的半径是 `ℕ`（陈述级 DEF-FIX，冻结），证明
先把 `P` 在 ℂ 平面上按 `1/r` 归一化（`p22w5_polyhedronC_scale` /
`facet_ncardC_scale` / `isBoundedC_scale`），以 `r := 1` 调 `EUSOTYP_simple`；
因为**参考射线 `u2''` 与产出点都乘同一个 `r`**，桥里的复数比
`(r·g')/(r·u2'')` 与 `g'/u2''` 逐字相同，**因此不需要额外的 `holArg` 正实缩放
引理**（w5 建议的写法可以再省一条引理）。

## 3. 计数

| 指标 | 基线 `3ece5c55` | 本波后 |
|---|---|---|
| PA22 文件 sha256 | `9ca10d5a…5e37` | `1397802c…85ed0` |
| 行数 | 14,077 | 14,434（+357 净） |
| own-sorry（`^\s+sorry\s*$`） | **17** | **16** |
| 文件内裸 `grep -c sorry` | 26 | 25 |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0 |
| 新增声明 | — | 7（全 `private` `p22w6_` 前缀） |
| `patch.diff` | — | **358 insertions / 1 deletion** |
| 公理面 | — | `EUSOTYP_general` = `[propext, choice, Quot.sound]` |

## 4. `EUSOTYP2_general` / `GOTCJAH`：本波判定与已起草资产

### 4.1 `EUSOTYP2_general`（PA22:10470）— 未闭，**不是一行**

判定依据（本波实证）：

- HOL 证明 `counting_spheres.hl:3411–3570` 共 ~160 行，核心步骤：
  `u0 := (b/(v·v))•v`；`u1 := u0 + v`；`u2 := u + ((b - u·v)/(v·v))•v`；
  `u0 ∈ rcone_gt 0 v t`（模长/点积计算）；`u0 ∈ affine hull c3`
  （HOL `affine_facet_hyper`, `:320`）；`FCHANGED_AFFINE` ⇒ `u0 ∈ c3`；
  `RDISK_R` 给半径 `r` 与 `cos (arcV 0 u0 w) = t`；再 `SPECL EUSOTYP_general`；
  最后把 10 个合取逐项搬运回 `(0, v)` 基。
- 本仓**缺** `affine_facet_hyper` 的 **V3** 版（只有 ℂ 版，PA22:722）。
  本波已起草其所需的最弱形式（`p22w7_mem_affineSpan_of_mem_hyperplane`，
  40 行，用 `p22w1_facet_affDim_2` + `affDim_hyperplane` + 仿射子空间
  维数相等的方向论证），**并已定位唯一编译问题**：`affDim_hyperplane` 的
  集合写作 `{x | v ⬝ᵥ x = b}`（法向在前），与目标集合
  `{p | p ⬝ᵥ v = b}` 只差 `dotProduct_comm`，需要先 `show` 换序再 `rw [affDim]`。
- 本仓**缺** `azim` 的「沿轴平移单个点」不变性：`p22_azim_axis_shift`
  （PA22:10388）只给**两点同时**平移。本波已起草 4 条补件
  （`p22w7_azimSpec_base_shift` / `p22w7_azim_base_shift` /
  `p22w7_azimSpec_pt_shift` / `p22w7_azim_pt_shift`，96 行，复用
  `p22_collinear3_axis_shift` 与 AzimSpec 的 `h1`/`h2` 吸收平移），
  **已定位编译问题**：`AzimSpec` 展开后 `w1 - v` 里的 `(a - 0)` 需要先用
  `simp only [sub_zero] at hp`（单独一行）归一化，`rw [sub_zero] at hp ⊢`
  实测不会重写假设。
- **声明顺序硬阻塞**：装配需要的 `rcone_def_alt`（PA22:11602）与
  `p22_arcV_eq_angle` / `arcV` 相关件（PA22:11637+）**声明在
  `EUSOTYP2_general`（:10470）之后**。要么在 `EUSOTYP2_general` 之前加两条
  `private` 本地副本（`rconeGt 0 v t` 的 `rcone_def_alt` 4 行；`arcV 0 p v` ↔
  `InnerProductGeometry.angle` 4 行），要么调整声明顺序（不建议：会放大 diff）。
- **心跳风险**：起草版在 `azim` 转移的 `rw` 链上触发 2 次
  `maxHeartbeats 5000000` 超时（Work3.lean:10927–10950），需要给该定理
  局部 `set_option maxHeartbeats` 或改用 `have` 分步 + `exact`。

结论：这是**独立的 250–350 行装配件**（另有 ~140 行前置 glue），不是
「投影/一行」。本波按「不许搬债 / 不许造边」原则**不提交半成品**；
`/tmp/pa22-eusotyp-assembly-w1/w7_helpers.txt`（136 行）与 `w7_body.txt`
（~250 行）是可直接续写的草稿（见 `WORKORDER-w6.md` §2）。

### 4.2 `GOTCJAH`（PA22:11593）— 传递阻塞

HOL `:4377` `MP_TAC (ISPECL [...] EUSOTYP2_general)` 是硬依赖；
`gotcjah_prep`（HOL `:4300` 附近）亦为前置。本波未动。
（`gotcjah_sol_lemma` / `gotcjah_sol_half` 已于 `b6063c90` 闭。）

## 5. 纪律与仓库状态

- 主仓 `lean/Kepler/Text/PackingAuto22.lean` **零改动**：`git status --porcelain`
  为空，sha256 仍 `9ca10d5a…5e37`；本波全部施工在
  `/tmp/pa22-eusotyp-assembly-w1/`。
- `patch.diff` 相对 `3ece5c55`，在当前 HEAD `8a91eaaa` 上
  `git apply --check` 通过；在一份干净 `Base.lean` 上 `git apply -p1` 后
  与 `Work.lean` **逐字节相同**（sha256 同为 `1397802c…85ed0`）。
- 只用独立 `nice -n 19 lake env lean`（并发 ≤ 2，串行）；未跑 `lake build` /
  `scripts/auto_gate.sh` / 地图仪器。
- 陈述逐字冻结；未新增 import；未用 `axiom`/`sorry`/`admit`/`native_decide`；
  未删除任何既有 `sorry`（唯一删除行 = `EUSOTYP_general` 的 `sorry`，即本波目标）；
  未消费任何仍-sorry 声明。
- `EUSOTYP_general` 用到的全部既有件均非 sorry：
  `EUSOTYP_simple`（b6063c90 已闭）、`pad2d3d_facet`、`p22w5_*`（w5 已审计）、
  `exists_on3_eq_smul`、`on3_expand`、`azim_master`（Geom 层）。

## 6. 产物清单（本目录）

- `patch.diff` — 相对 `3ece5c55` 的 PA22（358 insertions / 1 deletion）
- `DELIVERY.md` — 本文件
- `WORKORDER-w6.md` — 下一波工单（含 `EUSOTYP2_general` 草稿与实测报错）
- `Work.lean` — 基线 + 本波增量（14,434 行，sha256 `1397802c…85ed0`）
- `logs/compile_baseline.log` — `Base.lean` 独立编译（`EXIT:0`）
- `logs/compile_work.log` — `Work.lean` 独立整文件编译（`EXIT:0`，1:51）
- `logs/compile_full.log` — `Work2.lean`（= Work + `#print axioms`）`EXIT:0`，
  末行 `'Kepler.Text.EUSOTYP_general' depends on axioms: [propext, choice, Quot.sound]`
- `logs/statement_cmp.txt` — 陈述切片 `cmp`（`EUSOTYP_general` 24 行、
  `EUSOTYP_simple` 28 行，均 byte-for-byte 相同）+ 计数 + sha256
- `logs/dev*.log` — 装配迭代日志（Dev1–Dev4 + axiom）
- `logs/w3_1.log` — `EUSOTYP2_general` 尝试的编译诊断（4.1 节依据）
- 草稿（**不进 patch**）：`w7_helpers.txt`、`w7_body.txt`、`Work3.lean`

## 7. 下一波建议

1. **`pa22-eusotyp2-assembly-w1`**（单件，估 300–400 行）：按
   `WORKORDER-w6.md` §2 续写 `EUSOTYP2_general`。
2. `GOTCJAH` 顺延到 `EUSOTYP2_general` 之后（HOL 189 行，另有
   `gotcjah_prep` 前置；其余装配件已绿）。
3. 其余链按 w4 §7 / w5 §5 不变（`polyhedron_edge_sum` 需 fan 接线、
   YSSKQOY 三条 + `EXISTS_M_POLYHEDRON` 需 PA18 上游、8 条 stub-blocked 件
   需换桩、`POLYHEDRON_FACET_SUM_4Pi` 需 ConformingAuto6 fan 接线）。
