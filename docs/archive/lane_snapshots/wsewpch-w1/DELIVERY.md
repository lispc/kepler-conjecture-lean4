# WSEWPCH W1 波交付（LA7 纯几何，LocalAuto7.lean）— 2026-10-23

Lane BN 填证波。工作区 /tmp/p4pR（基线 HEAD 46123716 ≥ 5c629563 ✓），lane 文件唯一
`lean/Kepler/Text/LocalAuto7.lean`，纯追加 + sorry 消费（git diff：+823/−11，11 删 = 10 条
sorry 行 + 1 处 docstring 复制事故的净修复）。

## 1. 闭合件清单（10 枚，LA7 对应桩 sorry 全部消费，逐条 = HOL 对位）

| # | 定理 | HOL 锚 | 证法摘要 |
|---|---|---|---|
| 1 | `ORDER_AZIM_SUM2Pi_0` | polar_fan.hl:488 | PA25:10090 ORDER_AZIM_SUM2Pi0 的 n↦n+1 平移移植；料 = PA18 公开件 `AZIM_BASE_SHIFT_LE` + `azim_compl` + 望远镜归纳（Ico 0 (n+1) = range (n+1) 换形） |
| 2 | `SIN_AZIM_MUTUAL_CROSS` | polar_fan.hl:532 | Planarity 公开件 `JBDNJJB`（sin(azim 0 u v w) = t·((u×v)·w), t>0）+ 退化分支（Collinear3 0 u v ∨ 0 u w → azim = 0 且 cross = 0，分量式叉积恒等式）+ 五个 iff 的符号推理（mul_neg_iff/mul_pos_iff/mul_eq_zero） |
| 3 | `CROSS_POSITIVE_MULTIPLE_AZIM_AXIS` | polar_fan.hl:541 | BAC-CAB（`cross_cross_eq_smul_sub_smul'`）+ x⊥y, x⊥z ⟹ x×(y×z)=0 ⟹ 线性相关（`crossProduct_ne_zero_iff_linearIndependent` + `LinearIndependent.pair_iff'`）⟹ cross3 y z = c•x；c>0 由 JBDNJJB + `triple_product_permutation`（混合积轮换）+ div-链 |
| 4 | `CROSS_POSITIVE_MULTIPLE_AZIM_AXIS_ALT` | polar_fan.hl:557 | 由 3 件 smul 换算（a⁻¹ 系数），5 行 |
| 5 | `AFF_GE_SCALE_LEMMA` | polar_fan.hl:102 | 自建锥 kit `p7w_affGe_pair_extract0/intro0`（apex-0、p,q≠0 版非负系数分解）+ 系数重参数化（smul_smul + div_mul_cancel₀） |
| 6 | `AZIM_SAME_WITHIN_AFF_GE` | polar_fan.hl:120 | 锥提取（general-apex kit）+ n>0（¬Collinear3 a u v 消 n=0）+ `affGt_pair_iff` 给 v ∈ affGt {a,u} {w} + `azim_compl`×2 + `azim_eq_azim_iff_alt` |
| 7 | `AZIM_SAME_WITHIN_AFF_GE_ALT` | polar_fan.hl:148 | 同上，w ∈ affGt {a,u} {v}（系数 1/n, -m/n，除法经 `smul_right_injective V3` n-缩放消除）+ `azim_eq_azim_iff` |
| 8 | `COLLINEAR_WITHIN_AFF_GE_COLLINEAR` | polar_fan.hl:161 | 锥提取按 (m,n,c) 分派：w=a/v=a 退化件（p7w_col_131/112）、u=a 双点集内联提取、一般情形 c≠0 + `collinear3_iff_smul` + `p7w_col_swap`（后两点交换）|
| 9 | `AFFINE_HULL_3_GENERATED` | polar_fan.hl:46 | 纯 Mathlib：vectorSpan s ≤ span(range ![v-u,w-u])（`vectorSpan_eq_span_vsub_set_right`）+ `finrank_range_le_card` ≤ 2 + ¬Collinear ⟹ finrank ≥ 2（`collinear_iff_finrank_le_one`）+ `Submodule.eq_of_le_of_finrank_eq` + `AffineSubspace.eq_of_direction_eq_of_nonempty_of_le` |
| 10 | `COLLINEAR_AZIM_0_OR_PI` | polar_fan.hl:63 | 退化分支直接 azim=0（Lean azim 定义）；非退化：w-u = c•(v-u)；c>0 → azim_eq_zero_iff + affGt_pair_iff（系数 1/c）；c<0 → 自建平移不变 kit（`p7w_azim_translate`，经 AzimSpec 逐字重排）+ `JBDNJJB` + `p7w_azim_sin_zero`（sin=0 ⟹ {0,π}）+ azim=0 排除（affGt 系数联立 (1-c'c)•(v-u) = h•(e-u)，h=0 给 c'=1/c<0 矛盾、h≠0 给共线矛盾）|

**LA7 文件级 sorry：34 → 24（下降 10）。** `lake build Kepler.Text.LocalAuto7` 自然退出
EXIT=0、0 error；上列 10 件 `#print axioms` 全部 = [propext, Classical.choice, Quot.sound]
（标准三；审计经未跟踪 scratch 模块 Kepler.Text.W1Scratch 完成后已删除）。

## 2. 三分类

- **机械可填已闭**：上表 10 枚。
- **卡点跳过（2 枚，路线已写入原位注记）**：
  - `UNION_AFF_GE_1_2`（HOL 53 行）——⊇ 方向 (m,n) 三分 + 除法消除套路已完整写入原位
    W1 注记（⊆ 方向已在本波验过 module 收口），下一波按注记直接施工，预计 100-150 行；
  - `ANGLES_ADD_AFF_GE`（HOL 28 行，卡 Mathlib `ANGLES_ADD_BETWEEN` 对位）——路线写入
    原位注记：affGt 分量 r,s>0、x' := u+(r+s)⁻¹(x-u) 严格内分点（Sbtw ℝ v x' w）、
    `angle_smul_right_of_pos`/`angle_smul_left_of_pos` + `angle_add_angle_eq_of_sbtw`；
    v=w 退化情形两角皆 0。预计 80-120 行。
- **疑似假陈述**：0（W1 十件 + 跳过两件的 Lean 陈述均与 HOL 逐字同义；无一误植）。

**重要语义发现（非漂移，供后续波复用）**：Lean 版 `azim`（Geom/Azim.lean:58）在退化三元组
（Collinear3 v w w1 ∨ Collinear3 v w w2）时**定义性地返回 0**，而 HOL 的 AZIM_DEGENERATE
给 0 ∨ π。COLLINEAR_AZIM_0_OR_PI 的退化分支因此取 `left`（azim = 0）而非 HOL 的分情况——
这是 Lean 语义下的忠实证明，非陈述弱化。

## 3. 给 W2/W4/W6 的接口说明（本波新增可复用件，全部 private `p7w_*` 前缀，LA7 内）

**锥 kit**（W4 lunar 支、W6 极扇直接复用）：
- `p7w_affGe_pair_extract/intro`：y ∈ affGe {a} {p,q} ↔ ∃ r s ≥ 0, y-a = r•(p-a)+s•(q-a)
  （要求 p,q ≠ a；p=q 分支已内含）；
- `p7w_affGe_pair_extract0/intro0`：apex-0 版（y = r•p + s•q，p,q ≠ 0）——apex-0 时
  f 0 自由，**无标量和约束**，比 general 版更好用；
- `p7w_affLt_singleton_intro`：y ∈ affLt {a} {p}（t < 0 射线，GENERIC 的 hdis 用）。

**平移 kit**（W4 lunar 支全顶点 azim 工作的关键）：
- `p7w_azim_translate`：azim (v+t) (w+t) (w1+t) (w2+t) = azim v w w1 w2——JBDNJJB 类
  原点件（Planarity 公开件）由此推广到任意顶点；`p7w_azimSpec_translate` /
  `p7w_collinear3_translate` 为其两块基石；
- `p7w_azim_sin_zero`：sin(azim) = 0 ⟹ azim ∈ {0, π}（值域夹逼）。

**杂项**：`p7w_dot_coe`（V3 点积 ≅ Pi 点积）、`p7w_v3_eq`（coe 单射传输）、
`p7w_col_112/122/131` + `p7w_ncol_ne12/13/23`（退化共线与非共线互异）、`p7w_col_swap`、
`p7w_cross3_zero_left` / `p7w_cross3_smul_right_self`（cross3 分量式恒等式）。

**踩坑记录（下一波直接绕开）**：
1. `affGt_pair_iff` 第一参是 `v0 ≠ v1`（轴两点）——传 `Ne.symm` 会引发 isDefEq 5M 心跳
   烧穿（本波两次实锤）；其余两参是 `x ≠ v0`、`x ≠ v1`。
2. 匿名构造器喂 ∃-方程时**系数序必须与目标逐项同序**（m•X+n•Y vs n•Y+m•X 也会 isDefEq
   烧穿）——先 `have hv' : <与目标同形的方程> := by rw [...]; abel` 再喂。
3. `refine (by positivity)` 落在隐式系数字槽会**从上下文乱配系数**（?s := m 实锤）——
   一律先 `have hs' : 0 ≤ <具体式> := by positivity` 再传。
4. `simp only [if_pos rfl]` 的 rfl 对 ?c 不可靠（产出 `if True`）——ite 值用
   `set f := ... with hfdef` + `have hfp : f p = ... := by rw [hfdef]; simp` 价值化。
5. `rcases hz with rfl` 在 z ∈ {u,v,w} 上会消掉定理级变量（playbook ㊲ 再实锤）——
   用具名 `hzu | hzv | hzw` + 定向 `rw [hzu] at hp`。
6. 除法消除套路（本波验证）：`div_eq_mul_inv` + `mul_inv_cancel₀ (hne : a ≠ 0)`（注意
   该件模式是 a⁻¹ * a）+ `mul_div_cancel_left₀`/`div_mul_cancel₀` + V3 方程用
   `smul_right_injective M (hne)` 做 n-缩放。
7. `module` 除法目标会 isDefEq 超时（1/n 实锤）——先除法消除再 module；纯 smul-加法
   目标 module 稳。
8. `finrank` = `Module.finrank`（本 toolchain）；`collinear_iff_finrank_le_one` /
   `finrank_range_le_card` 需要 `(k := ℝ)`/`(R := ℝ) (M := V3)` 钉参防 stuck-instance。

## 4. W1 剩余（8 枚）与建议

- UNION_AFF_GE_1_2、ANGLES_ADD_AFF_GE：路线已入档（见 §2），W2/W4 顺路可清；
- GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE：路线 = hπ 经 `azim_master` 标架表示提
  u = α•v + β•w（β<0，cos(ψ+π) = -cos ψ 链），α ≤ 0 由 hdis（-u ∈ 锥 ∩ 负射线）反证、
  α > 0 直接 intro——预计 130-180 行，W6 generic 支前置；
- GMLWKPK / GMLWKPK_ALT / GMLWKPK_SIMPLE / FAN7_AFF_GT_CONDITION /
  FAN_AFF_GT_CONDITION：fan7 方程形 ↔ 双蕴含形的组合等价 + affGt 分配律案例爆炸，
  建议 W2 词表桥落地后单独小波（HOL 体 36+33+191+191 行，全为 SET_TAC 噪声）。
