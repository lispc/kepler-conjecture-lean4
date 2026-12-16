# DELIVERY — lane scsgeneric-w5cA（W5c-A 第一波：LA14 ZLZTHIC 形变塔 azim/连续性 kit）

基线 HEAD **49962e93**（波内编排者落库前进至 9e6b52e7 = w5cF2，LocalAuto14.lean 两点间零改动，
kit diff `git apply --check` 对当前 repo 文件仍 PASS）。主仓 tracked 零改动、零本车道 untracked
（repo 现存 `M lean/Kepler/Text/LocalAuto1.lean` +234/−2 为他车道在飞件，非本车道触碰；本车道
全程只读 repo、写 /tmp/sgw5cA/ 与 $S）。cwd /tmp/sgw5cA/；无 lake 子命令；零 sorry/admit/
native_decide 新件；零新 import；既有陈述逐字未动（只换 `sorry` 体 + 前插 `w5cA_` 助件）。

## 0. 一句话结论

**闭 5 件叶：`COLL_IFF_COLL_CROSS2_p14`、`coplanar_in_affine_hull_p14`、`cyclic_set_scale_p14`、
`azim_cycle_scale_p14`、`azim_cycle_distinct_p14`（LA14 own-sorry 40 → 35，整文件 RC=0，
五件全标准三 propext/Classical.choice/Quot.sound，零 sorryAx）；主箭头 `ZLZTHIC_p14` 本波未到**
（其 NEEDS = zlz_* 七件巨件，依赖第 2 波连续性 kit，见 §4 下一波工单）。

## 1. 新件清单（全部插在消费点之前，前缀 `w5cA_`）

| 新件 | 类型 | 行位置（改后文件） | 服务对象 |
|---|---|---|---|
| `w5cA_collinear_cross3_eq` | private thm | ~277 | COLL_IFF_COLL_CROSS2_p14 |
| `w5cA_finrank_span_range_two` | private thm | ~614 | coplanar_in_affine_hull_p14 |
| `w5cA_affineSpan_pair_smul` | private thm | ~1076 | cyclic_set_scale_p14 |
| `w5cA_azim_axis_scale` | private thm | ~1186 | azim_cycle_scale_p14 |
| `w5cA_exis_smallest` | private thm | ~1235 | w5cA_azimCycle_properties |
| `w5cA_azimCycle_properties` | private thm | ~1258 | azim_cycle_distinct_p14 |

证明路线要点：
- **COLL_IFF_COLL_CROSS2**：collinear⇒cross=0（`smul_of_collinear0_p14` + dot3_self_zero），
  反向经 `cross3_ne_p14` + dot3_smul_right + `dot3_self_pos_p14` 夹出 t=0。
- **coplanar_in_affine_hull**：Coplanar 出 3 点仿射包 A，B=affineSpan{u,v,w} ≤ A；方向子空间
  B.dir ≥ span{v−u,w−u}（`finrank_span_eq_card` = 2，线性无关由 ¬Collinear 手工推出），A.dir ≤
  span{q−p,r−p}（`finrank_span_finset_le_card` ≤ 2）⇒ dir 相等（`Submodule.eq_of_le_of_finrank_eq`）
  + 公共点 u ⇒ A = B ⇒ x ∈ B。
- **cyclic_set_scale**：`w5cA_affineSpan_pair_smul`（`mem_affineSpan_pair_iff_exists_lineMap_eq` +
  `lineMap_apply_module'`，系数 c ↔ c*t / c/t）+ 差向量 conjunct 乘 t/t⁻¹ 换元（`vadd_eq_add`+abel）。
- **azim_cycle_scale**：`w5cA_azim_axis_scale`（**轴正缩放不变**：非退化时 `azim_master(0,(t•e),x,u)`
  的逐帧表示直接迁移为 `AzimSpec 0 e x u θ`（轴项 h1•(t•e) = (h1*t)•e），`azim_eq_of_spec` 收口；
  退化情形 Collinear3 0 (t•e) z ↔ Collinear3 0 e z 经 `collinear3_iff_smul`）⇒ epsilon 谓词逐点
  相等（`congrArg Classical.epsilon`）+ 既有 `projection_scale_p14`。
- **azim_cycle_distinct**：`w5cA_azimCycle_properties`（= LA3 已证 AZIM_CYCLE_PROPERTIES 的 `_p14`
  就地重制，lex-min 经 `Set.exists_min_image` + `Prod.Lex.toLex_le_toLex`）+ h5 点积≠0 ⇒
  ∀x∈U ¬Col{0,e,x}（x=c•e ⇒ e⬝ᵥ(x⨯cyc)=c*(e⬝ᵥ(e⨯cyc))=0，`dot_self_cross`）⇒
  `azim_pos_iff_nz_p14` + `azim_eq_zero_iff` + `affGt_pair_iff`（v = a•cyc + k•e, a>0 ⇒
  e⬝ᵥ(v⨯cyc)=k*(e⬝ᵥ(e⨯cyc))=0 矛盾）⇒ 0 < azim 0 e v cyc ⇒ hcy3 排序两分支收口。

## 2. LA14 sorried 消费图（40 件 → 35 件；✓=本波闭）

叶层（本波层）：✓COLL_IFF_COLL_CROSS2、wedge_ge_cross、azim_lt_pi_cross、generic_alt、vuy4、
ybt_inj、✓coplanar_in_affine_hull、azim_0_as_closed、✓azim_pos_open、azim_real_continuous_on、
NHCXLRV(ALT)、WNWSHJT、LOFA_IMP_INANGLE_EQ_AZIM、deformation_rho/ivs_rho_node1_equivariant1、
✓cyclic_set_scale、✓azim_cycle_scale、coplanar_cross_scale、✓azim_cycle_distinct、
azim_cycle_neg(2)、PROPERTIES_GENERIC_LOCAL_FAN_ALT、NONPLANAR_OPEN、COLL_IFF（无树内消费者
——纯叶，被下游塔以引理形式引用）。
中层：YBTASCZ{1,2,3}、KCZXLLE(_SYM)、XIV_DEFORMATION、XIV_ECAU(_BACK)（消费 azimCycle/cyclicSet
kit 与 YBTASCZ 排序）。
顶层：zlz_* 七件（互相 + 终件）；`ZLZTHIC_p14`（LA14:1057）= NEEDS zlz_reduction/zlz_generic/
zlz_wedge_skolem/zlz_wedge_boundary/zlz_azim。外部消费者：LA28/LocalConcl 仅消费 `ZLZTHIC_p14`
（本波仍 sorry，不影响其编译；LA28.lean:2285、LocalConcl.lean:779-795 复核）。

## 3. HOL 步骤 × 落点表（本波涉及件）

| HOL（ZLZTHIC.hl） | 树内落点 | 状态 |
|---|---|---|
| COLL_IFF_COLL_CROSS (hl:59) | LA14 COLL_IFF_COLL_CROSS2_p14 | ✓ 标准三 |
| coplanar_in_affine_hull (hl:960) | LA14 coplanar_in_affine_hull_p14 | ✓ 标准三 |
| cyclic_set_scale (hl:2651) | LA14 cyclic_set_scale_p14 | ✓ 标准三 |
| azim_cycle_scale (hl:2699) | LA14 azim_cycle_scale_p14 | ✓ 标准三 |
| azim_cycle_distinct (hl:2782) | LA14 azim_cycle_distinct_p14 | ✓ 标准三 |
| azim_cycle_neg (hl:2828/2897) | LA14 azim_cycle_neg_p14 / neg2_p14 | ✗ 留波 2 |
| azim_pos_open / real_continuous_on (hl:1071/1141) | LA14 同名 _p14 | ✗ 留波 2 |

## 4. 下一波工单（W5c-A 第二波建议）

**波 2 = 连续性 kit（8–10 件，估算 1 波，双车道可拆 kit/主件）**：
叶清单（依赖序）：
1. `NONCOLLINEAR_OPEN`/`NONPLANAR_OPEN`（hl:33 等）——共线/共面谓词沿连续曲线开；路线 =
   det/外积连续（`REAL_CONTINUOUS_AT_DOT2_p14` 已证、CONTINUOUS_CROSS 需就地形）+ 开性
   （preimage of {≠0}）；Lean 估 ~120 行/件。
2. `azim_0_as_closed_p14`（hl:972，~250 行 Lean）：正向 = `azim_eq_zero_iff`（v3 ∈ affGt
   {0,v2}{v4}）+ coplanar 构造 + 三重积展开（Mathlib `cross_cross_eq_smul_sub_smul`）+
   Cauchy–Schwarz（`cross_dot_cross`/`dot_prod_lt_zero_sq`）；反向 = β<0 分支
   `AzimSpec θ=π` 构造 + `azim_eq_of_spec`。
3. `azim_pos_open_p14`（hl:1071，~150 行）：= 1 + 2 + min-of-epsilons。
4. `azim_real_continuous_on_p14`（hl:1141，~120 行）：azim 逐点连续（`azim_master` 极表示
   迁移，同 w5cA_azim_axis_scale 骨架）+ `ContinuousOn` 收口。
5. `azim_cycle_neg_p14`（hl:2828，~250 行）：需两助件——`w5cA_azim_axis_neg`
   （azim 0 (-e) x u = azim 0 e u x：帧变换 E1:=−F1, E2:=F2, E3:=−F3 的 AzimSpec 迁移，
   依赖 Orthonormal3 右手系在偶数翻转下保持）+ `w5cA_sum2_azim`（泛化 Fan.sum2_azim_fan：
   去 FAN 假设换三条 ¬Col，~90 行照抄 Fan.lean:473 骨架）；主证 = 排序夹逼 + 泛化 sum2 +
   azim_cycle_distinct 矛盾（HOL 原路线 hl:2828）。
6. `azim_cycle_neg2_p14`（hl:2897）：HOL 源作者留注「COME BACK, degenerate cases」未完成——
   建议经 IDENTIFY_AZIM_CYCLE_SIMPLE_p14 + cyclicSet 传递重走（波 2 尾/波 3）。

**波 3 = zlz_* 七件巨件 + 主箭头（估算 1.5–2 波；建议拆双车道：γ1=generic/skolem/boundary 纯
epsilon-胶合组，γ2=azim/refl/open/reduction 组合组）**——依赖图（HOL 行号 × 粗估 Lean 行数）：

| 件 | HOL 行 | 消费 | 被消费 | 粗估 Lean 行 |
|---|---|---|---|---|
| `zlz_generic` | hl:1852–2007 | h1(ConvexLocalFan) h2(Generic) h3(Deformation) | zlz_reduction(h5)、ZLZTHIC | 150–220 |
| `zlz_azim` | hl:1664–1852 | h1–h4（interiorAngle1 ≤ π 形变假设） | zlz_reduction(h7)、ZLZTHIC | 150–220 |
| `zlz_wedge_skolem` | hl:2007–2085 | h1 + 逐点 skolem 前提 | zlz_reduction(h6)、ZLZTHIC | 80–120 |
| `zlz_wedge_refl` | hl:2085–2133 | h1–h4 + rhoNode/ivsRhoNode 点集 | zlz_wedge_skolem 的逐点供给、ZLZTHIC | 120–180 |
| `zlz_wedge_open` | hl:2133–2217 | h1–h4 + 开楔点集 | 同上 | 120–180 |
| `zlz_wedge_boundary` | hl:3130–3160?（至下一 let） | h1–h4 | ZLZTHIC | 100–150 |
| `zlz_reduction` | hl:1418–1647 | h1–h4 + **h5=zlz_generic** + **h6=zlz_wedge_skolem** + **h7=zlz_azim** | ZLZTHIC | 200–300 |
| `ZLZTHIC_p14` | hl:3742–3781 | zlz_reduction + zlz_generic + zlz_wedge_skolem + zlz_wedge_boundary + zlz_azim + SKOLEM_EPSILON_p14(已证) + real_interval_contains_0_ball_p14(已证) | LA28/LocalConcl WIRE | 40–60 |

关键路径：zlz_generic / zlz_azim（互不依赖，可并行）→ zlz_reduction → ZLZTHIC。
**波 2 的连续性 kit 是 zlz_* 的实际前置**（其证明内用 NHCXLRV/WNWSHJT/azim 连续性出 ε-邻域），
故 A 塔后两波拆「波2-kit 车道 + 波3-zlz 车道」串行，波 3 内部 generic/azim 双车道并行。

## 5. 搬债审计（docs/e2e-reachability-map.tsv）

LA14 件地图行查询 = **0 行**（grep `LocalAuto14|ZLZTHIC|azim_cycle|azim_real_continuous|
cyclic_set_scale|coplanar_in_affine_hull|COLL_IFF_COLL_CROSS2` 命中 0；e2e 总 123 口径不变，
文件 754 行复核）。本波消费的 sorried 件逐个列：**零**（五件叶自含，仅消费 LA14 Section 0
已证私件 + Kepler.Geom 已证层 + Mathlib）。

## 6. 预算自报

工具调用 ~101/120（含中期简报 1）；wall ~2.6h/3h。编译轮次：基线 1 + 迭代 17 轮
（c26 = 终版 RC=0），整文件单轮 ~26–35s（nice 19）。`#print axioms` 探针 1 轮
（probe.lean = 终版全文件 + 尾部 prints，RC=0）。
