# DELIVERY — nkezbfc-giant-w1 (LA9 NKEZBFC 第一波)

BASE: 9d08844dd9a5813c3d07f28c4066ecc8b7c768f1（主仓未动；全部工作在
/tmp/nkezbfc-giant-w1/repo 克隆内完成）
交付文件: `lean/Kepler/Text/LocalAuto9.lean`（2086 行；+768 / −11）

## 1. 闭合清单（10 件公开定理 + 8 私件，全部零 sorry、build 绿）

逐件（LA9 行号为交付版；axioms 探针原文见 §5）：

| # | 定理 | HOL 锚 | 证法一句话 |
|---|---|---|---|
| 1 | `CARD_VERTEX_GE_3_LOCAL_FAN_p9` | Nkezbfc.hl:103 | p9_rho_triple（CHARACTER_OF_RHO_NODE ×2 + NOT_SEMI_IDE 给三 distinct）+ Set.ncard 计数 + ncard_le_ncard |
| 2 | `REP_VERTEX_3_LOCAL_FAN_p9` | Nkezbfc.hl:157 | 同上 + eq_of_subset_of_ncard_le 反向 |
| 3 | `SOL_LOCAL_FAN_POS_CASE3_p9`（**归纳基例 card=3**） | Nkezbfc.hl:248 | ρ³v=v 三循环 + IVS_RHO_NODE1_DETE 三内角=三方位角；某角≥π 则 linarith，否则 JBDNJJB(sin≠0)+CROSS_DOT_COPLANAR(LA5:770) 得 ¬Coplanar → SOL_SOLID_TRIANGLE(PA20:272)+p9_sol_nonneg 得三面角不等式 Σazim≥π |
| 4 | `AFF_GE_2_2_p9` | Nkezbfc.hl:598 | = LA5:1701 `AFF_GE22` 单行转交 |
| 5 | `AFF_LT_1_1_p9` | Nkezbfc.hl:360 | Affsign 展开 + sum_insert_single_v/s（Aff.lean）|
| 6 | `PROPERTIES_GENERIC_LOCAL_FAN_p9` | Nkezbfc.hl:370 | collinear_triple_iff+lineMap 得 v=r•v0；r≥0 走 fan7 单点交=affGe{0}∅={0} 矛盾；r<0 走 generic_p2 在边 {v0,ρv0} 上直接矛盾 |
| 7 | `aff_ge_subset3_aff_ge_p9` | Nkezbfc.hl:1298 | 锥特征 p9_affGe_cone2/p9_affGt_cone2 系数代入（p+qs, qt）|
| 8 | `AFF_GE_SUBSET_AFF_GE_UNION_p9` | Nkezbfc.hl:1236 | 锥系数分半：qs≤pt 走左锥 (p−qs/t, q/t)，否则右锥 (p/s, q−pt/s)；div_le_iff₀+field_simp 纯量账 |
| 9 | `AFF_GE_EQ_AFF_GE_UNION_p9` | Nkezbfc.hl:1326 | 8 与 7 对拼 + 集合字面量换序 |
| 10 | `AZIM_PI_WEDGE_SIN_p9` | Nkezbfc.hl:473 | AZIM_RANGE + sin 在 (0,π) 正 /(π,2π) 负（sin_add 拆 π+t）+ azim≠0 剥 Collinear3 合取 |

新私件（全部自带完整证明）：`p9_rho_triple`、`p9_sol_nonneg`（sol 密度非负，dif 劈分 +
measureReal_nonneg）、`p9_dot_toLp`（toLp 叉积点积 defeq 桥）、`p9_reord01`、
`p9_mem_affGe_ray0`、`p9_mem_affLt_ray0`、`p9_affGe_empty0`（fan7 用 affGe{0}∅={0}）、
`p9_chord_case`（**分支 A 装配**，见 §4）、`p9_main_induction`（**强归纳骨架**）、
`p9_affGt_cone2`、`p9_affGe_cone2`（1-2 锥成员特征，含 a=b 退化）。

## 2. axioms 探针原文（ProbeLane.lean，10 公开件全部恰好三 axiom）

```
'Kepler.Text.SOL_LOCAL_FAN_POS_CASE3_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CARD_VERTEX_GE_3_LOCAL_FAN_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.REP_VERTEX_3_LOCAL_FAN_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GE_2_2_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_LT_1_1_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.PROPERTIES_GENERIC_LOCAL_FAN_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GE_EQ_AFF_GE_UNION_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GE_SUBSET_AFF_GE_UNION_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.aff_ge_subset3_aff_ge_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AZIM_PI_WEDGE_SIN_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（无 sorryAx。p9_chord_case / p9_main_induction 为 private，闸审计选公开件即可。）

## 3. sorry 计数与冻结自检

- LA9 全文件 sorry：fill 前 32 桩（+1 注释行）→ fill 后 **22 桩**（+1 注释行）：
  - NKEZBFC 节 19 → **9**（闭合 10；剩 AZIM_PI_WEDGE_CROSS_DOT / AFF_GT_SUBSET_WEDGE_IMP_VERTEX / CONDITION_INANGLE_CROSS_DOT / AFF_GE_3_1 / inter_aff_ge_3_1_is_aff_ge_2_2 / aff_ge_3_1_rep_cross_dot / PROPERTIES_AFF_GT_SUBSET_WEDGE / NKEZBFC_PREP / COMPATIBLE_BW_TWO_LEMMAS）
  - HDPLYGY 11、PCRTTID 2 未触碰（本波范围外）。
- git diff：**+768 / −11**；被删行 = 10 条 `sorry` 行 + 1 条旧单行注释
  （SOL_LOCAL_FAN_POS_CASE3 旧 docstring，属可删的纯注释行；替换为加长版 docstring）。
  既有非 sorry 代码行零改动；10 枚定理陈述逐字未动。
- 新增行禁词 `sorry` / `admit` / `native_decide`：0 命中（grep 全文件）。
- import：**零变动**（Polytope / Fan / PackingAuto2 / LocalAuto2 / LocalAuto4 /
  LocalAuto5 / Mathlib）。侦察确认 Planarity、Geom.SolidAngle、Geom.LuneVolume、
  Geom.AzimLemmas、TopologyFan、PackingAuto20 全部已在闭包内（经 LA2→PackingAuto20、
  Polytope→PlanarityAuto16→SolidAngle 等链），无新增 import、无环。

## 4. 主件装配状态（wave 2 只差一步）

`NKEZBFC_PREP_p9` 保持原 sorry 未动。已落两枚封闭私件：

```lean
private theorem p9_chord_case (h : EJRCFJD_concl_p9) (N : ℕ)
    (IH : ∀ V E FF, convexLocalFan_p2 V E FF → generic_p2 V E → V.ncard < N →
      0 ≤ solLocal_p9 E FF)
    (V E FF) (hlf : convexLocalFan_p2 V E FF) (hg : generic_p2 V E) (hN : V.ncard = N)
    (v w : V3) (hv : v ∈ V) (hw : w ∈ V)
    (hchord : ∀ e ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 e E) :
    0 ≤ solLocal_p9 E FF

private theorem p9_main_induction (h : EJRCFJD_concl_p9)
    (stepB : ∀ V E FF, convexLocalFan_p2 V E FF → generic_p2 V E →
      (¬ ∃ v w : V3, v ∈ V ∧ w ∈ V ∧ ∀ e ∈ FF,
        affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 e E) →
      0 ≤ solLocal_p9 E FF)
    (N : ℕ) :
    ∀ V E FF, convexLocalFan_p2 V E FF → generic_p2 V E → V.ncard = N →
      0 ≤ solLocal_p9 E FF
```
p9_main_induction 内部已闭合：N<3 反证、N=3 基例（SOL_LOCAL_FAN_POS_CASE3_p9）、
有弦情形（p9_chord_case）、无弦情形转发 stepB。

## 5. SF 提案

无。10 枚已闭件与 9 枚余桩的陈述均与 HOL 逐字同义（唯一形状差：HOL 泛型
`(?m.85)`-型自由变元在 COMPATIBLE_BW_TWO_LEMMAS_p9 中由 Lean auto-bound 隐参
`{fv : Set (V3 × V3)}` 承载，语义一致，不需要提案）。

## 6. 第二波任务书草稿（nkezbfc-giant-w2）

目标：闭合 `NKEZBFC_PREP_p9`。总装 = `p9_main_induction h stepB` 一行；
全部工作量在 **stepB（无弦分支）** 与两片余料。

### 6.1 主石：stepB（HOL Nkezbfc.hl:1800-2616，无弦分支）

精确陈述（已被 p9_main_induction 的参数钉死）：
```lean
∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
  convexLocalFan_p2 V E FF → generic_p2 V E →
  (¬ ∃ v w : V3, v ∈ V ∧ w ∈ V ∧ ∀ e ∈ FF,
    affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 e E) →
  0 ≤ solLocal_p9 E FF
```
HOL 证明骨架（1718-1800 已是 wave-1 装配；1800 起为 stepB）：
1. case all-inangles ≥ π → `2π + setSum V (θ−π) ≥ 0` linarith（套 wave-1 基例的
   setSum 三分——card ≥ 4 时不能只分三项，需先证 ∃ v0 ∈ V, θ(v0) < π 否则全 ≥ π 直接
   linarith；注意 wave-1 的三分模板按 REP_VERTEX 展开，card>3 时改走
   `p9_setSum_congr`+`Set.Finite.toFinset` 一般形式）。
2. ∃ v, θv < π（= azim 0 v (ρv) (ivs v) < π，经 CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9）：
   定义 `bta i := azim 0 v (ρv) (ρ^i v)`，需移植 **EGHNAVX**
   （Local_lemmas.hl:7170，结论五件：bta 1 = 0、bta (k−1) ≤ π、i<j<k → bta i ≤ bta j、
   两支「零段/平台段 ⇒ 其余内角 = π + affGt 包含」）。EGHNAVX 自证预估 300-450 行
   （HOL 原文 ~120 行 tactic，依赖 ITER_CARD_MINUS1_EQ_IVS_RN1(LA5 ✓)、
   AZIM_SPEC_DEGENERATE(LA5:5223 ✓)、LOFA_IMP_DIS_ELMS(23)(LA5 ✓)、
   LOCAL_FAN_ITER_RHO_NODE_IN_V(LA5:1238 ✓)、FIRST_EQ0_LAST_LT_PI(LA5 ✓)、
   IN_V_IMP_AZIM_LESS_PI(LA9 ✓)）。建议拆 EG-1（序关系）/ EG-2（两支子集包含）两件私件。
3. 由 EGHNAVX 单调性 + AZIM_EQ（见 6.3）导出
   `affGt {0} {v, w} ⊆ wedgeInFanGt (v, ρv) E`（w := ρ^i v），
   再经 PROPERTIES_AFF_GT_SUBSET_WEDGE_p9（见 6.2-b）传遍 FF —— 与无弦前提矛盾。

### 6.2 伴生余料（机械，先行热身）

- **AFF_GE_3_1_p9**（Nkezbfc.hl:587）：affGe {x,v,u} {w} 的四系数特征。
  预估 120-160 行。路线：按 x=v / x=u / v=u / x=v=u 退化劈分，非退化枝
  `toFinset={x,v,u,w}` + Finset.sum_insert 链；退化枝经 `affGe {x,v,u} {w} =
  affGe {x,u} {w}`（集合重写）接 mem_affGe_pair（TopologyFan:1960）/
  AFF_GE11（LA5:1620）。注意 build 模式 if-化简一律走
  `simp only [eq_self_iff_true, if_true, if_neg h]`（TopologyFan:2000 模板），
  禁 `if_pos rfl`（env/build 分歧，本波实证）。
- **inter_aff_ge_3_1_is_aff_ge_2_2_p9**（Nkezbfc.hl:610）：AFF_GE_3_1 + AFF_GE_2_2
  （LA5 AFF_GE22）+ 仿射无关消元。需私件
  `p9_affine_comb_zero_of_not_coplanar`：¬Coplanar {x,v,u,w} → Σcᵢ=0 →
  Σcᵢ•pᵢ=0 → 全 cᵢ=0（每枝：非零系数点 ∈ 其余三点 affineSpan → Coplanar.subset 矛盾；
  `mem_affineSpan_triple_of_eq`（LuneVolume 内有先例）构造成员）。
  预估 100-140 行。
- **AZIM_PI_WEDGE_CROSS_DOT_p9**（Nkezbfc.hl:517）：由 wave-1 的
  AZIM_PI_WEDGE_SIN_p9 + JBDNJJB（Planarity:2702，sin 与叉积点积的正常数倍）+
  p9_dot_toLp 桥。预估 40-60 行。
- **aff_ge_3_1_rep_cross_dot_p9**（Nkezbfc.hl:656）：正交标架 e1/e2/e3 坐标展开
  （HOL 用 ORTHONORMAL_IMP_SPANNING + CROSS_SKEW；Lean 走
  exists_on3_eq_smul（LuneVolume/Planarity 同款）+ azim_frame_spec，或抄
  LA5 `la5_dot_cross_cyclic` 路线）。预估 80-120 行。
- **AFF_GT_SUBSET_WEDGE_IMP_VERTEX_p9**（Nkezbfc.hl:530）与
  **CONDITION_INANGLE_CROSS_DOT_p9**（Nkezbfc.hl:548）：
  需 Planarity 的 `exists_in_aff_gt` / `aff_gt_inter_aff_gt` / `aff_gt_imp_not_collinear`
  三件（Planarity 在闭包内，先 grep 这三个名字；缺则各 30-50 行自证）+
  AZIM_EQ + sum4_azim_fan（TopologyFan ✓）。合计预估 120-180 行。
- **PROPERTIES_AFF_GT_SUBSET_WEDGE_p9**（Nkezbfc.hl:836）：wedge_in_fan_gt 的
  LOFA 机器（LOFA_DETERMINE_AZIM_IN_FA ✓ / DETERMINE_WEDGE_IN_FAN ✓ 已在 LA2/LA5），
  核心是 AZIM_EQ 消去。预估 60-100 行。
- **COMPATIBLE_BW_TWO_LEMMAS_p9**（Nkezbfc.hl:1413）：卡 LA6 专有件
  （DETERMINE_FV2 / POINTS_IN_HAFL_CIRCLE / PROVE_THE_SLICE_ASSUMPTION /
  POINT_PRESENTED_IN_RHOND1 仅 LocalAuto6 有，LA9 禁 import LA6）。
  **需编排者裁决**：或在 LA6 直接消费 EJRCFJD（LA6 已 import 方向是否允许待核），
  或把上述四件以 `_p9` 副本落 LA9（每件 80-150 行）。
  注意 LA9 内已有 `vPrime_p2`/`ePrime_p2`（LA2 ✓）。
- NKEZBFC_PREP 总装：`exact p9_main_induction h stepB`（stepB 即 6.1 主石）。

### 6.3 两个未移植具名锚（wave 2 先查后写）

- **AZIM_EQ**（HOL local_lemmas/flyspeck 核心；主件分支 B 与
  AFF_GT_SUBSET_WEDGE_IMP_VERTEX 多次消费）：语义 =
  「非共线四点下 azim x v a b ≤ azim x v a c ↔ b ∈ affGt {0-ish} 锥」型判据。
  Lean 全树未移植。候选路线：Geom.AzimLemmas 的 azim_eq_azim_iff(:193) /
  azim_eq_azim_iff_alt(:285) 拼装，或经 azim_frame_spec 重推。预估 60-100 行。
- **EGHNAVX**（Local_lemmas.hl:7170）fan 版（见 6.1-2）。LA18 的 EGHNAVX_SCS_p18
  是 scs 版不可直接复用，但其证明骨架（bta 单调 + 首=0）可参考。
- SUM_SUPERSET（setSum 对超集）：非必要——wave-1 已有 p9_setSum_congr +
  Set.Finite.toFinset 单调；若需严格版用 `Finset.sum_le_sum_of_subset` 的
  setSum 包装（ℝ 上走 p9_setSum_congr + Finset.sum_le_sum 组装，~10 行）。

### 6.4 wave-2 施工注意（本波踩坑移交）

- env-lean 假绿高发区 = simp/ite 链、Ne 方向、intro 超绑、rw-列表多假设：
  **每 3-4 枚必须 lock_build 终验**（本波 env 绿 → build 红 11 处实证）。
- ite 化简只用 `simp only [eq_self_iff_true, if_true, if_neg h]`（TopologyFan:2000
  模板，build 已证）；`if_pos rfl` 在 build 下会残留 `if True`。
- `conv_lhs => rw [smul_add]`（不是 add_smul！a•(b+c) 用 smul_add）+ 显式参
  `smul_smul x y z` 处理叉积点积运输；`field_simp` 后跟 `ring`/`linarith` 收尾。
- `obtain ... := h` 会清 h（重构回 `have h' : T := ⟨...⟩`）；`obtain rfl` 在
  Set 成员上会代换错变量（用 `rcases hz with hz | hz; rw [hz]`）。
- `div_le_iff₀ ht`、`mul_div_cancel₀`/`div_mul_cancel₀` 签名以本 toolchain 为准
  （playbook §5.3/§5.4'）；Real `.le` 投影在 build 下偶发不可用，直接传 `h` 或
  `le_of_lt`。
