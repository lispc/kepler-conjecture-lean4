# DELIVERY — nkezbfc-giant-w2 (LA9 NKEZBFC 第二波：机械余料 5/7 + AZIM_EQ 在库实证)

交付文件: `lean/Kepler/Text/LocalAuto9.lean`（2880 行；MD5 `f8b60376fc4a7718b4c2962c3eed8aaa`；
相对 w1 快照 2561ccda：+794 行新增，删 5 条被替换 `sorry` 行 + 1 条空行，既有非 sorry 行零改动，
import 零变动，新增行禁词 `sorry`/`admit`/`native_decide` 0 命中（grep 全文件实测））。

## 1. 闭合清单（5 枚公开定理，全部零 sorry、axioms 探针恰为标准三）

| # | 定理（LA9 行号） | HOL 锚 | 证法一句话 |
|---|---|---|---|
| 1 | `AZIM_PI_WEDGE_CROSS_DOT_p9`（:1707） | Nkezbfc.hl:517 | w1 的 AZIM_PI_WEDGE_SIN + 新私件 `p9_azim_translate`（AzimSpec 平移协变 + collinear3 平移不变 + azim_eq_of_spec）还原到 0 心后用 JBDNJJB 双向；退化支 `p9_dot_cross3_collinear`（collinear3_iff_smul + dot 线性 + dot_cross_self） |
| 2 | `AFF_GE_3_1_p9`（:1553） | Nkezbfc.hl:587 | AFF_GE22 模板 3-1 版：五退化分支（subst 消元）+ Finset.sum_insert 链 + if 链按 w1 配方 `simp only [eq_self_iff_true, if_true, if_neg (Ne.symm …)]`，收尾 `module` |
| 3 | `inter_aff_ge_3_1_is_aff_ge_2_2_p9`（:2036） | Nkezbfc.hl:610 | AFF_GE_3_1_p9 ×2 + AFF_GE_2_2_p9 拼装 + 新私件 `p9_comb_zero_of_not_coplanar`（线性相关 → `coplanar_insert_iff_of_mem_affineSpan` + `coplanar_triple (k:=ℝ)` 反证；rot/swap 置换引理 `p9_set4_{rot,swap23,swap34,rot3,ins}` 消掉全部手工置换） |
| 4 | `AFF_GT_SUBSET_WEDGE_IMP_VERTEX_p9`（:1533） | Nkezbfc.hl:530 | PlanarityNotCut.`exists_in_aff_gt` 取内点 + `aff_gt_inter_aff_gt` 左支 + `azim_eq_azim_iff` .mpr（AZIM_EQ 即 azim_eq_azim_iff，已在本闭包——§6.3 预估的 60-100 行移植零成本）+ wedge 三合取 |
| 5 | `CONDITION_INANGLE_CROSS_DOT_p9`（:1542） | Nkezbfc.hl:548 | #4 + sum4_azim_fan（TopologyFan:1105，v≠x 取自 h2 反证）+ 平移到 0 心的 JBDNJJB×2 + sin_pos_of_pos_of_lt_pi；正性收尾 calc-mul_le_mul-linarith |

新私件 22 枚（全部自带完整证明、零 sorry；文件内顺序）：
`p9_coe_smul`、`p9_collinear3_translate'`、`p9_collinear3_translate`、`p9_azimSpec_translate`、
`p9_azim_translation`、`p9_azim_translate`、`p9_dot_cross3_self`、`p9_dot_cross3_smul`、
`p9_dot_cross3_collinear`、`p9_dot_cross3_add`、`p9_dot_cross3_self2`、`p9_mem_affineSpan_coe`、
`p9_mem_affineSpan_triple`、`p9_coplanar_of_affine_dep`、`p9_comb_zero_of_not_coplanar`、
`p9_set4_rot`、`p9_set4_swap23`、`p9_set4_swap34`、`p9_set4_rot3`、`p9_set4_ins`、
`p9_subset3_of_eq`、`p9_subset_ins`。

## 2. sorry 计数与冻结自检

- LA9 全文件 sorry：w1 后 22 桩（+1 注释行）→ 本波后 **17 桩**（+1 注释行）：
  - NKEZBFC 节 9 → **4**（闭合 5；剩 `aff_ge_3_1_rep_cross_dot` / `PROPERTIES_AFF_GT_SUBSET_WEDGE` / `NKEZBFC_PREP` / `COMPATIBLE_BW_TWO_LEMMAS`）
  - HDPLYGY 11、PCRTTID 2 未触碰（本波范围外）。
- git diff 核对（对 w1 快照 2561ccda）：删行 = 5 条被替换 `sorry` 行 + 1 条空行（块替换吞并，手册 §1 允许）；零既有非 sorry 行改动；五枚定理陈述逐字未动。
- 新增行禁词 0 命中；import 零变动。

## 3. axioms 探针原文（ProbeLane，五枚公开件全部恰好三 axiom）

```
'Kepler.Text.AZIM_PI_WEDGE_CROSS_DOT_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GE_3_1_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.inter_aff_ge_3_1_is_aff_ge_2_2_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFF_GT_SUBSET_WEDGE_IMP_VERTEX_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CONDITION_INANGLE_CROSS_DOT_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（⚠ 首次探针曾误报 inter/VERTEX/CONDITION 含 sorryAx——原因是工作区 `LA9.olean` 为基线期
陈旧产物（`lake env lean` 探针静默消费陈旧 olean，不自动重建）。重发 olean
（`lake env lean -o .lake/build/lib/lean/Kepler/Text/LocalAuto9.olean Kepler/Text/LocalAuto9.lean`）
后复探即全部标准三。**后续车道引以为戒：`#print axioms` 探针前必须先重发被探模块的 olean。**）

## 4. SF 提案

无。五枚闭合件与四枚余桩的陈述均与 HOL 逐字同义。

## 5. 编排者裁决执行：COMPATIBLE_BW_TWO_LEMMAS_p9

消费面侦察实测：全树零下游消费者（LA2:39/:1432/:1434 与 LA35:1166 的 grep 命中均为
localization.hl 的**另一命题** `COMPATIBLE_BW_TWO_LEMMAS2_ALT` 的注释提及；LA9 内部亦无调用）；
`NKEZBFC_PREP_p9` 的陈述闭包亦不传递需要它。按裁决「只被下游 NKEZBFC 或波 3 装配消费 →
本波不碰」执行：**推迟到波 3 桥文件**，未新增 LA9→LA6 import，未做 p9_* 孪生。

## 6. 缺口与波 3 交接（重点遗产）

### 6.1 `aff_ge_3_1_rep_cross_dot_p9`（本波唯一回退件，Nkezbfc.hl:656）
⊆ 方向已通（AFF_GE_3_1_p9 展开 + `p9_dot_cross3_{add,smul,self,self2}` 线性账 + t4 ≥ 0）。
⊇ 方向卡在「三差向量线性无关」的坍缩块——路线已全通、剩纯战术细化，未竟原因为
四点集字面量的置换-子弹映射反复出错（详见 §7 战术坑 ⑥）。**已验证可复用积木**
（全部在本波私件中）：`p9_mem_affineSpan_triple`（三元仿射组合 ∈ affineSpan）、
`coplanar_insert_iff_of_mem_affineSpan` + `coplanar_triple (k:=ℝ)`（坍缩反证）、
`p9_set4_{rot,swap23,swap34,rot3,ins}`（五款四点集置换，逐子弹显式链）、
`p9_subset_ins`/`p9_subset3_of_eq`（坍缩-子集与逐对相异消元）、
`p9_dot_cross3_{add,smul,self,self2}`（dot3 线性 + 零化）。
收尾要点：`h0` 的 ∑ 展开需加 `Matrix.tail_cons`；每分支的负系数等式用
`eq_neg_of_add_eq_zero_left/right h0`（注意 h0 左结合，case-1 用 left、case-2/3 用 right）；
`smul_right_injective` 后的 λ-包裹目标用 `show` β-还原；系数消去用
`have hc : ((g i) * (-(g j) / g i) : ℝ) = -(g j) := by ring` + `neg_smul` +
`linear_combination (norm := module) h0`（残差子目标 `field_simp`）；
basis 路线 `basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])`
+ `Submodule.mem_span_range_iff_exists_fun (R := ℝ)` 均已验证存在。

### 6.2 `PROPERTIES_AFF_GT_SUBSET_WEDGE_p9`（Nkezbfc.hl:836）
HOL 836-980 未读完。依赖面：LOFA_CARD_EE_V_1 ✓（LA5:3436）、EXISTS_INVERSE_OF_V ✓
（LA5:3120）、LOFA_IMP_EE_TWO_ELMS ✓（LA5:3391）、AZIM_CYCLE_TWO_POINT_SET ✓（LA5:3447）、
AZIM_PI_WEDGE_GE_CROSS_DOT ✓（LA5:5065）、AZIM_PI_WEDGE_CROSS_DOT ✓（本波闭合）、
AFF_GT_1_2 ✓、PROPERTIES_GENERIC_LOCAL_FAN ✓（LA9 本波前已真）、PGSQVBL ✓（LA5:5341）、
LOCAL_FAN_CHARACTER_OF_RHO_NODE2 ✓（LA5:6359）。预估 60-100 行，全部工具就位。

### 6.3 `NKEZBFC_PREP_p9` 总装（stepB 主石，波 3）
总装一行 `exact p9_main_induction h stepB` 不变。本波侦察新发现（对波 3 关键）：
1. **AZIM_EQ 零成本**：HOL AZIM_EQ/ALT/EQ_0/EQ_0_ALT/COMPL 全部 =
   `Kepler.Geom.AzimLemmas` 的 `azim_eq_azim_iff(_alt)/azim_eq_zero_iff(_alt)/azim_compl`
   （LA9 闭包内、全已证、全绿 axioms）。
2. **stepB 分支 B1（bta i ≠ 0 ∧ ≠ bta(k-1)）不需要 EGHNAVX**：所需仅为
   0 < i（bta i ≠ 0 + i=0 → bta 0 = 0）、w ≠ v（LOFA_IMP_DIS_ELMS23）、
   azim_in_fan < π（CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9）、EE 二元 + AZIM_CYCLE +
   aff_gt_inter_aff_gt + AZIM_EQ 的楔内子目标、PROPERTIES_AFF_GT_SUBSET_WEDGE 传播。
3. **EGHNAVX 消费面收窄**：stepB-B2 只消费零支/末支的「角 = π + 子集」结论：
   - 零支子集：{vv j | 0<j≤i} ⊆ affGt {0,v}{vv1} —— 由单调性 bta j ≤ bta i = 0 +
     `azim_eq_zero_iff`；
   - 末支子集：{vv n | i≤n<k} ⊆ affGt {0,v}{vv(k-1)} = affGt {0,v}{ivs v}
     （ITER_CARD_MINUS1_EQ_IVS_RN1）—— 同理（azim_eq_azim_iff_alt 或 zero_iff）；
   - 角 = π 结论走 `coplanar_insert_iff_of_mem_affineSpan` 家族的
     CNVX_IMP_INTERIOR_ANGLE_PI 等价物（OZQVSFF ✓ LA5:3772 + TWO_SIDES_SUCESSIVE
     未移植 ~44 行 + IN_OPOSITE_SIDE_IMP_INTER）。
4. **EG-1（MONO_AZIM_AS_BTA_I）的 Lean 路线**（Local_lemmas.hl:6448，未移植）：
   单步 = IN_V_IMP_AZIM_LESS_PI（LA9:808 ✓）给 azim 0 (vv i) (vv(i+1)) v0 ≤ π →
   SIN_AZIM_POS_PI_LT（LA5:6796 ✓）→ JBDNJJB 符号桥（= SIN_AZIM_MUTUAL_SROSS，
   local_lemmas.hl:6311，未移植但 3 行）→ 框架坐标展开（azim_frame_spec ✓
   + `Matrix`/zOf 复表示）得 sin(θs−θi) ≥ 0 → θi ≤ θs（θs = −π 情形由
   θs > 0 排除，i ≥ 1）；NEXT_PRO_IMP_ALLS_STRICT（:6275）是 6 行归纳剪枝。
   **RHO_NODE1_MONO_WITH_AZIM（LA5:6163）不可用**（需平面假设，lunar 专用）。
5. **stepB-B2 巨石结构**（HOL 1930-2616）：∃ i<k-1, bta i = 0 ∧ bta(i+1) = bta(k-1)
   的反证归纳（用 ∀i<k bta i ∈ {0, bta(k-1)} 析取 + bta0 = 0 + 0 < bta(k-1)，
   不需单调性）+ `aff_ge {0} {v, vv(j+1)} = UNIONS {aff_ge {0} {vv j1, vv(j1+1)} | j1 ≤ j}`
   归纳分解（**wave-1 的 AFF_GE_EQ_AFF_GE_UNION_p9 正是钥匙**）+
   FAN_IN_AFF_GE_IMP_EQ / Planarity.point_in_aff_ge / Topology.aff_ge_inter_aff_ge /
   AZIM_EQ_0_GE / sum5_azim_fan / Planarity.decomposition_planar_by_angle_fan。
   波 3 估 500-800 行，建议独立 lane。

### 6.4 波 3 战术坑移交（本波实证）
① 四点集字面量置换禁止手排子弹——直接用本波 `p9_set4_*` 五引理
（`simp`/`tauto` 均关不掉四元 ∨ 置换；`simp only [mem_insert_iff, mem_singleton_iff]`
后的 `rintro` 子弹映射极易错位，错位时报 `Unknown identifier`，极具迷惑性）；
② `add_sub_add_left_eq_sub` 本 toolchain 不可用于 V3，向量恒等式一律 `module`
或显式 `have + rw`；③ `dot_cross_self` 方向 = `x ⬝ᵥ crossProduct y x`（第二因子），
第一因子情形走 `← cross_anticomm, neg_dotProduct, dotProduct_comm`；
④ V3-`coe_smul`/`coe_add`/`coe_sub` 全部 `rfl`（LuneVolume 私件不可见，自拷 3 行）；
⑤ 陈旧 olean 静默假探针（§3）；⑥ 本机 harness 会间歇剥离命令首 token `cd`，
lake 调用一律走脚本文件（`bash /tmp/x.sh`）。

## 7. 本波成本

约 5.5 小时墙钟 / 22 次全文件编译迭代 / 2 次 lock_build 检查点（ckpt1 全绿 8710 jobs；
ckpt2 因共享锁被 lp-w1 车道占用 > 3600s 超时未跑成，终验由 iter46 env-lean 全绿 +
oxlean 重发 + axioms 探针承担，最终 lock_build 在交付时后台重试中——结果见
/tmp/w2_build_final.log，若超时请编排者统一补跑）。
