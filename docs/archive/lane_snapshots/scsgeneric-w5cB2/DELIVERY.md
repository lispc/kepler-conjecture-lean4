# DELIVERY.md — lane scsgeneric-w5cB2（W5c-B 第二波：LA37 MHAEYJN 形变塔收敛落绿）

**一句话结论**：本波把上一波 w5cB 遗留的 15 件 `w5cB_*` 私助件草稿 + 6 件目标体草稿**全部收敛落绿**，
LA37 `lean/Kepler/Text/LocalAuto37.lean` own-sorry **26 → 19**（≥4 件目标全中：实际闭 **7 件目标 + 1 件自动
升级** = `AFF_GT_SUBSET_AFFINE_HULL21_p37` / `TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37` /
`COLL_IN_AFF_GT_INTER_EMPTY_p37` / `AZIM_PI_LEMMA_p37` / `IN_AFF_GT_IMP_AZIMEQ_p37`（+ 消费它的
`IN_AFF_GT_IMP_AZIMEQ2_p37` 自动翻标准三）/ `CONT_ATREAL_INJ_PRESERVED_p37` /
`CONTINUOUS_POS_PRES_p37`）。整文件 RC=0、0 error、零新 import、tracked 陈述一字未改
（diff 仅 730+/7-，7 个 `sorry` 行被体替换 + 助件块插入），`git apply --check` PASS @8d285b5d，
主仓零改动零 untracked。无残件（Kit-draft-w5cB2 仅注记）。

## 1. 闭合件表 + 每件证法一句

| # | 件 | 公理面 | 证法（一句） |
|---|---|---|---|
| 1 | AFF_GT_SUBSET_AFFINE_HULL21_p37 | 标准三 | Affsign 五元组拆出后 `w5cB_finset3_sum` 三槽拆分 + `w5cB_affine3_mem_affineSpan`（`w5cB2_line3_mem`：AffineSubspace.direction 的 smul/add 膜 + `vadd_mem_of_mem_direction`，复刻 LuneVolume `mem_affineSpan_triple_of_eq` 惯例，**免 lineMap 免互异免除法**） |
| 2 | TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37 | 标准三 | 四分支（a=b 塌缩 ×2、x=u ×1、一般 ×1）：`w5cB_affGt_{1_2,2_1,single}_{mp,mpr}` 系数复合，`module` 闭向量恒等式，系数和用 `linear_combination hpsum + p2 * hqsum` 型（linarith 不吃乘积）；a=b 分支用 `w5cB_affGt_single_mp` 塌缩 |
| 3 | COLL_IN_AFF_GT_INTER_EMPTY_p37 | 标准三 | `w5cB_coll_in_aff_gt_too`（affGt_pair_iff + collinear3_iff_smul 双表示）制 ¬Collinear {a,b,u}，双表示相减得 `w5cB_nc_second_coeff_zero` → t3 = s2·t3' < 0 与 0 < t3 矛盾 |
| 4 | AZIM_PI_LEMMA_p37 | 标准三 | 取 z' ∈ affGt{u}s∩affLt{u}{a}，`w5cB_coll_in_aff_gt_too` ×2 制非共线，`w5cB_affLt_{1_1_mp→2_1_mpr}` 把 {u}{a} 形升为 {u,v}{a} 形，`w5cB_azim_eq_pi_of_affLt`（azim_frame_spec + zOf 复坐标 → sin=0, cos<0 → θ=π）出 π，azim_eq_azim_iff_alt 两次传递 + azim_compl 两次换位 |
| 5 | IN_AFF_GT_IMP_AZIMEQ_p37 | 标准三 | `w5cB_collinear3_affGt_transfer`（huy/hvy 两点塌缩分支 + 一般分支 hcy：c = fv + fy·c 的加法式重排 add_right_cancel + smul_left_cancel；hcyy 代入 key 后 add_smul + abel）；非共线分支直接 `azim_eq_azim_iff_alt.mpr`（**不 unfold azim**，折叠形式精确匹配），共线分支 unfold + if_pos(Or.inl/inr) |
| 6 | CONT_ATREAL_INJ_PRESERVED_p37 | 标准三 | 逐对 dist-窗口（`Metric.continuousAt_iff` + `Real.dist_eq` 桥 + dist(|X−D|<D/2)→X>0）+ choose + `Finset.min'`（`mem_image.mp (min'_mem)` 解构、`min'_le` 三参、`absurd heq (hinj ⟨hu,hu',hne⟩ t …)`） |
| 7 | CONTINUOUS_POS_PRES_p37 | 标准三 | ¬Collinear→hyv: y⬝ᵥy≠0（norm_sq_eq_dot）→ Gram 行列式 D≠0（投影范数平方 = D/yy，`div_mul_cancel₀`-hcy 重写链 + `sub_div`/`div_self`/`mul_div_assoc`，**零 field_simp**）→ 提取泛函 g 连续（`dotProduct` simp 展开 + `PiLp.continuous_ofLp` + `continuous_finsetSum`）→ g(f r)=a、g(f(r+t))=t1（`div_eq_iff hD` + ring）→ 双 e-窗口 `hef/he` 链 → |g−a|<a/2 ⇒ t1 > a/2 > 0 |
| 8 | IN_AFF_GT_IMP_AZIMEQ2_p37 | 标准三 | 消费 #5 自动升级（`IN_AFF_GT_IMP_AZIMEQ_p37 hx`） |

## 2. 助件清单（18 件 private，全部整文件绿，随 kit 入库）

`w5cB_smul_left_cancel`、`w5cB_evsub`、`w5cB_evadd`、`w5cB_finset3_sum`、
`w5cB_lineMap_pair_smul`（注：lineMap 路线被 line3_mem 取代后为未消费件，保留无碍）、
`w5cB2_line3_mem`、`w5cB_affine3_mem_affineSpan`、`w5cB2_pus3_sum`、`w5cB2_pus3_v`、
`w5cB_affGt_{1_2,2_1,single}_{mp,mpr}`、`w5cB_affLt_{1_1,2_1}_{mp,mpr}`、
`w5cB_nc_second_coeff_zero`、`w5cB_coll_in_aff_gt_too`、`w5cB_collinear3_affGt_transfer`、
`w5cB_azim_eq_pi_of_affLt`。上波遗留坑全部按位修复：`module` 数字字面量标量改 `add_smul+abel`/variable 化；
`Set.mem_insert_of_mem` 显式元素位；rw 方向（`← hset`、`.mpr`）；`if_pos rfl` 改 `if_true`
（True-simproc 先归约条件）；`+ᵥ` 记号在 LA37 不在 scope（line3_mem 改 `vsub_vadd` 显参路线）。

## 3. 残件精确缺口表

**无**。本波工单 7 件全部闭合，Kit-draft-w5cB2.lean 仅存注记（无 sorry 占位）。

## 4. 搬债审计（docs/e2e-reachability-map.tsv）

`grep` 计数（期望全 0）：AFF_GT_SUBSET_AFFINE_HULL21=0、TOW_POINTS_IN_IMP_AFF_GT_SUBSET=0、
COLL_IN_AFF_GT_INTER_EMPTY=0、AZIM_PI_LEMMA=0、IN_AFF_GT_IMP_AZIMEQ=0、
CONT_ATREAL_INJ_PRESERVED=0、CONTINUOUS_POS_PRES=0、LocalAuto37=0、lunar_deform=0。
**零搬债**；本波闭合件只消费 Aff.lean/Azim.lean/AzimLemmas.lean/LuneVolume 惯例 + Mathlib，
全部已在闭包内净证。

## 5. 下波工单（W5c-B 第三波：B3 SUB_LUNAR 分段建议）

1. **SUB_LUNAR_DEFORM_LEMMA_p37 巨证分段**（HOL 528-1830，估 1–1.5 波）：助件基座已全绿，
   按 kit 消费点切 6–8 段。建议首段 = 骨架 + `DISJTINCT_PROPERTY_p37`（已净）+ XRECQNS 变形
   位移引理移植（Deformation.XRECQNS，0.5 波另计）；中段 = HKIRPEP_ALT / LUNAR_IMP_IN_TWO_HAFLS
   （需 LA6 twins 就地重制，单列车道）；尾段 = fan-rho 物质（EDGE_IN_LOCAL_FAN_DET_RHO_NODE、
   IVS_RHO_NODE、CROSS_IN_SAME_DIRECTION、ITER_*，LA5 twins）。
2. **MHAEYJN_CONVEX_LOCAL_FAN_p37** = SUB_LUNAR + XRECQNS_UPDATE（min-窗口组合层）；
   **MHAEYJN_p37** = 双窗口 min 组合（两层闭后约 30–50 行）。
3. 若上段 twins 重制单列，则 B3 只需把 SUB_LUNAR 主体在本地助件基座上逐段搬（HOL 步骤×落点
   表见 w5cB DELIVERY §2，仍然有效）。

## 6. 预算自报

- 工具调用 ~62/120；wall ~2.6h/3h。
- 编译轮次：probe_r1 → probe_r2 → probe_r3 → probe_r4 → probe_r5 → probe_r6 → probe_r7（7 轮整文件级
  ≈ 30 min）+ nameprobe 3 次（div-消去引理名核实：`mul_div_cancel'₀` 不存在，`mul_div_cancel₀` 为
  `b * (a/b) = a` 形，`div_self`/`mul_div_assoc` 可用）+ final_check 1 次（RC=0、0 error、19 sorried）。
- 教训：整文件 4 min/轮的代价下，API 名先小探针核实再进大编译。
