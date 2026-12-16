# Lane P 交付 — y-kit W2（Face3 收口：tau 桥层）2026-10-23

## 0. 闭合结论

**`ineq_tau3_tauVEF_std` 已收口（真证落位，sorry 删除）。**
W2 逐件全部完成，无新增 sorry、无 def 桩。四目标剩余 = tau4/5/6 三件
（W3 范围）+ fully_surrounded_perimeter_bound（周长 lane，非本链）。

## 1. 填证清单（新增 16 件私件 + 1 公开件 + 1 目标改写，全部自身完全证明）

### §3a' W2 kit（插在目标群之前；wk_* 全 private）

| 件 | 证法摘要 |
|---|---|
| `wk_setSum_congr` / `wk_setSum_insert` | §4b 同名件前置私有副本（setSum-dite 分支 + Finset.sum_insert） |
| `wk_ee_eq_setOfEdge` | ext + FAN_EDGE_EL_V（LocalAuto2，⊆ 方向） |
| `wk_sigmaFan_congr` | setOfEdge v univ E = setOfEdge v V E（ext）后 simp only [sigmaFan, hE] |
| `wk_azimInFan_eq_azimDart` | **localization.hl:1515 `azim_dart_azim_in_fan` 的 dart1 形独立真证**（LocalAuto2 同名件为 _p2 编码且 sorried）：ee = setOfEdge 桥 + sigmaFan-congr + 两分支 if_pos/if_neg 对齐 |
| `wk_rho_eq` | rho_rho_fun（LocalAuto1 已证）+ lmfun 分支（‖v‖/2 ≤ h0）+ 纯 h0=1.26 算术（field_simp+ring；div_le_iff₀ 桥） |
| `wk_norm_bounds` | §9c `yk_norm_v` 前置私有副本（ballAnnulus sdiff 展开） |
| `wk_estd_dist_le` | §9c `yk_in_std` 核心副本（ESTD 展开 + Set.pair_eq_pair_iff 两支） |
| `wk_card_face_ge2` | `CARD_FACE_GE_3_TL` 前半私有副本（face ⊇ {d, f d} 两相异元 ⇒ ncard ≥ 2；W2 的 ℕ-截断桥只需 ≥ 2，未复制后半） |
| `wk_f_surr_tauFun_eq_tauVEF` | **= f_surr_tau_fun_eq_tauVEF（lp_main_estimate:523）**：face_representation 取 dart → 逐元素 `rhoFun(‖e.1‖)·azimInFan e E = azimDart·(1+(sol0/π)(1−lmfun(‖e.1‖/2)))`（wk_rho_eq + wk_azimInFan + mul_comm）→ setSum_congr → `Nat.cast_sub` ℕ/ℝ 截断桥 → ring |
| `wk_face_mem_faceSet` | `Hypermap.mem_darts_iff_face_mem` 一行正向 |
| `wk_orbit3` | ORBIT_MAP_3/ORBIT_MAP_INV_3 折算：3 元轨道 = {x, f x, f²x} 且 f³x = x。collapse 三引理（parity 归纳）+ ncard ≤ k 反证 + f³ = x（injectivity）|
| `wk_sigma_mem_dart1` | sigma_in_dart1 折算（properties_of_setOfEdge_fan mpr） |
| `wk_azimDart_eq_dihV` | **azim_dart_eq_dihV（lp_ineqs_proofs:1096）**：FullySurrounded 给 azimDart < π 排除 2π 分支；fan6（FAN 第 5 合取）直接给 ¬Collinear3 0 v w / 0 v (σ_v w)（DART1_NOT_COLLINEAR(_2) 免移植）；azim_dihv_same（LuneVolume 已证）闭合 |
| `wk_fan3` | **TRIANGULAR_FACE + f_fan_pair3 合并折算**（hypermap_and_fan.hl:1222 + add_triangle:608，8 合取）：轨道三元（wk_orbit3）+ f²d = f⁻¹d（fd³d = d + Equiv.injective）+ f⁻¹d = (σ_v w, v)（wk_sigma_mem_dart1 dart + INVERSE1_SIGMA_FAN 的 inverse1 桥，绕开 TameLp:1913 inverseSigmaFan_eq 前向引用）+ 分量读出 u = σ_v w、u2 = v |
| `wk_tau3_eq_tauFun` | **= tau3_eq_tau_fun（:494）**：面三元显式展开 + 三 dart 的 azimInFan→azimDart→dihV 链（wk_azimInFan + wk_azimDart_eq_dihV + TRIANGULAR_FACE 的 σ_w w' = v / σ_w' v = w）+ rhoFun→rho + setSum_insert×2 + 单点集 simp + (3−2:ℕ)=1 + ring |
| `wk_f_surr_tau3_eq_tauVEF` | **= f_surr_tau3_eq_tauVEF（:542）**：.trans 两步装配 |

### §3a 目标改写（唯一删行：1 sorry 行 + 5 NEEDS 注释行）

`ineq_tau3_tauVEF_std`：JEJTVGB_std3_concl 在 (v1,v2,v3) = (σ_v w, v, w) 上的
12 件数值前提**直接**由 dart1/ESTD（≤ 2h0）+ Packing（≥ 2）+ ballAnnulus（范数）
给出（不经 HOL 的 ys_eq/y4p_eq_y4/y-bounds 路线——那需要把 §9 全套前向复制；
偏差已在证明注记与本文 §5 说明），再 `rw [← wk_f_surr_tau3_eq_tauVEF …]` 回写。

### §9f 追加（件 4）

`y4p_eq_y4`（lp_ineqs_proofs:1497，Dart3 节）：d ∈ dartsK 3 上
y4pFan = y4Fan。§9 既有 yk_invFunFFanPairExt_apply + wk_fan3 的
f d = (w, σ_v w)（fd-像式）直接对消（**f_fan_pair3 卡点解除**）。

## 2. sorry 前 → 后

- 本文件定理证明 sorry：**5 → 4**（收口 ineq_tau3_tauVEF_std）。
- def 桩：0 → 0；新增 sorry：0。
- axiom 探针：`ineq_tau3_tauVEF_std` 与 `y4p_eq_y4` 均为
  `[propext, Classical.choice, Quot.sound]` 标准三。

## 3. 三分类统计

- 机械已填：W2 全部 5 件（件 1 并入 kit：**零新增孪生 def**——canonical
  tauFun/tau3/rhoFun/rho 全在 LocalAuto1，经 LocalAuto16 已在 TameLp 闭包内）。
- 卡桥或外部锚（本波未填，逐枚具名）：
  - `tau_fun_local`（lp_main_estimate:201）：消费 Lvducxu 的
    `AZIM_IN_FAN_EQ_IZIM_E_PRIME`——LocalAuto10:579 为 **sorried 巨件**
    （_p3/IsHypOn_p10 编码，与本链 _p2/TameLp 编码不同构），非机械。
  - `local_diag`（:581）：消费 in_e_prime 的面内边刻画（{v,w} ∈ E + 两端
    ∈ v_prime ⇒ dart ∈ face 的扇面平面性内容），local_lemmas 章未移植。
  - `local_std`/`local_pro`（:598/:625）：f-循环 k < CARD f 枚举的 iff 运输，
    纯 W3 基建（各 ~100+ 行），W2 目标不需要，留 W3 专项。
- 疑似假陈述：0。

## 4. lemma_face_representation 覆盖判定结论（任务书问题 2 的答案）

**定义级覆盖，无需任何 slice kit。** HOL hypermap.hl:2737
`u IN face_set H ⇒ ∃x. x IN dart H ∧ u = face H x` 在 Lean 编码下就是
`Hypermap.faceSet = (fun x => orbitMap H.faceMap x) '' ↑H.darts`
（Hypermap.lean:1008/:981，`setOfOrbits` 即 image）+ `H.face x = orbitMap
H.faceMap x`（:846）的成员展开；且 Hypermap.lean:2794 已有现成公开件
**`Hypermap.face_representation`**（逐字同陈述）， kit 直接引用，
`wk_mem_faceSet` 零行实现（由 `Hypermap.mem_darts_iff_face_mem` 一行给出
正向）。LocalAuto2 的 SLICEV_BIJ/CARD_SLICEF/ejr_generic/EJRCFJD_ALT2
等 20+ 件 slice kit **全部不需要**——它们服务 localization 的 v_prime/e_prime
重述层（tau_fun_local/local_* 的 W3 依赖），与本波链无关。
WAVES.md 风险点 ② 解除。

## 5. 偏差与给 W3 的笔记

1. **装配路线偏差（已注记在目标证明体）**：HOL Face3 链经
   ys_eq + y4p_eq_y4 + y1..y6 lo/hi/std2 给 JEJTVGB 的 12 件数值前提；
   Lean 装配改为 dart1 成员 + ESTD/Packing/ballAnnulus 直接给界
   （y4p = y4 = dist(w,σ_v w) 等恒等由 wk_fan3 吸收）。 faithful 的
   `ineq_tau3_tauVEF`（:680，带三 y-界假设的中间形）**未单独成件**——
   它只是 Std 节的放电中间步，W3 不消费；若要补，需把 §9 的
   yk_invFunFFanPairExt_apply 链前向复制（~80 行）。
2. **文件序债（去重清单）**：目标在 :1960s 而 §9 在文件末，前向引用禁止，
   故 kit 自包含。副本债：`wk_setSum_insert`（= §4b setSum_insert）、
   `wk_norm_bounds`（= §9c yk_norm_v）、`wk_estd_dist_le`（= §9c yk_in_std
   核心）、`wk_card_face_ge2`（= §3a CARD_FACE_GE_3_TL 前半）。下一波文件序
   调整（把 §9 前移或目标后移）后统一去重。
3. **f_surr_tau_fun_eq_tauVEF 是 W3 的直接资产**：Face4/5/6 的
   ineq_tauK_tauVEF（:739/:831/:929）消费 JEJTVGB_std_concl（结论
   dTame ≤ tauFun）+ 本件（tauFun = tauVEF_p2）+ v_prime4/5_eq +
   local_std/pro。**tauFun↔tauVEF_p2 桥（wk_f_surr_tauFun_eq_tauVEF）
   对任意 E 成立**（只要求 FAN + FullySurrounded + V ⊆ ballAnnulus，
   不需要 E = ESTD V），W3 直接复用。
4. **W3 的真卡点**：tau_fun_local 卡 LocalAuto10:579 的 sorried 巨件
   AZIM_IN_FAN_EQ_IZIM_E_PRIME（面内 azim 在 e_prime 限制下不变）；
   local_diag 卡 in_e_prime。两件不解决，Face4/5/6 的 local_* 消费链
   断；但 **ineq_tau4/5/6_tauVEF_std 的Std 装配未必需要 local_***——
   建议下波先侦察 Face4 节（:735-824）的精确消费面再立项。
5. **踩雷沉淀（给 §5.3）**：
   - `f ^ 2 x` 解析为 `f ^ (2 x)`（^ 与应用粘黏）——Equiv.Perm 幂应用一律
     写 `(f ^ 2) x`。
   - `rw [带显式假设的隐式-节变量引理]`（如 faceMapTl_apply，hfan 为节隐参）
     会留 `FAN 0 V E` 旁目标——显式 `(V := _) (E := _) (hfan := hfan)` 喂参。
   - 本 Mathlib：`Set.mem_insert_self` 不存在（用 simp）；`Set.finite_insert`
     是 IFF 且 a/s 隐式（用 `(by simp : (_).Finite)`）；`Set.eq_of_subset_of_ncard_le`
     （非 eq_of_subset_of_ncard），签名 (h : s ⊆ t) (h' : t.ncard ≤ s.ncard)
     (ht : t.Finite)；`Finset.toSet` 不存在（用 `↑s`）。
   - `orbitMap`/`setOfOrbits`/`pow_apply_mem_orbitMap` 在 `Kepler.Text` 命名
     空间（Hypermap.lean:655 的 namespace 先于 :783 的 namespace Hypermap），
     **不加** `Hypermap.` 前缀；`Hypermap.faceSet`/`face`/`mem_face_self`/
     `face_subset_darts`/`mem_darts_iff_face_mem`/`face_representation`
     在 `Kepler.Text.Hypermap` 内。
   - ncard 系：`Set.ncard_le_ncard (hst) (ht : t.Finite)` 第二参是**大集**
     的 Finite；`ENat.coe_toNat` 需要 ¬= ⊤ 侧条件；`Set.ncard_def` 是 rfl。
   - rw 链中 `rw [hσw]` 若目标多项含 σ_v w 会报 Dependent elimination
     failed——改 `exact congrArg (dihV 0 w (σ_v w)) hσw`（congrArg 显式
     函数部分应用）。
   - `Equiv.apply_eq_iff_eq_symm_apply` 只有 e 一个显式参：`(… _).mp hz`
     （不是 `_ _ _`）。
   - 本 toolchain 的 ENat/ncard 路线：有限性从 `h3 : ncard = 3` 取 =
     `Set.finite_of_encard_le_coe (k := 3)`（hmm rw [Set.ncard_def] 不可
     在写侧用——ncard 在目标里是 coe 形时直接 `rw [← ENat.coe_toNat h, h3]`）。
6. **未动的陈旧文本**（纪律：不改陈述/文档冻结行，只记录）：目标定理的
   docstring 仍写"骨架占位"；模块头 :7 仍写"五件"。编排者收尾时可顺手刷新
   （或留给 SF 波）。

## 6. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → 0 error
  （/tmp/w2_iter8.log、/tmp/w2_iter9.log，EXIT=0 自然退出；警告仅
  unused-variable/linter 与 4 处既有 sorry 声明警告）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build
  nice -n 19 lake build Kepler.Text.TameLp` → **EXIT=0，0 error，
  "Build completed successfully (8747 jobs)"**（/tmp/w2_finalbuild.log）。
- axiom 探针：两件新公开件均为标准三（见 §2）。
- diff：vs 动手前备份 /tmp/origTameLp_w2.lean（md5 71ea320a…）为
  **+630/−6**（删 1 sorry 行 + 5 NEEDS 注释行；新增行零禁词，
  FORBIDDEN-COUNT=0 机检）。
