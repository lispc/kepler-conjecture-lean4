# Lane G 交付 — TameLp 六债（侦察 + 机械件试填）2026-10-23

## 0. 六件分类总表（本线最有价值的产出）

| # | 定理（原行号） | 定级 | 卡点 / 路线 |
|---|---|---|---|
| 1 | `fully_surrounded_perimeter_bound`（原:839） | **卡具名桥（2 座）** | ① LocalAuto7.lean（= polar_fan.hl 移植）周长 lane `WSEWPCH`/`FAN_PERIMETER`/`BGMIFTE` 全是 faithful **sorry 陈述**；② Local_lemmas 章的 `f_surr_localization_convex_local`/`lemma_face_representation`/`sum_face_rho_node1` 未移植。三桥齐备后按 HOL 五步机械装配。原位 NEEDS 注记已留。 |
| 2 | `sum_tauVEF_upper_bound`（原:926） | **机械可填（已填 ✅）** | 原 NEEDS 注记过时（见 §2 侦察降档）。已真证明 + 锁构建绿。 |
| 3 | `ineq_tau3_tauVEF_std`（原:941） | **卡 y-kit 章（GIANT 移植）** | 需 lp_ineqs_proofs 的 Face3 节 `ineq_tau3_tauVEF` + Std2 节 `y4/y5/y6_hi_std2`，上游 `f_surr_tau3_eq_tauVEF`/`ys_eq`/`y1..y6_lo,hi`/`y4'_eq_y4` 全树未移植（~1000 行章）。 |
| 4 | `ineq_tau4_tauVEF_std`（原:949） | **卡 y-kit 章（同上）** | 另需 Face4 节 `f_surr_tau_fun_eq_tauVEF`/`tau_fun_local`/`f_surr_localization_convex_local`。 |
| 5 | `ineq_tau5_tauVEF_std`（原:957） | **卡 y-kit 章（同上）** | 同 tau4。 |
| 6 | `ineq_tau6_tauVEF_std`（原:965） | **卡 y-kit 章（同上）** | 同 tau4。 |

**合计：填 1 / 卡桥 5（其中 4 件同根 = y-kit 章 GIANT 移植波，1 件 = Polar_fan 周长 lane + Local_lemmas）。无假陈述发现（六件全部与 HOL 逐字同义）。**

## 1. 填证清单

- `sum_tauVEF_upper_bound`：**confV 桥**（`p6g_fullySurrounded_conforming`，按 §4
  `contraveningConformingTl` 同模板 40 行机械构造——`surroundedNode` 在定义上
  只是 `FullySurrounded` 的逐 dart 弱化）→ ConformingAuto6
  `SUM_SOL_IN_FACE_SET_EQ_4PI`（面集 sol 和 = 4π）+ `p6g_hrxefdm`（面集双和 =
  2π·scriptL）+ 逐面恒等式 `p6g_face_tauVEF`（HOL `tauVEF_alt2_alt` 折算，sol
  方程取 `conformingSolidAngleFan` 第五合取项）+ 纯算术
  （(1+c)·4π − c·2π·scriptL = 4π − (2·scriptL−4)·sol0 ≤ 4π − 20·sol0）。

新增私件（全部自身完全证明）：
`p6g_sol0_pos`、`p6g_setSum_finsum`（setSum↔finsum 桥）、
`p6g_fullySurrounded_conforming`（confV 桥）、`p6g_face_tauVEF`（tauVEF_alt2_alt）、
以及 **5 件前向阻塞副本** `p6g_orbit_partition`/`p6g_img_sum_injOn`/
`p6g_azimDart_iterate_eq`/`p6g_node_sum_azim`/`p6g_node_sum_azim_lmfun`/
`p6g_hrxefdm`（= §7a/§7b 同名 private 的逐字副本；**同文件禁前向引用**——
本定理位于 §3b 而 HRXEFDM kit 在 §7b，只能复制；块内已注明待文件序调整后去重）。

新增 import：`Kepler.Text.ConformingAuto6`（其闭包 = PlanarityAuto16 +
ConformingAuto4/5 + ConformingDefs，**不回 TameLp/Assembly/TameSpine**，无环）。

## 2. sorry 前 → 后

- 本文件定理证明 sorry：6 → **5**（填 1）。
- def 桩：0 → 0（本文件无 def 桩）。
- 新增 sorry：0（五件副本零 sorry；axiom 面探针：
  `sum_tauVEF_upper_bound depends on axioms: [propext, Classical.choice, Quot.sound]`）。

## 3. 三分类统计

- 机械未填：0
- 卡桥或外部锚：5（逐枚具名见 §0 表）
- 疑似假陈述：0

## 4. 四问题答案（给下一波的地图）

### (a) Euler 特征 F−E+N=2：树里没有，但也不需要
全树 grep euler/Euler/char_plane/faceCount：唯一命中是 `eulerA_x`（Solovay 项名）
与 Graphs 章 `faceCountMax_bound`（另一编码，不相干）。**关键发现：Lean 编码下
sum_tauVEF 根本不消费 Euler 关系**——HOL 的 `fully_surrounded_sum_sol` 在 Lean 侧
被 ConformingDefs 的编码吸收：`conformingFan`/`SUM_SOL_IN_FACE_SET_EQ_4PI`
（ConformingAuto6:735）直接以 `hypermapOfFan.faceSet` + `dartsetLeadsIntoFan`
陈述（HOL 的 hypermap1_of_fanx ↔ hypermap_of_fan iso 传输层
`fan_hypermaps_iso_explicit2`/`iso_face_set`/`hyp_iso_inj` 在 Lean 编码中整体消失）。
**下一波不必移植 Euler。**

### (b) confV：可机械构造（已做）
HOL confV = `fully_surrounded_imp_conforming`（add_triangle-compiled.hl:651，
3 步：PIIJBJK + fully_surrounded_imp_fan80 + fully_surrounded_card_set_of_edge1）。
Lean 侧 `surroundedNode V E v`（Fan.lean:215）= `∀ d ∈ dartOfFan, d.1 = v →
azimDart < π`，即 `FullySurrounded` 的弱化——TameLp:980 的
`contraveningConformingTl`（Contravening 版 confV）整套模板可复用，仅把
surroundedNode 输入换成 FullySurrounded 的逐 dart 弱化。已落地为
`p6g_fullySurrounded_conforming`。**凡需 confV 的 lane 都可引用同模板。**

### (c) Face3 链四件缺的具名桥（逐枚）
- 共同根：lp_ineqs_proofs-compiled.hl（3162 行）的四个 section 未移植：
  - FullySurrounded 节：`fully_surrounded_sol`、`fully_surrounded_sum_sol`、
    `tauVEF_alt1/2/2_alt/3`、`ys_eq`、`y4'_eq_y4`、`y1_lo..y6_lo`、`y1_hi..y6_hi`
  - Face3/4/5/6 节：`ineq_tauK_tauVEF`（各自消费 JEJTVGB_*_concl）
  - Std2 节：`y4/y5/y6_hi_std2`
  - MainEstimate 节：`tau_fun_local`、`local_diag`、`local_std`、`local_pro`
- Local_lemmas 章未移植：`f_surr_localization_convex_local`、
  `LOFA_IMP_CARD_FF_V_EQ`（✗ 其实已在 LocalAuto5:6041！注意 localFan_p2 前提）
- 已证可引：`COMPONENTS_HYPERMAP_OF_FAN`（TameLp:544）、
  `PIIJBJK`（ConformingAuto21:903）、`JEJTVGB_std_concl`/`_std3_concl`
  （LocalAuto1:580/589，Prop-def 就位等消费）、`SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL`
  （TameLp:680）。
- **攻击顺序建议**：先移 y-kit 的定义节（y1..y9_fan 是 sigma_fan 四元组的
  初等不等式，`ys_eq` 是恒等式重排）→ Face3 → Std2 → 四件 _std 机械装配。

### (d) Polar_fan / Local_lemmas 的 HOL 源
- `polar_fan.hl`：lean/scripts/local/polar_fan.hl（3362 行，2 defs + 49 theorems）
  **已移植为 LocalAuto7.lean**——15 件机械已证；周长 lane（`BGMIFTE`、
  `FAN_PERIMETER_INVARIANT(_CARD_V)`、`FAN_PERIMETER`、`WSEWPCH`）是 faithful
  **sorry 陈述**（LocalAuto7 头部 DISCHARGES 约定：等 Local-Fan 章 hypermap kit）。
  → fully_surrounded_perimeter_bound 的解锁钥匙 = LocalAuto7 周长 lane 的填证
  （BGMIFTE = 极扇对偶，深几何）+ Local_lemmas 的 localization 凸性件。
- `local_lemmas.hl`：lean/scripts/local/local_lemmas.hl（7463 行）**未整体移植**；
  散件已进各章（AZIM_LE_PI_EQ_DIHV 在 LocalAuto5 等）。另 local_lemmas1.hl 存在。

## 5. 踩雷记录（新沉淀，供 §5.3 收录）

1. **grep 错误计数双格式再+1**：`error(lean.unknownIdentifier):` 形不匹配
   `(^|[ :])error:`——本轮 iter6 计 1 实为 3，漏看两轮。收工自查用
   `grep -cE '(^|[ :])error'`（无冒号）最稳。
2. **hypermapOfFan 实例烤定**（TameLp 内实测）：`hypermapOfFan` 结果类型的
   DecidableEq 在 Fan.lean 烤定为 `instDecidableEqProd`，而 TameLp（import
   LocalAuto2 后）instance 合成偏好 `dartDecEq2` → **点投影 `.faceSet` 在
   TameLp 内直接写会实例失配**。必须 `@Hypermap.faceSet (V3 × V3)
   (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan)` @ 显式。
   但 faceSet/darts 等**字段投影本身实例无关**，两侧相等可 `rfl`
   （dartsTl_eq 同型）。
3. **ConformingDefs 的 let-合取**：`conformingSolidAngleFan` 实例化后类型含
   `have U := ...` let——用类型 ascription `have h6 : T := h5.2.2`（投影强制
   zeta）比 `rw ... at h5` 稳。
4. **finsum/setSum 桥**：`finsum_mem_coe_finset`（Finprod，to_additive 产物）+
   `Set.Finite.coe_toFinset`；`rw [← hs.coe_toFinset]` 有 motive 风险时改
   `conv_lhs/conv_rhs => rw [...]`。
5. **`∑ x ∈ t, π`（Finset.sum_const）**：产 ℕ-smul，桥是 `nsmul_eq_mul`
   （`smul_eq_mul` 对 ℕ-smul 不匹配，playbook ㉒ 再+1 实证）。
6. **rw 加括号敏感**：`a + (∑ ... - c)` vs `a + ∑ ... - c` 不 defeq——rw 后
   exact 前先对照 pretty-print 的括号结构。
7. **同文件前向引用**（LA5 教训再实锤）：HRXEFDM kit 在 §7b 而消费在 §3b，
   只能复制私件（已注明去重债）。
8. `H.face_finite d`（x 显式、无需 hd）与 `Hypermap.face_subset_darts H hd` 的
   签名不对称，写前先 grep 原件。

## 6. 状态

- env-lean 终查：0 error（/tmp/tamelp6_iter13.log）
- 闸门同款锁构建：`source /tmp/kepler_build_lock.sh && lock_build lake build
  Kepler.Text.TameLp` → EXIT=0，0 error，"Build completed successfully
  (8747 jobs)"（/tmp/tamelp6_finalbuild.log）
- TameLp sorry 警告面：恰 5 处（:839/:1453/:1466/:1477/:1486 = 五件卡桥件）
- diff：+539/−13（删 1 sorry 行 + 12 注释行；新增行零禁词）
