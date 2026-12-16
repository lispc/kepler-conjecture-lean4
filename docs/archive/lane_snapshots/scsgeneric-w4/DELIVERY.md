# DELIVERY — lane scsgeneric-w4 (W4: coplanar_aff_gt_simple_p18, LocalAuto18.lean @ 1911cc4a)

## 0. 状态裁决
**备料式 wave-1（工单 (b) 允许路径）**：目标 `coplanar_aff_gt_simple_p18` 保持 **bare sorry 逐字不变**；
交付 2 个 **真证** `w4sg_*` 私件（`#print axioms` = 标准三），装配所需的第三件
（`w4sg_azim_pi_mem_p18`）已写就并在树内编译到只剩 1 处 `mul_div` 重写方向错误
（r8/r10.log，见 §4），本轮未并入 diff 以保证 kit 100% 可编译。
姊妹件 `coplanar_cross_reduction_p18` 评估：仍 sorry；其 HOL 体（:486-660）消费
EGHNAVX_SCS_p18 + FEKTYIY + COLL_AFF_GT_2_1 + AFFINE_HULL_3_GENERATED，其中
COLL_AFF_GT_2_1 在 LA6（**闭包外**），与目标同源受阻，维持原状（不再单独列缺口）。

## 1. kit 内容（kit-sgw4.diff，只触 lean/Kepler/Text/LocalAuto18.lean，+119/−0）
插入点：目标定理紧前方。git apply --check PASS @1911cc4a 工作树；--stat 单文件。

| 私件 | 陈述（缩写） | 状态 |
|---|---|---|
| `w4sg_azim_plane_p18 {a b x} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hnc : ¬Collinear3 0 a b) (hx : ∃ s t, x - 0 = s•(a-0) + t•(b-0)) : azim 0 a b x = 0 ∨ azim 0 a b x = Real.pi` | 平面内方位二分判据（LA6 `AZIM_COND_FOR_COPLANAR` 的消费形特化到过 0 平面；LA35 `azimPlanePlace_p35` 为 private 不可达，本件为公开重制，标架极坐标 + `exp_eq_exp_iff_exists_int` 整数周期消去） | 真证 ✓ |
| `w4sg_bbs_fan_p18 {s k v} (hk : s.k = k) (hk₃ : 3 < k) (hBB : BBsV39 s v) : Periodic v k ∧ Kepler.Text.Fan.FAN 0 (Set.range v) (Set.range fun j => {v j, v (j+1)})` | BBsV39 结构投影：ConvexLocalFan→LocalFan→FAN（LA1 defs 直取，无需 LA3/LA5 的 p2-载体桥） | 真证 ✓ |

`#print axioms`（probe.log 原文，全名）：
```
'Kepler.Text.w4sg_azim_plane_p18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w4sg_bbs_fan_p18' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. HOL 步骤 × 树内落点表（IUNBUIG.hl:672-906 逐条）
| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `~(k=0)` | omega | 真 |
| FF/V/E 缩写、BBs→periodic+convex_local_fan | LA1 `BBsV39/ConvexLocalFan/LocalFan`（`LocalFan := ∃ hfan : FAN 0 V E, …` 结构直取） | 真（w4sg_bbs_fan_p18 ✓） |
| MMs→BBs | LA27 `mm_BBs_taustar_p27`（闭包内，真证）；LA28 `MMS_IMP_BBS_p28` 闭包外但等价 | 真 |
| fan6 边非共线（`¬Collinear3 0 (v j) (v (j+1))`） | Fan.lean fan6 投影 | 真 |
| injectivity `!a. 0<a ∧ a<k → v i ≠ v(i+a)`（HOL :726-746） | **不需要**：退化子情形改由 azim 定义的 collinear 分支（`Collinear3 v w w2 → azim = 0`）+ fan6 边逐 killed；W4 装配逐字验证过 | 规避 ✓ |
| AZIM_COND_FOR_COPLANAR 前向（coplanar → azim∈{0,π}） | LA6:1117 为 sorry-giant 且**闭包外**（LA18 只经 LA27→LA35 可达 LA5/24/25/2/3 等，无 LA6/7/21/28/31/34/38） | **本轮真证特化** w4sg_azim_plane_p18 ✓ |
| EGHNAVX_COLL_SCS 结论 2/3/4/5 | LA18:501 `EGHNAVX_COLL_SCS_p18` | **sorry（在文件内、已在锥）** |
| COLL_AFF_GT_2_1 + AFF_GT_1_2 展开 | LA6（闭包外）；闭包内等价 API = Geom `affGt_pair_iff`、`azim_eq_zero_iff(_alt)`（真） | 真替换 |
| fan_in_e_imp_neq（Hypermap_iso，树内缺失） | **不需要**：v(i+1)≠v(i+2) 由 fan6 边 (i+1) 直接给 | 规避 ✓ |
| FAN_IN_AFF_GE_IMP_EQ（t2≥0 分支矛盾） | LA5:1660（闭包内，真证，2026-10-08 POS_DIRECT wave） | 真 |
| FEKTYIY（¬coplanar ({0} ∪ V)） | LA27:913 `FEKTYIY_p27` | **sorry（闭包内、已在锥）** |
| MOD 算术（periodic_mod / MOD_EQ_MOD_SHIFT / PERIODIC_IMAGE_EQUAL） | LA18 `periodic_mod_p18`（真，目标后置不可 import-用→已内联副本）+ PackingAuto3/4（闭包内真证） | 真 |
| AFF_GT_SUBSET_AFFINE_HULL / AFFINE_HULL_3_GENERATED / IN_AFFINE_KY_LEMMA | LA7/PA 闭包外；mathlib `spanPoints` 构造可全部真证（spanPoints def = ∃ p₁∈s, v∈vectorSpan, p = v+ᵥp₁） | 真（已写就，见 §4 遗留） |
| AFFINE 平面归属（case-2 j=1：azim π ⇒ w1 ∈ hull{v0,v1,w2}） | `rep_smul_of_zOf`（真）| **已写就** w4sg_azim_pi_mem_p18（单点编译差一处 mul_div 重写方向，见 §4） |

## 3. 净变化预估（搬债口径）
- 本轮 diff：+119/−0，目标体不变（bare sorry）→ e2e 直源 SORRIED **125 → 125（净 0）**，axiom 面 624 不动。
- 若第二波装配完成（消费 EGHNAVX_COLL_SCS_p18 + FEKTYIY_p27，两者均**已在 e2e 锥**——LA18/LA27 本就可达）：
  目标出列 **净 −1**，**零新增 sorried 进锥**（两债均预存在）；LA33-4T1 行 / 5T1 行不因此出列（仍被各自巨人族阻）。

## 4. 第二波精确陈述（缺口清单，按依赖序）
1. `w4sg_mem_affineSpan3_p18 {y a b c} {r s t} (hsum : r+s+t=1) (hy : y = r•a+s•b+t•c) : y ∈ affineSpan ℝ {a,b,c}` — spanPoints 构造（`show y ∈ spanPoints` + `⟨p₁, mem, v, hvec, rfl⟩`）；v ∈ vectorSpan 由 `vsub_mem_vectorSpan` + `Submodule.smul_mem/add_mem`；向量恒等式用 `module`（标量恒等式 module 不吃 `hsum`，需先 `hst : s = 1 - r - t` 代入）。已验证全部 API（mathlib Defs.lean:111/129 + vsub_mem_vectorSpan）。
2. `w4sg_affGt_pair_mem3_p18 {y p q} (hmem : y ∈ affGt {0,p} {q}) : y ∈ affineSpan ℝ {0,p,q}` — 专用版（用点集字面量，Aff.lean `sum_insert_pair_s/v` 三点拆和，无需 toFinset 桥）；**替代**通用 W2（通用版在 toFinset↔Set 桥上翻车 3 轮，r3/r5/r6.log 留档）。
3. `w4sg_azim_pi_mem_p18` — **已 95% 就绪**：唯一残错 `rw [eq_div_of_mul_eq hr2c hx1, mul_div_assoc'' …]`；修正 = 改用 `div_mul_eq_mul_div`（mathlib Group/Basic，a/c*b = a*b/c）**重写 RHS**（r10 显示 pattern 不中是因 rw 全局匹到 LHS——需 `conv_rhs =>` 或等价定位），或直接 `mul_div_assoc'`（三显参 a b c，`a * (b/c) = a*b/c`）反用。r10.log 留档。
4. `w4sg_periodic_shift_p18 {f : ℕ → V3} {k} (hk : k ≠ 0) (hper : Periodic f k) (i x) : ∃ j < k, f x = f (i+j)` — 模算术（Nat.mod_add_mod / Nat.ModEq.add_left + `conv_rhs` 收尾 `Nat.mod_modEq x k`）；r5/r6 留档 3 轮教训：`Nat.add_mod_right` 实签名 = (a+b)%b = a%b；`Nat.mod_eq_mod_iff_modEq` 不存在；omega 不吃非字面模 %。
5. `w4sg_coplanar_mem_span_p18 {p q r} (hnc : ¬Collinear3 0 p q) (hcop : Coplanar {0,p,q,r}) : ∃ μ ν, r = μ•p + ν•q` — 照抄 LA5:556 `la5_coplanar_diff_span` 形（private 不可 import，但逐行可重制）：witness 三点 → vsub_mem_direction → `finrank_span_eq_card`（LI 来自 `COLLINEAR_CROSS_0` + `crossProduct_ne_zero_iff_linearIndependent`，均闭包内公开）+ `finrank_vectorSpan_range_le` + `Submodule.eq_of_le_of_finrank_eq`。**注意**：`Module.finrank`（非裸 finrank）、`direction_affineSpan`（根命名空间）、`Set.Finite.card_toFinset`；finrank_span_le_card 的 toFinset 卡上界改走 `Fintype.card_le_of_surjective`（V3 无 DecidableEq）。r1-r6 六轮错误全谱在 probes/。
6. **装配**（目标体，~150 行）：case azim=0 → EGHNAVX 结论4 (q=2,j=2) + `azim_eq_zero_iff` + barycentric 合成 `hkey : (1-c2*c1)•v(i+1) + -(c2*h1+h2)•v i = 0`（module）+ `Affsign.of_triple` 目标见证（h1<0）；h1≥0 → `FAN_IN_AFF_GE_IMP_EQ`（fan6 边 + (i+2)∈range 杀两条 disjunct）。case azim=π → 结论2/3 夹出 `hreq : azim(i+k−1) = π` → 结论5 (q=2) → V ⊆ hull{0,vi,v(i+k−1)}（j=0 mem；j=1 用 w4sg_azim_pi_mem + affineSpan_mono；j≥2 用结论5(b)+affGt⊆span）→ `Coplanar ({0} ∪ range v)` 与 FEKTYIY_p27 矛盾。**净 −1、零新 sorry**。

## 5. 预算
工具调用 ~118/120；wall ~2h35m（含 10 轮整文件编译 ×~6min，其中 1 次 olean 空窗重试）。
