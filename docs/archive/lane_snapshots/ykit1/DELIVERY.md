# Lane N 交付 — y-kit 章（侦察 + 定义层首波 W1）2026-10-23

## 0. 首波件清单（33 件，全部自身完全证明，零新增 sorry/def 桩）

新增于 TameLp.lean §9（:5792-6118，纯追加，零删行）：

**9a. y_fan 定义族（9 defs，lp_ineqs_defs.hl:16-23,34 忠实镜像）**
`y1Fan`/`y2Fan`（dart 分量范数）、`y3Fan`/`y5Fan`（invFun f 的分量范数/
二元组距离）、`y4Fan`/`y9Fan`（f d 的二元组距离；HOL :19/:23 逐字同式，
保留双名）、`y6Fan`（dart 二元组距离）、`y4pFan`（dist d.2 (inv f d).1）、
`y8Fan`（y5Fan∘inv f）。apex 0 烤定；HOL 二元组距离 `dist (v,w)=‖v−w‖`
折算为 `dist d.1 d.2`（§7 arc kit 同约定）。

**9b. 逆映射显式形（4 件）**
- `yk_invFunFFanPairExt_apply` —— **INVERSE_F_FAN_PAIR_EXT_EXPLICIT**
  （hypermap_and_fan.hl:519）逐点折算：invFun(fFanPairExt) 在 dart1 上
  = `(σ_v w, v)`、dart1 外恒等。路线 = 双向复合（g∘f = id 经
  inverse_sigma_fan_comp + extensionSigmaFan 折叠；f∘g = id 经
  inverseSigmaFan_eq + fFanPair_mem_dart1）→ LeftInverse.injective +
  Function.invFun_eq。
- `yk_fd_in`/`yk_ifd_in`（= HOL fd_in/ifd_in :1511/:1518，dart1 折算形）；
- `yk_in_dart_inV`（= PAIR_IN_DART_OF_FAN，dart 分量 ∈ V）。

**9c. 支撑估计（4 件）**
`yk_norm_v`（norm_v :1204：V ⊆ ballAnnulus ⟹ 2 ≤ ‖v‖ ≤ 2h0）、
`yk_dart1_eq`（FullySurrounded ⟹ dartOfFan = dart1OfFan，经
SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL + dartOfFan_eq_dart1_of_surrounded）、
`yk_pack_dist`（pack_dist :1219 dart1 形，Packing.dist_ge_two）、
`yk_in_std`（in_std :1539：E = ESTD V ⟹ dist ≤ 2h0 ∧ ≤ 3，
`Set.pair_eq_pair_iff` 分情况 + 2h0 = 2.52 norm_num）。

**9d. y 界（16 枚，Dart/DartMore/StdDart-Inner 三节）**
lo/hi 基础八枚：`y1_lo`/`y1_hi`/`y2_lo`/`y2_hi`（norm_v 直推）、`y6_lo`
（pack_dist）、`y3_lo`/`y3_hi`（ifd_in 链）、`y4_lo`/`y5_lo`（fd/ifd +
pack_dist）。
std 族八枚（E = ESTD V）：`y4_hi_std`/`y5_hi_std`/`y6_hi_std`（≤ 3）、
`y4_hi_std2`/`y5_hi_std2`/`y6_hi_std2`（≤ 2h0=2.52）、`y8_hi_std`/
`y9_hi_std`（≤ 2.52，Face4/6 Std 装配直接消费）。

**9e. ys_eq（2 枚，Nonlinear-Y 节）**
`ys_eq`（:2187，6 合取定义展开，核心 = 9b 显式逆）+ `ys_eq_alt`（:2241，
投影形）。

## 1. 波次计划（侦察主交付，全文见 WAVES.md + DEP_MAP.tsv）

y-kit 章横跨两个 HOL 文件（修正 G 的指引：Face3-6/MainEstimate 在
**lp_main_estimate-compiled.hl**，非 lp_ineqs_proofs）：

- **W1（本轮已落地）**：定义层 33 件（上清单）。
- **W2（Face3 收口，估 450-650 Lean 行）**：defs rhoFun/tauFunTl/tau3Fun
  （main_estimate:23/25/28）→ tau3_eq_tau_fun(:494) + f_surr_tau3_eq_tauVEF(:542)
  → **最难件 f_surr_tau_fun_eq_tauVEF(_alt)**(:523/:533，消费 Local_lemmas 章
  `lemma_face_representation`；动手前先对 LocalAuto2 的 slice kit 存量
  （SLICEV_BIJ/CARD_SLICEF/ejr_generic/EJRCFJD_ALT2 等 20+ 件已证）做映射，
  可能已覆盖) → tau_fun_local(:201) + local_diag/std/pro(:581/:598/:625)
  → y4p_eq_y4(proofs:1497，卡 f_fan_pair3) → 装配 ineq_tau3_tauVEF(:680)
  → **ineq_tau3_tauVEF_std(:714) 收口**。
- **W3（Face4/5/6 + 四目标收口，估 500-700 行）**：v_prime_eq/v_prime4_eq/
  v_prime5_eq(:213/:231/:244) + y78_eq/y9_eq(proofs:2205/:2233) +
  quad/pent_diags_imp(:258/:280) → ineq_tau4/5/6_tauVEF(:739/:831/:929，
  各消费 JEJTVGB_std_concl[LocalAuto1:580]) → 四件 _std 装配
  (:796/:893/:992，各 4 步机械：W1 的 y4/5/6_hi_std2 + y8/y9_hi_std)。

## 2. 四目标剩余缺口（更新 G 的 NEEDS 注记）

- `ineq_tau3_tauVEF_std`：W1 已清其全部 y-kit 依赖；剩余 = W2 的
  f_surr_tau3_eq_tauVEF 链 + y4p_eq_y4 + 装配。无 W2 之外卡点。
- `ineq_tau4/5/6_tauVEF_std`：W1 已清 std2 族（y4/5/6/y8/y9 ≤ 2.52 全就位）；
  剩余 = W2（tau 桥层）+ W3（FaceK 中段 + 装配）。**无 Std2/MainEstimate
  之外的卡点**；G 提到的 `f_surr_localization_convex_local` 不在消费面
  （tau_fun_local 消费的是 `lemma_face_representation`）。
- 风险三项（W2/W3 预警，WAVES.md §2）：①tau_fun 的 ℕ-减法截断 vs
  tauVEF_p2 的 ℝ-减法（face < 2 元分支，CARD_FACE_GE_3_TL 可挡）；
  ②lemma_face_representation 若 LocalAuto2 存量覆盖不了是 W2 唯一外部缺口
  （fallback 从 slice kit 重推 ~80 行）；③lp_fan 五合取 = Lean LpFan
  逐项同形，直接拆 hlpfan。

## 3. sorry 前 → 后

- 本文件定理证明 sorry：5 → **5**（本轮不碰四目标本体，按任务书纪律）。
- def 桩：0 → 0；新增 sorry：0。

## 4. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → 0 error
  （/tmp/yk1_iter3.log，EXIT=0 自然退出）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build
  nice -n 19 lake build Kepler.Text.TameLp` → **EXIT=0，0 error，
  "Build completed successfully (8747 jobs)"**（/tmp/yk1_finalbuild.log）。
- axiom 探针：`yk_invFunFFanPairExt_apply`/`ys_eq`/`y6_hi_std2` 均为
  `[propext, Classical.choice, Quot.sound]` 标准三。
- diff：vs 动手前备份 /tmp/origTameLp_yk.lean **+328/−0**（纯追加）；
  新增行零禁词（sorry/admit/native_decide）。

## 5. 三分类统计（W1 视角）

- 机械已填：33（9 defs + 24 theorems）
- 卡桥或外部锚：0（W1 范围内；W2/W3 卡点已逐枚具名于 DEP_MAP.tsv）
- 疑似假陈述：0（y-kit 全部件与 HOL 逐字同义；编码偏差 dart_of_fan→dart1
  已在块头注记论证——四目标 darts_k 消费本就在 dart1 上）

## 6. 踩雷记录（供 §5.3 收录）

1. **ite 条件的 defeq 陷阱再+1**：`if_pos h` 的前提 h 必须与 ite 条件
   **语法同形**——dart1OfFan 成员（`d ∈ {d | {d.1,d.2} ∈ E}`）与
   `{d.1, d.2} ∈ E` defeq 不 syntactic，if_pos 静默失配（unsolved goals
   形式出现）。先把成员前提造成立即可用的形状再用 if_pos。
2. **rw 多出现改写殃及 ite 条件**：`rw [hfe]` 会把目标里 if 条件内的同型
   项一并改写，使后续 if_pos 失配——先证好"改写后形状"的成员前提
   （hfp : fFanPair e = pair 是 rfl），再整体 rw。
3. **Function.LeftInverse.injective 需具名 (g := ...)**：g 为 if-表达式
   lambda 时不能从 hgf 反推（eta-expansion 不自动），显式 `(g := fun e => ...)`
   喂参。
4. **FAN_in_setOfEdge 合取是右嵌套四元**：`.1`/`.2.1`/`.2.2.1`/`.2.2.2`
   （v ∈ V、w ∈ V、w ∈ soe v、v ∈ soe w）；不是扁平四槽。
5. h0 算术：`norm_num [h0]` 直接算 `(2:ℝ) * h0 = 2.52`（h0 = 1.26 是
   纯 def，可展开）。
6. **Set.pair_eq_pair_iff** 在本快照可用（{a,b} = {c,d} 的双情况刻画），
   in_std 类"无序对距离"题的现成工具。

## 7. 状态

- 锁构建绿（8747 jobs，EXIT=0）；TameLp sorry 警告面仍恰 5 处
  （fully_surrounded_perimeter_bound + 四目标）。
- 交付物：TameLp.lean 副本（md5 71ea320a14890a4a1ee582dc61e892c9，与
  /tmp/p4pB 工作文件逐字节一致）+ WAVES.md + DEP_MAP.tsv + APPLY.md +
  MD5SUMS + 本文件。
