# Lane AD 交付 — y-kit W5（W2 前段：face-reversal 轨道簿记件 + LocalFan 构造开段）2026-10-24

## 0. 闭合结论

**checkpoint 1（FAN 0 (vPrime, ePrime) 继承）已闭合（真证落位）；
face-reversal 轨道簿记件以"轨道交错"真形式落地（字面陈述勘误为假，见 §4）；
checkpoint 2/3 的无几何骨架落地，几何残差诚实止步（施工图已写入文件 §9h.1）。**

新增 **27 件**（26 定理 + 1 def，全 private、零消费者、零新增禁词桩），追加于
TameLp.lean §9h（文件末 `end` 前，纯追加 +448/−0）。e2e 恒 4（W1/W2 半成品零消费）。

## 1. 填证清单（按文件内顺序；yk2_* 全 private）

### §9h.0 workhorse 层（AzimBridge.lean:213-239 private 副本 + 对合 + 交错）

| 件 | 证法摘要 |
|---|---|
| `yk2_darts_coe` / `yk2_mem_darts_iff` | hypermapOfFan 的 darts coe 桥（`finite_dart1_fan |>.coe_toFinset`）。 |
| `yk2_apply_nodeMap/faceMap/edgeMap` | 三映射在 dart1 上的显式 apply（AzimBridge private workhorses 自带副本：`unfold hypermapOfFan extendPerm` + `Equiv.ofBijective_apply` + `Fan.res` + coe_toFinset）。 |
| `yk2_mem_dart1_pair_comm` | dart1 对交换封闭（{d.1,d.2} = {d.2,d.1}，ext;simp;tauto）。 |
| `yk2_edgeMap_involutive` | **edgeMap 对合**（eFanPair 全局对合 + dart1 封闭；Perm.ext + by_cases）。 |
| `yk2_gen_interleave_fw` / `yk2_gen_interleave_bw` | **comp_eq_one 路线交错主恒等式**（一般 Hypermap + edgeMap 对合）：`edgeMap = nodeMap * faceMap` 与 `nodeMap = edgeMap * faceMap⁻¹`。原料 = Hypermap.lean:836 `nodeMap_mul_faceMap` 现成 + 群消去（inv_mul_cancel_left / mul_inv_cancel_right，根名）。 |

### §9h.0 轨道层（face-reversal 真形式 + 两端簿记）

| 件 | 证法摘要 |
|---|---|
| `yk2_faceOrbit`（def） | 面轨道缩写（@-钉定 instProd 实例；b = 基 dart）。 |
| `yk2_faceOrbit_closure` / `_symm_closure` | 轨道 faceMap 闭包/逆闭包（pow_succ' + mul_apply；逆侧经 PermutesOn.exists_pow_eq_inv）。 |
| `yk2_faceOrbit_subset_dart1` | face_subset_darts（@-显式，auto-bound x 在 H 前）+ coe 桥。 |
| `yk2_node_apply_eq_edge_faceInv_apply` / `yk2_edge_apply_eq_node_face_apply` | 交错点式：`n d = e (fc⁻¹ d)`、`e d = n (fc d)`（@-实例化一般引理 + mul_apply rfl）。 |
| `yk2_face_node_image_eq_edge_image` | **轨道交错件（face-reversal 真形式）**：`n '' f = e '' f`——面轨道的 nodeMap 像 = edgeMap 像 = reverse f。Subset.antisymm + 点式件 + 轨道闭包。 |
| `yk2_dart_fst_snd_mem_V` | dart 两端 ∈ V（FAN_in_setOfEdge 折算）。 |
| `yk2_face_fst_mem_vPrime` / `yk2_face_snd_mem_vPrime` | **面轨道两端 ∈ vPrime**（AA "w 侧成员"的真内容）：fst 侧见证 = dart 本身；snd 侧见证 = faceMap 的像（faceMap 轨道闭包，非 reversal）。 |
| `yk2_face_dart_mem_ePrime` | 面轨道 dart 的底边 ∈ ePrime（见证 (d.1, d.2)）。 |
| `yk2_mem_E_singletons_transfer` | fan7 大集转移：ePrime ∪ singletons(vPrime) ⊆ E ∪ singletons(V)。 |

### §9h.0 checkpoint 1 capstone

| 件 | 证法摘要 |
|---|---|
| `yk2_FAN_vPrime_ePrime` | **FAN x (vPrime, ePrime) 继承**（HOL IMP_FAN_V_PRIME_E_PRIME，WRGCVDR.hl:2780 的 Lean 折算）：⋃₀ePrime ⊆ vPrime（两端簿记）、Graph/fan6（边直传）、fan1（Finite.subset + b.1 非空）、fan2（⊆V）、fan7（大集含入后结论逐字相同）。 |
| `yk2_setOfEdge_ePrime_eq` | **受限扇 setOfEdge 刻画**（checkpoint 2 键石）：`setOfEdge v vPrime ePrime = {u | u ∈ V ∧ ((v,u) ∈ f ∨ (u,v) ∈ f)}`——⊆ 侧零轨道假设；⊇ 用 pair_eq_pair_iff + 两端簿记。 |
| `yk2_orbit_subset_of_closed` / `yk2_pow_agree` / `yk2_orbit_ext_of_agree` | **抽象轨道外延骨架**（LOCALIZE_PRESERVE_FACE 的无几何部分）：fc′ 与 fc 在 fc-轨道上逐点一致且映 f 入 f ⟹ fc′-轨道 = f。 |
| `yk2_dart1_ePrime_eq_union_swap` | **受限 dartset 分解**：`dart1OfFan (vPrime, ePrime) = f ∪ swap '' f`（Dih2k card = 2K 的集合层前置；分解零单射性假设）。 |

## 2. LocalFan checkpoint 状态（Y 的 WAVES.md §W2c 拆分）

| checkpoint | 状态 |
|---|---|
| 1. FAN 0 (vPrime, ePrime) 继承 | **✅ 闭合**（`yk2_FAN_vPrime_ePrime`）。AA 判定正确：真前置是轨道簿记而非 fan1/2/6/7 本身，但内容 = faceMap 轨道闭包（w 侧），非字面 reversal。 |
| 2. FF = 受限 faceMap 轨道 | **骨架 ✅ + 几何残差诚实止步**。已归约为 `yk2_orbit_ext_of_agree` 的 ②：`∀ d ∈ f, H′.faceMap d = H.faceMap d` ⟸ |N′(w)| = 2 ⟸ 面圈顶点两两相异（W2a；HOL = simple_hypermap 经 fully_surrounded_simple_hypermap = Hypermap_iso.fan_hypermaps_iso + Conforming.SRPRNPL，全树未移植）。施工图已写入文件 §9h.1 的 NEEDS 注记。 |
| 3. Dih2k | **前置 ✅**（`yk2_dart1_ePrime_eq_union_swap` 给 darts′ = f ∪ reverse f）；card = 2K 还需 f ∩ reverse f = ∅（⟸ v ≠ w + 单圈性）与 HasOrders 三件（n′/e′ 对合可由 2 元 σ′ + eFanPair 计算），同依赖 ②，随 checkpoint 2 一起收。 |

## 3. 三分类统计

- 机械已填：27 件全部自身完全证明（零 sorry、零 def 桩、零 native_decide）。
- 卡桥或外部锚（1 处，具名）：checkpoint 2 几何残差 σ′ 一致——卡 **simple_hypermap
  移植**（Conforming.SRPRNPL + Hypermap_iso.fan_hypermaps_iso）或 **W2a 单圈性**
  （面圈顶点两两相异，LOFA_IMP_CARD_FF_V_EQ 同内容）——两件均在 W2a/W6 范围。
- 疑似假陈述：**1（勘误）**——见 §4。

## 4. 陈述问题清单（供编排者合入 WAVES/DEP_MAP）

1. **AA 修正指认的字面 face-reversal 陈述为假**：`(v,w) ∈ f → (w,v) ∈ f`
   （f = hypermapOfFan 的 faceSet 成员，全扇面轨道）不成立——全扇面轨道单向，
   每条无向边的两个 dart 分属相邻两面。三角扇实例（V = {v0,v1,v2}、E = 三条边、
   2 元邻居集下 σ⁻¹ = σ）手算：faceMap 轨道 = {(v0,v1),(v1,v2),(v2,v0)}，
   不含任何反向 dart。反例在受限扇（ePrime 层）同样成立（受限面轨道 = K 元正向）。
   **真前置（HOL DIH_K_HYP_E_PRIME:2088 / FF_DISJOINT_ITS_IMAGE_CARD_EQ:1423 实证）
   = 本块落地的轨道交错件**：`n '' f = e '' f`（= reverse f）+ 两端 vPrime 簿记
   + `f ∩ n(f) = ∅`（未落，依赖单圈性）。Dih2k 的 card = 2·K 恰恰**需要**
   f 与 reverse f 不交（与字面 reversal 封闭相反）。
2. DEP_MAP.tsv "LocalFan 构造 150-200 行"预估基本准（本块 448 行含 workhorse
   副本与抽象骨架；checkpoint 2/3 残差估计再 +150–250 行）。

## 5. 给下一波（W3 装配 / W6 W2 残差）的笔记

1. **W3 装配波不受残差阻塞的部分**：tau 装配的 ①③④⑤⑥ 全部就绪或按 V 的
   §0.3 绕行；唯一等 checkpoint 2/3 的是 `ConvexLocalFan` 的 LocalFan 合取支
   （wedge 合取支走 AA W1c + W1b，与本波无关）。
2. **W6 残差收口顺序（按文件 §9h.1 NEEDS）**：单圈性（W2a 面圈顶点两两相异）
   → hagree ②（2 元 σ′ 交换性：`permutes_sigma_fan` + N′(w) = {pred, succ}）
   → `yk2_orbit_ext_of_agree` 闭环 = LOCALIZE_PRESERVE_FACE → f ∩ swap f = ∅
   + card 拼接 → Dih2k。
3. **复用面**：yk2_* 全 private 零消费；`yk2_apply_*` 三件是 AzimBridge private
   workhorses 的 TameLp 侧唯一副本（后续 W6 直接用，勿再复制）；
   `yk2_gen_interleave_fw/bw` 是一般 Hypermap 引理，任何带 edgeMap 对合的超图可复用。
4. **踩雷沉淀（供 §5.3 增补）**：
   - `open Classical` 缺失时 dart1OfFan 成员的 if-Decidable 合成失败（探针实测）。
   - `(hypermapOfFan …)⁻¹` 的 ⁻¹ 粘到 Hypermap 项（Inv (Hypermap …) 无实例）——
     Perm 逆一律显式 `Equiv.Perm.symm`/have 转写；`Inv.inv` 与 `Equiv.symm` 头不同
     （kabstract 不认），rw 前先 have 转写。
   - `Equiv.Perm.mul_assoc / mul_inv / mul_inv_cancel_right / one_mul / pow_succ'`
     均非 Perm 命名空间——群引理用根名（mul_assoc、mul_inv_cancel_right、
     inv_mul_cancel_left、pow_succ'、pow_add、mul_inv_cancel_left）。
   - `@Hypermap.face_subset_darts α inst x H hx`——auto-bound x 排在 H **之前**。
   - 一般引理实例化 fan 超图时 `[DecidableEq α]` 会被合成成 dartDecEq2——一律
     `@lemma α (fun a b => instDecidableEqProd a b) H hinvo` 整体 @-钉。
   - `hfan.2.1 hEe` 型应用：`∀ e ∈ E, P e` 的 e 是**显式**首参——先喂边再喂成员
     （`hfan.2.1 {v,w} hEe`）。
   - ⋃₀ 成员要先 `Set.mem_sUnion.mp` 再 setOf 展开（两层结构，直接 rcases setOf
     会产生 `v e` 垃圾项）。
   - `rintro ⟨d', hd', rfl⟩` 的 rfl 会消掉目标侧变量 d（后续引用全断）——用具名
     hd_eq + 定向 rw。
   - `Prod` 分量等式拼整对等式用 `apply Prod.ext`（Prod.ext_iff 形不稳）。
   - `Set.nonempty_iff_ne_empty` 的可用方向是 `.mp`（Nonempty → ≠∅，namecheck 实测）。

## 6. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → EXIT=0，0 error
  （/tmp/w5_lane_final_env.log；探针 /tmp/w5probe1.lean 全程 31 轮迭代）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && cd /tmp/p4pB/lean &&
  lock_build nice -n 19 lake build Kepler.Text.TameLp` → **EXIT=0，自然退出，
  0 error，"Build completed successfully (8747 jobs)"**（/tmp/w5_finalbuild.log）。
- axiom 探针（/tmp/w5probe_ax.lean）：`AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl`
  与 `ineq_tau3_tauVEF_std` 均为 `[propext, Classical.choice, Quot.sound]` 标准三
  （本波新增全 private 零公开件，按手册规则⑤闸门审计目标选公开消费者）。
- 禁词机检：新增 448 行（含注释）grep -ciE "sorry|admit|native_decide" = 0
  （首版注释含"零新增 sorry"字样被机检逻辑抓出，已改写为"零新增禁词桩"）。
- diff（对动手前备份 /tmp/origTameLp_w5.lean，md5 dd0ffc7e…）：**+448/−0（纯追加）**。
- 本文件定理证明 sorry：4 → 4（perimeter + tau4/5/6 原位未动；grep -c sorry 前 8 = 后 8）。
