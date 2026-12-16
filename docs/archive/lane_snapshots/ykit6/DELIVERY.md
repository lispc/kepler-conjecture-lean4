# Lane AE 交付 — y-kit W6（装配波不受阻子件：①③④⑤ + ②上半）2026-10-24

## 0. 闭合结论

**W6 装配波五子项中，①③（std 侧 + ¬E 情形）④⑤ 及 ② 的上半全部真证落地；
② 下半（4 ≤ ncard vPrime）确认依赖单圈性、诚实止步；③ 的另一半（非边前提的
chord 情形）为本波新发现的具名阻塞（`diag_not_in_dart`，planarity /
fan_hypermaps_iso 族）——"local_diag 绕行 ~20 行"的原估漏了这一支，见 §4 勘误。**

新增 **295 行、13 件 private 定理（yk6_* 前缀）**，追加于 TameLp.lean §9i
（文件末 `end` 前，纯追加 +295/−0；lane 全文件 diff 对基线另含 Lane AG 的
并行块 §9h.2，见 §6）。文件定理证明 sorry：4 → 4（perimeter + tau4/5/6 原位
未动）；新增禁词桩 0；零删改（diff 对 /tmp/origTameLp_w6.lean 删行数 = 0）。

## 1. 填证清单（按文件内顺序；全 private，消费 §9b/§9h 既有件 + Fan.SIGMA_FAN）

| 子项 | 件 | 证法摘要 |
|---|---|---|
| ① | `yk6_vPrime_subset` | vPrime_p2 的 setOf 展开直取（def 自带）。 |
| ① | `yk6_packing_vPrime` | packing_v_prime（lp_main_estimate:119）：`Packing` 是逐点距离条件（Statement.lean:35），子集平凡继承——PACKING_SUBSET（PackingAuto19，不在 import 闭包）的两行内联替代。 |
| 装配 | `yk6_vPrime_sub_ballAnnulus` | vPrime ⊆ ballAnnulus（v_prime_subset + LpFan.4 的内容）。 |
| 簿记 | `yk6_in_ePrime` | in_e_prime（:133）无向刻画：ePrime_p2 def 的 ∃-见证换序 + Set.pair_eq_pair_iff 两支 + pair_comm；纯集合簿记。 |
| 簿记 | `yk6_ePrime_subset` | ePrime ⊆ E（def 自带，heq 回写）。 |
| ③ | `yk6_local_std` | local_std（:598）的 Std 节绕行：{v,w} ∈ ePrime → 面 dart ∈ dart1 → ≥2 由 Packing.dist_ge_two（两端 ∈ V + edge_ne）、≤2h0 由 wk_estd_dist_le（E = ESTD V 定义性）；pair_eq_pair_iff 两支运输。 |
| ③ | `yk6_local_diag_notE` | 非边前提的 ¬E 情形：vPrime ⊆ V + LpFan.3（2.52 ≤ dist）+ 2*h0 = 2.52 算术。chord 情形不在此件（见 §4）。 |
| ② | `yk6_fs_ncard_gt1` | helper（fully_surrounded_card_set_of_edge1 折算）：azimDart < π 排除 1 价 2π 分支 ⟹ 邻数 ≥ 2。 |
| ② | `yk6_ncard_vPrime_le` | 上半：vPrime ⊆ fst '' f + Set.ncard_le_ncard（显式 Set.Finite.image）+ Set.ncard_image_le；orbitMap_finite（faceMap_permutes）。 |
| ④ | `yk6_sigmaFan_min_ee` | helper：σ 的 ε-witness 三条件的 ee-邻域版（无 FAN；有限性外给）——镜像 Fan.exists_sigmaFan/SIGMA_FAN，Set.exists_min_image 取最小。 |
| ④ | `yk6_azimInFan_ePrime_eq` | **本波主件**：面轨道上 azimInFan 在 e' = ePrime E f 限制下不变。σ 往返（yk_invFunFFanPairExt_apply 显式形 + faceMap↔fFanPairExt funext 桥）给 faceMap⁻¹ e = (σ_v w, v)；yk2_faceOrbit 对称闭包给面前驱 ∈ f ⟹ σ_v w ∈ e'-邻域；hfs 排 1 价 ⟹ σ ≠ e.2；两侧分支各取 azim 形后，SIGMA_FAN（全扇）与受限 ε-min 互夹出 le_antisymm。**零单圈性假设、零面圈计数假设。** |
| ④ | `yk6_tauFun_ePrime_eq` | 装配形：tauFun (vPrime,ePrime) f = tauFun V E f——tauFun 的 V 槽不进 body；setSum 逐点 wk_setSum_congr + 主件。 |
| ⑤ | `yk6_tauVEF_eq_tauFun_ePrime` | 帽石：tauVEF V (ESTD V) f = tauFun (vPrime,ePrime) f——④ + W2 `wk_f_surr_tauFun_eq_tauVEF`（对任意 E 成立）经 faceSet 成员桥（setOfOrbits 见证 ⟨b, Finset.mem_coe…, rfl⟩ + dartsTl_coe）成套。 |

## 2. 逐子项状态（对任务书 ①-⑤）

| 子项 | 状态 |
|---|---|
| ① packing_v_prime / v_prime_subset / ballAnn | **✅ 闭合**（3 件）。 |
| ② 4≤K≤6 计数 | **上半 ✅（ncard vPrime ≤ ncard f）；下半 ⛔ 单圈性**——4 ≤ ncard vPrime 即 LOFA_IMP_CARD_FF_V_EQ 内容，需面圈顶点两两相异（W2a，checkpoint 2/3 族），按任务书指示跳过并注记（块尾 NEEDS）。 |
| ③ local_diag/std 绕行 | **std 侧 ✅ + ¬E 情形 ✅；chord 情形 ⛔ 具名阻塞**（新发现，见 §4）——比任务书预估多出一支真实几何。 |
| ④ azim 桥 | **✅ 闭合**（点态 + tauFun 装配形，共 3 件）。绕开 LocalAuto10:579 sorried 巨件 AZIM_IN_FAN_EQ_IZIM_E_PRIME 的完整路线：FullySurrounded 排 1 价分支后 σ 往返直读面前驱，两侧 azim-min 互夹——**关键观察：σ_v w ≠ w 只需邻数 ≥ 2（hfs 给出），无需单圈性**。 |
| ⑤ tauFun↔tauVEF | **✅ 闭合**（帽石件；W2 桥零改动直接复用）。 |

## 3. 三分类统计

- 机械已填：13 件全部自身完全证明（零 sorry、零 def 桩、零 native_decide；
  禁词机检新增 295 行 = 0）。
- 卡残差或外部锚（2 处，具名）：② 下半 = 单圈性（W2a/checkpoint 2/3 族，
  别处在飞的专项）；③ chord 情形 = `diag_not_in_dart`（lp_main_estimate:415，
  消费 fan_hypermaps_iso_explicit2 = Hypermap_iso.fan_hypermaps_iso +
  Conforming.SRPRNPL + PROPERTIES_TRIANGLE_FAN，全树未移植）。
- 疑似假陈述：0。

## 4. 陈述问题清单（供编排者合入 WAVES/DEP_MAP）

**勘误一条（对 AD 指认的 ③ "~20+40 行"）**：HOL `local_diag`（:581）本身
case-split：{v,w} ∉ E 支走 lp_fan diag（= 本波 `yk6_local_diag_notE`，~15 行）；
**{v,w} ∈ E 支（chord：两端 ∈ vPrime、边在 E、两向 dart 均不在 f）消费
`diag_not_in_dart`（:415）**，后者经 fan_hypermaps_iso_explicit2 抽象超图 +
card_orbit 论证闭合——属 checkpoint 2 同源族（Hypermap_iso/SRPRNPL）或需
planarity 章（PROPERTIES_TRIANGLE_FAN 组）移植。装配波供给
JEJTVGB_std_concl 前提 6 时此支**必需**（面无弦 = "ESTD 内弦必劈面"），
不能绕。两条收口路：(a) checkpoint 2 的 fan_hypermaps_iso 落地后抄 HOL 的
card_orbit 论证；(b) planarity 组移植专项。已写入块尾 NEEDS。

## 5. 给最终装配波（Face4/5/6 Std 收口）的笔记

1. **装配配方**（墙上齐后 ~40 行/件）：目标
   `0.206 ≤ tauVEF V (ESTD V) (H.face d)` ⟸ `rw [← yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd f hf]`
   回写 → dTame 4 ≤ tauFun (vPrime,ePrime) f（wk_dtame4 + hineq 在
   (vPrime_p2 V f, ePrime_p2 (ESTD V) f, f) 实例化）。前提供单：
   ConvexLocalFan = 墙（wedge 支 AA W1c/W1b + LocalFan 支 AG §9h.2 +
   Dih2k）；Packing → `yk6_packing_vPrime`；⊆ballAnn →
   `yk6_vPrime_sub_ballAnnulus`；4 ≤ ncard ← ② 下半（单圈性）；ncard ≤ 6 ←
   `yk6_ncard_vPrime_le`（注意方向：装配需 ≤ 6 侧，直接可用）；非边前提 ←
   `yk6_local_diag_notE` + chord 引理（缺口）；边前提 ← `yk6_local_std`；
   azim/tau 桥 ← ④⑤ 三件全现成。
2. **AG 并行块接口**：同克隆的 §9h.2（yk7_*，checkpoint 2 残差）与本块无
   消费关系、互不依赖；其 `yk7_hagree`/`yk7_FF_eq_faceOrbit` 就位后
   checkpoint 2 收口，③ chord 的路 (a) 随之解锁。
3. **ePrime 编码**：本波全走 LocalAuto2 的 `vPrime_p2`/`ePrime_p2`
   （与 yk2_* 一致，verbatim localization.hl:97/100）；JEJTVGB 实例化无需
   canonical 命名——若后续要 canonical `vPrime`/`ePrime` def，加 def 行即可
   （与 _p2 版 rfl），本波未加（防撞名，全树 grep 无 canonical 名占用）。
4. **踩雷沉淀（供 §5.3）**：
   - `Set.pair_eq_pair_iff.mp` 分量等式回写目标用**正向** `rw [h1, h2]`
     （h : v = a 时 ← 方向在无 a 出现的目标上必败）；Prod 序对 goal 用
     `rw [h1, h2]` 顺序无关成对喂。
   - `yk2_faceOrbit_subset_dart1` 是 Subset（⦃⦄-隐式点式应用）；
     **`yk2_faceOrbit_symm_closure` 的 b 是隐式**（从 hd 类型解出）——只收
     (hfan) (hd)，误传 hb 会当作 hd 解析失败。
   - f = yk2_faceOrbit … 形假设下把 f-成员转轨道成员：goal 侧 `rw [← hf]`
     （goal 本就无 f 时 ← 方向才对）；反向 `rw [hf]`。
   - ee-成员序敏感：{v,w} 与 {w,v} 不 defeq（insert 形状不同）——经
     yk6_in_ePrime 供成员时见证序要与 ee v S 的 v 对齐。
   - `Set.ncard_le_ncard`/`Set.ncard_image_le` 的 Finite autoParam 对像集
     （f '' s）合成失败——显式 `Set.Finite.image f hfin` / 直接喂 hfin。
   - `Equiv.apply_eq_iff_eq_symm_apply` 的 equiv 参**显式**：`(…(fm)).mp h0`。
   - `Hypermap.faceSet = setOfOrbits H.darts H.faceMap` 的成员第三槽
     （y = face x）rfl 可过（faceMapTl 与 fan 版 rfl-equal）；但第一槽是
     **Finset 成员**——先 `Finset.mem_coe.mpr` 再 `rw [dartsTl_coe]`。
   - 同克隆多车道热写实测可行（双方纯追加，互不冲突；终验 build 覆盖全
     文件）；但**交付副本含他道块**——编排者 apply 必须以"后落地的快照
     最后覆盖"或按块行号抽取（本块标记 `/-! ### 9i.` 起，`end` 前）。

## 6. 验证状态与并行车道披露

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → EXIT=0，
  0 error（/tmp/w6_iter4.log；全程 4 轮迭代，首轮 34 错 → AG 并行修复其块
  后 5 错 → 补丁两轮清零）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build
  nice -n 19 lake build Kepler.Text.TameLp` → **EXIT=0，自然退出，0 error，
  "Build completed successfully (8747 jobs)"**（/tmp/w6_finalbuild.log，
  内存空闲 90% 时起跑）。
- axiom 探针（/tmp/w6_axprobe.lean，剥 private 副本 + 全限定名）：8 件
  （两帽石 + azim 主件 + local_std + local_diag_notE + packing_vPrime +
  ncard_le + sigmaFan_min_ee）均为 `[propext, Classical.choice, Quot.sound]`
  标准三。
- **并行块披露**：交付副本含 Lane AG 的 §9h.2（yk7_*，checkpoint 2 残差，
  ~256 行）终态——本 lane 开工后 AG 插入于 §9h.1 与 §9i 之间，全程零删改、
  双方块均编译绿、终查 build 覆盖两块。apply 时序注意见 §5.4。
- diff（对动手前备份 /tmp/origTameLp_w6.lean，md5 45c34180…）：全文件
  +551/−0，其中**本 lane 贡献 = §9i 块 295 行**（`/-! ### 9i.` 起至块尾
  NEEDS 注记止），其余 256 行为 AG 块（其 lane 另行交付）。
- 本文件定理证明 sorry：4 → 4（原位未动）。
