# DELIVERY — Lane AC（LP W6-B 第四件：`hdecomp` 单循环性 + `contravening_lp_cond` 终装配）

日期：2026-10-24。工作区 `/tmp/p4pE`（APFS 克隆）。唯一改动 =
`lean/Kepler/Text/LP/LpSemantics.lean` **纯追加**（780 行 → 1377 行，+597 行，
对基线 md5 `41888fba…` 的 diff **0 删除行**，已核；新 md5 `a7d3e2f2…`）。
`PackingAuto25.lean` 的并行车道残留未触碰。

构建验证（收笔终查，闸门同款）：
`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
Kepler.Text.LP.LpSemantics` → **EXIT=0**，`Build completed successfully
(8753 jobs)`，0 error，自然退出（logs/build_final.log）。

公理面（logs/axioms_probe.log，平铺 olean 探针法）：
- `contraveningLpCond` = `[propext, sorryAx, Classical.choice, Quot.sound]`
  ——sorryAx 即任务书预告的**在案继承**：经 `contraveningLpFan`（Lane J 原件）
  → ContraFan 链（ESTD_fan7/LEMMA_4_POINTS_FINAL 骨架），100% 继承，零新增；
- 新件 `lpExistsHdecomp` / `lpSigmaOrbitCovers` / `lpMonoAzimSigma` /
  `lpFanNodeEqSetOfEdge` / `lpSigmaFirstReturn`（及未列的
  lpSigmaIterInject/lpSigmaCycleDistinct）= 纯标准三
  `[propext, Classical.choice, Quot.sound]`；
- `lpCondAssembly_nf`（既有件，未动）= 纯标准三；
- 三枚 private 小件（lpPrevSndOfPairs/lpNListFst/lpNodeMapListFst）private
  不可外探，但其消费者 `lpExistsHdecomp` 纯标准三即背书其零 sorry。

## 0. 结论速览

1. **`hdecomp` 闭合**：`lpExistsHdecomp` 真证 `∃ h' : V3 → ℕ, ∀ d ∈
   dart1OfFan V E, f d = (h' d.1, h' d.2)`——即 HOL
   `hyp_iso_eq_fan_list_iso`（list_hypermap_iso.vhl:647）的 Lean 直译。
   前提只有 `LpFan V E` + iso 数据（hisoDart/hisoComm），**零新增假设**。
2. **`contravening_lp_cond` 装配完成**：`contraveningLpCond`（消费
   `Contravening V` + GoodList/GoodListNodesTl + iso 数据）给出
   `∃ h' g h, [十一合取]`（= HOL `lp_cond` 的 Lean 直书，含尾注三性质）。
   装配 = `contraveningLpFan` + `lpExistsHdecomp` + `lpCondAssembly_nf`
   三行转调。
3. 单循环性核心是**本波重构**（比 HOL 短）：绕开 HOL 的
   CYCLIC_SET_EDGE_FAN/PSUBSET/CARD_FINITE_SERIES 机制，直接用
   「方位角序 + 环回极小性」两案例矛盾（见 §2 第 5 件）。
4. 新增 11 件（10 件 hdecomp 链 + 1 件装配），全部自身完全证明、零新增
   sorry、禁词（sorry/admit/native_decide，含注释）零命中。

## 1. 拆解清单（阶段 1 定案 → 实况）

HOL 侧单循环链全貌（侦察结论）：
`NODE_HYPERMAP_OF_FAN_ALT`（hypermap_and_fan.hl:1545）的证明核 =
`Topology.ORBITS_EQ_SET_EDGE_FAN`（topology.hl:662），其链 =
`MONO_AZIM_SIGMA_FAN`(:29) → `key_lemma_cyclic_fan`(:480) →
`MONO_POWER_SIGMA_FAN`(:137) → `cyclic_power_sigma_fan`(:610) →
`CARD_SET_OF_ORBITS_POINTS_FAN`(:620) → `ORBITS_EQ_SET_EDGE_FAN`。
`hyp_iso_eq_fan_list_iso`（.vhl:647-686）的另一半 = list 侧
`fst_n_list_ext_power`（list_hypermap.vhl:742 ← `n_list_ext_fst` :713 ←
`prev_el_list_pairs_general`）+ iso 交换（本波直接复用 lane 私件
lpOrbitTransport）。

| # | 件 | HOL 对应 | 估行→实况 | 依赖 |
|---|---|---|---|---|
| A1 | `lpMonoAzimSigma` | MONO_AZIM_SIGMA_FAN (topology.hl:29) | ~55→**53** | SIGMA_FAN + sum2_azim_fan + azim_compl + unique_azim0（Fan.lean 全既有） |
| A2 | `lpSigmaIterInject` | （迭代单射，HOL 内联） | ~15→**14** | mono_sigma_fan + image_power_map_points |
| A3 | `lpSigmaFirstReturn` | （首回极小，HOL 内联鸽笼） | ~40→**44** | 鸽笼（Set.infinite_range_of_injective）+ A2 + Nat.find |
| A4 | `lpSigmaCycleDistinct` | （轨道互异） | ~15→**19** | A3 + A2 |
| A5 | `lpSigmaOrbitCovers` | key_lemma_cyclic_fan + ORBITS_EQ_SET_EDGE_FAN 合并 | ~150→**188** | A1-A4 + SIGMA_FAN + sum2 + injectθ + Finset.max' 两案例矛盾 |
| B1 | `lpFanNodeEqSetOfEdge` | NODE_HYPERMAP_OF_FAN_ALT (:1545) | ~35→**28** | A5 + nodeMapTl_iterate + lpMemNodeIff |
| C0 | `lpPrevSndOfPairs` | prev_el_list_pairs_general | ~110→**83** | idxOf/getD/getElem kit（TameLp §9 全既有） |
| C1 | `lpNListFst` | n_list_ext_fst (:713) | ~10→**14** | C0 + findFaceDarts_ex_of_self/nodup |
| C2 | `lpNodeMapListFst` | fst_n_list_ext_power (:742) | ~25→**27** | C1 + bijOn_nList + nodeMap_hypermapOfList |
| D1 | `lpExistsHdecomp` | hyp_iso_eq_fan_list_iso (:647) | ~90→**75** | B1 + C2 + lpOrbitTransport + edge 两侧交换（eFanPair/eList） |
| D2 | `contraveningLpCond` | contravening_lp_cond (lp_ineqs_proofs.vhl:348) | ~15→**30** | D1 + lpCondAssembly_nf + contraveningLpFan |

任务书问的单循环性形态：在 pair-dart 编码下即
`∀ a ∈ setOfEdge v V E, ∃ n, (sigmaFan 0 V E v)^[n] w = a`（w ∈ setOfEdge v
的 σ-轨道覆盖整个邻集）；它 + nFanPair 迭代（nodeMapTl_iterate 既有）即
`node H (v,w) = {dd | dd.1 = v ∧ dd.2 ∈ setOfEdge v}`。

## 2. 逐件证法要点

1. **A1（mono azim）**：设 ¬(azim u w ≤ azim u σw)。S = {w} 时 u = w 目标
   平凡（azim_self）；否则 SIGMA_FAN 极小性 + sum2（base u：θσ ≤ θw）
   `azim u w = azim u σ + azim σ w`，azim w σ ≠ 0（否则 σ = w）走
   azim_compl，azim w u = 2π − θw 同理，极小性 azim w σ ≤ azim w u 联立
   ⟹ azim u σ = 0 ⟹ σ = u 与前提矛盾。
2. **A2（迭代单射）**：对 i 归纳，逐步 mono_sigma_fan 消去一层 σ；
   σ^[i]a ∈ S 由 image_power_map_points。
3. **A3（首回极小）**：鸽笼（ℕ → S 非单射：`Set.infinite_range_of_injective`
   + S.Finite 矛盾；`Function.not_injective_iff` 取 i<j）⟹ σ^[j−i] u = u
   （位移 `iterate_add_apply` + A2 消去 σ^[i]）；再 `Nat.find` 取极小，
   `Nat.find_min` 给极小性。
4. **A4（互异）**：σ^[t1]u = σ^[t2]u（t1<t2<k）⟹ A2 消去 σ^[t1] ⟹
   σ^[t2−t1]u = u 违极小性。
5. **A5（单循环覆盖，本波数学核心）**：k ≥ 2（k=1 ⟹ σw=w ⟹ S={w} 平凡）。
   θ(p) := azim x v w p 在 S\{w} 上单射（unique_azim_point_fan）。设
   a ∈ S ∖ 轨道，θ(1) < θ(a)（σw 极小性 + 单射）。两案例：
   - **环回**（θ(k−1) < θ(a)）：σ u_{k−1} = w；u_{k−1} 处极小性给
     azim x v u_{k−1} w ≤ azim x v u_{k−1} a；左 = 2π − θ(k−1)（azim_compl），
     右 = θ(a) − θ(k−1)（sum2 base w）⟹ 2π ≤ θ(a) 违 azim_lt_two_pi。
   - **空隙**（θ(a) < θ(k−1)）：取 j = max{t ∈ [1,k−1] | θ(u_t) < θ(a)}
     （Finset.Icc.filter + max'；j < k−1 因 θ(k−1) > θ(a)）。θ(j) < θ(a) <
     θ(j+1)（maximality + 单射）。u_{j+1} = σ u_j 处极小性：azim u_j u_{j+1}
     ≤ azim u_j a；A1 给 θ(j) ≤ θ(j+1) ⟹ sum2（base w）把左化成
     θ(j+1) − θ(j)；右 = θ(a) − θ(j) ⟹ θ(j+1) ≤ θ(a) 矛盾。
   HOL 的 exists_inverse_in_orbits_sigma_fan / CARD_ORBITS_SIGMA_FAN_LE /
   PSUBSET 机制全部不需要。
6. **B1**：⊆ 走 nodeMapTl_iterate（node 轨道 = (v, σ^[n] w)）+
   image_power_map_points；⊇ 走 A5 找 n 回代。
7. **C0（list 核心几何）**：face 表 s = l ∘ zip (drop 1 ++ take 1)（Nodup
   由 findFaceDarts_nodup），d = s[i] ⟹ prevEl s d = s[(i−1) mod m]：
   - i = 0：getD_wrap_prev + getLastD = s[m−1] = (l[m−1], l[0])，SND = l[0]；
   - i ≥ 1：getD_prev = s[i−1] = (l[i−1], l[i])，SND = l[i]。
   两种情形 SND 都 = d.1。**两个雷**：①`simp [hd]` 的 simproc 会把
   `l.drop 1` 归约成 `l.tail` 破坏后续匹配——if_neg 的证明改用
   `not_not.mpr hd` 项；②getElem 系 rw 的下标证明耦合 motive——一律
   `simp only [方程]`（对证明项做同余泛化）替代 rw。
8. **C1/C2**：C1 = findFaceDarts_ex_of_self 取面表 + C0（nList = eList∘prevEl
   的 FST = prevEl 的 SND）；C2 = nodeMap_hypermapOfList + C1 +
   bijOn_nList.mapsTo 的成员性归纳。
9. **D1（hdecomp）**：见证函数 `choose w hw using hex`（w x ∈ setOfEdge x
   对 x ∈ V；x ∉ V 时 junk w x = x——choose 于 `∃ wx, x ∈ V → …` 形给全局
   函数，无 dite）。FST 半：hd1 := (d.1, w d.1) ∈ dart1 ⟹ B1 给
   hd1 ∈ node H d ⟹ lpOrbitTransport 运到 node G (f d) ⟹ lpMemNodeIff 取
   n ⟹ C2（FST 迭代不变）闭合 (f d).1 = (f (d.1, w d.1)).1。SND 半：
   hisoComm 的 edge 分量两侧交换——fan 侧 edgeMapTl_apply + eFanPair d =
   (d.2, d.1)（rfl），list 侧 edgeMap_hypermapOfList + eList e = (e.2, e.1)
   （rfl）⟹ (f d).2 = (f (d.2, d.1)).1，再对 (d.2, d.1)（∈ dart1，
   Set.pair_comm）用 FST 半。
10. **D2**：三行装配（hlpfan := contraveningLpFan V hc；obtain
    ⟨h', hdecomp⟩ := lpExistsHdecomp；exact ⟨h', lpCondAssembly_nf …⟩）。
    结论比 lpCondAssembly_nf 多一层 ∃ h'（hdecomp 的见证函数进结论——
    无假设版必需；HOL 里 h' = fan_list_nodes_iso f 是定义故无此层）。

## 3. 填证/剩余状态

- 填前 sorry 0 → 填后 0（本模块零 sorry 消费/新增；`contraveningLpFan`
  的在案 sorryAx 链原样，未触碰）。
- 三分类：机械未填 0；卡桥/外部锚 0；疑似假陈述 0。
- `contravening_lp_cond` **已装配**（contraveningLpCond）。其 alt 版
  （contravening_lp_cond_alt：iso_planar/iso_connected/iso_edge_nondegenerate
  桥 + GoodListNodes 真化）维持 R 报告原判——不在本 lane 范围。

## 4. 给 W6-C / 下游的笔记

1. **消费入口**：`contraveningLpCond (hc : Contravening V) (hL : GoodList L)
   (hnodes : GoodListNodesTl L hL) (f) (hisoDart) (hisoComm)`。iso 数据形状
   与 lpCondAssembly_nf 的逐字同型（TameLp 重标层 hypermapOfFanTl /
   hypermapOfList）。LpTau 侧（ineq_tau3..6_tauVEF_std）可从本件取 g/h。
2. **单循环性 kit 位置**：A1-A5 全部 public（无 private），后续任何
   σ_fan 轨道/循环论证（如 fan_split_fan_face 的 LP 扇分裂、
   face 轨道结构）可直接引用 lpSigmaOrbitCovers 与 lpMonoAzimSigma；
   C0（lpPrevSndOfPairs）是纯 zip 形态（不依赖 Fan），TameSpine/list 层
   复用面广。
3. **本波新雷（供编排者入 §5.3）**：
   - `simp [h]` 的 **drop→tail simproc** 会把 `l.drop 1` 归约成 `l.tail`，
     破坏后续 rw 匹配——条件证明用 `not_not.mpr` 项式，禁 simp；
   - **getElem 系 rw 的下标证明耦合 motive**：前一步 rw 固化的
     `getElem_append._proof_1 hv hneg` 型证明项会让后续对下标的 rw 报
     motive not type correct——一律 `simp only [方程]`（对证明项同余泛化）；
   - `List.getElem_take` 本版**无假设参**（`rw [List.getElem_take]` 裸用），
     传 `(by omega)` 会报 Function expected；
   - `dif_pos/dif_neg` 对 dite（prevEl 的 if-then-else 链）必用，`if_pos` 失配；
   - `Nat.find_min` 的 m 是隐式：`exact Nat.find_min hex htk ⟨…⟩`；
   - `Set.Nonempty` 解构 `⟨wv, hwv⟩` 的 hwv 直接是成员（无 .1）；
   - azim_compl/unique_azim 模板必须全具名参（playbook ⑧ 再+1 实证：
     部分具名 → isDefEq 1M 心跳超时，全具名秒过）；
   - `listPairs l` 与 `l.zip (l.drop 1 ++ l.take 1)` 是 def-vs-展开——
     陈述里直接用展开形（新私件 lpPrevSndOfPairs 即纯 zip 形态）可避免
     一整类 rw 失配。
4. **对 §5.4 的地图修正**：X 报告 §5.3 说"R 说的 iterates_mem_setOfEdge
   只给 ⊆ 已过时（sigma_bijOn 有 surjOn）"——本波实证：surjOn（单步回退）
   **仍不够**，覆盖的真缺口就是单循环性（本波已补）；Fan.lean 无
   σ 轨道覆盖件的判断成立，现由本 lane 的 lpSigmaOrbitCovers 补上。

## 5. 交付物清单

| 路径（快照 `lpw6b4/`） | 内容 |
|---|---|
| `LpSemantics.lean` | lane 文件终稿完整副本（1377 行，md5 `a7d3e2f2…`） |
| `DELIVERY.md` | 本文件 |
| `APPLY.md` | 回贴主仓操作单 |
| `MD5SUMS` | 快照全部文件 MD5 |
| `PROGRESS.md` | 时间线 + 定案 |
| `logs/build_final.log` | 闸门同款终验（EXIT=0，8753 jobs，0 error） |
| `logs/envlean_check1-3.log` | 中途自查（末轮 0 error） |
| `logs/axioms_probe.log` + `axprobe.lean` | 公理面探针（平铺 olean 法） |
