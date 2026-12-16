# DELIVERY — Lane R（LP W6-B 第二件：`lp_cond_lemma` 移植/装配）

日期：2026-10-23。工作区 `/tmp/p4pE`（APFS 克隆）。唯一改动 =
`lean/Kepler/Text/LP/LpSemantics.lean` **纯追加**（55 行 → 380 行，
前 69 行逐字节不变，已 diff 核验；md5 `ca8b9048…` → `40f9c501…`）。

构建验证：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
lake build Kepler.Text.LP.LpSemantics` → **EXIT=0**，
`Build completed successfully (8753 jobs)`，0 error，自然退出
（logs/build_final.log）。

## 0. 结论速览

1. **`LpCond` 定义在 Lean 侧不存在**（全树 grep 零命中；TameLp 只有
   `LpFan`/`GoodListNodesTl`）。按 def 冻结红线未新增任何 def，
   `lp_cond` 七合取在定理陈述中以显式合取直书。
2. `lp_cond_lemma` 的完整直译被定级为**深件受阻**：其上游两枚 HOL 深件
   `hyp_iso_eq_fan_list_iso`（list_hypermap_iso-compiled.hl:676-1014，
   需 σ-orbit 覆盖论证）与 `fan_list_nodes_iso_BIJ`（:777-1018，需节点
   计数链）未移植，且 Lean 侧无 sigmaFan 轨道件。本波把这两步以**具名
   假设**（`hbijNode`/`hdecomp`）在 `lpCondAssembly` 陈述上显式提出，
   **其余全部步骤就地闭合**（含 res_inv 逆构造、对偶方向 iso、成员 iff、
   dart 投影）——深件落地后本件即自动成为完整直译，零返工。
3. 本波 7 枚新件**公理面全部纯标准三**（propext/Classical.choice/
   Quot.sound），零新增未证原子；深件债务在陈述前提上，不在公理里。
   `contraveningLpFan`（Lane J 原件，未动）维持 标准三 + sorryAx 继承面。
4. 顺带闭合三枚 fan 侧小桥（`lpFan_setOfEdge_ne`/`lpFan_dartOfFan_eq`/
   `dart1OfFan_fst_snd_mem`）与一枚列表侧投影件
   （`listOfDarts_fst_snd_mem_elementsOfList` =
   `components_hypermap_of_list` 的 dart 合取支），供下一波直接引用。

## 1. 填证清单（按文件内顺序，件 3 部分）

1. `lpFan_setOfEdge_ne`：LpFan 排除孤立点。`DART_EXISTS_TL` 的孤立点支
   `subst` 后取 `azimDart (v,v) = 2π`（`simp [azimDart]`）对
   `FullySurrounded` 的逐 dart 上界归谬（需 `Real.pi_pos` 喂 linarith）；
   边支配 `rw [hempty]` 后成员于 ∅ 自爆。
2. `lpFan_dartOfFan_eq`：`dartOfFan = dart1OfFan`（HOL
   `fully_surrounded_dart_of_fan_eq` 的 LpFan 形）。`rw [dartOfFan,
   Set.union_eq_right]` + 孤立分支 `absurd`，一行。
3. `dart1OfFan_fst_snd_mem`：dart1 两分量属 V（`FAN_in_setOfEdge` 前两
   分量投影，membership defeq 直通）。
4. `listOfDarts_fst_snd_mem_elementsOfList`：`components_hypermap_of_list`
   的 dart 支之 FST/SND 部分。`mem_flatten → mem_map → of_mem_zip →
   mem_append（drop/take 归属）→ mem_eraseDups∘mem_flatten`，~15 行。
5. `exists_nodeInverse`：HOL `res_inv`/`bij_res_inv` 套件的性质化折算。
   `choose!`（surjOn 拆函数）+ `fun x => if x ∈ S then h x else 0` 的
   dite witness，四处性质（S 上逆像归 V、`h∘h' = id` 于 V、S 上成双射、
   S 外 junk 0）逐条 `dif_pos/dif_neg` 消解。即 HOL 脚本 :216-247 的
   witness 段。
6. `lpCondAssembly`（主件）：见 §2 对照表。证明骨架 =
   `exists_nodeInverse` 取 h ⇒ `gfe : g (f e) = e` 于 dart1（hdecomp +
   hinvS + dart1OfFan_fst_snd_mem）⇒ hbijG（对偶 BijOn 三件：surjOn 反向
   供 mapsTo/surjOn、`hbijH.injOn` + dart 投影供 injOn）⇒ hcommG（三映射
   交换逐条：原 iso 交换 + hdecomp + `H.edgeMap_apply_mem` + gfe）⇒
   hiff（junk 0 ∉ V 经 `V ⊆ ballAnnulus` + `Metric.mem_ball_self`）。
7. `iso_of_lpCondAssembly`：主件的 `Hypermap.Iso` 包装（`⟨g, hbij,
   hcomm⟩` 一行；供 W6 下游 ∃-形接口消费）。

## 2. 纸上定形：LpCond ↔ lp_cond_lemma 对照表

### 2.1 `lp_cond` 定义（HOL :14-22）↔ `lpCondAssembly` 结论合取支

| HOL `lp_cond (L,g,h) (V,E)` 合取支 | Lean 槽位（`lpCondAssembly` 结论） | 来源 |
|---|---|---|
| `lp_fan (V,E)` | 槽 1：`LpFan V E` | 前提 `hlpfan` 原样回传 |
| `good_list L` | 槽 2：`GoodList L` | 前提回传 |
| `good_list_nodes L` | 槽 3：`GoodListNodesTl L hL` | 前提回传 |
| `hyp_iso g (hypermap_of_list L, hypermap_of_fan (V,E))` | 槽 4：`Set.BijOn g darts_list darts_fan`；槽 5：三映射交换 | `hbijG`/`hcommG`（对偶重建，见 2.2） |
| `BIJ h (elements_of_list L) V` | 槽 6：`Set.BijOn h (elementsOfList L) V` | `exists_nodeInverse` |
| `∀d. g d = (h (FST d), h (SND d))` | 槽 7：`∀ d, g d = (h d.1, h d.2)`（rfl） | witness 构造 |
| `∀x. x IN elements_of_list L <=> h x IN V` | 槽 8：同形 iff | `hiff`（junk 0 ∉ V 经 ballAnnulus） |
| 尾注 `∀x. h x = if x IN elements … then res_inv (fan_list_nodes_iso f) V x else vec 0` | 槽 9-11（性质化）：`h'∘h = id` 于 elements、`h∘h' = id` 于 V、S 外 `h x = 0` | `exists_nodeInverse` |

`hyp_iso` 的 Lean 直书 = `Hypermap.Iso` 拆包（`Kepler/Text/Hypermap.lean:8250`
四元组：BijOn + edge/node/face 交换）；槽 4+5 即其去 ∃ 形，`iso_of_lpCondAssembly`
给出重新打包。

### 2.2 HOL 证明脚本（:193-327）↔ Lean 落点

| HOL 步骤 | 内容 | Lean 落点 |
|---|---|---|
| :193-200 | 前提解构 + `f'`/`h'` 缩写 | h'/f 直接作显式参（无需缩写） |
| :201-202 | `f'_eq : f d = (h' d.1, h' d.2)` | **假设 `hdecomp`**（= `hyp_iso_eq_fan_list_iso` 结论，未移植） |
| :203-208 | dart 集成员（COMPONENTS_HYPERMAP_OF_FAN / components_hypermap_of_list） | TameLp `dartsTl_coe`/`mem_dartsTl`/`dartsTl_mem`（已有）+ 本波 `listOfDarts_fst_snd_mem_elementsOfList` |
| :209-212 | `iso_f'`：iso 函数换成 pair-lift 形 | 不需要——对偶方向由 `hdecomp` + 原前提 BijOn 直接重建 |
| :213-217 | `bij_h' : BIJ h' V elements` | **假设 `hbijNode`**（= `fan_list_nodes_iso_BIJ`，未移植） |
| :218-227 | `h := res_inv h' V`（junk vec 0）+ BIJ h | 本波 `exists_nodeInverse` |
| :228-252 | `g := pair-lift h`；BIJ_pair 运输；成员 iff | `hbijG` + 槽 7（rfl）+ `hiff` |
| :253-276 | 对偶 iso（hyp_iso_inv + res_inv_pair + bij_ext） | `hcommG`（交换律经 原iso + hdecomp + gfe 迁移） |
| :277-283 | PAIR_IN_DART_OF_FAN / SUBSET 收口 | `dart1OfFan_fst_snd_mem` + `lpFan_*` 两件 |

## 3. 剩余 sorry

填前 0 → 填后 0（本模块零 sorry 消费/新增；禁词 grep 全文含注释零命中）。
公理面：件 3 七枚新件 = `[propext, Classical.choice, Quot.sound]`；
`contraveningLpFan` = 标准三 + `sorryAx`（100% 继承 ContraFan → CKQOWSA →
`ESTD_fan7` → `LEMMA_4_POINTS_FINAL` 在案骨架，J 的 DELIVERY §2 链路不变，
该骨架闭合后自动转净）。完整探针输出见 `logs/axioms_probe.log`。

## 4. 卡点与缺的具名引理（下一波解锁路径）

`lp_cond_lemma` 完整直译只差两枚深件 discharge（即 `lpCondAssembly` 的
两个具名假设）：

1. **`hyp_iso_eq_fan_list_iso`**（list_hypermap_iso-compiled.hl:676-1014，
   即 `hdecomp`）——硬骨头。核心 = σ-orbit 覆盖：
   - fan 侧：star(v) = nFanPair 轨道（HOL 用 `NODE_HYPERMAP_OF_FAN_ALT` +
     `CHOICE(set_of_edge)`；Lean 的 Fan.lean **无任何 sigmaFan 轨道/轮换
     件**，`iterates_mem_setOfEdge` 只给含入不给覆盖——需先移植 σ_fan
     轮换性）；
   - list 侧：first-分量类 = nList 轨道（`GoodListNodesTl` 已给
     `nodeSet = nodesOfListSet`，配合 Hypermap.lean 的 orbit kit
     `setOfOrbits`/`PermutesOn.pow_*`/`mem_iff_orbitMap_mem_setOfOrbits`
     可拼）；另需 `fst_n_list_ext_power`（nList 保 first 分量，Lean 未
     移植，但 `nList = eList ∘ prevEl∘findFace` 的直接证明未探）。
2. **`fan_list_nodes_iso_BIJ`**（:777-1018，即 `hbijNode`）——由 SURJ +
   基数拼：
   - SURJ 需 1 + elements 投影覆盖 converse：`x ∈ elementsOfList L ⇒
     ∃ d ∈ listOfDarts L, d.1 = x`（未证，初等但含 singleton/末元素
     分支，估 ~40 行）；
   - 基数链（全部未移植）：`fan_imp_finite_set`（fan ⇒ V 有限）+
     `card_set_of_list_uniq`/`uniq_list_of_elements` + `good_list_nodes_
     condition` + `number_of_nodes`/`iso_number_of_nodes` +
     `NODE_SET_AS_IMAGE`。
3. `res_inv` 正本 def 层未移植：本波 `exists_nodeInverse` 是性质化折算
   （witness 直接构造 + junk-0）。传播件（`lp_cond_trans1/2`，:328-384）
   若需 canonical 形态再补 def；`lp_cond_trans1`（:330-355）本身依赖
   `fan_split_fan_face`/`add_diag`（LP 扇分裂层，下一波）。

定级：两枚深件合计 GIANT（HOL 上游 ~660 行 tactics + σ 轮换性深几何），
建议独立波次（先 σ 轮换性专项，再节点计数链，最后合流 discharge）。

## 5. 给 W6-C / LpTau 的笔记

1. **`contravening_lp_cond`（HOL :394-402）装配已就绪**：=
   `contraveningLpFan`（本文件已有）+ `lpCondAssembly`——两深件 discharge
   后 ~5 行装配。`contravening_lp_cond_alt` 另需 `GoodListNodes` 真化
   （Assembly `True` 占位，DEF-FIX 通道）与 iso_planar/iso_connected/
   iso_edge_nondegenerate 桥——本波未动。
2. **LpTau 未碰**（符合路线图：`ineq_tau3..6_tauVEF_std` 仍为骨架，
   `lp_main_estimate`/CRTTXAT/JGTDEBU4 缺）。
3. **Assembly 拆环注意**：`lpCondAssembly` 的 `GoodList`/`fgraph` 走
   `Kepler.Assembly.GoodListDefs`（TameLp 已 import，无环）；本文件
   import 面不变（TameLp + LPSchema）。
4. **本波新沉淀的 toolchain 雷**（供编排者入 §5.3）：
   - `Set.mem_sdiff.mp` 本版不可解析（Unknown constant）；sdiff 成员投影
     走 defeq `.1`/`.2` 直取；
   - `List.of_mem_zip` 输出序 = `(zip 首表成员, zip 次表成员)`——zip
     首表是 `l0`、次表是 `drop 1 ++ take 1`，与直觉"先 drop 后首元素"
     相反处易错；
   - `List.mem_eraseDups`（core，非 `_iff` 后缀）直接 `.mpr/.mp`；
   - Equiv.Perm 投影（`H.edgeMap` 等）作函数应用传参必须整体加括号：
     `gfe ((H.edgeMap e) ) hfane1` 形——裸 `gfe H.edgeMap e hfane1` 被
     左结合解析成 `gfe H.edgeMap`；
   - `Set.BijOn` 字段访问 `.mapsTo/.injOn/.surjOn`（strict-implicit y）：
     把 by-块直接作 injOn 第三参会先于参固定留 metavar——先 `have q : …
     := by …` 定型再传；
   - `azimDart V E (v,v) = 2π` 的 `simp [azimDart]` 一发即中（TameLp:694
     同款），配 `Real.pi_pos` 才能被 linarith 消费；
   - `exists_nodeInverse` 的 `choose!` 输出序：函数名先于性质名，且
     And 型性质（`h x ∈ V ∧ h' (h x) = x`）整块在一个名字下。
5. J 的 DELIVERY §5.1 勘误：`LpCond 解锁路径 = lp_cond_lemma 一件` 的
   说法低估了上游——`lp_cond_lemma` 在 HOL 的证明自身依赖
   list_hypermap_iso.hl 的 ~660 行 kit（本文件头注释已锚定全部引理名与
   行号）。两深件的拆分接口已由 `lpCondAssembly` 钉死，后续工作 =
   纯 discharge，不再需要重新侦察。

## 6. 交付物清单

| 路径（快照 `lpw6b2/`） | 内容 |
|---|---|
| `LpSemantics.lean` | lane 文件终稿完整副本（380 行，md5 `40f9c50149d1b6a5b8d03bca9f7e64a0`） |
| `DELIVERY.md` | 本文件 |
| `APPLY.md` | 回贴主仓操作单 |
| `MD5SUMS` | 快照全部文件 MD5 |
| `PROGRESS.md` | 时间线 |
| `logs/build_final.log` | 闸门同款终验构建日志（EXIT=0，8753 jobs，0 error） |
| `logs/envlean_selfcheck.log` | env-lean 自查日志（0 error） |
| `logs/axioms_probe.log` | `#print axioms` 九件全量输出 |
| `logs/axprobe.lean` | 探针源码 |
