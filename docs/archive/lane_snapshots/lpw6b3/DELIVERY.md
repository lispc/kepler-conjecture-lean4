# DELIVERY — Lane X（LP W6-B 第三件：`lp_cond` 深件解锁 · 节点计数链先攻）

日期：2026-10-23。

## ⚠ 零删除改版（编排者验收反馈后重交付，覆盖本快照）

首版（721 行，md5 `07d90c48…`）把 R 主件的 `hbijNode` binder 与同步注释做了
结构性删除，过不了闸门规则②（A7 线同型先例）。已按指令重做：
- 从基线（主仓 HEAD 5447e78a 的 380 行版，md5 `40f9c501…`，与
  /tmp/origLpSem_x.lean 逐字节一致）出发；
- **R 的两枚假设型主件 `lpCondAssembly` / `iso_of_lpCondAssembly` 原样保留**
  （binder、证明体、docstring 均未动）；
- 无假设版改为**新增定理** `lpCondAssembly_nf` / `iso_of_lpCondAssembly_nf`
  （陈述与旧版逐字同型，证明 = 注入真证 `lpBijOnNodeOfIso` 后转调旧版，项式
  三行）；
- 同步注释零删除：文件头注释原文保留，更新以 `--` 行注释追加在
  `open Classical` 之后；R 主件区段后的更新说明同为追加；
- **git diff 对基线 0 删除行、纯新增 401 行**（含 `--` 追加行与两个 `_nf`
  定理）；15 件计数链新增件照旧；
- 终验重跑：锁内 `lake build Kepler.Text.LP.LpSemantics` → EXIT=0，
  8753 jobs，0 error，自然退出（logs/build_final.log）；公理面重探
  （logs/axioms_probe.log）：`lpCondAssembly_nf` /
  `iso_of_lpCondAssembly_nf` / `lpBijOnNodeOfIso` = 纯标准三。
- **新旧关系与下游消费**：`lpCondAssembly_nf` 结论与 `lpCondAssembly` 逐字
  同型但前提严格更弱（少一个假设），**下游（`contravening_lp_cond` 装配、
  W6 下游）应消费 `_nf` 版**；旧假设版保留作历史/审计锚不再需要。
- 闸门 THM 建议 = `lpCondAssembly_nf`（公开、消费 contraveningLpFan 的
  sorryAx 链）。

原首版报告正文如下（其中 §3 的"改写 diff"已由上述零删除改版取代，仅存档）。
本克隆内 `PackingAuto25.lean` 的未提交改动**非本 lane 所为**（并行车道残留），
未触碰、未纳入任何验证。

构建验证（收笔终查，闸门同款）：
`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
Kepler.Text.LP.LpSemantics` → **EXIT=0**，`Build completed successfully
(8753 jobs)`，0 error，自然退出（logs/build_final.log）。中途 `lake env lean`
自查 5 轮（logs/envlean_check{1..5}.log，末轮 0 error）。

公理面（logs/axioms_probe.log）：
- `lpElementsCoverage` = `[propext, Quot.sound]`；
- `lpBijOnNodeOfIso` / `lpCondAssembly` / `iso_of_lpCondAssembly` /
  `exists_nodeInverse` = 纯标准三 `[propext, Classical.choice, Quot.sound]`；
- `contraveningLpFan`（Lane J 原件，未动）= 标准三 + `sorryAx`（100% 继承
  ContraFan 链，不变）。

## 0. 结论速览

1. **`hbijNode` 侧全套闭合**：HOL `fan_list_nodes_iso_BIJ`
   （list_hypermap_iso-compiled.hl:777-787）的装配形以 `lpBijOnNodeOfIso`
   真证落地——**σ-orbit 内容零消费**（比 R 的预估更省：五件计数链在 Lean 里
   合并为三件 ncard 计数 + 覆盖件 + 两支迁移）。
2. **R 主件已转无假设版**：`lpCondAssembly` / `iso_of_lpCondAssembly` 的
   `hbijNode` 假设消掉，前提面只剩 `hdecomp`（σ_fan 轮换性深件）。
   `contravening_lp_cond` 装配（HOL :394-402）现只欠 `hdecomp` 一件。
3. 15 件新件全真证零 sorry；禁词 grep（含注释）零命中。
4. **hdecomp 侧侦察（不动手）**：缺口比 R 估计的小——Lean `Fan.lean` 已有
   `sigma_bijOn`（σ_v 在 `setOfEdge v` 上的 BijOn，含 surjOn，:781/:958 用例），
   R 说的"只给 ⊆ 不给覆盖"已被部分解除；剩**单循环性**（方位角序下降论证，
   HOL NODE_HYPERMAP_OF_FAN_ALT :1545 的核心）。

## 1. 阶段 1：纸上定案（拆解清单，任务书要求的打头项）

HOL 原证结构 = `finite_surj_eq_bij`：SURJ（`fan_list_nodes_iso_surj` :719）+
两侧有限（`fan_imp_finite_set` :42 / `FINITE_SET_OF_LIST`）+ 基数链
`CARD V = number_of_nodes(hypermap_of_fan) = number_of_nodes(hypermap_of_list)
= sizel(list_of_elements) = CARD(elements_of_list)`（`fan_number_of_nodes` :59 ←
`NODE_SET_AS_IMAGE`；`iso_number_of_nodes` hypermap_iso.hl:651；
`good_list_nodes_condition` list_hypermap.hl:1025；`card_set_of_list_uniq` +
`uniq_list_of_elements` :904）。

**定案时的两个关键改判**（相对任务书预设）：
1. `fan_list_nodes_iso_surj` 两支对 `hyp_iso_eq_fan_list_iso` 的消费只是
   `FST(f d) = h'(FST d)`——在装配陈述里它就是 `hdecomp` 假设，故 SURJ 方向
   不含任何 σ-orbit 内容（任务书的"elements 投影覆盖"保留，但用途降为
   喂 list 侧基数注入）；
2. fan 侧基数（`NODE_SET_AS_IMAGE` 镜像）不需要 node-orbit = fiber 的
   σ-轮换性：`nFanPair` **定义性保 FST**（Fan.lean:113）+
   `nFanPair_iterate`（:1045，现成）+ `nodeMapTl_apply`（TameLp:585，现成）
   直接给出注入 `v ↦ node(v, w_v)` 的单射性，两个方向的 ncard 不等式即够
   （鸽笼只需 `card V ≤ card elements`）。

最终拆解清单（依赖序，全部落地）：

| # | 件 | HOL 对应 | 估行→实况 | 依赖 |
|---|---|---|---|---|
| 1 | `lpElementsCoverage`（投影覆盖） | `IN_SET_OF_LIST` converse | ~15→**18** | 无（`mem_iff_getElem` + witness 取循环 zip 第二表第 i 项 + `getElem_zip`，零 case 分析） |
| 2 | `lpMemDartsList`/`lpCoeMemDartsList`（coe 桥×2） | `darts_of_list` 往返 | ~8→**10** | `darts_hypermapOfList` |
| 3 | `lpMemNodeIff`（node 成员轨道刻画） | `Hypermap.node`/`orbit_map` def | ~12→**14** | `Equiv.Perm.coe_pow` |
| 4 | `lpNodeMapIterate`（fan nodeMap 迭代：留 dart1 + FST 不变） | `fst_n_list_ext_power` fan 侧镜像 | ~15→**17** | `nodeMapTl_apply`+`nFanPair_iterate`+`nFanPair_mem_dart1` |
| 5 | `lpNodeIterComm`（iso nodeMap 迭代交换） | `iso_components` | ~12→**17** | 件 4 + `hisoComm` 迭代化 |
| 6 | `lpOrbitTransport`（`f '' node_fan d = node_list (f d)`） | `iso_components` node 支 | ~18→**26** | 件 3+5 |
| 7 | `lpFanNodeCardLe`（V.ncard ≤ nodeSet(fan).ncard） | `fan_number_of_nodes`/`NODE_SET_AS_IMAGE` | ~30→**33** | `lpFan_setOfEdge_ne`+choose+件 4+`ncard_le_ncard_of_injOn` |
| 8 | `lpIsoNodeCardLe`（nodeSet(fan) ≤ nodeSet(list)） | `iso_number_of_nodes` | ~30→**43** | 件 6+`node_eq_of_mem`+`hisoDart`+`setOfOrbits_finite` |
| 9 | `lpNodeListCardEq`（nodeSet(list) = elementsOfList.ncard） | `good_list_nodes_condition`+`card_set_of_list_uniq`/`uniq_list_of_elements` | ~25→**27** | `hnodes`+件 1+`InjOn.ncard_image` |
| 10 | `lpNodeMapsTo`/`lpNodeSurjOn` | `fan_list_nodes_iso_surj` 两支 | ~25→**36** | 件 1+`hdecomp`+`hisoDart`+`dart1OfFan_fst_snd_mem` |
| 11 | `lpBijOnNodeOfIso`（= hbijNode 真证版） | `fan_list_nodes_iso_BIJ` 本体 | ~35→**46** | 件 7-10 + 鸽笼（`ncard_image_le`+`ncard_sdiff_singleton_lt_of_mem`+`lt_of_lt_of_le`） |
| 12 | R 主件改写 ×2 | `lp_cond_lemma` 装配 | ~10→**8** | 件 11 |

任务书问"覆盖件 + 五件计数链是否够"——**够，且更省**：五件计数链合并为
件 7/8/9 三件 ncard 计数；`card_set_of_list_uniq`/`uniq_list_of_elements`
被 `hnodes`（nodeSet 等式假设）+ 件 1 吸收。

## 2. 逐件证法要点（踩雷实录）

- **件 1**：`List.mem_iff_getElem`（core :482）取 `⟨i, hi, hxi⟩`；witness 直接
  取 `(x, (l0.drop 1 ++ l0.take 1)[i]'hiA)`——**无需** singleton/末元素分支；
  `(zip)[i]` 在项位置必须带显式 `'hiZ`（长度由 `length_append/drop/take`
  + omega 备齐）；flatten 成员构造用 `List.mem_map.mpr`（匿名 ⟨⟩ 对
  `List.Mem` 双构造子不合法——R 的收件只 obtain 不构造所以没踩过）。
- **件 4**：succ 步 `rw [Function.iterate_succ_apply', nodeMapTl_apply hmem]`
  ——**不要用 `show` 手工展开 `f^[n+1] x`**（Equiv.Perm coe 层 show 的 defeq
  检查会失败，check1 实录）；FST 支 `simp [nFanPair, hfst]` 一发。
- **件 5**：`simp only [Function.iterate_succ_apply']`（两侧同时归约，比
  定向 rw 稳）+ `rw [ih, (hisoComm _ (mem_dartsTl hmem)).2.1]`。
- **件 3/6**：node 成员统一走 `lpMemNodeIff`（`^[n]` 形），与 orbitMap 的
  `(p ^ n)` 形只在件 3 内部经 `Equiv.Perm.coe_pow` 换算一次；**运输件里不要
  把 coe_pow 混进 rw 链**（check2 的 `⊢ V3 → ℕ` 诡异残标即源于此——见下条）。
- **⚠ 本波最大新雷：未使用的隐式绑定器**。`lpNodeIterComm`/`lpOrbitTransport`/
  `lpIsoNodeCardLe` 初版带了用不上的 `{h' : V3 → ℕ}` 绑定器（陈述与前提类型
  都不含 h'），调用点报 `don't know how to synthesize implicit argument h'`
  并伴随**残标 `⊢ V3 → ℕ`**（h' 的类型本身！）的 unsolved goals——linter 的
  "Variable name h' is not explicitly referenced" 警告是先导信号。凡私有
  中间件，绑定器逐个核对"确实出现在陈述里"再写。
- **⚠ choose 依赖函数**：`have hex : ∀ v ∈ V, ∃ w, …` 经 `choose` 产出
  **`w : (v : V3) → v ∈ V → V3`**（依赖函数，把 ∈-证明吃进参数）——
  restate 为 `∀ v : V3, ∃ w, v ∈ V → {v, w} ∈ E` 再 choose，得 `w : V3 → V3`
  与 `hw : ∀ v, v ∈ V → {v, w v} ∈ E`。
- **⚠ setOf 构造的语法形**：`(v, w v) ∈ dart1OfFan V E` 用
  `Set.mem_setOf.mpr (hw v hv)` 会因谓词实例化在 `(v, w v).1` 投影上
  type mismatch——`simp only [dart1OfFan, Set.mem_setOf_eq]` 后 `exact` 最稳。
- **⚠ beta-redex 假设**：`refine …(fun O => f '' O)…` 引入的 injOn 假设
  hEq 是 `(fun O => f '' O) orbit = …` 红ex 形，`rw [hEq]` 不匹配目标——
  先 `have hEq' : <beta 展开> := hEq` 再 rw（件 8/件 7 两处）。
- **件 11 鸽笼**：反证 ¬injOn → `h' '' (V \ {a})` 仍覆盖 elements →
  `ncard_le_ncard` + `ncard_image_le hfinVd` + `ncard_sdiff_singleton_lt_of_mem`
  四段夹出 `(V\{a}).ncard < (V\{a}).ncard`；**lt/le 混合链用 `lt_of_lt_of_le`**
  （`.trans` 对 `h3 : x < y` + `hchain : y ≤ z` 不工作）。
- `Set.Finite` 的构造别用匿名 ⟨finset, proof⟩（会撞 Equiv.mk 报错）——
  `Set.Finite.subset (Finset.finite_toSet l.toFinset) (…)` 路线。
- `Set.ne_empty_iff_nonempty` 本版不存在，正名 `Set.nonempty_iff_ne_empty`
  （**方向**：`.mpr (h : s ≠ ∅) : s.Nonempty`）。
- `Kepler.Text.pow_apply_mem_orbitMap`/`Kepler.Text.setOfOrbits_finite` 在
  `Kepler.Text` 命名空间（**不在** `Kepler.Text.Hypermap` 下；orbitMap/setOfOrbits
  同）——`Hypermap.` 前缀报 Unknown constant。
- nodeSet 成员：`Set.mem_setOf.mp/mpr ⟨d, hd, rfl⟩`（setOf 形，别赌匿名构造
  直接吃 Set.Mem）；BijOn 的 mapsTo/injOn binder 是 **Set-coe mem**
  （`Finset.mem_coe.mpr` 桥），而 hisoComm 的 binder 是 Finset mem（mem_dartsTl
  直供）——两种 mem 别混。

## 3.（存档，已被零删除改版取代）首版 R 主件改写 diff

R 的两件是本会话新增未冻结件；按任务书授权把假设型陈述重写为无假设版本：

```diff
 theorem lpCondAssembly …
     (hlpfan : LpFan V E) (hgood : GoodList L) (hnodes : GoodListNodesTl L hL)
-    (hbijNode : Set.BijOn h' V (elementsOfList L))
     (hdecomp : ∀ d ∈ dart1OfFan V E, f d = (h' d.1, h' d.2))
     …
   (∀ x, x ∉ elementsOfList L → h x = 0) := by
+  have hbijNode : Set.BijOn h' V (elementsOfList L) :=
+    lpBijOnNodeOfIso hlpfan hnodes hdecomp hisoDart hisoComm
   obtain ⟨h, hmemS, hinvS, hbijH, hzero⟩ := exists_nodeInverse hbijNode
   …（R 原证明体自此逐字未动）
```
`iso_of_lpCondAssembly` 同型：删 `(hbijNode : …)` binder、调用改
`lpCondAssembly hlpfan hgood hnodes hdecomp hisoDart hisoComm`。
**结论（∃ g h, 十一合取）逐字未动**；`h'` 保持全称参数（其角色 = HOL 的
`fan_list_nodes_iso (f,(V,E))`，hdecomp 即其定义性质，强度等价）。
其余删除 13 行全为注释（头注释/主件 docstring 中"两枚假设"的陈旧表述，
已同步改写并加【W6-B 第三件改写注记】）。无任何定理被删除；旧假设版语义
由新件严格包含（新主件 + 任意 hbijNode 反例不存在——hbijNode 变可证）。

## 4. hbijNode 闭合状态：**闭合**

`Set.BijOn h' V (elementsOfList L)` 在前提
`(hlpfan, hnodes, hdecomp, hisoDart, hisoComm)` 下真证（`lpBijOnNodeOfIso`，
46 行）。R 的 `contravening_lp_cond` 装配现在只欠 `hdecomp` 一件。

## 5. hdecomp 侧侦察笔记（未动手）

1. **`sigma_bijOn` 已在 Fan.lean**（:781/:958 用例可反查定义）：σ_v 在
   `setOfEdge v V E` 上的 `Set.BijOn`（mapsTo/injOn/surjOn 三件齐）——R 报告
   "iterates_mem_setOfEdge 只给 ⊆ 不给覆盖"的说法**已过时**：surjOn 给出
   每个邻居有 σ-前驱。
2. **仍缺的单循环性**：orbit(CHOICE(setOfEdge v)) = setOfEdge v 需要
   σ_v-置换是**单循环**（方位角序下降/极小角元论证），即 HOL
   `NODE_HYPERMAP_OF_FAN_ALT`（hypermap_and_fan.hl:1545）的证明核；
   sigma_bijOn 的三件不自动给出。
3. **本波沉淀可直接复用**：`lpNodeMapIterate`（nodeMap 迭代留 dart1 + FST
   不变——恰是 `fst_n_list_ext_power` 的 fan 侧镜像，R 列为未移植）、
   `lpMemNodeIff`、`lpNodeIterComm`、`lpOrbitTransport`（hdecomp 的证明骨架
   `f y = (h' y.1, h' y.2)` 正是沿件 6 的轨道逐点搬运）。list 侧还需
   `FST (nList L d) = FST d`（`fst_n_list_ext_power` 的 list 侧，未探；nList
   = prevEl/findFace 组合，TameLp la7 层的 `la7_prevEl_*`/`findFace_*` 或可拼）。
4. hdecomp 落地后：`contravening_lp_cond` = `contraveningLpFan` +
   `lpCondAssembly` 装配 ~5 行（R DELIVERY §5.1 路线图不变）。

## 6. 给下一波的地图笔记

1. `GoodListNodesTl` 的 nodeSet 等式形态（Lean）与 HOL `good_list_nodes`
   逐字同义——本波证明它是"node 计数条件"的充要载体（件 9），Assembly 侧
   `GoodListNodes := True` 占位的 DEF-FIX 切换可放心引用本件作语义锚。
2. 本波 toolchain 新雷已列 §2（未用隐式绑定器 / choose 依赖函数 / setOf 语法形 /
   beta-redex 假设 / lt-of-le 链 / Kepler.Text 命名空间漂移）——建议编排者
   入 §5.3。
3. `lpBijOnNodeOfIso` 是公开件（无 private），可直接被 LpCond 下游/审计探针
   引用；其余中间件 private（闸门审计选公开名时用 `lpBijOnNodeOfIso` 或
   `lpCondAssembly`）。
4. 工作区注意事项：/tmp/p4pE 克隆内 `PackingAuto25.lean` 有并行车道未提交
   改动（+178 行，非本 lane），闸门验收时请以 LANE_FILES 隔离。

## 7. 交付物清单

| 路径（快照 `lpw6b3/`） | 内容 |
|---|---|
| `LpSemantics.lean` | lane 文件终稿完整副本（721 行，md5 `07d90c48…`） |
| `DELIVERY.md` | 本文件 |
| `APPLY.md` | 回贴主仓操作单 |
| `MD5SUMS` | 快照全部文件 MD5 |
| `PROGRESS.md` | 时间线 + 阶段 1 定案 |
| `logs/build_final.log` | 闸门同款终验（EXIT=0，8753 jobs，0 error） |
| `logs/envlean_check1-5.log` | 中途自查日志（末轮 0 error） |
| `logs/axioms_probe.log` | `#print axioms` 六件全量输出 |
