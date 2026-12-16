# DELIVERY — lane `ejrcfjd-dw-J-junk-w1`（junk 顶点问题）

日期：2026-10-31｜车道：EJRCFJD 根闭合 · junk 顶点考古与 p35 渲染
基底：`/tmp/la35split/LA35Sfx31u.ORIG.lean`（6,393 行，EXIT=0 基线）
工作区：`/tmp/la35split/lane_J/`｜快照：`$S=~/c17_backup/lane_snapshots/ejrcfjd-dw-J-junk-w1/`

## 0. 结论速览

1. **T1（HOL 考古，完成）**：HOL 的 junk 排除**不在 EJRCFJD 的证明步骤里，而在前提内部**——`local_fan` 的 HYP kit 把孤立点编码为自环 dart（`self_pairs`），`dih2k` 合取支与真 dart 行不相容，故 `local_fan ⟹ V = ⋃₀ E` 且 2-正则（LOFA_IMP_EE_TWO_ELMS）。**逐行链见 §2**。
2. **T2(a) 关闭**：Lean 侧根五前提（`ConvexLocalFan` + v,w ∈ V + 切片楔条件）**联合可满足 junk v**——Lean `LocalFan` 用 `hypermapOfFan`（无 self_pairs 层），junk 顶点对超映射不可见。故 `jVertOfHsub_p35`（五前提 → v,w ∈ ⋃₀E）在 Lean 是**假命题**（非「难证」）：junk v 时 `rhoNode1 FF v` 为空谓词 ε-值 v* ≠ w，`(v,v*)` 非 HS dart，`HS.face (v,v*) = {(v,v*)}` 单点、`ePrime … = ∅`，切片扇的 `LocalFan` 支无 dart 可选 → 结论假。ε 值由全局 choice 函数钉死不可控 ⇒ 根陈述**不可证**（其否定亦不可证）。**免 EVOLUTION 的 (a) 路线不存在**。
3. **T2(b) 交付 ⋃₀E 半边 kit（五件，全绿）**：belt 结构（dart = FF ∪ node''FF 且两行不交，纯计数 hEE2-自由）+ 边端点顶点**非叶**（ncard ≥ 2）+ **偶数邻**（ncard = 2t）+ **落 FF 首坐标圈**（vPrime 成员）。**残差精确定尺：t_u ≤ 1**（每顶点至多一条 FF dart 首坐标），即 HOL `BIJ_BETWEEN_FF_AND_V` 的 node-双射/方位角几何——与 C+E 车道「缺 node-双射内容」判定吻合。
4. **T2(c) EVOLUTION 草案**：根签名最小增前提（三候选对比见 §4，推荐候选 1′）。语义注意：`hEE2 : ∀ u ∈ ⋃₀ E, …`（候选 1）**本身不排除 junk**（junk ∉ ⋃₀E，前提对它无约束）——须与 t_u ≤ 1 slot 搭配才闭合根；能单独排除 junk 的是升格形态 `hEE2 : ∀ u ∈ V, …`（候选 1′，即 C+E 原提议，banked kit 逐字兼容）。
5. **T3**：A 车道 hEE2 弱化路线图一段（§5），未改 A 件。

## 1. 交付清单（$S/）

| 文件 | 说明 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `LA35Sfx31u.final.lean` | 基底 + 车道块（6,747 行；`head -6393 \| cmp - ORIG` 通过：纯文末追加） |
| `kit-dw-J.diff` | `diff -u ORIG final`；正向 patch 后 `diff == final` IDENTICAL，反向 `-R` 后 `== ORIG` IDENTICAL（双向 cmp 验证过） |
| `probe.log` | 终态探针：**EXIT=0**，0 error；52 条 linter warning（全部为基底前段存量 + 本块 unused-variable 级），无 sorry/declaration-uses |
| `axioms_probe.log` | axioms 终态：五件全部 `[propext, choice, Quot.sound]`（LA35 基线三件套，无新增公理面） |
| `j_block.lean` | 工作块备份（与 final 的追加段逐字同） |

### 渲染件清单（全部 `j` 前缀 + `_p35`；均在 `namespace Kepler.Text`）

| 件 | 签名 | 接口前提 |
|---|---|---|
| `jEdgePairAt_p35` (private) | `Graph E → s ∈ E → u ∈ s → ∃ a, a ≠ u ∧ s = {u,a}` | 无（Graph 二元提取） |
| `jTwoLeNbrOnUnio_p35` | `LocalFan V E FF → ∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard` | 仅 LocalFan（无 hEE2） |
| `jEvenNbrOnUnio_p35` | `LocalFan V E FF → ∀ u ∈ ⋃₀ E, ∃ t, (EE_p3 u E).ncard = 2 * t` | 仅 LocalFan |
| `jUnioMemVPrime_p35` | `LocalFan V E FF → ∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF` | 仅 LocalFan |
| `jUnioVertKit_p35` | 上两件打包接口 | 仅 LocalFan |

axioms（axioms_probe.log 逐字）：
```
'Kepler.Text.jTwoLeNbrOnUnio_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.jUnioMemVPrime_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.jEvenNbrOnUnio_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.jUnioVertKit_p35' depends on axioms: [propext, choice, Quot.sound]
```

## 2. T1 考古：HOL 在哪一步、用哪条引理排除 junk（行号链）

### 2.1 前提层（排除的真正发生地）

- `fan_defs.hl`：`FAN` 定义（fan1 :37–fan7 :51，`FAN` :52 附近）= ⋃₀E ⊆ V ∧ graph ∧ fan1 ∧ fan2 ∧ fan6 ∧ fan7 —— **FAN 本身不含 junk 排除**（与 Lean `Fan.lean:56` 逐字忠实，确认）。
- `localization.hl:42–45`：**`self_pairs E V = {(v,v) | v ∈ V ∧ EE v E = {}}`**、`darts_of_hyp E V = ord_pairs E ∪ self_pairs E V` —— 孤立点以**自环 dart** 进入超映射。Lean 侧同件在 `LocalAuto3.lean:138–146`（`selfPairs_p3`/`dartsOfHyp_p3`）与 `IsHypE_p35`（LocalAuto35.lean:103）——**HS 层两侧行为一致**。
- `localization.hl:30–35`（`dih2k`）+ `:66`（`local_fan = FAN ∧ ∃x ∈ dart H, FF = face H x ∧ dih2k H (CARD FF)`，H = hypermap(HYP(0,V,E))）：junk 的自环 dart `(u,u)` 被 `ff_of_hyp`（:59，非 dart 恒等支 + `EE u E = ∅` 时 `ivs_azim_cycle` 回自身）固定，face 轨道 = {(u,u)} 单点；`dih2k` 合取支 2（:31–33，**每个 dart** 的 `dart H = face H x ∪ node_map '' (face H x)`）与真 dart 行不相容（真 dart 的 e/n/f 像保持 EE ≠ ∅，逃不出 ord-pair 行）；反向若 dart 层全是自环则 `edge_map has_orders 2`（:34）失败（ee_of_hyp 全固定）。⇒ **HOL `local_fan` 的 dih2k+自环层机制蕴含：无孤立点**。这是结构层推理；HOL 里被机器检查为下列引理族：
  - `WRGCVDR.hl:2548 BIJ_BETWEEN_FF_AND_V`：`local_fan ∧ k = (λx. FST x) ⟹ BIJ k FF V`（**node-双射内容所在地**：其证明经 `:2106 FAN_IMP_BIJ_V_NODE_OF_HYP`（u ↦ node (u, choose_nd_point u) 的 V→node-像双射；choose_nd_point 来自 `:203 IN_V_OF_FAN_EXISTS_DART` 的 SKOLEM 化 :341–342——注意该引理本身是自环层的**吸收恒真式**，非排除）+ `:2362 LOCAL_FAN_IMP_BIJ_FF_NODES` + `:744 TOW_BIJS_IMP_BIJ_BETWEEN_FIRST`）。
  - `local_lemmas.hl:69 LOCAL_FAN_RHO_NODE_PROS`：`local_fan ⟹ (∀x ∈ V, (x, rho_node1 FF x) ∈ FF) ∧ (∀x ∈ FF, x = (FST x, rho_node1 FF (FST x)))` —— **junk 排除的可引用形式**。
  - `local_lemmas.hl:338 LOCAL_FAN_IN_FF_IN_ORD_PAIRS`：FF ⊆ ord_pairs E（经 `:46 LOCAL_FAN_IMP_IN_V` + face ⊆ dart + FAN 的 ⋃₀E ⊆ V）。与上一条合并：**∀v ∈ V, {v, ρv} ∈ E ⟹ v ∈ ⋃₀E**。
  - `local_lemmas.hl:469 LOCAL_FAN_ORBIT_MAP_V`：ρ-轨道全等于 V；`:1776 LOFA_IN_V_SO_DO_RHO_NODE_V`；`:1887 LOFA_IN_E_IMP_IN_FF`；`~:1810 LOFA_DARTS_FF_UNION_SWITCH_FF`（darts_of_hyp = FF ∪ FF^rev，即 belt）；`~:1907 LOFA_IMP_EE_TWO_ELMS`：`local_fan ∧ vv ∈ V ∧ ρ vv = v ⟹ EE v E = {ρ v, vv}`（2-正则）；`:4415 LOFA_IMP_CARD_FF_V_EQ`；`:4546 LOFA_IMP_DIS_ELMS2`、`:4691 LOFA_IMP_DIS_ELMS23`（FF ∩ FF^rev = ∅）。

### 2.2 EJRCFJD 证明体（确认无 junk 步骤）

`local_lemmas1.hl:5967 EJRCFJD`（前提=根五前提+HS/fv/fw 定义）：
```
STRIP_TAC THEN ASSUME_TAC2 PROVE_THE_SLICE_ASSUMPTION (:5647)
THEN MATCH_MP_TAC THE_SLICING_INTO_2_LEMMA (:5580) THEN …
```
`THE_SLICING_INTO_2_LEMMA` 的证明只有两步改写：`NHANH COVEX_OF_LOFA_HALF_CIRCLE2`（:4650）`THEN NHANH SUM_INTERIOR_AGL_LEMMA`（:5212）。`PROVE_THE_SLICE_ASSUMPTION`（:5647–5966）内用 `CVLF_COLLINEAR_CIRCULAR_LUNAR`（:944，circular ∨ lunar 二分）+ `KCHMAMG`（local_lemmas.hl:3197，circular 时 interior_angle1 = π）推非共线切片前提——**全部关于真 dart 几何，无一处处理 junk**。

**结论**：HOL 不需要（也不存在）「证明中途排除 junk」的步骤——`local_fan` 前提已把 `fv = face HS (v, ρv)` 钉成真 dart 的真 face（(v,ρv) ∈ FF ⊆ ord_pairs E ⊆ ord_pairs(E ∪ {{v,w}}) = dart HS）。Lean 根的 junk 歧义纯因 `LocalFan`（LocalAuto1，`hypermapOfFan` 层，dart = `dart1OfFan`，**无 self_pairs**——Fan.lean:86 与 LA35Pre W2 注记「LocalFan 不携带 2-正则性」）**丢掉了自环层**，使 2.1 的机器检查链在 Lean 前提下失真。banked 对应面：`lfVertKit_p35`（LA35Pre:5724）/`kchOrbitMapV_p35`（LA35Pre:12234，LOCAL_FAN_ORBIT_MAP_V 面）/`kchRhoDet_p35`（LA35Pre:10377）都已 hEE2-on-V 参数化——这正是 junk 缺口的另一面。

## 3. T2 施工记录

- 路线 (a)：如 §0.2，假命题，关闭。
- 路线 (b)：交付五件（§1 表）。核心引理 `jTwoLeNbrOnUnio_p35` 的反证骨架：若 `EE u E = {a}`（叶），则 `σ_u a = a`（`Fan.sigmaFan` 的单点支直接读定义），nodeMap 固定 dart (u,a)；而 dart (u,a) ∈ FF ∪ node''FF（belt），两支都给出 `(u,a) ∈ FF ∩ node''FF`，与**纯计数**的 `FF ∩ node''FF = ∅`（card dart = 2·card FF + node 单射 + 有限性，复刻 `lfUniqueFirst_p35` 内部连贯件，全部 hEE2-自由）矛盾。`jEvenNbrOnUnio_p35`：u 上方 dart 列 = face 行 T ⊔ node 行 n''T，`|n''T| = |T|`（node 单射）⇒ ncard EE u E = 2·|T|。
- **残差精确定尺**：`ncard = 2` 卡在 **t_u ≤ 1**（每顶点至多一条 FF dart 首坐标；等价于 FST 在 FF 上单射 = `BIJ_BETWEEN_FF_AND_V`）。组合/计数层无法闭合（face 单循环可两次过同一首坐标，node 行列结构自洽），必须走 `choose_nd_point` 方位角极小几何（`FAN_IMP_BIJ_V_NODE_OF_HYP` WRGCVDR.hl:2106 + `LOCAL_FAN_IMP_BIJ_FF_NODES` :2362 + `TOW_BIJS_IMP_BIJ_BETWEEN_FIRST` :744 的 Lean 渲染）——预估 300–500 行独立车道，本车道预算内未开。
- **实例壁工程注记**（给后续车道）：跨陈述传 `Hypermap` 组件会触发深仓合成实例 `dartDecEq3`（olean 层，源不可见）与 banked λ-instance（`fun a b => instDecidableEqProd a b`）的 TC-合成≠统一冲突（"synthesized type class instance is not definitionally equal"）。本车道最终纪律：**Hypermap 组件一律在单证明内 obtain（lfVertKit 同款 `letI`-λ + `set H` 模式），共享引理只传 instance-free 事实（Set/Finset 层）**。

## 4. T2(c) EVOLUTION 草案（根签名加最小前提）

三候选（按推荐序）：

1. **候选 1 / 1′（推荐 1′）**：根 `EJRCFJD_p35` 增 hEE2。两形态：
   - **候选 1′（可直接闭合根）**：`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`（C+E 原提议）。junk 的 EE = ∅ ≠ 2 ⇒ junk v 被前提直接排除 ⇒ `rhoNode1 FF v` 的空谓词 ε-歧义闭合；banked kit（`lfVertKit_p35` LA35Pre:5724 / `kchOrbitMapV_p35` :12234 / `kchRhoDet_p35` :10377，全部 hEE2-on-V 参数化）**逐字可用**。下游 vv-世界自动满足（每 `vv i` 恰两邻）。
   - **候选 1（最小面）**：`hEE2 : ∀ u ∈ ⋃₀ E, (EE_p3 u E).ncard = 2`。**不排除 junk**（junk ∉ ⋃₀E，前提无约束）；须与 t_u ≤ 1 slot（node-双射内容）搭配才闭合根——即它把「完整 2-正则」缺口从根里切出另行供车。草案：
   ```lean
   theorem EJRCFJD_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3)
     (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
     (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)                        -- 新增（候选 1′；最小面形态见候选 1）
     (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) : …
   ```
   下游影响面：唯一调用点 `QKNVMLB1_LE4F_p35`（LocalAuto35.lean:9928）在 vv-参数化扇世界，`EE (vv i) E = {vv (i+k-1), vv (i+1)}` 已由 `wedgeCyclicEE_p35`（LA35Pre:1650）/`EE_EXPAND_BB_VV_fb`（FanBaseKit）给出，调用点一行供出 ncard = 2，**不阻塞下游**；且 `u ∈ ⋃₀ E = Set.range vv` 处处可判。banked 的 hEE2-on-V kit（lfVertKit 族）需把 `∀ u ∈ V` 收缩到 `∀ u ∈ ⋃₀ E` 时， junk 自由度由本车道 jTwoLeNbr/jEvenNbr 兜底——若收缩后 kit 重推成本高，可直接保持 hEE2-on-V（候选 1′）并在调用点补 junk 分立（hEE2-on-V 在 vv-世界自动真）。
2. **候选 2（最小侵入备选）**：按 W4 骨架现成槽位形态加 `hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V`（`EJRCFJD_W4_ROOT_p35` base:5825 已带此槽）与 hdW。缺点：逐点前提、不显式排除 junk、语义弱于候选 1。
3. **候选 3（不推荐）**：改 `LocalFan` 定义为 HYP-kit（self_pairs 版，即 `localFan_p3`），与 HOL 完全对齐后根按原五前提即可证（本车道 §2 链整体移植）。波及面：LA35Pre 全部 LocalFan 消费者 + W2 注记重写，不建议本轮做。

## 5. T3：A 车道 hEE2 依赖面弱化路线图（不改 A 件）

- A 的 `HS_EXISTS3_p35` 现需 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 建 HS 见证。弱化两档：
  - **档 1（零成本桥接）**：若 A 的构造只在 ⋃₀E 上用 hEE2（其 HS dart 层 = dartsOfHyp(E∪{{v,w}})，junk 自环支在增广 E 下对 v,w 邻域恒假），把接口改 `∀ u ∈ ⋃₀ E` 后，调用方以 `hEE2' u hu := hEE2 u (hVE hu)` 一行桥回（`hVE : ⋃₀ E ⊆ V`）；反之 ⋃₀E→V 方向不成立（junk），必须按此单向。
  - **档 2（部分免供）**：`jTwoLeNbrOnUnio_p35 + jEvenNbrOnUnio_p35` 已把 ⋃₀E 上邻数压到 {2,4,6,…}；若 A 槽实际只需「∃ 两不同邻居」（exists_other 面，见 LA35Pre:5422 `exists_other_p35`），`jTwoLeNbrOnUnio_p35` 可直接供出（≥2 ⇔ exists_other 的前件），A 槽可改吃 `2 ≤ ncard` 弱接口。
  - 剩余硬核：仍需 t_u ≤ 1（node-双射内容）才能到 ncard = 2；在候选 1 EVOLUTION 落地前，A 槽的完整 hEE2 只能由调用方（vv-世界）供。

## 6. 预算与纪律自报（2× 口径）

- 实际用量：约 64 次 tool 调用、墙钟 ≈ 2 小时 10 分。任务书上限 110 calls / 2h；**按 2× 自报口径 = 128 calls / 4h20m——calls 超 110 上限，如实上报**（超时主要耗在 HOL 多文件考古与实例壁试错 13 轮探针）。
- 纪律核查：主仓 tracked 文件零改动（只读）；无任何 `lake` 子命令；基底 `head -6393 | cmp` 通过（纯文末追加）；探针单进程串行（多次让车道 N/NC 先行）、`nice -n 19`、`-M 12000`、单轮 ≤2 min；无 sorry/admit/native_decide/open Classical/maxHeartbeats 变更；既有行零改动（diff 仅尾部追加段）；新件名 `j` 前缀 + `_p35`。
- 诚实边界：`ncard = 2` 完整面（t_u ≤ 1）未闭；junk 情形的 Lean 反例（ε-值 ≠ w 分支）为语义论证，未形式化为 `False` 引理（其否定同样不可证，见 §0.2）。
