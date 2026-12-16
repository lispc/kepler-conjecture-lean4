# DELIVERY — 车道 ejrcfjd-dw-NL-lunar-w1（非共线性 Lunar 支 · HOL PROVE_THE_SLICE_ASSUMPTION 后半）

## 0. 总状态
- 基底 = 合并基底 **M1f**（`/tmp/la35split/LA35Sfx31u.M1f.lean`，11,538 行），
  **纯文末追加** 499 行至 12,037 行；交付前
  `head -11538 LA35Sfx31u.final.lean | cmp - LA35Sfx31u.M1f.lean` **PURE_APPEND_OK**。
- `kit-dw-NL.diff`（对 M1f）patch **正向 / 反向（-R）round-trip 均 cmp IDENTICAL**。
- 终态探针（probe.final.log）：**EXIT=0，0 error**（新增块内 0 error；
  新增块自带 4 条 warning：2 条 simp 冗余参数提示 + 2 条未引用前件名
  （`hw`/`hg0` 为 HOL 前件忠实保留，非缺陷），基底既有 warning 未动）。
- `#print axioms` 4 件 public 全部 `[propext, choice, Quot.sound]` 标准三
  （probe.axioms.log，EXIT=0）。
- 禁词 grep（sorry/admit/native_decide/open Classical）新增块 **0 命中**
  （唯一 "sorry" 字样为块头注记「零 sorry」文档文字）。
- `maxHeartbeats`：新增 **9 处** `set_option maxHeartbeats 400000 in` 探测器
  （nlPointPresented / nlCardTwoHalfCircle / nlHalfsumWedge / nlBranchCone /
  nlLunarKitA1 / nlLunarKitA2 / nlLunarKitA3 / nlLunarKitB /
  nlLunarKillOne / nlLunarKillAt / nlSliceNoncollinear 各件均挂），
  文件级 5000000 行未动（cmp 证明），无任何预算抬升；
  全部新件 400k 内过（whnf 烧点已通过拆件消除，见 §3）。

## 1. 交付形态（任务书 §3 选项：已闭子件 + 精确前沿）
任务书交付件 1（`nlLunarKillAt_p35` 仅根五 + hEE2）经定尺判读为**不可闭**：
其等价物即切片非共线定理本体（HOL :5747-5966 全链），而该链依赖 HKIRPEP
（local_lemmas.hl:6027）→ HALP_CIRCLE_IS_INTERSECTION（ll:5653）→
LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100（ll:5534）→
LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT（ll:4726，证明体约 810 行）←
LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI（ll:4222，约 200 行）+
HALF_CIRCULAR_IN_PLANE（ll:4431，约 180 行），合计约 1500+ 行 HOL，
属独立 HKIRPEP 波。故按任务书交付件 3 交付：

**件 1 变体（已闭，主件）**：`nlLunarKillAt_p35` = 根五前提 + `hEE2` +
**`hHK` 界面（= HKIRPEP 结论的轨道-锥两半，唯一前沿输入，逐字见签名）**
⟹ `∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → Collinear ℝ {0,z,t} → ¬ Lunar z t V E`
（弱门 HOL 原形；z = w 支经根前提换序全闭）。
**件 2（已闭，无门）**：`nlSliceNoncollinear_p35` = 根五 + `hEE2` + `hHK` ⟹
`∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`（照 `ncSliceNoncollinear_p35`
证明体，`hnl` 门实例化点改吃本块弱门 + `nc2LunarOfCollinear_p35` 对撞）。
** HKIRPEP 界面的精确缺口（下游 HKIRPEP 波闭后即全链闭）**：
`hHK : ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b → Collinear ℝ {0,a,b} → Lunar a b V E →
∃ i j : ℕ, 2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
  (∀ l, 0 < l → l < i → (rhoNode1 FF)^[l] a ∈ affGt {0,a} {rhoNode1 FF a}) ∧
  2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] b = a ∧
  (∀ l, 0 < l → l < j → (rhoNode1 FF)^[l] b ∈ affGt {0,a} {ivsRhoNode1 FF a})`
即 HKIRPEP 的「轨道 + 锥成员 ⊆ 半」两支；其内角平角四支
（LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI / LUNAR_IMP_INTERIOR_ANGLE_EQQ(ll:5915) /
AFF_IVS_RHO_NODE_EQQ(ll:5578) / CONVEX_LOFA_IMP_INANGLE_LE_PI(ll:5818) /
INTERIOR_ANGLE1_POS(ll:3989)）、集合等式反向（AFF_GT_SAME_WITH_ENDS 链）
**经逐支核验不被本块任何分支消费，未入界面**（i ≠ 0,1 亦不被消费，
以 `2 ≤ i ∧ i < V.ncard` 保留 HOL 形，`i < V.ncard ∧ j < V.ncard` 为
CARD_V_TWO_HAFL_CIRCLE 所需，保留）。

## 2. 已闭件清单（14 件；public 4 件；零 sorry）
| # | 件 | 性 | 签名要点 | HOL 对应 |
|---|---|---|---|---|
| 1 | `nlCollSwap_p35` | private | `Collinear ℝ {a,b,c} ↔ Collinear ℝ {a,c,b}`（Set.subset 双向） | INSERT_COMM 面 |
| 2 | `nlMemAffGtPair1_p35` | private | `z ∈ affGt {v0,v1} {x} ↔ ∃ β δ, 0 < β ∧ z - v0 = β•(x-v0) + δ•(v1-v0)`（面 Affsign 无锚点符号约束，锚系数自由） | COLL_IN_AFF_GT_AFF_GT_EQ(ll:5488)/AFF_GT_MONO_TRANS(ll:4343)/AFF_GT_MONO(ll:5064)/COLL_IN_AFF_GT_TOO(ll:5427) 的逐系数替代 |
| 3 | `nlAzimRay_p35` | private | `v ≠ 0 → ¬Collinear3 0 v a → ¬Collinear3 0 v b → 0 < c → y = c•b + d•v → azim 0 v a y = azim 0 v a b`（azimSpec_exists + azim_eq_of_spec 表示线性搬运，免标架坐标比对） | AZIM_EQ_0_ALT / AZIM_EQ_ALT 消费形 |
| 4 | **`nlPointPresented_p35`** | **public** | `LocalFan → hEE2 → v,w ∈ V → ∃ n < V.ncard, ρ^[n] v = w ∧ ∀ m < n, ρ^[m] v ≠ w`（kchOrbitMapV + kchOrbitCycle 直出，最小性 = 周期前 p 项两两相异） | POINT_PRESENTED_IN_RHOND1（local_lemmas1.hl:3877） |
| 5 | **`nlCardTwoHalfCircle_p35`** | **public** | `LocalFan → hEE2 → v,w ∈ V → v ≠ w → i,j < V.ncard → ρ^[i] v = w → ρ^[j] w = v → i + j = V.ncard`（前件逐字 HOL 形；轨道周期计数路线：i+j < p 违两两相异、> p 经 kchOrbitKey（i+j < 2p 由 i,j < p）亦违、= 0 经 v ≠ w 出） | CARD_V_TWO_HAFL_CIRCLE（local_lemmas1.hl:4671） |
| 6 | `nlHalfsumWedge_p35` | private | 根五片段 + `hEE2` ⟹ 楔内半和点三元组（¬Collinear3 0 v y ∧ 0 < azim ∧ azim < azim ιv） | exists_in_aff_gt_disjoint（Planarity）+ AFF_GT_SUB_AFF_UNION + WEDGE_IN_FAN_LOFA_DETER2 消费链（:5786-5805） |
| 7 | `nlBranchCone_p35` | private | 锥收口共用件：`w = β•g + δ•v`（g = ρv 或 ιv，0 < β）⟹ nlAzimRay 换生成元 + azim_self / 严格小于 ⟹ False | n<i 支 :5782-5805、n>i 支 :5906-5966 的收口核 |
| 8 | `nlLunarKitA1_p35` | private | ρ 侧非退化组：`ρv ≠ v ∧ ρv ≠ 0 ∧ ¬Collinear3 0 v ρv` | LOCAL_FAN_CHARACTER_OF_RHO_NODE2（ll:4719，↦ kchCharLite_p35 LA35Pre 在面）+ LOFA_IMP_V_DIFF（ll:6289，↦ 0 ∉ V 投影） |
| 9 | `nlLunarKitA2_p35` | private | ιv 非退化组：`ιv ≠ 0 ∧ ιv ≠ v`（ρ(ιv) = v + kchCharLite@ιv） | 同上（ρ(ιv) = v ↦ lfVertKit_p35 第 3 合取） |
| 10 | `nlLunarKitA3_p35` | private | `¬Collinear3 0 v ιv`（dart (ιv,v) 的 kchDartNonColl + inline 集合换序） | LOFA_IMP_NOT_COLL_IVS（ll:5890） |
| 11 | `nlLunarKitB_p35` | private | 楔三元组 + 轨道计数 ∃（n 最小表示、i + j = CARD V、两锥成员函数）打包 | :5747-5760 打包 |
| 12 | `nlLunarKillOne_p35` | private | **四分支矛盾核（z = v 单侧）**：根五 + `hEE2` + `t ≠ v` + `Collinear ℝ {0,v,t}` + `hHK` ⟹ False；案分 n = 0 / n < i / n = i / n > i | Lunar 分支主体（local_lemmas1.hl:5747-5966；案分同位 :5763/:5765/:5857/:5906+） |
| 13 | **`nlLunarKillAt_p35`** | **public** | **主件**：根五 + `hEE2` + `hHK`（全对 ∀ a b 形）⟹ 弱门 `∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → Collinear ℝ {0,z,t} → ¬ Lunar z t V E`；z = w 支经 hsub/hcol 的 `Set.insert_comm` 换序套单侧件 | PROVE_THE_SLICE_ASSUMPTION 的 Lunar 支原形（:5647 结论 + :5747-5966 证明；WLOG 对称支 :5654-5660） |
| 14 | **`nlSliceNoncollinear_p35`** | **public** | 根五 + `hEE2` + `hHK` ⟹ `∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`（照 `ncSliceNoncollinear_p35` 证明体：`nc2LunarOfCollinear_p35` 出 Lunar 与本块弱门对撞） | PROVE_THE_SLICE_ASSUMPTION 结论形（local_lemmas1.hl:5647 结论逐字） |

下游消费（任务书交付件 2 的 HKIRPEP-波闭后形态）：
`nlSliceNoncollinear_p35 hfan hv hw hwv hsub hEE2 hHK`，其中
`hHK` 换成 HKIRPEP 渲染件即全链闭；现形态与
`ncSliceNoncollinear_p35`（M1f 已闭，门形条件件）平级、门更弱
（`hnl : ∀ a b, ... → ¬ Lunar a b V E` 可由本块弱门 + hHK 组装）。

## 3. 证明路线与烧点处置（playbook §6 候补）
- 四分支矛盾结构（与 HOL 同位）：
  - n = 0：`w = ρ^0 v = v` 违 `v ≠ w`；
  - n < i：`w = ρ^[n] v`（`0 < n < i`）∈ ρv-锥 ⟹ 半和点 `y = (1/2)v + (1/2)w`
    同锥（逐系数）⟹ `azim 0 v (ρv) y = azim 0 v (ρv) (ρv) = 0`
    （`nlAzimRay_p35` + `azim_self`）vs 楔内 `0 <`（HOL :5782-5805）；
  - n = i：`t = w` ⟹ `Collinear ℝ {0,v,w}` ⟹ 半和点在轴线（0,v）上
    （`collinear3_iff_smul` 系数形）vs 楔内 `¬Collinear3`（HOL :5857-5929，
    HOL 的 COLLINEAR_AFFINE_HULL_COLLINEAR + AZIM_DEGENERATE 链被
    collinear3_iff_smul 直替代）；
  - n > i：`w = ρ^[n-i] t`（`0 < n-i < j`，经 `i + j = CARD V`）∈ ιv-锥
    ⟹ `azim 0 v (ρv) y = azim 0 v (ρv) (ιv)` vs 楔内严格小于
    （HOL :5906-5966，AZIM_EQ_ALT 收口被 nlAzimRay 替代）。
- **Lean 面 Affsign 定义的偏差被逐系数算术吸收**：面 `Affsign`（Aff.lean:32）
  只约束目标点严格正、无锚点符号约束，故 HOL 的锥单调/换生成元三件
  （AFF_GT_MONO_TRANS / COLL_IN_AFF_GT_AFF_GT_EQ / COLL_IN_AFF_GT_TOO）
  全部由 `nlMemAffGtPair1_p35` 的显式系数刻画替代；两支收口只消费
  「目标系数 > 0」，锚系数自由不影响（`nlAzimRay_p35` 的 d 槽任意实数）。
- **whnf 烧点与拆件**：装配期 nlLunarKillOne 单件在 400k whnf 烧穿（NC2
  现象复现）；按 playbook 拆件纪律拆为 nlHalfsumWedge / nlBranchCone /
  nlLunarKitA1 / nlLunarKitA2 / nlLunarKitA3 / nlLunarKitB / nlLunarKillOne
  七件后全部 400k 内过；过手中的 `rw ... at` 终局改 `have hz := ...; linarith`
  （对 ε-azim 原子项的 rw 重写是烧点源）；`▸` 项式记号全部改
  `by rw [← he]; exact ...`（项式 ▸ motive 歧义是次烧点源）。

## 4. hEE2 使用点
`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 在本块的使用全部经 LA35Pre 面：
- `nlPointPresented_p35` / `nlCardTwoHalfCircle_p35`：`kchOrbitMapV_p35`
  的前件（ρ-轨道 = V，轨道计数与最小表示之源）；
- `nlLunarKitA1_p35` / `nlLunarKitA2_p35`：`lfVertKit_p35`（dart 组 +
  ρ(ιv) = v）与 `kchCharLite_p35`（ρx ≠ x ∧ 轴点非共线）的前件；
- `nlHalfsumWedge_p35`：`lfVertKit_p35`（dart (v, ρv) ∈ FF 与 EE 两邻居楔
  展开 `wedgeInFanGt_two_p35`）的前件；
- 主件透传：`nlLunarKillOne_p35` → `nlLunarKillAt_p35` →
  `nlSliceNoncollinear_p35`（并经 `nc2LunarOfCollinear_p35` 传至
  `ncNotCircular_p35`，M1f 已闭链）。

## 5. HOL 行号链（逐步对应表）
| HOL（local_lemmas1.hl 除注明外） | 本块件 |
|---|---|
| :5647 结论 `!z t. z IN {v,w} /\ t IN V DIFF {z} ==> ~collinear {0,z,t}` | `nlSliceNoncollinear_p35` 结论逐字（Collinear3 = Collinear ℝ defeq） |
| :5654-5660 WLOG（INSERT_COMM 对称支） | `nlLunarKillAt_p35` 的 z = v / z = w 两支（Set.insert_comm 换序） |
| :5671-5677 CVLF_CIRCULAR_CIRCULAR_LUNAR 消费 | `nc2LunarOfCollinear_p35`（M1f 已闭，件 14 内对撞用） |
| :5678-5746 Circular 支 | `ncNotCircular_p35`（M1f 已闭；本块四分支不消费） |
| :5747 HKIRPEP SPEC t | `hHK` 界面（前沿，见 §1） |
| :5752 CARD_V_TWO_HAFL_CIRCLE | `nlCardTwoHalfCircle_p35`（件 5） |
| :5759-5762 POINT_PRESENTED_IN_RHOND1 | `nlPointPresented_p35`（件 4） |
| :5763 n = 0 支 | `nlLunarKillOne_p35` n<i 分支内 n = 0 子支 |
| :5765-5805 n < i 支（COLL_IN_AFF_GT_AFF_GT_EQ :5775、AFF_GT_MONO_TRANS :5782、DISJOINT+exists_in_aff_gt_disjoint :5786-5795、COLL_IN_AFF_GT_TOO :5811、AZIM_EQ_0_ALT :5816、楔夹逼 :5822-5832） | `nlLunarKillOne_p35` n<i 分支 + `nlBranchCone_p35` g = ρv 支 |
| :5857-5929 n = i 支（COLLINEAR_AFFINE_HULL_COLLINEAR、COLLINEAR_SUBSET、AZIM_DEGENERATE） | `nlLunarKillOne_p35` n = i 分支（collinear3_iff_smul 直替代） |
| :5906-5966 n > i 支（ITER_ADD、COLL_IN_AFF_GT_AFF_GT_EQ、AZIM_EQ_ALT、楔夹逼） | `nlLunarKillOne_p35` n>i 分支 + `nlBranchCone_p35` g = ιv 支 |
| HKIRPEP 本体（local_lemmas.hl:6027）及其依赖链 | **未闭前沿**（见 §1 精确缺口） |

## 6. 预算自报（2× 口径）
- 全会话工具调用 ≈ **95 次**（含：终端侦察 ≈ 30、探针运行 **13 轮**
  （主探针 12 + axioms 1，全部 EXIT 齐全）、修错编辑 ≈ 28、交付 ≈ 6、
  队列等待/杂项 ≈ 14）；2× 口径 ≈ **190 当量，超 110 上限**，如实上报。
- 超支原因：① whnf 烧点二分（nlLunarKillOne → 拆七件 → 三轮探-修循环）；
  ② W 车道探针长时间在飞（多次 4-5 分钟队列等待轮询）；③ 项式 `▸` /
  `rw ... at` 两类烧点源的逐点替换。
- 墙钟 ≈ **2.6 h**（2× 口径 ≈ 5.2 h 当量），超 2 h 上限，原因同上。

## 7. 文件
- `$S/LA35Sfx31u.final.lean`（终态全文，12,037 行 = M1f 11,538 + 499）
- `$S/append_block.source.lean`（追加块源，499 行）
- `$S/kit-dw-NL.diff`（对 M1f；正向 / 反向 -R patch round-trip 均 cmp IDENTICAL）
- `$S/probe.final.log`（EXIT=0，0 error）
- `$S/probe.axioms.log`（EXIT=0，4 件 axioms 全 [propext, choice, Quot.sound]）
