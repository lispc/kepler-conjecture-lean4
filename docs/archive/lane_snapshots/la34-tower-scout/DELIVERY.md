# DELIVERY — 车道 `la34-tower-scout`（LA34 v3_defor+azim 形变塔侦察，四塔收官席）

- 日期：2026-11-04 · 车道：**纯侦察波（零证明、主仓 tracked 零改动）**
- 基线 HEAD：`1593f99a`（LA37 B6 落库日，即本车道起测点）；LA34 文件内容与 2026-09-19
  `bbe5a681`（fill 波 92→60）逐位一致（`git diff bbe5a681 HEAD -- LocalAuto34.lean` = 0 行），
  **「2026-09-19 起零触碰」实测成立**（`c53ecfb9` 2026-09-20 曾列该文件，内容无净变化）
- 交付：本件 + `Evidence.md`（命令实测链）+ `logs/`（sorry_lines / hol_proof_forms /
  hol_dep_edges / cone_sizes 四份全输出）
- 纪律实测：全程只读 grep/sed/python -I，**未用 lake**、未跑地图/农场；跑前 `ps` 实测
  lean 进程 4 个（< 6 闸值），本车道零新增 lean 进程；工具调用 ~35 / 上限 100，墙钟 ~1.5h / 上限 2.5h

## 0. 一句话结论

**LA34 = 全四塔唯一的「浅根深锥」塔：60 支 sorried 全部锚在 IMJXPHR.hl（11028 行）且
HOL 侧 60/60 为真战术证明（无条件件、无作者留注）；塔内 DAG 里 11 个根件的 cone union
= 49/60——一谱根波（W1，11 件）落地下半塔全解锁，且全部根件的证明材料现勘已在净件库
（LA17 EYYPQDW 全净、TopologyFan eFan 三件公开净、AzimLemmas.azim_eq_azim_iff 净、
CircularSolKit.kcs_clf2 桥净、LA5 CVLF_LF_F/LOCAL_FAN_IN_FF_NOT_COLLINEAR 净），
**任务书里「azim 族需 LA14 azim kit（sorried）」的前提槽经 HOL 逐件勘验为**不成立**
（勘误 #4：azim 族的 HOL 证明只引塔内 kit，不引任何跨塔 azim 连续性件）；真前置只有
两条：(a) W1 根层自身，(b) master 出口的 registry 净证卡 LA1 `ZLZTHIC_concl`（LA14
wave-2 在飞）+ `MHAEYJN_concl`（LA37 B7 在飞）两前提——LA34 全翻 ≠ IMJXPHRv2_concl
自动翻净（§4.3）。**推荐波谱 W1→W6 共 6 波 60 件，首两波（W1 根层 + W2 dist-le 族，
19 件）即可把 own-sorry 60→41 并点亮剩余 41 件的全部上游。

## 1. 塔体清册（任务 1：own-sorry 全清单，双口径）

### 1.1 双口径计数（实测）

| 口径 | 计数 | 说明 |
|---|---:|---|
| bare（`^\s*sorry\s*$`） | **60** | 与任务书现估 60 逐位一致 |
| 全文 `sorry` 串 | 63 | 60 bare + 3 处注释（:59 DISCHARGES 注、:74 FILL LOG 注、:3587 master docstring） |
| 行内骨架（`by sorry`/`:= sorry`） | 0 | 本塔无行内口径件 |

### 1.2 全清单（行号 + HOL 锚 + 章节聚类；HOL 锚 = 各件 docstring 摘录）

**Section 0 根/基座层（19 件，lean/Kepler/Text/LocalAuto34.lean）**

| lean 行 | 件名 | HOL 锚 | 锥（塔内） |
|---:|---|---|---|
| 565 | V3_DEFOR_DEFORMATION_p34 | IMJXPHR.hl:228 | 3 |
| 574 | V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34 | hl:279 | 7 |
| 635 | HYPER_MM_COLLINEAR_p34 | hl:363 | 11 |
| 695 | DEFORMATION_DIST_LE_V3_DEFOR_A_p34 | hl:482 | 0 |
| 713 | DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34 | hl:501 | 0 |
| 869 | DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34 | hl:703 | 2 |
| 882 | xrr_decreasing_lt_p34 | hl:758 | 5 |
| 888 | exp_aff_gt_by_dot_p34 | hl:801 | 0 |
| 899 | exp_aff_by_dot_p34 | hl:872 | **34** |
| 904 | IN_AFF_EQ_DOT_E2_FAN_p34 | hl:940 | **33** |
| 909 | OPEN_RELA_AFF_GT_p34 | hl:951 | **32** |
| 917 | V3_DEFOR_IN_AFF_GT_p34 | hl:1026 | 9 |
| 929 | V3_DEFOR_IN_AFF_GT_V1_p34 | hl:1075 | **23** |
| 941 | xrr_increasing_le_p34 | hl:1130 | 5 |
| 947 | DEFORMATION_DIST_LE_2_p34 | hl:1143 | 3 |
| 962 | DEFORMATION_V3_DEFOR_EDGE_p34 | hl:1190 | 2 |
| 978 | DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34 | hl:1598 | 1 |
| 1057 | DEFORMATION_V3_DEFOR_NOT_IN_V_p34 | hl:1837 | 0 |
| 1068 | DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34 | hl:1911 | 0 |

**Section 2 azim-连续性族（14 件）**

| lean 行 | 件名 | HOL 锚 |
|---:|---|---|
| 2011 | DEFORMATION_AZIM_V3_DEFOR_V1_p34 | hl:2535 |
| 2033 | DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34 | hl:2633 |
| 2054 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_p34 | hl:3291 |
| 2075 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_p34 | hl:3402 |
| 2243 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_p34 | hl:4014 |
| 2264 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_p34 | hl:4154 |
| 2417 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_p34 | hl:4829 |
| 2439 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_p34 | hl:4887 |
| 2461 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34 | hl:4947 |
| 2482 | DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_p34 | hl:5022 |
| 2503 | DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_p34 | hl:5106 |
| 2522 | DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_p34 | hl:5141 |
| 2577 | DEFORMATION_LUNAR_AFFINE_HULL_p34 | hl:5233 |
| 2595 | DEFORMATION_LUNAR_AFFINE_HULL_V1_p34 | hl:5343 |

**Section 3 composite 装配层（7 件）**

| lean 行 | 件名 | HOL 锚 |
|---:|---|---|
| 2618 | V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34 | hl:5535（mk_imp ZLZTHIC→MHAEYJN→concl） |
| 2642 | CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34 | hl:5808 |
| 2655 | DSV_V3_DEFOR_EQ_p34 | hl:5842 |
| 2662 | DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34 | hl:5975 |
| 2680 | RHO_FUN_DEFORMATION_V3_DEFOR_p34 | hl:6009 |
| 2690 | INTERIOR_ANGLE_SAME_V3_DEFOR1_p34 | hl:6051 |
| 2714 | TAUSTAR_V3_DEFOR_p34 | hl:6140（concl 定义 hl:6119） |

**Section 4 TWO_CASES 孪生塔（邻居 `w(l+k-1)`，20 件）**

| lean 行 | 件名 | HOL 锚 |
|---:|---|---|
| 2727 | HYPER_MM_COLLINEAR_TWO_CASES_p34 | hl:6316 |
| 2736 | DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34 | hl:6354 |
| 2749 | ..._A_SUC_TWO_CASES_p34 | hl:6374 |
| 2822 | ..._B_SUC_TWO_CASES_p34 | hl:6512 |
| 2835 | DEFORMATION_DIST_LE_2_TWO_CASES_p34 | hl:6563 |
| 2850 | DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34 | hl:6613 |
| 2866 | DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34 | hl:7042 |
| 2936 | DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34 | hl:7265 |
| 3086 | DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34 | hl:7609 |
| 3218 | ..._AT_V1_V1_TWO_CASES_p34 | hl:8017 |
| 3333 | ..._AT_W_V1_TWO_CASES_p34 | hl:8406 |
| 3432 | ..._AT_V_ANY_V1_TWO_CASES_p34 | hl:8838 |
| 3454 | ..._AT_ALL_V1_TWO_CASES_p34 | hl:8900 |
| 3475 | DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34 | hl:8977 |
| 3494 | DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34 | hl:9013 |
| 3513 | V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34 | hl:9171 |
| 3538 | DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34 | hl:9397 |
| 3556 | INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34 | hl:9431 |
| 3580 | TAUSTAR_V3_DEFOR_TWO_CASES_p34 | hl:9527（concl hl:9504） |
| 3588 | **IMJXPHR_p34（master）** | hl:9703（concl hl:9682 = IMJXPHRv2_concl 对齐） |

NEEDS 注记全量：塔体仅 5 处（:33/:43/:98 头注 merge 提示 + :705/:2759 两处行内
「NEEDS: the MMs-collinearity kit (HYPER_MM_COLLINEAR, still sorried)」）；**GIANT 注记：
0 处**（本塔不用 GIANT 词汇；体量风险以 HOL 块长为准，见 §2）。

### 1.3 已证底账（fill 波 92→60 的现存件，勘验一致）

FILL LOG（2026-09-19）点名的已证件逐一在位：`BBS_IMP_CONVEX_LOCAL_FAN_p34`(:494)、
`V3_DEFOR_ID_p34`(:556)、`UPS_X_POS_SEG(_C)_p34`(:504/:528)、`EXISTS_SMALL_{LE,LT}_CONST(_V1)_p34`
(:655/:675/:829/:849)、`V3_DEFOR_EQ_IN_FF_*` 整塔 22 件(:1670–:3393，含全部 `_TWO_CASES`
变体)、`V3_DEFOR_RHO_NODE(_AT_*)` 8 件(:1725–:3143)、epsilon 双胞胎(:1664)、
`DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ(_V1)`(:1145/:1161)、`EQ_W_L_IN_BBS_p34`(:2718)、
`MOD_ADD_SUB_1_p34`(:469)、`DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC(_TWO_CASES)`(:781/:2769)。
唯「xrr 单调对已填」与现状不符 → 勘误 #1（§6）。

## 2. HOL 源映射（任务 2）

- 语料双份逐字一致：`lean/scripts/local/IMJXPHR.hl` ≡ `reference/flyspeck/text_formalization/local/IMJXPHR.hl`
  （`diff -q` 空）；11028 行。
- **证明形态：60/60 = 真战术证明**（`prove_by_refinement`/`prove` 带实 tactic 脚本，无空
  `[]`、无条件化残件；4 处初筛 AUTHOR-NOTE 命中均为 `(* {{{ proof *)` 折叠标记，误报）。
  逐件块长与 tactic 密度见 `logs/hol_proof_forms.txt`（如 DEFORMATION_V3_DEFOR_EDGE
  n_tac~328 块 200 行；DSV_V3_DEFOR_EQ n_tac~245；TAUSTAR_V3_DEFOR n_tac~250；
  IMJXPHR master n_tac~289）——**本塔无 GIANT 空壳风险：每件 HOL 侧都有完整证明配方可搬**。
- 依赖形态（`logs/hol_dep_edges.txt` 全边表）：塔内边已全提（§1 锥列）；跨模块引用集中在
  `Local_lemmas`（CVLF_LF_F、LOCAL_FAN_IN_FF_NOT_COLLINEAR、ITER_CARD_MINUS1_EQ_IVS_RN1）、
  `Lunar_deform.MHAEYJN`、`Zlzthic.ZLZTHIC`（仅 master 重排层）。
- master 出口配方（NUXCOEA.hl:7717 实录）：`IMJXPHRv2 = MP_TAC IMJXPHR THEN
  ASM_REWRITE_TAC[Lunar_deform.MHAEYJN; Zlzthic.ZLZTHIC] THEN MESON_TAC`——
  **两前提在 HOL 已是异文件已证定理**，Lean 侧对应 LA1 registry 两件仍 `Proof pending`
  （`MHAEYJN_concl` decl@LA1:2232 / sorry@2248；`ZLZTHIC_concl` decl@LA1:2251 / sorry@2265，实测）。

## 3. 消费面勘验（任务 3：逐件 grep 实况，不信注记）

### 3.1 可直接消费的净件（全部实测 0 bare sorry + 签名核对）

| 边 | 供件（净） | 需方（LA34 sorried） | 实况 |
|---|---|---|---|
| LA17 | `EYYPQDW_NORMV3_p17`/`EYYPQDW_CONTINUOUS_AT_X_p17` 等 10 件全净 | NOT_IN_V 族、V3_DEFOR_DEFORMATION | **LA17 现全净**（header 注「sorried EYYPQDW_NORMV3_p17」过时 → 勘误 #3） |
| TopologyFan | `e3Fan/e2Fan/e1Fan` 公开 def(:2261–2268) + `e3Fan_dot_self` 等 | dot 四件套（exp_aff_* / IN_AFF_EQ_DOT） | 体与 `_p34` 双胞胎逐字同型；header「its cross3 twin is private anyway」过时 → 勘误 #2 |
| Kepler.Geom.AzimLemmas | `azim_eq_azim_iff`(:193) 全净 | exp_aff_gt_by_dot（affGt 特征化） | 净；Geom 层无 Text FQN 冲突 |
| CircularSolKit | `kcs_clf2`（LA1 `ConvexLocalFan` → LA2 `convexLocalFan_p2`，:91） | HYPER_MM_COLLINEAR | 净（0 sorry）；imports AzimBridge/LA5/LA9，**不回指 LA34/LA28，无环** |
| LA5 | `CVLF_LF_F`(:6740)、`LOCAL_FAN_IN_FF_NOT_COLLINEAR`(:868)、`ITER_CARD_MINUS1_EQ_IVS_RN1`(:9120) | HYPER_MM_COLLINEAR、azim 族恒等层 | LA5 全净 0 sorry（续 279 裁定复验成立）；后两件条件面为 `localFan_p2`，需经 kcs_clf2/§6 桥 |
| LA1 | `DRNDRDV_concl`(:2966，2026-09-30 discharged 净) | xrr 对（y6 导数半区） | 净；y1 导数半区（HOL `derived_form_xrr_wrt_y1`）未见同名 Lean 件 → W1 内小 port |
| LA34 自有 | relabel/rho-node 整塔 + EQ_W_L_IN_BBS + MOD_ADD_SUB_1 + A_COM_SUC 对 | azim 族、TWO_CASES 塔 | **全净**（§1.3）——TWO_CASES 塔不缺任何塔内前提 |

### 3.2 注记点名但**不构成**前置的（勘验判空）

- **LA14 azim kit**（`azim_real_continuous_on_p14`/`azim_pos_open_p14`/`azim_0_as_closed_p14`
  实测仍 sorried，LA14 = 33 bare）：header 把它列为 azim 族的背景阻塞，但 **HOL 侧 azim
  族 14 件的 tactic 脚本只引塔内 kit**（V3_DEFOR_IN_AFF_GT + NOT_IN_V_COM_EQ +
  V3_DEFOR_RHO_NODE + EQ_IN_FF_SYM，全部已证或在 W1/W2），零跨塔 azim 连续性引用
  → 勘误 #4。**这把 azim 族从「等 LA14 w2」改判为「只等本塔 W1」**。
- AzimBridge：hypermap/azimCycle 编码桥（LA3/LA4 语境），与 LA34 的 deformation-azim
  连续性**无直接边**；其价值在本塔只有经由 CircularSolKit 的间接 import 通道。LA37 B5/B6
  同型先例在 LA34 不成立（不同 kit 层），属「破局先例不可平移」的诚实记录。
- LA31/LA6：LA34 的 60 件对 LA31（残 3：WW_DEFORMATION_CONVEX_LOCAL_FAN_p31:1958、
  TAUSTAR_WW_DEFOR_p31:2667、ODXLSTCv2_p31:2679）与 LA6 **零 proof-term 边**
  （import 面与 HOL 引用面双向实测均无）；LA31 前提槽直读 LA14/LA37 出口，与 LA34 平行。

## 4. 依赖方向图（任务 4）

### 4.1 import 面实测

```
LocalAuto34 ← imports {LocalAuto1, LocalAuto17, Mathlib}        （仅此三条）
LocalAuto28 ← imports {LocalAuto1, LocalAuto17, LocalAuto34}    （★ LA28 建在 LA34 之上）
LocalConcl  ← wires IMJXPHRv2/NUXCOEAv2/ODXLSTCv2 ← LA28 三主箭头（:2341/:2360/:2326）
LocalAuto31 ← imports {LA18, PackingAuto2}（与 LA34 无边）
LocalAuto5  ← imports {LA2, LA3, TopologyFan}；AzimBridge ← {LA1..LA4, SphereKit}
```

**方向修正**：任务书语境「LA28 的债主 → LA34 线」实测应读作 **LA28（债务塔）import LA34
（债源塔）**：LA34 的 60 件是 LA28 `_MK` 塔 63 件的同构上游（LA28 sorry 名全表 =
DEFORMATION_*/V3_DEFOR_*/azim/TAUSTAR 的 `_MK` 平行变体，`logs/` 有全名单）；LA34 每翻
一件即给对应 `_MK` 件供配方（非自动折减——`_MK` 版多一层 ww_defor 复合胶水）。

### 4.2 IMJXPHRv2/NUXCOEA 主箭头线现状（LocalConcl:2357/2380 核实）

- `IMJXPHRv2_discharged`（LocalConcl:2343）确实**已消费** LA28 孪生 `IMJXPHRv2_p28`
  （LocalAuto28:2325）——但 `IMJXPHRv2_p28` 体 = `sorry`（:2340），`NUXCOEAv2_p28`
  （:2306，sorry@2321）同；**线通、债在**：这是「shim 放行 + sorryAx 流动」结构，
  与 LocalConcl 头注「LA28 (3): ODXLSTCv2/IMJXPHRv2/NUXCOEAv2 sorried」逐位一致。
- LA28 三主箭头翻净的配方 = `IMJXPHR_p34 + ZLZTHIC_concl + MHAEYJN_concl` 的 MESON
  重排（NUXCOEA.hl:7717 同型）；**LA34 master（:3588）把两 registry 前提挂为显式假设
  `(hz : ZLZTHIC_prop_p34) (hm : MHAEYJN_prop_p34)`，所以翻净 master 本身不需要两前提
  已证；但「IMJXPHRv2_concl 净证 discharge」需要**（LA1:2941/:2925/:2959 三出口实测
  仍 sorried）。
- 出口路线判决：**主箭头从 LA28 出口翻净（LA28 是 LocalConcl 已接线的形状），
  LA34 master 是其上游配方库**；LA34 自身无直连 LocalConcl 的 wire 边。

### 4.3 跨塔结论（诚实边界）

LA34 全塔翻净的**本塔内**收益 = 60→0；**跨塔**收益 = (a) LA28 `_MK` 塔 63 件的配方
底账 + 复合胶水外的一切上游清零；(b) LA1 三 registry 出口获得「仅剩两前提 + MESON 一行」
的终局形态；(c) e2e 树按 60 件全净体量增长（具体 K_REACH 增量未测——lake 禁用，
本车道不做 e2e 数值断言，只给 cone 口径排序）。

## 5. 波序工单（任务 5；cone 口径排序，双口径见 §5.7）

> 单列判据：件数 ≤12 或大件 ≤6 的波不单列 agent；预算为 agent 时（诚实估，非实测）。
> **2-strike 止损**：任一件连续两次整段会话（各自 ≥1h）编译/证明未闭 → 即挂 HOLD +
> 落 Kit-draft（skeleton + 引用清单 + HOL 行锚，不再烧预算），波内跳进下一件；
> 波交付单必须报每件 strike 数。**Kit-draft 处置**：draft 一律落 `~/c17_backup/lane_snapshots/
> la34-tower-scout/kitdrafts/`（不进主仓），下游件照常按「假设上游 HOLD」续跑，
> 不为 draft 改写下游骨架。

| 波 | 件数 | 内容（锥口径降序） | own-sorry 折减 | 单列 | 预算 | 解锁 |
|---|---:|---|---|---|---|---|
| **W1 根层** | **11** | exp_aff_by_dot(34) → IN_AFF_EQ_DOT(33) → OPEN_RELA(32) → IN_AFF_GT_V1(23) → HYPER_MM(11) → IN_AFF_GT(9) → IN_BALL_ANNULUS(7) → xrr 对(5+5) → V3_DEFOR_DEFORMATION(3) → exp_aff_gt_by_dot(0) | 60→49 | 可拆双道：W1a dot/aff_gt 链 5 件 + W1b HYPER_MM/deformation/xrr 6 件 | 3–4h | **49/60 下游全亮**；azim 族解锁（勘误 #4 生效） |
| **W2 dist-le 族** | 8 | EDGE(2,大) / BLL_COM(1,大) / DIST_LE_2(3) / B_SUC(2) / A·A_SUC·NOT_IN_V·NOT_IN_V_V1(0) | 49→41 | 否 | 3–4h（两 L 件各 ~1–1.5h） | LUNAR/CONVEX_LOCAL_FAN/Master 的距离前提 |
| **W3 azim 基座** | 8 | V1/V1_V1/AT_V1/AT_V1_V1/AT_W/AT_W_V1/AT_V_ANY/AT_V_ANY_V1（同型×4 对） | 41→33 | **是**（唯一高风险波） | 4–6h | AT_ALL 以上汇合件 |
| **W4 汇合薄件** | 8 | AT_ALL 对 → INTERIOR_ANGLE1 对 → IA1_EQ → IA_SAME → LUNAR 对 | 33→25 | 否 | 2–3h | TAUSTAR/CONVEX_LOCAL_FAN 全前提 |
| **W5 composite 装配** | 6 | DSV_V3_DEFOR_EQ(L) / CONVEX_LOCAL_FAN_V1(L giant) / CARD_FF_EQ / RHO_FUN / TAUSTAR / **IMJXPHR master** | 25→19 | **是** | 4–6h | TWO_CASES 塔配方齐备；LA28 三主箭头配方终局 |
| **W6 TWO_CASES 塔** | 19 | HYPER_MM_TW 根 → dist-le TW 6 → azim TW 5 → 汇合 TW 7（`EQ_W_L_IN_BBS`+`MOD_ADD_SUB_1`+TWO_CASES relabel 塔全净，每件=V1 姊妹的 mod 邻居重跑） | 19→0 | 否（recipe transfer） | 6–9h | 塔清零；LA28 `_MK` 塔底账清零 |

- 候选消费边（cone 口径，逐波首件）：W1 = CircularSolKit.kcs_clf2 + LA5 两件 + TopologyFan
  eFan 净件 + AzimLemmas.azim_eq_azim_iff + LA1.DRNDRDV_concl + LA17 全套；W3 =
  塔内 rho-node/relabel 净塔 + 新 port 的 ivs 恒等薄层（见 2-strike 候补）；W5/W6 = 全塔内。
- **union 口径预期**：LA34 全清后，union 口径跨塔增量 = LA28 63 + LA1 出口前提结构清简；
  IMJXPHRv2_concl 净证仍等 LA14 w2（ZLZTHIC）+ LA37 B7（MHAEYJN）落地——**不在本塔
  工单内承诺**。
- 时序：W1/W2 与 LA14 w2、LA37 B7、LA28 无资源冲突（LA34 是 LA28 的 import 前置，
  **LA28 塔波应排在 W2 之后**才吃得到配方；W1 落 5 件即已值得 LA28 波开工勘验）。

## 6. 勘误清单（注记 vs 实况）

1. **FILL LOG「xrr 单调对已填」不实**：`xrr_decreasing_lt_p34`(:882)/`xrr_increasing_le_p34`(:941)
   现均 bare sorry，塔内无其它已证 xrr 件；92→60 账面成立但此对不在已填集（其余点名件
   逐一在位核验通过）。
2. **header「TopologyFan 的 cross3 双胞胎是 private」过时**：TopologyFan:2261–2268 的
   e3Fan/e2Fan/e1Fan 现为公开 def 且体与 `_p34` 逐字同型、模块 0 sorry——merge 是
   机械件（import + 签名对齐），不构成证明风险。
3. **header「sorried EYYPQDW_NORMV3_p17」过时**：LA17 全模块现 0 bare sorry，
   NOT_IN_V 族的点名阻塞已消失（deformed-norm Cayley 材料在库净）。
4. **header「azim 族（LA14 自家 azim kit sorried）」不构成前置**：HOL 侧 14 件 azim 证明
   零跨塔 azim 连续性引用；LA14 azim 三件实测仍 sorried 但**不在 LA34 的任何边上**。
   azim 族的真前置 = W1 的 V3_DEFOR_IN_AFF_GT 对 + 塔内已证 rho-node/relabel 塔
   + 一个小 ivs 恒等薄层（HOL `VV_SUC_EQ_RHO_NODE_PRIME`/`CARD_V_EQ_SCS_K`/
   `EQ_IVS_RN` 族，LA34 库内未见同名；LA5 `ITER_CARD_MINUS1_EQ_IVS_RN1` 净但条件面
   `localFan_p2`，需桥或小 port——W3 的 2-strike 候补位）。
5. **GIANT 注记不存在**：本塔 0 处 GIANT；体量风险全部可由 HOL 块长直读
   （4 件 L 级：EDGE、EDGE_TW、DSV、CONVEX_LOCAL_FAN_V1(+TW)、TAUSTAR(+TW)）。

## 7. 诚实边界

1. 锥数值（§1.2/§5）是**本车道从 HOL tactic 引用重建的塔内 DAG**（同源双份 hl 校对），
   用于排序可信，用于精确 K_REACH 断言不可用（lake 禁用，未跑 e2e 地图）。
2. LA28 收益是「配方底账」口径，不承诺 `_MK` 件自动折减——复合胶水层是 LA28 自己的波。
3. W3 的 ivs 恒等层是本车道**唯一**新识别的未知工时位；已给它 2-strike 候补 + Kit-draft
   处置，不让它阻塞 W4 起的汇合件排期决策（HOLD 即时上报）。
4. 预算为经验估（HOL 块长 × 既有塔波速率外推），非实测承诺；W1 双道拆分是资源建议，
   单道串行亦成立。

## 8. 预算自报

- 工具调用 ~35 / 上限 100；墙钟 ~1.5h / 上限 2.5h；零 lake、零地图、零 lean 进程新增
  （跑前 ps 实测 4 < 6）；主仓 tracked 零改动（工作区 3 件既有未跟踪改动属其它车道，
  与 LA34 无关：Kepler.lean / TameList16.lean / e2e_reach_map.lean，实测不含 LA34）。
- 交付落盘：本件 + Evidence.md + logs/4 件，全部在 `~/c17_backup/lane_snapshots/la34-tower-scout/`。
