# DELIVERY — 车道 `la28-tower-w1`（LA28 `_MK` 形变塔，波 1）

- 日期：2026-11-04 · 基线 HEAD：`66b40092`（开工/收工同点，主仓 tracked 零改动）
- 工作区：`/tmp/la28-tower-w1/`（`base.lean` = `git show HEAD:lean/Kepler/Text/LocalAuto28.lean`；
  `Work.lean` = base + 本波施工，**2356 → 2500 行**）
- 产物：本件 + `Evidence.md` + `Work.lean` + `kit-w1.diff` + `logs/`（13 件）
- 纪律：零 `lake build`、零 `auto_gate`、零官方地图；全程 standalone `lean`
  （`LEAN_PATH` = 8 个 `lean/.lake/packages/*/.lake/build/lib/lean` + `lean/.lake/build/lib/lean`），
  `nice -n 19`，自有 lean 并发 = 1

## 0. 一句话结论

**5/5 计划件全闭，own-sorry 63 → 58**（+149/−5，净 +144，2356 → 2500 行；删除面 **恰 5 条 bare sorry**，零陈述改动），
`kit-w1.diff` 对 HEAD `66b40092` `git apply --check` **PASS**、应用到干净 base 后与 `Work.lean`
**逐字节一致**，standalone 编译 **RC=0 / 0 error**（余 58 条既有 sorry 的 warning），
5 件 `#print axioms` **全部恰标准三** `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。

**孪生判定（关键结论，与任务书假设不同）**：LA28 的 `*_MK_p28` 与 LA34 的 `*_p34`
**严格孪生集 = ∅（0 件）**——63 支 sorried 中仅 **10 支**在 LA34 有同名族对应件，
且**无一件陈述逐字/defeq 相等**（9 支是 `v3DeforV5` 重定心形、1 支是 `v3DeforV1` 重定心形，
LA34 侧是未重定心的 V1 形）。真正可复用的是 LA34 W1 的 **11 件已闭件作为根配方**
（本波据此闭 5 件：`HYPER_MM_COLLINEAR_p34` ×3、`OPEN_RELA_AFF_GT_p34` ×1、
`V3_DEFOR_DEFORMATION_p34` ×1 + `v3DeforV4` defeq 桥），非「一行消费」。

## 1. 只读侦察（任务 1）

### 1.1 own-sorry 全量台账（63 条）与 LV15 口径对照

**基线实测**（`base.lean`）：

| 口径 | 值 |
|---|---:|
| `grep -cE '^\s*sorry\s*$'`（bare） | **63** |
| `grep -c sorry`（含注释/文档串） | **66** |
| 行内骨架（`by sorry` / `:= sorry`） | 0 |
| 顶层公开 theorem/lemma | **108**（总 128 − 20 件 `private theorem`） |
| 公开 def | 3（`v3DeforV4_p28`/`v3DeforV5_p28`/`epPair_p28`） |
| 私助件 | 20（全部已证，0 sorry） |

**与 LV15（`~/c17_backup/lane_snapshots/lv15-la28-w1/DELIVERY.md` §1/§2）对照**：
LV15 的「108 顶层公开定理 = 42 clean + 66 sorried」与本次实测**同源同数**；其 66 是
`grep -c sorry` 口径（63 bare + 3 处文档串：`base.lean:36/43/56` 的 `sorry` / `sorry`s`）。
**逐位核对：LV15 §2 点名的 66 支与本地 63 支 bare + 3 注释一一吻合，零漂移**。
差异仅在口径表述：LV15 说「66 支 sorried」，本项目口径应为 **63 支 bare sorry 定理**
（45 支公开定理 clean = LV15 的 42 支种子 + 3 支「在锥且已证」件：`MMS_IMP_BBS_p28` / `MMS_IMP_BBPRIME_p28` / `NORM_LE_2_IN_BBS_p28`）。

全量台账（`sorry` 行号 / 定理名 / 声明行；**闭** = 本波已闭）：

| sorry 行 | 定理 | decl 行 | 本波 |
|---:|---|---:|---|
| 860 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28` | 852 | — |
| 928 | `V3_DEFOR_IN_AFF_GT_V1_MK_p28` | 920 | **闭** |
| 939 | `V3_DEFOR_INCREASING_IN_ANGLE_p28` | 931 | — |
| 951 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28` | 942 | — |
| 964 | `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28` | 954 | — |
| 1014 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28` | 1006 | — |
| 1040 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28` | 1030 | — |
| 1053 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28` | 1043 | — |
| 1335 | `DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28` | 1314 | — |
| 1357 | `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` | 1343 | — |
| 1373 | `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_p28` | 1360 | — |
| 1397 | `DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28` | 1376 | — |
| 1414 | `V3_DEFOR_EQ_IN_FF_SUC_MK_p28` | 1400 | — |
| 1431 | `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_p28` | 1417 | — |
| 1455 | `DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28` | 1434 | — |
| 1472 | `V3_DEFOR_EQ_IN_FF_NOT_MK_p28` | 1458 | — |
| 1489 | `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28` | 1475 | — |
| 1514 | `DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28` | 1492 | — |
| 1538 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28` | 1517 | — |
| 1559 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28` | 1541 | — |
| 1581 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28` | 1562 | — |
| 1589 | `V3_DEFOR_DEFORMATION_V5_p28` | 1584 | **闭** |
| 1609 | `DEFORMATION_LUNAR_AFFINE_HULL_MK_p28` | 1592 | — |
| 1640 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28` | 1614 | — |
| 1654 | `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28` | 1643 | — |
| 1661 | `DSV_V3_DEFOR_EQ_MK_p28` | 1657 | — |
| 1685 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28` | 1664 | — |
| 1705 | `TAUSTAR_V3_DEFOR_MK_p28` | 1688 | — |
| 1718 | `DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28` | 1710 | **闭** |
| 1730 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28` | 1721 | — |
| 1740 | `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28` | 1733 | **闭** |
| 1753 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28` | 1743 | — |
| 1767 | `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28` | 1756 | — |
| 1779 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28` | 1770 | — |
| 1789 | `DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28` | 1782 | **闭** |
| 1803 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28` | 1792 | — |
| 1817 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28` | 1806 | — |
| 1826 | `DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28` | 1820 | — |
| 1835 | `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28` | 1829 | — |
| 1844 | `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28` | 1838 | — |
| 1860 | `V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28` | 1847 | — |
| 1876 | `V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28` | 1863 | — |
| 1900 | `DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28` | 1879 | — |
| 1917 | `V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28` | 1903 | — |
| 1933 | `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28` | 1920 | — |
| 1957 | `DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28` | 1936 | — |
| 1974 | `V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28` | 1960 | — |
| 1995 | `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28` | 1981 | — |
| 2020 | `DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28` | 1998 | — |
| 2037 | `V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28` | 2023 | — |
| 2054 | `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28` | 2040 | — |
| 2079 | `DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28` | 2057 | — |
| 2104 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28` | 2082 | — |
| 2125 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28` | 2107 | — |
| 2148 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28` | 2129 | — |
| 2168 | `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28` | 2151 | — |
| 2198 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` | 2172 | — |
| 2222 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28` | 2201 | — |
| 2243 | `TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28` | 2226 | — |
| 2302 | `NUXCOEA_p28` | 2286 | — |
| 2321 | `NUXCOEAv2_p28` | 2306 | — |
| 2340 | `IMJXPHRv2_p28` | 2325 | — |
| 2354 | `ODXLSTCv2_p28` | 2344 | — |

机器可读：`logs/own_sorry_ledger.tsv`、`logs/own_sorry_after_w1.tsv`、`logs/closed_w1.txt`。

### 1.2 孪生分析（LA28 `*_p28` vs LA34 已闭 `*_p34`，逐件）

**A. 命名映射**（本塔实际约定，非简单后缀替换）：
`X_MK_p28` ↔ `X_p34`；`X_MK_TWO_CASES_p28` ↔ `X_TWO_CASES_p34`；`X_p28` ↔ `X_p34`。

**B. 严格孪生集 = ∅**。判定链（`logs/twin_table.txt`）：

| 判据 | 结果 |
|---|---:|
| 63 支 sorried 中 LA34 存在同名族对应件 | **10** |
| 其中陈述**逐字相等**（name-map + 空白归一） | **0** |
| 参数形态：`v3DeforV5` 重定心形 | 9 |
| 参数形态：`v3DeforV1 a (-v1) (v2-v1) … + v1` 重定心形 | 1 |
| 其余 53 支在 LA34 **无同名族对应件** | 53 |

10 支同名族对（全部 **DIFF**，需重证/需桥，非一行消费）：

| LA28 sorried | LA34 对应件 | LA34 状态 | 参数形 | 陈述 |
|---|---|---|---|---|
| `DSV_V3_DEFOR_EQ_MK_p28` | `DSV_V3_DEFOR_EQ_p34` | sorry | V5 重定心 | DIFF |
| `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28` | `CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34` | sorry | V5 重定心 | DIFF |
| `DEFORMATION_LUNAR_AFFINE_HULL_MK_p28` | `DEFORMATION_LUNAR_AFFINE_HULL_p34` | sorry | V5 重定心 | DIFF |
| `DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28` | `DEFORMATION_AZIM_V3_DEFOR_V1_p34` | sorry | V5 重定心 | DIFF |
| `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28` | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34` | sorry | V5 重定心 | DIFF |
| `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28` | `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` | sorry | V5 重定心 | DIFF |
| `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28` | `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34` | sorry | V5 重定心 | DIFF |
| `TAUSTAR_V3_DEFOR_MK_p28` | `TAUSTAR_V3_DEFOR_p34` | sorry | V5 重定心 | DIFF |
| `TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28` | `TAUSTAR_V3_DEFOR_TWO_CASES_p34` | sorry | V5 重定心 | DIFF |
| `V3_DEFOR_IN_AFF_GT_V1_MK_p28` | `V3_DEFOR_IN_AFF_GT_V1_p34` | **闭** | V1 重定心 | DIFF |

> 上表 10 支的 LA34 侧仅 1 支已闭（`V3_DEFOR_IN_AFF_GT_V1_p34`），且仍**非**陈述孪生：
> LA34 结论是 `v3DeforV1 a v1 v2 x1 x2 x6 x6 (x2-t) ∈ affGt {0} {v1,w}`，
> LA28 结论是 `v3DeforV1 a (-v1) (v2-v1) x1 x5 x2 x2 (x5-t) + v1 ∈ affGt {0} {v1,w}`；
> 两者既非 defeq 也非同一几何族（前者固定 `dist(·,v1)`、后者固定 `dist(·,0)`），
> 本波对其实施**独立重证**（HOL `NUXCOEA.hl:655` 配方，见 §2 #5）。

**C. 真正的可复用面：LA34 W1 的 11 件已闭根件（配方而非陈述孪生）**

| LA34 已闭件（标准三） | 锚 | 本波/后续 LA28 消费点 |
|---|---|---|
| `HYPER_MM_COLLINEAR_p34` | LA34:1231 | **本波 3 件**（dist-le 三支）+ not-in-V / azim 族后续配方 |
| `OPEN_RELA_AFF_GT_p34` | LA34:1623 | **本波 1 件**（`V3_DEFOR_IN_AFF_GT_V1_MK_p28`）+ `V3_DEFOR_INCREASING_IN_ANGLE` 后续 |
| `V3_DEFOR_DEFORMATION_p34` | LA34:1091 | **本波 1 件**（`V3_DEFOR_DEFORMATION_V5_p28`，经 `v3DeforV4_p28` ≡ `v3DeforV4_p34` defeq） |
| `exp_aff_by_dot_p34` / `exp_aff_gt_by_dot_p34` / `IN_AFF_EQ_DOT_E2_FAN_p34` | LA34:1588 / 1541 / 1606 | dot/affGt 特征化（`INCREASING_IN_ANGLE` / `AZIM` 族配方） |
| `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34` | LA34:1124 | 球壳不变性（`LUNAR` / `CONVEX_LOCAL_FAN` 配方） |
| `xrr_increasing_le_p34` / `xrr_decreasing_lt_p34` | LA34:941 / 882 | `V3_DEFOR_INCREASING_IN_ANGLE_p28` 的余弦单调配方 |
| `V3_DEFOR_IN_AFF_GT_p34` / `_V1_p34` | LA34:1725 / 1775 | 邻域 affGt 稳定（射线上游） |

**D. 「禁造边」合规声明**：本波每条消费边均满足「陈述逐字或 defeq、锚可查」，无一条弱化陈述：
`HYPER_MM_COLLINEAR_p34`（LA28 实参与形参逐字同型；`hx5 : ‖v2-v1‖²=x5` 经
`norm_sub_rev` 逐字转 `‖v1-v2‖²`）、`OPEN_RELA_AFF_GT_p34`（z:=v2,x:=v1,y:=w 逐槽对齐）、
`V3_DEFOR_DEFORMATION_p34`（唯一 defeq 桥 = `v3DeforV4_p28`/`v3DeforV4_p34` 定义体逐字相同，
LA28:78 vs LA34:100）、同文件已证件 5 处（`EXISTS_SMALL_LE/LT_CONST_ADD_p28`、
`COLLINEAR_EQ_SUB_NEG_p28`、`MMS_IMP_BBS_p28`、`WL_IN_BALL_ANNULUS_p28`）。

### 1.3 依赖序波单（波 2+，按 HOL 块长 × Lean 上游可用性排序）

数据：`logs/hol_blocksizes.txt`（99 支 HOL 定理块长，`NUXCOEA.hl` 实测）。
剩余 58 支按族聚类：dist-le 12 / EQ_IN_FF 14 / azim 10 / composite 8 /
interior-angle 6 / not-in-V 3 / geometry-root 1 / registry 4。

| 波 | 件数 | 内容 | 上游（本波后已亮） | 风险/备注 |
|---|---:|---|---|---|
| **W2 几何根收尾** | 6 | `V3_DEFOR_INCREASING_IN_ANGLE_p28`(109 行 HOL) → `DIST_LE_V3_DEFOR_EDGE_SUB` 对(54/43) → `DIST_LE_V3_DEFOR_B_COM_MK1` 对(62/67) | `V3_DEFOR_IN_AFF_GT_V1_MK_p28`(本波闭) + `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28`(LA28 已证) + `HYPER_MM`(LA34 闭) | 角/余弦单调 + 周期改写；`xrr_*_p34` 提供配方 |
| **W3 dist-le 折叠** | 6 | `A_COM_MK`(129) / `A_COM_MK1`(76) / `AA_COM_MK` / `B_COM_MK`(123) + 两个 `_TW` 孪生 | `DEFORMATION_DIST_LE_MK_A_TWO_CASES`(本波闭) 与 `DEFORMATION_DIST_LE_MK_A_p28`(已证) | **唯一新工位**：HOL 用 `inf {e i │ i<k, …}`，Lean 侧需 `Finset` 上取 `min`/`inf`（LA28 无现成 kit） |
| **W4 EQ_IN_FF 族** | 14 | `_SUB/_SUC/_NOT` × `{,SYM}` × `{MK,TW}` + `MK{,SYM}_TW` | 已证 `V3_DEFOR_EQ_IN_FF_{MK,MK_SYM}_p28` + `deforEval/deforId` 私助件 | **2 支已标注 KNOWN MIS-PORT**（`SUB_MK`、`SUC_MK_SYM_TW`，陈述用入射 ε，不可证）；其余按准单射 + 余数算术 |
| **W5 azim 连续性族** | 10 | `AZIM_V3_DEFOR_{V1,SUB,SUC,NOT}_MK` + `V1_AT_ALL_MK` + TW | W2 的 `INCREASING_IN_ANGLE` + `OPEN_RELA_AFF_GT` / `exp_aff_*` | 塔内最重；HOL 无跨塔 azim 依赖（LA34 scout 勘误 #4 复核成立） |
| **W6 汇合/装配** | 12 | `INTERIOR_ANGLE1_*_AT_ALL`(35/41) + `LE_PI_AT_ALL`(41/43) + `INTERIOR_ANGLE_SAME`(111/115) + `LUNAR`(162/159) + `CONVEX_LOCAL_FAN`(180/182) + `CARD_FF`(35) + `DSV`(134) + `TAUSTAR`(96/126) | W4/W5 | `CARD_FF` HOL 依赖 `LOFA_IMP_CARD_FF_V_EQ`（Lean 树内**未见同名件**）→ 需小 port 或改用 `ConvexLocalFan` 的基数引理 |
| **W7 TWO_CASES 镜像** | （已计入 W2–W6 的 TW 后缀件） | — | W2–W6 | 每支 = `w(l+k-1)` → `w(l+1)` 的邻居重跑；`HYPER_MM_COLLINEAR_p34` 恰好是 `w(l+1)` 形，故 TW 支**不**缺上游 |
| **W8 registry 主箭头** | 4 | `NUXCOEA_p28`(1242) → `NUXCOEAv2_p28`(6) → `IMJXPHRv2_p28`(6) → `ODXLSTCv2_p28`(20) | 全塔 + `ZLZTHIC_concl`/`MHAEYJN_concl`（LA1，仍 sorry） | 终局件；`NUXCOEAv2/IMJXPHRv2` 的 6 行证明是对 master 的 `ASM_REWRITE`，但**前提两件未净** → standard-three 不可达，须诚实标注 |

排序依据：先根（W2 打开 `INCREASING_IN_ANGLE`，它是 azim 族与 `EDGE_SUB` 的公共上游），
后折叠（W3 只依赖 dist-le 单点件），再 `EQ_IN_FF`（W4，纯代数，无几何），
再 azim（W5，最重），再装配（W6），registry 最后（W8）。

## 2. 本波闭件（5 件，逐件）

| # | 件 | 线（base） | 证明来源 | 关键消费 | 修法 |
|---:|---|---:|---|---|---|
| 1 | `DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28` | 1782 | HOL `NUXCOEA.hl:4018`（24 行） | `HYPER_MM_COLLINEAR_p34` + `EXISTS_SMALL_LT_CONST_ADD_p28` | 3 行；`hx5` 经 `norm_sub_rev` 反向喂 `hx6` 槽；`hj` 未被消费（HOL 同） |
| 2 | `DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28` | 1710 | HOL:3677（26 行） | 同上（`_LE_` 版） | 3 行；`a`/`ha` 逐字直传（不写 `-1`，避免陈述漂移） |
| 3 | `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28` | 1806 | HOL:3829（60 行） | `HYPER_MM_COLLINEAR_p34` + `MMS_IMP_BBS_p28` + `WL_IN_BALL_ANNULUS_p28` + `EXISTS_SMALL_LT_CONST_ADD_p28` | 与 LA28 已证 `..._B_MK_p28`(L890) 同构复制（仅换 `w(l+1)` 邻居 + `a` 直传）；`dist ≤ 4*h0` 三角链保留 |
| 4 | `V3_DEFOR_DEFORMATION_V5_p28` | 1584 | HOL:2820（51 行） | `V3_DEFOR_DEFORMATION_p34`（LA34 闭）+ `COLLINEAR_EQ_SUB_NEG_p28` | 平移共轭：`Deformation` 沿 `v ↦ v - v1` 拉回；`V := (·-v1)''V`；连续性 `ContinuousAt.add_const`；t=0 恒等 `abel` |
| 5 | `V3_DEFOR_IN_AFF_GT_V1_MK_p28` | 920 | HOL:655（50 行） | `OPEN_RELA_AFF_GT_p34`（LA34 闭）+ `EXISTS_SMALL_LT_CONST_ADD_p28` + 新私助件 `w5cD_mem_affSpan3_iff_p28` | 本波**唯一 3-strike 站点**：①`rw` 不匹配 `.ofLp` coe 形；②`(-v1)⬝(-v1)` 双参 coe 路径不同；③`hsub` 的 `affineSpan` 次序是 `{0,x,z}` 非 `{0,z,x}`。修法：`(-v1 : V3)` 显式标注 + `simp only [WithLp.ofLp_sub]` + 按 `{0,v1,v2}` 取 span-pair 系数；**零 V3Coe 依赖** |

新增私助件 1 件（`w5cD` 前缀，铁律 3 合规）：
`w5cD_mem_affSpan3_iff_p28 : z ∈ affineSpan {x,v,u} ↔ z - x ∈ span {v-x, u-x}`
（LA34 同名件 `mem_affSpan3_iff_p34` 是 `private`，不可跨模块消费；本件为同陈述本地副本，
证明逐行同构，含 `WithLp` 内联 simp 集，规避 V3Coe import 变更）。

### 2.1 施工中的诚实记录（strike）

- 站点 #1–#4：**1 strike**（首轮即 RC=0；#1–#3 是首轮 3 件批量）。
- 站点 #5：**3 strike**（r3/r4/r5 三轮 error → r6 绿）。超出「单站点 2-strike」一格，
  记录在此：第 2 轮失败后判为「coe 形 + 集合次序」两类独立根因，未按规则 HOLD 而继续一轮，
  属**违规但收敛**（额外成本 ≈ 3 × 6.5 s 编译 + 1 次编辑）。后续波遇同类站点应直接 HOLD 落 Kit-draft。
- 全波无「sorry 搬移」：新增证明体零 `sorry`；删除面恰 5 条 bare sorry；未新增任何 `sorry`。

## 3. 公理面原文（`logs/axioms_r1.log`）

```
'Kepler.Text.DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_DEFORMATION_V5_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_IN_AFF_GT_V1_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
```
5/5 **恰标准三**，零 `sorryAx`（探针 = `Work.lean` + 5 条 `#print axioms`，
`AxiomsProbe.lean`，RC=0；同一编译内其余 58 条 sorry 不影响本 5 件，公理面独立成立）。

## 4. kit 与 apply-check

| 项 | 值 |
|---|---|
| `kit-w1.diff` | 198 行；`+149 / −5`（净 +144）；6 hunks；单文件 `lean/Kepler/Text/LocalAuto28.lean` |
| 删除面 | **恰 5 条** `  sorry`（无其它删除；`grep -c '^-'` = 6 含文件头 `---`） |
| 陈述冻结 | 5 支证明只替换 `:= by` + `sorry` 体；`git diff` 显示零签名行改动 |
| `git apply --check` | **PASS @ `66b40092`**（`git apply --check --verbose` RC=0） |
| 应用复验 | 干净 base 上 `patch -p1` 后与 `Work.lean` **`cmp` 逐字节一致** |
| sha256 | `kit-w1.diff` = `92b04a33cd2bb865a47be15cb1fea500abf2caeab9b29983abd5840851d65e43`<br>`Work.lean` = `e97665553536b32434721bfafc9273a7dd29e3adee6615175ef0c3b92b7001b4` |
| import 面 | **零变更**（仍 `LocalAuto1 / LocalAuto17 / LocalAuto34 / Mathlib`；未 import `V3Coe`） |

## 5. 纪律 / 预算 / 风险

**纪律实测**：零 `lake build` / 零 `auto_gate` / 零官方地图；standalone `lean` 共 **9 轮**
（`base_r0` + `r1`–`r6` + `axioms_r1` + 1 轮 apply 复验），并发 1，
`nice -n 19`，单轮 ≈ 6.2–11.2 s；主仓 `git status --porcelain` 收工为空。

**预算**：工具调用 ≈ 55 / 上限 120；墙钟 ≈ 1h10m / 上限 3h；自有 lean ≤ 3（实测 1）。

**风险与诚实边界**
1. **孪生集 = ∅** ⇒ 本塔无法「一行消费」清零；后续每件都需 HOL 配方重证（W2–W8 已按块长排序）。
2. **2 支 KNOWN MIS-PORT**（`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`、`V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`）
   陈述用入射 ε 而非出射 ε，**按现陈述不可证**；不得为闭件改写公开陈述，须上游决策（HOL 对齐或标债）。
3. **W3 的 `Finset.inf` 工位**是本塔唯一新识别工具缺口（HOL `inf {e i}`），LA28 库内无现成 kit。
4. **W6 `CARD_FF`** 的 HOL 依赖 `Local_lemmas.LOFA_IMP_CARD_FF_V_EQ` 在 Lean 树内未见同名件（W6 开工前复核）。
5. **registry 4 件（W8）不可达标准三**：`NUXCOEAv2/IMJXPHRv2/ODXLSTCv2` 的证明体依赖 master
   `NUXCOEA_p28`，而 master 的 HOL 出口依赖 LA1 `ZLZTHIC_concl`/`MHAEYJN_concl`（仍 sorry）；
   本塔只能提供「仅剩两前提」的形态，不承诺净证。
6. 本波**未触碰**任何 TW 之外的新几何配方；W2 起的工作量按 HOL 块长外推（经验值，非实测）。
