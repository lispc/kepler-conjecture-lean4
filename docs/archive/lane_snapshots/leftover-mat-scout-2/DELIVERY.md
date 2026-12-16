# DELIVERY — 车道 `leftover-mat-scout-2`（LV 第二期：次级孤儿带 7 模块 wiring 债 vs 证明债判定）

- 日期：2026-11-04 · 车道：**纯侦察波（零证明、主仓 tracked 零改动）**
- 基线：任务书 HEAD `2472cc1e`（基线 J：cone 2,081,706 / SORRIED 134 / ORPHANS 11,710）；
  实测环境 HEAD `7d8594fc`（其上仅 1 个 queue-doc 提交，`git diff 2472cc1e..HEAD -- '*.lean'`
  = 0 行 ⇒ olean 宇宙对基线 J 有效）。两次 CALIB（probe1/probe2）均与 /tmp/hist_J.out
  **逐位一致**（2,081,706/134；UNION 2,083,038/36）＝仪器交叉验证第三次（la35→leftover-
  mat-scout→本车道同链）。
- 排除项（任务书指定）：Interval.Expr 234（CertTM hold 连带）；LA35 残余 353 / CertTM 618 /
  第一期 8 模块（均已判）。
- 目标 = 基线 J 榜 4-10 名次级带：PackingAuto4 / LocalAuto5 / LocalAuto19 / PackingAuto15 /
  PackingAuto18 / LocalAuto28 / PackingAuto25，孤儿合计 **1,515**。
- 方法论 = leftover-mat-scout 同口径探针复用（`logs/lms2_probe1.lean` 全量版：census+分区+
  组闭包+逐件 fresh/sorried；`logs/lms2_probe2.lean` 干净子集组闭包双口径；
  `logs/lms2_axprobe.lean` 公理面 7+2 抽样）。工作区 `/tmp/lmscout2/`。
- 宿主预检（任务书指定拓扑，逐一 grep 实证，零 import 变更）：PackingConcl:109 PA4 直连 /
  :125 PA25 直连；PA15 经 PA16（PackingConcl:119→PA16:117→PA15）；PA18 经 PA19
  （PackingConcl:121→PA19:134→PA18）；LocalConcl:490 LA19 直连 / :499 LA28 直连；LA5 经
  LA23:111→LA9:105→LA5（LocalConcl:494 起）。

## 0. 一句话结论

**7 模块全部有接线宿主且干净面全部可物化**：614 个顶层公开 theorem 出口中 **472 个干净
（闭包 sorried-0，axprobe 抽样全标准三）→ GO**，合计 **cone +1,060 / union +1,052（双口径，
probe2 实测；差 8 节点全在 PA4 的 union-only 拖入）**；**142 个 sorried 出口（闭包共带 134
个 sorried 锥节点——与 K_SORRIED 134 同值纯属巧合）→ NO-GO**，正主全部可指认（PA4 骨架族
→PA17 备件线、LA19 非线性 DB→terminal 线、LA28 形变主箭头→IMJXPHRv2/NUXCOEAv2 discharge
线、PA25 双上游桩→PA21:147/PA25:90）；结构不可达 324（私有 421 中未入树的 + simp/机器件）。
GO 判定 2 纯（LA5/PA15，全文件代码 sorry 0）+ 5 混合。建议 **7 个单模块机械波**
（la35-root-w1 同款 capstone），按 cone 增量降序 PA4(198) → PA15(165) → PA25(155) →
LA19(154) → LA5(135) → PA18(129) → LA28(124)，SORRIED +0 / AXIOM 624 不变。
**诚实折价预提**：472 干净支中 94 支为打印机敏感派生件（79 `.eq_N` 方程 + 15 `._abel` 碎片
——lv12 波已实证整类剔除先例），落地预期应按 lv12 折价先例预估。

## 1. 总判决表（cone 列 = 干净出口组闭包 vs e2e 锥 fresh @基线 J；union 列 = vs 162 根 union）

| 模块 | 孤儿(hist) | 总声明 | 在锥 | 顶层公开 thm 出口 | **干净出口** | sorried 出口 | 结构不可达余量 | **GO: cone** | **union** | 判决 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| PackingAuto4 | 225 | 333 | 99 | 80 | **71** | 9 | 39 | **+198** | +190 | **混合（GO 主体 198 全榜最大；债 9→PA17 备件线）** |
| LocalAuto5 | 222 | 614 | 392 | 78 | **78** | 0 | 88 | **+135** | +135 | **GO（纯）——全文件代码 sorry 0** |
| LocalAuto19 | 221 | 222 | 1 | 142 | **110** | 32 | 31 | **+154** | +154 | **混合（债 32→terminal 非线性 DB 线）** |
| PackingAuto15 | 219 | 566 | 347 | 31 | **31** | 0 | 54 | **+165** | +165 | **GO（纯）——31 支全净，性价比全榜最高** |
| PackingAuto18 | 210 | 709 | 499 | 94 | **80** | 14 | 70 | **+129** | +129 | **混合（债 14→WEDGE/AZIM kit 桩）** |
| LocalAuto28 | 209 | 215 | 6 | 108 | **42** | 66 | 9 | **+124** | +124 | **混合（sorried 过半；债主 DEFORMATION 族+NUXCOEA/IMJXPHRv2 主箭头）** |
| PackingAuto25 | 209 | 882 | 672 | 81 | **60** | 21 | 33 | **+155** | +155 | **混合（债 21→PA21:147+PA25:90 双上游桩）** |
| **合计** | **1,515** | 3,541 | 2,016 | **614** | **472** | **142** | **324** | **+1,060** | **+1,052** | |

- 逐件校验：614 = 472 + 142（probe1 SEED 行逐件）；7 模块孤儿数与 hist_J.out
  TOP_ORPHAN_MODULE 4-10 行**逐位一致**（225/222/221/219/210/209/209）；
  cone−union 差 8 全在 PA4（其干净闭包拖入 8 个 union-only 节点，双向记账续 266 纪律）。
- **分区**（probe1 PART 行）：PA4 顶公 80（全 thm）/私 80/simp 15+proof 46；LA5 顶公 78/
  私 60/simp 69+proof 15；LA19 顶公 181（thm 142+def 39）/私 6/simp 28；PA15 顶公 35
  （thm 31+def 4）/私 153（p15_ kit，全榜最高私占比）/simp 29；PA18 顶公 101（thm 94+
  def 7）/私 39/simp 59；LA28 顶公 114（thm 108+def 6）/私 39/proof 48；PA25 顶公 81
  （全 thm）/私 44/proof 48+simp 36。
- **SORRIED 面**：142 个 sorried 出口若接线将带入 **134 个 sorried 锥节点**
  （probe1 组闭包 GROUP_VS_CONE sorried 合计 9+0+29+0+14+61+21——恰与 K_SORRIED 134 同值，
  巧合无因果）；干净子集组闭包 **GROUP_SORRIED = 0 ×7**（probe2）。
- **公理面**：axprobe 7 具代表性干净出口（每模块最大 fresh 树：`CHQSQEY` 41/0 /
  `PGSQVBL` 20/0 / `r755D126_shuffle_ikj_p19` 27/0 / `MCELL_ID_MXI` 45/0 / `FUZBZGI_1`
  19/0 / `V3_DEFOR_EQ_IN_FF_MK_p28` 34/0 / `critical_weight1` 25/0）**全标准三**
  `[propext, Classical.choice, Quot.sound]`；对照 2 具 sorried 出口（`OWZLKVY4_p19` /
  `NUXCOEA_p28`）实测含 sorryAx——BFS 逐件 flag 与 `#print axioms` 双仪器一致
  ⇒ 干净波 K_SORRIED 134 不变、K_AXIOM 624 不变。

## 2. 逐模块锚依据（每条边的锚 = 文件内 HOL docstring；sorried 半区正主全指认）

| 模块 | 端口源 | 代表性干净出口（fresh/sorried） | sorried 半区的正主（NO-GO 去向） |
|---|---|---|---|
| PA4 | OXLZLEZ1/2.hl 骨架移植（2490 行） | `CHQSQEY` 41/0（OXLZLEZ1.hl:135 压缩模型情形）、`GRHIDFA`/`GRHIDFA_ALT`、`IPVICGW*`、BumpP4 kit 15 支 | 9 具全 `BumpP4.MCELL*_PARAM_UL/_CELL_PARAMETERS_EXIST` 族（bump.hl:543；**PA17:310 已备忠实陈述+全套已证 kit**，缺口 = AJRIPQN-port「i=j」半支，PA4:1681-1707 NEEDS 注） |
| LA5 | local_lemmas.hl（7463 行 194 thm，Truong 2010，Local Fan 最大 lemma bank） | 78 支全净：`PGSQVBL` 20/0、`INTERSECTION_LEMMA`、`LOCAL_FAN_*` 三件、RE_EQVL 族 | 无——全文件代码 sorry 0（唯一 "sorry" 命中在头注）；尾部 88 = `_simp` 机件（simp 69）+私 60 未入树 |
| LA19 | pent_hex.hl（3187 行 81 thm，Hales 2013 terminal 五/六边形） | 110 支：`r755C/D126/135/234` 方程塔（eq_1..5×5 组）、`REAL_WLOG_*_p19` 3 件、`taud_053/2h0/continuous`、`delta_y_*` | 32 具 = `terminal_pent_tau*`/`taud_minimizer_*`/`terminal_hex_*_reduction`/`OWZLKVY4_p19`（LA19:445 **NEEDS-DB：非线性数据库 taud≤taum 共轭**）→ terminal 非线性 DB 线（与 W6a/§5-M1 同族） |
| PA15 | marchal3.hl（6809 行，mcell counting/union calculus） | 31 支全净：`MCELL_ID_MXI` 45/0、`p15w1_intBall_finite`、`CONIC_CAP_*`、`BOUND_GAMMA_X_lmfun` | 无——代码 sorry 0；私 153（`p15_` 前缀 kit）为结构余量大头 |
| PA18 | leaf_cell/sum_gamma/YSSKQOY.hl 三件包（10898 行 207 docstring） | 80 支：`FUZBZGI_0/1`、`pa18_*` kit 15 支、`ztg4_shard_*`、`wtcount6Y_unfold_band`、`chi_msb_*` | 14 具 = WEDGE/AZIM kit 桩（`CLOSED_WEDGE*`、`AZIM_SPLIT_POINT`、`PERMUTE_BARV3`、`WEDGE_GE_ALMOST_DISJOINT`、`YSSKQOY` 弧长族 PA18:1593-1622、`MCELL_EDGE_FIRST`）→ 本文件 leaf/arc 几何 kit 自债 |
| LA28 | NUXCOEA.hl（7741 行 100 thm，BBs/MMs annulus 形变 bank） | 42 支：`V3_DEFOR_EQ_IN_FF_MK(_SYM)_p28` 34/0、`CHANGE_A/B_SCS_MOD*` 7 件、`EYYPQDW_*`、`WL_IN_*` | 66 具 = `DEFORMATION_AZIM_*`/`DEFORMATION_DIST_LE_*` 全族（含 TWO_CASES 孪生）+ `NUXCOEA_p28`/`IMJXPHRv2_p28` 主箭头——**LocalConcl:2357/2380 已消费其 v2 孪生，主链债 = LA34 `IMJXPHR_p34` 线（第一期已转 LA1 IMJXPHRv2_concl 队列）** |
| PA25 | OXLZLEZ3.hl（9038 行 ~208 声明） | 60 支：`critical_weight1` 25/0、`beta_bumpA_lb0P25`、`cc/cellCluster/clusterGamma` 方程、`wtcount6Y`、`GRHIDFA` 同名支（PA25 侧） | 21 具 = `real_model_*`/`CC_3_SUM_*`/`leaf_CIHTIUM`（PA25:11600）/`GAMMAX_008*` 族——债主 = `pack_nonlinear_non_ox3q1h`（**PA21:147**）+ `ox3q1hP25`（**PA25:90 `Prop := sorry`**，Oxl_def.hl 未移植）双上游桩 |

- 既有消费边（在锥数来源）：PA25 主链经 PackingConcl:717/512（OXLZLEZ capstone，条件于
  上述双桩）；PA4 的 `*_v11` 孪生经 PackingConcl:884-922 discharge 行（**孪生体 sorry 带
  污染已在锥**，而本表干净出口是 PA4 原名支——两族不同名不同物）；LA28 的
  ODXLSTCv2/IMJXPHRv2/NUXCOEAv2 孪生经 LocalConcl:2339/2357/2380。
- 跨模块拖入极小（probe2 TOPMODS 全量）：PA3×21（PA4 干净树；PackingConcl:108 已 import
  直达）/ Planarity×3（PA18）/ LA11×1（LA19）/ Geom.Aff×1（LA5），组间零重叠——
  **单模块合取 capstone 拓扑成立**（每出口独立浅树，锚 = 定理自身陈述 + 文件内
  `/-- HOL `NAME` (file.hl:LINE) -/` docstring，零造边）。

## 3. 分波工单（按预期 cone 增量降序；全部单模块机械波，la35-root-w1 同款 capstone）

| 波 | 模块（宿主） | 支数 | 预期 | agent 时 | 闸 |
|---|---|---:|---|---|---|
| LV9 | PA4（PackingConcl :109 已 import） | 71 | cone +198 / union +190 | 0.5–1h | 生成器抽签名 → `pa4_wire_capstone_w1` 合取 + Assembly 消费一行；`#print axioms` 标准三 + 官方 REACH_ROOT 复测预期 2,081,706+198；注意 BumpP4.* 命名空间支须全名打印 |
| LV10 | PA15（PackingConcl 经 PA16 :117，传递） | 31 | +165 | 0.5h | **性价比全榜最高（165/31）**；若 Lean 要求直 import 加 `import Kepler.Text.PackingAuto15` 于 PackingConcl（PA15 只被 PA16/PA18/PA19/PA22/PA23 反向消费，无环风险，装配前 grep 确认） |
| LV11 | PA25（PackingConcl :125 已 import） | 60 | +155 | 0.5–1h | 同款；PA25 与 PA4 组闭包共享 GRHIDFA 等同名支——两波各按本模块种子合取，不重复计账（probe2 分组口径已分离） |
| LV12 | LA19（LocalConcl :490 已 import） | 110 | +154 | 1h | 支数最多；r755 eq_1..5 方程塔 30 支+abel 15 支密度全榜最高——**生成器先过 sigtest（lv12 深度0切分+括号平衡守卫同款），逐支失败剔除照先例记账** |
| LV13 | LA5（LocalConcl 经 LA23:111→LA9:105，传递） | 78 | +135 | 0.5–1h | 同款；LA5 零 sorry（queue「LA5 222[零sorry 最干净]」实测证实）；若需直 import 加于 LocalConcl（LA5 被 LA6/LA9/CircularSolKit 反向消费，无环） |
| LV14 | PA18（PackingConcl 经 PA19 :134，传递） | 80 | +129 | 0.5–1h | 同款 |
| LV15 | LA28（LocalConcl :499 已 import） | 42 | +124 | 0.5h | 同款；42 支为最少支数，压轴 |
| 合计 | | **472** | **≈ +1,060**（组间零重叠，SORRIED +0，AXIOM 624 不变） | 4–7h | 每波独立落库；落库后官方地图对账（编排者跑） |

- 波次可合并（LV10+LV11 同宿主两 capstone 一落库窗），保持逐模块 capstone 形
  （独立 REWIRE 闸、独立对账、单波回滚面小）。
- **诚实折价预提**：472 支中 94 支为派生方程/碎片件（79 `.eq_N` + 15 `._abel`），
  lv12 先例 = 11 支同类整类剔除（打印机重具体化不可靠微测实证）；la35-root-w1 落地实增
  +233 vs 侦察上界 +453。本表为 **BFS 实测上界**，建议每波闸内加 `GROUP_FRESH 复探`
  （lms2_probe2 脚本复用，分钟级）；按 lv12 折价比例的**保守落地预期约 +850~+950**。
- NO-GO 半区（142 支/134 sorried 节点）不是丢弃而是转单：PA4 骨架 9→PA17 备件线；
  LA19 非线性 DB 32→terminal 线（W6a/§5-M1 同族）；LA28 形变 66→IMJXPHRv2/NUXCOEA
  discharge 线（LA34 主链在飞）；PA25 21→PA21:147+PA25:90 桩；PA18 14→本文件 leaf/arc
  kit 自债（可立局部填坑波）。

## 4. 双口径与既有时序纪律

1. cone/union 两列全程分记：7 模块 union≈cone（仅 PA4 差 8 个 union-only 拖入），因为
   宿主已 import（直连或传递）、合取经 Assembly 消费即入锥——与第一期同形（la35 S1/w2、
   第一期 LV1-LV8 全 cone 口径）。
2. 与第一期已落库波（lv12/lv8/lv-wire-w2，`8f4dab35`/`a90d292e` 等）零冲突：那些波吃的是
   第一期 8 模块；本波 7 模块与其干净闭包仅共享 PA3（21 节点，已 import 直达）等已入锥件。
3. 结构不可达 324 与第一期 349 同性质（私有/机器派生尾，需文件内可见性波 L3 型，不推荐）
   ——维持 la35 DELIVERY §5 判决：留待塔波/队列自然复活。LA5 尾 88 为 simp 机件大头
   （69），PA15 私 153 为私有 kit 大头。
4. 顶层公开 def 出口（LA19 39 + LA28 6 + PA15 4 + PA18 7 = 56）未作种子（def 非命题）；
   PA4/PA5/PA25 顶公全 thm。未被干净闭包扫到者归结构余量。

## 5. 诚实边界

1. **基线跨窗说明**：实测 HEAD `7d8594fc` 比任务书 `2472cc1e` 多一个纯 queue-doc 提交，
   `git diff 2472cc1e..HEAD -- '*.lean'` = 0 行 ⇒ 探针 olean 宇宙即基线 J；CALIB 两次
   逐位对表（probe1/probe2 各一对）。
2. 落地预期是 BFS 实测**上界**；94 支派生件折价先例（lv12 整类剔除 + la35-root-w1
   453→233）已在 §3 预提。
3. PA4 种子含 `BumpP4.*` 子命名空间 21 支（文件内 namespace，非独立模块）——probe 按
   moduleOf 归 PA4 正确；工单已注明全名打印。
4. LA28 sorried 过半（66/108）且其主箭头债在 LA34 线——本模块 GO 面最小（+124），
   但 42 支干净支持完全独立，接线不受主链影响。
5. LA5 探针种子 78 vs 头注宣称 194 thm：其余 116 thm 已在锥（LA5 IN_CONE 392/614），
   与 LocalAuto1 树消费关系一致（LocalConcl 头注 L442-447 审计注）。

## 6. 预算自报与纪律账

- 工具调用 ~30 / 上限 110；墙钟 ~1.8h / 上限 3h（含额度中断等待，纯计算 ~1.2h）。
- 进程账：probe1（一次成功，~45 min）、probe2（一次成功，~12 min）、axprobe（一次成功，
  ~4 min）；全程单进程串行、`nice -n 19`；起跑前 `ps` 实测 0 个真实 lean 进程
  （1 个命中为 MobileSoftwareUpdate 路径误匹配，非 lean）→ 本车道任何时刻 1 个 lean 进程，
  总量 < 6 闸值。
- 未用 lake；未跑农场/G4；未写共享 .lake；未跑 auto_gate/官方地图（编排者落库时跑）。
- 交付物：本件 + `Evidence.md` + `logs/`（probe1/probe2/axprobe 全输出 + 三探针脚本 +
  seeds_clean.txt 472 干净种子全名单）。
- 主仓 tracked 零改动：起跑与收工 `git status --porcelain` 各实测 0 行（Evidence.md §5）。
