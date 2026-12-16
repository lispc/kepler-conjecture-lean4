# DELIVERY — 车道 `leftover-mat-scout`（孤儿榜剩余 8 模块物化侦察，§2-13..16 同程序续波）

- 日期：2026-11-04 · 车道：**纯侦察波（零证明、主仓 tracked 零改动）**
- 基线：起测 HEAD `80189c99`（基线 H：K_REACH 2,079,940 / SORRIED 135 / ORPHANS 13,129）；
  **测量窗内编排者落库 grutoti1-d-w1（`e561b60e` + 对账 `1e139a28`，基线 I：K_REACH
  2,080,274 / SORRIED 134 / ORPHANS 13,130）**——probe1/axprobe 在 H、probe2 在 I 完成，
  两次 CALIB 均与官方逐位一致（probe1 H 三对逐位；probe2 I 两对逐位 = 仪器交叉验证第二次，
  同 la35 车道先例）。
- 排除项（任务书指定）：LA35 残余 353（已定性 268 私有 + 29 派生 + 56 结构性）、CertTM 618（用户裁决挂起）。
- 目标 = 今日榜 top-8：PackingAuto21 / LocalAuto38 / LocalAuto13 / LocalAuto9 / LocalAuto34 /
  LocalAuto36 / LocalAuto22 / LocalAuto18，孤儿合计 **2,084**。
- 方法论 = la35_scout2 同口径探针复用（`logs/leftover_probe1.lean` 全量版：census + 分区 +
  组闭包 + 逐件 fresh/sorried；`logs/leftover_probe2.lean` 干净子集组闭包双口径；
  `logs/leftover_axprobe.lean` 公理面抽样 8+2 对照）。
- 工作区 `/tmp/leftover-scout/`；主仓 `git status --porcelain` 收工净（自报见 §6）。

## 0. 一句话结论

**8 模块全部「可物化」且全部已有接线宿主**（PackingConcl 已 import PA21 :122；LocalConcl 已
import LA13/18/22/34/36/38 :484-509、LA9 经 LA23 :494 传递可达——零 import 变更）。
分水岭不在 wiring 而在**证明债**：889 个顶层公开 theorem 出口中 **630 个干净（闭包 sorried-0，
axprobe 抽样全标准三）→ GO**，合计 **cone +1,438 / union +1,437（双口径，probe2 实测）**；
**259 个 sorried 出口（闭包共带 255 个 sorried 节点）→ NO-GO**，全部指给既有队列（§2-1 GIANT、
§2-11/§2-12 LA20-27、§5-M1 terminal11/mnt11、W6a/W6b）；结构性不可达 349（私有 190 + 派生
simp/机器件 159，含 LA34 的 4 具 `*_concl` 陈述 def）。建议 **8 个单模块机械波**，生成器抽签名 +
Concl 侧 capstone（la35-root-w1 `a8e35ccf` 同款），按增量降序 LA36(240) → LA38(212) → LA13(209)
→ LA9(180) → LA18(168) → LA34(156) → LA22(137) → PA21(136)，SORRIED +0 / AXIOM 624 不变。

## 1. 总判决表（cone 列 = 干净出口组闭包 vs e2e 锥 fresh @基线 I；union 列 = vs 162 根 union）

| 模块 | 孤儿(hist) | 总声明 | 在锥 | 顶层公开 thm 出口 | **干净出口** | sorried 出口 | 结构不可达余量 | **GO: cone** | **union** | 判决 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| PackingAuto21 | 294 | 907 | 613 | 110 | **110** | 0 | 163（私 103+simp 60） | **+136** | +136 | **GO（纯）** |
| LocalAuto38 | 291 | 291 | 0 | 110 | **74** | 36 | 28 | **+212** | +212 | **混合（GO 主体+债 36→mnt11/terminal11）** |
| LocalAuto13 | 290 | 290 | 0 | 108 | **68** | 40 | 21（全机器件） | **+209** | +209 | **混合（债 40→LA1 registry/Local Fan 线）** |
| LocalAuto9 | 264 | 366 | 102 | 79 | **70** | 9 | 75（私 28+simp 47） | **+180** | +180 | **GO 主体（债 9→§2-1 GIANT 在飞）** |
| LocalAuto34 | 255 | 255 | 0 | 123 | **53** | 70 | 11（含 4 `*_concl` def） | **+156** | +156 | **混合（sorried 过半，债主 IMJXPHRv2_concl 线）** |
| LocalAuto36 | 248 | 283 | 35 | 149 | **138** | 11 | **1** | **+240** | +240 | **GO（最干净最大额）** |
| LocalAuto22 | 245 | 331 | 86 | 163 | **88** | 75 | 29 | **+137** | +136 | **混合（债主 §2-11/§2-12）** |
| LocalAuto18 | 237 | 238 | 1 | 47 | **29** | 18 | 21（私 20） | **+168** | +168 | **GO 主体（私有占比最高 152/237）** |
| **合计** | **2,084** | 2,921 | 837 | **889** | **630** | **259** | **349** | **+1,438** | **+1,437** | |

- 逐件校验：889 = 630 + 259（probe1 SEED 行逐件）；8 模块孤儿数与 hist_H.out 逐位一致；
  cone−union 差仅 LA22 一件（union-only 节点一件被吃，双向口径记账续 266 纪律）。
- **SORRIED 面**：若把 259 个 sorried 出口也接线，将带入 **255 个 sorried 锥节点**
  （probe1 组闭包 GROUP_SORRIED 合计 0+47+40+8+60+11+76+13）——这就是各模块 NO-GO 半区的
  定量形态；干净子集组闭包 **GROUP_SORRIED = 0 ×8**（probe2）。
- **公理面**：axprobe 8 具代表性干净出口（每模块最大闭包者：`MCELL2_PARAM_D_UL` /
  `vv_quad_split_short` / `DUALNEG_PEROPP_BB_p13` / `exist_tri_stable_p9` /
  `V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_p34` / `SCS_4_sqrt8_IS_TRI_STABLE` / `SYNQIWN_p22` /
  `SCS_5I1_SLICE_02_p18`）**全标准三** `[propext, Classical.choice, Quot.sound]`；对照 2 具
  sorried 出口（`CNICGSF1_p18` / `OWZLKVY0`）实测含 sorryAx——BFS 逐件 flag 与
  `#print axioms` 两仪器一致。⇒ 干净波 K_SORRIED 134 不变、K_AXIOM 624 不变。

## 2. 逐模块锚依据与拓扑（每条边的锚 = 文件内 HOL docstring 行号，抽样验证全绿）

| 模块 | 端口源 | HOL 锚密度 | 代表性干净出口（fresh/sorried） | sorried 半区的正主（NO-GO 去向） |
|---|---|---|---|---|
| PA21 | TSKAJXY2/3.hl（731+2288 行，Vu Khac Ky / Hales 2012） | 154 | `MCELL2_PARAM_D_UL` 6/0、`mi_y_bounds` 6/0、`DIST_LAW_OF_COS_ALT` 5/0（kit 型小件，110 支全 sorried-0） | 无——PA21 全文件代码 sorry 0（3 处命中皆注释）；TSKAJXY 主链已在锥（PackingConcl:730 `exact TSKAJXY …`），孤儿 = 未消费侧 kit |
| LA38 | terminal.hl（4133 行 107 项，TERMINAL case bank） | 112 | `vv_quad_split_short` 58/0、`vv_quad_split012/123` 56/0（fan/azim bank 全证） | 36 具 = `OWZLKVY0..4`（LA38:3037 起，HOL terminal.hl:2239）等 terminal 不等式桩 → **§5-M1 terminal11/mnt11**（20 证书待粘 + 89 farm）+ nli farm y1..y6 |
| LA13 | YXIONXL2.hl（3528 行 105 thm，Local Fan 附录续） | 121 | `DUALNEG_PEROPP_BB_p13` 33/0、`OPP_IMAGE_E_EQ_NEG_p13` 32/0 | 40 具 = scs/hypermap/azim giants（DISCHARGES 惯例，LA13:19）→ LA1 registry `YXIONXL2_concl` 线 + bola1/w1asm/w0prep Local Fan 队列 |
| LA9 | HDPLYGY/NKEZBFC/PCRTTID.hl（4729 行，Local Fan 三件套 skeleton pass） | 112 | `exist_tri_stable_p9` 46/0、`EAR_TRI_STABLE_SYSTEM_p9` 44/0、`exist_stable_system_p9` 41/0（tri/stable record 塔全证） | 9 具 = 三章 capstone（`HDPLYGY_p9` 11/1、`NKEZBFC_PREP_p9` 8/1、`PCRTTID_p9` 13/1）→ **§2-1 GIANT W2（在飞）** + EJRCFJD_ALT2 |
| LA34 | IMJXPHR.hl（11028 行 117 thm，v3_defor_v4 形变/azim 连续性 bank） | 129 | `V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1(_TWO_CASES)_p34` 63/0、61/0（TWO_CASES 孪生塔） | 70 具 = `IMJXPHR_p34`（LA34:3588，**sorried**）主箭头 + ZLZTHIC/MHAEYJN 塔 → LA1 `IMJXPHRv2_concl` discharge 线；4 具公开 `*_concl` def（MHAEYJNv1/ZLZTHICv1/V3_DEFOR_CONVEX_LOCAL_FAN×2）= 同族陈述债，非接线物 |
| LA36 | XWITCCN.hl（8020 行 77 thm，8 系统 case machine） | 139 | `SCS_4_sqrt8_IS_TRI_STABLE` 44/0、`SCS_5_pro_cs_IS_TRI_STABLE` 43/0、`SCS_5_sqrt8_IS_TRI_STABLE` 35/0 | 11 具 = `XWITCCN_CASE_3..6/_4_3/_4_sqrt8/_5_sqrt8/_5_pro_cs` + `XWITCCN_TYPE`（全 sorried 桩，LA36:2632 起）→ **§2-12 波 2（XWITCCN×4 + EAPGLE）** |
| LA22 | OCBICBY.hl（4788 行 150 thm，s_init_list/slice case bank） | 157 | `SYNQIWN_p22` 24/0（SF-63..74 修复后真证）、`scs_diag_2_p22` 10/0 | 75 具 = `OCBICBY_p22`（LA22:2674，mnt11 门）、`EAR_SOL_NN/RRCWNS_WEAK/empty_5T1/empty_6T1`、taum 二阶导试组 → **§2-11 W1 银行 + §2-12 波 3**（is_scs 3T1/3T5/3M1_p22 已在 union（非孤儿），其锥通路 = §2-12 的活） |
| LA18 | WJSCPRO/IUNBUIG/AURSIPD/CNICGSF.hl（7862 行 45 thm，四件包 skeleton-first） | 63 | `SCS_5I1_SLICE_02_p18` 46/0、`SCS_5I2/5M1_SLICE_02_p18` 37/0、`WJSCPRO_p18` 19/0 | 18 具 = `CNICGSF1-5_p18`（**本件已证但证明引 sorried 兄弟**，46/1 型 → w0prep 双环锁）+ `IUNBUIG/AURSIPD/CLOSED_SY` giants → **WSEWPCH W6a/W6b** |

- w0prep-w1 勘误补注：其「sorried 的 LA18 `SCS_5*_SLICE_*` 巨件」不含 `_SLICE_02` 方向
  ——`SCS_5I1_SLICE_02_p18` 实测干净（46/0，axprobe 标准三）；sorried 的是其余方向变体 +
  CNICGSF1-5 的闭包内 sorried 依赖。以本次逐件实测为准。
- 跨模块拖入极小：8 组干净闭包共拖入非本模块节点 ~20（PA20×5 / LA4×5 / LA5×5 / LA23×4 /
  LA2×1 / LA1×2 / PA15×1 / PA2×1 / LA19×1 / LA17×2），组间重叠 ≤2 节点（LA1 两处）——
  **S1 式逐字合取 capstone 拓扑成立**（每出口独立浅树，锚 = 各定理自身陈述 + 文件内
  `/-- HOL `NAME` (file.hl:LINE) -/` docstring，与 la35 R1 同构、零造边）。

## 3. 分波工单（按 预期 cone 增量 ÷ agent 时 排序；全部单模块机械波，la35-root-w1 同款）

| 波 | 模块（宿主） | 支数 | 预期 | agent 时 | 闸 |
|---|---|---:|---|---|---|
| LV1 | LA36（LocalConcl，:507 已 import） | 138 | cone +240 / SORRIED ±0 | 0.5–1h | 生成器抽签名 → `la36_wire_capstone_w1` 合取 + Assembly 消费一行；`#print axioms` 标准三 + 官方 REACH_ROOT 复测预期 2,080,274+240 |
| LV2 | LA38（LocalConcl :509） | 74 | +212 | 0.5–1h | 同款；注意 LA38 撞名禁区——LA38Bridge 注记 PA21 不能直接 import LA38（`rho` homograph），LocalConcl 侧合取无此问题（LocalConcl 已 import LA38 现状即证明） |
| LV3 | LA13（LocalConcl :484） | 68 | +209 | 0.5–1h | 同款 |
| LV4 | LA9（LocalConcl 经 LA23 :494 传递） | 70 | +180 | 0.5–1h | 同款；若 Lean 要求直 import，加 `import Kepler.Text.LocalAuto9` 于 LocalConcl（LA9 只被 LA23/CircularSolKit 反向消费，无环风险，装配前 grep 确认） |
| LV5 | LA18（LocalConcl :489） | 29 | +168 | 0.5h | 同款；支数最少增量第三，性价比最高 |
| LV6 | LA34（LocalConcl :505） | 53 | +156 | 0.5–1h | 同款 |
| LV7 | LA22（LocalConcl :493） | 88 | +137（union +136） | 0.5–1h | 同款；与 §2-12 波 1 协同说明：is_scs 三件不在本波（已在 union），互不阻塞 |
| LV8 | PA21（PackingConcl :122 已 import） | 110 | +136 | 0.5–1h | PackingConcl capstone + Assembly 消费（c1 等价手核先例）；低优先——PA25 farm/PA24 整合波可能自然消费部分 kit，发波前重探（预期会收窄） |
| 合计 | | **630** | **≈ +1,438**（组间重叠 ≤2，SORRIED +0，AXIOM 624 不变） | 5–8h | 每波独立落库；落库后官方地图对账（编排者跑） |

- 波次可合并（LV2+LV3 同文件两 capstone 一落库窗），但保持逐模块 capstone 形（独立 REWIRE 闸、
  独立对账、单波回滚面小）。
- 诚实折价提醒：la35-root-w1 落地实增 +233 vs 侦察上界 +453（17 支机械剔除）。本表预期为
  **BFS 实测上界**；生成器抽签名时逐支失败剔除照 la35 先例记账，建议每波闸内加
  `GROUP_FRESH 复探`（probe2 脚本复用，分钟级）。

## 4. 双口径与既有时序纪律（§2-13..16 续）

1. cone/union 两列全程分记：8 模块 union≈cone（差 0-1），因为宿主已 import、合取经
   Assembly 消费即入锥——与 hypermap 五根（union 口径、禁造边 cone ±0）不同形，与 la35
   S1/w2（cone 口径）同形。
2. NO-GO 半区不是「丢弃」而是**转单**：259 sorried 出口的正主队列全在飞或已排（§2-1/§2-11/
   §2-12/§5-M1/W6a）；各队落一具即自动吃掉对应 sorried 闭包面（如 IMJXPHR_p34 闭 =
   LA1 IMJXPHRv2_concl −1 sorried + LA34 塔 246 节点里 sorried 半区复活）。
3. 结构不可达 349（私有 190 + simp/机器派生 159）与 la35 的 297 同性质——需文件内可见性波
   （L3 型，不推荐），维持 la35 DELIVERY §5 判决：留待塔波/队列自然复活。
4. 与 §2-12 波 1（la20-27-w1 已审计收工 `1c8a1c0f`）无冲突：该波四件已闭于 11-01，
   is_scs 3 件与 LA22 本波干净半区（SYNQIWN 等）互不重叠。

## 5. 诚实边界

1. **基线跨窗**：probe1/axprobe 在 H（2,079,940/135）、probe2 在 I（2,080,274/134）。
   grutoti1-d-w1 落库使 PA23 子树（含其消费的 LA9/LA36/CircularSolKit 少量件）入锥，
   probe2 的 LA9/LA36 组 fresh 已按新锥计量（保守正确）；种子分类基线为 H，个别种子在 I
   已入锥者 BFS 自动归零贡献，不虚增。
2. LA22 union 列 136 vs cone 137：1 节点差为 union-only 件（双向记账，非测量误差）。
3. 顶层公开 def 出口 164（LA13 的 63 具 P13-record def 为主）未作为合取种子（def 非命题）；
   未被干净闭包扫到者归结构余量。LA34 的 4 具公开 `*_concl` def 是 DISCHARGES 陈述桩，
   归证明债不归接线。
4. PA21 孤儿覆盖率最低（110 支只吃 131/294 模内孤儿）——其私有/派生尾（163）是
   auto-port 机器件大户（simp 66），与 LA9 的 simp 47 同为直方图口径已知的派生长尾。
5. 预期数为 BFS 实测上界；落地折价先例 la35-root-w1（453→233）已记入 §3 闸。

## 6. 预算自报与纪律账

- 工具调用 ~62 / 上限 120；墙钟 ~2.8h / 上限 3h。
- 进程账：probe1（1 次编译错修复重启 + 1 次成功，~45 min）、probe2（一次成功，~12 min）、
  axprobe（一次成功，~9 min）；全程单进程串行、`nice -n 19`；起跑前 `ps` 实测 1（他车道
  la20-27-w1 编译进程，非本车道）→ 本车道任何时刻 1 个 lean 进程，总量 < 6 闸值。
- 未用 lake；未跑农场/G4；未写共享 .lake；未跑 auto_gate/官方地图（编排者落库时跑）。
- 交付物：本件 + `Evidence.md` + `logs/`（probe1/probe2/axprobe 全输出 + 三探针脚本 +
  seeds_clean.txt 630 干净种子全名单）。
- 主仓 tracked 零改动：收工 `git status --porcelain` 实测 0 行（Evidence.md §5）。
