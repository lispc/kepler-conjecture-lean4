# DELIVERY — lane tamelp-perim-w1（TameLp.fully_surrounded_perimeter_bound）

HEAD a3de6b76；日期 2026-10-28；工作副本 /tmp/tlperim/；主仓 tracked 零改动
（交付后 `git status --porcelain` 干净，`git apply --check` PASS）。

## 0. 交付物
- `kit-tlperim.diff`：`lean/Kepler/Text/TameLp.lean` 双 hunk（+139/−9）：
  (1) `import Kepler.Text.LocalAuto7`（LocalAuto16 之后）；
  (2) §4b 装配 kit 三真件 + 目标体五步装配骨架（替换原整体 `sorry` 体）。
  自检：`git apply --check --stat` PASS（主仓根目录执行）。
- `kit-la7.diff`：**不交付**（LA7 文件零改动；LA7 周长件为上游 faithful
  sorry 陈述，冻结未动）。
- `Work-compiled-reference.lean`：已编译通过的工作副本（= 主仓文件 + kit）。
- `ax.log` / `final.log`：探针 pty 日志（读时 `tr -d '\r'`）。

## 1. 勘定表：HOL 五步（lp_main_estimate-compiled.hl:1532-1536）× 树内落点
| HOL 步 | 内容 | 树内落点 | 状态 |
|---|---|---|---|
| 1 (:1532) | `perimeterbound`+`face_set_of_fan` unfold, intro f f_in | `TameLp.PerimeterBound`(:357)/`faceSetOfFan`(:349) 定义级 | 真装配（intro f hf） |
| 2 (:1533) | `lemma_face_representation`（hypermap.hl:2737） | `Kepler.Text.Hypermap.face_representation`（Hypermap.lean:2793） | 已证，真 |
| 3 (:1534) | `sum_face_rho_node1` + ←`Polar_fan.FAN_PERIMETER` | sum 桥=**本 kit 真件** `perimSumFaceArc`；`FAN_PERIMETER`=LA7:2152 faithful **sorry** | 半真（桥真/周长恒等=LA7 债） |
| 4 (:1535) | `f_surr_localization`（RNSYJXM:292）内容回写 | **未移植** → 目标体内【债1】显式 sorry-have（陈述冻结逐字） | 债 |
| 5 (:1536) | `Polar_fan.WSEWPCH` + `f_surr_localization_convex_local`（RNSYJXM:328） | `WSEWPCH`=LA7:2158 faithful **sorry**；convex 未移植 →【债2】sorry-have | 债×2 |
辅助步（HOL OneFace 节 local :1489-1492 / face_eq_image_rho_node1 :1494-1512）：
`face_eq_image_rho_node1` = **本 kit 真件** `perimFaceEqImageRhoNode1`
（前提 = OneFace 节 `local` 的 LA1 `LocalFan` 形 + hedge，经
`localFan_p2.of_LocalFan_noIso` 下潜 p2 取 `WRGCVDR_BIJ`）。
hedge（HOL dartH/FACE_SUBSET_DART_OF_FAN/dart1 定义内容）：目标体内**真证明**
（`orbitMap_subset_of_permutesOn` + 既有桥 `dartsTl_mem`）。

## 2. 三桥状态
1. **LA7 周长 lane 五件**（逐件 `#print axioms`，ax.log 原文）：
   - `Kepler.Text.BGMIFTE`：[propext, **sorryAx**, Classical.choice, Quot.sound]
   - `Kepler.Text.FAN_PERIMETER_INVARIANT`：[propext, **sorryAx**, …]
   - `Kepler.Text.FAN_PERIMETER_INVARIANT_CARD_V`：[propext, **sorryAx**, …]
   - `Kepler.Text.FAN_PERIMETER`：[propext, **sorryAx**, …]
   - `Kepler.Text.WSEWPCH`：[propext, **sorryAx**, …]
   归因：LA7 头注——LA1 `LocalFan` 世界的 hypermap kit 为 registry stub，
   凡消费 local-fan 内容的定理均为 faithful statement + sorry 体。
   「w6a 已闭 8/9」核实：九件 foundation stub 中八件已由 w6a p2-bridge
   真闭（`RHO_NODE1_INJECTIVE`/`ITER_IVS_RHO_IDD`/`ITER_RHO_IVS_IDD`/
   `LOFA_IMP_ITER_IVS_RHO_NODE_ID`/orbit 显式形等，LA7:1448-1516 全真）；
   第 9 件 `GENERIC_LOCAL_FAN_AZIM_POS`（LA7:1518）诚实阻塞——需 EGHNAVX
   （local_lemmas.hl:7170，prove_by_refinement 链，全树未移植），定级 GIANT。
   支撑件勘定：`Kepler.Text.WRGCVDR_BIJ`、
   `Kepler.Text.localFan_p2.of_LocalFan_noIso` 均无 sorryAx（ax.log）——
   即 p2 世界桥真，可从 TameLp 直接消费。
2. **Local_lemmas 章三件**：
   - `lemma_face_representation`：在树（Hypermap.lean:2793，hypermap 章本体，
     已证）。注意 HOL lp_main_estimate 引用的即 hypermap.hl:2737 版，非
     local_lemmas 版。
   - `f_surr_localization`（RNSYJXM-compiled.hl:292，section FullySurrounded
     fanV+f_surr）：**未移植**（全树 grep 零命中）。HOL 体 ~40 步，依赖
     LVDUCXU（LA10 为 contract registry，DISCHARGES: nothing yet）、
     IMP_FAN_V_PRIME_E_PRIME、FULLY_SURROUNDED_IMP_CARD_FACE_GE_3、
     localization_simple_hypermap、fully_surrounded_simple_hypermap。
   - `f_surr_localization_convex_local`（RNSYJXM:328）：**未移植**。HOL 体
     ~40 步，再依赖 fully_surrounded_card_set_of_edge1 / WEDGE_SUBSET_WEDGE_GE /
     AZIM_CYCLE_EQ_SIGMA_FAN_ALT / DARTSET_LEADS_INTO_SUBSET_WDART_FAN /
     AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN / fan_hypermaps_iso_explicit2。
   - 附：`sum_face_rho_node1`/`face_eq_image_rho_node1`（lp_main_estimate
     OneFace 节）原未移植 → 本 kit 以前提形补真（见 §3）。
3. **import 环**：python BFS——LA7 闭包 60 模块，**不含 TameLp**；TameLp
   **零 importer**（七根之一）。加 `import Kepler.Text.LocalAuto7` 无环。
   编译实证：co-import（LA2+LA16+LA7 等）整文件 RC=0，无命名冲突
   （rhoNode1/LocalFan/FAN_PERIMETER/WSEWPCH/fanPerimeter 均唯一可解析）。

## 3. 目标状态
`Kepler.Text.TameLp.fully_surrounded_perimeter_bound`：HOL 五步机械装配完成，
体 = 真（步骤 1/2/3 链 + hedge + 三真件）+ 两处显式债 sorry-have（债1/债2，
陈述冻结、NEEDS 注记含 HOL 逐字）+ LA7 `FAN_PERIMETER`/`WSEWPCH` 消费。
新真件（零 sorry，`#print axioms` 原文，w6.log）：
- `Kepler.Text.TameLp.perimSumImageInjOn`：[propext, Classical.choice, Quot.sound]
- `Kepler.Text.TameLp.perimFaceEqImageRhoNode1`：[propext, Classical.choice, Quot.sound]
- `Kepler.Text.TameLp.perimSumFaceArc`：[propext, Classical.choice, Quot.sound]
（`perimSumImageInjOn` 为 §7a `p6g_img_sum_injOn` 前向阻塞副本——正本在目标
定理之后定义，同文件禁前向引用；文件序调整时应删副本回引正本去重。）

## 4. 整文件 RC 与 sorry 前后
- 闭前（HEAD 原样 Work.lean）：RC=0；warning 恰 1 条
  `Work.lean:840:8: declaration uses 'sorry'`（= 目标整体骨架 sorry）。
- 闭后（kit）：RC=0，`: error` 计 0；warning 恰 1 条
  `Work.lean:934:8: declaration uses 'sorry'`（= 目标体，债式）。
  新增代码区零新 warning（base.log vs final.log delta 无新项）。

## 5. `#print axioms`（目标，w6.log 原文）
```
'Kepler.Text.TameLp.fully_surrounded_perimeter_bound' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound]
```
sorryAx 来源 = 债1/债2 两处 sorry-have（及经其消费的 LA7 周长件）。

## 6. e2e 净变化预估【编排者裁决】
- 根 profile 闭前/闭后同为 `[propext, sorryAx, Classical.choice, Quot.sound]`，
  根仍 sorryAx 依赖 → **e2e 净变化 = 0，PA sorry 数不变**（55）。
- 无倒退：新增三件全真；目标体从「单点 sorry」变「五步装配 + 显式冻结债」；
  闭链明确——债1/债2（RNSYJXM 群移植）+ LA7 `WSEWPCH` 落地后删除目标体内
  两处 `sorry` 即闭（其余步骤已机械）。
- 净 ≥0；是否入库搬债式骨架请编排者裁决（本件单独呈报，不并入其它计费）。

## 7. SF 提案（lane 提案权，常态化授权 A/B）
- **SF 提案（B 级，章级移植，非本 lane 内）**：「RNSYJXM 群移植」——
  `f_surr_localization`/`f_surr_localization_convex_local`
  （text_formalization/local/RNSYJXM.hl，section FullySurrounded）按冻结陈述
  立项（本 kit 目标体内两处债 have 即消费面）。**前置硬依赖**：LA10
  （LVDUCXU contract registry）填实——RNSYJXM 两件的 HOL 体直接消费
  LVDUCXU/Lvducxu 章与 IMP_FAN_V_PRIME_E_PRIME。估算：LVDUCXU 填实 GIANT；
  RNSYJXM 两件 port 估 800–1500 行 Lean（~80 HOL tactic 步 + 集合/轨道胶水）。
  理由陈述冻结于 kit 内（债1/债2 注记），无需改 LA7/LA10 现有陈述。

## 8. 缺口与定尺（余下闭链）
| 缺口 | 内容 | 定尺 |
|---|---|---|
| 债1/债2 | RNSYJXM 群两件（localization 章本体） | GIANT（前置 LA10 填实；章级 lane 系列） |
| LA7 `WSEWPCH` | polar_fan.hl:2213–~2560（~340 行：BGMIFTE + CARD V 良序归纳） | GIANT |
| LA7 `BGMIFTE` | 结论1+3 ~600 行（FAN_AFF_GT_CONDITION 路线）+ 结论2 外部锚 CIZMRRH（LA3:1881）/KCHMAMG（LA5:5018） | GIANT（外部锚阻塞） |
| LA7 `FAN_PERIMETER(_INVARIANT*,CARD_V)` | 极扇周长不变性（轨道双射 + CARD FF=V 换基） | lane 级可做（w6a 轨道件已真，估计 100–200 行），但仅在 WSEWPCH 前景明确时值得排 |
波次建议：W1=本 kit（已交付）；W2=编排者裁决入库后，RNSYJXM 系列以
LVDUCXU 填实为第一波；WSEWPCH 排至 BGMIFTE 外部锚解除后。LA7 周长四件
（非 WSEWPCH）可作低风险候补 lane（真闭后 LA7 债面 −4）。

## 9. 预算
探针/编译 ~14 次 lean 进程（单进程串行、nice -n 19、script pty），
工具调用合计 ~46；未触发 olean 空窗重试。整文件编译 ~13s/次。
