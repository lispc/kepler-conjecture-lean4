# DELIVERY.md — lane tower-b4（W5c-B 第四波：LA37 `SUB_LUNAR` 段 7 / 7b / 8 条件形 + 总装接口）

**一句话结论**：按 B3 `DELIVERY.md` §3 的 B4 工单，把 HOL `lunar_deform.hl:695-1830`
的剩余三段（7a 695–788、7b 1018–1532、8 1533–1750）做成 **9 件 private `w5cB4_*`
条件引理**，全部 `#print axioms` = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）。
LA6 twins（`HKIRPEP_ALT_p37` / `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`）与 LA5 fan-rho
物质件按裁定**不消费、不改**，其结论以**显式前提**挂在条件件上；`SUB_LUNAR_DEFORM_LEMMA_p37`
的签名与证明体一字未动（仍 `sorry`），另交与目标签名逐字同形的条件件
`w5cB4_SUB_LUNAR_DF_cond`（标准三），下一波把 7b/8 的物料前提证净后一行消费。
`Work.lean` = HEAD **5384f11d** + 纯插入 **+266 行 / 0 删除**（单 hunk），
整文件 standalone **RC=0、0 error、own-sorry 19→19**；kit `git apply --check` PASS；
零新 import、零搬债（地图逐名 0 行）；主仓 tracked 零改动、无未跟踪文件。

## 1. 条件件表（9 件，全部标准三）

插入位置：`AZIM_PI_LEMMA_p37` 与 `SUB_LUNAR_DEFORM_LEMMA_p37` 之间（Work.lean 1310–1575），
新节 `/-! ## w5cB4 kit (W5c-B 第四波) ... -/`；全部 `private`、前缀 `w5cB4_`。

| # | 件 | HOL 段（行） | 显式前提（承接的阻塞物料） | 证法一句 |
|---|---|---|---|---|
| 1 | `w5cB4_mem_half_of_orbits` | 段 7a，695–788 | `u = rho^[n] v`（`n < ncard V`，`LOFA_IMP_LT_CARD_SET_V` 轨道覆盖形）；`w = rho^[i] v`；两半集合等式（`HKIRPEP` 输出）；`affGt{0,v}{ivs v} = affGt{0,w}{rho w}`（`AFF_IVS_RHO_NODE_EQQ`） | 轨道位置二分 `n < i`（左半：`n≠0` 用 `u≠v`）与 `n > i`（`m = n-i`，`m≠0`、`m<j` 由 `n < i+j = ncard V` 算术），后者经 `Function.iterate_add_apply` 换到 `w`-轨道，再取两半集合等式 |
| 2 | `w5cB4_mem_half_of_hkir` | 段 7a 消费形 | **`HKIRPEP_ALT_p37` 的整个结论**（角度、`i/j`、两半集合等式）；`AFF_IVS_RHO_NODE_EQQ`；`v`-轨道覆盖 | 投影 `∃ i j` 五元组后交 #1；twin 净后一行 `exact` 消费 |
| 3 | `w5cB4_zero_ne_of_mem` | 段 7b 的 `0 ∉ s` 边条件 | `¬Collinear {0,u,dir}` | `Affsign` 三系数提取：`z=0` 迫使 `dir = c•u`，与不共线矛盾 |
| 4 | `w5cB4_cone_subset_of_half` | 段 7b 锥传递（`TOW_POINTS_IN_IMP_AFF_GT_SUBSET`） | `¬Collinear {x,u,dir}`、两点在半锥 | 由不共线推出 `th3a` 式两条 `Disjoint`（`{x,u}⊥{dir}`、`{x}⊥{a,b}`），交 `TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37` |
| 5 | `w5cB4_cone_image_edge` | 段 7b 边像步 | 边 `x = {a,b}`；两端点像同在半锥 | 边像 = `{f a t, f b t}`（显式 `Set.ext` 双向），再交 #4 + #3 |
| 6 | `w5cB4_disjoint_of_cone` | 段 8 集合收口（HOL 的 `SET_RULE` 形） | 边锥 `⊆ H`；`H ∩ affLt{0}{u'} = ∅` | `z ∈ 边锥∩affLt ⇒ z ∈ H∩affLt = ∅` |
| 7 | `w5cB4_cover_of_edges` | 段 7b 边扫描（1018–1532 的骨架） | `hdet`：每条边写成 `{v', rho v'}`（LA5 `EDGE_IN_LOCAL_FAN_DET_RHO_NODE`）；`hhalf`：两端点像同属一半（LA5 fan 侧分解）；`{0,v,rho v}`/`{0,w,rho w}` 不共线 | 展开 `s ∈ image E` 取原边，`hdet` 写 rho 形，`hhalf` 二分，逐支交 #5 |
| 8 | `w5cB4_lunar_of_cover` | 段 6 + 7b + 8 总装 | `hcover`（每边锥落 `v`/`w` 半）、`hdv`/`hdw`（每半 ∩ `affLt{0}{u'}` 为空） | 对每 `s,u'` 按 `hcover` 二分，`w5cB4_disjoint_of_cone` 得 `hsep`，交分段 6 `w5cB3_lunar_window`（窗口 `min(min(-a)b) e`） |
| 9 | `w5cB4_SUB_LUNAR_DF_cond` | 目标条件形（528–1830 总装） | 与目标逐字同签名 + 窗口半径 `d > 0` + `hcover`/`hdv`/`hdw` | 一行交 #8；即下一波把 `d`（分段 4/5）与 7b/8 物料证净后对目标的直接替换件 |

`hdet`/`hhalf`/`hdv`/`hdw` 是**物料前提**（显式的 Prop 参数），不是 `sorry` 占位；
9 件体内不引用任何 sorried 声明（见 §4 搬债审计），故公理面干净。

## 2. 剩余缺口（下一波 B5 工单，按依赖序）

目标 `SUB_LUNAR_DEFORM_LEMMA_p37` 本体仍 `sorry`。要把它换成标准三，只需依次补:

1. **G1 `hdet`（LA5，own-sorry #1）**：`∀ x ∈ E, ∃ v' ∈ V, x = {v', rhoNode1 FF v'}`。
   即 `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37`（HEAD 683 行）；HOL 依赖
   `Local_lemmas.LOFA_IN_E_IMP_IN_FF` + `DETER_RHO_NODE`（LocalAuto5 仍 sorry）。
2. **G2 `hhalf`（LA5 fan 侧，HOL 1018–1532 的核心）**：每条边的两个端点像落在
   *同一* 半锥。HOL 的 case split 是 `v'` 在 `v`-轨道上的位置
   （`n'' < j` / `n'' = j` / `n'' = CARD V - 1` / 其余），用到
   `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`、`LOFA_IN_V_SO_DO_RHO_NODE_V`、
   `AFF_GT_SAME_WITH_ENDS`、`AFF_IVS_RHO_NODE_EQQ`、`LOCAL_RHO_NODE_PAIR_E`
   （= `LOCAL_FAN_SET_E_p37` #5）、`Topology.disjoint_fan3`（**净，已在导入闭包**）。
   本波已把该段的 *收口* 抽成 #7（`w5cB4_cover_of_edges`）：B5 只需交 `hdet` 与
   `hhalf` 两个前提，其余（边像 2 元、锥传递、`0 ∉ 边`）已净。
3. **G3 非共线**：`¬Collinear {0,v,rho v}`、`¬Collinear {0,w,rho w}`
   （`NOT_COLL_RHONODE_SND_POINT` / `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`，LA5/6）。
4. **G4 `hdv`/`hdw`（HOL 1533–1750）**：`Hv ∩ affLt{0}{u'} = ∅`（`u'` 在像 `V` 中）。
   HOL 的证法已把可净的几何件备齐：`AZIM_PI_LEMMA_p37`、`COLL_IN_AFF_GT_INTER_EMPTY_p37`、
   `AFF_LT_SUBSET_AFF11_p37`、`IN_CONV0_IMP_AFF_EQ1_p37`、`AFF_GT_SUBSET_AFFINE_HULL21_p37`
   （全部标准三，直接可消费）；阻塞的是 `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`、
   `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`、`LOFA_IMP_NOT_COLL_IVS`、
   `AFF_GT_SAME_WITH_ENDS`（LA5/LA6）。本波已把该段的集合收口抽成 #6。
5. **G5 段 7a 物料**：`HKIRPEP_ALT_p37`（#2）+ `LOFA_IMP_LT_CARD_SET_V` 的
   `V` ⊂ `v`-轨道覆盖形 + `AFF_IVS_RHO_NODE_EQQ`；#2 已可直接接 twin 的整结论。
6. **G6 目标总装**：`d` 由 `w5cB3_affGt_window_all` 产出，其非共线前提
   `¬Collinear {0,v,u}` 走 `LOCAL_CONVEX_NOT_COLLINEAR_p37`（#16）链；之后
   ```
   exact w5cB4_SUB_LUNAR_DF_cond (d := d) hd0 hcover hdv hdw
   ```
   （`hcover := w5cB4_cover_of_edges hdet hncv hncw hhalf`；
   `hdv`/`hdw` 直接由 G4；`-d < t ∧ t < d` 与 HOL 的 `abs t < d` 只差 `abs_lt`。）

**B5 预计**：twins 单列 0.5–1 波（LA6 `CARD_V_TWO_HAFL_CIRCLE` 链）；G1/G2/G3 属 LA5
fan-rho 重制约 0.5–1 波；G4 约 0.3–0.5 波；总装半天内（本波接口已冻）。
若按本波接口交付，`SUB_LUNAR`（own-sorry #4）可在 G1–G5 齐后一次闭合，并顺带
解 #16（`LOCAL_CONVEX_NOT_COLLINEAR`）。

## 3. own-sorry 台账

**19 → 19**（信息项，非验收闸）。本波新增的 9 件全是 `private` 条件引理，不替换任何
既有 sad 声明；目标 `SUB_LUNAR_DEFORM_LEMMA_p37` 的 `sorry` 因 G1–G6 未齐而保留，
未以消费 sorried 件的方式假闭（那会把 `sorryAx` 带进目标公理面）。own-sorry 的下降
集中在闭 #4 的那一波（B5），与 B3 DELIVERY §4 的归属一致。

## 4. 搬债审计（`docs/e2e-reachability-map.tsv`，命令 `grep -c <name> <map>`）

| name | 地图行数 |
|---|---|
| `w5cB4` | 0 |
| `w5cB3_lunar_window` | 0 |
| `TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37` | 0 |
| `w5cB_affGt_2_1_mp` | 0 |
| `w5cB_smul_left_cancel` | 0 |
| `LocalAuto37` | 0 |
| `SUB_LUNAR_DEFORM_LEMMA` | 0 |
| `MHAEYJN` | 0 |
| `affGt` | 0 |
| `rhoNode1` | 0 |

**零搬债**：9 件新件体内引用的本文件件只有 `w5cB3_lunar_window`（B3 已净、标准三）、
`w5cB_affGt_2_1_mp`、`w5cB_smul_left_cancel`（均为净证助件）；其余全部来自
导入闭包的净件（`TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37`、`collinear3_*`、
`Affsign`/`affGt_pair_iff`、`Function.iterate_add_apply`、`Set.ncard` kit）。
**未消费**任何 sorried 件（`HKIRPEP_ALT_p37` / `LUNAR_IMP_*` / `EDGE_IN_...` /
`LOCAL_FAN_SET_E` 等只作为显式 Prop 前提出现在条件件的签名里，不在证明体内）。

## 5. 不碰清单与陈述冻结

- `XRECQNS_UPDATE_p37`、`MHAEYJN_CONVEX_LOCAL_FAN_p37`、`MHAEYJN_p37`、
  `MHAEYJN_prop_p37`：零改动（diff 纯插入，`grep '^-'` 只命中 `---` 头）。
- `HKIRPEP_ALT_p37` / `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`：证明体、签名均零改动。
- LA5 fan-rho 物质件（`LOCAL_FAN_SET_E_p37`、`LOCAL_FAN_FACE_FF_p37`、
  `EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37`、`IVS_RHO_NODE_V_IN_FF_p37`、
  `LOCAL_FAN_RHO_NODE_PROS2_p37` 等）：零改动。
- `SUB_LUNAR_DEFORM_LEMMA_p37`：签名逐字未动（`set_option`/docstring/参数名全同），
  证明体仍是 `sorry`；条件形是**新件** `w5cB4_SUB_LUNAR_DF_cond`，不替换目标。
- 零新 `import`（kit 中 `^[+-]import` 计数 0）；未新增 `open Classical`。

## 6. 验收自报（命令原文 + 读数）

| 项 | 读数 | 命令/日志 |
|---|---|---|
| 整文件 RC | **0** | `logs/r3.log`，`lean` exit 0 |
| 整文件 error | **0** | `tr -d '\r' < logs/r3.log \| grep -c ': error:'` = 0 |
| own-sorry | **19→19** | `... \| grep -c 'declaration uses \`sorry\`'` = 19 |
| 新件 | **9 件**（+ 0 残件） | §1；`grep -c 'private theorem w5cB4' Work.lean` = 9 |
| 新件公理面 | **9/9 标准三** | `logs/probe_axioms2.log` |
| 三大目标公理面 | `SUB_LUNAR` / `MHAEYJN_CONVEX_LOCAL_FAN` / `MHAEYJN` = `[propext, sorryAx, Classical.choice, Quot.sound]`（**零漂移**） | 同上 |
| kit 形 | 纯插入 **+266 / −0**，单 hunk | `git apply --stat`；`grep '^-' \| grep -vc '^---'` = 0 |
| `git apply --check` | **PASS @5384f11d** | 主仓只读复核 |
| 零新 import | kit 中 import 行改动 = 0 | `grep -cE '^[+-]import' kit` = 0 |
| 主仓状态 | tracked 零改动、无未跟踪文件 | `git status --short` 空 |
| 预算 | 工具调用 ~45/120；wall ~0.5h/3h（产物时间戳 12:03–12:09） | — |

## 7. 文件清单（`$S=~/c17_backup/lane_snapshots/tower-b4/`）

- `kit-tower-b4.diff`（sha256 `debaf2c4…fb52b1`，+266/−0，单 hunk）
- `Work.lean`（= HEAD + kit，2398 行；sha256 `895ba6a8…5862b8`）
- `Kit-draft-w5cB4.lean`（零残件注记，零 sorry）
- `Evidence.md`（公理面原文 + RC/error/sorry 读数）
- `logs/`：`r1.log`（首轮，5 error，已修）、`r2.log`（8 件绿）、`r3.log`（终检）、
  `probe_axioms.log`（首轮 8 件公理面）、`probe_axioms2.log`（终轮 9 件 + 三目标）
