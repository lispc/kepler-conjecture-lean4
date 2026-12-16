# DELIVERY — lane scsgeneric-w5a（W5 第一波：`RRCWNSJ_p26` 真体化备料）

基线 HEAD **0015e48c**；主仓 tracked 零改动、零 untracked（`git status --porcelain` 空，
cwd 固定 `/tmp/sgw5a/`）；无 lake 子命令；编译仅 standalone
（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q <log> lean <file>`，
LA26 整文件实测 ~5s wall）。

## 0. 一句话结论

**备料式交付（工单 §0 允许路径）**：目标 `RRCWNSJ_p26`（LA26，HOL RRCWNSJ.hl:248，
体 248–861 ≈610 行）保持 bare `sorry` **逐字不变**（`git diff` 唯一删除行 = FILE MAP
prose 1 行）；落 **12 件 `w5sg_*` 真证私件**（axioms 全标准三 / 零 sorryAx），
kit = LA26 单文件 **+160/−1**，`git apply --check` PASS @0015e48c、应用往返
**逐字节一致**；整文件 Work.lean **RC=0、0 error、own-sorry 8 不变**（warning 谱面
与基线逐条一致：1 unnecessarySimpa + 2 push_neg弃用 + 8 sorry 平移 +159 行）。

定性：装配被「**lunar EDGE/IVS case bank**」六债阻（§3 表）——六件全部 `sorryAx`，
其中两件（ODXLSTCv2 / IMJXPHRv2）是 HOL 侧千行级大件。本波把装配的**全部
闭包外净腿就地重制**（LA28 三投影、LA34 BBS→CLF）+ LA1↔LA2/LA3 定义族桥
（`kcs_clf2` 重制门、`lunar_p3↔Lunar` 桥）+ scsDiag mod 桥，六债表即 **W5b 工单**。

## 1. kit（`kit-sgw5a.diff`，只触 `lean/Kepler/Text/LocalAuto26.lean`，+160/−1）

- 头形 `diff --git a/lean/Kepler/Text/LocalAuto26.lean b/...` 仓相对双头；
  `git apply --check` **PASS @0015e48c**（主仓实测）；scratch git 仓应用往返
  `cmp` = **BYTE_IDENTICAL**。
- 唯一删除行 = FILE MAP prose `    \`RRCWNSJ_p26\`.` → 同行数就地补注
  （`（with the w5sg_* prep block inserted before it）`）。
- w5sg 块 12 件 `private theorem` 插在目标 docstring 之前（Lean 线性：BB_F_SUC_PRE_p26
  之后、`RRCWNSJ_p26` 之前）；目标签名 8 行逐字未动（STATEMENT_IDENTICAL 机检）。
- **零 import 变更**（import 漂移核不适用；闭包 BFS 实测 78 模块，
  LA28/LA31/LA34/LA37 不在内——这正是本波就地重制的原因）。
- 无 `Kit-draft-w5a.lean`（kit 只含整文件 RC=0 内容，全部修完）。

## 2. 新件清单（12 件，全部 private `w5sg_*`、零 sorry/admit/native_decide、标准三）

| 件 | 陈述要点 | HOL 对应 / 落点 |
|---|---|---|
| `w5sg_mms_bbs_p26` | `w ∈ MMsV39 s → BBsV39 s w`（记录投影） | `MMS_IMP_BBS`（NUXCOEA.hl:213；LA28:190 闭包外→就地重制） |
| `w5sg_mms_bbprime_p26` | `w ∈ MMsV39 s → w ∈ BBprimeV39 s` | `MMS_IMP_BBPRIME`（NUXCOEA.hl:217；LA28:196） |
| `w5sg_mms_taustar_neg_p26` | `taustarV39 s w < 0`（`JKQEWGV2_p23` 的 `hta` 腿） | 同上体的 `BBprime_v39` 槽 |
| `w5sg_bbs_convexlocalfan_p26` | `3 < k → s.k = k → BBsV39 s w → ConvexLocalFan …`（3 行 rcases，LA34 体逐字） | `BBS_IMP_CONVEX_LOCAL_FAN`（IMJXPHR.hl:97；LA34:494 闭包外→就地重制） |
| `w5sg_wl_in_v_p26` | `w l ∈ Set.range w` | HOL `WL_IN_V`（LA28:172 twin） |
| `w5sg_diag_lt_dist_p26` | diag 前提 → `a i j < dist (v i) (v j)`（`a ≤ cstab < dist` 合取） | RRCWNSJ.hl:404-414 / 682-692 子目标 |
| `w5sg_diag_mod_p26` | `scsDiag k i j ↔ scsDiag k (i%k) (j%k)` | HOL `Ocbicby.MOD_EQ_MOD_SHIFT` 角色（case bash 全程） |
| `w5sg_diag_ends_p26` | `4 ≤ k → scsDiag k (x+1) (x+k-1)`（对径对实例） | RRCWNSJ.hl:829-833 实例（`cstab ≤ dist (v (SUC x), v (x+k-1))` 步） |
| `w5sg_hedge_p26` | 2-正则 → 每顶点在某边上 | CircularSolKit `kcs_hedge`（private 不可 import→重制） |
| `w5sg_ffSubDart_p26` | `localFan_p2 → FF ⊆ dart1OfFan` | CircularSolKit `kcs_ffSubDart`（同上） |
| `w5sg_clf2_p26` | **LA1 `ConvexLocalFan` → LA2 `convexLocalFan_p2` 门**（打开 LA5 lunar kit 全部件） | CircularSolKit `kcs_clf2`（private→重制，体逐字；`localFan_p2.of_LocalFan_noIso` 公开可消费） |
| `w5sg_lunar_p3_p26` | `lunar_p3 (a,b) V E ↔ Lunar a b V E`（CIZMRRH 输出 → 装配用 LA1 形） | LA3/LA1 定义族桥（`Collinear3` 记号展开，Geom/Azim.lean:43） |

axioms 面实测（整文件上下文，`probes/axwork.log` 原文见 Evidence §2）：
11 件 `[propext, choice, Quot.sound]`、`w5sg_diag_mod_p26` `[propext]`——**零 sorryAx**。

## 3. 六债表（= W5b 工单，装配的全部阻塞件）

地图行查询 `grep <name> docs/e2e-reachability-map.tsv` **六件全部 0 行**（实测；
`RRCWNSJ_p26` 自身亦 0 行——非直源，闭合后 e2e 直源 **124 不变**）。

| # | 件 | 文件:行 | 陈述一句话 | HOL 锚 | `#print axioms` | 粗估 | LA26 闭包 |
|---|---|---|---|---|---|---|---|
| 1 | `JKQEWGV3_p23` | LA23:4395 | isScs+BBs+3<k+taustar<0 + `Lunar v w (range vv) (darts)` → `interiorAngle1 0 darts v < π/2` | JKQEWGV.hl:3173（体至 :3307 尾，~130 行） | `[propext, sorryAx, choice, Quot.sound]` | ~1 小波；其 NEEDS 两腿（JKQEWGV2_p23 / HKIRPEP）**均已净**——六债最便宜，**首发** | ✓ |
| 2 | `SYNQIWN_p22` | LA22:1587 | 六路 norm/dist 组合析取 + 两小边 ≤ 2h0 + `cstab ≤ 对角距` → `π/2 < azim 0 (v i) (v i+1) (v i+k-1)` | OCBICBY.hl:2506 | `[propext, sorryAx, choice, Quot.sound]` | ~1 小波（k=6 + 环带几何；J_EMPY / DIST_LE_2h0 / w5sg_diag_ends 腿全净） | ✓ |
| 3 | `LOCAL_CONVEX_NOT_COLLINEAR_p37` | LA37:991 | `ConvexLocalFan + Lunar v w → ∀ u ∈ V, u≠v, u≠w → ¬Collinear ℝ {0,v,u}` | lunar_deform.hl:3616 | `[propext, sorryAx, choice, Quot.sound]` | 小件但**闭包外**。替代路线 (a) **就地重制** `w5sg` 私件：消费 LA5 净件 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` / `LOCAL_FAN_RHO_NODE_PROS` / `KCHMAMG`（rho-node 特征 + aff_gt 半圆结构直接排除第三顶点共线）；(b) 改路：装配处只需 `¬Collinear3 0 (v (x+2)) (v (x+k-1))`，`x+2` 为 fan 边端点、对侧为 rho 前驱——可试 `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` + fan6 边非共线直接推 | ✗（LA37 不在 78 模块闭包） |
| 4 | `AXJRPNC_p26` | **LA26:637（目标行之后）** | isScs+basic+边 b≤cstab+MMs + `Lunar (v i) (v j) V E` → `s.k = 6 ∧ v j = v (i+3)`（k=6 开关） | AXJRPNC.hl:381 concl / :386 体（~200+ 行） | `[propext, sorryAx, choice, Quot.sound]` | ~1 波 | ✓ 同文件 |
| 5 | `ODXLSTCv2_concl` | LA1:1731 | J 空行 + `norm (w l) ≠ 2` + diag 前提族 + V/E/w 形参 → `¬Lunar v (w l) V E`（归 False 形） | appendix.hl:1154 concl；ODXLSTC.hl:1695 concl / :2692 体至 :3689 尾；下游 wrapper（NUXCOEA.hl:7723）= MESON 一行 | `[propext, sorryAx, choice, Quot.sound]` | **最大单件 ~1.5–2 波**（k=6 lunar 消去核；建议独占 W5c） | ✓ |
| 6 | `IMJXPHRv2_concl` | LA1:1745 | `azim = π + ¬Collinear + w l ∈ affGt + diag 前提族` → 两行钉边等式 `s.a l (l+1) = dist (w l) (w (l+1)) ∧ …` | appendix.hl:1168 concl；IMJXPHR.hl:9703 体（mk_imp refine 链至 :11028 尾） | `[propext, sorryAx, choice, Quot.sound]` | 大件 ~1–1.5 波 | ✓ |

**AXJRPNC_p26 线性处置建议（工单问）**：**AXJRPNC 前移**——以 `w5sg_axjrpnc_p26`
私件形在目标之前重制（消费件与本装配同源：SCS_K_LE_6 系 + lunar bank 前序输出），
原 :637 骨架体暂留不动，bank 清后以单行 `exact w5sg_axjrpnc_p26 …` 收编。
**不建议目标后移**：后移会把 Section A/B 全部净件与 GBYCPXS 区拖到巨核之后，
diff 扰动面翻倍且与既有 `AXJRPNC_p26` 名冻结冲突。

## 4. HOL 步骤 × 树内落点表（RRCWNSJ.hl:248–861 全覆盖）

### 4.0 装配头（:251–273）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `MRESAL MMS_IMP_BBPRIME[s;v]`（:258，BBprime + taustar<0 两槽） | `w5sg_mms_bbprime_p26` + `w5sg_mms_taustar_neg_p26` | ✓ 本波真证 |
| `MRESAL JKQEWGV2[s;v]`（:259，¬Circular V E） | `JKQEWGV2_p23`（LA23:4382） | ✓ 标准三（w3b 已闭，axioms 实测） |
| `MRESA BBS_IMP_CONVEX_LOCAL_FAN[k;s;v]`（:260） | `w5sg_bbs_convexlocalfan_p26` | ✓ 本波真证（LA34 体逐字） |
| `MP_TAC CVLF_LF_F`（:261）→ localFan_p2 + FAN | `CVLF_LF_F`（LA5:6740）+ **门 `w5sg_clf2_p26`**（BBs 给的是 LA1 形） | ✓ 本波真证 |
| `MP_TAC CIZMRRH`（:263，generic/circular/lunar 三分） | `CIZMRRH`（LA3:2175，p3 族）+ `¬Circular`（JKQEWGV2）杀 circular、`scsGeneric` unfold 杀 generic、`w5sg_lunar_p3_p26` 转 LA1 形 | ✓ 本波真证（桥）+ ✓ 净件 |
| `LUNAR_IN_V`（:265）/ `WL_IN_V` 实例（:265 等 ×12） | `LUNAR_IN_V_p26`（LA26:223）/ `w5sg_wl_in_v_p26` | ✓ 文内净 / ✓ 本波真证 |
| ABBREV k/V/E/FF（:253–256） | Lean 就地 `Set.range` 缩写（`scsGeneric`/`BBsV39` def 展开即该形） | ✓ 机械 |

### 4.1 case 分发 + 分支 I 前半（:273–414）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `MRESA AXJRPNC[s;v;x;x']`（:273，k=6 开关 `v x' = v (x+3)`） | `AXJRPNC_p26`（LA26:637） | ✗ **sorryAx**（债 #4；线性处置见 §3） |
| `B_LE_2h0_A_EQ2_IN_CASES_6`（:277）/ `DIST_EDGE_IN_BB_LE_2`（:279） | LA26:229 / LA26:440（文内） | ✓ 净 |
| 边三一律（:284–289 `2≤ ‖·‖` ×2 → 析取） | `DIST_EDGE_IN_BB_LE_2_p26` ×2 + real-arith | ✓ 机械 |
| 子目标 `¬(i MOD k = (SUC x) MOD k) → a (SUC x) i < dist …`（:291/:404–414） | `w5sg_diag_lt_dist_p26` + `w5sg_diag_mod_p26`（diag 实例 mod 迁移） | ✓ 本波真证 |
| `CHANGE_W_IN_BBS_MOD_IS_SCS`（:300/:559/:576 ×多） | LA28:252（闭包外、净）；LA26 文内等价件 = `periodic2_mod_eq_p26`（:116）+ `w5sg_diag_mod_p26`；如仍需原形可就地重制（BBs.2.1 Periodic2 展开 + mod 迁移） | ✓ 规避/待重制（装配期裁） |
| `CHANGE_A_SCS_MOD`（:306/:322/:517–518 等 ×多） | 同上（`periodic2_mod_eq_p26` 同一角色） | ✓ 规避 |
| `MOD_EQ_MOD_SHIFT` k=6 实例（:329–338/:591–608） | `MOD_EQ_MOD_SHIFT_p17`（LA17:356，`[propext]` 实测）/ `_p22`（LA22:1108）+ omega 字面 `%6` | ✓ 净 |
| `J_EMPY_CASES_6`（:341/:376/:611/:650） | `J_EMPY_CASES_6_p26`（LA26:279） | ✓ 净（文内） |
| `MRESAL ODXLSTCv2`（:345/:385/:615/:659，J 空 + norm≠2 → ¬lunar） | `ODXLSTCv2_concl`（LA1:1731） | ✗ **sorryAx**（债 #5，最大件） |
| `HKIRPEP[E;w;FF;v';V]`（:355/:388/:425/:441/:625/:662/:704） | `HKIRPEP`（LA5:9062，经 `w5sg_clf2_p26` 门入 p2 族） | ✓ 净（门本波真证） |
| `LUNAR_IN_V` / `BB_VV_FUN_EQ` / `SUC_MOD_NOT_EQ`（:357/:360） | LA26:223 / LA26:193 / `SUC_MOD_NOT_EQ_p35`（LA35:852） | ✓ 净 |
| `MRESAS JKQEWGV3`（:363/:396/:637/:674/:838） | `JKQEWGV3_p23`（LA23:4395） | ✗ **sorryAx**（债 #1，首发） |
| `LUNAR_COMM` + π 算术（:365–368/:639–642） | `LUNAR_COMM`（LA5:8154）+ `PI_WORKS`（HOL 数值，Lean 侧 `Real.pi` 字面 real-arith） | ✓ 净 / ✓ 机械 |

### 4.2 分支 I：azim=π 子链（:419–527）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `interior_angle1`/`ivs_rho_node1` 重写 + `BB_RHO_NODE_IVS`（:419–433） | `interiorAngle1`（LA1 def）、`ivsRhoNode1`、`BB_RHO_NODE_IVS_p26`（LA26:315） | ✓ 净（W1 已闭） |
| `¬collinear {0, v(x+2), v(x+k-1)}`（:436–454） | `LOCAL_CONVEX_NOT_COLLINEAR_p37`（LA37:991） | ✗ **sorryAx + 闭包外**（债 #3，替代路线见 §3） |
| `BB_F_SUC_PRE`（:446–447/:486–489/:513–514/:538–539 等 ×6） | `BB_F_SUC_PRE_p26`（LA26:401） | ✓ 净（文内） |
| `v (SUC x) ∈ aff_gt {0} {v (x+2), v (x+k-1)}`（:460–500） | `CARD_V_EQ_SCS_K1_p31`（LA31:1266，真证但**闭包外**→就地重制或改走 `HKIRPEP`/`AFF_IVS_RHO_NODE_EQQ` 路线）+ `VV_SUC_EQ_RHO_NODE_PRIME_p35`（LA35:11167 ✓ 实测标准三）+ `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`（LA5:7545 ✓）+ `BB_RHO_NODE_IVS_p26` ✓ | ✓ 大部净；CARD_V 一点待裁 |
| `AFF_GT_SUBSET_AFF_GE`（:484） | Geom/Mathlib 既有（`affGt ⊆ affGe` 单调） | ✓ 机械 |
| `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`（:495/:790） | LA5:7352 | ✓ 净 |
| `decomposition_planar_by_angle_fan`（:497/:794） | Planarity.lean:4203 | ✓ 净（实测标准三） |
| `POINT_IN_AFF_GE_IMP_IN_EDGE`（:499/:800） | PlanarityAuto13:529 | ✓ 净 |
| `IMJXPHRv2`（:511/:802，azim=π → 钉边等式） | `IMJXPHRv2_concl`（LA1:1745） | ✗ **sorryAx**（债 #6） |
| 分支 II（:530–803，`x+k-1` 处与分支 I 逐条镜像） | 同上件集（含 `AFF_IVS_RHO_NODE_EQQ` LA5:8592 ✓，:759） | ✓ 同（除债件外全净） |

### 4.3 终局矛盾（:806–855）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `DIST_LE_2h0_IN_CASES_6`（:817） | `DIST_LE_2h0_IN_CASES_6_p26`（LA26:426） | ✓ 净（文内） |
| `cstab ≤ dist (v (SUC x), v (x+k-1))`（:826–833，diag 实例） | `w5sg_diag_ends_p26`（scsDiag 6 (x+1) (x+k-1)）+ diag 前提 + real-arith | ✓ 本波真证 |
| `JKQEWGV3`（:836–838） | 债 #1 | ✗ |
| `SYNQIWN`（:844，π/2 < azim） | `SYNQIWN_p22`（LA22:1587） | ✗ **sorryAx**（债 #2） |
| `interior_angle1 + BB_RHO_NODE_IVS + REAL_ARITH`（:853–855） | `BB_RHO_NODE_IVS_p26` ✓ + 字面算术 | ✓ 净 |

覆盖率：体 248–861 每一 `MRESA/DICH/SUBGOAL` 步均入表（按件归并；同一件的多次
实例化记一处）；无「缺」项——全部步要么有净落点、要么落本波新件、要么在六债表
挂牌。**规避项 2 个**（`CHANGE_W/A_SCS_MOD` 用文内 `periodic2_mod_eq_p26` 系规避；
`PI_WORKS` 字面化）。

## 5. 搬债审计（以 `docs/e2e-reachability-map.tsv` 为准）

| 项 | 结果 |
|---|---|
| `grep RRCWNSJ docs/e2e-reachability-map.tsv` | **0 行**（非直源；是 5T1 行 `SCS_5M2_IMP_SCS_5T1_p29` / LA33 两行的 HOL 路线债核） |
| e2e 直源数 | **124 不变**（本波 kit 零新 sorried 进锥、零出锥） |
| 本波证明项消费的 sorried 件 | **零**（12 新件 + 目标外所有被引件 axioms 实测无 sorryAx；`w5sg_clf2_p26` 闭包内只依赖 AzimBridge/LA5 净件） |
| farm 件（CUXVZOZ / P_BBQUESTION / mnt11） | **未消费、可绕**（RRCWNSJ 装配路线不触 farm；mnt11 仅以 `main_nonlinear_terminal_v11` 前提形参出现，口径 B） |
| `JCYFMRP_p27`（sorry） | 未消费（RRCWNSJ 不需） |

## 6. 下一波精确缺口（W5b–W5d 路线）

1. **W5b（建议 2 车道并行）**：(a) `JKQEWGV3_p23`（债 #1，LA23 单文件；体 JKQEWGV.hl:3173–3307，
   消费 JKQEWGV2_p23 + HKIRPEP 均已净——陈述逐字见 LA23:4395–4402，冻结不动）；
   (b) `SYNQIWN_p22`（债 #2，LA22 单文件；六路析取逐路 real-arith + 环带，消费件全净）。
2. **W5b/2**：`w5sg_local_convex_not_collinear_p26` 就地重制（债 #3 路线 (a)；
   或按 §3 (b) 改路免件）+ `w5sg_axjrpnc_p26`（债 #4 前移，体 AXJRPNC.hl:386–~640）。
3. **W5c**：`ODXLSTCv2_concl` + `IMJXPHRv2_concl`（债 #5/#6，k=6 lunar case bank 核，
   HOL 侧最大块；注意 LA1 的 `_concl` 形已把 `mk_imp` 前件吸收为显式前提，装配面比
   HOL concl 窄）。其间如 LA31 `CARD_V_EQ_SCS_K1_p31` 确需原形：**不建议加 import**
   （30+ 模块漂移核成本高），优先就地重制（其体为 `range vv = V` + `VV_SUC` 迭代，
   LA35 `vvOrbit_p35` 路线可复用）。
4. **W5d（装配）**：`RRCWNSJ_p26` 体 ~150–250 行 Lean（四步：头装 §4.0 → AXJRPNC
   k=6 开关 → 两镜像分支（每支 = ODXLSTCv2 析取 + azim=π 链 + IMJXPHRv2）→
   SYNQIWN/π 终算）；全部净件 + 债件齐后一次闭合。估算 **3–4 波与 WORKORDER §3 一致**。

## 7. 预算自报

- 工具调用 **~63 / 120**（含 1 次中期简报）；wall **~1.9h / 3h**。
- 编译账：axioms 普查 ×1（AxCheck1，1 个 unknown constant 即改 `_p35` 全名）；
  Prep 迭代 ×3（prep1：`modEq_iff_dvd'` 签名误用 + dart1OfFan 命名空间 + rw 方向；
  prep2：`intro` 后 False 上 rw 方向 + le/lt 链；prep3 RC=0）；AxPrep ×1；
  整文件 base ×1（RC=0，8 own-sorry 谱面留档）、work ×2（插桩头注措辞改一行重编，
  均 RC=0 谱面一致）；AxWork ×2（首跑 `end Kepler.Text` replace 零命中静默失效，
  见 Evidence 陷阱 53——改 EOF append 后全谱输出）。
- 纪律：主仓 tracked 零改动、零 untracked；无 lake；未触 `lean/.lake/` 写路径、
  `/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、`/tmp/lane_*`、其它车道目录；
  探针单进程串行、nice -n 19、script pty 日志（读时 `tr -d '\r'`）；
  leanpath.txt 只读；kit 只含整文件 RC=0 内容。
