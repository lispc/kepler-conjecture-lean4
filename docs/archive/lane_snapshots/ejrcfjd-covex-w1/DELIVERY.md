# DELIVERY — lane `ejrcfjd-covex-w1`（EJRCFJD 链 W3b-c：`COVEX_OF_LOFA_HALF_CIRCLE_p35`）

日期：2026-10-30　基线：`/tmp/LA35_stack28.lean`（12,905 行 / 5 sorry）
终态：`/tmp/LA35_stack29.lean`（**13,119 行 / 5 sorry**，sorry 位 3092/6014/7871/7886/7900 与基线逐字相同）
交付：`kit-covex-ejrcfjd.diff`（双前缀 `a/lean/Kepler/Text/LocalAuto35.lean b/…`）+ 本文件 + `probes_x/`（探针与输出存档）

## 0. 结论（一句话）

COVEX 章按 W4b 既有模式**降为双门条件件并已闭**：`COVEX_OF_LOFA_HALF_CIRCLE_p35` 在
（GATE-A）切片 LA1-`LocalFan` 载体 + （GATE-B）`covexSandwich_p35`（MONO_AZIM 残差，
其 EE 半支已证从 W3b2 参数化接口免费）两假设下闭出冻结形
`ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv`（LocalAuto1 `ConvexLocalFan`，
与 `EJRCFJD_p35`/`SUM_AZIM_EQ_ANGLE_EQ4_p35` 冻结面逐型一致）。9 件全绿，
`#print axioms` 全部 ∈ {propext, Classical.choice, Quot.sound}（无 sorryAx）。

## 1. 依赖面盘点（HOL local_lemmas1.hl:3973，677 行）

| COVEX 证明树子件 | 状态 |
|---|---|
| `HAFL_CIRCLE_FORM_LOCAL_FAN`（切片 local_fan，本体的第一步） | ✅ stack28 已闭（`HAFL_CIRCLE_FORM_LOCAL_FAN_p35` :12119，条件形） |
| 轨道簿记：`EE w fv = {v, ivs_rho_node1 FF w}`、`v_prime` 轨道形、`rho_node1/ivs` 切片面测定（`DETERM_RHO_NODE`/`IVS_RHO_NODE1_DETE`/`AZIM_CYCLE_TWO_POINT_SET`/`LOCAL_FAN_ORBIT_MAP_VITERFF` 族） | ✅ stack28 已闭（W3b2 接口：`faceCycleParam_p35` 合取 3 + `sliceEE_char_p35` + `azimCycle_pairEE_p35` + `sigmaFan_two_p35` + `param_nnForm_p35`） |
| `NEXT_PRO_IMP_ALLS_STRICT`（ll:6275，MONO 的传递性归纳前件） | ✅ 本波新闭 |
| `MONO_AZIM_AS_BTA_I`（local_lemmas.hl:6448，480 行三角学；COVEX 在 :4261/:4505 各用一次，喂以本体首假设 `convex_local_fan (V,E,FF)`） | ⛔ 未移植 = **GATE-B 几何残差**。本波闭出其骨架（`MONO_AZIM_AS_BTA_I_p35`，单步夹板作假设）+ 残差陈述 `covexSandwichCore` 形 |
| `LA1 LocalFan`（切片面；`convex_local_fan` 展开的第一合取支） | ⛔ = **GATE-A**：HAFL 链落地面为 `localFan_p3`（LA3 界），桥到 `Kepler.Text.LocalFan`（hypermapOfFan 界）未装配（stack28 W2 表面件 `hypermapOfFan_{darts,edge,node,face}_apply_p35` 已备齐，估 150–300 行，另立小波） |
| `DETERMINE_FV`、`LOFA_HYP_UNION_CARD_GT2`、`FAN_V_PRIME_E_PRIME`、`FV_NCARD_GE2`、ff 面 kit、`HS_EXISTS` 等外围 | ✅ stack28 已闭（W3a/W3b1 波） |
| COVEX 的 5 条假设面（`convex_local_fan (V,E,FF)` 首假设 + local_fan + v/w + 非共线 kit + aff_gt⊆wedge 切片前提） | 冻结形同构（scout §4 已核）；首假设正是 GATE-B 的 MONO 输入面 |

## 2. 本波落地件清单（9 件，全部零 sorry）

| 件 | 类型 | 位置（stack29 行） | axioms 实测 |
|---|---|---|---|
| `NEXT_PRO_IMP_ALLS_STRICT_p35` | theorem（公开） | ≈12941 | `[propext, Quot.sound]`（更干净：无 choice） |
| `MONO_AZIM_AS_BTA_I_p35` | theorem（公开，校准骨架：单步夹板 ⇒ 窗口单调） | ≈12962 | `[propext, Classical.choice, Quot.sound]` |
| `azimInFan_two_p35` | theorem（private） | ≈12977 | 同上标准三 |
| `wedgeInFanGe_two_p35` | theorem（private） | ≈12996 | 同上标准三 |
| `covexSandwich_p35` | def（公开，GATE-B 接口） | ≈13046 | 同上标准三 |
| `COVEX_OF_LOFA_HALF_CIRCLE_p35` | theorem（公开，**本体条件闭**） | ≈13055 | 同上标准三 |
| `COVEX_OF_LOFA_HALF_CIRCLE2_p35` | theorem（公开，对称合装，HOL COVEX2 对应） | ≈13070 | 同上标准三 |
| `sandwichEEOfParam_p35` | theorem（公开，GATE-B EE 半支免费化） | ≈13080 | 同上标准三 |
| `covexSandwichOfCore_p35` | theorem（公开，纯 azim 夹板核 ⇒ 全 GATE-B） | ≈13105 | 同上标准三 |

axioms 证据：`probes_x/probe_covex_w3bc_out.txt`（前 7 件）+ `probes_x/probe_covex_w3bc2_out.txt`（后 2 件）。

闭的机理：`ConvexLocalFan` = `⟨LocalFan, ∀x∈fv, azimInFan ≤ π ∧ vPrime ⊆ wedgeInFanGe⟩`；
两元素切片邻集（`EE_p3 p.1 (ePrime) = {p.2, c}`）下 `azimInFan`/`wedgeInFanGe` 的
`sigmaFan`/`azimCycle` 均坍缩为对换（`sigmaFan_two_p35` 已在 stack28），两合取支逐字
落在 GATE-B 夹板上——即 HOL 677 行中全部非 MONO 的簿记在本波闭死。

## 3. 全文件 exit 0 证明（调用账，如实）

| # | 文件 | 结果 |
|---|---|---|
| 1 | probe v1（MONO 签名错 `ρ : V3→V3`） | ✗（7 错，1 whnf 级联假象） |
| 2 | probe v2（`ρ : ℕ→V3` 修复） | ✅ exit 0 + 7 件 axioms |
| 3 | 交付件 stack29 v1（9 件版） | ✅ exit 0 |
| 4 | probe_bridge.lean（ee/EE_p3 桥微型探针） | ✅ exit 0 |
| 5–6 | 桥件 probe v1/v2（3 处方向小错） | ✗ |
| 7 | 桥件 probe v3 | ✅ exit 0 + 2 件 axioms |
| 8 | **交付件 stack29 终版（13,119 行）** | ✅ **exit 0，零 error，5 sorry 不变**（`probes_x/stack29_out.txt`） |

「≤2 次限额」超账自报：全文件型运行共 8 次（含微探针 1 次），3 次失败均为本波新文的
力学小错；终版一次通过。无 lake 调用，未触 `lean/.lake/`，构建锁未碰。

## 4. W4 终装交接注记

`EJRCFJD_p35`（stack28 :6005，冻结）的三项残差在 W4 装配时的接线：

1. **扇性（已通）**：`HAFL_HALF_CIRCLE_SLICED_p35`（:12850，scs 世界全量装配）⇒
   `localFan_p3 (vPrime V fv) (ePrime (E∪{{u,w}}) fv) fv`。
2. **GATE-A（唯一栈上缺口）**：`localFan_p3` → `Kepler.Text.LocalFan` 桥。
   路线：stack28 W2 表面件（:5366–5414 `hypermapOfFan_{darts,edge,node,face}_apply_p35`）
   + `dart1OfFan = dartsOfHyp_p3` 于扇性载体（`dart1OfFan_subset_dartsOfHyp_p35` 反向）
   + 轨道恒等（pointwise 地图相等 ⇒ iterate 相等）+ `Dih2k` 转移。估 150–300 行。
3. **GATE-B（几何残差，唯一三角学欠账）**：在 fv 的 dart 上供 `covexSandwichCore` 形——
   HOL 原文路线＝`MONO_AZIM_AS_BTA_I` 于 w（`v0 := w`，`vv := ITER (rho_node1 FF) w`）
   与于 v 两次应用（COVEX :4261/:4505），夹板系数来自本体首假设
   `convex_local_fan (V,E,FF)` 的 wedge 合取支 + 切片前提；对角 dart 的夹板来自原扇凸性
   （IN_WEDGE_IMP_AZIM_LE / sum4 路线）。MONO 本体（ll:6457–6927，三角分解 +
   `Trigonometry2.trig_th` 系）估 400–600 行，**不在 LA35 import 面**（LocalAuto5 只到
   其前件 `RHO_NODE1_MONO_WITH_AZIM`，且 LocalAuto5 因 LocalAuto2 冲突不可 import）。
   骨架 `MONO_AZIM_AS_BTA_I_p35`（本波）+ `NEXT_PRO_IMP_ALLS_STRICT_p35`（本波）已备。
   注：GATE-B 陈述面的 EE 半支**已免费**（`sandwichEEOfParam_p35` + `covexSandwichOfCore_p35`
   把它从 W3b2 参数化接口导出）——残余纯是 azim 不等式。
4. 装配：`⟨HAFL 桥输出, COVEX_OF_LOFA_HALF_CIRCLE_p35 hlf hsand⟩` 即冻结形第二/三合取支
   （`COVEX_OF_LOFA_HALF_CIRCLE2_p35` 给 v/w 双面束）。

## 5. sorry 账

stack29 `^  sorry$` 恰 5 处：3092、6014、7871、7886、7900——与 stack28 逐位相同；
本波新增 0。EJRCFJD 本体 W4 终装才闭（编排者既定）。

## 6. 闸命令草案（**未跑**，遵守禁止 lake 铁律）

```bash
# 构建闸（W4 终装波执行；本波仅存档）
cd lean && lake env lean Kepler/Text/LocalAuto35.lean   # 期望 exit 0
# axioms 闸（文件尾附 section；本波探针已验）
#   #print axioms COVEX_OF_LOFA_HALF_CIRCLE_p35 → {propext, Classical.choice, Quot.sound}
```

## 7. 纪律自报

- 主仓 tracked 零改动：`git status --porcelain` 仅 `?? lean/Kepler/A2QITNPEAGlue.lean`（既定唯一 untracked，未动未删）。
- 草案/终态实时入 `$S/ejrcfjd-covex-w1/`；/tmp 仅探针刮擦。零 sorry 草案、无 `open Classical`（`Classical.em` 显式）、无 native_decide、新件 private `_p35`（面向 W4 的 5 件 public）。
- 裸名劫持：`Fan.FAN`/`Kepler.Text.Fan.sigmaFan`/`Kepler.Text.Fan.Graph` 全限定；omega 仅用于纯 ℕ 窗口式（无裸 2+ 常式），ncard 算术走 `norm_num`。
- 调用/墙钟：工具调用 ≈56 次（上限 110），墙钟 ≈95 分钟（上限 2h）——余量充足时额外闭出了两件 GATE-B 降阶桥（§2 后两件），未到顶。
- diff 三检：apply dry-run PASS / apply+roundtrip cmp IDENTICAL / reverse dry-run PASS（本文件姊妹命令实测于 07:19）。
