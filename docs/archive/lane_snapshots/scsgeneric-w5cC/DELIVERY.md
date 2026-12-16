# DELIVERY — lane scsgeneric-w5cC（W5c-C 第一波：LA31 ww_defor 形变塔）

HEAD 65d3e442；主仓 tracked 零改动、零 untracked（`git status --porcelain` = 0，逐轮实测）；
cwd `/tmp/sgw5cC/`；编译全程 standalone（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
nice -n 19 script -q <log> lean <file>`）；主库 olean 齐（含 LocalAuto35，recon4 闸已清）。

## 1. fresh 可行性探针（工单 §6 决策②）——结论：旧「LocalFan stub 阻塞」注记整体失效

- `LocalFan`（LocalAuto1:161-166）自 lf-alpha 波起已是真编码：`∃ hfan : FAN 0 V E, ∃ x ∈
  (hypermapOfFan 0 V E hfan).darts, FF = orbitMap faceMap x ∧ Dih2k … ∧ ∀ u ∈ V, (ee u E).ncard = 2`
  ——LA31 各 NEEDS 注「root blocker: LocalFan stub (True, LocalAuto1.lean:138)」**全部失效**
  （本波只在 DELIVERY 记录，未改注记文字）。
- BFS 实测（本地 import 行递归，68 模块，与 recon4 一致）：LA31 闭包**传递可达**
  LocalAuto5 / LocalAuto9 / LocalAuto12 / LocalAuto23 / LocalAuto35 / AzimBridge / LocalAuto2 / Fan。
  工单「LA35 在 LA31 闭包外，逐行重制」的前提**不成立**：`SUM_AZIM_EQ_ANGLE_LE4_p35`、
  `VV_SUC_EQ_RHO_NODE_PRIME_p35`、`JKQEWGV2_p23`、LA5 的 `DETER_RHO_NODE`/
  `PRE_IVS_RHO_NODE1_DETE`/`FST_EQ_IF_SAME_SND`/`ITER_CARD_MINUS1_EQ_IVS_RN1`/
  `LOCAL_FAN_IN_FF_DISTINCT`/`LOCAL_FAN_IMP_IN_V2`/`LOCAL_FAN_RHO_NODE_PROS`/
  `LOCAL_FAN_ORBIT_MAP_V`/`collinear_triple_iff`、LA9 的 `PROPERTIES_GENERIC_LOCAL_FAN_p9`、
  AzimBridge 的 `localFan_p2.of_LocalFan_noIso`（LA1-LocalFan ↔ LA5-localFan_p2 桥）**全部
  已是本闭包内可直引的净证**。零新 import 即可消费（本波未加任何 import 行）。
- 陈旧/坑档两条（探针实测）：LA31:1075 处 docstring 的「JKQEWGV2 是 sorry stub」注记陈旧
  （JKQEWGV2_p23 LA23:4382 已标准三）；LA6:902 `LOFA_IMP_EE_TWO_ELMS_INS_ND` 本身是
  **sorry**（跨文件搬债风险）——本波路数已绕开它：2-元素邻集改由 LocalFan 自带的
  2-正则合取 `(ee u E).ncard = 2` + `LOCAL_FAN_ORBIT_MAP_V`（rho-轨道 = 全 V）直接推出。
- 探针日志：`log_probe_LA31_pristine.log`（LA31 原文件整文件 standalone **RC=0**，重建闸清）、
  `log_azimscale_standalone.log`（新件零 sorry 独立编译 RC=0）。

## 2. 消费图（LA31 17 件 sorried，叶排序）

叶（本波工单点名）→ 上层依赖：

```
WW_DEFOR_FF4/5/6_p31（边族）
  ← GENERIC_HYPOTHESIS_WW_DEFOR_p31（叶）＋ no2cycle（新助件，叶级）
WW_DEFOR_AZIM_p31（叶）← WW_DEFOR_rho_node1_p31（LA31 已净）＋ WW_DEFOR_APHA_p31（LA31 已净）＋ AZIM_SPECIAL_SCALE（新助件，本波闭）
GENEIRC_WW_DEFOR_AZIM_p31 ← 上两件
GENERIC_WW_DEFOR_RHO_NODE1_p31 ← GENERIC_HYPOTHESIS ＋ no2cycle
WW_DEFOR_ALPHA3_p31 / GENERIC_WW_DEFOR_RHO_NODE2_p31 ← GENERIC_HYPOTHESIS（无需 no2cycle）
AZIM_DEFOR_EDGE1_p31 ← RHO_NODE1 ＋ ALPHA3 ＋ AZIM_SPECIAL_SCALE
AZIM_DEFOR_EDGE2_p31 ← RHO_NODE2 ＋ WW_DEFOR_RHO_NODE2_p31（已净）＋ AZIM_SPECIAL_SCALE
AZIM_DEFOR_EDGE3_p31 ← GENERIC_HYPOTHESIS（纯固定点情形，无需 scale）
AZIM_DEFORMATION_GENERIC_p31 ← EDGE1/2/3 ＋ GENEIRC
INTERIOR_ANGLE_SAME_WW_DEFOR0/1_p31 ← BBsV39 自带 ConvexLocalFan 合取（LocalAuto1:416-420，
  3<k 支路）→ 桥 → localFan_p2 kit ＋ VV_SUC_EQ_RHO_NODE_PRIME_p35 ＋ ITER_CARD_MINUS1_EQ_IVS_RN1
  ＋ CARD_V_EQ_SCS_K1_p31（已净）＋ AZIM_SPECIAL_SCALE（**无需** LA31 旧注记所指的
  CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS——LA1 interiorAngle1 定义即 azim 形，definitional）
SUM_AZIM_EQ_ANGLE_LE4：**零移植成本**——LA35:18316 同名净证在闭包内直引（见 §1）
WW_DEFORMATION_CONVEX_LOCAL_FAN_p31 ← JKQEWGV2_p23（闭包内净证！）＋ CIZMRRH ＋ XRECQNS ＋ AZIM_DEFORMATION_GENERIC
TAUSTAR_WW_DEFOR_p31 ← CARD_FF_EQ_WW_DEFORMATION_p31（已净）＋ DSV_WW_DEFOR_EQ_p31（已净）
  ＋ SUM_AZIM_p35 ＋ INTERIOR_ANGLE_SAME0/1 ＋ rho_fun_decreasing_p31（已净）＋ INTERIOR_ANGLE1_POS（桥＋LA5）
ODXLSTCv2_p31 ← 上两件 ＋ DEFORMATION_DIST_LE_*_COM 系（已净）
```

## 3. HOL 步骤 × 落点表（本波实际推进）

| HOL 件 | 树内落点 | 本波状态 |
|---|---|---|
| AZIM_SPECIAL_SCALE / AZIM_SCALE_ALL（QKNVMLB 系缺口） | LA31 新增 `w5cC_azim_scale`（+`w5cC_collinear3_smul2(_fwd)`、`w5cC_lineMem_smul`、`w5cC_smul_lineMem`） | ✓ **净证落地**（kit 内，独立 RC=0） |
| GENERIC_HYPOTHESIS_WW_DEFOR | Work.lean `w5cC_GENERIC_HYPOTHESIS_WW_DEFOR`（桥＋LA5 kit＋LA9 泛性引理；配套新助件 `w5cC_hedge_of_LocalFan`/`w5cC_lf2_of_LocalFan`/`w5cC_gen_excl`/`w5cC_generic_hyp_offbase`/`w5cC_no2cycle`） | △ 证体完成、剩 1 处 slot 型错（:178） |
| WW_DEFOR_FF4/5/6 | Work.lean 三孪生（FF4 双向吃 no2cycle；FF5/FF6 无需；LA6 sorry 件已绕开） | △ 各剩 1-2 处 rewrite-slot 错 |
| WW_DEFOR_AZIM / GENEIRC_WW_DEFOR_AZIM | Work.lean 孪生 | △ 证体完成；`rw` 撞 epsilon 重目标的 whnf 爆（20M 心跳仍超）——需换 congrArg 式组装而非整句 rw |
| GENERIC_WW_DEFOR_RHO_NODE1/2、WW_DEFOR_ALPHA3 | Work.lean 三孪生 | △ 各剩 1 处（ending 的 hvw' 次序 / hc-symm / mpr 的 if_neg 槽） |
| AZIM_DEFOR_EDGE1/2/3 ＋ AZIM_DEFORMATION_GENERIC | EDGE1/2/3 孪生已写（EDGE1/2 = RHO/ALPHA 传递 + scale c:=1-t；EDGE3 纯固定点） | △ 剩 2-3 处 slot 错 |
| INTERIOR_ANGLE_SAME_WW_DEFOR0/1 | 证法已定型（见 §2）未落 Work.lean | ✗ 未启动证体 |
| SUM_AZIM_EQ_ANGLE_LE4 | **无需移植**（LA35 净证直引） | ✓ 闭（零成本） |
| WW_DEFORMATION_CONVEX_LOCAL_FAN / TAUSTAR_WW_DEFOR / ODXLSTCv2 | 上层 | ✗ 本波未启动（依赖链见 §2；TAUSTAR 的 taustarV39 展开 + 两侧 SUM_AZIM_p35 + INTERIOR0/1 + rho_fun_decreasing + CARD_FF/DSV 的组装路线已在 §2 定型） |

## 4. 闭合件清单（kit-w5cC.diff 内，标准三：RC=0 / 零 sorry / 零新公理面）

| 件 | 性质 | 陈述冻结 |
|---|---|---|
| `w5cC_lineMem_smul` | 新助件（仿射 span 对 ⟼ 标量倍） | 新名 |
| `w5cC_smul_lineMem` | 新助件（反向） | 新名 |
| `w5cC_collinear3_smul2_fwd` / `w5cC_collinear3_smul2` | 新助件（原点共线 × 双独立缩放不变） | 新名 |
| `w5cC_azim_scale` | **AZIM_SPECIAL_SCALE/AZIM_SCALE_ALL 缺口的正式闭合**（azim 0 (a•v) (b•w1) (c•w2) = azim 0 v w1 w2，a,b,c > 0；经 `azim_master`/`azim_eq_of_spec` 从 Azim.lean 原语自建） | 新名 |

- 公理面：`#print axioms Kepler.Text.w5cC_azim_scale` 及同批助件 = **[propext, Classical.choice, Quot.sound]**
  （零 sorryAx——standalone `log_azimscale_standalone.log` RC=0 全文件零 sorry；拼入 LA31 整文件
  RC=0 后 `log_final_LA31_full_compile.log` 同样零新 sorry 告警，17 条 sorry 告警全部是既有 17 件）。
- 拼接点：LA31 Section 8 头（消费点 `WW_DEFOR_AZIM_p31` 之前），`w5cC_` 前缀，零 import 改动，
  既有 17 件 sorried 签名一字未动，LA31 own-sorry 17 → 17（本波闭合的是**新助件层**，
  sorry 叶未翻——诚实口径见 §5）。

## 5. 诚实口径：本波实际闭合 vs 挂欠

- **闭合**：① 可行性探针（stub 注记死亡＋闭包红利清点＋LA6-sorry 绕行路数）；②
  AZIM_SPECIAL_SCALE/AZIM_SCALE_ALL 缺口正式闭合（4 件新助件，标准三）；
  ③ SUM_AZIM_EQ_ANGLE_LE4 判定为零成本直引（前提判定：LA35 在闭包内）；
  ④ 九件叶孪生证体（GENERIC_HYPOTHESIS、FF4/5/6、AZIM、GENEIRC、RHO_NODE1/2、ALPHA3）
  + EDGE1/2/3 孪生在 `Kit-draft-w5cC.lean`（= Work.lean）中完成到「每件 ≤2 处机械 slot 错」，
  其中 **RHO_NODE1/2、ALPHA3、GENERIC_HYPOTHESIS、EDGE3 的路数全部打通**（细节错位清单见
  §6——每处都已定位到具体 rewrite 槽位/参序，非结构性困难）。
- **挂欠（下一波工单输入）**：
  1. Work.lean 九叶 + EDGE1/2/3 收尾（预计 ≤1 波：所有难点——no2cycle、桥、泛性、azim scale——
     已闭，剩 slot 错位）；EDGE3 完成后补 AZIM_DEFORMATION_GENERIC（三分支组合，已在 §2 定型）。
  2. INTERIOR_ANGLE_SAME_WW_DEFOR0/1（§2 路数定型，BBs 自带 fan 合取是本波新发现，
     免掉了旧注记里的 CONVEX_LOFA kit 依赖）。
  3. TAUSTAR_WW_DEFOR_p31 → ODXLSTCv2_p31（§2 组装清单定型；TAUSTAR 主体 =
     taustarV39 展开 + 两侧 SUM_AZIM_p35 + INTERIOR0/1 + i=0 项 rho_fun_decreasing×角度正
     （角度正走桥+LA5 INTERIOR_ANGLE1_POS）+ 其余项 INTERIOR1 逐项相等 + CARD_FF/DSV 消项）。
  4. WW_DEFORMATION_CONVEX_LOCAL_FAN_p31（JKQEWGV2_p23 已闭包可达；CIZMRRH/XRECQNS
     落点未探——下一波首查这两件的树内状态，若缺则按工单挂 LA14/LA37 前提）。
  5. 收尾步（+import LA14/LA37 无条件化，工单 §2.3 案 (ii-b)）——等 A/B 波供件。
- **搬债审计**：地图行 LA31 = 0 不变；e2e = 123 不变。本波闭合件不消费任何 sorried 件
  （azim 系只用 Mathlib + Kepler.Geom.Azim 原语）；Work.lean 路数中显式绕开了 LA6:902
  的 sorry 件（EE 二元素改走 LocalFan 2-正则 + 轨道满射，见 §1）。

## 6. Work.lean 剩余错位清单（下一波直接照单收尾）

| 行（约） | 件 | 错 | 修法 |
|---|---|---|---|
| :178 | generic_hyp_offbase | gen_excl 槽序（hu/x 具名参歧义） | 改直调 PROPERTIES_GENERIC_LOCAL_FAN_p9（全位置参，同 gen_excl 自身写法） |
| :337 | RHO_NODE1 ending | `rw [epsilon_ext_p31 hkey]` 播不进（rhoNode1 未 delta） | `rw [hvw']` 后改 `exact epsilon_ext_p31 hkey`（defeq exact） |
| :364/:367 | RHO_NODE2 / ALPHA3 | `hc hxb.symm` 方向；`rw [← hxb] at hd0` 方向（应 `rw [hxb]`） | 已列，纯符号向 |
| :419 | ALPHA3 mpr | 缺 `if_neg hne`（第一坐标 ite 未消） | 加槽 |
| :425 | RHO_NODE2 ending | epsilon_spec 的 p 已给仍撞 rho-pred | 同 ALPHA3 式 refine + 显式 p 重排 |
| :454/:484 | EDGE1/EDGE2 | `w5cC_GENERIC_*`/`RHO_NODE2_p31` 改写后 `show`-cast 未随 hvw' 更新 | cast 改 `(Classical.epsilon fun a => (a, v) ∈ FF) = w1` 形 |
| :473 | EDGE2 hne | `hh.symm` → `hh`（dart (v,w1) 的 distinct 直接给 v ≠ w1） | 一字符 |
| FF4/5/6 | 三件 | 同族 rw-槽（hd0 pair-form 已就位，剩 refine 的 if_neg 槽序） | 照 EDGE 系改法 |
| AZIM/GENEIRC | 两件 | 整句 rw 撞 epsilon 重目标 whnf 爆 | 改为分别 `have h1/h2 :=` 后 `rw [h1, h2, hvv]`（本波末轮已试仍爆——下一波用 congrArg(ε) 组装绕开 rw） |

## 7. 预算自报

工具调用 ~98/120；wall ~2.9h/3h。编译轮次：LA31 原文件探针 ×1、azim 独立 ×13、Work.lean ×8、
LA31 拼接 ×4。
