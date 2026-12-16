# DELIVERY — 车道 `la34-w11`（LA34：`CONVEX×2` 闭件）

- 日期：2026-11-05 · 工作区：`/tmp/la34-w11/` · 产物：`~/c17_backup/lane_snapshots/la34-w11/`
- 基线：**开工 `git rev-parse HEAD` = `8234114a98c3dd50fe4709b9a0cfae721aec0ded`**；
  收工时 HEAD 已推进到 **`91d9b029951bac0535c44f41145bb94872c421d3`**，但
  `git show HEAD:lean/Kepler/Text/LocalAuto34.lean | cmp - base.lean` 静默 ⇒ kit base 仍成立。
- base sha256 `45e5d684…44e28189`；Work.lean sha256 `3be6f572…e7acc25a9`；kit.diff sha256 `c9b317a1…d1dad6b5b7`。
- kit：`kit.diff`（303 行，**+271 / −2**，4 hunks）；在 HEAD 版 base 上 `patch -p0` 后与 `Work.lean`
  逐字节一致（`APPLY_CMP_OK_AT_HEAD_91d9b029`，`logs/apply_check.log`）。
- 纪律：零主仓 tracked/untracked 改动（`git status --porcelain lean/Kepler/Text/LocalAuto34.lean` 为空）；
  只用 standalone `nice -n 19 lake env lean`（自有并发 1）；零 `lake build` / `auto_gate.sh` / 官方地图仪器；
  **零新 sorry、零 sorry 搬移、零陈述修正**；import 只**新增** 1 行。

## 0. 一句话结论

**`CONVEX×2` 全闭**：`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34` 与
`…_V1_TWO_CASES_p34` 两件证明落地，`#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`；
LA34 own-sorry **5 → 3**（余 TAUSTAR×2 + IMJXPHR）。新增 import 只有 `Kepler.Text.LocalAuto23` 一条
（w10 预期的 LA31 **未使用也未被采用**，理由见 §2/§7）。

## 1. 闭件表

| # | 件（LA34） | HOL 锚 | 证明一句 | axioms |
|---:|---|---|---|---|
| 1 | `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34` | IMJXPHR.hl:5535（本体 5535–5801，267 行） | `BBsV39` 的四号分量直接给 `ConvexLocalFan`（`BBS_IMP_CONVEX_LOCAL_FAN_p34`）；`JKQEWGV2_p23` 给 `¬Circular`；`CIZMRRH` 三分（generic / circular / lunar，经 AzimBridge 的 `localFan_p3.of_LocalFan` 桥 + LocalFan 自带 2-正则性）；generic 支用 `hz : ZLZTHIC_prop_p34`，lunar 支用 `hm : MHAEYJN_prop_p34`（内角 < π 由 `JKQEWGV3_p23`，仿射包由 `DEFORMATION_LUNAR_AFFINE_HULL_V1_p34`）；两支各取 `e1 = min(e3,e4[,e5])/2` 收缩 | 恰标准三 |
| 2 | `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34` | IMJXPHR.hl:9171（本体 9171–9395，225 行） | 与 #1 同构：`w (l+k-1) = v1` 替换 `w (l+1) = v1`，改调 `HYPER_MM_COLLINEAR_TWO_CASES_p34` / `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34` / `DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34`（后者无自反 `hFF` 槽） | 恰标准三 |

原文（`logs/ax.log`）：
```
'Kepler.Text.V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**证明骨架（两件共用，`build` 形态）**：
`subst ha` → `set V/E/FF` → `mms_bbs_p34` 取 `BBsV39`、`MMsV39` 首段取 `taustarV39 s w < 0`
→ `JKQEWGV2_p23 s w hs (3<s.k) hBB hta` 得 `¬Circular V E`
→ `BBS_IMP_CONVEX_LOCAL_FAN_p34` 得 `ConvexLocalFan V E FF`
→ `HYPER_MM_COLLINEAR[_TWO_CASES]_p34` 得 `0<x1,0<x2,0<x6,¬Collinear{0,v1,v2}`
→ trichotomy（`LocalFan` 末位 2-正则性 → `w10_hedge` → `hno_of_no_isolated` →
`localFan_p3.of_LocalFan` → `CIZMRRH`）→ 三支收尾（generic: `hz`；circular: 与 `¬Circular` 矛盾；
lunar: `JKQEWGV3_p23` + `hm`）。三处 `range` 换 `image` 用 `V/E/F_DEFORMATION_V3_DEFOR_p34`。

**未消费的两件 HOL 中间步骤**（本车道实证可省）：`WW_DEFOR_DEFORMATION`/`XRECQNS`
（HOL 用 `ww_defor` 走一圈再 CIZMRRH；Lean 侧 `CIZMRRH` 只需 `localFan_p3`，无需先变形）
与 `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION`/`UPS_X_POS_SEG`（其 ε 只服务于 HOL 的位置化假设栈，
最终结论只消费 Deformation / 内角 / 仿射包三个 ε）。因此 **LA31 完全不需要 import**。

## 2. import 与无环论证

**新增 import 恰 1 条**：`import Kepler.Text.LocalAuto23`（紧跟 `CircularSolKit` 之后）。
- 提供 `JKQEWGV2_p23`（LA23:4759）、`JKQEWGV3_p23`（LA23:5165），两条 axioms 均恰标准三（`logs/probe_la23.log`）。
- 无环：transitive import DAG（`logs/dag.log`，复跑 `dag2.py`）——
  `Kepler.Text.LocalAuto23` 闭包 **83** 个模块，**不含** `LocalAuto34` / `LocalAuto28` / `LocalConcl`。
  另以真实编译验证：`import Kepler.Text.LocalAuto23` + `import Kepler.Text.LocalAuto34`（Work.lean 本体）RC=0。
- LA34 新闭包 = 85 ∪ 83；`AzimBridge` / `LocalAuto3` / `LocalAuto5` / `LocalAuto7` / `LocalAuto9`
  本来就在 LA34 闭包内（经 `CircularSolKit`），故 `CIZMRRH`、`localFan_p3.of_LocalFan`、
  `hno_of_no_isolated`、`INTERIOR_ANGLE1_POS`、`LOFA_IMP_DIS_ELMS23`、`FAN_IMP_V_DIFF` **零新增 import** 可用。
- 全部被消费件 axioms 实测（18 条，`logs/probe_la23.log`）**逐条恰标准三**：
  JKQEWGV2_p23 / JKQEWGV3_p23 / CIZMRRH / localFan_p3.of_LocalFan / hno_of_no_isolated /
  INTERIOR_ANGLE1_POS / LOFA_IMP_DIS_ELMS23 / FAN_IMP_V_DIFF / INTERIOR_ANGLE_SAME_V3_DEFOR1_p34 /
  RHO_FUN_DEFORMATION_V3_DEFOR_p34 / CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34 / DSV_V3_DEFOR_EQ_p34 /
  DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1{,_TWO_CASES}_p34 / DEFORMATION_LUNAR_AFFINE_HULL_V1{,_TWO_CASES}_p34 /
  HYPER_MM_COLLINEAR{,_TWO_CASES}_p34。

## 3. kit 删除面核对（逐行）

```
base:5223  -  sorry   (V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34)
base:7399  -  sorry   (V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34)
```
恰 **2 行**，全部为被闭件的 `sorry` 行；**无其他删除**，无过时注释删除。4 个 hunk：
`@86` 加 import（+1）；`@5195` 前插 `w11_lunar_comm`（+10）；`@5220` 换 V1 的 sorry（−1/+130）；
`@7310` 换 TWO_CASES 的 sorry（−1/+130）。两件陈述**逐字未动**（脚本比对到 `:= by` 为止 byte-identical）。

Work.lean 终态：RC=0、**0 error**、恰 **3** 条 `declaration uses sorry`
（= `TAUSTAR_V3_DEFOR_p34` / `TAUSTAR_V3_DEFOR_TWO_CASES_p34` / `IMJXPHR_p34`，位置 5746/7658/7666；
`logs/final_work.log`）。`grep '^\s*sorry\s*$'` 5 → 3，无任何新增。

## 4. TAUSTAR×2 侦察工单（只给工单，未施工）

对象：`TAUSTAR_V3_DEFOR_p34`（LA34:5746，`TAUSTAR_V3_DEFOR_concl_p34` = IMJXPHR.hl:6119）、
`TAUSTAR_V3_DEFOR_TWO_CASES_p34`（LA34:7658，IMJXPHR.hl:9504/9527）。
HOL 本体：6119–6298（~150 行）/ TWO_CASES 对应段。结论都是
`∃ e>0, ∀ t∈(0,e), taustarV39 s (deformed w) < taustarV39 s w`。

**依赖状态（本轮实测；`clean` = 该声明体内无 `sorry` 行）**：

| HOL 依赖 | Lean 现名 | 位置 | 状态 | olean |
|---|---|---|---|---|
| `INTERIOR_ANGLE_SAME_V3_DEFOR1` | `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` | LA34:5555 | clean | 同文件 |
| 同上 TWO_CASES | `…_TWO_CASES_p34` | LA34:7345 | clean | 同文件 |
| `RHO_FUN_DEFORMATION_V3_DEFOR` | `RHO_FUN_DEFORMATION_V3_DEFOR_p34` | LA34:5444 | clean | 同文件 |
| `CARD_FF_EQ_V3_DEFOR_DEFORMATION` | `CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34` | LA34:5288 | clean | 同文件 |
| `DSV_V3_DEFOR_EQ` | `DSV_V3_DEFOR_EQ_p34` | LA34:5345 | clean | 同文件 |
| `JKQEWGV2` | `JKQEWGV2_p23` | LA23:4759 | clean | YES |
| `LOFA_IMP_V_DIFF` | `FAN_IMP_V_DIFF`（经 `LocalFan` 的 `FAN` 分量） | LA5:1124 | clean | 闭包内 |
| `INTERIOR_ANGLE1_POS` | `INTERIOR_ANGLE1_POS`（p2 词汇；`localFan_p2_iff_localFan_p3` 定义等同） | LA5:6435 | clean | 闭包内 |
| `LOFA_IMP_DIS_ELMS23` | `LOFA_IMP_DIS_ELMS23`（同上 p2） | LA5:7256 | clean | 闭包内 |
| `CARD_V_EQ_SCS_K1` | `CARD_V_EQ_SCS_K1_p31` | LA31:1975 | clean | **链上缺 LA35** |
| `VV_SUC_EQ_RHO_NODE_PRIME` | `VV_SUC_EQ_RHO_NODE_PRIME_p35`（唯一 Lean 副本） | LA35:18295（20 行） | clean | **NO** |
| `SUM_AZIM_EQ_ANGLE_LE4` | `SUM_AZIM_EQ_ANGLE_LE4_p35`（唯一 clean 副本） | LA35:18316（45 行） | clean | **NO** |
| 同上（另一副本） | `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` | LA18:1480 | **SORRY** | YES |
| `PERIODIC_PROPERTY` | `MMs_periodic_p34` / `PERIODIC_PROPERTY` | LA34 / PackingAuto3:661 | clean | 有 |

**结论：TAUSTAR×2 的阻塞已从“CONVEX/INTERIOR_ANGLE_SAME 未闭”变为“LA35 不可 import”**：
- 本轮实测 `import Kepler.Text.LocalAuto31` **失败**：
  `object file '…/Kepler/Text/LocalAuto35.olean' of module Kepler.Text.LocalAuto35 does not exist`。
  链路为 `LA31 → LA18 → LA27 → LA35`（DAG 已定位）。`LocalAuto35.olean` 在 `.lake` 下缺失
  （只剩 `.ilean/.trace/.hash`，时间戳 03:23），而 **LA35 只被 LA14/LocalConcl/LA28/LA27 等反向消费**，
  与 LA34 无环（LA35 闭包 85 模块，不含 LA34/LA28/LocalConcl）。
- ⚠️ 这也推翻 w10 交班中的“直接 `import Kepler.Text.LocalAuto31` 即可”前提：当时成立，**现在不成立**。
  本车道因此**没有**采用 LA31（也不需要，见 §1）。
- 两条可行路线（给下一车道）：
  1. **构建侧**：由具备 `lake build` 权限的集成车把 `Kepler.Text.LocalAuto35`（及其链）oleаn 建出来，
     然后 `import Kepler.Text.LocalAuto35` 直接用 `_p35` 两件（本车道禁 `lake build`，未做）；
  2. **本地移植**：`VV_SUC_EQ_RHO_NODE_PRIME_p35` + `SUM_AZIM_EQ_ANGLE_LE4_p35` 及其 kit
     （`vvOrbit_p35` / `vvInjAux_p35` / `vvInangleEq_p35` / `setSum_Iio_p35` / `setSum_FF_p35` /
     `sum_shift_p35`，均在 LA35 同段）约 200–300 行；注意 `_p35` 用的是 `ScsV39`/`V3` 词汇，与 LA34 同。
- 其余部分（`taustarV39` 展开成 `tauFun`、`SUM_ADD_SPLIT`/`SUM_EQ`/`SUM_SING_NUMSEG` 的
  `Finset.range` 重排、`REAL_LT_RMUL` 两步）是纯机械层，估 250–350 行/件；两件共用骨架，建议一车道齐做。
- 另注意 HOL 的 `rho_fun` 乘法单调步用 `LOFA_IMP_V_DIFF` 证 `0 < ‖w l‖`（`v ≠ 0`），Lean 侧用
  `FAN_IMP_V_DIFF`；`INTERIOR_ANGLE1_POS` 给 `0 ≤ interiorAngle1`，需要 p2 桥（`Iff.rfl`）。

## 5. 预算自报

- 工具调用 ~78 / 上限 120；墙钟 ~27 min（03:32 → 03:59）/ 上限 3 h。
- standalone `lake env lean` 共 **~17** 次（全部 `nice -n 19`，自有并发 1；含重复编译与失败探测）：
  probe1 依赖面（2：首轮 RC=0；收工复跑因 LA35 olean 缺失而失败，见 §4）；
  Work 轮次 6（r1 两跑同错、r2、r3、r4 RC=0、收工复验 RC=0）；Ax 3（均 RC=0）；
  probe_tau/tau2 3（全失败：LA35 olean 缺失）；probe_deps2 1（RC=0）；final_work 1（RC=0）。
  其中 **4 次探测失败全部来自外部 `.lake` 波动（LA35 olean 缺失），与本车道改动无关**。
- 主仓 tracked/untracked 零改动；`LocalAuto34.lean` 在主仓始终为 HEAD 字节（开工/收工两次 `cmp` 均静默）。

## 6. 风险 / 诚实边界

1. **kit base 口径**：开工 `8234114a`，收工 `91d9b029`；两次 `git show HEAD:…LocalAuto34.lean` 与 base
   逐字节一致，`kit.diff` 在收工 HEAD 版上重新 `patch -p0` + `cmp` PASS。若主控再动 LocalAuto34，需重跑 apply-check。
2. **`.lake` 状态在飞**：收工探测时 `LocalAuto35.olean` 缺失（并导致 LA31 不可 import），
   主仓工作树另有他车道的 `M lean/Kepler/Text/LocalAuto3.lean`。本车道的验证是在
   03:53–03:57 的 olean 快照上完成的（`LocalAuto23/34.olean`、`AzimBridge/LA3/LA5` 等齐备）。
   我的两件只依赖 LA23 + LA34 闭包，与该波动无关；但集成侧应重跑一次 `logs/final_work.log` 口径的编译。
3. **新增 import 改变 LA34 闭包**（LA34 → LA23 → …，83 模块）。实测无环（DAG + 真实双 import 编译）；
   此后任何让 LA23 闭包反向 import LA34/LocalConcl/LA28 的改动会立即成环。
4. **CIZMRRH 的词汇桥**：本车道用 `AzimBridge.localFan_p3.of_LocalFan` + `hno_of_no_isolated`
   （需 `dartsOfHyp_p3 E V = dart1OfFan V E`，由 `LocalFan` 自带 2-正则性经 `w10_hedge` 提供）。
   这是一条**新增的语义依赖**（LA3 的 p3 三分 → LA1 的 `Generic`/`Lunar` 词汇），已由 axioms 面
   （标准三）与陈述逐字冻结双重兜底；若日后合并 p2/p3/LA1 词汇，此处应替换为唯一副本。
5. **两件的证明结构是“分支取 ε”而非 HOL 的 5-ε 栈**：HOL 里 `e/e'/e''/e'''/e''''` 混合了
   `ww_defor`、ball-annulus、UPS_X 等中间件；Lean 侧只需 Deformation / 内角 / 仿射包三个 ε
   （generic 支 2 个、lunar 支 3 个）。这是证明层面的简化，**陈述与结论未动**。
6. **公理面是 standalone kernel `#print axioms`**，不是 `lake build`；本车道不对 e2e / K_REACH / ORPHANS 承诺。
7. `hJ`（`∀ i, ¬s.J l i`）与 `hn2` 中，`hJ` 在本证明中**未被消费**（HOL 亦未用），保留为陈述冻结的一部分。
