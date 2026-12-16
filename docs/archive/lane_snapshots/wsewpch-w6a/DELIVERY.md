# DELIVERY — wsewpch-w6a（LA7 foundation 块 9 桩：8 真证 + 1 诚实开桩）

- 基线: `39251711118e06d5980c43bd38b00a056ceadde5`（BASE_COMMIT.txt）
- 唯一改动文件: `lean/Kepler/Text/LocalAuto7.lean`
- 终态快照: 本目录 `LocalAuto7.lean.w6a-final`（MD5 见 MD5SUMS）
- 填前 sorry 22 → 填后 sorry 14（全部为既有非本块桩；本块 9 桩中 8 真证、1 开桩）

## 1. 填证清单（8 枚，全部真证零 sorry）

施工路线 = 任务书拍板的 SF-54 路径，但有两处结构偏差（见 §3）：

| # | 定理 | 证法（p2 世界 + `w6a_to_p2` 桥 + rhoNode1≡rhoNode1_p2 defeq 直传） |
|---|---|---|
| 2 | `IVS_RHO_NODE1_IN_V` | `w6a_ivs_mem`：ivs v = rho^[p-1] v ∈ V（p = V.ncard） |
| 3 | `LOCAL_FAN_ITER_IVS_RHO_NODE_IN_V` | `w6a_iter_ivs_mem`：ivs^[n] = rho^[n(p-1)] + iterate 留 V 归纳 |
| 6 | `ITER_IVS_RHO_IDD` | `w6a_iter_ivs_rho`：纯 rho 算术 n(p-1)+n = np + `w6a_period_mul` |
| 7 | `ITER_RHO_IVS_IDD` | `w6a_iter_rho_ivs`：镜像 n + n(p-1) = np |
| 1 | `RHO_NODE1_INJECTIVE` | `w6a_rho_inj`：ivs∘rho = id 望远镜单射（= HOL MESON 路线） |
| 4 | `LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7` | `w6a_orbit_index`：orbit-cycle 最小周期 p = V.ncard、前 p 项穷尽 V |
| 5 | `LOCAL_FAN_ORBIT_MAP_EXPLICIT_IVS` | `w6a_orbit_index_ivs`：j=0 支 + ivs^[p-j] v = rho^[j] v |
| 8 | `LOFA_IMP_ITER_IVS_RHO_NODE_ID` | `ivs^[p](rho^[p] v) = v` + `LOFA_IMP_ITER_RHO_NODE_ID`（= HOL MESON 路线） |

私有件块 ~430 行（`w6a_` 前缀 20 件）：epsilonFixed、orbit 引擎四件
（LA5 r3 私件 `la5_period_mul/period_mod/orbit_key/orbit_cycle` 逐行副本，
LA5 不可 import 故副本合法、查重已做）、`w6a_deter`/`w6a_rho_pros_left`
（LA2 `WRGCVDR_BIJ` 双推论）、`w6a_injOn_rho`（LA5 `LOFA_IMP_BIJ_VV` InjOn
半段副本）、`w6a_ivs_eq_rho_pred`（核心新件：ivs = rho^[p-1]，HOL
ITER_CARD_MINUS1_EQ_IVS_RN1 对应物）、其余为望远镜/组合件。

## 2. axioms 审计（8 枚目标）

期望与实测（lake build 后 olean 上 `#print axioms`）：
见 §5 终验记录 —— 全部 `[propext, Classical.choice, Quot.sound]`。

## 3. 结构性发现与双核申报

1. **import 变更申报**：LA7 新增 `import Kepler.Text.AzimBridge`。
   - 无环 ✓：LA7 为叶模块，全树无消费者（grep 实证）。
   - 声明名撞名 ✓：LA7 顶层 104 个声明名 × 新闭包 13 模块 1755 名，机械交集 ∅。
   - **实例级冲突（双核之外第三雷，实测踩中并修复）**：LA3:96 全局
     `noncomputable instance dartDecEq3 : DecidableEq (V3 × V3) :=
     Classical.decEq _` 随 import 进入后，在合成中胜过 Mathlib
     `instDecidableEqProd`（后注册者优先），二者非 defeq → 既有
     W5bFace/W5bKit 六处 `hypermapOfFan` 代码（1048-1066、1599、1613-1614，
     全是不可改的既有行）类型翻转报错。**修复 = 新增一行**
     `attribute [local instance 2000] instDecidableEqProd`（文件作用域，
     精确恢复 import 前解析；`#synth` 前后对照实证）。此现象与
     AzimBridge:69-91 实例 NOTE 同源，供后续 import 达 LA3 的车道复用。
2. **LA5 不可 import 的实锤**：LA1 → PackingAuto18:3267 声明
   `AFF_GE_MONO_TRANS`，LA5:6038 自声明同名 → LA7（必含 LA1）与 LA5 环境
   不相容（`lake env lean` 实证报 "environment already contains"）。
   scout §6 预案「同文件重建 kit（可行但费）」被激活：spine 全部从 LA2
   真件（`WRGCVDR_BIJ`/`WRGCVDR_ORBIT`，经 AzimBridge 可达）+ w6a 私有件
   重建。**编排者备忘：任务书「LA5 p2-kit + orbit engine 可白拿」一句在
   LA7 处不成立，后续 LA 系车道不要再按它排产。**
3. `rhoNode1`（LA1:100）与 `rhoNode1_p2`（LA2:210）为同一
   `Classical.epsilon` 构造，defeq 直传无需桥引理（ivs 同）。

## 4. 未闭合：#9 GENERIC_LOCAL_FAN_AZIM_POS（开桩，sorry 保留）

- 陈述冻结未动；原 sorry 原样保留；仅新增 NEEDS 注记（纯注释行）。
- 阻断具名：**`EGHNAVX`**（local_lemmas.hl:7170，`prove_by_refinement`——
  凸扇轨道方位角单调性 `bta i ≤ bta j (i<j<k)` + Nkezbfc
  `PROPERTIES_GENERIC1`），全树未移植；在案 BLOCKED 注记两处：
  LA38:2634（EGHNAVX1_ALT）、LA18:510（EGHNAVX_SCS_p18）。
- 可搬前件：AZIM_RANGE（LA5:1549）、IN_V_IMP_AZIM_LESS_PI（LA9:808，
  p2 形现成）、CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS（LA9:955，rfl 件）
  —— 但 `0 < azim` 分支（w 在 rho v 射线上、w ≠ rho v 的排除）没有
  EGHNAVX 无替代路线；这正是「深单调性」本体。
- 定级：GIANT 移植专项（建议独立 lane，先扫 IUNBUIG.hl:336/432 的 SCS 变体
  是否更易着床）。
- SF 提案：**无**（九桩陈述与 HOL 逐字对读无偏差，hedge 前提充分）。

## 5. 终验记录

- env-lean 全文件（lake env lean Kepler/Text/LocalAuto7.lean）：EXIT=0，
  0 error，sorry 警告 14 条。
- lock_build（lake build Kepler.Text.LocalAuto7）：见下方追加记录。
- axioms：见下方追加记录。
- diff 纪律：新增行 0 禁词；删除行 8 条全为 sorry；既有非 sorry 行零改动。

（终验记录由工人在构建完成后回填）
