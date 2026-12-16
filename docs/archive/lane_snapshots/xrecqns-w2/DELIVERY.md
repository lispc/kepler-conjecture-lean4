# DELIVERY — 车道 xrecqns-w2（XRECQNS 收口波 B12）

## 0. 一句话结论

`XRECQNS_UPDATE_p37` **已闭**（公理面恰 `[propext, Classical.choice, Quot.sound]`），LA37 own-sorry **7 → 6**；dih2k 编码桥（`face_p4 = orbitMap` / `dih2k_p4 ↔ Dih2k` / `localFan_p4` 正向）在 AzimBridge §9 落成，四件均标准三。la14 `ZLZTHIC_p14` 的 `ConvexLocalFan` 中 `LocalFan` 分量自此可由一行消费（加 `import Kepler.Text.LocalAuto37`）。

## 1. dih2k 编码桥（AzimBridge，`lean/Kepler/Text/AzimBridge.lean` §9）

实勘结论（与 w1 配方一致，非一行/rfl）：`face_p4`/`dih2k_p4`/`hyp_p4`/`localFan_p4`/`Fan.hypermapOfFan` 的 `DecidableEq` **不是定义形参**，而在定义体内烘死为 Mathlib 的 `instDecidableEqProd`（`#check @face_p4` 无实例参数，LocalAuto4 不 import LA3）。因此桥接**不需要** `@`-钉死 `_p4` 定义本身；只有 `Hypermap` 投影仍需 `@`-显式（本文件合成表偏好 `dartDecEq3`，§0 注记）。

| 件 | 行数 | 内容 | axioms |
|---|---|---|---|
| `face_p4_eq_orbitMap` | ~14 | `face_p4 H p = orbitMap H.faceMap p`（`p ∈ H.darts`；`y ∈ darts` 一支由 `faceMap_permutes.pow_apply_mem` 回填） | 标准三 |
| `dih2k_p4_iff_Dih2k` | ~28 | 双向；face-union 等式按对称性翻转，orders 走 `hasOrders_iff_hasOrders_p4` | 标准三 |
| `hyp_p4_of_fan` | ~5 | `FAN` 下 `hyp_p4 x V E = Fan.hypermapOfFan x V E hfan`（`dif_pos`） | 标准三 |
| `localFan_p4_of_LocalFan` | ~14 | 注册表 → `_p4` 正向（丢弃 α2 2-正则合取） | 标准三 |

反向 `localFan_p4 → LocalFan` **不可**由 `_p4` 数据单独闭（α2 合取对 `hyp_p4` 不可见；LA36 α2-W2 反例）。诚实形式需加 `V ⊆ ⋃₀ E`，再走 `localFan_p4 → localFan_p3 → LocalFan`（AzimBridge 已有 `localFanEquiv_p35`）。已写入 §7 REMAINING 注记（本波唯一删改面，见 §5）。

`hasOrders_p4 ↔ HasOrders` 双向早已存在（`AzimBridge.lean:169 hasOrders_iff_hasOrders_p4`），本波未重写，直接消费。

## 2. `XRECQNS_UPDATE_p37` 传输表（LA37）

定理位置不变（`LocalAuto37.lean:2719` 起，statement 逐字未动）。半径 = `min (XRECQNS_p17 的 efan) (w_b12_inj_window 的 einj)`；`t` 满足 `|t| < min` 后 `-efan < t < efan` 由 `linarith` 给出。

| LocalFan 分量 | 传输手段 |
|---|---|
| `FAN 0 V' E'` | `XRECQNS_p17`（LA17 正本，新 import；见 §3） |
| 注入窗口 `Set.BijOn (f·t) V V'` | 私助件 `w_b12_inj_window`：成对 `t=0` 分离（连续性 + `f v 0 = v`）+ `V × V` 有限最小值（`Finset.exists_min_image`）；再 `INJ_IMP_BIJ_IMAGE_p37` |
| dart 双射 + face 交换 | B10 `w5cB10_bij_and_map_comm`（`hno`/`hno'` 把 `dartsOfHyp_p4` 化到 `dart1OfFan`） |
| `hypIso_p37` | B10 `HYP_ISO_LEMMAA_p37` |
| `FF' = orbitMap H'.faceMap x'` | B10 `IMAGE_FACE_F_p37`（`H.face = orbitMap` defeq） |
| `Dih2k H' FF'.ncard` | 私助件 `w_b12_dih2k_p37_iff_Dih2k` + `HYP_ISO_DIH2K_PRESERVED_p37`；`k` 的搬运用 `Set.InjOn.ncard_image` + dart BijOn 的 `InjOn`（`FF ⊆ darts`） |
| α2 `∀ u' ∈ V', (ee u' E').ncard = 2` | `w5cB10_EE_image`（邻集 `EE_p4 (g u) E' = g '' EE_p4 u E`）+ `hbij` 在 `EE_p4 u E ⊆ V` 上的单射 + 源侧 `h2reg` |

新增 import：`import Kepler.Text.LocalAuto17`（LA17 只 import LocalAuto1/Fan/TopologyFan/Mathlib，不 import LA37/AzimBridge，**无环**）。LA37 的 `attribute [-instance] dartDecEq2 dartDecEq3` 在 import 之后生效，不改变 LA17 内容。

## 3. 闭件表

| 件 | 位置 | 状态 | 公理面 |
|---|---|---|---|
| `XRECQNS_UPDATE_p37` | LA37（改后 :2719） | **闭**（原 own-sorry） | `[propext, Classical.choice, Quot.sound]` |
| `face_p4_eq_orbitMap` | AzimBridge §9 | 新增闭件 | 标准三 |
| `dih2k_p4_iff_Dih2k` | AzimBridge §9 | 新增闭件 | 标准三 |
| `hyp_p4_of_fan` | AzimBridge §9 | 新增闭件 | 标准三 |
| `localFan_p4_of_LocalFan` | AzimBridge §9 | 新增闭件 | 标准三 |
| `w_b12_dih2k_p37_iff_Dih2k` | LA37（private） | 新增私助件 | 标准三（经主件） |
| `w_b12_inj_window` | LA37（private） | 新增私助件 | 标准三（经主件） |

公理面原文（`logs/axioms_la37.log`、`logs/axioms_azim.log`）：
```
'Kepler.Text.XRECQNS_UPDATE_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.face_p4_eq_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.dih2k_p4_iff_Dih2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hyp_p4_of_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.localFan_p4_of_LocalFan' depends on axioms: [propext, Classical.choice, Quot.sound]
```
LA37 own-sorry：HEAD 7 条（`:845/:854/:1628/:2654/:3312/:3337/:3365`）→ 改后 6 条（`:846/:855/:1629/:3462/:3487/:3515`，行号随插入偏移）。无 sorry 搬移。

## 4. la14 主箭（波 8）接口注记

`ZLZTHIC_p14`（`lean/Kepler/Text/LocalAuto14.lean:3889-3900`）结论 = `ConvexLocalFan (f·t '' V) ... ∧ Generic ...`。

**已解锁**：`ConvexLocalFan = LocalFan ∧ (∀ x ∈ FF, azimInFan x E ≤ π ∧ V ⊆ wedgeInFanGe x E)`。其中 `LocalFan` 分量现直接由 `XRECQNS_UPDATE_p37` 提供（`|t| < e` 与 `-e < t ∧ t < e` 互换即可），波 8 只需给 LA14 加 `import Kepler.Text.LocalAuto37`（LA37 不 import LA14，无环）。

**剩余阻塞清单**（本波实测定位）：
1. **LA6 四件 sorry**（LA14 未直接引用，属 zlz 证明体才能展开的外部巨人；坐标 = LA6 HEAD 行号）：
   - `LOCAL_FAN_IVS_IN_V`（:886）——**可用 LA5 `LOCAL_FAN_ITER_RHO_NODE_IN_V`（:1239）+ LA6 `ITER_CARD_MINUS1_EQ_IVS_RN1` 收口（约 8 行：照抄紧邻的 `LOCAL_FAN_RHO_NODE_IVS`（:866）的 `hivs` 技巧，非字面 1 行）**；
   - `UPS_X_CONTS_FUNC`（:1236）、`CONTINUOUS_PRESERVE_COLLINEAR`（:1244）、`EACH_ELM_PRESERVED_IMP_ALLL`（:1251）——真巨人，需独立分析件。
2. **边界巨人**：编排者指认的 612 行边界链；Lean 侧陈述-only 位点 = `zlz_wedge_boundary_p14`（LA14:3874-3886）。
3. **LA14 own-sorry 16 条**（zlz 链）：`ybt_inj_p14`(:1524)、`YBTASCZ1/2/3_p14`(:1643/:1653/:1663)、`KCZXLLE(_SYM)_p14`(:1674/:1685)、`zlz_reduction_p14`(:2892)、`zlz_azim_p14`(:2920)、`zlz_wedge_refl_p14`(:3159)、`zlz_wedge_open_p14`(:3171)、`XIV_DEFORMATION_p14`(:3224)、`XIV_ECAU_p14`(:3248)、`coplanar_cross_scale_p14`(:3475)、`XIV_ECAU_BACK_p14`(:3848)、`zlz_wedge_boundary_p14`(:3874)、`ZLZTHIC_p14`(:3890)。`zlz_reduction_p14` 的假设面（h5/h6/h7）已把 `XIV_ECAU_BACK`/`zlz_wedge_boundary`/`zlz_azim` 的结论显式参数化，波 8 按「先巨人、后 reduction、最后 ZLZTHIC」装配。

波 8 建议序：`XRECQNS_UPDATE_p37` 接入 → `zlz_generic_p14`/`zlz_azim_p14`（LA14 内已有连续性 kit，w5cA3）→ `zlz_wedge_boundary_p14`（612 行边界巨人）→ `XIV_ECAU_BACK_p14` → `zlz_reduction_p14` → `ZLZTHIC_p14`；LA6 四件并行或先行（`LOCAL_FAN_IVS_IN_V` 最低成本）。

## 5. kit 与删除面

- 文件：`kit-b12.diff`（2 文件分区，`--- base/...` / `+++ new/...`，`git apply -p1` 可用）
- sha256 = `e1a2a975ce9bb3c19ae2fc9f1fc3b10f7a23d8f37f1d6d412d165c0ec737a13b`
- `git apply --check -p1` @ HEAD `f05bc1e7`：**PASS**（开工 HEAD `fc0788fd`，期间他车道推进两次）
- diffstat：`AzimBridge.lean +96/−4`，`LocalAuto37.lean +151/−9`
- 删除面逐行：
  - AzimBridge：仅 §7 REMAINING 注记 4 行（过时「deferred」表述，改为已闭 + 反向条件）；
  - LA37：`XRECQNS_UPDATE` 的过时 doc-comment 7 行 + `:= sorry` 1 行 + 过时 `-- DISCHARGES` 注记 1 行。
  - **无其他删行；公开 theorem 的 statement 行逐字未动**（diff 中为上下文行）。
- 新增私助件均 `w_b12_*` 前缀（LA37 `w_b12_dih2k_p37_iff_Dih2k` / `w_b12_inj_window`）；AzimBridge 新增件为公开命名（与 LA36 `_p36` 系列不重名）。

## 6. 主仓状态与预算

- 本车道对主仓 **零写入**：全部施工在 `/tmp/xrecqns-w2/`。开工 `git status --porcelain` = ` M lean/Kepler/Text/LocalAuto34.lean`（他车道），收工同（他车道 LocalAuto34 仍在改；HEAD 被他车道从 `fc0788fd` 推进到 `f05bc1e7`）。本车道未产生任何 tracked 改动或 untracked 文件。
- 编译：standalone `lake env lean` 单进程串行、`nice 19`、未用 `lake build` / `auto_gate` / 官方地图；LA37 5 轮（前 3 轮为签名/API 修正）、AzimBridge 2 轮、公理面 2 轮、探针 2 轮。
- 预算：约 45 次工具调用 / ~50 分钟（≤120 / 3h）。

## 7. 风险

1. **import 增量**：LA37 新增 `import Kepler.Text.LocalAuto17` 使 LA37 的依赖闭包变大（LA17 已 0 sorry、标准三）；全库重编时 LA17 的 olean 必须先于 LA37 生成（lake DAG 自动处理）。若编排者不希望跨文件依赖，替代方案是把 `XRECQNS_p17` 的 34 条 `w_xrq17_*` 私助件整块搬入 LA37（不推荐，违反「禁 sorry 搬移」精神且体量大）。
2. **`dih2k_p4 ↔ Dih2k` 的实例前提**：桥仅在 `instDecidableEqProd` 上成立（定义体烘死），若未来 LocalAuto4 改 import LA3 则需重做；当前与 LA4/LA36 实测一致。
3. **反向 `localFan_p4 → LocalFan` 未闭**（需 `V ⊆ ⋃₀ E`）；若下游硬要无条件反向，属 HOL 语义不允许（α2 不可见），应走 LA36 的 `localFan_p4 → localFan_p3` 路线。
4. **并发**：HEAD 已推进到 `f05bc1e7`；本 kit 的 base 恰为 `f05bc1e7` 两文件，apply-check PASS。若再推进且触及 AzimBridge/LA37，需重生 base 后复核。
