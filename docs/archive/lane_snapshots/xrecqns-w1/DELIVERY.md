# DELIVERY — 车道 xrecqns-w1（Deformation.XRECQNS 风扇迁移塔，波 1）

## 0. 一句话结论

LA17 `LocalAuto17.lean` 的整条 deformation 塔 **7/7 全闭**（含 `FAN7_SMALL_DEFORMATION_p17` 与 `XRECQNS_p17`），文件级 `sorry` 归零；关键绕行发现：`XRECQNS_p17` 原先假定的 LA2/LA6 外部依赖（`ALL_TO_THE_NONPARALLEL_PART_ALT` + LA6 三件）**已被 LA17 内自证的 image-fan kit 取代**，不再需要消费任何外部 sorry。公理面恰 `[propext, Classical.choice, Quot.sound]`。

## 1. 只读侦察：依赖闭包（从 `XRECQNS_p17` 出发，施工前状态）

| # | 件 | 位置（施工前） | 状态 | 处置 |
|---|---|---|---|---|
| 1 | `MINIMIZE_OVER_MEMBERS_p17` / `_OVER_2_p17` / `_OVER_STRONGER_p17` | LA17:1430/1460/1471 | 已闭 | 直接消费 |
| 2 | `lemma_1_p17` | LA17:1386 | 已闭 | 直接消费 |
| 3 | `GMLWKPK_p17` | LA17:1357 | sorry | **本波闭** |
| 4 | `GMLWKPK_ALT_p17` | LA17:1366 | sorry | **本波闭**（消费 #3） |
| 5 | `GMLWKPK_SIMPLE_p17` | LA17:1377 | sorry | **本波闭**（消费 #3 + 新几何引理） |
| 6 | `SEPARATE_CLOSED_CONES_p17` | LA17:1186 | sorry | **本波闭** |
| 7 | `lemma_2_p17` | LA17:1422 | sorry | **本波闭**（cross3 面积下界，无 LA6 依赖） |
| 8 | `FAN7_SMALL_DEFORMATION_p17` | LA17:1488 | sorry | **本波闭**（消费 #1,2,5,6,7） |
| 9 | `XRECQNS_p17` | LA17:1499 | sorry | **本波闭**（消费 #8 + 新 `w_xrq17_image_fan_data`） |

原先 b10/la14 侦察认为还需的外部件：

| 件 | 位置 | 施工前状态 | 本波结论 |
|---|---|---|---|
| LA2 `ALL_TO_THE_NONPARALLEL_PART_ALT` | `LocalAuto2.lean:1422` | sorry | **不再需要**：其 5 个 FAN 分量（covering/Graph/fan1/fan2/fan6）由 LA17 内新 kit `w_xrq17_image_fan_data` 直接自证 |
| LA6 `UPS_X_CONTS_FUNC` | `LocalAuto6.lean:1246` | sorry | **不在闭包内**（`w_xrq17_cross_norm_sq_continuousAt` 取代） |
| LA6 `CONTINUOUS_PRESERVE_COLLINEAR` | `LocalAuto6.lean:1270` | sorry | **不在闭包内**（同上 + `w_xrq17_not_collinear_of_cross_ne_zero`） |
| LA6 `EACH_ELM_PRESERVED_IMP_ALLL` | `LocalAuto6.lean:1304` | sorry | **不在闭包内**（MINIMIZE_over_E 直接取代） |

孪生件与桥（仍 open，非本波闭包）：

| 件 | 位置 | 状态 | 备注 |
|---|---|---|---|
| LA7 `GMLWKPK` / `GMLWKPK_ALT` / `GMLWKPK_SIMPLE` | `LocalAuto7.lean:1862/1871/1917` | sorry | 语句与 LA17 `_p17` 仅差 singleton 集渲染（`image (fun v => {v}) V` vs `{s | ∃ v∈V, s={v}}`，二者 definitional 相等）；本波未改 LA7。移植路径：复制 LA17 私助件块并改该渲染，或加 import 后用 LA17 公开 `_p17` 定理 `simpa`（LA7 不 import LA17，无环） |
| AzimBridge `dih2k_p4 ↔ Dih2k` | `AzimBridge.lean:1094`（REMAINING notes） | deferred | 实勘：**不是纯分量拷贝**。见 §5 缺口表 |
| B10 hypermap-iso kit（`BIJ_AND_MAP_COMM` / `NODE_EDGE_COMM_LEMMA` / `HYP_ISO_LEMMAA`） | `LocalAuto37.lean`（b10 未提交 diff） | 已证（b10） | 本波未触碰 |
| LA37 `XRECQNS_UPDATE_p37` | `LocalAuto37.lean:2649` | sorry | fan-transfer 前置（`XRECQNS_p17`）本波已解除；余 dih2k/localFan 桥 + hypermap 传输，见 §5 |

依赖闭包规模：**LA17 文件内 7 件（全部已闭）**；施工前 grep 的 LA17 10 处 `sorry` 命中中 3 处为注释，实际编码 7 处，本波全部消除。外部依赖：**0**。

## 2. 依赖序波单（实际执行）

1. 侦察 + standalone 验证路径（`lake env lean`，禁 `lake build`）。
2. `GMLWKPK_p17` → `GMLWKPK_ALT_p17` → 几何引理 `w_xrq17_inter_pair_proper_iff` → `GMLWKPK_SIMPLE_p17`。
3. `SEPARATE_CLOSED_CONES_p17`（infDist + 单位球切片紧性）。
4. `lemma_2_p17`（`‖cross3‖ ≤ ‖x‖‖y‖` + 面积下界；d = min(eC/4, min‖x‖‖y‖/2)）。
5. `FAN7_SMALL_DEFORMATION_p17`（uniform closeness / injectivity / Graph / zero-free / fan6 / 空交条件 → `GMLWKPK_SIMPLE`）。
6. `XRECQNS_p17`（`FAN7` + 新 `w_xrq17_image_fan_data` 提供其余 5 分量，绕开 LA2/LA6）。

## 3. 闭件表（逐件 + 公理面）

| 件 | 证明要点 | axioms |
|---|---|---|
| `GMLWKPK_p17` | fan7 ↔ 空/单点交条件；`Graph` 分类交 ≤1 点 | 标准三 |
| `GMLWKPK_ALT_p17` | 单点-边混合情形用 `affGe` 单调 + 空交条件 | 标准三 |
| `GMLWKPK_SIMPLE_p17` | 新几何引理 `w_xrq17_inter_pair_proper_iff`（平移 + 双射线坐标 + 非共线） | 标准三 |
| `SEPARATE_CLOSED_CONES_p17` | `Metric.infDist` 在紧切片取正最小 + 齐次缩放 + 双向取 min | 标准三 |
| `lemma_2_p17` | cross3 Lagrange 恒等式 + `cross3` 线性 + 面积下界 `C·max(a,b) ≤ ‖a x+b y‖` | 标准三 |
| `FAN7_SMALL_DEFORMATION_p17` | 有限性 + 一致连续性 + 4 类半径（injectivity/zero-free/fan6/empty-cone）+ `SEPARATE`×`lemma_1/2` 反证 | 标准三 |
| `XRECQNS_p17` | `FAN7`（fan7）+ `w_xrq17_image_fan_data`（covering/Graph/fan1/fan2/fan6） | 标准三 |

新增私助件：34 个 `w_xrq17_*`（全部 `private`，前缀合规）。新增 import：`Kepler.Text.TopologyFan`（仅提供 `mem_affGe_singleton_pair` / `mem_affGe_singleton` / `closed_aff_ge_1_2` / `closed_halfline_fan` 等公开引理；TopologyFan 不 import LA17，无环）。

## 4. 公理面

见 `logs/axioms.log`：7/7 均 `[propext, choice, Quot.sound]`。无 `sorryAx`、无自引入 `axiom`、无 `native_decide`。

## 5. B12 配方（`XRECQNS_UPDATE_p37`）

现状：`XRECQNS_UPDATE_p37` = `Deformation f V a b → LocalFan V E FF → ∃e>0, |t|<e → LocalFan (f·t '' V) (f·t '' E) (f·t '' FF)`。本波后其 fan-transfer 前置（`XRECQNS_p17`）已闭；剩余两块：

**(a) dih2k 编码桥（AzimBridge）——非一行，实勘缺口表**
- `Dih2k`（LA1:143，`[DecidableEq α]`，`Equiv.Perm` 幂）vs `dih2k_p4`（LA4:826，函数迭代 `f^[i]`，且 face 用 `face_p4`）。
- 可直接复用：`hasOrders_iff_hasOrders_p4`（已被 `localFan_p3.of_LocalFan` 使用）、`Dih2k_of_dih2k_p3` / `dih2k_p3_of_Dih2k`（AzimBridge:968/997）。
- 缺口 1：`face_p4 H p = orbitMap H.faceMap p`（p ∈ H.darts）。`face_p4` 含 `y ∈ H.darts` 约束；`orbitMap` 不含。需用 `Hypermap.faceMap_permutes`（darts 在 faceMap 下封闭）把 orbit 落回 darts。
- 缺口 2：`@`-explicit `dartDecEq3` vs `instDecidableEqProd` 实例钉死（AzimBridge §0/§7 注记）；B10 的 `@`-explicit projection pinning 经验可直接用。
- 估计 40–80 行；落地后再加 `localFan_p4 ↔ LocalFan`（LocalFan 还多一条 2-正则合取，见 (b)）。

**(b) LocalFan 传输（LA37）**
1. `FAN` 分量：`XRECQNS_p17`（本波已闭）给出 `FAN 0 (f·t '' V) (f·t '' E)`。
2. hypermap-face orbit：B10 kit `BIJ_AND_MAP_COMM` / `NODE_EDGE_COMM_LEMMA` / `HYP_ISO_LEMMAA`（b10 已证，`LocalAuto37.lean` 未提交 diff）。
3. `Dih2k` 传输：桥 (a) + `Set.BijOn` 下 `darts.card` / `orbitMap` / `hasOrders` 逐项搬运（`HYP_ISO_LEMMAA` 已封装主体）。
4. LocalFan 末合取 `∀ u ∈ V, (ee u E).ncard = 2`：对 `u' = f u t`，`ee u' E' = f·t '' (ee u E)`（`XRECQNS_p17` 的 `Set.InjOn` 可提供——建议把本波 FAN7 证明内的 injectivity 半径抽成公开引理，B12 直接用）。`ncard` 在 injective image 下保持。
5. 半径：`XRECQNS_p17` 的 e 与 injectivity 半径取 min；`LocalFan` 的 `∃x∈darts` 见证沿 `HYP_ISO_LEMMAA` 搬运。
6. 最后按 HOL `lunar_deform.hl:3073` 结构一行组装（HYP_ISO_LEMMAA + 上述桥）；**不改冻结语句**。

## 6. 交付物

- `kit-w1.diff`：仅 `lean/Kepler/Text/LocalAuto17.lean` 单文件，10 个 hunk；删行仅 7 条 `... := sorry` 尾行（语句正文逐字保留），加行 = `import Kepler.Text.TopologyFan` + 34 私助件 + 7 个证明体。
- `Work_LocalAuto17.lean`：施工后全文件（0 sorry，编译 EXIT:0）。
- `Work_GR.lean` / `Work_AR.lean`：GMLWKPK 三件、分析引理的独立草稿（过程留档）。
- `Work_AxiomCheck.lean` / `logs/axioms.log`：公理审计。
- `Evidence.md`：sha / apply-check / status / 编译日志摘要。

## 7. kit 与校验

- sha256(kit-w1.diff) = `8231a3ac6b5cf0642549d8e550b7656c99e878427e4b1c4555018c0a1247b3d8`
- 收工 HEAD = `4dd01ecb7f12339f6a8aef7e7b131216efb40f19`（开工时 3ed14a9，期间他车道提交推进）
- `git apply --check kit-w1.diff` @ 收工 HEAD：**PASS**
- LA17 base 文件 sha256 = `672b2e4b293379a7df793417aa08f0e60e45aa6a6ace820b3432a02e1289cd8b`（= HEAD 版本）

## 8. 主仓状态与风险

- 本车道对主仓 **零写入**：全程只在 `/tmp/xrecqns-w1/` 施工。开工 status：`M lean/Kepler/Text/LocalAuto37.lean`（他车道）；收工 status：`M lean/Kepler/Text/LocalAuto28.lean`（他车道），HEAD 亦被他车道推进（3ed14a9→4dd01ecb）。**本车道没有产生任何 tracked 改动**。
- 风险 1：并发车道若同时改 `LocalAuto17.lean`，kit 需重基（当前无冲突，apply-check PASS）。
- 风险 2：LA7 GMLWKPK 三件仍 sorry；若后续 LA7 塔需要，可在 LA17 侧把它们当“可一行消费”处理（语句 definitional 同型），但本波未做，避免跨文件依赖污染。
- 风险 3：dih2k 桥实为 40–80 行编码搬运，非 `rfl`；B12 已给缺口表，勿按“一行桥”估工。
- 预算：约 105 次工具调用 / ~2.3h（≤120 / 3h）；未用 `lake build` / `auto_gate` / 官方地图；standalone lean 并发 ≤3、`nice 19`。

## 9. 收工时刻补充

并发车道在收工期间持续提交（HEAD 3ed14a9 → 4dd01ecb → 2eddf62c）。最后复核：`git show HEAD:lean/Kepler/Text/LocalAuto17.lean` 仍为 base sha `672b2e4b...`，`git apply --check kit-w1.diff` 在 HEAD `2eddf62c` 上 **PASS**。本车道主仓写入为 0。
