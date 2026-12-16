# DELIVERY — 车道 `ejrcfjd-dw-CE-aug-w1`（LA35 EJRCFJD 根深水攻坚：C/E 槽口）

日期：2026-10-28。工作文件：`/tmp/la35split/lane_C/LA35Sfx31u.lean`
（= stack31u 12694–19076 逐字 + 10 行头，基线 6393 行；本波纯追加 `ce_block`
于 EOF）。后段行号 N ↔ stack31u 行号 N+12683。

## 0. 终态探针（诚实口径）

`probe.log`（本目录同存）：`cd /tmp/la35split/lane_C && LEAN_PATH=/tmp/la35split:$(cat
/tmp/leanpath.txt) nice -n 19 lean -M 12000 LA35Sfx31u.lean`。

- **EXIT = 0，error 数 = 0**（全部为既有栈/本块的 linter 警告，无新 error/warning
  级问题）。
- 新件 `#print axioms` 五行（终态实录，取自 probe.log）：
```
'Kepler.Text.diagNotEdge_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.rhoDartOfFaceMem_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.slotE_ofFaceMem_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.slotE_ofEE2_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.fan7AugSingletonKill_p35' depends on axioms: [propext, choice, Quot.sound]
```
- 新件零 sorry / admit / native_decide（终态文件 grep 零命中）；禁 `open Classical`
  未触；无 lake 子命令；主仓 tracked 零改动；未触 `LA35Pre.*` /
  `LA35Sfx31u.ORIG.lean` / 其他 `lane_*`；陈述冻结（基线 6393 行逐字不动，
  纯追加 572 行，总 6965 行）。

## 1. 交付清单（全部 `private theorem`，`Kepler.Text` 内，纯追加 563 行）

### PART R — `hdiag` 件（cardff-re-w1 `re_block.lean` 逐字移植 + 2 依赖）

| 件 | 形 | 说明 |
|---|---|---|
| `azimSpec_rayShift_p35` | `AzimSpec v w w1 w2 θ → AzimSpec v w w1 (v + c•(w2−v) + t•(w−v)) θ` | cardff4-w1 kit_fixed6 逐字 |
| `kchFFSubDart1_p35` | `LocalFan V E FF → FF ⊆ dart1OfFan V E` | stack34/cardff5 逐字 |
| `nodeOfFan_apply_p35` | `hypermapOfFan` 的 nodeMap = `nFanPair`（真 dart 层） | re_block 逐字 |
| `twoNbrOfDart_p35` | `x ∈ FF → 1 < (EE_p3 x.1 E).ncard` | `azimInFan ≤ π` 反证支 |
| `wedgeUnpack_p35` / `wedgeUnpackPair_p35` | 二邻 `wedge_in_fan_gt` 展开 | re_block 逐字 |
| `azimMidShift_p35` | 对角中点方位角 = 端点 `w` 方位角（ray-shift + AzimSpec） | re_block 逐字 |
| **`diagNotEdge_p35`** | **`({v, w} : Set V3) ∉ E`** | **根五前提直出**（hdiag 槽闭） |

### PART E — E 槽口（FacePlacement 条件下闭 + hEE2 全闭形）

| 件 | 形 |
|---|---|
| **`rhoDartOfFaceMem_p35`** | `(∃ X ∈ FF, X.1 = v) → (v, rhoNode1 FF v) ∈ FF`（ε_spec，无需唯一性） |
| **`slotE_ofFaceMem_p35`** | FacePlacement + `LocalFan` → `(v, ρv) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V`（hdV/hdW 槽口同件双用：hdW 取 `v := w`，E′ 同为 `E ∪ {{v,w}}`） |
| **`slotE_ofEE2_p35`** | `hEE2 + LocalFan + v ∈ V` → 同右（`lfVertKit_p35.1` 供面成员，**全闭形**） |

### PART C — junk-exclusion 件（hfan7new 的 V-单点支全闭）

| 件 | 形 |
|---|---|
| `affGePairRender_p35` | `x ∈ affGe {0} {v,w} → ∃ s t ≥ 0, x = s•v + t•w` |
| `affGeOneRender_p35` | `x ∈ affGe {0} {u} → ∃ r ≥ 0, x = r•u` |
| `affGtPairOfSums_p35` | `0 < s → 0 < t → x = s•v + t•w → x ∈ affGt {0} {v,w}` |
| `zeroMemConePair_p35` / `zeroMemConeOne_p35` / `affGeEmptySet_p35` | 锥代数：`0 ∈ cone`、`affGe {0} ∅ = {0}` |
| `coneOneSubsetConePair_p35` | `affGe {0} {v} ⊆ affGe {0} {v,w}` |
| **`noRayOfFaceTail_p35`** | `u` 是某 FF dart 的尾 → `u ∉ affGt {0} {v,w}`（楔轴 = u 射线，`wedgeMem_p35` 共线支直出） |
| `tailOfEdge_p35` | `{u,z} ∈ E → ∃ b, (u,b) ∈ FF`（`Dih2k` 覆盖 `dart1 = FF ∪ node '' FF`，node 像首坐标 = d.1） |
| `edgeOfVertex_p35` | `(EE_p3 u E).ncard = 2 → u 有边` |
| **`fan7AugSingletonKill_p35`** | **`u` 有边 → `affGe{0}{v,w} ∩ affGe{0}{u} = affGe{0}({v,w} ∩ {u})`**（hfan7new 的 e2 = {u} 支全闭：`u ∈ {v,w}` 支纯锥代数；`u ∉ {v,w}` 支 = 渲染 + 射线归位 `pmSameRayKill_p35` + `noRayOfFaceTail_p35` 楔排除） |

## 2. 装配用法（供总装波逐字取用）

```lean
-- hdiag（R）：
have hdiag := diagNotEdge_p35 hfan hv hw hwv hsub
-- E 槽口（hEE2 在手，如与 cardff 波组合）：
have hdV := slotE_ofEE2_p35 hfan.1 hEE2 hv     -- (v, ρv) ∈ dartsOfHyp_p3 (E∪{{v,w}}) V
have hdW := slotE_ofEE2_p35 hfan.1 hEE2 hw     -- hdW 同件 v := w
-- （无 hEE2 时：slotE_ofFaceMem_p35 hfan.1 hFacePlacement，hFacePlacement = ∃ X ∈ FF, X.1 = v）
-- hfan7new 单点支（C）：
have hsing := fan7AugSingletonKill_p35 hfan hv hw hu hwv huv huw hsub
  (edgeOfVertex_p35 (hEE2 u hu))
```

## 3. 重要发现：根五前提在 LA35 面上**不足以闭死 C/E 全槽**（诚实账）

三残余 **R-E1（FacePlacement）**、**R-C1（hcol）**、**R-C2（hfan7new 的 e2 ∈ E 支）**
共享同一根因：Lean `LocalFan`（渲染于 `Fan.hypermapOfFan`，dart 层 = 真 dart
`dart1OfFan`）不含 HOL `BIJ_BETWEEN_FF_AND_V`（WRGCVDR.hl:2548，HYP 层
node-双射，经 `FAN_IMP_BIJ_V_NODE_OF_HYP`）的内容——**V 中可以有不落 FF 面圈、
无边的 junk 顶点，五前提（含 hsub）对其无约束**：

- **R-E1**：junk `v`（无边、射线在扇内）时 `(v, ·) ∩ FF = ∅`，`rhoNode1 FF v` 是
  空谓词 ε（不可控垃圾）→ `hdV` 在该模型为假。凸棱锥 belt 模型（五前提全满足、
  加一个 junk 内点）即反例。HOL 里 `LOCAL_FAN_RHO_NODE_PROS`
  （local_lemmas.hl:69）由 node-双射直出 `(x, ρx) ∈ FF`，故 HOL 无此漏洞；
  LA35Pre W2 注记已点名「folding it into LocalFan is the HOL-faithful residual (W3a)」。
- **R-C1（hcol）**：junk `v`、`w = c•v`（`c ≠ 0,1`）：`Collinear {0,v,w}` 成立且
  `{v,w} ∉ E`；开锥 `affGt {0} {v,w}` = 开射线/直线 ∖ 0 ⊆ int C ⊆ 每个开面楔，
  hsub 仍满足 → hcol 假。（注意：**一旦 v 有边**，hcol 被本波 kit 杀死——
  `tailOfEdge_p35` 给 v 的面尾 dart，其楔以 v 射线为轴，`noRayOfFaceTail_p35`
  排除 v ∈ 开锥，而共线性给 v ∈ 开锥。缺的只是 hedge(v) 本身。）
- **R-C2（e2 ∈ E 支）**：`e2 = {y',y} ∈ E`、面 dart（真 dart 或 node 像，双
  orientation）、`cone°{v,w}` 被 hsub 楔排除（azim-0 平面论证），边界射线由
  fan7-旧单点 + hdiag 收口。定尺 ~150–250 行；本波预算内未启（见 §5 路线）。

**修复路线（给 root 签名波裁决）**：最小修复 = 根签名增 **hEE2**
（cardff 波 EQ master `cardFF_EQ_main_p35` 已带 hEE2 前提，先例在栈）：
- E 槽口立闭（`slotE_ofEE2_p35`，本波已 banked）；
- 单点支立闭（`edgeOfVertex_p35` + `fan7AugSingletonKill_p35`，已 banked）；
- hcol 减为「hedge(v) + 共线 → 矛盾」，用本波 kit 即闭（见 R-C1 括注，~35 行）；
- e2 ∈ E 支按 §3 路线独立定尺。
若不加 hEE2，则 FacePlacement/hedge 必须由 hsub 的半圆几何导出（HOL 无此需求，
无逐字路线； = 新几何波）。

## 4. 每件实际消费的前提（brief 要求的列明）

| 件 | 消费 |
|---|---|
| `azimSpec_rayShift_p35` | 无（AzimSpec 定义件） |
| `kchFFSubDart1_p35` | `LocalFan`（hypermapOfFan + 面轨道置换性） |
| `nodeOfFan_apply_p35` | `Fan.FAN x V E` |
| `twoNbrOfDart_p35` | `ConvexLocalFan` 第二合取支（`azimInFan ≤ π`） |
| `wedgeUnpack_p35`/`Pair` | `1 < ncard (EE tail E)` |
| `azimMidShift_p35` | 非退化（azimSpec_exists/eq_of_spec + azim_self） |
| `diagNotEdge_p35` | **根五前提**（`ConvexLocalFan`、`v,w ∈ V`、`v ≠ w`、`hsub`） |
| `rhoDartOfFaceMem_p35` | 无（纯 ε 性质） |
| `slotE_ofFaceMem_p35` | `LocalFan` + FacePlacement |
| `slotE_ofEE2_p35` | `LocalFan` + hEE2 + `v ∈ V` |
| 渲染/锥代数六件 | 无（纯 Affsign/witness） |
| `noRayOfFaceTail_p35` | **根五前提**（经 hsub + ConvexLocalFan） |
| `tailOfEdge_p35` | `LocalFan` + 边 |
| `edgeOfVertex_p35` | hEE2（单点） |
| `fan7AugSingletonKill_p35` | **根五前提** + `u ≠ v, u ≠ w` + `hedge(u)` |

## 5. 预算口径（系统 2× 自报）

- 工具调用（Bash/检索/编辑）：~95；墙钟 ~135 min（自报口径 ~270，超 2h——
  探针单轮 ~5–6 min × 7 轮为主因，按纪律提前收尾于本轮 clean）。
- kit 交付如上；`e2 ∈ E` 支（R-C2）与 FacePlacement/hcol 的 hEE2-依赖
  说明已入 §3/§4，供下一波直接执行。
