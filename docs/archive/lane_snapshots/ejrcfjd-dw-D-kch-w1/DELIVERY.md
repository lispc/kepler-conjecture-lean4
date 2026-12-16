# DELIVERY — 车道 `ejrcfjd-dw-D-kch-w1`（W4 装配 KCHMAMG 槽 hkchU/hkchW 供出）

- 日期：2026-10-31
- 基底：`/tmp/la35split/lane_D/LA35Sfx31u.lean`（= stack31u 12694–19076 逐字
  + 10 行头，`import LA35Pre` 接力前段 olean；后段行 N ↔ stack31u N+12683）
- 终态：同文件 **6596 行** = 基线 6393 + 纯追加块 `:6394–6596`（203 行）。
  EOF 仍在 `namespace Kepler.Text` 内；既有行零改动（单 hunk `@@ -6391,3
  +6391,206 @@` 纯文末追加为证）。
- 块源：终态副本 `LA35Sfx31u.final.lean` 的 `:6394–6596`（本目录）。

## 0. 结论（一句话）

**两只 kch 槽以 ∃e 形真证供出**：`dwDkchSlotU_p35` /
`dwDkchSlotW_p35` / `dwDkchPair_p35`（public）——接口前提下重建切片供给链
（与装配体 U/W 半扇逐字同款），`KCHMAMG_thm_p35` 结论体与槽体
`W4AsmKchSlot_p35` 逐字对齐、轴 `e` 从 `A`-存在式提升即槽（纯重打包，
零几何）；**切片 `hplane`/`hint` 两残余以显式 premise 承入**（根前提不可
导，缺口已定尺并附路 (ii) 条件件），零 sorry，6/6 标准三。

## 1. 新件清单（5 件全 public；行号 = 终态行号）

| # | 件 | 行 | 形态 |
|---|---|---|---|
| 1 | `dwDhplaneOfCircular_p35` | :6434 | **路 (ii) 条件件（Circular 槽形）**：原扇 `ConvexLocalFan V E FF` + `hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2` + `Circular V E` ⟹ `VPLANE_OF_CIRCULAR_p35` 得 `P ⊇ V`，切片顶点集 `vPrime_p3 V fv ⊆ V` 逐字收窄 = 切片 hplane。 |
| 2 | `dwDhplaneOfDartCross_p35` | :6451 | **路 (ii) 条件件（dart 交叉形）**：同上，`VPLANE_OF_DART_CROSS_p35`（HOL `LOFA_V_SUBSET_AFF_HULL` 逐字前提面：面 dart + 楔内开交叉 + `u ∈ V`）的切片 hplane 收窄版。 |
| 3 | `dwDkchSlotU_p35` | :6470 | **kch 槽 U 面（∃e 形）**：接口前提 → 切片供给链（`FACE_CYCLE_PARAM_p35` → `w4rSliceHypermap_p35` → `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` → `localFanLA1ofP3Slice_p35` + `w4pEE2OfSlice_p35`，装配体 U 半扇逐字）→ `KCHMAMG_thm_p35` → 结论体对齐槽体、轴提出。 |
| 4 | `dwDkchSlotW_p35` | :6519 | **kch 槽 W 面（∃e 形）**：换序桥（`Set.pair_comm`，装配体 W 半扇逐字）+ 同一管线 + 同一重打包。 |
| 5 | `dwDkchPair_p35` | :6584 | **双面合装（装配对接形）**：`∃ eU eW, 槽U eU ∧ 槽W eW` 一次供出。 |

## 2. 轴 `e` 的定义（F 车道对接说明）

轴**不由本车道显式构造**，而是 `KCHMAMG_thm_p35`（:216）结论体第三层
`∃ e : V3, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧ cyclicSet_p3 V′ 0 e ∧ quad` 中的存在
量——即 KCHMAMG 平面-循环包对切片平面 `A` 选出的法向轴。槽定理把它提升
为最外层存在量：`∃ eU, W4AsmKchSlot_p35 V (E ∪ {{v, w}}) fvU eU`。槽内
自洽性（`cyclicSet`/`quad`/⊥A 三支同轴）由 `KCHMAMG_thm_p35` 本体保证。
F 车道取向件以同一 `e` 陈述 hsgn（`0 < (e × p.1) ⬝ p.2`）；对接 =
`obtain ⟨eU, eW, hkchU, hkchW⟩ := dwDkchPair_p35 …` 后四项逐字喂
`EJRCFJD_W4_ASSEMBLY_p35`。

对接桥（根五前提 + 其余槽位到位后的装配消费形）：

```lean
obtain ⟨eU, eW, hkchU, hkchW⟩ :=
  dwDkchPair_p35 V E FF v w HS hHS hfanAug hdV hdW hstepU hvisitU
    hstepW hvisitW hplaneU hintU hplaneW hintW
exact EJRCFJD_W4_ASSEMBLY_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
  hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW hdUU hdWU hdUW hdWW
  hsgnUU hsgnWU hsgnUW hsgnWW hsplitU hsplitW
```

（`hplaneU/hintU/hplaneW/hintW` = §3 残余 premise；F 车道 hsgn 以同轴
`eU`/`eW` 定型，即以 `hkchU/hkchW` 的拆包轴为前提。）

## 3. 接口前提清单（实际用到 / 残余）

`dwDkchSlotU_p35` 实际消费（W 面对称）：

| 前提 | 形 | 来源 |
|---|---|---|
| `HS`/`hHS` | `IsHypE_p35 V (E ∪ {{v, w}}) HS` | A 车道（缺口 A） |
| `hfanAug` | `Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}})` | C 车道（缺口 C）；其 `⋃₀E′ ⊆ V`/`Graph`/`V.Finite` 分量供 `hVE`/`hgraph`/`hfinG` |
| `hdV` | `(v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V` | E 车道（缺口 E） |
| `hstepU`/`hvisitU` | 面级 ff-步 / fst-单射（装配签名形逐字） | B 车道（缺口 B） |
| **残余 `hplaneU`** | `∃ P, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ vPrime_p3 V fvU ⊆ P` | **本车道承入**（§4） |
| **残余 `hintU`** | `∀ z ∈ vPrime_p3 V fvU, interiorAngle1 (0:V3) fvU z = Real.pi` | **本车道承入**（§4） |

**未用**：根五前提 `hfan`/`hv`/`hw`/`hwv`/`hsub`（重打包层不需要；保留在
根体供其他槽），`hdiag`（`{v, w} ∉ E`，cardff-re 件——本波两条残余路均
未消费到它）。

## 4. 诚实账：两残余为何承入 + 路径验证结论

**hplane（切片顶点落过 0 平面）**：
- 路 (i)（`VPLANE_OF_CIRCULAR_p35` :5651 对切片用）：首参需**切片**
  `ConvexLocalFan` = 装配骨架结论本身，鸡生蛋——确认。
- 路 (ii)（对原扇用）：**验证为条件真、前提缺口在根外**。已证条件件
  `dwDhplaneOfCircular_p35`/`dwDhplaneOfDartCross_p35`：原扇二邻居计数
  `hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2` + `Circular V E`（或 dart 交叉
  见证）即得 `P ⊇ V ⊇ vPrime fvU`。缺口不在根前提面：`FAN`/`ConvexLocalFan`
  的合取支不含二邻居计数（扇图允许额外弦；栈内二邻居计数只在切片载体
  `w4pEE2OfSlice_p35` 与 KCHMAMG/KOMWBWC 世界成立），`Circular` 的楔内开
  交叉见证同为根外几何。故残余以 premise 承入。
- 后续路线（未入本波）：若上二前提由专门车道供出（估 300–600 行，
  `hEE2`-原扇本质上是「面 dart 尾二邻居」级内容，参照 cardff-re
  `twoNbrOfDart_p35` 的 `azimInFan ≤ π` 路线需逐 dart 尾枚举 + fan7），
  切片 hplane 即由条件件闭合。

**hint（切片内角平角）**：`w4pHintOfOZSlice_p35`（:4554）首参即**切片**
`ConvexLocalFan`（鸡生蛋），OZ 见证束 `hOZ` 须在切片扇世界收集——与
w4splice DELIVERY §5 缺口 D 的判断一致且更紧（该 DELIVERY 只记 `hOZ`
残差；实际连消费件都需切片凸性）。故以 premise 承入。后续路线：原扇
KCHMAMG 实例 + 内点 `ρ`/`ι` 迁移（内点处 `rhoNode1 fvU z = rhoNode1 FF z`
等三恒等式 + `azimCycle` 对子集的 ε-最小遗传），或三元 azim_cycle kit
（缺口 A）后在切片扇世界上 OZQVSFF 链；均未入本波预算。

**零 sorry**：追加块无 `sorry`/`admit`/`native_decide`/`open Classical`；
`grep -c "^\s*sorry\s*$"` 对终态 = 5（基线原位，零新增零位移）。

## 5. 编译证据（本目录）

- `probe.log`：终态全文件（6596 行）探针——**EXIT=0 / 0 error**，
  wall 9s（`lean -M 12000`，nice 19，串行）；warning 全部位于基线区域
  （最大行号 6152 = 基线 `W4AsmKchSlot_p35` 的 `E'` 未用 lint），追加块
  `:6394–6596` 零 lint。
- `axprobe.log`：抛弃副本（终态 + 6 行 `#print axioms`）——**EXIT=0**，
  6/6 标准三、零 `sorryAx`：

```
'Kepler.Text.dwDhplaneOfCircular_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.dwDhplaneOfDartCross_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.dwDkchSlotU_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.dwDkchSlotW_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.dwDkchPair_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.EJRCFJD_W4_ASSEMBLY_p35' depends on axioms: [propext, choice, Quot.sound]
```

- `kit-dw-D.diff`：单 hunk `@@ -6391,3 +6391,206 @@` 纯文末追加
  （`diff -u LA35Sfx31u.ORIG.lean 终态`；209 行）。

## 6. 纪律自报

- 主仓 tracked 零改动（草案只在 `/tmp/la35split/lane_D/` 与本快照区）；
  **lake 零调用**；`lean/.lake/` 未触；`LA35Pre.*`、
  `LA35Sfx31u.ORIG.lean`、其他 `lane_*` 未触。
- 探针串行单进程 nice 19，共 4 轮（首验、axioms 首验、终态复跑、axioms
  终版），每轮 ≤1 min；未触其他车道探针窗口。
- 新件零 `set_option`（无 maxHeartbeats 变更，无 profile 需求）；零新增
  warning。
- 陈述冻结：基线 6393 行字节未动（单 hunk 纯追加 + `diff` hunk 头为证）。
- **调用/墙钟自报（按 2× 估算）**：工具调用实测 ≈22 → 自报 **≈44/110**；
  墙钟实测 ≈55 min → 自报 **≈110 min / 2h**。预算内收尾。

## 7. 快照区清单（`$S = lane_snapshots/ejrcfjd-dw-D-kch-w1/`）

`LA35Sfx31u.final.lean`（终态 6596 行）、`kit-dw-D.diff`（单 hunk 纯追加）、
`probe.log`（终态探针 EXIT=0 / 0 error / wall 9s）、`axprobe.log`（6/6
标准三）、本 DELIVERY。
