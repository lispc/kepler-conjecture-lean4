# DELIVERY — 车道 `ejrcfjd-w4splice-w1`（W4 根骨架槽位收线 + hsgn 穿线装配）

- 日期：2026-10-31
- 基底：`/tmp/LA35_stack31t.lean`（18,586 行 / 5 根 sorry 原位；31t 编排者
  单体 58 s EXIT=0 零 error 血统）
- 工作副本：`/tmp/LA35_stack31u_w4.lean`（**18,858 行** = 31t + 纯追加 272 行
  `:18587–18858`，EOF 仍在 `namespace Kepler.Text` 内；**既有行零改动**——
  根 `EJRCFJD_p35` 陈述与 sorry 体（:6005–6014）一字未动）
- 块源文本：`w4splice-block.lean`（本目录）

## 0. 结论（一句话）

**根未闭合（诚实记账）：`EJRCFJD_p35` 的 6014 sorry 退场需要 6 类根级几何
缺口（§5 定尺 A–F），其中 `hsgn` 只是其一且不可由根前提导出（§4）；本波
交付 `EJRCFJD_W4_ASSEMBLY_p35`（public，标准三）——把 20 槽位中的
`hfinG`/`hgraph` 两槽用 `FAN` 分量真证回收、四支 `hnowrap` 槽经
`HNOWRAP_OF_KCHMAMG_p35`（monotrig2 主件，本波成为其首个消费者）以
`hsgn × 4` 真证重建，其余 14 槽逐字承入并附精确缺口定尺与一键替换形。**

sorry 计数：前 5 → 后 **5**（:3092/:6014/:7871/:7886/:7900 原位不变，零新增；
`grep -c "^\s*sorry\s*$"` 双向核实）。不得伪闭，未动根体。

## 1. 终态与 kit

- 终态 `/tmp/LA35_stack31u_w4.lean`：18,858 行 / 5 根 sorry 原位。
- kit：`kit-stack31t-w4splice.diff`（278 行；双前缀
  `--- a/LA35_stack31t.lean` / `+++ b/LA35_stack31u_w4.lean`；单 hunk
  `@@ -18584,3 +18584,275 @@` 纯追加）。
- **kit 四连自验全过**（新目录 `/tmp/w4splice_verify/work`，`/usr/bin/patch`）：
  1. cp 基座 + `patch -p1` 应用 → 成功无 .rej；
  2. `cmp` 被修补文件对终态 **IDENTICAL**；
  3. reverse（`patch -p1 -R`）后对基座 `cmp` **IDENTICAL**。
- 编译探针（串行、单进程、nice 19，`lean -M 24000`，共 5 轮）：
  - r1 终态全文件：**零 error**（199 warnings = 基线 198 + 1 新增，见 §6）；
  - r4 终态探针：**EXIT=0、0 error**（`w4splice-final.log`）；
  - r2/r3 axioms 探针两轮（抛弃副本 `/tmp/LA35_stack31u_w4ax.lean`，
    r4 版 **EXIT=0**，`w4splice-axioms-probe.log`）。

## 2. 本波新件（5 件；行号 = 终态行号）

| 件 | 行 | 形态 |
|---|---|---|
| `W4AsmKchSlot_p35` | :18617 | private def。**kch 槽去 `∃e` 形**：`W4RootKchSlot_p35 V E' fv` 逐字，轴 `e` 升为显式参数——`hsgn` 须对 KCHMAMG 选出的轴定型，故拆包。 |
| `W4AsmWindowSlot_p35` | :18635 | private def。**窗口槽 = `w4pWindowData_p35` 逐字去末合取支（`hnowrap`）+ 两根轨道供给**（`hrV : ∀ j < k, ρ j ∈ vPrime`、`hstep : ∀ i+1 < k, (ρ i, ρ (i+1)) ∈ fv`，`HNOWRAP_OF_KCHMAMG_p35` 的切片轨道前提）。 |
| `w4AsmKchPack_p35` | :18654 | private 定理。kch 槽重打包 `W4AsmKchSlot e → W4RootKchSlot`（同一轴进 `∃e`），喂根骨架。 |
| `w4AsmWindowPack_p35` | :18663 | private 定理。**hsgn 穿线点**：窗口槽 + `hsgn` + 面级供给（LA1 LocalFan 桥 / 两元计数 / kch 面 / 基 dart 载体）⟹ 整束 `w4pWindowData_p35`——末合取支由 `HNOWRAP_OF_KCHMAMG_p35` 真实供出（`hb0 : p.2 ≠ 0` 由束内 `¬ Collinear3 0 p.1 p.2` 现场导出，`Collinear.subset` + `collinear_pair`）。 |
| `EJRCFJD_W4_ASSEMBLY_p35` | :18709 | **public 主件：hsgn 穿线装配**。根签名逐字 9 参 + 残余槽位 ⟹ 根结论面逐字。体内：槽位回收（§3）→ 换序桥双面 → `FACE_CYCLE_PARAM_p35` / `w4rSliceHypermap_p35` / `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 双面（ROOT 体同款管线）→ `localFanLA1ofP3Slice_p35` + `w4pEE2OfSlice_p35` 面级供给 → 四窗口束经 `w4AsmWindowPack_p35` 重建 → `EJRCFJD_W4_ROOT_p35` 拼合收口。 |

## 3. ROOT 20 槽位逐槽来源（装配前提面 vs 根骨架前提面）

记 `fvU = HS.face (v, rhoNode1 FF v)`、`fvW = HS.face (w, rhoNode1 FF w)`。

| # | ROOT 槽位 | 装配处置 | 来源 / 实例化 |
|---|---|---|---|
| 1 | `HS` | **承入** | 缺口 A（§5） |
| 2 | `hHS : IsHypE_p35 V (E∪{{v,w}}) HS` | **承入** | 缺口 A |
| 3 | `hfinG : (dartsOfHyp_p3 (E∪{{v,w}}) V).Finite` | **✅ 真证回收** | `dartsOfHyp_finite_p35 hVE hfanAug.2.2.1.1`——`Kepler.Text.Fan.FAN` 的 `fan1 = V.Finite ∧ V ≠ ∅` 分量（Fan.lean:63）+ `hVE := hfanAug.1`。 |
| 4 | `hgraph : Kepler.Text.Fan.Graph (E∪{{v,w}})` | **✅ 真证回收** | `hfanAug.2.1`（FAN 第二分量直取）。 |
| 5 | `hfanAug : FAN 0 V (E∪{{v,w}})` | **承入** | 缺口 C（`PROVE_SLICING_FAN_p35` :13278 消费面就绪）。 |
| 6 | `hdV : (v, ρv) ∈ dartsOfHyp_p3 (E∪{{v,w}}) V` | **承入** | 缺口 E（`lfVertKit_p35` 路线需 `hEE2`，根无此前提）。 |
| 7 | `hdW` | **承入** | 缺口 E。 |
| 8 | `hstepU`（fvU 面 ff-步） | **承入** | 缺口 B（W5 件 `HALF_CIRCLE_STEP_p35` :15854 为 scs 世界）。 |
| 9 | `hvisitU`（fvU 面 fst-单射） | **承入** | 缺口 B（`HVISIT_HALF_CIRCLE_p35` :15496 同）。 |
| 10 | `hstepW`（fvW 面，`E∪{{w,v}}` 序） | **承入** | 缺口 B（w 面对称件）。 |
| 11 | `hvisitW` | **承入** | 缺口 B。 |
| 12 | `hkchU : W4RootKchSlot_p35 V (E∪{{v,w}}) fvU` | **承入（去 ∃e 形 `W4AsmKchSlot_p35 … eU`）+ 装配体重打包** | 缺口 D；装配体内 `w4AsmKchPack_p35 hkchU` 产 `hkchUp` 喂 ROOT；拆包件（`hintU/AU/…/eU/hcyU/hqU`）同时喂 HNOWRAP。 |
| 13 | `hkchW : W4RootKchSlot_p35 V (E∪{{w,v}}) fvW` | 同上（轴 `eW`） | 缺口 D。 |
| 14 | `hdUU : dU ∈ fvU ∧ w4pWindowData_p35 … dU` | **✅ 半回收**：`dU ∈ fvU` 承入；束去 `hnowrap`（`W4AsmWindowSlot_p35`）承入；`hnowrap` 由 `w4AsmWindowPack_p35 hdUU.2 hsgnUU hfanLU hEE2U hv0VU hplaneU hcyU hqU` 真证重建（`HNOWRAP_OF_KCHMAMG_p35` 消费 `hsgnUU`）。 | monotrig2 会师（缺口 = hsgn 本身 + 窗口束供出，§5）。 |
| 15 | `hdWU` | 同上（`hsgnWU`） | 同上。 |
| 16 | `hdUW`（fvW 面） | 同上（`hsgnUW`，W 面供给 `hfanLW/hEE2W/hplaneW/hcyW/hqW`） | 同上。 |
| 17 | `hdWW` | 同上（`hsgnWW`） | 同上。 |
| 18 | `hsplitU : W4RootSplitSlot_p35 V E (E∪{{v,w}}) FF fvU dU dW` | **承入**（逐字同形） | 缺口 F（消费件 `sliceEE_char_p35`/`SLICE_DARTS_*` 已在栈）。 |
| 19 | `hsplitW` | **承入** | 缺口 F。 |
| — | （新增）`eU eW : V3` | kch 轴显式化（`hsgn` 定型所需） | — |
| — | （新增）`hsgnUU/hsgnWU/hsgnUW/hsgnWW : 0 < (e × p.1) ⬝ p.2` | monotrig2 取向前提 ×4，逐字 `HNOWRAP_OF_KCHMAMG_p35` 形 | §4 |

装配前提面合计：根 9 参 + `HS hHS hfanAug hdV hdW hstepU hvisitU hstepW
hvisitW eU eW hkchU hkchW hdUU hdWU hdUW hdWW hsgnUU hsgnWU hsgnUW hsgnWW
hsplitU hsplitW`（4 只对角 dart `dU/dW/dU'/dW'` 保持隐参）。

## 4. hsgn 处置（取向前提）

- `hsgn : 0 < (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ (p.2 : Fin 3 → ℝ)`
  （= `0 < (e × p.1) ⬝ p.2`，逐字 `HNOWRAP_OF_KCHMAMG_p35` :17551 前提形）
  以四支显式前提穿过装配：U 面两只对角 dart 对 `eU`、W 面两只对 `eW`。
- **不可由根前提导出**（故不闭根、以 hsgn 交付）：轴 `e` 是 `KCHMAMG_thm_p35`
  (:12899) 结论里的存在量；`e → -e` 翻转会把 `hq` 槽的
  `azim 0 e v (ρv) < π` 四合取变号（azim 沿反轴取补），KCHMAMG 输出面并
  不固定 `det[e, v, w]` 的符号——s0<0 支正是 monotrig2 显式记账的镜像残差，
  由并行车道 `ejrcfjd-s0mirror-w1` 产出 `HNOWRAP_OF_KCHMAMG_ALL_p35`（同
  陈述去 hsgn）。
- **ALL 版一行替换形**（s0mirror 落地后）：在 `w4AsmWindowPack_p35` 内把
  `HNOWRAP_OF_KCHMAMG_p35 (V:=V) … hsgn`
  改为 `HNOWRAP_OF_KCHMAMG_ALL_p35 (V:=V) …`（删 `hsgn` 实参），并删装配
  签名的 `hsgnUU/hsgnWU/hsgnUW/hsgnWW` 四前提及 `w4AsmWindowPack_p35` 的
  `hsgn` 参与四处传参——**其余零改动**（`w4pWindowData_p35` 重建面与根骨架
  调用完全不变）。

## 5. 根闭合判定与残余缺口定尺（诚实账）

**根未闭合。** `EJRCFJD_p35` 从根 9 参出发填满 ROOT 20 槽还需以下六类根级
内容（均已定尺，非本波预算可及；禁止 sorry 伪闭，根体一字未动）：

- **缺口 A（HS/hHS，增广载体超图见证）**：`HS_EXISTS_p35` (:9820) 的
  `hEE2 : ∀ u ∈ V, (EE_p3 u (E∪{{v,w}})).ncard = 2` 前提在预期应用里**为假**
  （对角端点 `v` 处 `EE = {ρv, ιv, w}` 三元）。需「3 元 azim_cycle kit」版
  HS_EXISTS：环表本身有 `sigmaTable3_p35` (:13665，banked)，残差 = 三元
  dart 集上的 nn/ff BijOn（`nnMaps/nnInjOn/nnInvol` 同族）+ `comp_eq_one`
  重付。估 200–400 行。
- **缺口 B（hstep/hvisit ×双面）**：W5 排除件全是 scs 世界
  （`s s' s'' : ScsV39` + vv 窗口参数化 `F_PRIME_EQ_F_vv_p35`）；抽象根处
  = HOL chapter 2（`LOOP_SET_DETER_FIRTS_ELMS` 族，ll:3100–3160）的抽象级
  渲染 + w 面对称化小波。估 300–600 行。
- **缺口 C（hfanAug）**：`PROVE_SLICING_FAN_p35` 五分量迁移件就绪，残差 =
  从根 `hsub` 供 `hcol : ¬ Collinear ℝ (insert 0 {v,w})` 与 `hfan7new`
  （= HOL `PROVE_THE_SLICE_ASSUMPTION` + FAN7 楔几何，根块头 residual (1)）。
  估 150–300 行。
- **缺口 D（hkchU/hkchW）**：装配式四参全部就绪——
  `KCHMAMG_thm_p35 (localFanLA1ofP3Slice_p35 hlf hparam.1)
  (w4pEE2OfSlice_p35 hsub hparam hfin) hplane hint`（前两参装配体内现成）；
  残差 = `hplane`/`hint` 的根级供出：`VPLANE_OF_CIRCULAR_p35` (:18334) 需
  **切片** `ConvexLocalFan`（= 骨架结论本身，鸡生蛋）+ 切片 `Circular`；
  `w4pHintOfOZSlice_p35` (:17237) 需逐点 OZ 见证束 `hOZ`。两条路线都需要
  hsub/OZ 轨道几何（注意：hkch 槽在 `EJRCFJD_W4_SKELETON_p35` 体内**不被
  消费**——类型对齐承入，故缺口 D 不阻塞根结论，只阻塞 kch 槽的 banked
  填充）。估 200–400 行。
- **缺口 E（hdV/hdW）**：扇圈顶点事实 `{v, ρv} ∈ E`；banked
  `lfVertKit_p35` 路线消费 `hEE2`（根前提无）。估 50–100 行。
- **缺口 F（hsplitU/hsplitW）**：对角 dart 直取两支 + 非对角 dart 右支
  （`p ∈ FF` + 双两元 EE 面）；消费件 `sliceEE_char_p35`(:13684)/
  `SLICE_DARTS_COVER_p35`(:14955) 已在栈，残差 = W3a sector-placement 的
  根级供出。估 100–200 行。
- **hsgn ×4**：§4（s0mirror 车道）。

## 6. 一键替换形（根体 :6014；待 §5 全部落地后）

```lean
  exact EJRCFJD_W4_ASSEMBLY_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
    hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW
    hdUU hdWU hdUW hdWW hsgnUU hsgnWU hsgnUW hsgnWW hsplitU hsplitW
```

（四只隐参 dart `dU/dW/dU'/dW'` 由窗口槽面成员合成；合成失败则
`(dU := …)` 钉死。根陈述逐字不动，仅换 :6014 `sorry` 行；closed 后
sorry 5→4，`#print axioms Kepler.Text.EJRCFJD_p35` 应为标准三。）

## 7. axioms 实测（round-4 探针，`/tmp/LA35_stack31u_w4ax.lean`，EXIT=0）

```
'Kepler.Text.EJRCFJD_W4_ASSEMBLY_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31u_w4ax.0.Kepler.Text.w4AsmWindowPack_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31u_w4ax.0.Kepler.Text.w4AsmKchPack_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31u_w4ax.0.Kepler.Text.EJRCFJD_W4_ROOT_p35' depends on axioms: [propext, choice, Quot.sound]
```

- 装配全依赖树零 `sorryAx`（根骨架与其下 banked 件一并过标准三）。
- r1/r3 探针的两轮废弃（r3 的 `«…»` 引用形对 mangled 私有名 unknown
  constant；r4 改同文件裸名通过）——均抛弃副本，未入快照链。

## 8. 纪律自报

- **主仓 tracked 零改动**（`git status --short` 实测空；草案只在
  `/tmp` 与 `$S`）；**lake 零调用**；`lean/.lake/` 未触；
  `/tmp/la35split/`、`/tmp/LA35_stack31t.lean` 本体、其他车道
  `/tmp/LA35_stack31u_s0.lean` 未触；探针单进程 nice 19 串行。
- 新件零 sorry/admit/native_decide、零 `open Classical`（未用 em）。
- 唯一新增 warning：`:18617` `W4AsmKchSlot_p35` 的 `E'` 参未显式引用
  （linter unusedVariables；与 banked `W4RootKchSlot_p35` 同形——`E'` 仅
  占槽对齐位，故意保留）。终态 warning 总数 199 = 基线 198 + 此 1。
- 陈述冻结：根与全部既有件陈述一字未改（kit 为单 hunk 纯追加，
  reverse-cmp 对基座 IDENTICAL 为证）。
- **调用/墙钟自报（按 2× 估算）**：工具调用实测 ≈34 → 自报 **≈68/110**；
  墙钟实测 ≈40 min → 自报 **≈80 min / 2h**。未超限，按预算内收尾。

## 9. 快照区清单（$S = lane_snapshots/ejrcfjd-w4splice-w1/）

`LA35_stack31u_w4.lean`（终态 18,858 行）、`kit-stack31t-w4splice.diff`
（单 hunk 纯追加，四连自验过）、`w4splice-block.lean`（新块纯文本）、
`w4splice-final.log`（终态全文件探针 EXIT=0 / 0 error）、
`w4splice-axioms-probe.log`（round-4，EXIT=0，四条标准三）、本 DELIVERY。
