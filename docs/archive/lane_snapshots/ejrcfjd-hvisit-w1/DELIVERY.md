# DELIVERY — 车道 `ejrcfjd-hvisit-w1` — EJRCFJD 链 W5 波（`hvisit` discharge + 切片语境 `hstep` 供出 + 装配）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack27.lean`（12,334 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack28.lean`（**12,905 行 / 5 sorry 位不变**：warning 声明行 3082/6004/7847/7878/7892 逐位 = 基线；前 12,333 行与 stack27 逐字节一致）+ `kit-hvisit-ejrcfjd.diff`（571 行净新增，单 hunk `@@ -12331,4 +12331,575 @@` 末尾追加于 `end Kepler.Text` 之前，**public 4 件 + private 2 件**）
- 自报预算：**工具调用 ≈40/110（未触顶）；墙钟 ≈38m/2h（06:05–06:42，未触顶）**；全文件直译 6 轮（probe1–4 修错迭代 + ax28 + attr，单轮 ≈2 分钟），其中**官方 exit-0 证明 2 轮**（probe4 全文件直译 + ax28 全文件直译+#print，均 EXIT=0，≤2 限额 ✓；attr 轮为 disclosed 诊断轮，纯 #print 追加归因）

## 0. 裁定（诚实账）

**`hvisit` 已作为定理闭出：`HVISIT_HALF_CIRCLE_p35`——面 node-visit 单射（半圈单圈性）= 轨道参数化 `F_PRIME_EQ_F_vv_p35` 之上的纯窗口算术。** 交接所指「唯一残点」的供出路径已打通：参数化本体（含全部 azim/sector 深水）早已在栈内（4641–4976，零 sorry 位的完整 336 行证明），W4b 交付时未被发现可作 `hvisit` 的供出基座；本波补上窗口互异性桥。

**sorryAx 归因（关键诚实注记）**：新 4 件的 axioms 含 `sorryAx`，其入口**唯一**且**既有**——`pmPlaneCrowding_p35`（sorry token 3092，5 个基线位之一，sector-triangle 核心 `sectorTriCore_p35` 的 named residual）→ `TECOXBMv2_p35` → `F_PRIME_EQ_F_vv_p35` → 新件。即新件与**既有** F/V/E_PRIME 三件套（`V_PRIME_EQ_V_vv_p35`/`E_PRIME_EQ_E_vv_p35` 同样含 sorryAx，attr 实测）处于**同一污染类**——零新增 sorry 位、零新增残根。W4b 层两件（`FACE_CYCLE_PARAM_p35`/`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35`）实测保持标准三不变。

**HAFL 段账面**：`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 的两个具名输入（`hstep`/`hvisit`）现均已在切片语境供出（`HALF_CIRCLE_STEP_p35`/`HVISIT_HALF_CIRCLE_p35`），终装件 `HAFL_HALF_CIRCLE_SLICED_p35` 落地。HAFL 段（本车道职责）关闭；剩 = sector 残根 `pmPlaneCrowding_p35`（同时闸 TECOXBMv2/三件套，先在残根）+ 桥波范围（`FAN` 增广件 + 切片 hypermap `HS'`，即 `EJRCFJD_p35` stub 的范围）+ COVEX 独立章 + W4 终装（5 sorry 位原样）。

## 1. landed 内容（`kit-hvisit-ejrcfjd.diff`）

**private 2 件**：

| 件 | 内容 |
|---|---|
| `hvisitWindow_p35` | 窗口移位残差等式：`vv (i%k'+r) = vv (j%k'+r)` ⟹ `i%k' = j%k'`（`vvModEq_p35` + `modAddCancel_p35` 公共项消去 + `k'<k` 窗口；`hvisit` 的算术核） |
| `slicingGraph_p35` | 增广载体是 Graph：循环边 `{vv i, vv (i+1)}` 二元（`vv i ≠ vv (i+1)`，`3 ≤ k`）+ 对角 `{u,w}` 二元（`NOT_EQ_DIAG_p35`）；`Graph` 的 toFinset.card=2 装配照 `PROVE_SLICING_FAN_p35` 体内模式 |

**public 4 件**：

| 件 | 内容 |
|---|---|
| `HVISIT_HALF_CIRCLE_p35` | **主件（hvisit discharge）**：`Set.InjOn Prod.fst (HS.face (u, rhoNode1 FF u))`——face 经 `F_PRIME_EQ_F_vv_p35` 改写为 k'-窗口 dart range，两 dart 同首坐标 ⟹ `vv` 值相等 ⟹（`hvisitWindow_p35`）`i%k' = j%k'` ⟹ 次坐标亦等（`(i+1)%k'` 传递：congrArg + `Nat.mod_add_mod` key）⟹ dart 相等 |
| `HALF_CIRCLE_STEP_SEQ_p35` | 载体步进级联导出：`∀ i, ff (R i) = R (i+1)`（F_PRIME 体内 1–5 节逐行 lift：TECOXBMv2 楔放置 + `wedgeDiagAzim_p35`×2 + `sigmaTableDiag_p35`×2 sigma 表 + 增广邻域表 `hEEu`/`hEEw` + 三类 ff-转移（内点 2-cycle ivs / 折返 dart / 对角穿出 dart）） |
| `HALF_CIRCLE_STEP_p35` | **hstep 供出**：`∀ p ∈ face, ∃ c, ff p = (p.2, c) ∧ c ≠ p.1`——face 经 F_PRIME 改写后逐 dart 用 SEQ；`c ≠ p.1` = `+2`-移位窗口论证（`3 ≤ k' < k` 下 `(i+2)%k' = i%k'` 两 case 归谬，`Nat.add_sub_cancel'` + `Nat.add_mod_right` + omega） |
| `HAFL_HALF_CIRCLE_SLICED_p35` | **终装**：`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 以 `hstep`+`hvisit` 全消解 + `hgraph`（`slicingGraph_p35`）+ `hd`（`VV_SUC_EQ_RHO_NODE_p35` + `sfDartMem` 式 membership）装配——切片面是 localFan_p3 |

## 2. 波内关键发现

1. **参数化早已在栈**：`F_PRIME_EQ_F_vv_p35`（4641–4976）结论 = `Set.range (fun i => (vv (i % k' + p % k), vv ((i+1) % k' + p % k))) = HS.face (u, rhoNode1 FF u)`——恰是 W4b §6 建议的「ITER (rho_node1 FF) 参数化落地后 hvisit 即参数化集的窗口互异性」中的参数化。本波即补窗口互异性 + 步值导出 + 装配。
2. **F_PRIME 级联可整段 lift**：其体内 sigma 表/邻域表/三类转移对导出定理（`wedgeDiagAzim_p35`/`sigmaTableDiag_p35`/`sfEEinterior_p35`/`ivsTwo_p35` 等）全部同文件可见，`HALF_CIRCLE_STEP_SEQ_p35` 逐行搬入，首探轮零新数学错误。
3. **污染类一致**：新件与既有三件套同由 `pmPlaneCrowding_p35` 单根供 sorryAx（attr_out.txt 实测：TECOXBMv2、F/V/E_PRIME、新 4 件含 sorryAx；NOT_EQ_DIAG/DIAG_NOT_IN_EDGES/IS_SCS_NOT_COLLINEAR/W_EW_K/VV_SUC_EQ_RHO/SCS_K_PRIME_LE_GE 及 W4b 两件标准三）。

## 3. axioms 实测（ax28 + attr，均 EXIT=0）

| 件 | axioms |
|---|---|
| `FACE_CYCLE_PARAM_p35` | `[propext, Classical.choice, Quot.sound]`（标准三，不变 ✓） |
| `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` | 标准三（不变 ✓） |
| `HVISIT_HALF_CIRCLE_p35` / `HALF_CIRCLE_STEP_SEQ_p35` / `HALF_CIRCLE_STEP_p35` / `HAFL_HALF_CIRCLE_SLICED_p35` | `[propext, sorryAx, Classical.choice, Quot.sound]`——sorryAx 单根 = 既有 `pmPlaneCrowding_p35`（经 TECOXBMv2 → F_PRIME），与 F/V/E_PRIME 三件套同类 |
| 干净对照（attr） | `NOT_EQ_DIAG_p35`/`DIAG_NOT_IN_EDGES_p35`/`IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35`/`W_EW_K_SCS_ADD_P_p35`/`VV_SUC_EQ_RHO_NODE_p35`/`SCS_K_PRIME_LE_GE_p35` 全标准三 |

终态 `/tmp/LA35_stack28.lean` 无 #print，全文件直译 **EXIT=0 零 error**（probe4）；5 个 sorry warning（声明行 3082/6004/7847/7878/7892）与基线逐位一致；**新增件零 sorry 零 admit 零 native_decide 零 open Classical**。

## 4. diff 校验（全 PASS）

```
APPLY-CHECK=PASS + ROUNDTRIP=IDENTICAL（cmp stack28 逐字节）
REVERSE-CHECK=PASS + REVERSE-ROUNDTRIP=IDENTICAL（cmp stack27 逐字节）
```
格式：`diff --git a/lean/Kepler/Text/LocalAuto35.lean b/lean/Kepler/Text/LocalAuto35.lean` 双前缀 + `index 58d8271c..f985a3fb`（基线 blob 与 w4b kit 的新 blob 一致，链验证），单 hunk 末尾追加（与 w3b2/w4a/w4b 规范一致）。

## 5. COVEX / W4 终装 / 下游交接注记

1. **装配序（W4b §6 更新）**：切片语境下全链现为 `… → HALF_CIRCLE_STEP_p35 ∪ HVISIT_HALF_CIRCLE_p35 → HAFL_HALF_CIRCLE_SLICED_p35`。剩余输入仅两组：(a) `hfan : FAN 0 V (E ∪ {{u,w}})`——`PROVE_SLICING_FAN_p35` 范围（+ fan7new 前提）；(b) `HS'`/`hHS'`/`hd'`——切片 hypermap 构造，桥波 `EJRCFJD_p35` stub 范围（`hypermapOfFan`/`eePermOfHyp_p35`/`dart1OfFan_subset_dartsOfHyp_p35` 已备）。
2. **唯一几何残根不变**：`pmPlaneCrowding_p35`（sector-triangle 传播+winding）现同时闸：TECOXBMv2 → F/V/E_PRIME 三件套 + 本波 hstep/hvisit/终装。闭它一处，上述全链升标准三。其证法路线已在栈内注记（pmCrossGeDart 闭半空间 + 符号代数传播 + 平面 winding/度量挤压）。
3. **COVEX_OF_LOFA_HALF_CIRCLE_p35**：维持记账，依赖 HAFL 全件（本波已备条件终装）+ 凸性章。
4. **W4 终装**：EJRCFJD 本体 5 个 sorry 位不变（3092/6014/7871/7886/7900），仍由 W4 终装波闭；其中 6014（`EJRCFJD_p35`）的 (1)(3) 子项（非共线 kit + HS 装配）即上文桥波范围。

## 6. 纪律自报 + 迭代账

- 工具调用 ≈40/110；墙钟 ≈38m/2h。全文件直译 6 轮（probe1–4 + ax28 + attr，12.9k 行 + Mathlib import，单轮 ≈2 分钟）；官方 exit-0 证明 = probe4 + ax28 共 2 轮（≤2 限额 ✓），attr 为 #print 诊断轮（如实计为第 3 次全文件跑，非证明轮）。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；`git diff --stat` 空；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>` 单进程串行。
- 零 `open Classical` 新增；零 native_decide；新增件零 sorry 零 admit（ax28/attr axioms 实测背书）；草案/探针实时入 `$S`（block-hvisit.lean + probe1–4 + ax28 + attr 输出）+ `/tmp/hvisit/`（两检沙盒）。
- 迭代账（6 errors → 0，三轮修）：① `rw [F_PRIME…]` 方向（face 在目标右侧，改 `hF.symm`）；② face membership 未解为窗口形（先 `rw [hF.symm] at hx` 再 obtain）；③ `Nat.sub_mod` 不存在（改 `Nat.add_sub_cancel'` + `Nat.add_mod_right` 链）；④ `Nat.mod_add_mod` 带参误绑（改 argless goal-directed `have key : … := by rw [Nat.mod_add_mod]`）；⑤ `congrArg` 二坐标映射需经 `%` 传递（congrArg `(t+1)%k'` + key1/key2）；⑥ 目标 lambda 未 beta 还原（`show` 显式 beta）+ show-rewrite 触及 RHS 子项留 `x = k'+x-k'` 残差（链尾补 omega）。
- 本目录留：`kit-hvisit-ejrcfjd.diff` + `block-hvisit.lean`（块终态）+ `ax28_out.txt` + `attr_out.txt` + `probe1_out.txt`–`probe4_out.txt` + 本 DELIVERY.md；沙盒 `/tmp/hvisit/` 留存备查。
