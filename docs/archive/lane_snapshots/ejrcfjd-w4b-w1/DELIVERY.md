# DELIVERY — 车道 `ejrcfjd-w4b-w1` — EJRCFJD 链 W4b 波（`faceCycleParam_p35` discharge，半圈接口分层化）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack26.lean`（12,162 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack27.lean`（**12,334 行 / 5 sorry 位不变**：sorry token 行 3092/6014/7871/7886/7900 逐位 = 基线；前 12,161 行与 stack26 逐字节一致）+ `kit-w4b-ejrcfjd.diff`（172 行净新增，单 hunk `@@ -12159,4 +12159,176 @@` 末尾追加于 `end Kepler.Text` 之前，**public 2 件 + private 4 件**）
- 自报预算：**工具调用 ≈27/110（未触顶）；墙钟 ≈30m/2h（未触顶）**；全文件直译 3 轮（probe1 = 3 errors → 修 3 处 → probe2 EXIT=0 → ax27 EXIT=0+#print），其中**官方 exit-0 证明 2 轮**（probe2 全文件直译 + ax27 全文件直译+#print，均 EXIT=0，≤2 限额 ✓）

## 0. 裁定（诚实账）

**四合取的 discharge 已作为定理闭出（零 sorry），但带有两个具名几何输入**；其中第二个（`hvisit`）是本波**唯一残点**，即 HOL 章 2 半圈参数化的本体深水——故 **HAFL 链尚未"全通"**，但从「四合取几何团块」约简到「单条单射陈述」。

**核心结构裁定**：`faceCycleParam_p35` 的四个合取在（Graph + 逐步 ff 确定 + 面 node-visit 单射）下**纯簿记闭合**。关键引理是入-dart 唯一性免费定理：两个尾坐标相同的面 dart 各自（经 `hstep`）步进到首坐标相同的面 dart，由 `hvisit` 相等；载体 face map 是置换故单射，两 dart 相等。由此 swap-free（合取 2）与 slice-EE 两元形（合取 3）全部导出，无需任何 azim 几何。

## 1. landed 内容（`kit-w4b-ejrcfjd.diff`）

**private 4 件**（供出路径分层）：

| 件 | 内容 |
|---|---|
| `param_stepTwo_p35` | 2-元 kit 步值确定：头节点二正则的 dart，载体 ff 步 = 伙伴换位且 `c ≠ p.1`（`dartOther_p35` + `ffDart_p35` 组装——交接 §4.1 的「内点 dart 由 2-元 kit 供」） |
| `param_stepAllTwo_p35` | 全二正则载体上的 `hstep` 打包（face 逐 dart 版） |
| `param_stepDiagIn_p35` | **对角出线接线**：`hstep` 在 `(v,w)` 处 = `FACE_MAP_SLICING_HYP_TRANS_POINT_p35`（其 sector-placement 前提原样上提；`sigmaTable3_p35` 表的 `ivs … s = pr` 支即其内容） |
| `param_stepDiagTurn_p35` | **对角入线接线**：`hstep` 在折返 dart `(x,v)` 处 = `FACE_MAP_AT_TURNING_DART_p35`（同上） |

**public 2 件**：

| 件 | 内容 |
|---|---|
| `FACE_CYCLE_PARAM_p35` | **主件**：`faceCycleParam_p35 V E' (HS.face d)` 的 discharge——前提 = `Graph E'` + `hstep`（∀ 面 dart，`ff p = (p.2, c) ∧ c ≠ p.1`）+ `hvisit : Set.InjOn Prod.fst (HS.face d)`。四合取逐支闭合，零 sorry |
| `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` | **全链接续件**：`HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 以 `FACE_CYCLE_PARAM_p35` 供参的闭合装配——HAFL 链的终点陈述，剩 `hstep`/`hvisit` 两个具名输入 |

## 2. 四合取各 whence

| 合取 | 供出 |
|---|---|
| 1（无退化 dart） | `Graph E'` 杀 ord_pairs 支（单点边基数为 1≠2，复用 `graph_ne_diag_p35`）；self_pairs 支是 ff 不动点（`EE = ∅` ⇒ `ff (a,a) = (a,a)`），被 `hstep` 的 `c ≠ p.1` 杀 |
| 2（swap-free） | `hstep` + 轨道闭包给出 `(q.2,c) ∈ fv`；`(q.2,q.1) ∈ fv` 与之同首坐标 ⇒ `hvisit` ⇒ `c = q.1` 矛盾 |
| 3（前进步 + slice-EE 两元形） | `hstep` 给 `(p.2,c)`、`c ≠ p.1`；出-唯一性 = `hvisit`；**入-唯一性 = ff-单射 + `hvisit`**（见 §0）；`EE_p3 p.2 (ePrime E' fv) = {p.1,c}` 经 `sliceEE_char_p35` 归为「触 `p.2` 的面 dart 恰两条」 |
| 4（载体 ff 步值对形） | `hstep` 的对形支 + 轨道闭包（`fvStep_p35`），直接 |

`hstep` 的供出路径（全部已落地可插）：内点头 dart → `param_stepTwo_p35`（载体在面内点的二正则）；`(v,w)` → `param_stepDiagIn_p35`；(x,v) → `param_stepDiagTurn_p35`。面在其对角节点只经 `(v,w)`（入）与 `(w,rho w)`（出）触碰 w、只经 `(x,v)`（入）与 `(v,w)`（出）触碰 v——**该"只经一次"正是 `hvisit`**。

## 3. 残点（唯一）

`hvisit : Set.InjOn Prod.fst (HS.face d)`——切片面访问每节点至多一次（半圈单圈性）。这是 HOL 章 2 的本体：node 重访与载体 hypermap 公理组合相容（八字面组合可能），只被 azim/sector 分析排除。其供出需半圈轨道参数化（`ITER (rho_node1 FF)` 窗口 + 两对角 sector placement ⇒ 节点互异），为独立几何子波（HOL 数百行 azim 单调性链）。**此波未闭，账面如实记**。

## 4. axioms 实测（ax27，EXIT=0，`$S/ax27_out.txt`）

四件全部 = `[propext, Classical.choice, Quot.sound]`（标准三，零 sorryAx）：
`FACE_CYCLE_PARAM_p35`、`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35`、`HAFL_CIRCLE_FORM_LOCAL_FAN_p35`（前提消解后不变，证实 W4a 主件仍标准三）、`HAFL2_CIRCLE_FORM_LOCAL_FAN_p35`。

终态 `/tmp/LA35_stack27.lean` 无 #print，全文件直译 **EXIT=0 零 error**（probe2，`$S/probe2_out.txt`）；5 个 sorry 警告（声明行 3082/6004/7847/7878/7892）与基线 5 个 sorry token 位（3092/6014/7871/7886/7900）逐位对应一致；**新增件全部零 sorry 零 admit**。

## 5. diff 校验（全 PASS）

```
APPLY-CHECK=PASS + APPLY=OK + ROUNDTRIP=IDENTICAL（cmp stack27 逐字节）
REVERSE-CHECK=PASS + REVERSE=OK + REVERSE-ROUNDTRIP=IDENTICAL（cmp stack26 逐字节）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk 末尾追加（与 w3b2/w4a 规范一致）。

## 6. COVEX / W4 终装交接注记

1. **下游供 `hstep`**：装配序 `PROVE_SLICING_FAN_p35 → FAN_V_PRIME_E_PRIME_p35 → hstep = param_stepTwo_p35(内点) ∪ param_stepDiagIn/Turn_p35(两对角) → hvisit(几何子波) → FACE_CYCLE_PARAM_p35 → HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35`。FACE_MAP 两件的 sector-placement 前提（`hEE` 三元邻点 + `hpos`/`hlt` + `hnca` 等）即 `param_stepDiag*_p35` 的参数表。
2. **唯一几何子波**：`hvisit` 的供出（半圈单圈性）。建议接口继续缩小：在 `ITER (rho_node1 FF)` 参数化落地后，`hvisit` 即参数化集的窗口互异性。
3. **`COVEX_OF_LOFA_HALF_CIRCLE_p35`**：维持记账，依赖 HAFL 全件（W4a 已备 + 本波条件件）+ 凸性章。
4. **W4 终装**：EJRCFJD 本体的 5 个 sorry 位不变，仍由 W4 终装波闭。

## 7. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean FACE_CYCLE_PARAM_p35 HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35
```

## 8. 纪律自报 + 迭代账

- 工具调用 ≈27/110；墙钟 ≈30m/2h。全文件直译 3 轮（probe1–2、ax27，12.3k 行 + Mathlib import，单轮 ≈2 分钟）；官方 exit-0 证明 = probe2 + ax27 共 2 轮（≤2 限额 ✓）。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；`git diff --stat` 空；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>` 单进程串行。
- 零 `open Classical` 新增（本波无 em）；零 native_decide；新增件零 sorry 零 admit（axioms 实测背书 §4）；草案/探针实时入 `$S`（block-w4b.lean + probe1/2 + ax27 输出）+ `/tmp/w4b/`（三检沙盒）。
- 迭代账（3 errors → 0，单修轮）：① 匿名构造子 `c ≠ v` 方向（`Ne.symm hsv` 修）；② 合取 3 首支 `p.1 ≠ c` 方向（`Ne.symm hcp` 修）；③ rw 链中 `((z,p.2).2, c₂)` 的 .2-投影语法失配（改 `hc₂.trans (heq.trans hc.symm)` 项式传递链修）。
- 本目录留：`kit-w4b-ejrcfjd.diff` + `block-w4b.lean`（块终态）+ `ax27_out.txt` + `probe1_out.txt`/`probe2_out.txt` + 本 DELIVERY.md；沙盒 `/tmp/w4b/` 留存备查。
