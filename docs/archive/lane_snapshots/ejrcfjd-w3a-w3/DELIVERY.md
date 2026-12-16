# DELIVERY — 车道 `ejrcfjd-w3a-w3` — EJRCFJD 链 W3a（切片扇 I：轨道刻画 + 面基数 + 对角穿越 + 增广 FAN 骨架）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack22.lean`（9,879 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack23.lean`（10,221 行 / **5 sorry 位不变**）+ `kit-w3a-ejrcfjd.diff`（350 行，单 hunk `@@ -9877,3 +9877,345 @@`，末尾追加 342 行 / 11 件）
- 自报预算：**工具调用 ≈68/110（未触顶）；墙钟 ≈1.3h/2h（未触顶）**
- 纪律：主仓 tracked 零改动；收工 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（未删未动）；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行（9 轮全文件直译，1.5–2 分钟/轮）；零 `open Classical` 新增；零 native_decide；**11 件全部零 sorry 零 admit**（axioms 实测背书，见 §2）。

## 0. 形态裁定（重要）

按任务书"W3a 残点须知"与 w2c 交接 §4.2，本波全件落在**半扇 2-正则渲染**（`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 世界）：该世界里 W2c 的 `dartOther_p35/ffDart_p35` 件可直接实例化。HOL `E' = E ∪ {{v,w}}` 在对角两端 3 邻点、hEE2 不成立的**忠实全扇形态**按约定记账交 W3b（见 §4）。

## 1. landed 内容（`kit-w3a-ejrcfjd.diff`，插入 stack22 文件末尾）

| 件 | 类型 | 内容 |
|---|---|---|
| `graph_ne_diag_p35` | private | `Graph E` ⇒ 边两端相异（排除 `{u,u}` 退化边；`Set.ncard_eq_toFinset_card` + `{a,a} = {a}` 归约） |
| `faceIter_ff_p35` | private | **轨道 kit 基石**：`⇑(HS.faceMap ^ k) x = (ffOfHyp_p3 0 V E)^[k] x`——Perm 幂（`orbitMap` 用 `f ^ n`）与函数迭代对齐（`pow_succ'` + `Equiv.Perm.mul_apply` + IsHypE 第四分量逐点） |
| `fvStep_p35` | private | 轨道内步进（HOL `IN_ORBIT_MAP_IMP_F_Y` 的载体化）：`y ∈ HS.face d → ffOfHyp_p3 0 V E y ∈ HS.face d` |
| `fvSubsetDarts_p35` | private | `d ∈ darts → HS.face d ⊆ dartsOfHyp_p3 E V`（`orbitMap_subset_of_permutesOn` + IsHypE darts 分量） |
| `fvFinite_p35` | private | `(HS.face d).Finite`（`orbitMap_finite`，无需 d ∈ darts） |
| `DETERMINE_FV_p35` | **public** | **scout §4 W3a 件 2（轨道刻画）**：`HS.face d = {y | ∃ k, (ffOfHyp_p3 0 V E)^[k] d = y}`——面 = ff 迭代轨道（HOL DETERMINE_FV :2672 的 2-正则形态；HOL 的 `ITER (rho_node1 FF)` 参数化桥接需 3 元 cycle kit，W3b） |
| `LOFA_HYP_UNION_CARD_GT2_p35` | **public** | **scout §4 W3a 件 1（最独立件）**：`2 < (HS.face (v,w)).ncard`——面含三连续 dart `(v,w)/(w,c1)/(c1,c2)`（`dartOther` 伙伴链 + `ffDart` 两步 + `fvStep` 两步入轨），两两相异（`hvw`/`hc1v`/`hc1w`，`hc1w` 由 `graph_ne_diag` 供），`ncard_insert_of_notMem` 链 = 3 + `ncard_le_ncard`（HOL local_lemmas1.hl:1868 的 2-正则形态） |
| `FACE_MAP_SLICING_HYP_TRANS_POINT_p35` | **public** | **ff 面 kit 件 1**（HOL :2443）：`ffOfHyp_p3 0 V E' (v,w) = (w, rhoNode1 FF w)`——对角 dart 的面步跨到 w 的扇后继。证明 = `sigmaTableDiag_p35`（同文件已有私有 3 元方位表，lkgrqui-slicingfan-w2 波产物）第 4 合取支 + `ff_of_hyp` 展开，**零几何** |
| `FACE_MAP_AT_TURNING_DART_p35` | **public** | **ff 面 kit 件 2**（HOL :2233）：`ffOfHyp_p3 0 V E' (x,v) = (v,w)`——入 v 的折返 dart 踏上对角。同上，表第 6 合取支；`hx : x = ivsRhoNode1 FF v` 显式给（HOL 的 `(x,v) ∈ FF` 经面圈性质钉死同一识别） |
| `FAN7_AUGMENT_p35` | **public** | `fan7` 增广归约件：`fan7 0 V E` + （仅含新成员的锥分配情形）⇒ `fan7 0 V E'`——老×老/单点×老情形由老 fan7 逐字覆盖，义务被最小化到"至少一端是 E'\\E 非单点成员"的对子 |
| `PROVE_SLICING_FAN_p35` | **public** | **scout §4 W3a 件 3（增广仍是 FAN，骨架形态）**：`FAN 0 V (E ∪ {{v,w}})`，六分量中五个（`⋃₀⊆V`/`Graph`/`fan1`/`fan2`/`fan6`）从 `FAN 0 V E` 直迁（fan6 新边吃 `hcol : ¬Collinear ℝ (insert 0 {v,w})`），`fan7` 经 `FAN7_AUGMENT_p35` 归约到唯一几何假设 `hfan7new`（对角 cone×任意 e2 的分配式——恰为 HOL :1378 从 `aff_gt ⊆ wedge_in_fan_gt` 切片前提提取的内容，W3b 半圈分析供给） |

（第 11 件 = `graph_ne_diag_p35` 计入上行首行；public 6 + private 5。）

## 2. axioms 实测（probes/final_ax_out.txt，全文件直译 + 11 条 `#print axioms`）

六个 public 件 + 五个 private 件 **全部 = [propext, choice, Quot.sound]**（标准三期望，零 sorryAx）：
`DETERMINE_FV_p35`、`LOFA_HYP_UNION_CARD_GT2_p35`、`FACE_MAP_SLICING_HYP_TRANS_POINT_p35`、`FACE_MAP_AT_TURNING_DART_p35`、`FAN7_AUGMENT_p35`、`PROVE_SLICING_FAN_p35`、`fvStep_p35`、`faceIter_ff_p35`、`fvSubsetDarts_p35`、`fvFinite_p35`、`graph_ne_diag_p35`。

终态 `/tmp/LA35_stack23.lean` 无 #print，全文件直译 **EXIT=0 零 error**（probes/final_out.txt），5 个 sorry 警告位置与基线一致（声明锚 3082/6004/7847/7878/7892；对应 w2c 报告的 sorry 行 3092/6014/7871/7886/7900）。

## 3. diff 校验（全 PASS）

```
APPLY-CHECK=PASS（git apply --check 对 stack22 副本）
APPLY=OK + ROUNDTRIP-CMP=IDENTICAL（实际 apply 后 cmp stack23 逐字节）
REVERSE=OK + REVERSE-ROUNDTRIP=IDENTICAL（stack23 副本反 apply 后 cmp stack22）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk 末尾追加。

## 4. W3b/W4 接口交接注记

1. **轨道 kit 直接可用**：下游拿 `HS_EXISTS_p35`（w2c）的 `⟨HS, hHS⟩` 后，`DETERMINE_FV_p35 HS hHS d` 给面的 ff-迭代刻画；`LOFA_HYP_UNION_CARD_GT2_p35` 前提 = `hHS + hVE + hEE2 + Graph E + hvw : v ≠ w + hd`（半扇世界 `hEE2`/`Graph` 由扇事实直供，`hvw` 即 HOL `~(v = w)` 原假设）。
2. **W3b 欠账清单（本波显式外置的几何）**：
   - (a) `PROVE_SLICING_FAN_p35` 的 `hfan7new`：`∀ e2 ∈ E'∪单点, affGe {0} {v,w} ∩ affGe {0} e2 = affGe {0} ({v,w} ∩ e2)`——HOL 半圈分析（aff_gt ⊆ wedge）的产物。注意义务已最小化：单点×老边情形由老 fan7 覆盖，只剩对角 cone 参与的对子。
   - (b) 两个 `FACE_MAP_*` 件的 sector-placement 前提（`hEE` 三元邻点集 + `hpos/hlt` 严格扇内 + `hnca` 非共线）——同源。二者装配后 `DETERMINE_FV_p35` 的 ff-迭代形式即可与 HOL 的 `ITER (rho_node1 FF)` 参数化对表（HOL DETERMINE_FV :2672 的 fv 等式），进而喂 W4 的 `fv/fw` 面。
   - (c) 若走 (b) 的全扇路线，`HS_EXISTS_p35`（2-正则前提）不足以直接造 E' 载体——沿用 w2c §4.2 路线 (a)/(b) 判断。
3. **`fan6`/`Graph` 的名字空间**：`Fan.lean` 在 `namespace Kepler.Text.Fan`，裸名 `fan7`/`FAN`/`Graph` 会被 Mathlib 同名物劫持（`autoImplicit` 下**静默**变哑变量——probe1 曾以"零公理"假绿通过；本波已全用 `Kepler.Text.Fan.*` 限定）。下游写件务必限定。
4. `H.face d = orbitMap H.faceMap d` 用 **Perm 幂 `^`** 非 `Function.iterate^[·]`——`faceIter_ff_p35` 是两世界的翻译件，下游混写时先过它。
5. 本版 Mathlib API 备忘（新增实测）：`Set.ncard_insert_of_notMem (h) (hs := toFinite_tac 自动)`——第二参可省；`Set.Finite.insert a h : (insert a s).Finite`（`Set.finite_insert` 是 Iff 不是构造器）；`{0 : V3}` 会被读作 set-builder（写 `({0} : Set V3)`）；`dartOther_p35` 喂交换 dart 前先 `have hsw : (w,v) ∈ _ := V_IN_DARTS_IMP_SWICH_SO_DO hd` 定型，避免 `(v,w).1/.2` 语法污染传染整条链；`Prod.mk.injEq` 需显式 rw（`.1` 不自动）。

## 5. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean LOFA_HYP_UNION_CARD_GT2_p35 DETERMINE_FV_p35 FACE_MAP_SLICING_HYP_TRANS_POINT_p35 FACE_MAP_AT_TURNING_DART_p35 FAN7_AUGMENT_p35 PROVE_SLICING_FAN_p35
```
（六个公开新件；private 件由其 axioms 传递闸验。）

## 6. 纪律自报 + 迭代账

- 工具调用 ≈68/110；墙钟 ≈1.3h/2h。探针 10 轮全文件直译（9.9k–10.2k 行 + Mathlib import，单轮 1.5–2 分钟：probe1–8 迭代 + final_ax axioms 轮 + final clean 轮）。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；未触 `lean/.lake/`、构建锁；未跑闸。
- 新增 11 件全部零 sorry 零 admit；stack23 sorry 位 5 与基线一致；沙箱 `/tmp/e3aw3/`（w3a_block.lean、probe1–8、final_out、final_ax_out、rt apply-check 沙盒）留存备查；快照留档 `probes/`（probe1_out / probe8_out / final_out / final_ax_out / w3a_block.lean）+ `stack23-copy.lean`。
- 迭代账：probe1（12 err：`Graph` 名劫持、Perm 幂 vs iterate、`{0 : V3}` set-builder 误读、sigmaTableDiag 合取支取错、hnca 缺失、`(v,w).1` 污染）→ probe2（fan7/FAN 裸名 autoImplicit 假绿暴露，全限定 + hEEc 交换 dart 定型）→ probe3（DETERMINE_FV/双 FACE_MAP 转净）→ probe4（hd2n 案例并错、ncard 自动参）→ probe5（3 元字面量 ∅ 案例多余、`card_insert_of_not_mem` 改名）→ probe6（fvFinite 隐参、toFinset 链改 ncard 直证）→ probe7（余 1：`by simp` 不闭合 `¬v=w`）→ **probe8 EXIT=0 全净** + final_ax（11 件 axioms）+ final clean（EXIT=0）。
- **未做件（记账）**：`DETERMINE_FV_p35` 的 `ITER (rho_node1 FF)` 参数化形态（W3b，见 §4.2(b)）；`IMP_FAN_V_PRIME_E_PRIME` 型件（W4 装配侧凸性，需 HAFL 链，余力未及——任务书第 4 优先级）。
