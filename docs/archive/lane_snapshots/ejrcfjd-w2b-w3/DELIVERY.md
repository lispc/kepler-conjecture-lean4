# DELIVERY — 车道 `ejrcfjd-w2b-w3` — EJRCFJD 链 W2 波轨道 kit 收口 + `WEDGE_IN_FAN_LOFA_DETER2_p35` 装配

- 日期：2026-10-28　|　基线：`/tmp/LA35_stack20.lean`（9,266 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack21.lean`（**9,615 行 / 5 sorry 位不变**）+ `kit-w2b-ejrcfjd.diff`（349 行新增，单 hunk）
- 自报预算：**工具调用 ≈34/120（余量充足）；墙钟 ≈45min/2h**（未触顶，与前科 w2 车道不同）。
- 纪律：主仓 tracked 零改动（收工复验 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行）；零 lake 子命令；未触 `lean/.lake/`（只读 grep 过 Mathlib 源 `Mathlib/Data/Set/Card.lean` 确认 API 签名，零写入）；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行；零 `open Classical` 新增；零 native_decide；零 sorry/admit 新增。

## 1. landed 内容（`kit-w2b-ejrcfjd.diff`，插入位置 = stack20:5571 之后、`eeFiniteOfSubVDart_p35` 末与 HS-bricks 节之间——与 w2 九件同区）

349 行，**6 件**（文本基体 = `/tmp/e2w3/kit_block.lean` 迭代版 222-576 行 + 本轮机械收口）：

| 件 | 类型 | 内容 |
|---|---|---|
| `lfUniqueFirst_p35` | private | 轨道 kit 核心：`LocalFan + hEE2 + v ∈ V` ⟹ v 上 face-orbit dart 的 ∃!（存在唯一首坐标 dart X）+ face-orbit 对 `faceMap.symm` 封闭 |
| `lfVertKit_p35` | private | master：六输出 `(v,ρv)∈FF`、`(ivs,v)∈FF`、`ρ(ivs)=v`、`ivs∈V`、`EE v = {ρv,ivs}`、`ρv≠ivs`（per-vertex HOL `LOCAL_FAN_RHO_NODE_PROS`/`LOCAL_FAN_IVS_IN_V`/`LOCAL_FAN_RHO_NODE_IVS`/`LOFA_IMP_EE_TWO_ELMS`） |
| `lfRhoNodeDart_mem_p35` | private | consumer：HOL `LOCAL_FAN_RHO_NODE_PROS` 首分量 |
| `lfIvs_mem_V_p35` | private | consumer：HOL `LOCAL_FAN_IVS_IN_V` |
| `lfRhoNodeIvs_p35` | private | consumer：HOL `LOCAL_FAN_RHO_NODE_IVS` |
| `WEDGE_IN_FAN_LOFA_DETER2_p35` | **public** | 装配目标闭合（见 §3）；公开以供闸验（镜像 w2 车道"公开件作闸"惯例，其余新件全 private） |

对 `stack20` 的 `apply-check` **PASS**；apply 后与终态逐字节 `cmp` **IDENTICAL**；`apply -R` 反向（reverse-check）**PASS** 且还原 `stack20` 逐字节 IDENTICAL。diff 链：基线 blob `0654fdc` 与 w2 车道 diff 的 to-state hash 精确衔接。

## 2. axioms 实测（`probes/cert_out.txt`，全文件直译 EXIT=0 零 error）

```
lfUniqueFirst_p35        depends on axioms: [propext, choice, Quot.sound]
lfVertKit_p35            depends on axioms: [propext, choice, Quot.sound]
WEDGE_IN_FAN_LOFA_DETER2_p35 depends on axioms: [propext, choice, Quot.sound]
```
全标准三期望，零 sorryAx、零 Classical.em 直引外的非标准 axiom（choice 来自 `exists_other_p35` 的 by_contra 等经典步骤，与前波 landed 件一致）。

exit-0 证明：`/tmp/e2bw3/cert.lean`（= stack21 + `#print axioms` 尾块，9,624 行）直译 **EXIT=0 零 error**；该文件与探针 `probe4.lean` `cmp` 逐字节一致（filecmp shallow=False = True）。全轮探针 5 次（probe1-4 开发轮 + cert 终验轮），每次全文件 9.3k-9.6k 行 + Mathlib import，单进程 nice -n 19 串行。

## 3. `WEDGE_IN_FAN_LOFA_DETER2_p35` 装配定案（stack21:5913-5919）

```lean
theorem WEDGE_IN_FAN_LOFA_DETER2_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V) :
    wedgeInFanGt_p3 (v, rhoNode1 FF v) E
      = Kepler.Geom.wedge (0 : V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) := by
  obtain ⟨-, -, -, -, hP5, hP6⟩ := lfVertKit_p35 hfan hEE2 hv
  exact wedgeInFanGt_two_p35 hP5 hP6 rfl
```
与 w2 DELIVERY ③ 预定型式逐字一致；几何半边 `wedgeInFanGt_two_p35`（stack21:5336）签名 `(hEE : EE_p3 d.1 E = insert a {b}) (hab : a ≠ b) (hd : d.2 = a)`，`hP5` 的 `{a, b}` 记法即 `insert a {b}`，`hP6` 供 `hab`，`rfl` 供 `hd`——三参精确咬合。

## 4. 残点处理结果（前车道 2 解法 + 新发现机械点全记录）

**给定解法 ①（`Set.Finite.image` 隐参）**：按指示改走 `hfinD1.subset`（w2 迭代版已内置）+ 出 ncard 等式一环**实测再换刃**：实测 `Set.ncard_image_le`（Mathlib Card.lean:813）签名为 `(hs : s.Finite := by toFinite_tac)` **带 autoParam 默认值的显参**，省略即报 "could not synthesize default value for parameter 'hs'"；而 w2 迭代版的 `le_antisymm + himg : FF = H.nodeMap.symm '' (H.nodeMap '' FF)` ext 文本双层失败（`rw [Set.image_image]` 后 `Equiv.symm_apply_apply` 模式被 lambda 阻挡、二次 `rw [himg]` 自指污染目标）。**最终定型**：完全绕开 image-antisymm——`H.nodeMap` 是 `Equiv.Perm` 故全局单射，`(Set.InjOn (⇑H.nodeMap) FF).ncard_image`（Card.lean:816，零 Finite 前提）一步得 `(H.nodeMap '' FF).ncard = FF.ncard`。

**给定解法 ②（rfl-rcases 消除方向）**：w2 迭代版中该坑已被 landed 件文本（`exists_other_p35`/`sigmaFan_two_p35`）吸收；本轮轨道 kit 区未再出现 `with rfl` 型 rcases。**取代它的真实残点是三个新机械点**（全部实测收口）：
1. `obtain ⟨...⟩ := hfan`（rcases）**清除** `hfan` 本身 → `lfVertKit_p35` 后文 `lfUniqueFirst_p35 hfan ...` 报 unknown identifier；修法：`have hfan0 := hfan` 先存副本（2 处调用点改 `hfan0`）。
2. `lfUniqueFirst_p35` 输出对（∃! 分量 ∧ `∀ d ∈ FF, symm d ∈ FF`）的 **5-元 rcases 模式过度分布**（Pi 分量被当可分目标，报 "not an inductive datatype"）；修法：`have hlf := ...; obtain ⟨X, hXFF, hX1, hXuniq⟩ := hlf.1; have hfsymm := hlf.2`（两处）。
3. `sigmaFan_two_p35` 的 `{x : V3}`（Fan 锚点）**只出现在结论类型**，`obtain := sigmaFan_two_p35 ...` 裸调用处悬空 metavar（"don't know how to synthesize implicit argument x"）；修法：两处裸 obtain 加 `(x := 0)` 钉死（rw 参数位的调用靠目标匹配自钉，无需改）。

**其余实测修法**（8→0 的明细，供后续车道对照）：`Set.ncard_union_lt` 第三参本版为 `¬ Disjoint s t`（非 `s ∩ t ≠ ∅`），`hne` 以 `intro hc; rw [Set.disjoint_iff] at hc; exact hc haFII`（⊆∅ 形态下 `a` 为隐参）重构；`rw [hdarts_eq] at hlt` 方向反了（ncard_union_lt 结论已是 `FF ∪ image` 形），改 `rw [← hdarts_eq]`；`hI_at_v` 的 `hcc` 缺 `hwv` 一跳（`hcc.trans hwv`）且 `rw [hdw]` 需反向（`← hdw`）；`hZeq` 需 `rw [← hen X]`（hen 方向从右往左吃）；orbit 成员 `⟨m+1, ...⟩` 的 rw 序应为 `pow_succ'` → `Equiv.Perm.mul_apply` → `hm`（hm 先行则模式不在目标中）；`Prod.ext` 在**无期望类型**处（`show ... from ...`、`▸` 前缀、`Or.inr` 内）悬 metav，须 `have hXeq : X = (v, X.2) := Prod.ext hX1 rfl`（类型注记钉槽）后用 `hXeq.symm`/`hXeq ▸`；`(c', w).2` 类投影等式与目标仅 defeq 不 syntactic，改 `exact hw1.trans hw2.symm` 直喂；`Set.mem_singleton.mpr` 本版不存在 → `Set.mem_singleton_iff.mpr`；`Or.inr hwc.trans hivs'` 解析为双参应用须加括号。

## 5. sorry 账

stack21 = 5 位不变：`3092`（LA2 世界桩）、`6014`（`EJRCFJD_p35`，切片 fan 章）、`7871`/`7886`/`7900`（vv-周期三桩）。新增 349 行零 sorry；`sorry` 字样其余 13 行全为既有 docstring/注释引用。

## 6. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean WEDGE_IN_FAN_LOFA_DETER2_p35
```
（本轮唯一公开新件即 WEDGE；kit 核心/三 consumer 全 private，闸验由 §2 的 in-file `#print axioms` 尾块承担（cert.lean 已实测）；若闸脚本不接受 private 件名，以上一条为准。）

## 7. 目标 3（有余力项）：`BIJ_BETWEEN_FF_AND_V` 移植前置件——scout 完成，未开码

HOL 源定位（`lean/scripts/local/WRGCVDR.hl`）：
- 主定理 `:2548`：`local_fan (V,E,FF) /\ k = FST ==> BIJ k FF V`；
- 三支柱：`FAN_IMP_BIJ_V_NODE_OF_HYP`（:2106，FAN ⟹ `u ↦ node (u, choose_nd_point u E V)` 是 V → `{node y | y ∈ darts_of_hyp E V}` 的 BIJ）、`LOCAL_FAN_IMP_BIJ_FF_NODES`（:2362，local_fan ⟹ node 是 FF → 同像集的 BIJ）、`TOW_BIJS_IMP_BIJ_BETWEEN_FIRST`（:744，双 BIJ 的 choice-转移复合器）；辅助 `node_refl`/`IN_NODE_IMP_FIRST_EQ`（node 像 = 首坐标投影的识别）。
- 关键对接点（供 W3a）：本轮 landed 的 `lfUniqueFirst_p35` 输出一（v ∈ V 上 face-dart ∃!）**已给出 `BIJ (Prod.fst) FF V` 的逐顶点内容**，`hEE2` 是与 HOL 载体差的唯一缺口（w2 PLAN 发现 3 的载体偏差）；折入 `LocalFan` = 在 hypermapOfFan 面上重建 `LOCAL_FAN_IMP_BIJ_FF_NODES` 的 2-正则性（或移植 `choose_nd_point` node-map 路线），然后 `TOW_BIJS_IMP_BIJ_BETWEEN_FIRST` 型复合收口。按"只做前置件、不恋战"指示本轮未开新码。

## 8. 纪律自报

- 工具调用 ≈34/120；墙钟 ≈45min/2h（均未触顶）。
- 探针 5 轮全文件直译（含 1 轮终验 cert），单进程 nice -n 19 串行；沙箱 `/tmp/e2bw3/`（probe1-4、cert、cert_out、apply 沙盒 ap1/ap2、kit-w2b-ejrcfjd.diff）留存备查。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；`lean/.lake/` 零写入（Mathlib Card.lean 只读 grep 两次）。
- 新增零 sorry 零 admit 零 native_decide 零 `open Classical`；未跑闸、未触构建锁。
