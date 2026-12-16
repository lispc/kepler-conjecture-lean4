# DELIVERY — LANE J（LP W6-B 第一件：contraveningLpFan）

新模块 `Kepler/Text/LP/LpSemantics.lean`（55 行，import `Kepler.Text.TameLp` +
`Kepler.Text.LP.LPSchema`，namespace `Kepler.Text.LP.LpSemantics`，不 import
Assembly）。构建验证：锁 + `lake build Kepler.Text.LP.LpSemantics` →
EXIT=0，`Build completed successfully (8753 jobs)`，0 error，自然退出。

## 1. 填证清单（按文件内顺序）

1. `fullySurrounded_of_surroundedNode {V} {E} (hfan : FAN 0 V E)
   (hsurr : ∀ v ∈ V, surroundedNode V E v) : FullySurrounded V E`
   ——一行证明项：`fun d hd => hsurr d.1 (dartOfFan_fst_mem hfan hd) d hd rfl`。
   关键在 dart 第一分量归属 V：任务书预想的 "dartOfFan 两支 + ⋃₀ E ⊆ V"
   逐支论证已由 TameLp 公开件 `dartOfFan_fst_mem`（:670，孤立点支取
   `.2.1`、边支经 `FAN_in_setOfEdge`）整体承载，直接引用（§2.3 查重前置
   优先引既有 kit）。`surroundedNode V E v` 本身是逐 dart 蕴含
   （Fan.lean:215：`∀ d ∈ dartOfFan V E, d.1 = v → azimDart < π`），
   故"点式 → 全 dart 式"只是把 `v := d.1` 代入。公理面纯标准三。

2. `contraveningLpFan (V) (hc : Contravening V) : LpFan V (ESTD V)`
   ——HOL `contravening_lp_fan`（lp_ineqs_proofs-compiled.hl:385-400）直译，
   五合取逐项：
   - FAN ← `ContraFan.contraveningFanTl V hc.1 hc.2.1 hne`；`hne : V ≠ ∅`
     由 ncard 合取项（13/14/15）归谬（`rintro rfl; simp at hcard`，
     与 TameLp `contravening_fanTl` 同款 4 行）。
   - FullySurrounded ← 件 1 套 `hc.2.2.2.2.2.1`。
   - 2.52 距离 ← `by_contra` + `push_neg` 得 `dist v w < 2.52`，
     `ContraFan.mem_ESTD.mpr` 构造 `{v,w} ∈ ESTD V`（距离支由
     `linarith [ContraFan.two_h0, hcon]` 闭合），与合取前提
     `{v,w} ∉ ESTD V` 矛盾（HOL `IN_ESTD` 归谬步）。
   - ballAnnulus ← `hc.2.1`；Packing ← `hc.1`。
   公理面 = 标准三 + sorryAx（**100% 继承**，见下）。零新增未证原子。

## 2. 剩余 sorry

填前 0 → 填后 0（新模块，无 sorry 消费/新增；禁词 grep 全文含注释零命中）。
 axiom 面：件 1 纯标准三；件 2 `[propext, sorryAx, Classical.choice,
Quot.sound]`——sorryAx 链已探针钉死：`contraveningLpFan` ←
`ContraFan.contraveningFanTl` ← `CKQOWSA` ← **`ESTD_fan7`**（fan7 相交性
合取）← `LEMMA_4_POINTS_FINAL`（ContraFan.lean:613 在案骨架）。
该骨架闭合后本件公理面**自动转纯标准三，零文本改动**。

## 3. 三分类统计

机械未填 0 / 卡桥或外部锚 0 / 疑似假陈述 0。两件目标全部闭合。
（任务书预估 50–120 行，实际 55 行——因 `dartOfFan_fst_mem` 已在 TameLp
公开，两支归属论证免重写。）

## 4. 陈述问题清单

无。`Contravening`/`LpFan`/`surroundedNode` 陈述与 HOL 逐句同义
（TameLp 文档注记已核）。

## 5. 给下一波的地图笔记（W6-B 第二件及编排者）

1. **`contravening_lp_fan` 在 TameLp 已存在真证**（TameLp.lean:823，
   `contravening_fanTl` :797 + `contravening_lp_fan_of_fan` :810，同内容；
   公理面与本件完全相同）。W6-A 报告 §7.1/§7.2 的"需新引理
   fullySurrounded_of_surroundedNode"实际指的就是 :810 内联 3 行的
   提名化。本模块把它落成具名公开件，供 LP 语义链下游引用；下游亦可直接
   引 TameLp 版，两者并存无冲突（不同 namespace，零撞名）。
2. **LpCond 解锁路径与路线图 §7.3 相符，缺口确认为 `lp_cond_lemma`
   （HOL :186-327）未移植**。载体已齐：`TameLp.hypermapOfList`（:3993）、
   `elementsOfList`（:4072）、`GoodListNodesTl`（:4083，参数化真定义）、
   `LocalAuto37.hypIso_p37`（:488）。另有一个语义面裁决项：
   Assembly 的 `GoodListNodes := True` 占位是否换 `GoodListNodesTl`
   （改 def 体 = 语义变更，须编排者拍板；`LpCond` 消费 TameLp 侧则不受
   影响）。
3. **LpTau 维持路线图判断：不要先打**。`ineq_tau3..6_tauVEF_std`
   （TameLp:938-975）仍是 sorry 骨架，且 `contravening_lp_tau` 还要
   `lp_main_estimate` / CRTTXAT / JGTDEBU4 / tame_9a 对应件——本波未碰。
4. **ContraFan 债务现状更新（playbook §5.4 ContraFan 条请刷新）**：
   现仅剩 **1 枚** sorry = `LEMMA_4_POINTS_FINAL`（ContraFan.lean:613；
   消费点 `ESTD_fan7`）。`LEMMA_3_POINTS_FINAL` 已由 ContraFanDeep CF-3
   波闭合，§5.4 的 "2 remaining" 已过时。CF-4 落地 = 本件（及
   TameLp.contravening_lp_fan）公理面自动转净。
5. **本 toolchain 确认无新雷**：本件全部走 §5.3 已录形状
   （`Set.Mem` 匿名构造、linarith 混 </≤、namespace walk-up 解析
   `ContraFan.*`/TameLp 开名）。唯一纪律点：新文件禁词连注释也不行，
   "sorryAx/native_decide" 字样出现在注释同样会踩 grep——已清洗。
