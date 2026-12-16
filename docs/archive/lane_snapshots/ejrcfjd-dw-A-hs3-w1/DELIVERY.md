# DELIVERY — 车道 `ejrcfjd-dw-A-hs3-w1`（EJRCFJD 缺口 A：增广载体三元 HS/hHS 槽供出）

- 日期：2026-10-31（lane brief 標 2026-10-28 波）
- 基底：`/tmp/la35split/LA35Sfx31u.lean`（= stack31u 12694–19076 逐字 + 10 行头，
  `import LA35Pre` 接力；前段 olean = stack31u 1–12693）
- 终态：**7144 行**（6393 基线 + 纯追加 751 行 `:6394–7144`，EOF 仍在
  `namespace Kepler.Text` 内；既有行零改动——前缀 6393 行与
  `LA35Sfx31u.ORIG.lean` `cmp` IDENTICAL）
- 块源文本：`hs3-block.lean`（本目录）；kit：`kit-dw-A.diff`（单 hunk
  `@@ -6391,3 +6391,754 @@`，纯追加）

## 0. 结论（一句话）

**缺口 A 全闭**：交付 public 定理 `HS_EXISTS3_p35`（:6994，逐字标准三
axioms），从根 `EJRCFJD_p35` 的五条前提（`hfan hv hw hwv hsub`）**加一条**
栈约定显式前提 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 供出

```
∃ HS : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HS
```

——即装配定理 `EJRCFJD_W4_ASSEMBLY_p35`（:6244）的 `(HS) (hHS)` 双槽的
三元邻居版见证。`hdiag`、两端 sector placement（`0 < azim 0 u ρu x <
azim 0 u ρu ιu`）、`¬ Collinear3 0 u x`、三邻居识别 `EE_p3 u (E∪{{v,w}}) =
{ιu, ρu, x}`、per-node 循环表、nn/ff BijOn 与 `comp_eq_one` 全部真实闭合，
零 sorry、零 admit、零 native_decide。**唯一非根前提 `hEE2`** 是本栈既定
约定面（LA35Pre W2 注记原文："`LocalFan` as encoded does not force the
graph to be 2-regular on all of `V` … folding it into `LocalFan` is the
HOL-faithful residual (W3a)"；banked 二元版 `HS_EXISTS_p35` 同带此显式前提）。

sorry 计数：前 6 处（全为既有注释文本「根 sorry 本体不动」类，零真 sorry
体）→ 后 **同 6 处**；`grep -c sorry` 块内 = 0。

## 1. 主件签名（逐字）

```lean
theorem HS_EXISTS3_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ HS : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HS
```

**装配槽位一键替换形**（w4splice 装配体内，`:6248` 的双槽位）：

```lean
obtain ⟨HS, hHS⟩ := HS_EXISTS3_p35 V E FF v w hfan hv hw hwv hsub hEE2
```

其余 22 槽位承入不变。**残留接线前提仅 `hEE2` 一条**（见 §5 残余 R1）。
不需要显式 `hdiag`（R-e 件已移植，从 `hsub` 真证），也不需要 hfanAug。

## 2. 路线（三层）

1. **移植层**（`:6432–6701`，14 件 verbatim）：R-e 全块
   （cardff-re-w1 `re_block.lean` 6 件 + 依赖 `kchFFSubDart1_p35`）+ R-b 跨段
   （repo `LocalAuto35.lean` 的 `azimSpec_rayShift_p35`/`collinear3_rayShift_p35`
   /`diagPlace_p35`/`eeAugNe_p35`/`eeAugDiag_p35`/`eeAugThree_p35`/
   `dartNonColl2_p35`——上游 private、冻结栈缺失）。这些把五条根前提 +
   `hEE2` 供到：`hdiag`、双向 sector placement（`diagPlace_p35` 两次实例化，
   对角端点在 ρ→ι 开扇内）、`¬Collinear3 0 u x`、三邻居识别。
2. **循环表层**（`:6760–6892`）：`hs3DiagNe_p35`（对角端点 ≠ ρ/ι，从
   `hdiag` + kit）→ `hs3TabP_p35`（per-node 表谓词：σ、ι 留在邻居集且
   σ∘ι = ι∘σ = id——二元对合簿记的三元推广）→ `hs3NodeTab_p35`
   （v/w 处 `sigmaTable3_p35` 三元表 + 内点处 `eeAugNe_p35` 归约 +
   无条件二元表 `azimCycle_pairEE_p35`）。
3. **装配层**（`:6894–7144`）：`hs3DartEE_p35`（dart 分解，self_pairs 分支
   由 `hEEne` 杀灭）+ nn/ff 各 maps/inj/surj 六件（σ∘ι = ι∘σ = id 同时驱动
   双射与 per-dart `edge ∘ node ∘ face = id`）+ `HS_EXISTS3_p35`
   （逐字复用二元 `HS_EXISTS_p35` 的 `Hypermap` 八字段装配骨架：
   `permOfBijOn_p35` ×2 + `eePermOfHyp_p35` + 四 PermutesOn + `comp_eq_one`）。

## 3. 件清单（25 件；行号 = 终态 :行）

| 件 | 行 | 来源/形态 |
|---|---|---|
| `kchFFSubDart1_p35` | :6432 | 移植 LocalAuto35:12734 verbatim（private） |
| `azimSpec_rayShift_p35` | :6444 | 移植 LocalAuto35:13353 verbatim |
| `collinear3_rayShift_p35` | :6459 | 移植 LocalAuto35:13367 verbatim |
| `diagPlace_p35` | :6484 | 移植 LocalAuto35:13400 verbatim（R-b 单点 sector placement） |
| `eeAugNe_p35` | :6539 | 移植 LocalAuto35:13458 verbatim |
| `eeAugDiag_p35` | :6557 | 移植 LocalAuto35:13475 verbatim |
| `eeAugThree_p35` | :6590 | 移植 LocalAuto35:13507 verbatim |
| `dartNonColl2_p35` | :6606 | 移植 LocalAuto35:13528 verbatim |
| `nodeOfFan_apply_p35` | :6619 | 移植 re_block.lean verbatim |
| `twoNbrOfDart_p35` | :6630 | 移植 re_block.lean verbatim |
| `wedgeUnpack_p35` | :6644 | 移植 re_block.lean verbatim |
| `wedgeUnpackPair_p35` | :6651 | 移植 re_block.lean verbatim |
| `azimMidShift_p35` | :6660 | 移植 re_block.lean verbatim |
| `diagNotEdge_p35` | :6676 | 移植 re_block.lean verbatim（**hdiag 真证**） |
| `hs3DiagNe_p35` | :6760 | 新件：`w ≠ ρv ∧ w ≠ ιv`（hdiag + kit） |
| `hs3TabP_p35` | :6780 | 新件 def：per-node 循环表谓词 |
| `hs3NodeTab_p35` | :6793 | 新件主件：`hs3TabP_p35 V (E∪{{v,w}})` 全供出 |
| `hs3DartEE_p35` | :6878 | 新件：dart 分解（`{d.1,d.2} ∈ E' ∧ 两端 ∈ V ∧ 互相∈EE`） |
| `hs3NNmaps/inj/surj_p35` | :6894/:6906/:6922 | 新件：nn BijOn 三件 |
| `hs3FFmaps/inj/surj_p35` | :6940/:6952/:6968 | 新件：ff BijOn 三件 |
| **`HS_EXISTS3_p35`** | **:6994** | **public 主件** |

上游移植件中的两处 benign linter warning（`diagPlace_p35` 的 `hdiag`、
`eeAugThree_p35` 的 `hvrw/hviw` 前提在上游证明体内未引用）为 verbatim
保真的一部分，不改（上游同 warning）。

## 4. 探针与 axioms 实测

- 终态全文件探针（`probe.log`）：**EXIT=0、error = 0**、warning 54（全部为
  基线既有/移植件 benign，无新件引入的 error 级问题）；`lean -M 12000`
  全文件 10.5 s。
- axioms 探针（`axioms_probe.log`，抛离副本 `axioms_probe_tmp.lean` 尾附
  25 行 `#print axioms`）：**25/25 件全部
  `[propext, choice, Quot.sound]`**，其中
  `'Kepler.Text.HS_EXISTS3_p35' depends on axioms: [propext, choice, Quot.sound]`
  （private 件在抛离副本中显示为 `_private.axioms_probe_tmp.0.Kepler.Text.X`
  ——副本模块名所致；在交付文件中为 `Kepler.Text.X`）。
- 探针全程串行单进程、`nice -n 19`。

## 5. 接口前提与诚实残余

前提面 = 根 9 参（V E FF v w hfan hv hw hwv hsub）中取五条 + `hEE2`。
**残余唯一一条（R1）**：`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 从
`ConvexLocalFan V E FF` 的供出（HOL `LOFA_IMP_EE_TWO_ELMS` localization 化）
= 本栈既登记的 W3a 面（LA35Pre W2 注记 + lfVertKit 文档头），与二元版
`HS_EXISTS_p35` 完全同一前提面，本车道不闭、不伪闭。装配体内若后续由
`hfanAug` 或切片面 `w4pEE2OfSlice_p35` 形供给，替换式见 §1。

（brief 预案的 `hdiag` 显式前提**不需要**：R-e 整块移植后 `hdiag` 由
`hsub` 真证；`{v,w} ∈ E` 的退化情形无需分支——R-e 直接排除。）

## 6. 工程注记（复现要点）

- **unifier-spin 规避**：master 内 `have hncpv : ¬ Collinear3 0 v
  (ivsRhoNode1 FF v) := dartNonColl2_p35 …` 的**带注解 have 形**在装配上下文
  确定性触发 5M heartbeat `isDefEq`/`whnf` timeout（相同表达式在fresh
  上下文 / micro-probe 正常；同族 `rhoNode1` 形正常）。改为**无注解 have**
  （`have hncpv := dartNonColl2_p35 …`，类型由项推断）后 5 秒内通过——
  四件 ρ/ι 非共线 have 一律如此写（:6771–6774）。
- **subst 变量消除**：`by_cases h : u = v; · subst h` 会消除等式**右侧**
  变量——`hs3NodeTab_p35` 两分支的 sigma 表实例化必须用存活变量名
  （`(u := u)`）；`hEEne` 内改用 `rcases Classical.em` + `rw [huv] at hc`
  运输，完全避开 subst。
- 其余小坑：`Set.pair_comm` 前需 `show` 成对字面（EE 成员不展开 setOf）；
  `Prod.ext` 参数序 = (fst 等式)(snd 等式)；`exists_other_p35` 给
  `c ≠ x` 而 `azimCycle_pairEE_p35` 需 `x ≠ c`（`Ne.symm hcb`）。

## 7. 自报（调用数 / 墙钟 2×）

- 工具调用：约 **40 次**（远低于 110 上限）。
- 墙钟：会话净用时约 **75 分钟**（含 2 次全文件探针 10.5 s×、4 次
  scratch 探针 ~170 s×、超时定位二分 6 轮）；按 2× 估报 **~150 分钟**。
- 二进制对照物：主仓 tracked 零改动（全部草案/产物仅在本 lane_A 目录与
  $S）；未使用 `lake`；未触 `lean/.lake/`、`LA35Pre.*`、
  `LA35Sfx31u.ORIG.lean`、其他 `lane_*` 目录；`maxHeartbeats` 沿用文件头
  5000000（无超限 profile 需求——终态全文件 10.5 s）。
