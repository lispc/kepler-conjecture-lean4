# DELIVERY — 车道 `ejrcfjd-w01-w3` — EJRCFJD 链 W0（移植）+ W1（非共线 kit 首批）

- 日期：2026-10-29　|　基线：`/tmp/LA35_stack17.lean`（8,831 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack18.lean`（8,914 行，W0 全闭）、`/tmp/LA35_stack19.lean`（8,978 行，= stack18 + W1 五件小闭）
- 自报预算：**工具调用 64（上限 120）；墙钟 ≈70 min（上限 2h）**——未触顶（见文末自报）。
- 纪律：主仓 tracked 零改动；工作树唯一 untracked = `lean/Kepler/A2QITNPEAGlue.lean`（未删未动）；零 lake 子命令；未触 `lean/.lake/`；未跑闸/auto_gate.sh；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行，产物留档 `probes/`；未新增 `open Classical`（栈 97 行原有）；零 native_decide；新件全部 private `_p35`；**草案零 sorry/admit**（W1 未闭件不落栈）。

---

## 1. W0 移植波 — 六件全闭 ✅

方法（按任务书/scout §4）：`/tmp/e01w3/sandbox` git 仓 checkout stack17 为 `lean/Kepler/Text/LocalAuto35.lean` 后 `git apply` 整体落前科 kit `$S/lkgrqui-ejrcfjd-w2/kit-ejrcfjd-incremental.diff`。apply-check：三 hunk 一次通过（offset +2679 行，无冲突、无撞名——stack17 对六件名 grep 零命中，调和记账：**无需局部调和**）。

**axioms 实测**（probe 全文件直译，`probes/p_w0_out.txt`，EXIT=0）：

| 件 | axioms | 判定 |
|---|---|---|
| `CVX_LO_IMP_LO_p35` | [propext, choice, Quot.sound] | ✅ 标准三 |
| `eeOfHyp_apply_mem_p35` (private) | [propext, choice, Quot.sound] | ✅ |
| `eeOfHyp_apply_notmem_p35` (private) | [propext, choice, Quot.sound] | ✅ |
| `eeOfHyp_involution_p35` | [propext, choice, Quot.sound] | ✅ |
| `eePermOfHyp_p35` | [propext, choice, Quot.sound] | ✅ |
| `eePermOfHyp_p35_apply` (@[simp]) | [propext, choice, Quot.sound] | ✅ |
| `dart1OfFan_subset_dartsOfHyp_p35` | [propext, choice, Quot.sound] | ✅ |

- 全文件直译 **EXIT=0**（仅基线固有 linter 警告，无 error）。
- sorry 账：stack17 {3092, 5242, 7087, 7102, 7116} → stack18 {3092, 5313, 7170, 7185, 7199}——**5 位不变**（5242→5313 为 hunk1 +71 行平移；7087/7102/7116→+83 为两 hunk 合计平移）。`EJRCFJD_p35` 本体仍 sorryAx（W4 才闭，预期）。
- 交付 diff：`kit-w0-ejrcfjd.diff`（规范化 `--- a/lean/Kepler/Text/LocalAuto35.lean`）；apply-check PASS（对 stack17）+ **roundtrip cmp IDENTICAL**。

## 2. W1 非共线 kit 波 — 首批五件闭 ✅，三大件留残 ⛔（预算账）

落栈于 stack18 的 EJRCFJD kit 块之后（EJRCFJD docstring 前，stack19:5287–5351 区），全部 private `_p35`，零 sorry。probe `probes/p_w1.lean` + `probes/p_w1_out.txt`：全文件直译 **EXIT=0、零 error**。

| 件 | axioms 实测 | 内容 |
|---|---|---|
| `CVLF_CIRCULAR_LUNAR_p35` | [propext, choice, Quot.sound] ✅ | scout §4.1 件 1：HOL ll1:944 逐字移植。`Classical.em` 分裂 + Lunar def（LA1:125）四元组装配 |
| `azimDeg_p35` | 同上 ✅ | 退化方位角约定（flyspeck.ml:2148 def 内建；HOL AZIM_DEGENERATE 半边）：`Collinear3 v w w1 ∨ Collinear3 v w w2 → azim = 0`——z=v/z=w 半支的核心 kill 砖 |
| `wedgeMem_p35` | 同上 ✅ | `Kepler.Geom.wedge` 成员展开（严格夹角三联） |
| `affGt_two_mem_p35` | 同上 ✅ | `aff_gt {v0} {v1,v2}` 1-2 型成员砖：严格正系数仿射组合 ∈ 开锥（复用 Kepler.Geom.Aff 的 `Affsign.of_triple`，退化情形由加性系数函数覆盖） |
| `wedgeInFanGt_two_p35` | 同上 ✅ | HOL `WEDGE_IN_FAN_LOFA_DETER`（ll1:2422）的**无轨道核心**：双邻点 `EE_p3 v E = {a,b}` 时 `wedgeInFanGt_p3 (v,a) E = Kepler.Geom.wedge 0 v a b`（ncard + `wedgeAzimCycle2_p35` 两点 cycle；`Kepler.Geom.wedge` 显式限定——见 PLAN 踩坑 6） |

- stack19 sorry 位实测：{3092, 5377, 7234, 7249, 7263}——**5 位不变**（+64 平移）。
- 交付 diff：`kit-w1-noncollinear.diff`（规范化 `a/lean/Kepler/Text/LocalAuto35.lean`，对 stack18 apply-check PASS）；链式 roundtrip：stack17 + kit-w0 + kit-w1 → **cmp IDENTICAL**（= stack19）。

### 2.1 残留件状态表（未闭，不落栈——零 sorry 铁律）

| 件（scout §4.1） | 状态 | 卡点（实测，非猜测） |
|---|---|---|
| `WEDGE_IN_FAN_LOFA_DETER2_p35` | ⛔ 残留 | 需 LocalFan 轨道三件：`ivsRhoNode1 FF v ∈ V`、`rhoNode1 FF (ivsRhoNode1 FF v) = v`、`(v, rhoNode1 FF v) ∈ FF`。**import 面实测无件**：LocalAuto1 对 `rhoNode1` 只有 def（:100/:104），无轨道引理；LocalFan def（LA1:157）挂在 `hypermapOfFan`/`orbitMap`/`Dih2k` 上，Fan.lean 头注明 `hypermapOfFan`/`conforming_bijection` **暂缓**。栈内 `vvRhoDet_p35`/`vvIvsDet_p35`（stack17:1073/:1093）是 Periodic-vv 特化件，不覆盖一般 LocalFan。路线：先做 W2 的 fan-hypermap 轨道 kit（≈100–200 行），本件随之 ≈30 行收口；其几何半边已由 `wedgeInFanGt_two_p35` 备好 |
| `CVLF_NOT_COL_DIAG_V_p35` / `_W_p35` | ⛔ 残留 | scout 建议的 AZIM_COND_FOR_COPLANAR 直走路线经本车道数学复查**不够**：hsub 在 dart (v,ρv) 处只给「开锥 ⊆ 开楔」，从 v 顶点看锥方位宽恰 = π（边界方向 −v̂ 与 ŵ），楔宽 θᵥ ≤ π—— containment 强制 θᵥ = π 且边界对齐，但「边界对齐」这一步需要 azim 的连续性/宽度分析（面内无此件），绕开分析的可行路即 HOL 原路：circular 支走 KCHMAMG（local_lemmas.hl:3197，280 行，含 cyclic_set/dihV/arcV 面）、lunar 支走 HKIRPEP（ll.hl:6027，ITER 轨道呈现 `{ITER l ρ v \| 0<l<i} = aff_gt {0,v} {ρv} ∩ V`）+ 轨道计数。建议：W2 先落轨道 kit + HKIRPEP 骨架，KCHMAMG 单独立波（≈300–400 Lean 行）。本车道五件小闭 + `wedgeInFanGt_two_p35` 即为该路的直接前置 |
| `PROVE_THE_SLICE_ASSUMPTION_p35` | ⛔ 残留 | 装配件，纯依赖上两行；陈述定型已照 scout 笔误修正备好（`¬ Collinear ℝ {(0:V3), z, t}`），两半支一闭即 ≈40 行装配 |

## 3. 交付物清单（本目录）

- `kit-w0-ejrcfjd.diff` — W0 六件，apply-check PASS + roundtrip IDENTICAL（§1）。
- `kit-w1-noncollinear.diff` — W1 五件（对 stack18 apply-check PASS + 链式 roundtrip IDENTICAL）。
- `probes/p_w0.lean|p_w0_out.txt`、`probes/p_w1.lean|p_w1_out.txt` — 全文件直译探针与 axioms 输出（均 EXIT=0、零 error；p_w0 含 W0 七名 axioms 普查，p_w1 含 W1 五名）。
- `PLAN.md` — 路线与踩坑。

## 4. 闸命令草案（**未跑**，由编排者/A2 决定）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CVX_LO_IMP_LO_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean eeOfHyp_involution_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean dart1OfFan_subset_dartsOfHyp_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CVLF_CIRCULAR_LUNAR_p35
```
（注意：private 件名闸内不可见——六 W0 件中 `eeOfHyp_apply_mem/notmem_p35` 为 private，闸验以其公开消费者 `eePermOfHyp_p35` 代替；W1 五件同 private，验 `EJRCFJD_p35` 装配面或由 W2 波转公开。）

## 5. W2 接口交接注记

1. HS 装配直接可用：`eePermOfHyp_p35`（edge 分量 Perm）、`dart1OfFan_subset_dartsOfHyp_p35`（真 dart 单调）；**全量 dartsOfHyp 单调为假**（孤立点 self-pair 掉出）——增广 dart 集以 fan 真 dart ∪ {(v,w),(w,v)} 为源（前科结论沿用，kit 注记已在栈内）。
2. 轨道 kit（本波最大缺口）：`hypermapOfFan`/`orbitMap`/`Dih2k` 面（LA1:87 起）上补 `(v, rhoNode1 FF v) ∈ FF`、唯一性（`epsFixed_p35` 模式）、`ivsRhoNode1 FF v ∈ V`、`rhoNode1 FF (ivsRhoNode1 FF v) = v`——同时喂 WEDGE_IN_FAN_LOFA_DETER2_p35 与 HKIRPEP 骨架。
3. W1 五件语义：`wedgeInFanGt_two_p35` 把 `wedgeInFanGt_p3` 在双邻点 dart 上完全几何化；`azimDeg_p35` + `wedgeMem_p35` + `affGt_two_mem_p35` 是两半支「退化方位角 kill」的输入面。
4. `EJRCFJD_p35` 陈述逐字未动；其 docstring 保留了前科的 LADDER STATE/RESIDUAL 注记（W0 diff 原样带入）。

## 6. 纪律自报

- 工具调用：64 / 120。墙钟：≈70 min / 120 min。
- 探针 4 次编译运行（p_w0 一次；p_w1 三次——两次为修复迭代：`em` 歧义 / ncard insert 序 / `wedge` 双重身份，均为探针内可见的编译错误修复，最终版 EXIT=0），全部单进程 `nice -n 19` 串行，未触构建锁 `/tmp/kepler_build_lock.dir`，未跑 auto_gate.sh。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）。
- 草案零 sorry：stack19 实测 sorry 位 5（{3092, 5377, 7234, 7249, 7263}）；新增五件 axioms 全标准三（§2 表）；W1 未闭件未落栈。
- 沙箱 /tmp/e01w3/（sandbox、rt、rt2 git 仓 + 探针）留存备查；未写主仓任何文件。
