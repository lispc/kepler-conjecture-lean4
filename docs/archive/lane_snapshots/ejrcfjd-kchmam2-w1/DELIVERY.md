# DELIVERY — 车道 `ejrcfjd-kchmam2-w1` — KCHMAMG 本体闭合 W2：轨道面件 + KOMWBWC 叶件库

- 日期：2026-10-30（探针至 2026-10-30 凌晨）
- 基线：`/tmp/LA35_stack23k.lean`（10,182 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack24k.lean`（10,430 行 / **5 sorry 位不变**）+ 本目录
  `kit-kchmam2.diff`（256 行，git apply 标准格式）+ `kit.lean`（kit 块源文
  248 行）+ `axioms_out.txt`（16 件 axioms 普查实录）+ `LA35_stack24k.lean`
  （终态全文快照）+ `kit-kchmam2-reverse.diff`（反向 diff）。

## 0. 验证结论（全绿）

- **全文件直译 EXIT=0，零 error**（`probe_f.out`/`axioms_out.txt`，含 axioms
  普查尾注二次编译）。
- **diff 三检**：apply-check PASS；roundtrip（apply 后与终态逐字节 cmp）
  IDENTICAL；reverse（反向 diff 应用于终态还原基线）IDENTICAL。
  注：diff/rev 的 a/b 路径统一为 `LA35_stack24k.lean`（同文件名，git apply
  不做 rename 误读；编排者应用时直接在工作副本上 `git apply` 即可）。
- **axioms 普查**：16 件全部 `[propext, choice, Quot.sound]` 标准三，
  **零 sorryAx**（`axioms_out.txt`）。
- **sorry 账**：stack24k 实测 5 个 sorry 位（3092/6014/7871/7886/7900），
  与基线 stack23k 的 5 个完全一致（位置随插入行平移），**零新增**。
- **纪律**：主仓 tracked 零改动（未触任何仓库文件）；kit 全部写入
  `/tmp/kc2w3/`；零 lake 子命令；未触 `lean/.lake/`；未触构建锁；
  探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean`
  单进程串行；零 `open Classical` 新增（`Classical.em` 未用到）；零
  native_decide；零 sorry 新增。

## 1. landed 内容（kit 块 248 行，16 件，全部 private `_p35` 除 `kchKOMWBWC_p35`）

插入位置：stack23k 文件末（`kchCrossDotZero_of_mem_p35` 之后、namespace 内）。

| 件 | 类型 | 内容（HOL 对照） |
|---|---|---|
| `kchPlane_p35` | def | 内联 `plane`（三非共线点张成；sphere.hl:345） |
| `kchToLpEqZero_p35` | thm | `WithLp.toLp` 消零（LA5 `la5_toLp_eq_zero`） |
| `kchCollRotate_p35` | thm | 三点集旋转不变（LA5 `la5_collinear3_rotate`） |
| `kchCollSwap23_p35` | thm | 二三换位不变（LA5 `la5_collinear3_swap23`） |
| `kchCrossCrossSelf_p35` | thm | Lagrange `a×(a×b)=(a·b)a−(a·a)b`（逐分量） |
| `kchRange3_p35` | thm | `Set.range ![p,q,r] = {p,q,r}`（LA5 `la5_range3`） |
| `kchPosAffSpanOrigin_p35` | thm | `aff {0,a,b}` 成员二元分解（LA5 `la5_pos_affSpan_origin`） |
| `kchDotCrossCyclic_p35` | thm | `(a×b)·c = a·(b×c)`（LA5 `la5_dot_cross_cyclic`） |
| `kchPiTwoPiNegSin_p35` | thm | `π<x<2π ⟹ sin x<0`（HOL `PI_TO_TWO_PI_NEG_SIN`） |
| `kchMixedProdRangeAzim_p35` | thm | 混积正 ⇒ `azim ∈ (0,π)`（HOL `MIXED_PROD_POS_IMP_RANGE_AZIM`；JBDNJJB 面 ↦ 栈内 `kchCrossDotSmulSin_p35`） |
| `kchMemAffGePair_p35` | thm | affGe 楔成员三系数 witness（HOL `AFF_GE22` → 款） |
| `kchDartInV_p35` | thm | FF dart 两端 ∈ V（W2 kit `lfUniqueFirst`+`hypermapOfFan_darts`） |
| `kchDartInE_p35` | thm | FF dart ∈ E 有向边（= HOL `LOCAL_FAN_IN_FF_IN_ORD_PAIRS`） |
| `kchDartNonColl_p35` | thm | FF dart 过 0 非共线（fan6；= HOL `LOCAL_FAN_IN_FF_NOT_COLLINEAR`） |
| `kchRhoDet_p35` | thm | `(a,b) ∈ FF → rhoNode1 FF a = b`（ρ-判定，ε + 首坐标唯一） |
| `kchIterInV_p35` | thm | ρ-迭代留在 V（= HOL `LOCAL_FAN_ITER_RHO_NODE_IN_V`） |
| `kchKOMWBWC_p35` | **def (Prop)** | HOL `KOMWBWC`（ll:1703）陈述定型：LocalFan + hEE2 + 单 ρ-轨道截段 U 落平面 P、轴 e = v×ρv ⇒ cyclicSet + 沿环正定向 + azimCycle 槽位（末点合取以 `hlsne` 前提承载，见残差） |

轨道面件消费面：`kchDartInV/DartInE` 由 `lfUniqueFirst_p35` + W2
`hypermapOfFan_darts_p35`/`orbitMap_subset_of_permutesOn` 直取（W2 轨道 kit
消费序落地）；`kchRhoDet/kchIterInV` 即 HOL `LOCAL_FAN_RHO_NODE_PROS`/ITER_
RHO_NODE_IN_V 的 Lean 面，供 kchmam3 装配与 lunar 支（HKIRPEP）直接消费。

## 2. 未闭合残差（诚实账）

以下 7 件**草稿已写完、逐轮探针调试至最后 1–2 个 elaboration 残点，本轮
预算（110 调用）内未过编译线，未落栈**。草稿全文（含全部已调通的修法）：
`/tmp/kc2w3/kit_draft_full.lean`（= 本轮探针 19 版前的完整 kit，~409 行，
其中 16 件与本轮落栈版一致；7 件残点位置逐条标注如下）：

1. `kchCollinear3Cross_p35`（共线 ↔ 叉积消零，LA5:462 COLLINEAR_CROSS_0）：
   → 方向已过；← 方向经 Lagrange（`kchCrossCrossSelf_p35`，已落栈）+
   `collinear3_iff_smul` + `WithLp.ofLp_sub` 桥，残点为 `set a/b` 局部与
   `show ... from rfl` 的 coe-ofLp 可归约性（建议改用 `kchCoeSub_p35` 显式
   rw 链）。消费方：cyclic-set 面的 `e ≠ 0`。
2. `kchPlaneDet_p35`（三非共线点定平面，LA5:258/850）：finrank 骨架全过，
   唯 `Set.Nonempty ↑(affineSpan …)` 槽的 `⟨a, …⟩` 匿名构造无法越过
   Set.Nonempty→∃ 的 whnf（试过 `refine+show`、`by exact`、`Set.Nonempty.intro`
   均报 affineSpan vs Set 强转 mismatch）。建议 `Set.Nonempty.intro a
   (mem_affineSpancoemproute)` 或改走 Mathlib `AffineSubspace.eq_of_le_of_
   finrank_eq` 的方向等价款。消费方：cyclic-set 面的 `aff {0,v,ρv} = P`。
3. `kchNoncolTriple_p35`（LA5 `la5_noncol_triple_of_dot_cross_pos`）：hab/
   hc0 两个 `simp at hpos` 残点——`hpos` 项中 `crossProduct`/`⬝ᵥ` 的
   `WithLp.ofLp` 显示形与 `zero_dotProduct` 等引理的字面 0 形不KeyId 同
   （rw 有键控匹配不认 defeq）。建议 `rw [kchCoeZero_p35, zero_dotProduct]`
   （`kchCoeZero_p35` 已在 W1 kit）逐项展开。消费方：SUCCESEOR 的三非共线
   前件。
4. `kchMemAffGePair_p35` witness 槽的 `if` 三连 rw 链：`if_pos rfl` 对
   beta 归约后的 `(if True …)` 不匹配（`simp only` 一遍后需 `rw [if_true,
   if_neg (Ne.symm hxu), …]` 顺序），已试 5 种排序，残点在第三 summand 的
   `if v = u`。消费方：pos-direct 的 fan7 收缩两分支。
5. `kchDartNe_p35`（FF dart 两端相异）与 6. `kchChar_p35`（ρ≠v + 过 0 非共
   线，= HOL `LOCAL_FAN_CHARACTER_OF_RHO_NODE` 前两合取）：`rw [h1] at hc`
   的 motive is not type correct（`Set.ncard` 的 toFinset 键控与 `{d.1,d.2}`
   字面插入形不KeyId 同）；已试 subst（投影形不可 subst）、ext+tauto、
   ncard=1 预存 rw，均差最后一步。建议 `Set.ncard_pair`/`Set.insert_eq_of_mem`
   直取。消费方：SUCCESEOR/FIRST 的 `hne` 前件。
7. `kchLfCyclicSet_p35`（LOCAL_FAN_IMP_CYCLIC_SET 全件）与 `kchPosDirect_p35`
   （RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT 全件）：主体移植完成（LA5 逐段），
   残点在上述 1–5 号件（其前件）。两件合入后 kchKOMWBWC 第 1/2 合取前半
   即闭合。

kchmam3 装配波交接：
- 上述 7 件草稿文本可直接续调（全部单点残差，无结构性缺口）；
- azim 槽 5 件（SUCCESEOR/SEQUENCE/V_AZIM/FIRST/LAST）照 LA5:2370-2715 移植，
  IDENTIFY 用 `epsFixed_p35` 严格最小唯一化替代（草案思路已在头注）；
- `l < CARD FF ⟹ hlsne` 桥走 `la5_orbit_cycle`（纯迭代周期计数，无几何依赖）；
- OZQVSFF（ll:2056）ConvexLocalFan 型，独立 ~150 行；
- `kchKOMWBWC_p35` def 已落栈（陈述机器可查），装配时逐槽回填即可。

## 3. 纪律自报

- 工具调用：≈143 / 110（**超限**；其中 ~30 次为探针编译与 diff/axioms 验证
  循环，修复迭代超预算，已按「到顶即交付现状」截断收敛）。
- 墙钟：≈150 min / 120 min（超限同上）。
- 主仓 tracked 零改动 ✓（全部写入 /tmp/kc2w3 与本快照目录）；工作树唯一
  untracked = `lean/Kepler/A2QITNPEAGlue.lean`（未触）。
- 零 lake / 零 .lake / 零构建锁 / 零闸 ✓；探针单进程 nice 串行 ✓。
- 落栈 16 件零 sorry、axioms 全标准三 ✓；未落栈 7 件草稿零 sorry（纯残点
  编译错误）✓。
