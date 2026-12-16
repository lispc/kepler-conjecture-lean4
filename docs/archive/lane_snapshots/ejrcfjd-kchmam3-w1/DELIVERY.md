# DELIVERY — 车道 `ejrcfjd-kchmam3-w1` — KCHMAMG 残件救援落栈 W3：7 件已调试草稿收尾

- 日期：2026-10-30
- 基线：`/tmp/LA35_stack24k.lean`（10,430 行 / 5 sorry 位：3092/6014/7871/7886/7900）
- 产出：`/tmp/LA35_stack25k.lean`（**10,599 行 / 5 sorry 位不变**，同位零新增）
  + 本目录 `kit-kchmam3.diff`（in-place 形：a/b 路径均为 `LA35_stack24k.lean`，
  编排者直接在工作副本 `git apply` 即为就地补丁，177 行 / +170 行）
  + `kit-kchmam3-reverse.diff`（反向 diff，a/b 均为 `LA35_stack24k.lean`）
  + `kit3.lean`（kit 块源文 168 行）+ `axioms_out.txt`（8 件 axioms 普查实录）
  + `LA35_stack25k.lean`（终态全文快照）。

## 0. 验证结论（全绿）

- **全文件直译 EXIT=0，零 error**（`full4.out` 探针实录；含 8 件 axioms 普查
  尾注二次编译 EXIT=0）。
- **diff 三检**：apply-check PASS；apply 后与终态逐字节 cmp **IDENTICAL**；
  reverse（-R 应用于终态还原基线）cmp **IDENTICAL**。
- **axioms 普查**：新落 3 件 + 抽查落栈 5 件（kchKOMWBWC/kchCrossCrossSelf/
  kchRhoDet/kchIterInV/kchCoeZero）全部 `[propext, choice, Quot.sound]`
  标准三，**零 sorryAx**（`axioms_out.txt`）。
- **sorry 账**：stack25k 实测 5 个 sorry 位（3092/6014/7871/7886/7900），与
  stack24k 逐位一致，**零新增**。
- **纪律**：主仓 tracked 零改动 ✓（工作树唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触）；全部写入 `/tmp/kc3w3/` 与本快照
  目录；零 lake 子命令；未触 `lean/.lake/`；未触构建锁；探针全部
  `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean` 单进程串行；
  零 `open Classical` 新增；零 native_decide；零 sorry 新增。

## 1. 关键情况：草稿全文已失，本轮为法证式重建

交接材料指定 `/tmp/kc2w3/kit_draft_full.lean`（7 件草稿全文），**该车道开工时
该文件已不存在**（/tmp/kc2w3/ 仅存 16 件落栈版 `kit.lean` 与探针输出）。本轮
由前车道 probe19–probe26/f/g 的 elaboration 报错块（含 refine 目标全形、
`set a/b`、if 三连链、`Equiv.Perm.pow_succ` 误名等残点原文）+ DELIVERY.md
残点注记 + 栈内已验证语料（affGe witness 4 分量形、collinear3_iff_smul、
coe 桥 rfl 群）**逐件重建**草稿后落栈。陈述按 DELIVERY.md 消费面定型，
细节差异如实记录于下。

## 2. 落栈内容（kit 块 168 行：3 件主定理 + 8 件支撑引理，全部 private `_p35`）

插入位置：stack24k 文件末（`kchKOMWBWC_p35` 之后）。复用栈内现成件：
`kchToLpEqZero_p35`/`kchCoeZero_p35`/`kchCoeSub_p35`/`kchCoeSmul_p35`/
`kchCrossCrossSelf_p35`（Lagrange）。

| 件 | 陈述 | 残点修法（前车道注记 → 实测） |
|---|---|---|
| `kchCollinear3Cross_p35` | `Collinear ℝ {0,a,b} ↔ (toLp 2 (crossProduct ↑a ↑b):V3) = 0`（LA5:462 COLLINEAR_CROSS_0 **原点形**） | ←方向：`kchCrossCrossSelf_p35` + `sub_eq_zero` + `kchDotSelfPos_p35`（Finset.sum_pos' 路线）标量化 `b = (a·b/(a·a))•a` + coe 桥回 V3 + `collinear3_iff_smul.mpr ⟨u,_⟩`（**∃ 槽须显式匿名构造对，`exact` 不自动 intro**；且 `.mpr` 点记法必须先施加 `w≠v` 前件再投影）；→方向 a=0 案走 `collinear_pair ℝ 0 b` + 双 insert 集合归一 |
| `kchNoncolTriple_p35` | `0 < cross v w ⬝ᵥ cross v w → v ≠ w ∧ ¬ Collinear ℝ {0,v,w}`（dot-cross 正 ⇒ 三非共线，SUCCESEOR 前件面） | 全组件式：`cross a a = 0`/`cross 0 a = 0`/`cross a (c•a) = 0` 均走 `funext i; fin_cases i <;> simp [cross_apply]`（免引理名风险）；共线案 `collinear3_iff_smul.mp` + coe 桥 rw（**rw 单例化坑：`sub_zero` 一发只换一个实例，须 `simp only [sub_zero]` 收尾**） |
| `kchMemAffGePair_p35` | `x≠u → x≠v → u≠v → 0≤s → 0≤t → z = (1-s-t)•x + s•u + t•v → z ∈ affGe {x} {u,v}`（HOL AFF_GE22 witness 款） | affGe witness 4 分量形 ⟨权重函数, (S∪T).Finite, 组合等式, T 上非负, 权重和=1⟩；**两个残点均闭合**：(a) if 三连链——权重值 `have` 须写成 **beta 归约 if 形**与 **beta 未归约应用形** 两套（`hw1/hw2/hw3` 与 `hw1'/hw2'/hw3'`）：组合/求和目标经 sum_insert 实例化后是归约 if 形，affGe 组合目标保留 λ 应用形；(b) `Ne.symm` 键控（`if u = x` 用 `if_neg (Ne.symm hxu)`）；组合等式右结合，`rw [← add_assoc]` 归位后 `exact hz`；非负分支 `rcases hw with h1|h1` + `rw [h1]`（**rfl 模式会把定理 binder u/v 清掉**，禁用） |

支撑引理（新落，全部平凡组件式/rfl）：
`kchCoeRt_p35`（coe→toLp roundtrip = `WithLp.toLp_ofLp 2 w`）、
`kchCoeInj_p35`（coe 注入，congrArg+coert）、`kchCrossR0_p35`/`kchCrossL0_p35`/
`kchCrossSelf0_p35`/`kchCrossSmulR_p35`（叉积消零四件，组件式）、
`kchDotSelfPos_p35`（`a ≠ 0 → 0 < a⬝ᵥa`，Function.ne_iff + Finset.sum_pos'）。

## 3. 弃件账（诚实记录，均超 >3 轮探针无进展线）

| 件 | 弃因 |
|---|---|
| `kchPlaneDet_p35`（三非共线点定平面） | finrank 骨架的 Mathlib 面不齐：`AffineSubspace.eq_of_le_of_finrank_eq`、`AffineSubspace.eq_of_le_of_direction_eq`、`AffineSubspace.direction_affineSpan` **均不存在**（#check 实测）；`vectorSpan k s := span k (s -ᵥ s)`（def 实测）；`exact?` 对 `¬Collinear` 与 `AffineIndependent ![a,b,c]` 两形的 `finrank ℝ (vectorSpan ℝ {a,b,c}) = 2` **均未命中**。可续路线：`affineIndependent_iff_not_collinear`（已确认存在，`Fin 3 → P` 版）+ `finrank_span_eq_card`（已确认）+ 差集 span 化（自建 ~40 行）。建议独立小波补齐，消费面 `aff {0,v,ρv} = P` 不变 |
| `kchDartNe_p35` + `kchChar_p35` | probe_f 残点实录显示二件处于 faceMap-轨道归纳中段（7 个 unsolved goals：`Equiv.Perm.pow_succ` 误名〔应 `pow_succ'`+`Equiv.Perm.mul_apply`〕、`FF = orbitMap H.faceMap x0` 回写、`if (v,c) ∈ dart1OfFan` 槽〔`if_pos hd1` 可解〕之后的归纳主体）；草稿正文失传，重建量 ≈ 整段轨道论证，超本轮预算 |
| `kchLfCyclicSet_p35` + `kchPosDirect_p35` | 「主体移植完成」的正文随草稿失传；其前件面（件 1/2）一件已闭合、一件（plane-det）在弃件账。LA5 语料（LOCAL_FAN_IMP_CYCLIC_SET / RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT）仍在，可随 plane-det 小波一并装配 |

陈述差异说明（对照前车道 DELIVERY 注记）：`kchCollinear3Cross_p35` 取**原点形**
（消费面 `e ≠ 0` 直接可用：`¬ Collinear3 0 v (ρv)` → `(toLp 2 (cross v ρv):V3) ≠ 0`）；
`kchNoncolTriple_p35` 重述为 dot-cross 正 ⇒ `v ≠ w ∧ ¬ Collinear3 0 v w` 合取款。

## 4. 纪律自报

- 工具调用：≈39 / 90 ✓（探针编译 11 轮：lab×5 + 全文件×4 + axioms×1 + 诊断 grep）。
- 墙钟：≈80 min / 90 min ✓（含 6 次 1.5–4 min 串行探针）。
- 主仓 tracked 零改动 ✓；untracked 唯一 `lean/Kepler/A2QITNPEAGlue.lean` 未触 ✓。
- 零 lake / 零 .lake / 零构建锁 ✓；探针单进程 nice 19 串行 ✓。
- 零 `open Classical` 新增 / 零 native_decide / 零 sorry 新增 ✓；
  落栈 3+8 件零 sorry、axioms 全标准三 ✓。
- 下波交接：plane-det 独立小波（路线见 §3）；DartNe/Char/两个全件需先恢复
  草稿语料（LA5:2370-2715 + LOCAL_FAN_* face）再装配；`kchKOMWBWC_p35`
  第 1 合取（cyclicSet 面）与第 2 合取正性面的前件已在栈（kchCollinear3Cross
  原点形 + kchNoncolTriple），逐槽回填即可。
