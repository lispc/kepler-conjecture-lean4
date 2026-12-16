# DELIVERY — 车道 `rrcw-weak-p26`

目标件：`Kepler.Text.RRCWNS_WEAK_p22`（`lean/Kepler/Text/LocalAuto22.lean:2055`）
日期：2026-11-06　基线：`5ed1bb16`　打包时 HEAD：`fe386cfd`
结论：**DONE**（`#print axioms` = `[propext, Classical.choice, Quot.sound]`）

---

## 1. 交付物

```
~/c17_backup/lane_snapshots/rrcw-weak-p26/
├── patch.diff        # 96 insertions, 1 deletion, 单文件
├── DELIVERY.md       # 本文件
├── Evidence.md       # 机器事实（原始输出／行号／前后对照）
└── logs/             # 基线+落库后编译、axioms 探针、LA23 闭包、probe 源码
```

`git apply --check -p1 patch.diff`（在主仓、相对 `5ed1bb16` 的 blob）**RC=0**。
patch 只碰一个文件：`lean/Kepler/Text/LocalAuto22.lean`。

## 2. 变更内容（就两处）

1. **新增 1 行 import（+10 行说明注释）**：`import Kepler.Text.LocalAuto23`。
2. **`RRCWNS_WEAK_p22` 的证明体**：`  sorry`（1 行）→ 85 行真证明。
   **陈述 10 行逐字节未动**（`Evidence.md §6.1` 的 `diff` 空输出）。

没有任何别的声明被增删改；`sorry` 声明数 77 → 76，删掉的那条精确等于本目标
（`Evidence.md §3.1` 的逐条对齐证明）。

## 3. 需要编排者签字的一件事：新增 `import Kepler.Text.LocalAuto23`

这是本车道**唯一**的架构性改动，必须显式签字，因为它与 `LocalAuto22.lean`
文件头的一条既有约定冲突：

> "Same-wave lanes LocalAuto19-21/23-27 are NOT imported; any helper that would
> live there is carried as a `_p22` copy with a NEEDS marker."

**为什么绕不开（三条机器证据）**

1. 这条 HOL 装配链的 3 个不可替代引擎**全树各只有一份**，而 `_p22` 侧没有孪生：
   - `CIZMRRH`（`LocalAuto3.lean:2734`）——generic/circular/lunar 三分；
   - `JKQEWGV2_p23`（`LocalAuto23.lean:4759`）——`¬Circular`（深定理，k∈{4,5,6} 三分支）；
   - `JKQEWGV3_p23`（`LocalAuto23.lean:5165`）——lunar ⟹ 内角 `<π/2`。
   `grep -rn "^theorem CIZMRRH\|^theorem JKQEWGV2_p23\|^theorem JKQEWGV3_p23" lean/Kepler`
   实测只命中 LA3:2734 / LA23:4759 / LA23:5165 这一处一处**声明**（`CIZMRRH` 的
   另外 9 个文件是**调用点**，不是第二份声明）。
2. 其中 `JKQEWGV2` 是**逻辑上不可省**的：没有 `¬Circular` 就无法从三分得到
   `scsGeneric`（`generic` 与 `circular` 不可同真，而 `scs_generic` 只在非 circular
   时才可能成立）。HOL 自己在 `:2671` 第一件事就是引入它。
3. **无环**：`LocalAuto23` 的传递闭包 66 个模块，与"全树 import 了 LA22 的 5 个
   文件"（`LocalConcl`/`LocalAuto16`/`LocalAuto20`/`LocalAuto33`/`XwitccnKernel`）
   交集为空。实测编译 RC=0（成环会被 Lean 直接拒）。证据：`Evidence.md §9`、
   `logs/closure_LA23.log`。

**若编排者不接受这条 import**，则本件只能退回 BLOCKED（`JKQEWGV2` 的 k-trichotomy
体量远超本车道 450 行预算，不可能在 LA22 内重造）。**不建议**把定理搬到别的文件：
那会改 `#print axioms` 的名字面，且违反"陈述逐字不动"。

**替代方案（若要走 `_p22` 复制路线）**：已在 `LocalAuto22` 头部注释里注明本 import
的动机与闭包范围；若要回退，把该 import 换成 `_p22` 复制件是不可能的（`JKQEWGV2_p23`
一文件就 ~4000 行），因此本条 import 是**唯一**可行落法。

## 4. 验收对照

| 验收项 | 要求 | 实测 |
|---|---|---|
| `#print axioms Kepler.Text.RRCWNS_WEAK_p22` | `[propext, Classical.choice, Quot.sound]` | **命中**（`Evidence.md §4`，原始输出） |
| `LocalAuto22` 独立 `-o` 编译 | RC=0 / 0 error | **RC=0 / 0 error** |
| `sorry` 条数 | 恰好 −1 | **77 → 76**，且删的就是本目标 |
| 陈述 | 逐字不动 | **10 行 `diff` 空输出** |
| 禁 `axiom`/`sorry`(新)/`admit`/`native_decide` | 0 | **0**（目标 `#print axioms` 已反证无 `sorryAx`） |
| 主仓 tracked 零改动 | 收工干净 | **`git status --porcelain` 空**（见 §7 事故披露） |
| `patch.diff` | `git apply --check` 干净 | **RC=0** |

编译命令（唯一形态，并发 1）与复现脚本见 `Evidence.md §1/§12`。

## 5. 对 `RRCWNSJ_p26` 的影响：残余债从"整条 lunar 支"降到"两条 ear"

**这一步的定位**：`RRCWNS_WEAK` 是 Flyspeck 自己对 `RRCWNSJ` lunar 支的因式分解——
把 4 条 lunar-local 事实当假设收下，只做装配（`JKQEWGV2` + `CIZMRRH` +
`JKQEWGV3` + `INTERIOR_ANGLE1_AZIM` + `SYNQIWN`，HOL 证明体仅 50 行 tactic）。
上一车道（`rrcwnsj-p26`）已机器实测：`RRCWNSJ_p26` 三分里 generic/circular 两支可闭，
**唯一残余目标是 `⊢ scsGeneric v`（上下文里有一对 lunar 点）**
（`~/c17_backup/lane_snapshots/rrcwnsj-p26/Evidence.md §5`）。

本件落地后，那个残余目标**不再是"证 scsGeneric"**，而是"喂 `hl` 然后套用本定理"：

```
RRCWNSJ_p26 残余 = ∃ i w, Lunar (v i) w V E →  (四个 lunar-local 事实)
                   -- 然后 RRCWNS_WEAK_p22 直接给出 scsGeneric v
```

而这四个事实在 HOL 侧只有两个来源，正是 `RRCWNSJ.hl` 的两条 `SUBGOAL_THEN`：

| `hl` 的合取 | HOL 出处 | Lean 孪生 |
|---|---|---|
| `dist(vv i,vv(i+1)) ≤ 2h0`、`dist(vv i,vv(i+k-1)) ≤ 2h0` | `RRCWNSJ.hl:277` `B_LE_2h0_A_EQ2_IN_CASES_6` + `:817` `DIST_LE_2h0_IN_CASES_6` | `_p26`（LA26:234 / LA26:845，标准三） |
| `norm(vv(i+1))=2 ∨ dist(vv i,vv(i+1))=2` | **`RRCWNSJ.hl:282` `SUBGOAL_THEN`** | **无生成器** |
| `norm(vv(i+k-1))=2 ∨ dist(vv i,vv(i+k-1))=2` | **`RRCWNSJ.hl:534` `SUBGOAL_THEN`** | **无生成器** |

`grep -rn "= 2 ∨ ‖\|= 2 ∨ dist" lean/Kepler/Text/*.lean` 在干净树上只有 3 处命中：
`LocalAuto22:2062-2063`（**本定理的假设位**，即消费点）与 `LocalAuto25:2263`
（形状不同：`= 2 ∨ = 2*h0`）。**全树确实没有这两条 ear 的生成器。**

所以：**本 85 行把 `RRCWNSJ_p26` 的残余债从"整条 lunar 支（HOL 570 行 / Lean 全空）"
压到"两条 ear + 两条 `≤ 2h0` 的实例化"**，其中两条 `≤ 2h0` 已有 `_p26` 引擎，
真正缺的只剩那两条 `SUBGOAL_THEN`。

**我没有做、也不建议本车道做这两条 ear**（任务书明确"不要试图做它们"）。它们的
HOL 证明分别 ~10 行（`:282-290`、`:534-549`），但依赖 `BB_F_SUC_PRE` /
`DIST_EDGE_IN_BB_LE_2` / `REAL_ARITH` 的三分支比较；在 Lean 侧需要一个
`dist ≥ 2 → (dist = 2 ∨ ...)` 的分解 + `isScsV39` 的边下界，属独立工单。

## 6. 顺带核实的两条否定证据（省后续车道时间）

1. **`INTERIOR_ANGLE1_AZIM_p22`（LA22:1502）本身是 `sorry`**，全树无已证孪生。
   本证明**没有消费它**，而是用 `_p2` 词汇的 `DETER_RHO_NODE`（LA5:5598）+
   `PRE_IVS_RHO_NODE1_DETE`（LA5:6406）现证 `rhoNode1/ivsRhoNode1` 的定位（8 行）。
   使用那条 sorry 会让 `#print axioms` 带 `sorryAx`——§4 的实测反证了这一点。
2. **`LocalAuto1` 里的 `scsGeneric` 生产者全是 sorry**（`RRCWNSJ_concl`、
   `GSXRFWM_concl`），不存在"一行套用现成生产者"的捷径。

## 7. 事故披露（必须记账，已闭环）

施工中一条命令漏写 `--check`，把 patch 误 apply 到主仓的
`lean/Kepler/Text/LocalAuto22.lean`（`git status` 短暂出现 ` M`）。**同一分钟内**
`git restore` 还原，并核验：

```
git show HEAD:...LocalAuto22.lean | cmp - lean/Kepler/Text/LocalAuto22.lean   → 无输出
grep -n "theorem RRCWNS_WEAK_p22" lean/.../LocalAuto22.lean                   → 2055
git status --porcelain | wc -l                                                → 0
```

此后 `git apply --check` 用的是 dry-run 形态，未再改盘。收工状态：主仓
`git status --porcelain` **完全为空**。

## 8. 风险 / 后续动作（给编排者）

1. **下游重编**：`LocalAuto22.olean` 的 import 面变了，`LocalConcl`/`LocalAuto16`/
   `LocalAuto20`/`LocalAuto33`/`XwitccnKernel` 需要重建。这不是本车道能跑的
   （AGENTS §4 禁 Assembly 级 build），请编排者按常规波次处理。
2. **文件头约定**：已在 import 处写了 11 行块注释说明动机、闭包与签字请求；
   若签字通过，建议同时在 `LocalAuto22` 文件头的 "Same-wave lanes … NOT imported"
   段落加一句 `ERRATA`/例外说明（`docs/` 只增不改，故不改原文）。
3. **一条非 error 的 linter 警告**：`h2` 未直接引用（形参属陈述，不可改名）。
   若闸有 "新增 warning" 规则，需要豁免。
4. **对表**：建议在 `docs/priority-queue.md` §1（在飞）移除本件、§8 加一条日志；
   数字请引用本 DELIVERY（`RRCWNS_WEAK_p22` 标准三，LA22 sorry 77→76，实测
   `c0f6579d`，2026-11-06），不要另抄一份。
5. **不要**把本件的 import 当成先例去做 `LocalAuto19-21/24-27` 的批量 import：
   本件是"该定理在逻辑上必须要 `JKQEWGV2`"驱动的单点例外。

## 9. 与任务书的一处口径差异（说明，不是反驳）

任务书说"上一车道估计 ~90 行，引擎齐全"。实测：
- 行数：85 行证明 + 11 行 import 块 = 96 行，与 ~90 行估计吻合；
- "引擎齐全"在**语义**上成立（上面 3 个引擎都在树里且标准三），但在**可达性**上
  不成立——它们都不在 `LocalAuto22` 的原 import 闭包里。
  这正是本件唯一需要签字的地方，也是本车道花时间最多的地方（见 `Evidence.md §9`）。
