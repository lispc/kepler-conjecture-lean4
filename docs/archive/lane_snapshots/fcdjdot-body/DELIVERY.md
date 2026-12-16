# DELIVERY — lane `fcdjdot-body`（2-α 续作）

**状态：DONE。** `Assembly.lean` 的 `fcdjdot` 由 `sorry` 改为真证本体。

- `#print axioms Kepler.Assembly.fcdjdot` = **`[propext, choice, Quot.sound]`**（标准三，实测见 `Evidence.md` §3）
- Assembly 重编 **RC=0 / 0 error**，``declaration uses `sorry` `` **64 → 63**（本笔 −1）
- 本体：陈述 3 行 + 证明 57 行 = **60 行**（另 docstring 9 行）；`patch.diff` = 2 hunk，+75 / −6，
  只含 `lean/Kepler/Assembly.lean`，`git apply --check`（worktree 与 index）均过。

## 1. 改了什么

| hunk | 位置（HEAD） | 内容 |
|---|---|---|
| 1 | `4275-4280` | 删 `sorry` 桩（6 行），留 5 行指针注释 |
| 2 | `6705` 之后（`fnjlbxsCore` 尾、`cpnknxn` 前） | 插入 `fcdjdot` 的 docstring + **逐字陈述** + 真证本体 |

**patch 基准 HEAD = `33821f6f`。** 交工时主仓 HEAD 已推进到 `d7620b7f`（+4 笔：axiom 归零 /
IdLists 假闭合清 / xspace kit / 对表），但 `33821f6f..d7620b7f` 之间 `lean/Kepler/Assembly.lean`
**零改动**（`git diff --stat` 空），因此 patch 在 `d7620b7f` 上 `git apply --check`（worktree 与
`--cached`）同样通过（实测）。

## 2. 为什么把声明整体后移（必读）

四柱里三根本文件**后段** private 件：`bijScriptL`(:4453)、`scriptLAttainsMaxInBallAnnulus`(:4755)、
`fnjlbxsCore`(:6247)。Lean 声明顺序要求消费方在生产者之后，原地(:4277) 无法引用；替代方案是把
~1,800 行柱件整体前移（diff 与风险都大得多）。因此：**陈述逐字不动，只把声明整体搬到 `fnjlbxsCore`
之后**（`stmt_head.txt` vs `stmt_new.txt` diff 为空，已实测）。文件里唯一消费者是 `textCapstone`
(:7088)，在搬移点之后，顺序不受影响。

## 3. 本体结构（HOL `FNJLBXS-compiled.hl:1766-1797` 逐步镜像）

1. 柱① `scriptLAttainsMaxInBallAnnulus` → `W1` + 最大性；`12 < scriptL W1`（HOL `REAL_LTE_TRANS`
   ↦ `lt_of_lt_of_le`）。
2. 柱② `fnjlbxsCore W1` → `V, φ`：`Set.BijOn φ W1 V`、`Packing V`、`V ⊆ ballAnnulus`、逐点保范、
   每点「ESTD-孤立 或 surrounded」。
3. 柱④ `bijScriptL` → `scriptL W1 = scriptL V`；`localAnnulusInequalityScriptL` + `12 < scriptL V`
   → `¬ localAnnulusInequality V`；同时把 `W1` 的最大性搬到 `V`。
4. 柱③ `DLWCHEM_full`（吃 `hpa : PackIneqDefA`，`PackIneqDefA` def-unfold 到 `packIneqDefAP22`）
   → `V.ncard = 13 ∨ 14 ∨ 15`。
5. ESTD 侧（`∀ v ∈ V, surroundedNode V (ESTD V) v`）：孤立点反证排除 —— `ECTC ⊆ ESTD`
   （`dist = 2 ≤ 2·h0 = 2.52`）→ `isolatedNodeNormECTC` 给 `‖v‖ = 2`；ESTD-孤立给
   `∀ u ∈ V, u ≠ v → 2·h0 ≤ dist u v`；`XULJEPR_full` 给 `localAnnulusInequality V`，撞 `¬local`。
6. ECTC 侧（`surroundedNode V (ECTC V) v ∨ ‖v‖ = 2`）：`by_cases` + `notSurroundedNodeNormECTC`。

零 `axiom`/`sorry`/`admit`/`native_decide`；零新增 sorry；未改任何既有陈述。

## 4. 验收实测（原始日志 `logs/`）

| 项 | 基线（HEAD 原样） | 改后 |
|---|---|---|
| Assembly 编译 | RC=0 / 0 error / real 117.99s | **RC=0 / 0 error / real 106.88s** |
| `declaration uses sorry` | 64 | **63**（−1） |
| 根面 block（`the_kepler_conjecture_from_interfaces`） | 628 行 | **628 行（逐字节相同）** |
| e2e block（`the_kepler_conjecture_e2e`，Final 重编） | 628 行 | **628 行（逐字节相同）** |
| 四柱 axioms | — | ①/②/③/④ 全部 `[propext, choice, Quot.sound]` |
| `fcdjdot` axioms | `[propext, sorryAx, choice, Quot.sound]`（HEAD olean） | **`[propext, choice, Quot.sound]`** |

## 5. 勘误（相对工单，AGENTS §7：以机器证据为准）

1. **根面 628 → 627 不成立。** `#print axioms` 输出公理名集合（去重），`sorryAx` 仍由锥内其余
   sorry 声明（hNL 77 等）带入，故根面行数与内容逐字节不变。本笔真实收益是
   **本文件 sorry 64→63** + `fcdjdot` 自身转标准三；根面行数下降属 M3（锥内 sorryAx 清零）。
2. 首次编译 RC=1（`Assembly.lean:4279:26`，`unexpected token '/-!'`）：指针注释误用 doc comment
   形式；已改 `/- ... -/`。`logs/work_build1.log` 留档。
3. 编译期两次 RC=1 系**并发 `lake build` 重建共享 `.lake/build`** 时依赖 olean 被删
   （`PackingAuto21` / `LocalAuto35`），非本笔代码问题；最终两次编译都在同一稳定依赖树上完成。

## 6. 落库指引

```
cd ~/repos/kepler-conjecture-lean4
git apply --check patch.diff && git apply patch.diff
cd lean && bash scripts/auto_gate.sh Kepler/Assembly.lean Kepler.Assembly.fcdjdot
```

- 已有文件无需 `git add -N`；diff 非零删除豁免不适用（删的就是那 6 行 `sorry` 桩，属本笔应删面）。
- 闸后若通过：一笔 commit，message 写「fcdjdot 真证落地（四柱拼装，−1 sorry / 0 新增公理）」。

## 7. 文件清单

```
patch.diff            相对 33821f6f，仅 lean/Kepler/Assembly.lean
Assembly.lean         改后全文（= HEAD + patch，md5 与 patch 一致）
Evidence.md           全部实测与原始输出
DELIVERY.md           本文件
stmt_head.txt / stmt_new.txt   陈述逐字比对两段
genprobe.sh           在文件内插 #print axioms 生成 probe 源
build.sh              standalone 编译封装（等并发 lake build 静默 + nice）
logs/                 base_build2 / work_build2 / work_build1（失败）/ probe_build / final_base /
                      final_work / probe2 原始日志 + 根面/ e2e 块抽取 + leanpath.txt
```

## 8. 未解决

- 无阻断项。可选后续（非本车道）：
  ① 柱件位置是否前移以撤掉「声明搬家」的指针注释（纯整理，另一笔）；
  ② 根面 628 的 `sorryAx` 欠账 = M3 面（hNL 77 + 其余锥内 sorry），不在本笔范围。
