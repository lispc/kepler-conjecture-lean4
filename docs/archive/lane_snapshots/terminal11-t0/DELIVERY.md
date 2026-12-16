# DELIVERY — lane `terminal11-t0`（LA1 `main_nonlinear_terminal_v11` 109 展开 + 访问器）

- 主仓：`~/repos/kepler-conjecture-lean4`
- 工单基线 HEAD：**1c0b328f**；验收时实际 HEAD：**ceef5a91**（期间另有 a34cb699；三个 HEAD 下
  `lean/Kepler/Text/LocalAuto1.lean` 的 blob 完全相同 = `27d52d37`，kit 对三者均可应用）
- 日期：2026-11-03
- 工单：`docs/scouts/terminal11-scout.md` §2.3-1 / §4.1 T0；`docs/scouts/EMISSION-RUNBOOK.md` / `nli-farm-runbook.md`（只读）
- 状态：**A 完成；B 访问器完成、证书 glue 按工单留下波（554 分片不构建）；C 如实记录。**

---

## 0. 结论（给编排者）

| 验收项 | 结果 |
|---|---|
| LA1 standalone RC | **0**（5123 行，0 error；78 条 `declaration uses sorry` 警告 = HEAD 79 减去被撤掉的 terminal 占位 1 条，全部是既有件；见 Evidence §2） |
| `def main_nonlinear_terminal_v11 : Prop` | name/type **冻结**；body 从 `sorry` 换成 HOL 同构查表式 |
| 109 展开 | **109/109 具名 `mainEstimate_<idv>` 声明**（全部未证 = 109 计数债）；id 清单与 `Assembly.IdLists.mainNonlinearTerminalV11Ids` **逐条同序**（机器核） |
| 样例 4717061266 | 陈述 + 访问器 + `rfl` 查表等式已落；**证书 glue 未做**（需 554 文件构建，oleans 不在本 checkout）→ T1 工单 §6 |
| `#print axioms main_nonlinear_terminal_v11` | **`[propext, choice, Quot.sound]`**（标准三；**无 sorryAx**——见 §5 的口径修正） |
| sorryAx 仍在何处 | `Kepler.Assembly.nliMainNonlinearTerminalV11` = `[sorryAx]`；`nliMainNonlinearTerminalV11Ids` = `[propext, sorryAx, choice, Quot.sound]`；`LocalConcl.mnt11_anchor` 源码仍 `:= sorry` |
| `git apply --check` | **PASS**（对 ceef5a91；LA1 blob `27d52d37` 与 1c0b328f/a34cb699 相同） |
| 新件零 sorry/admit/native_decide | **是**（新 block 零 `sorry`/`admit`/`native_decide` 字样；源码 sorry 计数 86 → 84，−2 = 撤掉旧 `def := sorry` + 旧 docstring 提及；`declaration uses sorry` 警告 79 → 78） |
| 零新 import | **是（零新 import）**：撤回 `IneqClosureDefs`，把 block 用到的 **11 个 ICD 定义**逐字本地化（`_t11` 后缀，含传递引用 `matan`/`node2Y`）；import 清单与 HEAD 逐行相同（9 条），见 Evidence §5 |
| 农场/G4/554 分片/lake | **未跑**（全部按硬约束） |
| 预算 | ~85 次工具调用 / ~2.0h（≤120 / ≤3h；含 v1 打回后的 v2 修复） |

**一句话**：黑盒 Prop 已变成 **109 条可数、可派工的具名陈述债** + 与 HOL `get_main_nonlinear` 同构的
访问器；`main_nonlinear_terminal_v11` 本体仍未证明（Assembly 骨架 `nliMainNonlinearTerminalV11`
仍是 `sorry`），这是 T0 的预期暴露，不是闭合。

---

## 1. 改动与交付件

| 文件 | 改动 | 说明 |
|---|---|---|
| `lean/Kepler/Text/LocalAuto1.lean` | **+1190 / −4**（3937 → 5123 行） | `kit-terminal11-t0.diff`（仓相对双头；单 hunk；**import 零改动**） |

- `Work.lean` = HEAD + kit 的整文件拼接态（5123 行；与 `git apply` 后的文件 **cmp 逐字相同**）。
- kit sha256 = `40d03175e1fb834b6278651ed819b56142ce895be30bb7f8857e7b127f5def45`；
  Work sha256 = `3101acf26653baa775522a17d9ff8f394ee34d9b99649d01ddfe55e1490d09d4`。
- 仓内 tracked **零改动**；验收末次 `git status --porcelain` 为空（期间另一车道的
  `docs/lane-archives/pa25-farm-plan/` 已由其自行在 ceef5a91 落库，非本车道产物）。
- 未触 `lean/.lake/`；未用 `lake`；未运行农场/G4/554 分片构建。

kit 形状：

```
 lean/Kepler/Text/LocalAuto1.lean | 1194 ++++++++++++++++++++++++++++++++++++++
 1 file changed, 1190 insertions(+), 4 deletions(-)
```

**单 hunk**：LA1:976 起的旧 docstring + `def ... := sorry`（5 行）→ 新 block（1194 行）。
**import 段零改动**（与 HEAD 逐行相同，9 条）。

### 1.1 v1 打回与 v2 修法（position 4b，Text 七根）

v1 曾给 LA1 加 `import Kepler.Text.IneqClosureDefs`。整树 root 在 `LocalBridge` 处失败：

```
error: Kepler/Text/LocalBridge.lean:37:0: import Kepler.Text.IneqClosureDefs failed,
  environment already contains 'Kepler.Text.sqrt3' from Kepler.Text.PackingAuto22
```

根因：`LocalBridge` 同时可见 `PackingAuto22`（`Kepler.Text.sqrt3`，:176）与
`IneqClosureDefs`（同名 twin，:719）；v1 的冲突检查只对拍了 LA1 自身与其单文件 import 闭包，
没有覆盖“两个 root 同时可见”的并集。v2 删除该 import，把 block 实际用到的 ICD 定义
逐字本地化（见 §2.0），import 清单恢复为零新增。

---

## 2. A：109 合取展开的形态（与 HOL 同构）

HOL 侧（`terminal.hl:26-44`）：过滤 `Ineq.ineqs` 的 `Main_estimate` 标签 → 按注册表序
`end_itlist (curry mk_conj)` 左结合合取 → `new_definition main_nonlinear_terminal_v11`；
消费侧 `get_main_nonlinear "<idv>"` 取支。

Lean 侧（LA1，name/type 冻结）：

```lean
def mainNonlinearTerminalV11Ids_t11 : List String := [ ...109 条，逐条同序... ]

noncomputable def get_main_nonlinear (id : String) : Prop :=
  match id with
  | "2125338128" => mainEstimate_2125338128
  ...
  | "4717061266" => mainEstimate_4717061266
  | _ => True            -- HOL lookup 是偏函数；定义域不变量 = id ∈ 上述清单

def main_nonlinear_terminal_v11 : Prop :=
  ∀ id ∈ mainNonlinearTerminalV11Ids_t11, get_main_nonlinear id
```

- `∀ id ∈ ids, ...` 是有限合取的 Lean 标准形（对 109 条清单逐点展开 = HOL 的左结合合取）；
  每条合取项是**独立具名声明** `mainEstimate_<idv>`，因此 109 条子债在环境/树里可数、可单独派工。
- 每条 `mainEstimate_*` 的形态 = HOL `ineq [(lo,x,hi);...] body` 的逐字镜像：
  `∀ y1..y6, lo1 ≤ y1 → y1 ≤ hi1 → ... → body`（`ineq` 的 HOL 定义见 sphere.hl:27：
  `a ≤ x ∧ x ≤ b ⇒ ineq xs c`；implication-chain 与 IneqPilot 样板同形）。
- 109 条 id 清单与 `Assembly.IdLists.mainNonlinearTerminalV11Ids`（IdLists.lean:369）
  **逐条同序相同**（脚本核；见 Evidence §4）。
- 访问器：
  - `get_main_nonlinear_of_mem : id ∈ ids → main_nonlinear_terminal_v11 → get_main_nonlinear id`
  - `main_nonlinear_terminal_v11_4717061266 : main_nonlinear_terminal_v11 → mainEstimate_4717061266`
  - `get_main_nonlinear_4717061266 : get_main_nonlinear "4717061266" = mainEstimate_4717061266 := rfl`
  - `main_nonlinear_terminal_v11_EAR_DELTA_X4_inputs`：一次取 8346775862 + 8631418063
    （HOL terminal.hl:2279 的双取支模式样例）。
- 全表对齐：probe `logs/probe_alignment_109.lean` 对 **109 条逐一** `example : get_main_nonlinear "<id>" = mainEstimate_<id> := rfl`，
  standalone RC=0（`logs/probe_alignment_109.log`）。

### 2.0 零新 import：本地化的 ICD 词表（v2 修复）

首版 `import Kepler.Text.IneqClosureDefs` 触发 `Kepler.Text.sqrt3` 双定义冲突（§1.1），v2 删除该
import，并把 block 实际用到的 11 个 ICD 定义**逐字复制**到 LA1（`_t11` 后缀；bodies 由
`logs/gen_block.py` 从 `IneqClosureDefs.lean` 机械提取，仅改 def 名）：

| # | ICD 原名 | LA1 本地名 | HOL 锚 | 引用处 |
|---|---|---|---|---|
| 1 | `matan` | `matan_t11` | sphere.hl:728-731 | `dihXDivSqrtdeltaPosbranch_t11` 体内（传递） |
| 2 | `rotate2` | `rotate2_t11` | sphere.hl:654-655 | `tauResidualX_t11` |
| 3 | `rotate3` | `rotate3_t11` | sphere.hl:657-658 | `tauResidualX_t11`、`taumX_t11` |
| 4 | `dihXDivSqrtdeltaPosbranch` | `dihXDivSqrtdeltaPosbranch_t11` | nonlin_def.hl:138-142 | `rhazimXDivSqrtdeltaPosbranch_t11` |
| 5 | `delta4SquaredX` | `delta4SquaredX_t11` | sphere.hl:835-836 | `mainEstimate_5744538693` |
| 6 | `tameTableD` | `tameTableD_t11` | sphere.hl:803-805 | `mainEstimate_5026777310a` |
| 7 | `node2Y` | `node2Y_t11` | sphere.hl:222 | `rhazim2_t11`（传递） |
| 8 | `rhoICD` | `rhoICD_t11` | sphere.hl:201 | `rhazim_t11` |
| 9 | `rhazim` | `rhazim_t11` | sphere.hl:211 | `rhazim2_t11`、`taumX_t11` |
| 10 | `rhazim2` | `rhazim2_t11` | sphere.hl:226 | `taumX_t11` |
| 11 | `cayleyR` | `cayleyR_t11` | leg/cayleyR_def.hl:32 | `mainEstimate_4680581274_delta_issue_cayleyR` |

`x1DeltaX` / `sqrt3` / `lfun` 在新增行里 0 处引用；`rhoICD_t11` 只依赖 SphereKit 的
`const1`/`ly`，`matan_t11` 只依赖 `Real.*`，无间接 ICD 引用。import 清单与 HEAD 逐行相同（9 条）。

### 2.1 陈述搬运的机械保证

- 109 条由 `logs/gen_block.py` 从 `records_109.json`（侦察快照逐字清单）**程序化生成**，
  再经 HOL→Lean 词表映射（`y_of_x→yOfX`、`delta_y→deltaY`、`#D→(D:ℝ)`、`&N→(N:ℝ)`、
  `\/→∨`、`pow 2→^ 2` 等）；人工复核全部 109 行。
- 3 条 HOL 源内含 `//` 注释行（78/79/80），按注释语义**剥除被注释掉的析取项**后搬运
  （源文 `// removed 2013-05-26 ...`）；其余逐字。
- 35 条 hex 耳（`7550003505 i j k`）按 HOL `mk_ineq_hex`（main_estimate_ineq.hl:904）的
  `nth` 表程序化展开：`r755D234/D126/D135`（d 槽）、`r755C234/C126/C135`（c 槽）、
  `s45 := if i234 = i126 then y6 < y4 else False`、`s56 := if i126 = i135 then y5 < y6 else False`，
  盒 = `[2,2.52]^3 × [3.01,3.915]^3`。
- 3 条高维原形（10/9 元）逐字搬运（box 与 body 均与 main_estimate_ineq.hl:1389/1422/1455 对照）。

---

## 3. 109 展开表（编号 / id / Lean 声明 / HOL 源 / 路线 / T0 状态）

路线取自 `docs/scouts/terminal11-inventory.tsv` 的逐条处置列（A=证书在库待粘合；
B=farm 发射，其中 35 条为 hex 模板族；C=prep 形路线）。**注意**：scout §2.1 的
“B 89（直发 54 + hex 35）”把 2 条 C 路线重复计入了直发；逐条清单的实际分桶是
**A 20 / B 87（52 直发 + 35 hex）/ C 2 = 109**（见下表逐行）。

| n | idv | Lean 声明 `Kepler.Text.mainEstimate_*` | HOL 源 | 路线（scout §2.1） | T0 状态 |
|---|---|---|---|---|---|
| 1 | `2125338128` | `mainEstimate_2125338128` | main_estimate_ineq.hl:1948 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 2 | `2445657182` | `mainEstimate_2445657182` | main_estimate_ineq.hl:1931 | B farm 发射 | 陈述已落 / 未证 |
| 3 | `9096461391` | `mainEstimate_9096461391` | main_estimate_ineq.hl:1913 | B farm 发射 | 陈述已落 / 未证 |
| 4 | `8495326405` | `mainEstimate_8495326405` | main_estimate_ineq.hl:1894 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 5 | `OMKYNLT 3336871894` | `mainEstimate_OMKYNLT_3336871894` | main_estimate_ineq.hl:1877 | B farm 发射 | 陈述已落 / 未证 |
| 6 | `5541487347` | `mainEstimate_5541487347` | main_estimate_ineq.hl:1860 | B farm 发射 | 陈述已落 / 未证 |
| 7 | `6833979866` | `mainEstimate_6833979866` | main_estimate_ineq.hl:1842 | B farm 发射 | 陈述已落 / 未证 |
| 8 | `4010906068` | `mainEstimate_4010906068` | main_estimate_ineq.hl:1824 | B farm 发射 | 陈述已落 / 未证 |
| 9 | `7881254908` | `mainEstimate_7881254908` | main_estimate_ineq.hl:1802 | B farm 发射 | 陈述已落 / 未证 |
| 10 | `5026777310a` | `mainEstimate_5026777310a` | main_estimate_ineq.hl:1783 | B farm 发射 | 陈述已落 / 未证 |
| 11 | `5405130650` | `mainEstimate_5405130650` | main_estimate_ineq.hl:1760 | B farm 发射 | 陈述已落 / 未证 |
| 12 | `3603097872` | `mainEstimate_3603097872` | main_estimate_ineq.hl:1738 | B farm 发射 | 陈述已落 / 未证 |
| 13 | `2468307358` | `mainEstimate_2468307358` | main_estimate_ineq.hl:1530 | B farm 发射 | 陈述已落 / 未证 |
| 14 | `2171548893` | `mainEstimate_2171548893` | main_estimate_ineq.hl:1512 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 15 | `4680581274 delta top issue` | `mainEstimate_4680581274_delta_top_issue` | main_estimate_ineq.hl:1490 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 16 | `4680581274 delta issue-cayleyR` | `mainEstimate_4680581274_delta_issue_cayleyR` | main_estimate_ineq.hl:1455 | C prep 形 | 陈述已落 / 未证 |
| 17 | `4680581274 delta issue-cayleytr` | `mainEstimate_4680581274_delta_issue_cayleytr` | main_estimate_ineq.hl:1422 | C prep 形 | 陈述已落 / 未证 |
| 18 | `4680581274 delta issue-cayleytr0` | `mainEstimate_4680581274_delta_issue_cayleytr0` | main_estimate_ineq.hl:1389 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 19 | `4680581274 2x` | `mainEstimate_4680581274_2x` | main_estimate_ineq.hl:1319 | B farm 发射 | 陈述已落 / 未证 |
| 20 | `4680581274 1x` | `mainEstimate_4680581274_1x` | main_estimate_ineq.hl:1303 | B farm 发射 | 陈述已落 / 未证 |
| 21 | `5550839403 delta` | `mainEstimate_5550839403_delta` | main_estimate_ineq.hl:1219 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 22 | `5550839403` | `mainEstimate_5550839403` | main_estimate_ineq.hl:1202 | B farm 发射 | 陈述已落 / 未证 |
| 23 | `8405387449` | `mainEstimate_8405387449` | main_estimate_ineq.hl:1180 | B farm 发射 | 陈述已落 / 未证 |
| 24 | `9368433105` | `mainEstimate_9368433105` | main_estimate_ineq.hl:1164 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 25 | `5557288534 delta` | `mainEstimate_5557288534_delta` | main_estimate_ineq.hl:1147 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 26 | `5557288534` | `mainEstimate_5557288534` | main_estimate_ineq.hl:1131 | B farm 发射 | 陈述已落 / 未证 |
| 27 | `1348932091 delta` | `mainEstimate_1348932091_delta` | main_estimate_ineq.hl:1115 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 28 | `1348932091` | `mainEstimate_1348932091` | main_estimate_ineq.hl:1099 | B farm 发射 | 陈述已落 / 未证 |
| 29 | `2073661826` | `mainEstimate_2073661826` | main_estimate_ineq.hl:1083 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 30 | `6184614449` | `mainEstimate_6184614449` | main_estimate_ineq.hl:1067 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 31 | `5202826650 a` | `mainEstimate_5202826650_a` | main_estimate_ineq.hl:1031 | B farm 发射 | 陈述已落 / 未证 |
| 32 | `4821120729` | `mainEstimate_4821120729` | main_estimate_ineq.hl:1015 | B farm 发射 | 陈述已落 / 未证 |
| 33 | `8631418063` | `mainEstimate_8631418063` | main_estimate_ineq.hl:1000 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 34 | `8346775862` | `mainEstimate_8346775862` | main_estimate_ineq.hl:984 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 35 | `6762190381` | `mainEstimate_6762190381` | main_estimate_ineq.hl:968 | B farm 发射 | 陈述已落 / 未证 |
| 36 | `7550003505 4 4 4` | `mainEstimate_7550003505_4_4_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 37 | `7550003505 3 4 4` | `mainEstimate_7550003505_3_4_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 38 | `7550003505 3 3 4` | `mainEstimate_7550003505_3_3_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 39 | `7550003505 3 3 3` | `mainEstimate_7550003505_3_3_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 40 | `7550003505 2 4 4` | `mainEstimate_7550003505_2_4_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 41 | `7550003505 2 3 4` | `mainEstimate_7550003505_2_3_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 42 | `7550003505 2 3 3` | `mainEstimate_7550003505_2_3_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 43 | `7550003505 2 2 4` | `mainEstimate_7550003505_2_2_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 44 | `7550003505 2 2 3` | `mainEstimate_7550003505_2_2_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 45 | `7550003505 2 2 2` | `mainEstimate_7550003505_2_2_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 46 | `7550003505 1 4 4` | `mainEstimate_7550003505_1_4_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 47 | `7550003505 1 3 4` | `mainEstimate_7550003505_1_3_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 48 | `7550003505 1 3 3` | `mainEstimate_7550003505_1_3_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 49 | `7550003505 1 2 4` | `mainEstimate_7550003505_1_2_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 50 | `7550003505 1 2 3` | `mainEstimate_7550003505_1_2_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 51 | `7550003505 1 2 2` | `mainEstimate_7550003505_1_2_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 52 | `7550003505 1 1 4` | `mainEstimate_7550003505_1_1_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 53 | `7550003505 1 1 3` | `mainEstimate_7550003505_1_1_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 54 | `7550003505 1 1 2` | `mainEstimate_7550003505_1_1_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 55 | `7550003505 1 1 1` | `mainEstimate_7550003505_1_1_1` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 56 | `7550003505 0 4 4` | `mainEstimate_7550003505_0_4_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 57 | `7550003505 0 3 4` | `mainEstimate_7550003505_0_3_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 58 | `7550003505 0 3 3` | `mainEstimate_7550003505_0_3_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 59 | `7550003505 0 2 4` | `mainEstimate_7550003505_0_2_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 60 | `7550003505 0 2 3` | `mainEstimate_7550003505_0_2_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 61 | `7550003505 0 2 2` | `mainEstimate_7550003505_0_2_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 62 | `7550003505 0 1 4` | `mainEstimate_7550003505_0_1_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 63 | `7550003505 0 1 3` | `mainEstimate_7550003505_0_1_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 64 | `7550003505 0 1 2` | `mainEstimate_7550003505_0_1_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 65 | `7550003505 0 1 1` | `mainEstimate_7550003505_0_1_1` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 66 | `7550003505 0 0 4` | `mainEstimate_7550003505_0_0_4` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 67 | `7550003505 0 0 3` | `mainEstimate_7550003505_0_0_3` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 68 | `7550003505 0 0 2` | `mainEstimate_7550003505_0_0_2` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 69 | `7550003505 0 0 1` | `mainEstimate_7550003505_0_0_1` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 70 | `7550003505 0 0 0` | `mainEstimate_7550003505_0_0_0` | main_estimate_ineq.hl:949 | B farm 发射 | 陈述已落 / 未证 |
| 71 | `5744538693` | `mainEstimate_5744538693` | main_estimate_ineq.hl:862 | B farm 发射 | 陈述已落 / 未证 |
| 72 | `7823243247` | `mainEstimate_7823243247` | main_estimate_ineq.hl:840 | B farm 发射 | 陈述已落 / 未证 |
| 73 | `9692636487` | `mainEstimate_9692636487` | main_estimate_ineq.hl:817 | B farm 发射 | 陈述已落 / 未证 |
| 74 | `6877738680` | `mainEstimate_6877738680` | main_estimate_ineq.hl:794 | B farm 发射 | 陈述已落 / 未证 |
| 75 | `7439076204` | `mainEstimate_7439076204` | main_estimate_ineq.hl:754 | B farm 发射 | 陈述已落 / 未证 |
| 76 | `6459846571` | `mainEstimate_6459846571` | main_estimate_ineq.hl:734 | B farm 发射 | 陈述已落 / 未证 |
| 77 | `1008824382` | `mainEstimate_1008824382` | main_estimate_ineq.hl:701 | B farm 发射 | 陈述已落 / 未证 |
| 78 | `8875146520` | `mainEstimate_8875146520` | main_estimate_ineq.hl:672 | B farm 发射 | 陈述已落 / 未证 |
| 79 | `1586903463` | `mainEstimate_1586903463` | main_estimate_ineq.hl:643 | B farm 发射 | 陈述已落 / 未证 |
| 80 | `1948775510` | `mainEstimate_1948775510` | main_estimate_ineq.hl:617 | B farm 发射 | 陈述已落 / 未证 |
| 81 | `5708641738` | `mainEstimate_5708641738` | main_estimate_ineq.hl:588 | B farm 发射 | 陈述已落 / 未证 |
| 82 | `2565248885` | `mainEstimate_2565248885` | main_estimate_ineq.hl:562 | B farm 发射 | 陈述已落 / 未证 |
| 83 | `5429238960` | `mainEstimate_5429238960` | main_estimate_ineq.hl:538 | B farm 发射 | 陈述已落 / 未证 |
| 84 | `2320951108` | `mainEstimate_2320951108` | main_estimate_ineq.hl:512 | B farm 发射 | 陈述已落 / 未证 |
| 85 | `7997589055` | `mainEstimate_7997589055` | main_estimate_ineq.hl:486 | B farm 发射 | 陈述已落 / 未证 |
| 86 | `5546286427` | `mainEstimate_5546286427` | main_estimate_ineq.hl:460 | B farm 发射 | 陈述已落 / 未证 |
| 87 | `7903347843` | `mainEstimate_7903347843` | main_estimate_ineq.hl:435 | B farm 发射 | 陈述已落 / 未证 |
| 88 | `3665919985` | `mainEstimate_3665919985` | main_estimate_ineq.hl:418 | B farm 发射 | 陈述已落 / 未证 |
| 89 | `6601228004` | `mainEstimate_6601228004` | main_estimate_ineq.hl:396 | B farm 发射 | 陈述已落 / 未证 |
| 90 | `3078028960` | `mainEstimate_3078028960` | main_estimate_ineq.hl:375 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 91 | `1347067436` | `mainEstimate_1347067436` | main_estimate_ineq.hl:351 | B farm 发射 | 陈述已落 / 未证 |
| 92 | `2314572187` | `mainEstimate_2314572187` | main_estimate_ineq.hl:329 | B farm 发射 | 陈述已落 / 未证 |
| 93 | `7796879304` | `mainEstimate_7796879304` | main_estimate_ineq.hl:307 | B farm 发射 | 陈述已落 / 未证 |
| 94 | `6789182745` | `mainEstimate_6789182745` | main_estimate_ineq.hl:287 | B farm 发射 | 陈述已落 / 未证 |
| 95 | `4887115291` | `mainEstimate_4887115291` | main_estimate_ineq.hl:268 | B farm 发射 | 陈述已落 / 未证 |
| 96 | `7175074394` | `mainEstimate_7175074394` | main_estimate_ineq.hl:236 | B farm 发射 | 陈述已落 / 未证 |
| 97 | `2485876245b` | `mainEstimate_2485876245b` | main_estimate_ineq.hl:213 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 98 | `2485876245a` | `mainEstimate_2485876245a` | main_estimate_ineq.hl:193 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 99 | `4559601669b` | `mainEstimate_4559601669b` | main_estimate_ineq.hl:172 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 100 | `4559601669` | `mainEstimate_4559601669` | main_estimate_ineq.hl:154 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 101 | `1117202051` | `mainEstimate_1117202051` | main_estimate_ineq.hl:136 | A 粘合（证书在库） | 陈述已落 / 未证 |
| 102 | `6843920790` | `mainEstimate_6843920790` | main_estimate_ineq.hl:99 | B farm 发射 | 陈述已落 / 未证 |
| 103 | `4828966562` | `mainEstimate_4828966562` | main_estimate_ineq.hl:79 | B farm 发射 | 陈述已落 / 未证 |
| 104 | `1834976363` | `mainEstimate_1834976363` | main_estimate_ineq.hl:60 | B farm 发射 | 陈述已落 / 未证 |
| 105 | `9563139965 f` | `mainEstimate_9563139965_f` | ineq.hl:2676 | B farm 发射 | 陈述已落 / 未证 |
| 106 | `9563139965 e` | `mainEstimate_9563139965_e` | ineq.hl:2657 | B farm 发射 | 陈述已落 / 未证 |
| 107 | `9563139965 d` | `mainEstimate_9563139965_d` | ineq.hl:2637 | B farm 发射 | 陈述已落 / 未证 |
| 108 | `5691615370` | `mainEstimate_5691615370` | ineq.hl:2523 | B farm 发射 | 陈述已落 / 未证 |
| 109 | `4717061266` | `mainEstimate_4717061266` | ineq.hl:1698 | A 粘合（证书在库） | 陈述已落 / 未证 |

---

## 4. B：4717061266 样例状态（访问器已落，证书 glue 留下波）

**已落**（LA1）：
- `mainEstimate_4717061266` = HOL ineq.hl:1698 逐字镜像：
  `∀ y1..y6, 2 ≤ y1 → y1 ≤ 2*h0 → ... → deltaY y1..y6 > 0`（`2*h0 = 2.52`）。
- 访问器 + `rfl` 查表等式 + 通用 `get_main_nonlinear_of_mem`。

**未落（T1 工单）**：`C4717061266_pos` → `mainEstimate_4717061266` 的证书 glue。
本 checkout 的 `lean/.lake/build/lib/lean/Kepler/Interval/Cases/` **没有** `C4717061266*.olean`
（源码 554 文件在库：`Base.lean` + `Shard1..553`），import 会触发 554 分片构建 →
按硬约束**不跑**。T1 具体步骤：
1. 构建 `Kepler.Interval.Cases.C4717061266`（554 文件；机器构建按侦察账已付，oleans 回灌即可）；
2. 新 `C4717061266Glue.lean`：`C4717061266Expr.evalReal ρ = deltaY (ρ0)..(ρ5) - 0`
   （照 `C3397113841Glue.lean` 的 `simp only [IExpr.evalReal, deltaY, yOfX, deltaX, Dyadic.toReal_int, Int.cast_zero]` 样板；
   本案例 `orig_op: >`，Expr 末节点为 `.sub ... (.const ⟨0,0⟩)`）；
3. 端点嵌入：证书盒 = `[2, 2705829397·2⁻³⁰]^6`，目标盒 = `[2, 2*h0]^6`；
   `2*h0 ≤ 2705829397·2⁻³⁰` 用 `norm_num`（IneqPilot `ineq_3397113841` 同型）；
4. 证明 `ineq_4717061266 : Kepler.Text.mainEstimate_4717061266`（`C4717061266_pos` + 2 + 3）；
5. 在 `Assembly/IneqPilot.lean` 的 `certifiedIneqHolds` 加 4717061266 分支（或直接在终端
   访问器消费处引用），并在 `nliMainNonlinearTerminalV11Ids` 的 109 分支里接上该条。
验收：`#print axioms ineq_4717061266` = 标准三；`mainEstimate_4717061266` 由债转闭。

---

## 5. C：公理面如实记录（含与工单预期的口径修正）

实际输出（`logs/la1_probe_v2.log`，HEAD+kit 逐字件；v2 复探与 v1 一致）：

```
'Kepler.Text.main_nonlinear_terminal_v11' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.mainEstimate_4717061266'     depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.main_nonlinear_terminal_v11_4717061266' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.mainNonlinearTerminalV11Ids_t11_length' does not depend on any axioms
```

**为什么没有 sorryAx**：`main_nonlinear_terminal_v11` 现在是 **statement（Prop 值 def）**，
不是 theorem；它的公理面只反映“陈述用到哪些定义”，而展开后的陈述只用到 `Real.sqrt`/
`Classical.choice` 类数学定义，所以是标准三。**这是 statement 展开的必然、也是正确的读数**；
往 def 体里塞 `sorry` 才能得到 sorryAx，但那会违反“新件零 sorry”且语义上等于把债藏回去。

**sorryAx 的真实位置（未闭合处）**：
- `Kepler.Assembly.nliMainNonlinearTerminalV11 : main_nonlinear_terminal_v11 := sorry`
  → `#print axioms` = **`[sorryAx]`**（`logs/probe_assembly.log`）；
- `Kepler.Assembly.nliMainNonlinearTerminalV11Ids : AllCertified mainNonlinearTerminalV11Ids := sorry`
  → `[propext, sorryAx, choice, Quot.sound]`；
- `LocalConcl.mnt11_anchor : main_nonlinear_terminal_v11 := sorry`（private，源码在架）。

**树口径**：109 条 `mainEstimate_*` 是**新增可达的 statement 声明节点**（不是 sorryAx 源）。
若树指标按“可达声明/陈述叶子”计，终端从 1 个黑盒变成 109 个可数节点；若只按
“sorryAx 声明”计，SORRIED 数不会增加（债从“1 个不透明 Prop”变成“109 条未证陈述 + 1 个
Assembly 接口 sorry”）。两者都不代表闭合，请编排者按“树优先”口径取用。

---

## 6. 残件与下波工单（T1–T4）

### T1 — A 批其余 19 条 + 4717061266 glue（证书在库）
- **4717061266**：见 §4 五步（首例；554 文件构建是唯一重活）。
- **其余 19 条 prep 形**（id 清单，均已在 `mainEstimate_*` 有陈述）：
  `2125338128, 8495326405, 2171548893, 4680581274 delta top issue, 4680581274 delta issue-cayleytr0,
  5550839403 delta, 9368433105, 5557288534 delta, 1348932091 delta, 2073661826, 6184614449,
  8631418063, 8346775862, 3078028960, 2485876245b, 2485876245a, 4559601669b, 4559601669, 1117202051`。
- 共同前置：**prep⇒原形桥**（全局 y→x 平方替换引理 + 逐族符号规整，首例 4–8h；之后 2–4h/条），
  或对原形重发射（3397113841/4717061266 先例表明发射器吃原形 y 空间）。
- 产出：19 条 `mainEstimate_*` 关闭 + IneqPilot 查表分支 + `nliMainNonlinearTerminalV11Ids`
  对应分支（`AllCertified` 逐条填实）。

### T2 — hex 耳 35 条模板批
- 陈述已就位（`r755Ineq_t11 i j k` / `mainEstimate_7550003505_*`）；一次 `for` 循环发射
  + 单桥共享（`r755Ineq_t11` 的 d/c/s 槽与 `mk_ineq_hex` 同构），粘合 1.5–2.5h/条。
- 产出：35 条关闭；`CertG` 质检按 nli-farm-runbook 步 3。

### T3 — B 直发 52 条 + C 2 条
- 52 条按盒族分 8–10 批（4–6 条/批）；C 2 条（`4680581274 delta issue-cayleyR` / `...cayleytr`）
  随 T1 的 prep 桥（`cayleytr0` 已在 A 批 = 路线先例）。
- 发射模板/词汇全备（侦察 §2.2：`prep.hl` 109/109、defs.json 词汇闭包干净）。

### T4 — 接口收尾（不依赖新发射）
1. **terminal→p21 取支桥**：LA21:139 `mainNonlinearTerminalV11_p21 := ∀ y, ...` 与 LA1 的
   `main_nonlinear_terminal_v11` 之间无桥（LocalConcl:493 `p21_anchor := sorry`）；
   照 HOL `get_main_nonlinear "<idv>"` 的按需取支模式写（勿迁就 ∀y 壳）。
2. **三胞胎合并**：LA1 / LA18 `mainNonlinearTerminalV11_p18` / LA21 `_p21`（LA21 头注 NEEDS: merge）。
3. **Assembly 接线**：`CertifiedIneqHolds` 查表填实 + `nliMainNonlinearTerminalV11Ids`
   （109 分支；IdLists else-True 退化防线须逐条接线）+ `nliMainNonlinearTerminalV11` 的 sorry 撤除
   （仅当 109 条全闭）。
4. **去重债**：本车道的 `_t11` 陈述词表（38 个 def）与 `_p11`/`_p19`/`_p38` 孪生重复；
   建议 T4 统一收敛（本车道为不触其它文件语义，全部用 `_t11` 后缀，零命名冲突）。
5. **可选**：把 `mainNonlinearTerminalV11Ids_t11` 与 `Assembly.IdLists.mainNonlinearTerminalV11Ids`
   合并为单一来源（当前两处逐字相同，机器核过；合并需处理 Text↔Assembly 依赖方向）。

---

## 7. 诚实度备注

1. **公理面口径修正**：工单验收写“`#print axioms main_nonlinear_terminal_v11` 如实（sorryAx）”。
   展开后实际是标准三、**无 sorryAx**；sorryAx 在 Assembly/LocalConcl 骨架（§5 逐条列出）。
   这是“109 子债显形、不是闭合”的正确读数；未为迎合预期注入任何 sorry。
2. **HEAD 漂移**：工单基线 1c0b328f；验收期间 HEAD 经 a34cb699（PA19）到 ceef5a91（PA25 归档）。
   LA1 的 git blob 在三个 HEAD 均相同（`27d52d37`），kit 对三者 apply-check 均 PASS。
3. **下游未重编**：LA1 是全树基座，改 body 后下游 oleans 的 import 哈希会失效（需全树重编，
   20min 级）；按硬约束与预算未跑。类型/名字冻结 + 全树零 `unfold main_nonlinear_terminal_v11`
   / 零 `simp [main_nonlinear_terminal_v11]`（grep 0）+ 消费者只把它当不透明假设（191 处），
   等价手核见 Evidence §6；编排者落库时按惯例跑全树闸。
4. **scout 分桶算术**：§2.1 “B 89” 与逐条清单（A20/B87/C2）差 2，系 2 条 C 路线被重复计入
   直发；本 DELIVERY 以逐条清单为准。
5. **hex 模板**：35 条不是独立手写 body，而是 `mk_ineq_hex` 的 `nth` 表展开（与 HOL 生成器同构）；
   `r755Body_t11` 的 `s45/s56` 用 `if` 表达式按索引相等解析，与 HOL 的 `if (i234=i126) then ... else F` 同义。
6. **未发射、未 G4、未 554 分片、未 lake**；未触碰任何证书/农场文件。
7. **v1 打回与 v2 修法**：v1 的 `import IneqClosureDefs` 在 Text 根并集（`LocalBridge`）
   触发 `Kepler.Text.sqrt3` 双定义（PackingAuto22:176 vs ICD:719）；v2 删 import + 本地化 11 个
   ICD 定义，零新 import。教训：**冲突检查必须对拍“两个 root 同时可见”的并集**，不能只看单文件闭包。

---

## 8. 交付清单

```
~/c17_backup/lane_snapshots/terminal11-t0/
├── kit-terminal11-t0.diff        # +1190/−4，apply-check PASS（sha256 40d03175…）
├── Work.lean                     # HEAD+kit 整文件（5123 行；与 apply 后 cmp 相同；sha256 3101acf2…）
├── DELIVERY.md                   # 本文件（109 表 + 访问器 + 样例 + T1–T4）
├── Evidence.md                   # 原始命令/输出/口径
└── logs/
    ├── la1_build_v2.log                  # scratch LA1 standalone（RC=0, 0 error, 78 警告）
    ├── la1_build_kitapplied_v2.log       # 对 HEAD 应用 kit 后 standalone（RC=0, 0 error）
    ├── la1_build_from_delivered_Work.log # 直接编译交付 Work.lean（RC=0, 0 error）
    ├── la1_build_head_baseline.log       # HEAD 基线（79 条 sorry 警告）
    ├── la1_probe_v2.log                  # #print axioms（LA1，v2）
    ├── probe_alignment_109_v2.log        # 109 条 rfl 对齐探针（v2）
    ├── probe_alignment_109_v2.lean       # 上述探针源（含 import/namespace 包装）
    ├── probe_assembly.log                # Assembly 骨架 sorryAx 读数
    ├── zero_new_import_check.txt         # import 与 HEAD 逐行相同 + 11 个本地化定义清单
    ├── v1_gate_failure.txt               # position 4b 失败原文与根因/修法
    ├── apply_check.log                   # git apply --check / --stat / sha256 / status / HEAD
    └── gen_block.py                      # 109 条陈述 + 本地化词表的生成器（可复现）
```
