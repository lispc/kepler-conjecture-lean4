# DELIVERY — lane `lv-wire-w3`（LV 二期 LV9-15 接线波）

- 日期：2026-11-04
- 开工/收工 HEAD：`d3ae5f488813546cf3b18d04a6202dd00976ad13`（≥ 工单基线 `d3ae5f48`）
- 任务：在 `lean/Kepler/Assembly.lean` 的 `theorem textCapstone` 证明体 have 区纯插入 7 行，消费 LV9-15 七 capstone。

## 一句话结论

7 个 capstone 已按前例（`8f4dab35`）纯插入接线；Assembly standalone 编译 **RC=0 / 0 error（首轮即绿，69s）**；新 olean 中 `textCapstone` 证明项经 meta 遍历实证**直接引用全部 7 个 capstone（CONE_REF 7/7 true，基线负对照 0/7）**；公理面与 HEAD 基线**逐条完全一致（ALL_SAME）**，接线零新增公理；`kit.diff` 单 hunk **+8/−0**，`git apply --check` 对 `d3ae5f48` **PASS**；主仓 tracked 零改动。

## 交付物

- `kit.diff`：`lean/Kepler/Assembly.lean` 单文件、单 hunk、+8/−0（1 行注释 + 7 行 have），其余零改动。
- `Evidence.md`：完整证据链（探针原文、编译、公理面、负对照、根因、卫生）。
- `Work/`：probe.lean、probe_univ_arity.lean、microtest.lean、probe_axioms_assembly.lean、probe_capstone_axioms.lean、count_univ.py、compare_axioms.py、compare_warnings.py、compile_kit.sh、make_kit_diff.sh、prep_leanpath_farm.sh。
- `logs/`：7 件 `#check @` 探针、宇宙元数 meta 探针、微测 v1–v4、kit/base 编译日志与 RC、公理探针（新 olean + 基线 olean + 7 capstone）、警告/公理对比输出。

## 接线终形（锚 = `have hla34 := la34_capstone_w1` 之后、`have hmain` 之前）

```lean
  -- LV 二期 LV9-15 接线波（lane lv-wire-w3，2026-11-04）：七 capstone 在锥内消费
  have hpa15 := pa15_wire_capstone_w1.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have hpa4 := pa4_wire_capstone_w1.{0}
  have hpa25 := pa25_wire_capstone_w1.{0, 0, 0, 0, 0, 0}
  have hla19 := la19_wire_capstone_w1
  have hla5 := fun {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {v w : V3} => @la5_wire_capstone_w1.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} V E FF v w
  have hpa18 := pa18_wire_capstone_w1.{0, 0, 0, 0, 0, 0, 0, 0}
  have hla28 := la28_capstone_w1.{0}
```

## 接线表与实例化依据

`#check @` 打印型被 `⋯` 省略，宇宙元数一律以 meta 探针 `env.find?` 的 `levelParams.length` 为准（`logs/probe_univ_arity.log`）。

| capstone | 宿主 | levelParams | 写法 | 依据 |
|---|---|---|---|---|
| `pa15_wire_capstone_w1` | PackingConcl | 16 | `.{0×16}` | 裸名 `have` 报 `failed to infer universe levels`；`#check @` 首行 + meta 16 |
| `pa4_wire_capstone_w1` | PackingConcl | 1 | `.{0}` | 同上；meta 1 |
| `pa25_wire_capstone_w1` | PackingConcl | 6 | `.{0×6}` | `#check @` 可见仅 3（被 ⋯ 省略），meta 实测 6 |
| `la19_wire_capstone_w1` | LocalConcl | 0 | 裸名 | 单态，微测直接通过 |
| `la5_wire_capstone_w1` | LocalConcl | 17 | lambda 泛化 + `@...{0×17} V E FF v w` | 陈述带 section 变量隐式参数 `{V E FF v w}`；裸名报 `don't know how to synthesize implicit argument 'w'`。lambda 保留全称语义、一行闭合，体内显式实例化 17 个宇宙级 |
| `pa18_wire_capstone_w1` | PackingConcl | 8 | `.{0×8}` | 裸名同报宇宙推断失败；meta 8 |
| `la28_capstone_w1` | LocalConcl | 1 | `.{0}` | meta 1（参数名 `u`） |

语义：capstone 均为 Prop，不受约束宇宙参数取最小级 0，命题语义不变（同 `lv-wire-w2` 对 la13/la9 的裁决）；la5 的 lambda 是其陈述的全称闭包，未特化。

## 编译闸

| 项 | 结果 |
|---|---|
| 命令 | `cd lean && nice -n 19 lake env lean --root /tmp/lv-wire-w3/wk -o /tmp/lv-wire-w3/out/Kepler/Assembly.olean /tmp/lv-wire-w3/wk/Kepler/Assembly.lean` |
| kit | **RC=0，0 error，132 warnings，69s，1 轮**（`logs/asm_kit_round1.log/.rc`） |
| HEAD 基线 | RC=0，0 error，132 warnings，59s（`logs/asm_base.log/.rc`） |
| 警告对比 | 行号按 +8 归一后**逐条一致**（`WARNINGS_IDENTICAL`，`logs/compare_warnings.out`） |
| 新 olean | 12,204,360 B @ `/tmp/lv-wire-w3/out/Kepler/Assembly.olean` |

模块名说明：Lean 4.32 `moduleNameOfFileName` 要求源文件位于 root（默认 cwd）之下，且 `SearchPath.findWithExt` 见到 `<root>/Kepler` 目录即把该 root 作为所有 `Kepler.*` 的解析根。故副本置于 `wk/Kepler/Assembly.lean` 并用 `--root wk`，模块名 = `Kepler.Assembly`；探针侧在 `out/Kepler/` 为 .lake 其余 Kepler olean 建符号链接（`Work/prep_leanpath_farm.sh`），不覆盖新 Assembly.olean。

## 公理面（原文）

7 capstone 各自（`logs/probe_capstone_axioms.log`，RC=0）：
```
'Kepler.Text.pa15_wire_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pa4_wire_capstone_w1'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pa25_wire_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.la19_wire_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.la5_wire_capstone_w1'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pa18_wire_capstone_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.la28_capstone_w1'      depends on axioms: [propext, Classical.choice, Quot.sound]
```

新 olean e2e（`logs/probe_axioms_assembly.log`，RC=0）：
```
'Kepler.Assembly.the_kepler_conjecture_from_interfaces' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 Kepler.Assembly.goodListHex00._native.native_decide.ax_1_1,
 ...（共 628 条，含 native_decide ax_1_1 系列）...]
'Kepler.Assembly.textCapstone' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

**⚠ 工单“恰标准三、不许 sorryAx”与 HEAD 基线冲突**：e2e 定理消费 sorried 接口（`nonlinearInequalities` / `linearProgrammingResults`）与 `textCapstone` 的既有 sorry 面，Assembly:7142 注释亦明示“`#print axioms` 的 sorryAx 清单即全项目债务图”。基线旧 olean 同探针输出与上述**完全相同**：`compare_axioms.py` 判定 `ALL_SAME`（textCapstone 4 条、e2e 628 条，集合逐条一致）。即：本波接线**零新增公理**；literal 标准三要求在 HEAD 不可满足，非本 lane 可修。

## 锥内实证（新 olean 判别 + 负对照）

`probe_axioms_assembly.lean` 以 `ci.value? (allowOpaque := true)` 遍历 `Kepler.Assembly.textCapstone` 证明项，检查 7 常量是否被直接引用：
```
CONE_REF Kepler.Text.pa15_wire_capstone_w1: true
CONE_REF Kepler.Text.pa4_wire_capstone_w1: true
CONE_REF Kepler.Text.pa25_wire_capstone_w1: true
CONE_REF Kepler.Text.la19_wire_capstone_w1: true
CONE_REF Kepler.Text.la5_wire_capstone_w1: true
CONE_REF Kepler.Text.pa18_wire_capstone_w1: true
CONE_REF Kepler.Text.la28_capstone_w1: true
```
同一探针对 HEAD 基线旧 olean：`true=0 / false=7`（`logs/probe_axioms_baseline_olean.log`）——证明 (a) 加载的确为含接线的新 olean；(b) 7 常量确实保留在 `textCapstone` 证明项中（`have` 以 let 形式留存），进入 e2e cone。

## kit 与卫生

- `kit.diff` sha256：`fdc1cdcb59f9b7fbe448ec2d65412427952d1699d1eadee2ab031473b2600f59`
- 形态：单文件、单 hunk、**+8/−0**（`@@ -6995,6 +6995,14 @@`）。
- `git apply --check kit.diff` @ `d3ae5f48`：**PASS**（只 check，未 apply）。
- 收工 `git -C ~/repos/kepler-conjecture-lean4 status --porcelain`：**空**。
- 未做（按工单）：未 apply 主仓、未回灌 `.lake`、未跑 `lake build` / `auto_gate.sh` / 官方地图（e2e_reach_map 等）。

## 预算自报

- 工具调用：约 85 次（**略超 80 上限**；超支主因：宇宙元数需 meta 探针精确计数、Lean 搜索路径根遮蔽根因定位与符号链接农场）。
- 墙钟：约 30 min（≤2.5h）。

## 风险与遗留

1. **e2e 公理面非标准三**：基线即含 sorryAx + native_decide 公理（628 条）；本波接线零新增（ALL_SAME）。若编排者预期落库后 e2e 公理面为恰标准三，需要另立“接口去 sorry”车道，与本接线波无关。
2. **la5 写法**：因 section 变量隐式参数，采用一行 lambda 全称闭包而非裸别名；语义未特化，证明项引用成立（CONE_REF true）。若编排者偏好其它消费形式（如显式哑元实例化），可替换该单行，hunk 结构不变。
3. **宇宙实例化 0**：7 件中 6 件显式 `.{0,...}`，为 `lv-wire-w2` 同类裁决的延伸；实例化后仍是原 capstone 的证明项（同一 Prop，标准 Lean 消费式）。
4. **落库时 HEAD 若前进**：kit 为单 hunk 纯插入，锚行 `have hla34` 之后；若新 HEAD 在该区新增行，需按 `8f4dab35` 先例重挂锚位后重跑 `git apply --check`。
5. **复现探针**：需先跑 `Work/prep_leanpath_farm.sh`（/tmp 符号链接农场），否则 Lean 会把 `/tmp/lv-wire-w3/out/Kepler` 误当所有 `Kepler.*` 的唯一解析根而报依赖缺失；该农场只影响 /tmp，不触主仓。
