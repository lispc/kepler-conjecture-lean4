# DELIVERY — 车道 `ox3q1h-deffix`

日期：2026-11-06 · 基线 HEAD：`03f0a9702e623b60f14c0b0df6e60382f8ae2a7d`
（编排者消息中的 `5ed1bb16` 已被后续 commit 取代；本 patch 相对 03f0a970，
`git apply --check` 通过）。工作目录：`/tmp/ox3q1h-deffix/`；
主仓 tracked 文件零改动。
（收尾时主仓 HEAD 已推进到 `81de6e8091ae890c836260ce5f7b88ca8e5fcdb8`；
`git diff 03f0a970 81de6e80 -- lean/Kepler/Text/PackingAuto25.lean` 为空，
即目标文件在这些 commit 之间逐字未变；`git apply --check` 对当前树 RC=0。）

## 状态：DONE（陈述定形完成；230 条未证，符合任务边界）

`lean/Kepler/Text/PackingAuto25.lean:90`
`def ox3q1hP25 : Prop := sorry`
→ 显式 230 项合取（46 record × 5 支；record-major / case-minor）。

名字、签名、`def` 修饰符逐字不变；只换体 + 2 处 docstring 说明。
未新增 `axiom`/`sorry`/`admit`/`native_decide`；未证明 230 条中的任何一条。

## 交付物（`~/c17_backup/lane_snapshots/ox3q1h-deffix/`）

| 文件 | 内容 |
|---|---|
| `patch.diff` | 完整 patch：3 删 / 237 增；含章程与两脚本；`git apply --check` RC=0 |
| `Evidence.md` | 230 行对照表、可复算哈希、编译 RC/error、改前后 `#print axioms` 对照、受影响声明清单 |
| `DELIVERY.md` | 本文件 |
| `transcribe_ox3q1h.py` | 机械转写器（只读 HL 源；硬断言 46 record / 11 field / lindata 14 / branch 0-1 / numerics 7） |
| `verify_ox3q1h.py` | 独立复核器（从 Lean 文本反解 230 个 conjunct，重算 sha256） |
| `manifest.json` | 230 项 canonical tuple + 精确 Lean 行 + sha256 |
| `canonical_items.txt` | 230 行 canonical tuple（可复算） |
| `table.md` / `table_compact.md` | 230 行对照表（完整 / 紧凑） |
| `logs/` | 编译、探针、交叉核对、`#print` 全量日志 |
| `gate-PackingAuto25.md` | DEF-FIX 章程（随 patch 落库） |

## 关键实测（摘要）

- 编译 `PackingAuto25.lean`（独立 `-o`）：**RC=0, 0 error**（37.96 s wall）。
- 消费方 `PackingConcl.lean`：**RC=0, 0 error**（8 处既有 `sorry` 警告，本修未新增）。
- `#print axioms ox3q1hP25`：HEAD `[sorryAx]` → DEF-FIX
  `[propext, Classical.choice, Quot.sound]`。
- 类型通路探针 `probe_type_path (h : ox3q1hP25) : True := trivial`：
  HEAD `[sorryAx]` → DEF-FIX 标准三。
- `real_model_ox3q1h_merge` / `OXLZLEZ`：前后均
  `[propext, sorryAx, Classical.choice, Quot.sound]`——`sorryAx` 只来自
  它们自身的 `:= sorry` 证明体，**不是**类型传来的。
- 交叉核对：HL 46 record；Lean 230 项；prep.hl x-空间 dump 230 条，
  盒端点 0 bad、系数 0 bad；独立 Lean 文本复核 230/230。
- `#print ox3q1hP25` 在 `pp.deepTerms true` 下完整打出 230 项
  （229 `∧`、0 `⋯`；4 MB 日志）。

## 闸门

```sh
cd lean
GATE_MODE=DEF-FIX DF_PATCH=docs/def-fix-charters/ox3q1h-deffix/gate-PackingAuto25.md \
  DF_ANCHORS="ineqdata3q1h.hl:265-541 merge_ineq.hl:22-30 merge_ineq.hl:78-92" \
  DF_NAMES="ox3q1hP25" DF_SORRY_NET=0 \
  LANE_FILES="Kepler/Text/PackingAuto25.lean" \
  bash scripts/auto_gate.sh Kepler/Text/PackingAuto25.lean ox3q1hP25
```

- 新文件先 `git add -N`（章程 + 两脚本）。
- 闸门 §5 的目标定理建议用 `ox3q1hP25`（改后自身无 `sorryAx`）；
  `real_model_ox3q1h_merge` 仍会带 `sorryAx`（自身证明体），闸门 §5
  允许 `sorryAx`，但用它做目标会掩盖本修的类型通路收益。
- 已按 gate 的 DEF-FIX 逻辑模拟：`pdels=3 padds=237`、`DEL-CHECK OK`、
  `ADD-CHECK OK`、bare-sorry net = 0、3 个 HOL anchor 全部命中。

## 风险 / 未决

1. **230 条未证**：`ox3q1hP25` 仍是假设；证书波次未启动（用户已冻结
   证书农场）。本修只从 `Prop := sorry` 变成显式陈述。
2. **`hminus` 保持符号**：Lean 的 `hminus` 是 `Classical.epsilon`，不可
   在定义上折成 2.52；盒端点按 HOL `pathL/pathR` 的符号结果保留。
3. **`gamma4fgcy` 取 PA20 的 verbatim 定义**：`ox3q1hP25` 位于
   `PackingAuto25.lean:90`，本地 `gamma4fgcyP25` 在 :134（Lean 无前向
   引用）。两者同体（PA25 header 注明 “PackingAuto20.lean:122 verbatim”），
   与 HOL 同名定义语义一致。
4. **源数据浮点尾迹**：`#0.7251449999999999`、`#0.44131200000000004`
   是 `raw_nonlindatah` 的字面值，逐字保留。
5. **HEAD 差异**：编排者给的是 `5ed1bb16`，实际 HEAD 是 `03f0a970`；
   patch 相对后者。`PackingAuto25.lean` 本修前与 HEAD 逐字一致。
6. **他车道脏文件**：观测到 `lean/Kepler/Text/LocalAuto22.lean` 曾被他
   车道修改；本车道未触碰，patch 不含它。
7. **olearn 回灌**：探针/消费方编译临时覆盖 `.lake` 的
   `PackingAuto25.olean`，已逐字节还原（sha256 `9c1c8beb…`）；
   主仓 tracked 零改动。

## 复跑

见 `Evidence.md` §12；核心两条：

```sh
python3 -I transcribe_ox3q1h.py --repo <repo> --out /tmp/repro
python3 -I verify_ox3q1h.py --lean /tmp/repro/PackingAuto25.mod.lean \
  --manifest /tmp/repro/manifest.json
```

期望：`ITEMS: total = 230`、`PREP-DUMP: boxes OK`、
`PREP-DUMP: coefficients OK`、`VERIFY: matched = 230 / 230`。
