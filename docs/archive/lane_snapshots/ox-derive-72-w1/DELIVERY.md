# DELIVERY — `ox-derive-72-w1`

日期：2026-12-02。车道类型：Lean（≤1 lean / 异步长任务 / 不设超时）。
工作目录 `/tmp/ox-derive-72-w1/`；快照 `~/c17_backup/lane_snapshots/ox-derive-72-w1/`。
工具链：**Lean 4.32.2**（`lean/lean-toolchain` = `leanprover/lean4:v4.32.2`；Mathlib `fc4f59e577fe`）。
基线：主仓 `lean/Kepler/Nli/Assembly/Nli.lean` sha256 `27071ab7…`（车道开工时复制；落档时 HEAD `6bc1bbd09` 的工作树仍同字节）。
主仓 tracked **零改动**；未跑 `lake build` / `auto_gate.sh` / 地图仪器。

## 判词

**DONE — 72/72 条 Ox 子债完成 declaration 级派生闭账；Nli.lean `:= sorry` 414 → 342（−72）；根面 589 行 sha256 `b2b6ebff…` 逐字节不变。**

## 1. 逐类闭合清单（实际数量 = 工单数量）

| 类 | 工单 | 实际闭合 | 改法 |
|---|---:|---:|---|
| EXACT-TWIN | 39 | **39** | 去空白逐字符同文；`intro` + `exact <同文源> …`（源可前向，见 §2 的 mutual） |
| EXACT-CLOSED | 1 | **1** | `n4_i42 := exact n3_i18`（`n3_i18` 已于 `4e2837be2` 闭） |
| BOX-INCL | 13 | **13** | 同 body、源盒严格包含；仅 y4.hi 一行 `by linarith [h4h, mi_hminus_prop.1]` |
| DOM-SLACK | 2 | **2** | `have hsrc := <源> …; linarith [hsrc, h2l, h3l, h5l, h6l]` |
| DOM-BOUND | 17 | **17** | 同上；全部 19 条 DOM 边 `dihY` 系数差为 0，**不需要** `dihY∈[0,π]` 桥 |
| **合计** | **72** | **72** | 零新增声明 / 零新 import / 零新引理文件 |

按证明内容再分（用于诚实记账）：

- **32 DERIVED**（13 BOX + 2 DOM-SLACK + 17 DOM-BOUND）：证明体做真实的盒包含/系数支配算术；
- **12 CHAIN**：同文链到本车道已闭件或已闭件（`n3_i17←n2_i42`、`n3_i40←n3_i16`、`n4_i13←n4_i12`、`n4_i17←n3_i42`、`n4_i18←n3_i42`、`n4_i23←n3_i24`、`n4_i33←n3_i34`、`n4_i35←n4_i34`、`n4_i38←n4_i37`、`n4_i42←n3_i18`、`n4_i7←n2_i7`、`n4_i9←n4_i10`）；
- **28 ALIAS**：直接同文 twin 的上游 representative **仍是 `:= sorry`**（`n1_i18, n2_i12, n2_i17, n2_i23, n2_i40, n3_i23, n4_i0, n4_i16, n4_i36, n4_i40, n4_i45, n3_i19, n3_i32, n3_i43, n4_i19, n4_i20, n4_i25, n4_i29, n4_i3, n4_i30, n4_i31, n4_i39, n4_i43, n4_i44, n1_i2, n1_i8, n1_i37, n1_i38`）。

> **口径裁决（2026-12-02 用户问答）**：独立复分组证实 35 类/76 行中除
> `n3_i18/n4_i42` 一类外，所有同文类的成员均仍 `:= sorry`。两种口径只能选一：
> （A）按账本 72 条全闭（其中 28 条 alias-only 上游仍 sorry，axioms 带 `sorryAx`）；
> （B）严格跳过仍 sorry 的 twin（只闭 10 条 twin，合计 43/72）。
> 用户选择 **(A) 按账本：72 条全闭**。本条交付按 (A) 执行，28 条 alias-only 逐名列出，
> 不冒充真证；其余 44 条的证明体有真实内容或链到有真实内容的闭件。

## 2. 改法细节与唯一结构性变更

### 2.1 证明模式

- **53 条**（DUP 39 + DUP-CLOSED 1 + BOX 13）：
  ```
  intro y1 … y6 h1l h1h … h6l h6h
  exact <源> y1 … y6 h1l h1h … h6l h6h
  ```
  其中 14 条（13 BOX + DOM `n3_i6`）源 y4.hi 比目标宽：
  `h4h` 位置改为 `(by linarith [h4h, mi_hminus_prop.1])`（照 `Nli.lean:2105` 先例）。
- **19 条**（DOM-SLACK 2 + DOM-BOUND 17）：
  ```
  intro y1 … y6 h1l h1h … h6l h6h
  have hsrc := <源> y1 … y6 h1l h1h … h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]
  ```
  全部 19 条的 body 差 `body_A − body_B = Δc2·Σ + Δc3`，`Δc0 = Δc1 = 0`（精确有理数核验，
  见 `Evidence.md` §6）；`Δc2 < 0`、`Δc3 = −8·Δc2 − margin`，故 `Σ = y2+y3+y5+y6 ≥ 8`
  即得 `body_B ≥ body_A + margin > 0`。**不需要 `dihY` 界，也不新增桥引理文件。**

### 2.2 `mutual` 包裹（20 条前向引用）

Lean 4 无同文件前向引用。72 条中 **20 条**的直接源在文件中位于其**之后**
（如 `n4_i0←n2_i2`、`n3_i19←n2_i43`、`n3_i36←n2_i37`、`n2_i21←n4_i21` 等）。
处理：把 **230 条 Ox 子债声明整体包进一个 `mutual … end`**，并加
`set_option maxHeartbeats 2000000 in`（默认 200000 在整块 mutual 的第 108 条
`n2_i21` 语句上确定性 `whnf` 超时；提高到 2,000,000 后 rc=0）。
- **零重排**：230 条的文本顺序（= 合取序）未动；
- **零陈述/FQN 改动**：72 条定理的 `theorem … : <stmt>` 前缀逐字节相同（核验见 `Evidence.md` §5）；
- **零新 import / 零新 def / 零新引理**；
- 互引图无环（DFS 核验 77 边无环；Lean mutual 终止检查通过）。
- 失败留痕：默认 heartbeats 的 `patch_v1` rc=1（`logs/patch_v1.*`，1 条 whnf 超时 +
  100 条级联 `unknownIdentifier`），提高 heartbeats 后 `patch_hb` rc=0；最终正式
  编译 `final_nli` rc=0。

## 3. 验收证据（全部本车道亲跑）

| 项 | 结果 | 日志 |
|---|---|---|
| 基线（未改 Nli.lean，独立单文件编） | **rc=0 / 0 error / 414 sorry / 85.22 s / 12.46 GB** | `logs/baseline_orig.*` |
| 最终（72 条闭后，独立单文件编） | **rc=0 / 0 error / 342 sorry / 100.28 s / 12.76 GB** | `logs/final_nli.*` |
| Nli.lean `:= sorry` 计数 | **414 → 342（−72）**；558 条 theorem 数不变 | `logs/*.stdout` |
| 72 条 `#print axioms` | **72/72 = `[propext, sorryAx, Classical.choice, Quot.sound]`**（标准三 + 上游 `sorryAx`） | `logs/axioms72_final.out` |
| 既有已闭件漂移 | `n0_i0` = 标准三；`n3_i18` / `nliOx3q1h` = 标准三 + `sorryAx`（与改前同） | `logs/axioms_key_final.out` |
| 根面 589 行 | 基线 sha256 `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069` = patched sha256；`cmp` **IDENTICAL** | `logs/root_baseline.out` / `logs/root_patched.out` |
| Assembly / Final 重编（用新 Nli olean） | **rc=0 / 0 error** | `logs/assembly_patched.out` / `logs/final_patched.out` |
| patch | `git apply --check` **PASS**（HEAD `6bc1bbd09`）；只含 `lean/Kepler/Nli/Assembly/Nli.lean` | `patch.diff` |
| 禁造边 | 新增 `axiom`/`sorry`/`admit`/`native_decide` = **0/0/0/0**；72 条证明体无 `sorry` 字面 | `Evidence.md` §5 |

复现命令（主仓 `lean/` 下，独立单文件，不 `lake build`）：
```
lake env lean -R /tmp/ox-derive-72-w1/src \
  -o /tmp/ox-derive-72-w1/pool/Kepler/Nli/Assembly/Nli.olean \
  /tmp/ox-derive-72-w1/src/Kepler/Nli/Assembly/Nli.lean
LEAN_PATH=/tmp/ox-derive-72-w1/pool:$LEAN_PATH lake env lean <probe>.lean
```
池：主仓 `.lake`（4.32.2）只读 + `/tmp/ox-derive-72-w1/pool/` 仅含
`Kepler/Nli/Assembly/Nli.olean`、`Kepler/Assembly.olean`、`Kepler/Final.olean` 三个
shadow olean；其余 Kepler/Mathlib 模块实测从主池 fallback 解析（0 symlink；非
`rsync` 全量复制池）。

## 4. 账本影响（需编排者同步；本车道不改 tracked docs）

- `Nli.lean` 文件桩：**414 → 342**；
- 文件桩总数（Nli 342 + KcSplit 25）：**439 → 367**；
- 验收锥 SORRIED（= 文件桩 + 3）：**442 → 370**（预期；Assembly 370 + Text 0）；
- closed 子债：**99 → 171**（46 Ox 线性 + 5 Ox 包含 + 33 T11 + 10 LP + 5 Kc + **72 本批**；其中本批 28 条为 alias-only，见 §1）；
- `python3 scripts/nli_debt_atlas.py --check` **会因「99 closed 必须精确等于 …」刹车而失败**，
  直到 split_map/atlas 的 closed 集与文件桩数同步（编排者动作）；
- `docs/priority-queue.md` 文件头 / census 表 / `ox_census.tsv` 的 `tier` 无需重写，
  但 pq 的 SORRIED 数字应更新为 370。

## 5. UNRESOLVED（限定范围，不判数学 NO-GO）

1. **28 条 ALIAS**：上游 representative 仍 `:= sorry`；这 28 条只是 declaration 级
   去 `sorry`，axioms 仍含 `sorryAx`。这是用户 2026-12-02 明选的口径 (A) 的直接结果，
   名单见 §1；不是「真证」。
2. **全部 72 条 axioms 仍含 `sorryAx`**（来自上游 107 条 ESS/未闭件）；census 与 pq
   的验收式即「标准三 + sorryAx（仅上游）」，本条不把它写成零 sorryAx 闭合。
3. **`dihY∈[0,π]` 桥未创建**：19 条 DOM 边的 `dihY` 系数差全为 0（精确有理数核验 +
   Lean `linarith` 实编通过），桥在**当前表示**下不需要；若后续要把它作为可复用引理，
   属于新增工作，不在本条范围。
4. **结构变更**：`mutual` 包 230 条 + `set_option maxHeartbeats 2000000 in` 是
   elaboration 结构变更（非陈述/FQN/定义变更）。若编排者偏好「小 mutual 块 + 移动 1 条桩」
   或「重排 11 条 ESS 桩」，可另开小车道；本条的机器证据只对当前结构成立。
5. **未跑**：`lake build` / 全树重编 / `auto_gate.sh`（按 AGENTS §4 禁）；只对
   Nli 单模块、Assembly、Final 与根面探针做了实测。主仓 `.lake` 未被写入。
6. **池口径**：未做 `rsync -a` 全量复制池；采用只读主池 + 3-olean shadow overlay。
   已实测非 shadow 模块从主池 fallback（probe import + Assembly/Final 重编 rc=0）；
   0 symlink。若编排者闸要求全量复制池，重跑成本 ≈ 一次 Nli 单文件编（100 s / 12.8 GB）。

## 6. 快照

- 文件：`DELIVERY.md`、`Evidence.md`、`patch.diff`（695 行）、`logs/`（基线/失败/最终/探针）、
  `analysis/`（解析/生成/核验脚本 + `exact_map.json` + `accounting.json` + `table72.tsv`）、
  `probes/`（`axioms72.lean` / `axioms_key.lean` / `root_probe.lean` / `probe_patterns.lean`）、
  `oleans/`（Nli 23.8 MB / Assembly / Final）、`SHA256SUMS`。
- `SHA256SUMS` 覆盖除自身外全部文件；`find . -type l | wc -l` = **0**。
- 主仓 tracked 零改动（`git status --short` 空）。
