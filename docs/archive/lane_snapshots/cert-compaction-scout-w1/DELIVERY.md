# DELIVERY — `cert-compaction-scout-w1`

- 车道：零 Lean 设计侦察（只读主仓 tracked；主仓 `git status --porcelain` = 0 行）
- 日期 / 基线：2026-11-28 / `eb17f51f`
- 交付物：`DESIGN.md`（设计本体）、`PARITY_CARD.md`（两张卡）、`Evidence.md`（数字与命令）、
  `scripts/`（5 个脚本 + 复跑驱动）、`logs/`（原样输出）
- 复跑：`bash scripts/run_all.sh [REPO]` ⇒ `PASS 32 / ALL PASS`（约 3–5 min，纯读，无 Lean）

---

## 0. 六问直答

### ① 两个代表族的选择与理由

**族 A（Interval/Cases）= `TskXLLIPLSAtan1*`**（6,612 叶 + 199 分片）
- 它是仓内单一最大族：`Interval/Cases` 857,605 行 / 2,843 MB olean 里，它占 **71.8% 行 / 57.3% olean**。
- 形态最干净：每叶 5 条声明（`kParams`/`kParamsP`/`kBox`/`_check`/`_pos`）+ 一句
  `decide +kernel`；6,612 条 `_pos` 是按名被树消费的项（`TskXLLIPLST188.lean:103`），
  所以“陈述必须逐字节不变”这条约束在这里最硬。
- 有**现成生成器**且实测可逐字节复现（见 ③），使“数据不入 git”这条路线可验证。
- 对照族 `C1965189142aHull*`（17 文件 / 4,264 行 / 10.9 MB olean）证明同桶里还有 21 套
  “树形胶水”形态，设计不能只顾一种。

**族 B（LP）= `Text/LP` 的 42,889 条 bound 叶骨架 + `Kepler/LP` 的两个已闭合模板**
- 它是第二大桶（416,279 行），且**结构上分三块**：304,852 行是 42,889 条 `sorry` 骨架、
  65,156 行是 W6 形状数据、44,528 行是 id 清单。
- 两条闭合路径都已有 soundness 在库的模板：bound 支 = `checkDualCMTF` + `LpTerminalPin`
  （`PilotCM204880136538` 样板，58 行 glue）；infeasible 支 = `farkasCheckCol`（189 条已闭）。
- HOL 侧有**直接同构的对照物**（400.8 MB Marshal 二进制 + 15 h 校验），使六维可比。

### ② 三档方案的行数/olean 估算

族 A（Tsk，现状 638,236 行 / 66.8 MB / **1.63 GB olean** / 69.0 h 编译）：

| 档 | tracked 行（②口径） | tracked 字节 | olean | 编译 |
|---|---|---|---|---|
| T1 外置数据（生成物 gitignored） | **≈13,800** | 55.0 MB（TSV = 53.27 + 1.71） | 1.63 GB（不变） | 69.0 h（不变） |
| T2 T1 + 分片批检（6,613→200 模块） | ≈13,800 | 55.0 MB | **0.3–1.6 GB（UNRESOLVED）** | 62–69 h（EST） |
| T3 T2 + 由 box 重生数据 | **≈7,000** | **≈0.3 MB** | 同 T2 | 同 T2；生成 12–24 CPU·h |

族 B（LP，现状 349,380 行骨架/清单，**0 olean**）：

| 档 | tracked 行 | 字节 | 说明 |
|---|---|---|---|
| T1 骨架+清单外置 | **≈43,400** | ≈1.5 MB | 仍是 42,889 条 sorry，不改验收 |
| T2 按 `LpTerminalPin` 闭合 | ≈470k **新增** | — | 每叶 1 pin + 1 行转发；olen/墙钟 UNRESOLVED |
| T3 T2 + 稀疏 | 同 T2 | **8.8 KB/record = 0.94× HOL** | 需 N3 桥引理（150–250 行） |

合计（两族都做）：tracked 行 **987,616 → 50,400（T3）**；字节 **80.4 MB → ≈1.8 MB**；
仓面 2,681,089 → **≈1.744M（−35.0%）**。

**oleans 只有族 A 有实测锚**（24.5×源字节、叶 38.8 s/10.35 GB、69.0 h）；
LP 侧照实写 UNRESOLVED，不给估算（`hol-parity-gate.md` §2 取数纪律）。

### ③ checker 证明义务清单

**复用（0 行新证）**：`checkPosTMHullP/_sound`（`CertTM.lean:7245/7253`）、
`PosTree.coversB_sound`（`PosTree.lean:55`）、`HullTreeC.sound`（`:128`）、
`BBTree.coversB_sound`（`CertBool.lean:55`）、`checkMonoCorner/monoCorner_le`（`MonoCorner.lean:773/702`）、
`checkDualCMTF/_split/_sound` + `checkDualCMTBaseFlat_implies_tree`（`ColMajor.lean:773/777/809/785`）、
`farkasCheckCol/_sound/_scaled_sound`（`LPFarkas.lean:322/439/476`）、`rowCoreOf/farkasCheck_rowCoreOf`
（`LPFarkasCM.lean:238/243`）、`LpTerminalPin.toCertified`（`LPSchema.lean:362`）。

**必须新证（全是普通引理，零公理/零 `native_decide`/零陈述改动）**：

| # | 陈述 | 规模 | 何时需要 |
|---|---|---|---|
| N1 | `(specs.all f = true) → ∀ s ∈ specs, f s = true` | 3–5 行 | T2 必需 |
| N2 | `(specs.all f = true) → specs.get? i = some s → f s = true` | 3–5 行 | T2 必需 |
| N3 | `farkasCheckColSparse c = true → farkasCheckCol (expandCols c) = true` | 150–250 行 | LP 稀疏（T3）才需要 |
| N4 | `(cs₀ ++ … ++ csₙ).all f ↔ ∀ k, cs_k.all f` | 3–10 行 | LP 按 shard 拆列循环才需要 |

**题面点名的三个名字的 ERRATA**：`checkRows_decide` / `cornerLB_two` / `rowComp_sound`
**不在主仓**（全树 `rg` 0 命中），只在车道快照
`~/c17_backup/lane_snapshots/qitnpea-table-probe-w1/src/{T3_row,T4_table}.lean`
（公理分别是 `[propext]` / 标准三 / 标准三）。要用得先落库。

### ④ 是否需要用户审批 —— 要，3 个点

1. **「生成物不入 git」policy 扩面**（T1/T3 前提）。先例只覆盖 221 个 W1DC 文件
   （`.gitignore:9-12`）。扩到 615k + 305k 行是**证据政策**变更，不是技术细节 ⇒ 用户明批。
   批文须同时钉死：数据源、生成器版本、`manifest.sha256` 路径、重建命令。
2. **`LpTerminalCertified` 索引盲谓词的 DEF-FIX**
   （`LPCert.lean:61` 的 `_id` 未用 ⇒ 一张证书可闭 43,078 条）。`LPSchema.lean:333` 的
   `LpTerminalPin` 已给出正确形状，但改冻结文件要 DEF-FIX + 用户裁决。
   **不批的话 LP 的“43,078 条对齐”是假对齐，族 B 的压缩无意义。**
3. **oleans/D4 测量窗口**（T2 判据要编译 200 个分片模块，最坏 69 h）⇒ 编排者给槽位/预算。

**不需要**：SF（陈述逐字节不变）、任何 585 相关审批。

### ⑤ PARITY 判词

| 卡 | D1 | D2 | D3 | D4 | D5 | D6 | 整卡 |
|---|---|---|---|---|---|---|---|
| A（Tsk） | 0.90× PARITY | 8.3 KB vs 0 ⇒ **STRUCTURAL-DIFF**（下界 259 B/叶） | 37.4× 下界 ⇒ **STRUCTURAL-DIFF**（T3 后 0.18×） | 1.63 GB ⇒ **STRUCTURAL-DIFF**（下界 UNRESOLVED） | **0.10× PARITY** | **PARITY（我方更严）** | **WITHIN-BAND** |
| B（LP） | 1.00× PARITY | 目标 1.00×（现状 OVER-BAND） | 现状 **10.0× OVER-BAND**；稀疏 **0.94× PARITY** | **UNRESOLVED**（LP 锥 0 olean） | **UNRESOLVED**（HOL 15 h≈1.25 s/终端） | PARITY | **OVER-BAND（现状）/ 稀疏后 PARITY** |

判词要点：
- 族 B 现状 `OVER-BAND` 的原因是**编码选择**（十进制稠密 ASCII vs Marshal 二进制），
  不是 LCF/DTT 差异 ⇒ 按 §3 不得由编排者自批，「继续灌 42,889 条稠密证书」判为不可开工。
- 族 A 的超带宽维都已登记为 SD-1/SD-2 并给了可实现下界；`D5` 我们是 HOL 的 1/10。

### ⑥ 是否建议发阶段 1 Lean 原型 —— 建议，且建议先做 1c（LP）

理由与顺序：

1. **1c（LP 单叶 pin，最小风险最大信息量）**：LP 锥 0 个 olean、0 个墙钟数据，
   整个 42,889 条的未来单价是**纯空白**。1 条 pin 模块就能给出 olean/墙钟锚，
   且不依赖任何 policy 变更（`LpTerminalPin` 已在库、`PilotCM` 数据已存在）。
2. **1a（Tsk 单分片批检）**：直接裁决 T2 生死（`olean ≤ 0.9× ∑33` 且陈述逐字节同）。
   若败，族 A 只留 T1/T3，仍能拿 −99.9% tracked 行。
3. **1b（T1 生成器往返，33 叶）**：为 T3 的 N≥30 抽检开口子；本车道已验 1 叶（43/43 五元组同）。

三件都 ≤3 模块、≤1 车道、零主仓改动；止损写在 `DESIGN.md` §6。
**不建议**先做量产：族 B 的 DEF-FIX 未批、族 A 的 policy 未批，量产会直接撞审批墙。

---

## 1. 关键负结果（与工单假设不同、必须入档）

1. **`Interval/Cases` 的 416k/857k 行里，可压的只有 14.1%**（boilerplate）；
   83.3% 是 46.3 个五元大整数/叶的**不可压数值载荷**。
   ⇒ 「紧凑数据」对这一族的行数有效（−98%），**对字节只有 −16%**，对 olean **完全无效**（T1）。
   要压 olean 只能换证明形态（T2，未测）或不存数据（T3）。
2. **`Text/LP` 的 416,279 行里 304,852 行是 42,889 条 `sorry` 骨架，且 0 olean、不在编译锥内**
   （只被 `legacy/…/LPAll.lean` import）。⇒ 它今天对 `sorryAx` 贡献 **0**；
   “压缩这个桶”不等于“清债”，闭合它是**新增** 42,889 条定理。
3. **同图终端不能按图 dedup**：189 条 infeasible 里 134 条同图，但 matrix hash 126/134 互不相同
   （`lp_redundancy.summary.txt`）。省字节只能靠**稀疏**（10.4×），不能靠共享。
4. **LP 侧的“Y/D + checkDualCMTF + by decide”是对的，但表示是稠密的**：
   已闭合样板 `PilotCM` 已是稀疏列主序（矩阵 99.4% 的字节），而 `T*` 是稠密（97.8% 为零）。
   同仓两套表示并存 ⇒ 统一到稀疏是不改信任、只改编码的动作。
5. **`LpTerminalCertified` 索引盲**（`_id` 未用）使“批量闭 42,889 条”在形式上退化，
   这是必须先修的信任问题，不是压缩问题。

---

## 2. 复算与证据

- `bash scripts/run_all.sh` ⇒ `ALL PASS`（32 项断言，覆盖本文所有数字）。
- 数字 → 命令对照见 `Evidence.md` §1–§4；检查器行号见 §5；585 隔离性见 §6。
- HOL 出处全部带 `file:line`：`formal_lp/README.txt:13-15/41/67`、
  `formal_lp/hypermap/verify_all.hl:55`、`text_formalization/nonlinear/ineq.hl:302-321`。
- 唯一一次执行仓内工具：`pipeline/interval/emit_tm_params.py`（1 叶，13.13 s / 27 MB RSS，
  输出只写 `/tmp`），对表结果 43/43 五元组逐字节同。

---

## 3. 主仓改动声明

`git status --porcelain` = **0 行**；本车道未新增/删除/修改任何 tracked 文件；
未运行 `lake`、未编译任何 Lean、未跑闸、未 commit/push。
