# 收工步骤规划（Wrap-up Plan）

> 状态：**方向已批（2026-11-27）；执行择机**。Probe A 结果见 §3（待回填）。
> 定位：把当前 589 根面、48 条具名义务、585 信任基座打包成**条件 capstone +
> 跨系统组合 + 48 条义务 manifest**的收工交付；**不放弃未来重启农场完全体**。
> 数字只引用：实时状态以 `docs/priority-queue.md` 文件头/§1/§8 为准，本文不另存账本。

---

## 0. 目标与非目标

### 目标

1. **一个机器检查的条件 capstone**：`ComputationalHalf → TheKeplerConjecture`，
   capstone 本身**零 sorry、标准三**；48 条计算义务作为结构字段，不再匿名散落。
2. **一张 48 行义务 manifest**：每行 = Lean 陈述 hash + HOL `file:line` + 数据 hash +
   当前路线/状态；这是“我们的 Text + HOL 计算半部”的桥。
3. **一份可复现的信任清单**：585 native（580 shard-range + 5 tri-single-seed）+
   106 Top\* kernel + 48 条义务；数据/生成器 sha256；4.32 复现基线。
4. **一份组合叙事**：现代 Lean Text + 历史 HOL 计算半部 + 现代 585 枚举；
   信任边界显式；不宣称“无条件 589”或“100% 现代”。
5. **未来重启的接口卫生**：LP/NLI 半成品模块的表层代码、文档、接口达到
   “下一个农场车道可以无歧义接手”的程度（§5）。

### 非目标（明确不做）

- 不把 48 条塞进根面假装无条件；不新增 axiom / sorry / native_decide。
- 不做 LP 全关（3–4 个月；见 §9）；不做 47 nli 农场（~25.6k CPU·h）。
- 不逐行翻译 HOL 证明；桥只到陈述级保真。
- 不把 4.36 工程 blocker 当收工前提；artifact 以 **4.32** 为复现基线。

---

## 1. 基线（2026-11-27）

| 项 | 值 |
|---|---|
| 根面 | `#print axioms Kepler.the_kepler_conjecture_e2e` = **589** = 585 native + 标准三 + `sorryAx` |
| 仓面 SORRIED | **48** = Assembly 48（47 `nli*` + 1 hLP）+ Text 0 |
| 585 构成 | `CertShards.*_shard_*` 580（shard-range）+ `tri_shard_0..4` 5（tri-single-seed） |
| 另有的 kernel 族 | 106 个 `Top*Shard`（`decide +kernel`，无 native 公理；census 104 OK + 2 BUDGET_CAP） |
| Text | 0 sorry；标准三 |
| 工具链 | 4.32.2（复现基线）；4.36 为工程升级，CQITNPEA 记 `DEPTH-EXCEEDS` 边界 |
| 信任基座 | 585 native 已定格（基线 T `52275a1c`，2026-11-09）；`docs/trust-base.tsv` 逐条钉名 |

---

## 2. 三层交付物

### 第 1 层：条件 capstone（Lean）

新建 `lean/Kepler/Reduction.lean`（名字待定）：

```lean
import Kepler.Assembly

namespace Kepler.Assembly

structure ComputationalHalf where
  hNL : TheNonlinearInequalities   -- 47 nli*
  hLP : LinearProgrammingResults   -- 1 hLP

theorem kepler_of_computational_half (h : ComputationalHalf) :
    TheKeplerConjecture :=
  assembly h.hNL h.hLP textCapstone

#print axioms kepler_of_computational_half
```

- 期望 `#print axioms` = `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。
- 若 `textCapstone` 自己带 `sorryAx`（Probe A 会告诉我们），把 `hTC : TextCapstone`
  也放进结构；仍然条件化，但义务数从 48 变 49，账要重算。
- **不改** `the_kepler_conjecture_e2e` 的陈述/证明；`Final.lean` 一行不动。

### 第 2 层：48 条义务 manifest

`docs/obligations.tsv`（或 `docs/wrapup/obligations.tsv`），48 行，每行：

| 列 | 内容 |
|---|---|
| `id` | `nli*` 名 / `hLP` |
| `lean_name` | `Kepler.Assembly.<name>` |
| `module` | 定义所在模块 |
| `statement_sha256` | Lean 陈述（规范化后）hash |
| `hol_file` / `hol_line` | `reference/flyspeck/...` 的对应定理 |
| `hol_statement` | HOL 原句（截断 + 全句 hash） |
| `data_source` / `data_sha256` | 证书/数据文件（`.dat`/`bank_*`/`ineq.hl`） |
| `route` / `status` | WIRE / MATH / FARM / LP；已闭/未闭 |
| `note` | DIFFERS / UNRESOLVED / 已有资产 |

- 47 `nli*` 的路线以 `docs/nli-campaign.md` 为准；hLP 以 `lp-hLP-scout-w1` 的
  `inventory.tsv` 为准。
- 映射脚本：扩 `scripts/trust_manifest.py` 或新增 `scripts/obligation_manifest.py`；
  读 Lean 源/`#print`、读 HOL 源、算 hash、逐行对表；`--check` 供 release 用。
- 任何“Lean 陈述 ≠ HOL 陈述”的项标 `DIFFERS`，不粉饰。

### 第 3 层：组合叙事 + 释放包

- `docs/COMPOSITION.md`：三层结构（Text / 585+106 / 48 义务）、HOL 桥、信任基座、
  PARITY CARD；每个“HOL 证了 X”带 `file:line`。
- `docs/wrapup/REPRODUCE.md`：4.32 复现命令、585 manifest `--check`、
  `#print axioms` 三件套；4.36 的 CQITNPEA/CertP 边界。
- `docs/wrapup/PAPER-OUTLINE.md`：论文/预印本提纲；标题建议
  “A modern text formalization of the Kepler conjecture, composed with the
  original Flyspeck computation”。
- release tag + artifact README（不做 `push`，除非用户另批）。

---

## 3. Probe A（条件 capstone 公理面）

**状态：进行中（2026-11-27）**。步骤：

1. 4.32 主仓 `.lake` 缺 `Kepler/Graphs/ArchiveData/Pent.olean`；先重编该数据模块
   （3.8 MB 源，峰值 ~6.3 GB）。
2. 把 `Kepler/Assembly.lean` 重编到 `/tmp/capstone_probe/Kepler/Assembly.olean`
   （避开陈旧 `.lake` olean 的 pitfall 14）。
3. 在 `/tmp` 岛建 `Probe.lean`（`ComputationalHalf` + `kepler_of_computational_half`），
   `LEAN_PATH=/tmp/capstone_probe:...` 编译，读：
   - `#print axioms kepler_of_computational_half`
   - `#print axioms assembly`
   - `#print axioms textCapstone`
4. 结果回填本节；若 `textCapstone` 带 `sorryAx`，改设计（见 §2 第 1 层）。
5. 清理 `/tmp` 与主仓未跟踪文件；主仓 tracked 零改动。

**环境阻塞（2026-11-27 实测）**：主仓 4.32 `.lake` 不是完整验收池。
`Kepler/Graphs/ArchiveData/Pent.olean` 缺失（已重编：**1,756 s / 20.86 GB 峰值**，
344,802,152 B）；`Kepler/Interval/Cases/C1965189142aHullT5.olean` 也缺失（重编中，
~8.3 GB）。Pent 与 D/580 并发时总 RSS 一度逼近/超过 24 GB 护栏 ⇒ **重型数据模块
必须单槽**，这条记入环境坑。探针继续按“补缺 → 新 Assembly 到 /tmp → Probe”推进；
若再出现大件缺失，先报告，不无界重建整池。

**判词记录**：`PROBE-PENDING` → 回填后改 `PASS` / `ADJUST`。

---

## 4. 工作流（执行阶段）

| 流 | 内容 | 性质 | 估算 | 交付 |
|---|---|---|---|---|
| **W1** `kepler-reduction-w1` | `Reduction.lean` + Probe A 复跑 + 岛验收 | 1 个新 Lean 文件 | 1–2 周 | `patch.diff` + `#print axioms` |
| **W2** `obligation-manifest-w1` | 48 行 TSV + HOL 映射 + 陈述 hash | 零 Lean | 2–3 周 | `obligations.tsv` + 脚本 + `--check` |
| **W3** `trust-base-audit-w1` | 585 复核 + 106 Top\* + 数据/生成器 hash | 零/极少 Lean | 1–2 周 | `trust-base.tsv` 增补 + PASS 日志 |
| **W4** `composition-doc-w1` | `COMPOSITION.md` + paper outline + parity cards | 零 Lean | 2–3 周 | 文档 + 卡片 |
| **W5** `surface-polish-w1` | LP/NLI 半成品模块的表层卫生（§5） | 注释/文档为主 | 2–3 周 | `INTERFACES-LP.md` / `INTERFACES-NLI.md` + 模块头 |
| **W6** release | 复现、审计、打包 | 文档 | 1 周 | tag + README + SHA |

W1–W5 可并行；主仓只有 W1 的新文件与 W5 的注释改动，逐笔走
`patch → git apply --check → 4.32 岛验证 → 编排者亲跑 #print axioms → commit`。

---

## 5. 未来重启：LP/NLI 表层卫生（W5）

> 用户 2026-11-27：不放弃未来农场完全体；半成品模块至少表层代码/文档/接口要清晰。
> 原则：**只动注释、文档、模块头、签名表；不改陈述、不改证明、不加 sorry/axiom。**

### 5.1 LP

- `lean/Kepler/Text/LP/` 每个 `LPLeaf*` 文件头：用途、数据源、生成器命令
  （`gen_lp_skeleton.py` / `socert.py --col-major`）、当前状态（骨架 sorry / 闭合）。
- `LPAll` / `LPIds` / `LPCert` / `LPSchema` 的公开 API 表：`#check` 输出 +
  每个声明的一句话语义 + 消费者。
- `docs/wrapup/INTERFACES-LP.md`：
  - 43,078 终端记录 = 42,889 bound + 189 infeas 的分解；
  - 189 infeas 已闭（Farkas checker，`7ba6b5b7b`）；
  - 42,889 bound 的 0 闭合状态；`LpTerminalCertified` id 敏感性缺口
    （`LPCert.lean:61`）；`LPAll:553` 未接钉定；
  - 覆盖桥 `LPCoverage.lean` 267 行（快照未入仓）与成环原因；
  - **未来路径**：`lp-packed-single-leaf-w2` b2（49× olean，395,784 B/叶；
    wall 1.05–1.21×；单叶 bounded GO，未车队化）；b2 车队化 2–4 周；
    全量 42,889 叶 ~750–1,250 CPU·h / 2 车道 16–26 天；覆盖桥 2,500–5,000 行；
  - 数据/证书清单（39 文件 / 423,745,951 B / sha256）指向
    `lp-hLP-scout-w1/inventory.tsv`。
- `docs/wrapup/INTERFACES-LP.md` 必须能回答：“下一个农场车道从哪开始、先跑什么、
  哪些是已知边界、哪些是未解释的口径（cs=5,565 vs 3,202 nnz）”。

### 5.2 NLI

- `docs/wrapup/INTERFACES-NLI.md`：
  - 47 条清单 = 38 nliRest + 4 nliTsk + 1 nliCell3 + 4 直挂；
  - 每条：Lean 名 / HOL `file:line` / 路线（WIRE/MATH/FARM）/ 当前状态 /
    已有资产 / 已知负结果；
  - 总成本：27+ 农场，26 条实测 21,156 CPU·h，外推 30 条 ≈25.6k；
  - T1/T2 非农场候选与止损；
  - 已闭件与负结果索引（`nli-campaign.md`）；
  - **未来重启入口**：哪条先做、哪条必须农场、哪条已有 kit 可直接接。
- `Assembly.lean` 的 `nonlinearInequalities` 组装处加一段注释：47 条的名字/顺序/
  与 manifest 的对应；不改证明。
- `NliBanks*` / `NliWt0*` / `NliCell3*` 等 kit 的模块头：用途、HOL 来源、
  被哪条 nli 消费；未消费的标 `UNUSED-ASSET`，不要删。

### 5.3 卫生验收

- `#check` 表 100% 覆盖公开声明；每个 `sorry` 都有具名债点/`NEEDS` 注释；
- 文档里的每个数字带出处（pq/地图/快照）；
- `git diff` 只含注释/文档；Lean 模块重编 RC=0/0 error；陈述/公理面不变；
- 不新增 `sorry`/`axiom`/`native_decide`。

---

## 6. 验收（硬线）

1. `#print axioms Kepler.Assembly.kepler_of_computational_half` =
   `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无新公理。
2. `#print axioms Kepler.the_kepler_conjecture_e2e` 仍 **589**，一字不改。
3. `docs/obligations.tsv` **48/48** 行；每行有 Lean hash + HOL `file:line` + 数据 hash；
   0 缺、0 重；`--check` PASS。
4. `python3 scripts/trust_manifest.py --check` PASS；585/585；形状 580+5。
5. `COMPOSITION.md` 每个外部断言有 `file:line`；无“无条件/100% 现代”措辞。
6. 4.32 复现 `Final` 589；4.36 的 CQITNPEA/CertP 边界写清。
7. W5 的 LP/NLI 接口文档能独立回答“未来农场从哪开始”，且 `git diff` 仅注释/文档。

---

## 7. 风险与止损

| 风险 | 处理 |
|---|---|
| `textCapstone` 带 `sorryAx` | Probe A 先测；若带，`ComputationalHalf` 加 `hTC` 字段，义务数 49，账重算 |
| `Reduction.lean` 触发 import 环/重复接口 | 只 import `Kepler.Assembly`；不改既有声明；>450 行或 3 轮卡死 ⇒ 止损交班 |
| 48 条中 Lean/HOL 陈述不一致 | 标 `DIFFERS`/`UNRESOLVED`，不粉饰；不为了让映射好看改陈述 |
| 585 manifest 有 stale hash | release 前 `--check` 必须 PASS；不 PASS 不打包 |
| 4.36 CQITNPEA 深度边界 | artifact 钉 4.32；4.36 只作工程升级记录 |
| W5 注释改动误伤证明 | 只改注释/文档；每模块重编 RC=0/0 error；`git diff` 人工核 |

---

## 8. 时间表（择机执行）

| 周 | 事项 |
|---|---|
| 1 | Probe A + 结果回填；W1 工单；W3 复核；W5 清单 |
| 2–3 | W1 `Reduction.lean` 落库；W2 48 行骨架；W5 LP/NLI 接口文档 |
| 4–5 | W2 HOL 映射填全；W4 `COMPOSITION.md` + paper outline |
| 6 | W6 复现、审计、release 包；未来重启 roadmap 定稿 |

---

## 9. 未来重启 Roadmap（不在本次收工内）

| 路线 | 成本 | 前置 | 备注 |
|---|---|---|---|
| **LP b2 全关** | 42,889 叶 ~750–1,250 CPU·h / 2 车道 16–26 天；b2 车队化 2–4 周；覆盖桥 2,500–5,000 行；总 3–4 个月 | 用户批 generator 车道；193 模块池恢复；b2 49× 外推核实 | 磁盘 ~17–26 GB（不是 1 TB）；见 `lp-packed-single-leaf-w2` / `lp-hLP-scout-w1` E8 |
| **NLI 农场** | 27+ 农场，26 条 21,156 CPU·h，外推 ~25.6k | 用户批农场；池/并发/磁盘 | 无农场基本做不完 |
| **636 信任类版** | 48 条 HOL/LP-witnessed 进基座 | 改 `AGENTS.md` §1 验收式；用户明批 | 无条件但显式信任类；不是零公理 |
| **LP 部分关** | 减 sorry 恒为 0（`sorryAx` 全有全无） | — | 不建议 |

---

## 10. 决策日志

| 日期 | 决策 | 出处 |
|---|---|---|
| 2026-11-27 | 收工方向 = 条件 capstone + 跨系统组合 + 48 条义务 manifest；不放弃未来农场 | 用户本会话 |
| 2026-11-27 | Probe A 启动 | 用户本会话 |
| 2026-11-27 | D（M1 P3）明批；CertP 单槽 `-M 28672` 例外明批 | 用户本会话 |
| 2026-11-27 | LP 不带入本次收工；b2 路线留作未来重启 | 用户本会话 + `lp-hLP-scout-w1` E8 |
