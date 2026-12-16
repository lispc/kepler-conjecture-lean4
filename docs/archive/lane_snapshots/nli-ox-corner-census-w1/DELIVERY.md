# DELIVERY — `nli-ox-corner-census-w1`

日期：2026-12-02。车道类型：**零 Lean / 只读 / 异步**。
工作目录 `/tmp/nli-ox-corner-census-w1/`；快照 `~/c17_backup/lane_snapshots/nli-ox-corner-census-w1/`。
主仓 tracked **零改动**；未跑 Lean / `lake build` / `auto_gate.sh`；未新增主仓文件。

## 交付物

| 文件 | 内容 |
|---|---|
| `OX-CENSUS.md` | 主报告：口径、179 行分解、簇统计、前 20 快赢、需新数学簇、4 个批次工单、HOL 对照、UNRESOLVED |
| `ox_census.tsv` | **179 行全量**：priority / declaration / registry_id / shape_class / template_match / est_loc / route / tier / est_risk / margin_estimate / at_corner / box_id / nslots / prep_hl_line / evidence |
| `ox_parsed.tsv` | 230 行解析底表（含 51 已闭）：decl/registry/line/proof/vars/bounds/kind/γ系数/bump/c0..c3 |
| `stats.json` | 主报告全部计数的机读版 |
| `essential.json` / `domination.json` | 107 essential 与支配边 DAG |
| `scripts/{parse_ox,analyze_ox,essential,build_census}.py` | 可复现脚本（`python3 -I`） |
| `logs/` | 解析 / 对表 / essential / build / 支配抽检日志 |

## 头条结论

1. **179 open Ox 子债 = 72 同形复用 + 107 essential**。
   - 72 = 39 `exact` 同文 + 1 已闭同文（`n4_i42 ≡ n3_i18`）+ 13 盒包含
     + 2 slack 支配 + 17 系数支配。
   - 零新数学可立即 declaration 级关闭（照 `nli-reductions` 8 条先例）；
     根面 axioms 不变（上游 representative 仍 sorry）。
2. **107 essential**：66 PLAIN 角点 + 12 HALF 角点 + 13 HALF 角点 split
   + 16 HALF y4-内部（含 4 条 split）。
3. **成本集中**：essential 估 820k 行；非 split 189k；split 631k（77%）。
   box 13/14/5 的 4 条 split 行 = 541k（66%）。
4. **gate 未变**：S2a 0/1,159 BLOCKED（`chain_idx2`）；S2b-a PAUSED；
   用户 2026-12-01 已暂停全量路线。本报告不重定价、不判数学 NO-GO。
5. **建议先发 W1**：`ox-derive-72-w1`（888 行，唯一新引理是 `dihY∈[0,π]` 桥）；
   W2/W3/W4 全部挂在 S2a 上，建议先做单盒 pilot。

## 校验

- atlas 179 ↔ TSV 179：集合相等。
- 230 声明与 `g4feas-w1/CENSUS.tsv` 逐条对表：0 失配。
- 39 DUP + 1 DUP-CLOSED：去空白逐字符同文（0 失配）。
- 46 条真支配边：`g4core.py` float 抽检 46×200 点，0 违反，min(B−A)=+2.5727e-4。
- `ox_census.tsv`：179 行 + 表头；`ox_parsed.tsv`：230 行 + 表头。
- 快照 **0 symlink**；SHA256SUMS 见下。

## 快照 SHA256

见同目录 `SHA256SUMS`（生成于 2026-12-02；`find . -type l | wc -l` = 0）。

## UNRESOLVED（详见 OX-CENSUS.md §10）

1. γ4 余量是 `g4feas-w1` [ESTIMATE]（60 dps，不是全盒 B&B）。
2. `chain_idx2` / S2a gate 未闭；本报告未重定价。
3. `est_loc` 是规划估计（每槽 60–200 行、每点 110–250 行）。
4. 17 条 DOM-BOUND 依赖 `dihY ∈ [0,π]` 引理（数值范围已核，Lean 定理待补）。
5. split 行的 box→点数归箱按 `plan.json`/`S2B_BATCHES` 外推。
6. 4 条 y4-interior split 行同时计入 W3/W4，不要重复计价。
