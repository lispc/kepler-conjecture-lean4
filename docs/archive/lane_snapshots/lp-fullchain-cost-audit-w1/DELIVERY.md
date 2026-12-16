# DELIVERY — `lp-fullchain-cost-audit-w1`

> 2026-12-05。判词 **`LP-COST-CONDITIONAL`**。零 Lean、只读、**本车道对主仓零写入**（同期另一车道改写 Qitnpea fleet，非本车道）。
> 主仓 HEAD `74f560efa`。快照 0 symlink / SHA256SUMS 全备。

## 最值得先做的 5 条

1. **改账本（0 机时，先做）**：把 pq §3 的 `750–1,250 CPU·h / 2 车道 16–26 天` 退役，
   替换为 **hLP 增量 88.1 CPU·h（1/2/3 lanes = 88/44/29 h wall；含已花 144.2 h）**。
   同批勘误两条口径：① checker 的 **46.5 是 user-only，user+sys = 53.0 CPU·h**；
   ② 750–1,250 实际是 **lane-hours（÷2 lanes ÷24 h = 15.6–26.0 天）**，不是 CPU·h。
   引用本审计 §2.1 的逐项对账表即可；不要另写一份数字。

2. **跑 §4 的 5,500 条 pilot（1 个 lean 槽，2–4 分钟）**：这是唯一没实测的性能环节
   （173 片叶装配 + 4.06 GB 闭包的聚合 `#print axioms`）。文件清单、命令、预期、
   3 条负控全部在 `out/pilot_commands.sh` / `out/pilot_master.lean.tmpl` /
   `gen/pilot_plan.py`；22 片全部 pin 已完成（`out/pilot_chunks.json`）。
   **等 compact/n1_i30 收线后由编排者发**，不要与 M-05 抢槽。

3. **在 M-05 跑完前冻结 pin 产物形态（省 88 h 的返工风险）**：`LpTerminalPin`
   已落库（改它 = DEF-FIX），但 `pin` 与 `dual_check` 现在同模块；若后面要加
   「族名/下标归属」字段，重发会重跑 42,889 次 `decide`。建议现在就定：
   `dual_check`（稳定、88 h）与 `pin`（薄、可重发）**分模块发射**，或确认永不加字段。
   证据：E6（归属 BLOCKED）+ M-05 DELIVERY §6。

4. **把 `LpGeoCore`/`LpArchiveCertified` 单列为代码账（不要混进 CPU）**：
   ESTIMATE **3,000–5,900 行 / 9–18 车道周（≈2–4 个月）**。先做 §3.4b 的
   **族/下标归属 + FamX `rowValidOfDatX` 接线**（它是 `ModelSat → pin 行` 的唯一缺口，
   且不改 `decide`）；先复用 `legacy/.../LpSemantics.lean`（1,377 行，已含
   `contraveningLpCond`）与 `TameLp`（11,033 行，`LpFan`+y 界），不要从零写 `lp_cond`。
   旧文档的 6,737 HOL 行**不是**本件移植目标（`lp_main_estimate` 是假设、127 条是 LP117）。

5. **不要追 15 h CPU**：实测地板 = 53 h（≈3.5× HOL 的 15 h），现状 88 h（≈5.9×）。
   能压的是 **wall（2–3 lanes ≤3 天）**，不是 CPU；要到 15 h 量级只有换信任类别
   （LCF/求值，用户裁决），这是 `STRUCTURAL-DIFF`，不是工程欠账。
   可选优化（不必须）：M-05 的 3.4 s/条固定开销消掉可到 ≈53 h，先做 1 条微探针
   （带/不带模块尾 `#print axioms`）再决定，不要直接全量重发。

## 边界（必须随判词一起引用）

- 本审计的 88.1 h 只含 **hLP 的 42,889 条 bound 证书 + 173 片叶**；
  **不含** LP117（`nliLpIneqs` 127 条，6.8M pass 叶，HOL ≈1,136.5 h）与
  `lp_main_estimate` 的 NLI 侧成本。混写会把 88 h 说成千小时级，或反之。
- 88.1 h **买不到** hLP 闭合：`LpArchiveCertified` 的记录↔产物恒等（②）与
  族/下标归属（§3.4b）是 BLOCKED（保真），要代码/数据工作，不是机时。
- `LP-COST-CONDITIONAL` 的两个条件：§4 pilot（U1）与代码账（§5）。
  没有证据支持 `NO-GO`；也没有证据支持 `LP-COST-OK` 的「全链已可收线」。
