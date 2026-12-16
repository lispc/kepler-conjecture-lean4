# DELIVERY — lp-pilot-w1（LP 终端记录端到端定标，2026-11-15）

> 工单完成。**有界定标**：Phase 0 单条 + Phase 1 26 条 + Phase 2 批量 5/10/20 叶；
> 未跑全量 43,078；未改任何 tracked 文件；零新增 `axiom/sorry/admit/native_decide`；
> 未 commit/push。完整数据见 `CALIB.md`，原始证据见 `Evidence.md`，输入基线在 `b/`。

## 一句话结论

42,889 条 bound 叶端到端 **≈795 CPU·h**（生成 120.6 + 编译/内核 674.2），
单 lean 串行 **≈15–20 天**、2 lean **≈7.8 天**；CPU 不是墙，**磁盘是硬墙**：
oleans ≈0.70–0.95 TB（中心估计 0.83 TB），而本机仅剩 1.5–2.0 GB。189 条 infeasible
已全部闭合并复核标准三（**工单 premise“Farkas/G5 未含”过时**）。

## 交付物

| 文件 | 内容 |
|---|---|
| `CALIB.md` | 三阶段实测表 + 43,078 外推 + 判定阈值 |
| `Evidence.md` | 原始命令/日志摘录、axioms 输出、锁日志、ERRATA 证据 |
| `STATUS.md` | 最终状态（每相覆盖） |
| `scripts/` | `chain_one.py`（逐段计时链）、`run_sample.py`、`make_sample.py`、`make_batch.py`、`dat_stats.py`、`with_lock.sh`、`build_cert_colmajor.sh`、`e2e_closure.sh` |
| `logs/` | Phase 0/1/2 全部 `/usr/bin/time -l` 日志、`#print axioms`、锁日志、dat 盘点 |
| `b/` | 输入基线快照（LPPilot.lean、pipeline README/socert/gen_data/flatten_lp/parse_lpcert、LPCert/LPIds、Cert.lean/ColMajor.lean、四类叶骨架） |
| `work/`（/tmp 工作区） | `sample/phase1_results.json`、26 条逐记录产物与 time 日志、`dat_stats.json` |

## 关键实测（详见 CALIB）

1. **Phase 0**（`114084514923_t0000`）：gen_data 1.05 s → glpsol 0.02 → flatten 0.10 →
   SoPlex exact 0.16 → socert 4.30 s；单叶 Lean 编译 30.93 s / 7.82 GB RSS。
   链路与 LPPilot 对表通过（glpsol/SoPlex 比旧记录更快，socert/编译为主成本）。
2. **Phase 1**（26 条：root 10 / easy 分支 5 / easy infeas 1 / hard 5 / hard infeas 5）：
   20 条 feasible 全部发射成功；socert 中位 root **8.99 s**、easy 分支 **7.84 s**、
   hard **11.31 s**（LP 785–1035 vars / 6.9k–10.7k nnz / D 393–1464 bits）。
   6 条 infeasible 按预期在 socert 失败（1.3–1.5 s）——发射侧无 Farkas 通道，**非证明缺口**。
3. **Phase 2**：单叶 30.93 s；Batch-5/10/20 = 155.2/317.3/601.8 s，**每叶摊销恒
   30–32 s**，峰值 RSS 11.5/14.7/19.3 GB，olean 16.3–20.6 MB/叶。
   `#print axioms`：Batch-5/10/20 共 35 条 `bound` 全 = 标准三、35 条 `dual_check`
   = `[propext]`、`sorryAx` 0。另做了 1 条真实叶闭合（pin → `LpTerminalCertified`）
   的 Data+Assembly 实编译 + 探针，同样标准三。
4. **43,078 外推**：剩余待证 = **42,889**（root 19,237 + easy 4,362 + hard 19,290）。
   生成 120.6 CPU·h；编译/内核 674.2 CPU·h（Batch-20 56.59 CPU-s/叶）；
   单 lean 墙钟 358.5 h（批摊销）～463.7 h（生产形分开编）；2 lean 179–232 h。
   总墙钟（含生成、生成可重叠）：**≈15–20 天（1 lean）/ ≈7.8 天（2 lean×10 叶批）**。
5. **infeasible/Farkas：缺口 0**。189/189 已落库（`LPLeafInfeas00` 零 sorry、
   189 个 `Kepler.LP.T<id>` Farkas 模块 tracked + olean 齐、抽查 axioms 标准三）。
   ⇒ 全量工作量从 43,078 降为 **42,889 bound 叶**，无额外 189 条重做。
6. **本地判定**：CPU/墙钟“长窗口可行”，但被 (a) 磁盘 **0.70–0.85 TB oleans**
   vs 本机 1.5–2.0 GB 空闲、(b) 现行 1 lean 纪律 卡死。
   阈值：≥1 TB 空闲盘（建议 1.2 TB）+ 2 lean×≤10 叶批（29.4 GB，pressure<2）
   ⇒ ≈7.8 天；只有 1 lean ⇒ ≈15–20 天背景任务。农场（128 核理想 6.2 h，
   现实 0.5–2 天）同样需要 ≥0.85 TB 存储。

## ERRATA（工单/旧档）

- **`LPPilot.lean` 头注“infeasible 需 `LpFarkasCore`/G5，C1c 未含”已过时**：
  G5 族解析层与 189 个 Farkas 产物模块已落库（tracked + olean），
  `LPLeafInfeas00` 189 条叶全闭；本单复核 axioms 标准三。
- **旧成本档不成立**：README/LPPilot 的“socert ~3.5 min/条”“SoPlex 3 s”“Data 阐明
  423 s”在本机/当前 checker 下实测为 4–12 s / 0.16–0.45 s / 23.7 s；请以本 CALIB 为准。
- **`gen_data` 1 s/条是 CLI 重解析成本**：39 个 .dat 单遍解析共 52.3 s；批量 replay
  后数据段构造 <1 ms/条。全量若按 CLI 逐条跑会白白多烧 ~24–36 CPU·h。
- 既有 `docs/priority-queue.md:361` 已记载“磁盘 860–940 GB oleans / 189 infeasible
  已落库未反映”，本单独立实测与之一致。

## 纪律遵守

- worktree `/tmp/lp-pilot-w1`（HEAD 内容 06285994；实际分出点 `faba29b1`，差一笔 pq 文档）。
- 所有 Lean 编译：全局锁 + `pgrep -x lean ≤2` + `nice -n 19` + 单进程；日志在
  `logs/global_lock.log`；压力全程 1。无 `lake build`/`auto_gate`/地图/root 探针。
- 未改 `Kepler/LP` checker / `LPCert` / `LPIds`；未写主仓 `.lake`（Cert/ColMajor olean
  重建在 lane 的 `/tmp` symlink farm 内）。
- 探针 olean 交付前已清理（磁盘仅剩 1.5 GB，优先让给其它车道）；脚本可重跑复现。
