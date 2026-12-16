# DELIVERY — `compile-speed-research-w1`

判词：**GO**（有可复用结论 + harness；部分条目 UNRESOLVED，见 REPORT §6）

## 交付物

| 文件/目录 | 内容 |
|---|---|
| `REPORT.md` | 发现 + 杠杆排序（8 条）+ 不建议做清单 + 分层归因 + 证据等级 |
| `PLAYBOOK.md` | 换机器/换版本/发布的决策树、基线基准表、回归模板、预算模板、踩坑 10 条 |
| `bench/run_bench.sh` | 统一驱动：`--label/--suite {core,mathlib,real}/--jobs/--repeat/--toolchain` |
| `bench/harness/` | `measure.py`（/usr/bin/time -l + 并发环境记录）、`tabulate.py`、`gen_synth.py`、`module_stats.py`、`env_snapshot.sh`、`concurrent3.sh` |
| `bench/synth/` | 46 个核心合成模块 + 3 个 lakefile 变体（不依赖 mathlib，不碰主仓） |
| `bench/synth/mathlibbench/` | 15 个 mathlib tactic/import 隔离模块（只经 `LEAN_PATH` 只读引用主仓） |
| `data/` | `SUMMARY.json`（机器可读关键数字）、`profile_summary.csv`、`module_stats.csv`、`import_probe.jsonl`、`jobs_certd.jsonl`、`env_snapshot.txt`、`bench_suite/`（套件 CSV+JSONL）、`cnt_*.txt` |
| `logs/` | 全部 `--profile` 原始输出（27 份）与 lake 日志 |
| `probe/mods/` | import-only 探针（含 Assembly 待池恢复后补测的 `P_assembly.lean`） |
| `tools/` | `import_graph.py`（闭包/avl 报告）、`cc_wrap.sh`（LEAN_CC 证明用） |

## 三条最重要结论

1. **固定 import 费**：7,975 个模块（70.9%）付 3.4 s CPU / 5.5 GB RSS；其中 Mathlib 占
   8,639 模块 / 5.4 GB，Kepler 自身 6,890 模块的闭包只再加 1.34 s / 1.06 GB。
2. **重件的钱花在证明重建**：95–99%，主凶 `norm_num`/`linarith` × 大项 + IR 解释器桶；
   内核 1–3%，**codegen 0**（olean 构建不调 clang）。最重单模块 503.5 s / 4,921 CPU-s / 21.25 GB。
3. **每模块 `-j2`**：3 并发重件 CPU −31%（wall +12%）；单件 CertD CPU −55%。
   排产必须按内存（存在 21.25 GB 单件），不能按"3 lean 进程"一刀切。

## 未闭合（UNRESOLVED）

- `Kepler.Assembly` / `Kepler.Final` 岛件、`Graphs`/`LP` 分片的 `-j` 曲线：测量窗口内
  `Graphs` 318/951、`LP` 6/1,150 olean 缺失（池恢复未覆盖）。探针已备。
- `interpretation` 桶逐文件触发机制（已给线索：linarith 14–21 ms/次 + 巨型项 simp/unfold）。
- `--incr-save/--incr-load`、`--server`、`-T`、RAM disk、`implemented_by`（有意不做）。

## 纪律

主仓 tracked 零改动（`git status` 的两处 M 是编排者 15:16 并发写入的 pq/nli-campaign，
非本车道）；未跑 `lake build`（仅合成项目 `/tmp` 内）；全部 lean `nice -n 19`、单测量进程、
pressure=1；无新增 `axiom`/`sorry`/`native_decide` 入库（合成基准的 native_decide 只在 /tmp）。

## 需编排者知悉的两件小事

1. 本车道目录混入了**非本车道产物**（来自 `land-batch-w1` 的恢复日志分析）：
   - 已被我误删：`out/recovery_log_stat_snapshot.txt`（48 KB）、`out/recovery_records.tsv`（123 KB），mtime 14:09；
   - 仍在并已原样保留在快照：`scripts/analyze_recovery_logs.py`（14:07）、空目录 `work/`（13:58）。
   这两项**不计入** MANIFEST；若 `out/` 两份数据有用，需由 land-batch 车道从
   `/tmp/land-batch-w1/logs` 重生成。除此之外本目录无外来写入。
2. `docs/compile-speed.md` 是**草稿**，未 apply 到主仓；是否入库、放哪里由编排者决定。
