# DELIVERY — `lean436-precompile-w1`

车道：2026-11-27，用户明批「当然需要 precompileModules」。
目标：Lean **4.36** 下复现 4.32 `precompileModules` + `--load-dynlib` 加速，
1 非 R + 1 R CertShards 对照，判定全量 575 能否从 **236–290 h** 降到 ≤25 h（最低 ≤58 h）。

**判定：GO**（非 R 12.94×/13.72×、R 12.76×；全量投影 **19.6–24.0 h**）。

> **2026-11-27 17:30 状态：Phase 2B 被用户叫停**（转 4.36 + Text-only 路线）。
> 停下时已完成 **492/580**（0 anomaly、全 ax=1 hash=1、dyn 总计 6.55 h、11 件聚合 12.58×），
> 未完成 88 件（PentR3 K002–K009 + QuadR K000–K079，见 `data/full580_unfinished.txt`）。
> 全部已完成产物（岛、1043 dylib、bundle、492 件台账与日志）按原样保留在本快照；
> **未重启任何编译**，结束时全机 0 个 lean、无 lake。

## 交付物（本快照）

| 路径 | 内容 |
|---|---|
| `REPORT.md` | 全量报告：机制、闭包、构建成本、加速、公理审计、投影、UNRESOLVED |
| `DESIGN.md` | 设计：为何必须整棵 import 闭包、recipe、与 4.32 的差异（侧树 olean）、bundle 理由 |
| `STATUS.md` | 车道状态（含判定表） |
| `UNRESOLVED.md` | 未做/未定项与适用范围 |
| `SHA256SUMS` | 本快照全部文件哈希 |
| `scripts/closure436.py` | 闭包计算（注释剥离 + `public/meta import`/`import all`） |
| `scripts/build436.sh` | 1043 模块串行构建（lean -c + clang；guard/槽/orphan/可续跑） |
| `scripts/build_bundle436.sh` | 1041→1043 个 `.o.export` 一次链成 bundle |
| `scripts/run_shard436.sh` | base / dyn 单 shard 计时运行 |
| `scripts/ax_probe436.py` | `#print axioms` 探针生成 + 依赖集合/陈述哈希校验 |
| `scripts/snapshot.sh` | 本快照生成脚本 |
| `scripts/env_probe.sh` | 环境/工具链/包 rev 取证 |
| `data/modules_kepler.tsv` | 41 个 Kepler 模块（39 闭包 + PentTop/QuadTop 扩展） |
| `data/modules_pkg.tsv` | 1002 个包模块（module/pkg/root/rel） |
| `data/build_order.txt` | 1043 模块 deps-first 拓扑序 |
| `data/build_list.tsv` | 构建输入（module/pkg/root/rel，拓扑序） |
| `data/closure_stats.txt` | 闭包统计与 target 清单 |
| `data/measurements.csv` | 逐模块 lean/clang/link wall、峰值 RSS、C/o/olean/dylib 体积 |
| `data/PROD_MANIFEST.tsv` | 逐模块 source/olean/dylib 三哈希 + flags + build_cmd + 时间戳；含 `__PROD436_BUNDLE__` 行 |
| `data/bundle_members.txt` | bundle 成员清单（拓扑序） |
| `data/runs.csv` | 各 run 的 wall/user/sys/maxRSS |
| `data/probe_results.txt` | 两个 shard 的公理集合与陈述哈希校验输出 |
| `logs/` | 全部逐模块 build 日志（lean/cc/link）、bundle link、run、axiom probe |
| `artifacts/K008_{base,dyn}.olean`、`HexRK001_{base,dyn}.olean` | 与 census 池**逐字节相同**的产物（三同一 SHA） |
| `artifacts/prod436_bundle.dylib` | 聚合 bundle（100,723,280 B，sha256 `ef41f843…`） |

## 可复用产物路径（Phase 2B 停下时的现场）

| 产物 | 路径（车道 / 快照） | 规模 |
|---|---|---|
| 4.36 岛 | `/tmp/lean436-precompile-w1/island/` → 快照不含（太大） | 源码 331 MB + olean 闭包 8.1 GB；`build/lib` **10,583** olean（CertShards 493）、**1043** dylib、0 symlink |
| 聚合 bundle | `island/build/lib/prod436_bundle.dylib` → `artifacts/prod436_bundle.dylib` | **124,010,064 B**、sha256 `410fc87c4737ff55ab090e8b7d572c5cc26fc8c8293a1e1299fa44892bca4301`、1043 成员 |
| per-module manifest | `data/PROD_MANIFEST.tsv` | 1043 行三哈希 |
| 构建成本 | `data/measurements.csv` | 1043 行 |
| 全量重放台账 | `data/full580.tsv` | 497 行 / 492 模块 |
| census 基线 olean | `data/baseline_oleans/` | 13 件 |
| 未完成清单 | `data/full580_unfinished.txt` | 88 件 |
| 逐 shard 证据 | `logs/full580/*.{compile,axioms}.log` | 492×2 |
| 2A 公理证据 | `logs/probe_ax_*.log`、`data/probe_results.txt` | 4 件全 MATCH |

## 关键数字

| 项 | 值 |
|---|---|
| 闭包 | 1245 模块 = 39 Kepler + 1002 包 + 204 工具链（Init/Lean/Std） |
| 构建 | 1041 模块；lean 2,943 s / clang 221 s / link 57 s = **53.7 min**；峰值 **19.40 GB**；0 fail |
| 单件最坏 | `ArchiveData.Pent` 1,065.31 s / 19.40 GB；`CertData.HexTop` 946.75 s / 16.93 GB（均 < 2 h / < 24 GB） |
| bundle | 100,723,280 B、1041 成员、1041 个 `initialize_*`、70,762 全局符号、0 dup |
| `Hex.K008` | 606.00 s（census）/ 642.89 s（自测） → **46.84 s** = 12.94× / 13.72× |
| `HexR.K001` | 2,216.29 s（census） → **173.63 s** = 12.76× |
| `Hex.K076` | 12.40 s → 3.85 s = 3.22×（小件固定成本 ≈3 s） |
| 公理 | 两件 = 标准三 + 各自 `native_decide` 公理；陈述哈希 MATCH `docs/trust-base.tsv` |
| olean | base = dyn = pool，逐字节同一 SHA（K008 `93d3396d…`、HexR `83645399…`） |
| 全量投影 | 18.65–22.78 h + 0.90 h 构建 = **19.55–24.01 h**（12.1×） |

## 纪律

- 主仓 tracked 零改动（`git status --porcelain` 空）；`lean/`、`pipeline/`、`docs/` 未写。
- 岛复制式、0 symlink；未跑 `lake build`、未跑 `auto_gate.sh`、未跑地图仪器；
  未碰 CertTM hold 区；未跑全量 580。
- 零新增 `axiom`/`sorry`/`admit`/`native_decide`/`extern`/`implemented_by`；零手写 C。
