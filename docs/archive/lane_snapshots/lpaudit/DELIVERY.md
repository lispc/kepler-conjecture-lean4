# DELIVERY — LP root 灌装审计车道（lpaudit）

日期：2026-10-23。工作树：`/tmp/p4p10`（main HEAD `9fd7af4e` 的 APFS 克隆，
`.lake` 已暖）。本车道只读审计 + 4 条 scratch 试点；**未**一次性灌 43,078 叶、
**未**改机器生成的 `LPLeaf*`、**未**填 `lpArchiveCertificatesDebt`、
**未**做 git/auto_gate/commit。零 `native_decide`/`sorry`/`admit`/新 axiom。

---

## 0. 结论（先行）

1. **root 账本层完全对账**：19,237 条 root id，results.jsonl 唯一 id 19,237，
   exit=0 19,237，**残余失败 0、缺失 0、非 root id 0**。
   21,037 行中的另外 1,800 行是同一批 root id 的历史失败尝试，
   全部后续重试成功；失败原因全部是 Mathlib/LEAN_PATH/ENOSPC/timeout
   环境问题，不是 LP 数学失败。
2. **试点 3 条 + 1 条中位 scaling probe 全绿**：5/5 的 `Data.lean` sha256
   与账本逐字节一致；`#print axioms` 全部
   `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
3. **全量灌装尚未开始**：bound 叶 42,889 条（root 19,237 + easy 4,362 +
   hard 19,290）目前全部仍是 `sorry` 骨架；只有 infeas 189 叶已在库闭合。
4. **两个硬约束**：单记录 `Data.olean` 约 21 MB，全量约 900 GB，
   本机仅 181 GB free；单进程峰值内存约 8.7 GB，36 GiB RAM 只能安全
   2 并发。全量必须分波构建/验收/清理，终装配需大磁盘机器。
5. **最大非机械缺口**：`lpArchiveCertificatesDebt` 的覆盖桥
   （HOL `formal_lp/verify_all`/`lp_certificate` 移植）未完成；
   **叶全闭合也不会自动消除这个 sorry**。

---

## 1. root 对账数字

| 指标 | 数值 |
|---|---:|
| LPIds root 全集 | **19,237**（77 chunk：76×250 + 237，唯一） |
| results.jsonl 总行数 | 21,037 |
| results 唯一 id | **19,237** |
| exit=0 的唯一 id | **19,237** |
| 重复 id（1 失败 + 1 成功） | 1,800 |
| 残余失败 root id | **0** |
| 缺失 root id | **0** |
| 非 root id | **0** |

行级 exit 分布：0:19,237；1:1,785；130:11；-15:2；124:2。
1,800 条失败尝试的分类：1,659 `unknown module prefix 'Mathlib'`、
126 `Mathlib.olean does not exist`、11 ENOSPC、2 lean timeout、2 killed。

字段完整性（19,237 条 exit=0）：sha256 64-hex 100%、seconds>0 100%、
D_bits>0 100%、id/graph/ti 一致 100%。

统计：`seconds` 总 **302.7 CPU-h**（p50 49.2 / p90 73.8 / p99 195.7 /
max 1293.0）；`D_bits` min 109 / p50 1042 / max 1894。
root 全部 `easy_*.dat`、`ti=0`；不涉及 `hard_7.tar.gz`。

---

## 2. 试点 3 条（+1 条 scaling probe）

选择：D_bits 最小 + exit=0 + 字段完整；生成链
`gen_one.py`（gen_data → glpsol → flatten → SoPlex 8.1.0 exact →
`socert.py --col-major --record-id`），闭包模块放
`lean/Kepler/Text/LP/Pilot/`，未改任何 `LPLeaf*`。

| # | id | D_bits | LP vars×rows | 构建用时 | axioms | sha 对账 |
|---|---|---:|---:|---:|---|---|
| 1 | `10968745018_t0000` | 109 | 751×3186 | **87.3 s**（含一次性 LPSchema 28 s） | `[propext, Classical.choice, Quot.sound]` | **逐字节一致** |
| 2 | `105844038257_t0000` | 109 | 703×2957 | **69.3 s** | 同上 | **逐字节一致** |
| 3 | `14302510206_t0000` | 139 | 872×3696 | **73.9 s** | 同上 | **逐字节一致** |
| probe | `90929167843_t0000` | 1,042（p50） | 703×2957 | **61.6 s** | 同上 | **逐字节一致** |

构建分解（Data / Assembly / 根别名 / 闭包）：P1 56/18/3.5/4.2 s；
P2 41/17/3.6/3.6 s；P3 43/19/3.3/3.6 s；P4 34/16/3.3/3.6 s。
另外抽验历史失败 id `62788256193_t0000`：重新生成的 Data.lean sha
与成功账 `da7a4610…` 一致，证明 exit=1 是环境性重试而非数据问题。

产物哈希与日志：`pilot_builds.md`、`axioms_probe.log`。
infeas 基底探针：`lpAllInfeas00` 与 `lpT234511714565t0000` 均标准三。

---

## 3. 全量导入建议波次

| 波 | 范围 | 记录数 | 估计 CPU-h | 2 workers wall | 交付物 |
|---|---|---:|---:|---:|---|
| W0 | 审计 + 试点（本车道） | 4 | — | — | 本文档 + pilot 模块 |
| W1 | root chunk 00–19 | 5,000 | ≈79 | ≈40 h | 5,000 产物 + 20 叶补丁 + 20 探针 |
| W2 | root chunk 20–49 | 7,500 | ≈118 | ≈59 h | 同上（30 chunk） |
| W3 | root chunk 50–76 | 6,737 | ≈106 | ≈53 h | 同上（27 chunk） |
| W4 | easy feasible 重跑 | 4,362 | ≈69 | ≈35 h | 18 叶补丁 + 探针 |
| W5 | hard feasible 重跑 | 19,290 | ≈304 + glpsol 尾部 0–689 | 6.3–20.7 天 | 78 叶补丁 + 尾部清单 |
| W6 | 覆盖桥 + 债务填实 | — | 证明工程 | — | `lpArchiveCertificatesDebt` 无 sorry |
| W7 | 大磁盘终装配 | 42,889 | — | — | `LPAll` + `lpTerminalBoundAll` 标准三 |

root 合计：302.7 CPU-h；2 workers ≈ **6.3 天**（原 runner 实测 7–8 天）。
全量 feasible 合计：≈ 675–1,370 CPU-h；2 workers ≈ 14–28.5 天。
以上为本机标定；大磁盘多核机器可缩短 wall，但单记录内存/oleans 不变。

每波闸：每记录 sha 对账（root）+ `lake build` + `#print axioms` 标准三；
每 chunk `lpAll<Seg>NN` 标准三；每波统计 `:= by\n  sorry` 计数与失败清单。
任一步失败最多重试 1 次，仍失败停批记录 blocker，不得绕过。

---

## 4. 确切 blocker / 风险

1. **覆盖桥未移植（最高优先）**：`lpArchiveCertificatesDebt`（Assembly:6224）
   除 `lpTerminalBoundAll`/`lpAllInfeas` 外，还需要
   `per-record 总量 ⟹ ¬Contravening V` 的 HOL `formal_lp` 链移植。
   **W1–W5 完成也不闭合这个 sorry。**
2. **easy/hard 23,652 条没有在库证书**：2026-09 账本
   `~/lprun-logs/results.jsonl` 不在本机；`results.jsonl.pre-purge.bak`
   只是 root 重跑的 12,470 行子集，不是全量账。easy/hard 必须重跑。
   历史 51 例 SoPlex 放弃需 `glpsol_dual.py`，最慢 13.5 h/例；id 清单
   随旧账丢失，重跑时重新识别。
3. **磁盘**：`Data.olean` 20–22 MB/记录；root ≈400 GB，全 feasible
   ≈900 GB；本机 181 GB free。不能全量保留 olean；终装配 `LPAll`
   需 ≥1.5 TB 空闲磁盘或外置/大机器。
4. **内存**：单进程峰值 8.7 GB（p50）/9.83 GB（max）；36 GiB RAM
   安全并发 2。3 workers 起有 swap/超时风险。
5. **LPCert id 不敏感**：`LpTerminalCertified` 本身不钉 id；生产叶
   必须由 `--emit-closure` 从本记录 `LpTerminalPin` 转发，
   禁止手写五元组/跨记录借用。
6. **infeas 189**：已在 C3 波真化为 Farkas checker 并闭合，axioms
   标准三；但覆盖桥仍需把不可行终端接到分支矛盾。
7. **hard 段复杂性**：15 张图全部多终端；`hard_7.tar.gz` 需解包；
   `make_tasks_hard.py` 的 `add_big`/`high`/`mid`/hinted split 重放
   必须与 `LPIds` 的 DFS 序对齐；W5 首批需人工抽验终端数。
8. **SoPlex 版本**：钉 8.1.0；升级 = 整批重跑 + sha 复核。
9. **exit=1 误读**：1,800 条失败尝试全部是 root id 的环境性重试，
   不是非 root 历史账；无残余失败。
10. **`rss_kb` 字段**：macOS 上实际是 bytes（`ru_maxrss`），
    容量规划不要按 KB 解释。

---

## 5. 明确未声称

- 未声称 bound 叶已闭合（root/easy/hard 42,889 条仍 sorry）。
- 未声称 easy/hard 的 2026-09 证书在当前树中可信存在（账本丢失）。
- 未声称 `lpArchiveCertificatesDebt` 已填实或覆盖桥已完成。
- 未声称全量 43,078 灌装已执行。
- 未声称试点之外的任何 root 记录已生产闭合；试点是 scratch 模块，
  叶文件保持机器生成原样。

---

## 6. 产物与快照

快照：`~/c17_backup/lane_snapshots/lpaudit/`（含 md5 清单）。

| 产物 | 说明 |
|---|---|
| `SCOUT.md` | 阶段 0 对账/基底/映射/风险 |
| `IMPORT_PLAN.md` | 19,237 root + 全量 43,078 的分波方案 |
| `PROGRESS.md` | 时间线进度 |
| `DELIVERY.md` | 本文件 |
| `pilot_builds.md` | 试点用时/哈希/公理 |
| `axioms_probe.log` | 4 pilot + infeas 探针 |
| `audit_roots.py` | 可重跑对账脚本 |
| `root_pass_ids.txt` / `failure_ids.txt` / `failure_attempts.jsonl` | id 账 |
| `root_missing.txt` / `root_failed.txt` | 空（缺失/残余失败 0） |
| `root_chunks.csv` | 77 chunk 成本表 |
| `results.jsonl` / `driver.log` / `progress.json` | 数据备份副本（md5 见 SCOUT §1） |
| `lean/Kepler/LP/T*/` + `T*.lean` | 4 条 pilot 产物模块源码 |
| `lean/Kepler/Text/LP/Pilot/LPRootAudit*.lean` | 4 条 pilot 闭包模块 |

lane 内源码位置（未提交）：
`/tmp/p4p10/lean/Kepler/LP/T10968745018t0000{,.lean}` 等 4 组；
`/tmp/p4p10/lean/Kepler/Text/LP/Pilot/LPRootAudit*.lean`。
