# DELIVERY — `nli-hol-arch-gaps-w1`

零 Lean 研究车道（2026-12-04，编排者按用户指令派发）。工作 `/tmp/nli-hol-arch-gaps-w1/`；
快照 `~/c17_backup/lane_snapshots/nli-hol-arch-gaps-w1/`（0 symlink）。

## 纪律声明（逐条）

- **零 Lean**：未跑 `lean` / `lake` / `auto_gate.sh` / `e2e_reach_map` / `global_reach_map` /
  `orphan_histogram`；本车道无任何编译产物。
- **主仓 tracked 零改动**：未写 `lean/`、`docs/`、`scripts/` 下任何文件；未 `git add`、未
  `git commit`。生成时 `git status --porcelain` 的 7 个 ` M` 全是**开工前已存在**的
  编排者/他车道改动（`docs/history/lanes-2026-12.md`、`docs/hol-parity-gate.md`、
  `docs/nli-829-hessian.md`、`docs/nli-campaign.md`、`docs/nli-ox.md`、
  `docs/priority-queue.md`、`docs/taylor-cert-layer.md`），本车道一个字节都没碰。
- **只读 `reference/`**：全部 HOL 解析是 `open(path,'r')`，无写回。
- Python `-I`（隔离模式）、`nice -n 19`、单进程串行（无分片、无并发）。
- 无超时、无 subagent、无后台任务。
- 数字只引用 pq/快照/本车道实测，不手抄实时计数；取不到写 `UNRESOLVED`。

## 基线

- HEAD = **`8fe3332f859a18ebd7d05083c0cdb5e1aae03020`**（2026-12-04；开工 `a61385513`,
  收尾 `1ad3d27b0`；两次前进均 `Docs:` 提交，未改 `reference/`/`lean/`/账本，
  所有解析已在 `8fe3332f` 的文件状态下重跑）。
- 债务口径：pq 文件头 **SORRIED 367** = 35 rest + 3 Tsk + 4 直挂 +
  324 子债（107 Ox + 117 LP + 75 T11 + 25 Kc）+ 1 hLP；另记 pq 的
  364 = 35+3+2 `*Ids` 桩+324 与本文件的 367 分解**不可互换**。

## 产物

| 文件 | 行数 | 内容 |
|---|---:|---|
| `HOL-ARCH-GAPS.md` | 544 | 主文档：§0 口径 / §1 补细考古 / §2 Lean 缺口 / §3 优先级 / §4 UNRESOLVED / §5 证据索引 |
| `out/debt_arch.tsv` | 368 | 367 债逐行：族/声明/Lean 位置/original_id/HOL ineq+prep 行/box 析取/split 叶/语句/pass 叶/CPU/atan2/DAG/考古深度/缺口状态 |
| `out/lean_gaps.tsv` | 37 | 36 个缺口模块：职责/已有资产/预计行数/依赖/校准依据 |
| `out/module_priority.tsv` | 22 | 21 个模块优先级（P0 5 / P1 6 / P2 10） |
| `out/main109_hol.tsv` | 110 | TerminalV11 的 109 条 id × HOL 归属（mei/ineq 行、prep 行、split 树、azure 语句/叶） |
| `out/azure_by_prep.json` | — | 812 个 prep id 的 azure 逐语句 pass/glue/mono/time 去重聚合 |
| `out/hol_parsed.json` | — | ineq.hl(176 idv) / main_estimate_ineq.hl(79) / prep.hl(812) / break_case(462 树) 的解析 |
| `out/rest_azure_crosscheck.txt` | 43 | 42 债的 atan2 vs azure 逐条对账 |
| `scripts/*.py` | 5 | 可复跑解析（§5.1 给命令顺序） |

## 头条结论（7 条）

1. **补细了 6 组**：WKGUESB（§1.1）、IYOUOBF sym（§1.2）、T11 40 直挂逐 id（§1.3）、
   rest 35 逐债（§1.4）、TerminalV11 的 109 条 HOL 归属（§1.5）、LP 117 与 hLP 两对象
   + `formal_lp/` 9,326 行逐文件（§1.6）。
2. **WKGUESB = 636,934 pass 叶 / 234 语句 / 70 叶 split 树**，占 42 债 pass 叶的 93.3%、
   全部 open NLI 债 23,877,492 叶的 2.7%，是单债天花板。
3. **4 条 coord-cmp 在 HOL 只是剪枝**，不是 wlog；wlog/ordered-cone 属下游
   `REAL_WLOG_SIMPLEX`（与 RIBCYXU 判读同构）——这条判读对 WKGUESB/IYOUOBF/RIBCYXU 通用。
4. **TerminalV11 不缺模块**：109 条 = 69 mei + 5 ineq.hl + 35 `mk_ineq_hex` 生成；
   109/109 有 prep、62 有 split 树；`→ lp_main_estimate` 已真证。
5. **LP 117 ≠ LP 终端**：前者是 `lp_ineqs` 的非线性界（原版 `prep.hl` 区间/Taylor，
   6,800,018 叶），后者是 43,078 条 Farkas 终端记录（42,889 bound + 189 infeasible）。
   **LP ∩ Kc = 28/28**：Kc 的 q3/q4 桥同时喂 LP 行。
6. **Lean 侧 checker 层不缺**：`nliCheck_sound` / `pCheckXT_validA` / `nliValidA` /
   `MTree` / `Cover6` / `farkasCheck_sound` / `checkDualCMTF_sound` 全落库。
   缺的是 **1 个 cross-family 发射器（PrepCoverEmitter，解锁 262/324）+ 6 个真语义桥
   + 数据载荷**。
7. **优先级**：P0 = PrepCoverEmitter / OxXSpaceBridge / Gamma4ValueDag / LpCoverBridge /
   LpBoundCertData；P1 = T11BranchEmitter / KcQuadIneqBridge / WkguesbCover /
   LpIneqPrepCert / T11MainOnly+StmtBridge / QitnpeaBoxBank；P2 = 其余 10 项。

## 本车道**修正/新增**的记账要点（供编排者对表）

1. T11 直挂 41 → **40 open**（`nliT11_5550839403` 已闭）；rest 42 → **35 open**
   （RQWUDDU / FHBVYXZa / QITNPEA1_1_2 已闭）；Tsk 4 → **3 open**（IYOUOBFsharpv2 已闭）。
2. `mainNonlinearTerminalV11Ids` ∩ `lpIneqsIds` = **9 条**（含 4 条 `ineq.hl` 主估计），
   与 pq:3330 的「仅 9 条在 lpIneqTable」逐名相等。
3. `kcblrqcIneqDefIds` **28/28 全在** `lpIneqsIds` 内；Kc 的 9 条 CHAIN LP 原子缺口
   全部落在 LP117 账内，**不重复计数**（`5735387903` 已计入 117；`5490182221` 已闭）。
4. `GLFVCVK4` 5 条 = 一个 `gamma_qx` 论证的 `Split[...]` case 生成（tag 原文：
   `Split[0;1;2;3;4;5]` / `[0;3]` / `[0;1;3]` / `[0]` / `[0;1]`），
   且 `GLFVCVK4 + GLFVCVK4a` 是 `gamma_qx_hypl`（`merge_ineq.hl:5022-5025`）。
   **本轮把该族从「整族零考古」降级为「case 树 + root 对齐」**。
5. `nliLp_8293089898`（2,806,519 叶，单条占 LP117 41.3%）与 Kc `case50_ineq` 是
   **同一数学事实的两个证明对象**（机证 vs 手写结构证明），不可互换。
6. `5202826650 a` **不在** `lpIneqsIds`（`deprecated_quads` 剔除），修正早期笔记。

## UNRESOLVED（4 条，逐条定性）

1. **WKGUESB 叶数两个值**：本车道 636,934 vs 快照 636,861（Δ=73）。两次 urban run 差，
   不平均、不选边；parity 卡须钉死一轮。
2. **T11-755 总叶**：本车道 12,447,113 vs `t11-debt-map-w1` 12,290,919（+1.3%）。同上。
3. **`GLFVCVK4` 的 `Split[...]` index → Lean 盒切分映射**未建（窄口径：HOL split 语义
   在 `break_case_log`/`split_map` 侧，本车道未逐 index 解码）。
4. **`hLP` 的 HOL per-record 成本**：原版 README 只给「全部 LP 验证约 15 h」，
   拒绝按 15h/43,078 平摊。

## 复跑

```
cd /tmp/nli-hol-arch-gaps-w1
python3 -I scripts/parse_hol.py       ~/repos/kepler-conjecture-lean4
python3 -I scripts/azure_agg.py       ~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/data/azure_stmt_pass.tsv.gz out/azure_by_prep.json
python3 -I scripts/map_main109.py     ~/repos/kepler-conjecture-lean4
python3 -I scripts/build_debt_arch.py ~/repos/kepler-conjecture-lean4
python3 -I scripts/build_gaps.py
```

## 落库建议（编排者）

- 主文档建议落 `docs/nli-hol-arch-gaps-2026-12-04.md`（一次性快照文档，非账本层，
  数字全部引用 pq/本车道快照，不新增账本层出处）。
- `out/*.tsv` 建议随快照保留，不迁入 `docs/`（避免与 `nli-debt-atlas.tsv` 双源）。
- 若采纳 §3 优先级，只需把 M-01/M-02/M-03 写进 pq §1 排队即可；本文件不提出任何
  Lean 改动、不改任何陈述/定义。
