# DELIVERY — lane `t11-fastwin-fleet-w1` (2026-12-01)

**任务**：T11 B-farm 快赢片 28 条最便宜直发条目逐条全链（发射 → 4.32 叶 kernel 验证 →
装配 → 接线），目标 SORRIED 472→444。用户 2026-12-01 明批「发」；certtm 全程 hold
（纯区间/jet kit）；`native_decide`/`sorry`/新 axiom 全程零新增。

## 0. 一句话

**4 条完整闭合 + pilot 1 条补接线 = 5 条 `nliT11_*` sorry 真证接线**，wired
`Nli.lean` 4.32 岛编译 rc=0，5 条 `#print axioms` 全标准三（零 `sorryAx`）；
`patch.diff`（265 文件：262 新 + 3 改；`@@` 头、双侧 `a/… b/…`、clean-tree
apply PASS、apply 后与车道源逐字节一致）apply-check 全绿。主仓 tracked 零改动。

## 1. 已闭合条目（逐条证据）

| 条目 | 族 | 叶数 | 叶墙钟合计 | 峰值 RSS | HOL 对比 | 装配定理（亲验输出在 `logs/`） |
|---|---|---:|---:|---:|---:|---|
| 4821120729 | euler_y（poly，1 叶@根盒） | 1 | 7 s | 5.83 GiB | 2.1× | `RT4821120729.mainEstimate_4821120729_proved` std-3（`logs/4821120729/Probe.out`） |
| 5557288534 | dih1（narrow tag-10） | 42 | 429 s | 6.24 GiB | 52.3× | `RT5557288534.mainEstimate_5557288534_proved` std-3（`logs/5557288534/Probe.out`，Leaf0/41 抽样 [propext]） |
| 4887115291 | dih1（**wide tag-11+10 双 pattern**） | 75 | 964 s | 6.35 GiB | 80.9× | `RT4887115291.mainEstimate_4887115291_proved` std-3（`logs/4887115291/RT.out`） |
| 1348932091 | dih1（wide） | 124 | 1,356 s | 6.28 GiB | 43.7× | `RT1348932091.mainEstimate_1348932091_proved` std-3（`logs/1348932091/RT.out`） |

全部叶逐叶 kernel `decide +kernel` rc=0、`leafCheck` [propext]（每叶 `#print axioms`
in-file）；装配链 `#print axioms` 标准三由编排者按条目抽样亲验（本 DELIVERY 的
Probe 日志 + 各 `RT.out`）。

## 2. 接线（wiring）

`Nli.lean` 445→**439** `:= sorry`（−6 = 本线 4 条 + **pilot 7881254908 补接线**
`t11-bfarm-pilot-w1` 的 `wiring_nli.diff` 在 `998df1ec` 去重后一直未落，本次一并
接线）。wired 文件在 **当时 HEAD `dd5ef679`** 上做（G5 的 `nliLp_5490182221` hunk
已在，直接其后追加 5 条 import + 5 处 `:= sorry` → 装配定理引用；陈述行逐字冻结）。
岛编译 `logs/Nli_wired3.out` **rc=0**（仅 2 条预存 warning：push_neg deprecation +
剩余 sorry 的 declaration-uses-sorry）；`logs/ProbeWired.out`：
`nliT11_4821120729 / nliT11_5557288534 / nliT11_4887115291 / nliT11_1348932091 /
nliT11_7881254908` **全部 `[propext, Classical.choice, Quot.sound]`，0 `sorryAx`**。
SORRIED 锥口径：471（G5 后）→ **466**。

## 3. 基础设施（patch 内 2 个既有文件改动，纯延展、零陈述变化）

* `T11Pilot/Common.lean`：`preC` 增 **tag-11**（wide atan，`68643172` 落库后的
  checker 面）+ tag-7 **a=2 → sol0**；`sol0V=[551285596e-9, 551285600e-9]`
  （复用 `Gamma4Val.g4v_sol0_bounds`）；`sol0Mem`/`hstepOf`/`leaf_pos_of` std-3。
  pilot 7881254908 证书族无 tag-11/a=2 节点 → kernel replay 路径不变。
* `T11Pilot/AlignKit.lean`：`fStepS`/`fStepPS`/`sStepOf_f` 的 tag-7 增 a=2（sol0）。
* 池（lane 侧）：NLI6 链 18 模块自 HEAD 重编（`logs/rebuild_*.out` 全 rc=0），
  替换 `998df1ec`/`68643172` 后的 stale oleans；`AtanN`/`Sound` tag-11 面验证
  （`work/ProbeTag11.lean`）。

## 4. 发射管线（可复用资产）

`work/`：`fleet6.py`（DAG 构建：wide/narrow atan 逐盒选择 + uniform-wide 括号
[atann-wide parity 规则]、命名常数 pi/const1/sol0 与 `Common` 逐字节对齐）；
`entry_defs.py`（28 条目规格：盒/析取/AST/下降界）；`gen_fleet.py`（F<id> 通用
f-chain + 锚桥：dih/d4/deltaX/sqrtx/num1/muY/mulin/abc/qrp/flat2/mud/taud*；
AlignP 多 pattern；SB：rootBox/角点下降/dih·taum 恒等/`disj_ok_*`/`bankP`/
`bank_bridge`；CT/RT/Leaf）；`search_entry.py`（多析取 guarded B&B，体积/重叠/
路径三审计）；`run_entry.py`/`run_compile.sh`/`queue_entries.sh`（幂等 resume）。
**验证**：4821120729/5557288534 全绿 + 4887115291（双 pattern）全绿。

## 5. 未闭合 23 条（如实报数；均为工程量/预算边界，非数学 NO-GO，§7.2 口径）

| 条目 | 状态 | 精确卡点 |
|---|---|---|
| 6789182745（dih, 471 叶） | **已发射+生成，编译被队列窗口截断** | 叶与全部模块已生成（`logs/6789182745/`），续跑 `queue_entries.sh 6789182745` 即可（~2.5 CPU·h） |
| 5550839403（dih, 20 叶） | FAIL | F-桥末段 `ring` 产出 kernel 拒收的 π-atom 幂证明（`logs/5550839403/F.out` 137:8）；单条目 3 轮止损，记 UNRESOLVED（当前表示/当前桥形） |
| 6601228004、1347067436、4680581274_1x、5202826650_a | 未跑 | DAG 全部构建成功（root 盒 guard/neg 符合预期）；anchor 发射器已写未实测 |
| 1008824382、1586903463、5546286427、2565248885、5429238960、5708641738、7903347843、7997589055、2320951108、1948775510（mud/flat ×10） | 未跑 | 同上；5D 盒叶量未知 |
| 1834976363（num1 3-析取） | FAIL（search） | 最宽维劈分 48 层未闭合（num1≈0 超面）；需换劈分启发式 |
| 7439076204（d4∨euler） | FAIL（search） | 800k 节点帽爆（euler 符号域边界）；同上 |
| 6762190381、2468307358、3665919985、9563139965_e、4680581274_2x（taum ×5） | 未编译 | 实测叶量 884–2,329 叶/条 ×37 s ≈ **9–24 CPU·h/条**；F-桥有一个 `unfold deltaX4` 待修（`logs/F3665919985*`） |
| 5744538693（poly） | 未编译 | 实测 3,897 叶 ≈ 13 CPU·h |

**续跑协议**：lane 目录 `/tmp/t11-fastwin-fleet-w1`（池+池内已装 Nli.olean——注意
后续接线车道需重装）；账本 `logs/queue_ledger.tsv`；单条目 =
`python3 -I run_entry.py <id> && bash run_compile.sh <id> <n>`；并行 ≤1 lean +
`orch_guard`。快照 `~/c17_backup/lane_snapshots/t11-fastwin-fleet-w1/`。

## 6. 纪律

主仓 tracked 零改动（`git status` 干净，patch 外）；无 `lake build`/
`auto_gate.sh`/地图仪器；≤1 lean/车道、每次编译前 `orch_guard`；永不设超时；
certtm hold（零接触）；`native_decide`/`sorry`/axiom 零新增；PR-71 patch 头 +
双侧路径 + clean-tree apply 验证（apply 后 379 文件与车道源 diff 逐字节一致）。

## 7. 产物清单（`~/c17_backup/lane_snapshots/t11-fastwin-fleet-w1/`）

`patch.diff`（52,588 行，265 文件）；`DELIVERY.md`；`PROGRESS.md`；`SHA256SUMS`；
`src/`（全部 379 Lean 源，与 patch b 侧一致）；`work/`（发射管线全脚本 +
快照 `work_snapshot/`）；`logs/`（每条目 gen/compile/Probe/RT 日志、叶 .time、
queue_ledger、Nli_wired3/ProbeWired、rebuild_*、fleet 叶 stats）。
