# DELIVERY — `ox-shared-terminal-parity-w1`

> 2026-12-05，编排者派发（CARD 任务；对象 Ox `n1_i30` 语义终端；拟裁决是否发
> Lean 车道 `ox-shared-terminal-w1`）。本车道**零 Lean**：未跑 `lean` / `lake` /
> `build` / `auto_gate.sh` / 地图仪器；只读 `reference/flyspeck/`、主仓 `lean/`、
> `~/c17_backup/lane_snapshots/`。**主仓 tracked 零改动**（`git status` 空）。
> 快照 `~/c17_backup/lane_snapshots/ox-shared-terminal-parity-w1/`（0 symlink，
> `SHA256SUMS` 覆盖全部文件）。主仓 HEAD 撰写时 `97d2634ef`、完成时 `f4535488f`（期间编排者提交其他车道）。

## §0 结论

**CARD-CONDITIONAL**（逐维判定见 `PARITY-CARD.md` §0）：

| 维 | 判定 |
|---|---|
| D1 义务数 | **WITHIN-BAND**（506 pass/505 glue vs 660 pass/659 split = **1.304×**） |
| D2 证书单位 | **STRUCTURAL-DIFF**（SD-2；下界 441 B/叶；每叶 28 区间对两侧逐项相同） |
| D3 源码字节 | **STRUCTURAL-DIFF**（HOL 树是运行期对象；下界 291,041 B；实测 588,037 B = 1.68×下界） |
| D4 产物字节 | **STRUCTURAL-DIFF**（SD-1；最小实测叶 olean 7,536 B；数据 olean 1,610,968 B/449 节点叶） |
| D5 计算成本 | **OVER-BAND（需用户明批）**：HOL 1,913.666 s / 506 叶；3× 线 = 5,741.0 s = 每叶 8.70 s（不含生成）/ 6.83 s（含生成）；最好的实测 449 节点 checker 9.77 s/叶 ⇒ **4.0×**；提案 EST 10–15 s/叶 ⇒ **4.1–5.8×** |
| D6 信任类别 | **PARITY**（我方标准三，landed 装配级无 `deserialization` 公理） |

**裁决建议**：不要按当前 150–300 行范围直接开 `ox-shared-terminal-w1`。先做两件事：
① 钉死 tag-11（`semTraceX`，+100–300 行；或 660 叶 `dAtanOK` 全量验证）；
② 收成 pilot（pilot 叶 + auto 叶）实测每叶墙钟。D5 的 OVER-BAND 只能用户明批；
若批，这是一条把对象从 packed 的 18× 拉到 ~4–5× 的正路；若不批，应先做算术后端
（每叶再 −30%）而不是先写终端。

## §1 对派单简报的三处勘正（必须先看）

1. **HOL 是 506 叶，不是 660**：`reference/flyspeck/azure/results/urban/out/1/5050/2/5099/stdout:308`
   `pass = 506 (pass_raw = 0)`、`:310` `glue = 505 (glue_convex = 0)`。660 是
   我方 kit 重放树的叶数（`ox-hol-split-parity-w1/out/tree_n1_i30_b2.leaves.tsv` 660 行；
   `ox-n1_i30-close-w1/out/nodes.tsv` 1,319 节点）。HOL per-leaf =
   1,913.665986/506 = **3.782 s/叶**，不是 ~2.9。
2. **HOL pp = 6，且每叶自适应 ∈ [1,6]**：`azure/main_verifier.hl:34`
   （`verify_flyspeck_ineq 6`）；`formal_ineqs/informal/informal_verifier.hl:131-160,228-245`
   （`find_p` 逐叶选 pp）。旧 `HOL-SPLIT-PARITY.md` §2.2 的 "pp=8" 应记 ERRATA。
3. **`pCheckTerm_sound` 不接受 tag 11**：
   `QitnpeaTermSound.lean:196` 的 `hvocab = s1TagOK ∨ op=7`；
   `S1Trace.lean:169-170` 的 `s1TagOK = op≤6 ∨ op=10`。
   对象 449 节点实测 **13 个 tag 11**（`PilotPacked1261.lean` 解析，
   `Evidence.md` E7）。`sStepOf/hstepOf`（`Common.lean:274,282`）与
   `S1Ox.s1encl_atanWide`（`S1Ox.lean:330`）、`pRuleXNT_soundS`
   （`PackedFuseTight.lean:352`，三路字表）有 tag-11 的 checker 侧支持，
   但**形状 fold 的语义链**（`semTrace`，`QitnpeaPackedTerm.lean:135-220`）
   走非 X 的 `nliCheckTraceWith`，全树无 `semTraceX`。
   ⇒ "150–300 行"只覆盖终端胶水，不覆盖 tag-11 移植与表达式桥。

## §2 任务四问的直答

1. **对应 HOL 哪类证书单位**：per-leaf `m_cell_pass f domain`（HOL 的
   `m_taylor_interval`：1 值 + 6 一阶 + 21 二阶 = 28 区间对；
   `multivariate_taylor-compiled.hl:3004-3010`，`m_taylor.hl:1123-1140`）。
   HOL 的 `P_result_pass(pp,j,f0)` 只是三字段状态，不是数值证书。
   我方 shared-shape 终端每叶也是 28 通道（`PJet` v/g×6/e×21），**逐项同构**。
2. **每叶义务数**：数学义务 = 1 个 28 区间检查；声明级 = rad2 模板 9 条/叶
   （`FleetR2_067.lean:46-90`）；HOL = 1 条 cell-pass（其内部 28 区间是推理步骤，
   不存声明）。
3. **150–300 行是否相称**：只与 HOL 的**共享规则**规模相称
   （`m_taylor_cell_pass` 17 行 + `eval_m_taylor_bounds0` 77 行 + 构造器 ≈ 100–300 行）；
   与**对象级终端**不相称（还要 tag-11 语义链 +100–300 行、表达式桥 3–5k 生成行、
   shape 数据 ~450–900 行、每叶发射 ~2.4 MB）⇒ 对象级 ≈ 4–7k 行。
4. **parity showstopper**：
   - HOL per-leaf 是 kernel 精确区间计算（6 位十进制浮点 + pp 自适应）；
     我方是 kernel `decide` + 共享 fold。**信任类别同档（D6 PARITY）**，
     我方装配级无 `deserialization` 公理、更严。不是 showstopper。
   - `hfoldPS` **确实每 shape 一次、per-leaf 为 0**（`QitnpeaRad2Align.lean:337`，
     `FleetR2_067.lean:80-86` 直接传假设）；但 **per-leaf 仍有 449 节点
     `Shape` decide 和 checker decide**，且对象有 **≥16–17 个 shape**
     （642 pilot + 18 auto、16 种 auto 签名），不是"一次"。
   - **真 showstopper 是 tag-11 字表（S-1）**：checker 会 pass，
     `pCheckTerm_sound` 无法 lift。必须先解决。
   - **第二 showstopper 是 D5**：最好实测 9.77 s/叶 > 3× 预算 8.70/6.83 s/叶。

## §3 交付文件

| 文件 | 内容 |
|---|---|
| `PARITY-CARD.md` | 六维表 + 每维证据（HOL `file:line` / 我方快照+commit）+ 四问直答 + showstopper + 复测点 + UNRESOLVED + 行动建议 |
| `WHY-GAP.md` | D5 根因分解（28=28；算术宽度/求值模型/固定开销）、D2/D3/D4 下界、S-1/S-3、消除计划 P1–P5、最小可判定实验 |
| `Evidence.md` | E1–E11：全部命令 + 输出片段（case 日志、源码 `wc`、tag 直方图、olean、`/usr/bin/time -l`、3× 算术） |
| `SHA256SUMS` | 本目录全部文件（0 symlink） |

## §4 关键数字（一行一个）

- HOL：506 pass / 505 glue；1,913.665986 s；3.782 s/叶；pp=6（逐叶 1–6）。
- 我方：660 pass / 659 split；exact 264.25 s/叶（12.33 GB）；packed 52.15 s/叶（8.98 GB）；
  checker-only `pCheckFuseTPS` 9.77 s/叶（marginal）；`pCheckFuseP` 13.53 s/叶。
- 3× 线：5,741.0 s；每叶 8.70 s（不含生成）/ 6.83 s（含 1,236 core·s 生成）。
- 提案 EST：10–15 s/叶 ⇒ 660×10–15 s + 0.34 h = **4.1–5.8× HOL**。
- rad2 92 节点类比：packed 3.6 s / exact 10.7 s；fleet 3.39 s/叶。
- 岛：叶 decide 10.38–10.43 s / 2.38 GB；两叶 batch 终端 2.60 s/叶。
- DAG tag 直方图：`{0:19,1:6,2:124,3:136,4:122,5:18,6:9,7:2,11:13}`（449 节点）。

## §5 UNRESOLVED

U1 HOL formal-only 耗时（stdout 只有 total_time）；U2 HOL 峰值 RSS；
U3 660 叶 `dAtanOK`（tag-10 路线）；U4 共享 shape 下 660 叶 olean 总和；
U5 `sRoot.f = FnI30` 桥的真实行数/墙钟；U6 auto 叶真实 DAG/tag；
U7 生成 core·s 的精确值（206 s wall @6 workers 的 user+sys 未单列）。
详见 `PARITY-CARD.md` §5。

## §6 纪律

- 零 Lean / 零构建 / 零地图仪器；未改主仓 tracked。收线时 `git status --porcelain`
  为空（工作期间编排者提交了车道前既有的 `docs/priority-queue.md` 改动；本车道
  未触碰任何 tracked 文件）。
- 只写本快照目录；0 symlink；`SHA256SUMS` 覆盖全部文件。
- 所有 HOL 数字带 `reference/flyspeck/...:行号`；所有我方数字带快照路径 + commit
  + 命令/日志；EST 与实测分开标注。
- 未动 certtm / TM3 / Mono\* / D / 585 / `Nli.lean`。
