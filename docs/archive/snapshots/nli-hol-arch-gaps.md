# HOL-ARCH-GAPS — 剩余 NLI 债的逐族 HOL 证明方法考古 × Lean 模块缺口 × 优先级

> **SNAPSHOT**（2026-12-04 落 `docs/`；车道 `nli-hol-arch-gaps-w1`，生成时 HEAD
> `8fe3332f`，编排者接入 `1ad3d27b0`）。**时点调研，不是实时账本**——实时计数仍只在
> [`priority-queue.md`](priority-queue.md)。机读 TSV（`debt_arch` 367 /
> `lean_gaps` 36 / `module_priority` 21 / `main109_hol` 109）与复跑脚本在快照
> `~/c17_backup/lane_snapshots/nli-hol-arch-gaps-w1/`（`out/`、`scripts/`）。

> 零 Lean 研究车道 `nli-hol-arch-gaps-w1`（2026-12-04，编排者按用户指令派发）。
> **零 `lean` / 零 `lake` / 零 `auto_gate.sh` / 零地图仪器**；只读 `reference/` 与主仓源码；
> 主仓 tracked **零改动**（本车道未 `git add`/`commit`，也未写任何 tracked 路径）。
> Python `-I` + `nice -n 19`，单进程串行。
>
> - 生成时主仓 HEAD = **`8fe3332f859a18ebd7d05083c0cdb5e1aae03020`**（2026-12-04；
>   开工 `a61385513`，收尾 `1ad3d27b0`；后两次前进都是 `Docs:` 提交，未触碰
>   `reference/`、`lean/`、`docs/nli-debt-atlas.tsv`、`docs/priority-queue.md` 的实质内容，
>   所有解析在 `8fe3332f` 的文件状态下重跑过一遍）。
> - 工作目录 `/tmp/nli-hol-arch-gaps-w1/`；快照
>   `~/c17_backup/lane_snapshots/nli-hol-arch-gaps-w1/`（0 symlink）。
> - 机读产物：`out/debt_arch.tsv`（367 行）、`out/lean_gaps.tsv`（36 行）、
>   `out/module_priority.tsv`（21 行）、`out/main109_hol.tsv`（109 行）、
>   `out/azure_by_prep.json`（812 prep id 的 azure 逐语句聚合成）、
>   `out/hol_parsed.json`（三类 .hl 的 idv/box/tags/disj 解析 + 462 棵 split 树）。
> - 所有数字带出处；取不到写 `UNRESOLVED`，**不估、不猜、不拿邻近对象凑**。
>   `[EST]` 一律指「按已落库同构模块实测行数校准的工程量」，不是 HOL 事实。

---

## §0 口径与对账（先对账，再考古）

### 0.1 债务口径（以 pq 文件头为准，本文件不存实时数）

`docs/priority-queue.md:52-64`（生成时读到的状态）：**验收锥 SORRIED = 367**（2026-12-03
`qitnpea-rad2-terminal-close-w1` 后）= Assembly 367 + Text 0；文件直挂口径 364
（`Nli.lean` 339 + `NliKcblrqcSplit.lean` 25）；`367 = 364 + 3`。
构成（同处）：35 `nliRest*` + 3 `nliTsk*` + 4 直挂 + **324 未闭子债**（107 Ox + 117 LP +
75 T11 + 25 Kc）+ 1 hLP。

本文件用**验收锥 367 分解**（`out/debt_arch.tsv` 逐行）：

| group | 行数 | 含义 | 记账位置 |
|---|---:|---|---|
| `rest35` | 35 | `nliRest*` 顶层 bank | pq 头「35 rest」 |
| `Tsk3` | 3 | `nliTsk*` 顶层 bank | pq 头「3 Tsk」 |
| `direct4` | 4 | `nliOx3q1h` / `nliMainNonlinearTerminalV11` / `nliLpIneqs` / `nliKcblrqcIneqDef`（合取 dispatch，无自有叶） | pq 头「4 直挂」 |
| `Ox107` | 107 | `nliOx3q1h` 的 γ4 子债 | pq 头「107 Ox」 |
| `LP117` | 117 | `nliLp_*`（= `CertifiedIneqHolds "<id>"`） | pq 头「117 LP」 |
| `T11-755` | 35 | `nliT11_7550003505_*` 模板族 | pq 头「75 T11」的一部分 |
| `T11-direct` | 40 | `nliT11_*` 直挂（**历史 41，现有 40 open**） | 同上 |
| `Kc25` | 25 | `nliKcblrqc*` | pq 头「25 Kc」 |
| `hLP` | 1 | `lpArchiveCertificatesDebt` | pq 头「1 hLP」 |
| **合计** | **367** | | |

**不可互换的另一种分解**（pq:61 明示，本文件不混用）：机读台账 364 = 35 rest + 3 Tsk +
**2 条真实 `*Ids` 桩**（`nliLpIneqsIds` / `nliKcblrqcIneqDefIds`）+ 324 子债；
`364 + 3 = 367`，其中 4 直挂与 hLP **不是** `:= sorry` 桩。

### 0.2 与任务书口径的三处差异（机器证据优先，全部已复核）

1. **T11 直挂 41 → 40 open**：`nliT11_5550839403` 已真证落库（pq:52 记
   `t11-mainonly-emitter-w1`，SORRIED 369→368 时点）。历史 41 条集合仍完整保留在
   `~/c17_backup/lane_snapshots/t11-debt-map-w1/T11_DEBT_MAP.md:92-113`；
   本文件 §1.3 按 40 open 列（缺 5550839403 一行，其余逐字不动）。
2. **rest「42 集中的 ~30 条」→ 35 open**：`atan2_42.tsv` 的 42 行 = 38 rest + 4 Tsk；
   其中 `nliRestRQWUDDU`（`d579b5ea`）、`nliRestFHBVYXZa`（`52002892`，alias-only）、
   `nliRestQITNPEA1_1_2`（`c9b00f80c`）三条已闭 → 35 open rest。
   **35 条全部在 42 集内**（`atan2_42 ∪ atlas` 差集为空，实测）。
3. **Tsk 4 → 3 open**：`nliTskIYOUOBFsharpv2` 已真证（`iyouobf-hl23-assembly-w1`）。

### 0.3 数据源与「叶」的单位（三个单位不可互换）

| 量 | 出处 | 含义 |
|---|---|---|
| `hol_stmts` | `azure/ineqs.txt` / prep 树切分语句数；本文件用 `azure_stmt_pass.tsv.gz` 逐语句计数 | **prep 语句箱数**（外层盒） |
| `hol_pass_leaves` | 同 gz 的 `pass` 列，**按 (prep id, 语句序) 去重取 max** 后求和（`out/azure_by_prep.json`） | **Taylor 证书 pass 叶**（内层） |
| `prep_split_leaves/nodes` | `break_case_log.hl` 的 `add_case` 树，`Iarg_leaf` / 节点计数 | **初始 split 树**（不是全部语句；验证期还会递归切） |

三者差异实例（`WKGUESB`）：split 树 70 叶 / 303 节点，azure **234 语句**，
pass **636,934 叶**。把 prep 叶当 pass 叶会把成本低估 ~9,000×。

`docs/nli-original-proof-retriage-2026-12-01.tsv` 的 `original_proof_method` 仍是方法基线
（454 行全 HIGH）；本文件只补它没落到「逐债证明构造」的部分。

---

## §1 补细考古（逐族/逐债）

### 1.1 `nliTskWKGUESBsym`（最大单债）

| 项 | 值 | 出处 |
|---|---|---|
| HOL 陈述 | `TSKAJXY-WKGUESB sym` | `nonlinear/ineq.hl:281-300` |
| 盒（y） | `y1,y4 ∈ [2hplus, √8]`；`y2 ∈ [2.01, 2hminus]`；`y3,y5,y6 ∈ [2, 2hminus]` | 同处 |
| 结论 | `γ4 > 0 ∨ y2<y3 ∨ y2<y5 ∨ y2<y6 ∨ y1<y4`（**5 析取**：1 γ4 + 4 coord-cmp） | 同处 |
| tags | `Marchal;Flypaper[OXLZLEZ;TSKAJXY];Tex;Branching;Cfsqp;Xconvert` | `ineq.hl:299` |
| 历史注 | 「y1,y4 长、其余某边 ≥2.01；by symmetry wlog y2；by tetrahedral symmetry y1>y4」 | `ineq.hl:294-298` |
| HOL prep 对象 | `prep-TSKAJXY-WKGUESB sym` | `nonlinear/prep.hl:35321-35366` |
| prep 陈述 | x 空间：`[2·1.3254]²..8`、`2.01²..(2hminus)²`、`4..(2hminus)²`…；结论 = 同一 γ4 多形式 + 4 条 `sqrt_x2 - sqrt_x3 < 0` 等 | 同处 |
| split 树 | `add_case ("prep-TSKAJXY-WKGUESB sym", …)` | `break_case_log.hl:22672`；**70 叶 / 303 节点**（本车道解析） |
| azure 语句 / pass 叶 | **234 / 636,934** | `azure_stmt_pass.tsv.gz` 去重聚合；`ox-debt-map-w1/work/atan2_42.tsv:43` 记 636,861（差 73 = 两次 run 取值差，`UNRESOLVED`） |
| DAG | 648 节点，`atn2:14`，`t0:5,t1:6,t2:240,t3:180,t4:170,t5:10,t6:15,t7pi:1,t7arb:2` | `taylor-cert-unit-audit-w1/MATAN_TAG_CENSUS.tsv:43` |
| 消费 | `merge_ineq.hl:1371-1374` 的 `tsks`；`packing/TSKAJXY3.hl:2240-2247` 的 `tsk_required_ineq` → `TSKAJXY`（`gammaX ≥ 0`） | 同处 |
| 原版方法 | `INTERVAL_BRANCH`（retriage 行；HIGH） | retriage TSV |

**判读**：4 条 coord-cmp 在 HOL **只是剪枝**（落在 `y_i<y_j` 区域的箱直接过），不是 wlog
步骤；wlog/ordered-cone 是 `merge_ineq.hl` 的 `REAL_WLOG_SIMPLEX` 族，属**下游消费**
`TSKAJXY` 时的全局归约（与 `ox-ribcyxu-9disj-scout-w1/ARCHAEOLOGY.md:9-25` 对 RIBCYXU 的
判读同构，可逐字复用）。⇒ Lean 侧闭 bank **只需要** 点级 case split + 覆盖；
ordered-cone 不是闭 bank 的必需件。
**成本**：636,934 pass 叶 = 本组 42 债全部 pass 叶（682,462）的 93.3%；
按 2.43 s/叶 投影 ≈ 430 CPU·h（`ox-debt-map-w1` 同法），是**单债天花板**。

### 1.2 `nliTskIYOUOBFsym`

| 项 | 值 | 出处 |
|---|---|---|
| HOL 陈述 | `TSKAJXY-IYOUOBF sym` | `nonlinear/ineq.hl:223-238` |
| 盒（y） | `y1 ∈ [2hplus, √8]`；`y2 ∈ [2.001, 2hminus]`；`y3..y6 ∈ [2, 2hminus]` | 同处 |
| 结论 | `γ4 ≥ 0 ∨ y2<y3 ∨ y2<y5 ∨ y2<y6`（**3 排序支** + γ4） | 同处 |
| tags | `…Branching`（**无 Sharp**；`sharp v2` 才是 Sharp） | `ineq.hl:237` |
| 历史 | 「Replaced May 24, 2011 with the symmetrized version to improve execution time」；旧 `TSKAJXY-IYOUOBF`（`ineq.hl:204-219`）为 `skip`+`Deprecated` | `ineq.hl:198-220` |
| prep | `prep-TSKAJXY-IYOUOBF sym`，`prep.hl:35407-35445`（x 空间，4 析取） | 同处 |
| split 树 | `break_case_log.hl:10374`；**24 叶 / 103 节点** | 本车道解析 |
| azure / pass 叶 | **80 / 24,468** | gz 聚合；与 `atan2_42.tsv:41` 逐位相等 |
| DAG | 646 节点，14 atn2，`or:3`，`coord-cmp branch (G7)` | `MATAN_TAG_CENSUS.tsv:41` |
| 兄弟件 | `sharp v2`（`ineq.hl:242-258`，Sharp，盒把 y2,y3,y5,y6 上界改 2.001）**已真证**；其 sharp 支走 `sharp_theorems.hl:205` 精确 `prove`，**azure 1 语句 0 pass 叶**（gz 实测） | 同处 |

**判读**：IYOUOBF sym 与 sharp v2 **不是**同一对象（盒不同：后者 y2..y3,y5,y6 全 ≤2.001，
y4 ≤ 2hminus；前者 y2 下界 2.001 其余 ≤2hminus）。sharp v2 的闭合**不**给 sym 任何免费
蕴含；`Gamma4SharpRoute` 的 sharp 路线不能平移到 sym。

### 1.3 T11 直挂 40 条（`main_estimate_ineq.hl` / `ineq.hl` 各 id）

**与 755 模板的区别（三条硬差别，均经机器复核）**：

1. **对象不同**：35 条 755 不是 `ineq.hl` 的显式记录，而是
   `main_estimate_ineq.hl:893-947` 的 `mk_ineq_hex i234 i126 i135` 用
   `template_hex`（`:882-903`）在 `for i1≤i2≤i3`（`:938-943`）循环里生成 → **35 个组合**，
   共用同一盒 `[2,2.52]³×[3.01,3.915]³`。40 条直挂每条有**自己的盒/结论**。
2. **覆盖关系**：`t11-debt-map-w1/T11_DEBT_MAP.md:131` 实测 **0/40 被任何 triple 覆盖**；
   唯一盒逐字相同的是 `7439076204`，但其结论 `deltaX4<0 ∨ eulerA>0` 与原 triple 的
   `eulerA<0` 反向，故不蕴含。1,190 个有序对里 78 对过 c/s 槽包含、**0 对**过 main 的
   d-sum 点序（最近反例 gap=0.551286）。
3. **prep/cover 齐备性**：**40/40 在 `prep.hl` 有 prep 条目**（本车道 109 全集映射：
   `69 main_estimate_ineq.hl + 5 ineq.hl + 35 generated = 109`）；**27/40 有显式 split 树**，
   13 条单语句（`single`）。⇒ 直挂并不比 755 更"手写"：HOL 同样是 prep B&B。

| debt | HOL 陈述 | prep.hl | split 叶 | 语句 | pass 叶 | 析取 |
|---|---:|---:|---:|---:|---:|---:|
| `1008824382` | mei:702 | 2092 | single | 1 | 132 | 3 |
| `1347067436` | mei:352 | 2437 | 5 | 20 | 3,939 | 5 |
| `1586903463` | mei:644 | 2155 | single | 1 | 256 | 5 |
| `1948775510` | mei:618 | 2187 | 1 | 4 | 2,437 | 4 |
| `2314572187` | mei:330 | 2457 | 5 | 15 | 27,822 | 2 |
| `2320951108` | mei:513 | 2288 | 1 | 2 | 1,074 | 1 |
| `2445657182` | mei:1932 | 33 | 1 | 3 | 8,103 | 1 |
| `2468307358` | mei:1531 | 268 | single | 1 | 839 | 1 |
| `2565248885` | mei:563 | 2238 | single | 1 | 359 | 2 |
| `3603097872` | mei:1739 | 243 | 3 | 12 | 31,741 | 2 |
| `3665919985` | mei:419 | 2382 | 1 | 2 | 2,223 | 1 |
| `4010906068` | mei:1825 | 150 | 5 | 14 | 13,114 | 1 |
| `4680581274_1x` | mei:1304 | 421 | single | 1 | 1,239 | 2 |
| `4680581274_2x` | mei:1320 | 397 | single | 1 | 328 | 1 |
| `4680581274_cayleyR` | mei:1456 | 320 | 167 | 491 | 8,408 | 3 |
| `4680581274_cayleytr` | mei:1423 | 344 | single | 1 | 4 | 3 |
| `5026777310a` | mei:1784 | 193 | 1 | 3 | 3,980 | 2 |
| `5202826650_a` | mei:1032 | 611 | 1 | 4 | 1,335 | 2 |
| `5405130650` | mei:1761 | 217 | 2 | 6 | 8,644 | 2 |
| `5429238960` | mei:539 | 2263 | single | 1 | 485 | 2 |
| `5541487347` | mei:1861 | 110 | 4 | 10 | 16,694 | 1 |
| `5546286427` | mei:461 | 2335 | single | 1 | 347 | 2 |
| `5691615370` | **ineq.hl:2524** | 5226 | 54 | 213 | **620,885** | — |
| `5708641738` | mei:589 | 2214 | single | 1 | 645 | 2 |
| `6601228004` | mei:397 | 2402 | 2 | 10 | 2,856 | 3 |
| `6762190381` | mei:969 | 689 | single | 1 | 339 | 2 |
| `6833979866` | mei:1843 | 130 | 5 | 14 | 22,481 | 1 |
| `6877738680` | mei:795 | 2038 | 46 | 143 | 28,021 | 5 |
| `7175074394` | mei:237 | 2535 | 6 | 32 | 128,457 | 2 |
| `7439076204` | mei:755 | 2058 | 7 | 26 | 33,180 | 2 |
| `7796879304` | mei:308 | 2480 | 29 | 78 | 42,108 | 3 |
| `7823243247` | mei:841 | 2003 | 15 | 33 | 67,626 | 2 |
| `7903347843` | mei:436 | 2359 | single | 1 | 749 | 1 |
| `7997589055` | mei:487 | 2311 | 1 | 3 | 873 | 1 |
| `8875146520` | mei:673 | 2123 | 2 | 10 | 5,214 | 4 |
| `9096461391` | mei:1914 | 55 | 1 | 2 | 3,344 | 1 |
| `9563139965_d` | **ineq.hl:2638** | 5178 | 7 | 21 | 23,757 | — |
| `9563139965_e` | **ineq.hl:2658** | 5145 | single | 1 | 923 | — |
| `9563139965_f` | **ineq.hl:2677** | 5113 | 1 | 2 | 7,258 | — |
| `9692636487` | mei:818 | 2020 | 30 | 107 | 34,845 | 3 |
| **合计** | | | | **1,293** | **1,157,064** | |

**单债天花板**：`5691615370`（620,885 叶，54 语句树，213 语句）= 直挂总量的 53.7%；
它同时是 LP id（`lpIneqsIds` 含 `5691615370`，见 §1.6），**闭一条同时喂 T11 与 LP**。

**4 条 open 的主估计「仅 ineq.hl」**（`5691615370` + `9563139965 d/e/f`；第 5 条
`4717061266`（ineq.hl:1699）已闭）：这四条不在 `main_estimate_ineq.hl`，而在
`ineq.hl:2524/2638/2658/2677`，靠 `Main_estimate` tag 进 109 清单
（`mk_all_ineq.hl:149-160` 的 tag 过滤）。⇒ 按文件找"109 条"会漏 5 条，必须按 tag 找。

### 1.4 其余 rest 35 条（逐债）

`prep.hl` 列 = 该债 prep 块首行（多数是 `prep-<id> split(k/n)` 子块，
本车道把同 id 的全部 split 子块按前缀聚合后取首行；`out/debt_arch.tsv` 记 `prep_blocks`）。

| debt | HOL id | ineq.hl | prep.hl | 语句 | pass 叶 | atn2 | Lean 构造 |
|---|---|---|---:|---:|---:|---:|---|
| `BIXPCGW7274157868a` | BIXPCGW 7274157868 a | 777 | 21464 | 9 | 8,013 | 14 | partial |
| `BIXPCGW9455898160` | BIXPCGW 9455898160 | 986 | 19612 | 134 | 40,578 | 14 | partial |
| `FHBVYXZb` | FHBVYXZ b | 943 | 19702 | 544 | 93,351 | 23 | partial |
| `FHBVYXZv2a` | FHBVYXZv2 a | 889 | 19868 | 133 | 41,304 | 14 | partial |
| `GLFVCVK4` | GLFVCVK4 2477216213 | 560 | 22536 | 724 | 297,446 | 14 | **retriage-only** |
| `GLFVCVK4a8328676778` | GLFVCVK4a 8328676778 | 587 | 22347 | 79 | 27,924 | 14 | **retriage-only** |
| `GLFVCVK4y4crit` | GLFVCVK4 2477216213 y4crit | 624 | 21921 | 9 | 2,815 | 14 | **retriage-only** |
| `GLFVCVK4y4subcrit` | GLFVCVK4 2477216213 y4subcrit | 676 | 21624 | 46 | 17,281 | 14 | **retriage-only** |
| `GLFVCVK4y4supercrit` | GLFVCVK4 2477216213 y4supercrit | 650 | 21820 | 67 | 49,521 | 14 | **retriage-only** |
| `IXPOTPA` | IXPOTPA | 1266 | 18510 | 61 | 131,816 | 9 | partial |
| `PEMKWU` | PEMKWKU | 1170 | 18756 | 23 | 29,563 | 5 | partial |
| `QITNPEA1_1_0` | QITNPEA1 1 0 9063653052 A | 845 | 21188 | 31 | 10,289 | 14 | partial |
| `QITNPEA1_1_1` | QITNPEA1 1 1 9063653052 A | 845 | 20767 | 9 | 2,825 | 14 | partial |
| `QITNPEA1_2_0` | QITNPEA1 2 0 9063653052 A | 845 | 20458 | 20 | 6,624 | 14 | partial |
| `QITNPEA2134082733` | QITNPEA 2134082733 | 865 | 19950 | 199 | 87,377 | 14 | partial |
| `QITNPEA3848804089` | QITNPEA 3848804089 | 1060 | 19300 | 169 | 47,699 | 14 | partial |
| `QITNPEA5400790175a` | QITNPEA  5400790175 a | 1104 | 19103 | 165 | 89,717 | 14 | partial |
| `QITNPEA5400790175b` | QITNPEA  5400790175 b | 1122 | 18894 | 725 | 151,359 | 23 | partial |
| `QITNPEA5653753305` | QITNPEA 5653753305 | 1005 | 19534 | 136 | 40,588 | 14 | partial |
| `QITNPEA5814748276` | QITNPEA 5814748276 | 1042 | 19378 | 134 | 40,178 | 14 | partial |
| `QITNPEA6206775865` | QITNPEA 6206775865 | 1024 | 19456 | 137 | 40,469 | 14 | partial |
| `QITNPEA9939613598` | QITNPEA 9939613598 | 799 | 21370 | 201 | 120,029 | 14 | partial |
| `QITNPEAv24003532128` | QITNPEAv2 4003532128 | 1194 | 18679 | 48 | 81,624 | 9 | partial |
| `TEWNSCJ` | TEWNSCJ | 1147 | 18823 | 71 | 116,314 | 9 | partial |
| `TXQTPVC` | TXQTPVC | 1242 | 18584 | 40 | 42,691 | 9 | partial |
| `ZTGIJCF4_0_0_0_0` | ZTGIJCF4 0 0 0 0 1821661595 | 487 | 35039 | 139 | 40,959 | 14 | partial |
| `ZTGIJCF4_0_0_0_1` | ZTGIJCF4 0 0 0 1 1821661595 | 487 | 34857 | 43 | 16,419 | 14 | partial |
| `ZTGIJCF4_0_0_1_0` | ZTGIJCF4 0 0 1 0 1821661595 | 487 | 34673 | 46 | 16,464 | 14 | partial |
| `ZTGIJCF4_0_0_1_1` | ZTGIJCF4 0 0 1 1 1821661595 | 487 | 34272 | 11 | 4,427 | 14 | partial |
| `ZTGIJCF4_0_1_0_0` | ZTGIJCF4 0 1 0 0 1821661595 | 487 | 34079 | 75 | 48,239 | 14 | partial |
| `ZTGIJCF4_0_1_0_1` | ZTGIJCF4 0 1 0 1 1821661595 | 487 | 33674 | 15 | 6,409 | 14 | partial |
| `ZTGIJCF4_0_1_1_0` | ZTGIJCF4 0 1 1 0 1821661595 | 487 | 33266 | 15 | 6,385 | 14 | partial |
| `ZTGIJCF4_1_0_0_0` | ZTGIJCF4 1 0 0 0 1821661595 | 487 | 32198 | 47 | 16,279 | 14 | partial |
| `ZTGIJCF4_1_0_0_1` | ZTGIJCF4 1 0 0 1 1821661595 | 487 | 31781 | 34 | 16,373 | 14 | partial |
| `ZTGIJCF4_1_1_0_0` | ZTGIJCF4 1 1 0 0 1821661595 | 487 | 30078 | 15 | 6,438 | 14 | partial |
| **合计** | | | | **4,354** | **1,795,787** | | |

**「只有 retriage 标签、没有逐债证明构造」的 5 条**：`GLFVCVK4`（2477216213）、
`GLFVCVK4a 8328676778`、`GLFVCVK4 y4crit`、`y4subcrit`、`y4supercrit`
（合计 **406,806 pass 叶**，724+79+9+46+67 = 925 语句）。在 `lean/Kepler/Nli`、
`Text/TaylorCert`、`Text/TaylorSecond` 全树 `rg -il GLFVCVK4|2477216213` 只命中
`Assembly/Nli.lean`（债陈述）与 `PackingConcl/PackingAuto25`（PA25 投影），
**无任何 kernel / kit / bank 模块**。**但 HOL 侧结构已补细**（见下）：5 条 = 一个
`gamma_qx` 论证的 `Split[...]` case 生成，带 `Split[0..5]` / `[0;3]` / `[0;1;3]` /
`[0]` / `[0;1]` 五个 split 标签（`ineq.hl:560/587/624/650/676`），且
`GLFVCVK4 + GLFVCVK4a` 是 `gamma_qx_hypl`（`merge_ineq.hl:5022-5025`）。
⇒ 缺口是 **case 树生成 + 5 个盒的 root 对齐**，不是未知数学。

> **ERRATA 2026-12-07（GLF 逐行对账）**：上表/账本的 `GLFVCVK4` 5 条 pass 叶合计
> **406,806 有误**；逐行和 = **395,042**（azure 去重）/394,987（atan2），925 语句精确。
> `Split[...]` 已解码：索引 i↔y_{i+1}、切点 y=2h0=2.52，盒数 2^|Split| =
> 64/4/8/2/4 = **82**，82/82 ⊂ bank 盒、0 gap；详见
> `~/c17_backup/lane_snapshots/t11-glfvcvk4-scout-w1/GLFVCVK4-PLAN.md`。

**其余 30 条的构造深度分档**（证据见 §2.2）：

- **有专用 kit + 部分桥（18）**：FHB 2（`FhbSeamKit6`/`FhbHybridBridge`/`FhbEtaCurve`）、
  QITNPEA 12（`QitnpeaTerm*`/`QitnpeaTable*`）、IXPOTPA 1（`Ixpotpa*` 4 文件）、
  BIXPCGW 2（`NliBanks2` 兄弟 id 先例 + `Gamma23`）、PEMKWU 1（`Gamma23` radicand kit）。
- **整族共享 kit，无 per-debt 桥（12）**：ZTGIJCF4 10（`ZTGJointKit`/`ZTGG4*`/`BernsteinLeaf0011`
  是 4D/6D Bern-Joint 通用件，但没有 `bank_ZTGIJCF4_i_j_k_l` 的 root 对齐）、
  TEWNSCJ 1 + TXQTPVC 1（`Gamma23.Pocket` 只覆盖 TXQTPVC 首析取，PA25 已消费投影）。

### 1.5 `nliMainNonlinearTerminalV11`（terminal 组装）

- **HOL 定义**：`main_nonlinear_terminal_v11` = **所有 `Main_estimate` tag 的 `Ineq` 记录的
  合取**——`mk_all_ineq.hl:149-160`（`get_main_nonlinear_s` 过滤 tag）与
  `terminal.hl:24-44`（同表，`getexact` 取 hd）。⇒ **清单是动态的**：谁被 tag 谁进清单。
- **Lean 骨架**：`lean/Kepler/Assembly/IdLists.lean:368-481`
  `mainNonlinearTerminalV11Ids`（109 条，`rfl` 钉死长度）；`Nli.lean:4847` 是
  109 分支的 `rcases` dispatch，**本体真推导**（无自有 sorry）。
- **109 的 HOL 归属（本车道解析，`out/main109_hol.tsv`）**：
  `69` 在 `main_estimate_ineq.hl`、`5` 在 `ineq.hl`（2524/2638/2658/2677 + 已闭的
  `4717061266` 在 1699）、`35` 由 `mk_ineq_hex` 生成（无显式块）、
  `109/109` 在 `prep.hl` 有 prep 条目、`62/109` 在 `break_case_log.hl` 有显式 split 树。
- **用到哪些子不等式**：109 条自身即「子不等式」；其中 **9 条**同时是 LP 注册表 id
  （`6184614449`,`4821120729`,`8631418063`,`8346775862`,`6762190381`,
  `9563139965 d/e/f`,`5691615370`；与 pq:3330 注「仅 9 条在 lpIneqTable」逐名相等），
  **1 条**同时是 Kc 的 `kcblrqc_ineq_def`（`6184614449`）。
  （`5202826650 a` **不**在 `lpIneqsIds`——它是 `Tablelp` 但被 `deprecated_quads` 剔除，
  本车道实测修正一处早期笔记。）
- **下游**：`TerminalV11 → lp_main_estimate` 是**已落库真证**
  （`Text/LocalConcl/Part02.lean:480-484`，`nonlinear_imp_lp_main_estimate_p16_discharged`；
  Lean 的 `lp_main_estimate` 定义在 `Text/LocalAuto16.lean:505` = `JEJTVGB_concl`）。
  ⇒ **TerminalV11 不缺模块**，它缺的就是它 109 条 leaf 里仍 open 的 75 条 T11。

### 1.6 LP 117 与 hLP：两个不同对象（不许混写）

| 对象 | HOL | Lean | 证明方法 | 状态 |
|---|---|---|---|---|
| **LP 消费的非线性界** | `lp_ineqs` := tag ∈ {`Lp`,`Tablelp`,`Lp_aux`} 或 id=`6170936724` 的 `Ineq` 合取，剔 `deprecated_quads`（`formal_lp/hypermap/ineqs/lp_ineqs.hl:39-51`） | `nliLp_*`（127 条，117 open）+ `LpIneqProps.lean:1471` 注册表 | **`prep.hl` 区间/Taylor**（retriage：`INTERVAL` 202 / `INTERVAL_BRANCH` 224 / 其它 28；**零条是 LP 证书**） | 117 open |
| **LP 终端证书** | `Verify_all.verify_all`（`formal_lp/hypermap/verify_all.hl:1-129`）：43,078 条终端记录逐图验 GLPK/Farkas 证书，结论 `lp_ineqs, lp_main_estimate, iso … ⊢ contravening V ⇒ F` | `lpArchiveCertificatesDebt`（`Assembly.lean:222`） | **列主序弱对偶/Farkas 整数证书**（`lp_ineqs_proofs*.hl` 3,162+1,396 行 + `prove_flyspeck_lp.hl` 1,066 + `lp_certificate.hl` 158） | 1（42,889 bound 叶；189 infeasible 已闭） |

**LP 117 的机器画像**（本车道 `out/debt_arch.tsv` + gz 聚合）：

- **总 pass 叶 6,800,018**（117 条），语句 3,428；HOL CPU ≈ 1,136.5 h。
- 体量集中：`nliLp_8293089898` **2,806,519 叶（41.3%）**、`nliLp_5691615370` 620,885、
  `nliLp_8673686234_b` 484,268、`nliLp_6404645741` 234,767。
- 析取数：`1` 析取 94 条、`2` 析取 20 条、`3` 析取 2 条、`6` 析取 1 条。
- `8293089898` = `ineq.hl:2422`（注释 `test E`），2 析取
  （`x1_delta_x·4 + delta4_squared_x·(-0.833) < 0 ∨ rhazim 组合 < 0`），prep 盒
  `x1..x4,x6 ∈ [4, (2h0)²]`、`x5 ∈ [3.01², 3.9²]`（`prep.hl:5339-5368`）；**同一数学事实的
  另一证明对象**是 Kc 的 `case50_ineq`（`KCBLRQC-compiled.hl:526-575`）——那条是
  **手写 fan/hypermap 结构证明**（`NODE_TYPE_lemma`+`a_tau`+`anglesum`+`azim_fan_eq_dih_y`），
  **不用区间机**。⇒ 「Kc (5,0,0) 行」在 HOL 有一份解析证明 + 一份 2.8M 叶机证，
  两者不可互换（LP 需要后者）。
- **LP ∩ Kc = 28/28**：`kcblrqcIneqDefIds` 的 **28 条全部**在 `lpIneqsIds` 内
  （本车道 `IdLists.lean` 实测）。⇒ Kc 的 `ineq_table` 原子（尤其 `ineq119/120_tauVEF`
  的 q3/q4 供给）**每闭一条同时喂 LP 行**；Kc 16 条 ESSENTIAL 与 LP117 不是两条独立战线。

**LP 终端 `formal_lp/` 机器考古（9,326 行，逐文件）**：

| 文件 | 行数 | 职责 |
|---|---:|---|
| `hypermap/ineqs/lp_ineqs_proofs-compiled.hl` | 3,162 | `lp_cond`/`lp_fan`/逐条 LP 模型行语义 |
| `hypermap/ineqs/lp_main_estimate-compiled.hl` | 2,179 | `lp_main_estimate`（JEJTVGB 形）与终端条件 |
| `hypermap/ineqs/lp_ineqs_proofs2-compiled.hl` | 1,396 | 续 |
| `hypermap/main/prove_flyspeck_lp.hl` | 1,066 | 逐图终端树 → `contravening ⇒ F` |
| `hypermap/ineqs/lp_gen_theory-compiled.hl` | 497 | 通用 LP 理论（弱对偶） |
| `hypermap/ineqs/lp_ineqs.hl` | 320 | `lp_ineqs` 定义 + 假设注入 |
| `hypermap/ineqs/lp_ineqs_quads-compiled.hl` | 270 | `ineq119/120_tauVEF`（Kc q3/q4 供给） |
| `hypermap/main/lp_certificate.hl` | 158 | 证书数据结构/检查器接口 |
| `hypermap/ineqs/lp_ineqs_defs.hl` | 137 | `*_fan` 变量定义（azim/tau/y*） |
| `hypermap/verify_all.hl` | 129 | 批量验证入口（≈15 h 原版） |
| `hypermap/arith_link.hl` | 12 | 算术勾连 |
| **合计** | **9,326** | 另有 `glpk/{build_certificates,feasible,prove_lp}.hl` 1,313 行是证书**生产**侧 |

**per-debt 缺口（LP 终端）**：Lean 侧已有
`Kepler/LP/ColMajor.lean:773 checkDualCMTF` + `:809 checkDualCMTF_sound`（内核 checker，
零 sorry / 零 native_decide）、`Kepler/Text/LP/LPFarkas*`、`LPSchema*`、`W6Align`
（19,715 条 `CertOf`）、`LPRecipeG5Bridge.lean`（1,316 行终端语义）、以及 **189 条
per-record infeasible 模块 `Kepler/LP/T*.lean`（Farkas 证书已落，`decide` 检查）**。
缺的是三件：①42,889 bound 记录的**证书载荷**（`LPLeaf*` 全是 `sorry` 骨架）；
②记录级**钉定**（`LPCert.lean:47-58` 自述 `LpTerminalCertified` 对 id 不敏感）；
③**覆盖桥** `AllLpTerminalCertified → lpArchiveCertificatesDebt`（没有这条定理）。

### 1.7 债的质量分布（pass 叶，全部来自 gz 去重聚合）

| group | 行数 | 语句 | pass 叶 | 占比 | HOL CPU·h |
|---|---:|---:|---:|---:|---:|
| `T11-755` | 35 | 6,320 | 12,447,113 | 52.1% | 2,208.5 |
| `LP117` | 117 | 3,428 | 6,800,018 | 28.5% | 1,136.5 |
| `rest35` | 35 | 4,354 | 1,795,787 | 7.5% | 1,378.7 |
| `T11-direct` | 40 | 1,293 | 1,157,064 | 4.8% | 74.8 |
| `Ox107` | 107 | 4,426 | 995,048 | 4.2% | 1,009.6 |
| `Tsk3` | 3 | 410 | 682,462 | 2.9% | 394.5 |
| `Kc25` | 25 | — | 0（线性代数，非区间） | — | — |
| `direct4` + `hLP` | 5 | 43,078 记录 | `UNRESOLVED`（bound 记录未逐条跑） | — | — |
| **合计** | **367** | | **23,877,492** | 100% | ≈6,203 |

口径注：T11-755 的 **6,320 是证书箱**（subcase），不是 12.29M pass 叶；
`t11-debt-map-w1` 记 12,290,919 pass 叶，本车道 gz 聚合得 12,447,113（+1.3%，
两次 run 取值差，`UNRESOLVED`）。两份都记，不取平均。

---

## §2 Lean 模块缺口矩阵

### 2.1 已有共享栈（全部经 `rg` 核实，带行数）

| 模块 | 行数 | 提供的语义 | 被谁用 |
|---|---:|---|---|
| `Text/TaylorSecond/Basic.lean` | 200+ | `Box`, `SecondBounded`, `partial1/2`, `Diff2CDomain`（HOL `m_taylor` 语义） | 全部 |
| `Text/TaylorCert/Affine.lean:127` | 190 | `AffineData`, `ValidA` | NliKit / Packed |
| `Text/TaylorCert/Check.lean` | 118 | `ValidA` 检查器 | 全部叶 |
| `Text/TaylorCert/MTree.lean:82-149` | 335 | `faceLo/faceHi/halfLo/halfHi`, `le_eq_true`（盒树） | cover |
| `Text/TaylorCert/NliKit.lean:155/315` | 416 | `NliCert`, `nliCheck`, **`nliCheck_sound`** | 泛用 6D 机 |
| `Text/TaylorCert/NliBridge.lean:178` | 212 | `nliValidA`, `nliRootEncl`（cert → ValidA） | 全部叶 |
| `Text/TaylorCert/NliUnifiedX.lean:64` | 399 | `Lit7`, `nliCheckWithX`, `nliValidAWithX`（7 元 literal 统一 DAG） | Ox / Tsk / rest |
| `Text/TaylorCert/PackedRuleXTight.lean:163/261` | 337 | `pCheckXT`, **`pCheckXT_validA`**（tag8/11 宽 atan 压缩） | 全部 atan 族 |
| `Text/TaylorCert/OxAtanBridge.lean` | 335 | `dihY=atn`、`matan`、`lmfun` 分支、`atn2` 边界 | Ox / Tsk / rest |
| `Text/TaylorSecond/NLI6/Cover6.lean:90` | 263 | `PosTree6`, `coversB` | cover |
| `Text/TaylorSecond/NLI6/MVTCollapse.lean` | 374 | MVT 塌缩（taum 值 hull） | T11 direct |
| `Text/TaylorSecond/NLI6/Cell6.lean` / `Jet6` / `Sound` | 102+ | cell 语义 + Jet 算术 | 全部叶 |
| `Text/TaylorSecond/NLI6/T11Pilot/*` | ~10k | `AlignKit`(70)/`CoverTree`(291)/`StmtBridge`(403) + per-id F/RT/SB/CT/Leaf | T11 pilot |
| `Text/TaylorSecond/FhbSeamKit6.lean` | 377 | π/√8/sol0/const1/mm1/mm2 精确有理 kit + 成员证明 | FHB |
| `Nli/Gamma23/{Atn2Kit,CurveKit,QuadKit,Cell3,Pocket}` | 1,953 | atn2≤arctan↔tan、dih 根号正性、pocket 析取 | 5/9-atn2 族 |
| `Text/LP/LPFarkas.lean` / `LPFarkasCM.lean` | 488/247 | Farkas 核 + `farkasCheck_sound`(行/列主序) | LP 终端 |
| `Kepler/LP/ColMajor.lean:773/809` | — | `checkDualCMTF` + 可靠性 | LP 终端 |
| `Text/LP/LPRecipeG5Bridge.lean` | 1,316 | `GraphData/ModelRow/rowSat` + 终端 soundness | LP 覆盖 |
| `LP/W6Align.lean` + `W6Align/Align*` | 66 + 42,855 | 19,715 条 `CertOf`（图↔archive 对齐） | LP 覆盖 |
| `Nli/KcArithKit.lean` | ~1,200 | 20 条 `ineq_table` 原子的 Lean 形（17 证 / 6 行模板假设）+ 24 行装配 | Kc |
| `Nli/Kc/AzimBridge.lean` | 454 | `kcAzimTriLo/Hi`, `kcAzimNontri`（几何桥） | Kc |

**结论**：**checker 与语义层不缺**（`nliCheck_sound` / `pCheckXT_validA` / `nliValidA` /
`MTree` / `Cover6` / `farkasCheck_sound` 全落库）。缺的是**每债的 cover + 语句对齐 +
DAG 数据**，以及 6 个真正的语义桥（见 §2.2）。

### 2.2 逐族缺口（`out/lean_gaps.tsv` 36 行摘要）

`covers_debts` 是**解锁条数**，模块之间有重叠（如 `PrepCoverEmitter` 与
`Gamma4ValueDag` 都解 Ox107），**不可相加**当总数。

| 族 | 声明数 | 缺什么（模块级） | 已有部分 |
|---|---:|---|---|
| Ox107 | 107 | **`OxXSpaceBridge`**（x↔y 语句桥，G1–G6，410–720 行 [EST]）、`OxPrepCoverTree`、`Gamma4ValueDag` 泛化 | `NliUnifiedX`, `pCheckXT`, `OxAtanBridge`, `OxCse432*`（单 DAG 实例）, `OxGamma4Cell0*` |
| LP117 | 117 | per-id 证书载荷 + 语句桥（复用 Ox/rest/T11 机） | `LpIneqProps` 注册表、10 条 T11 同 id 桥、`Gamma23` 部分 |
| T11-755 | 35 | **`T11BranchEmitter`**（7 槽→4–10 标量析取，31 条 branch-required）、`T11MainOnlyKit`、`T11TripleStmtBridge` | `NLI6` 共享 kit、`T11Pilot`（6 id 的 RT/SB/CT/Leaf）、149 节点 pilot |
| T11-direct | 40 | `TaumValueHullKit` 泛化、`GeomDisjKit`、`CayleyRKit`（10 变量，491 subcase）、`T11DirectStmtBridge` | `MVTCollapse`、`F*.lean`、SB 6 条 |
| Kc25 | 25 | **`KcQuadIneqBridge`**（`ineq119/120_tauVEF`，200–350 行 [EST]）；9 条等 LP 原子 | 20 原子中 14 已证 + 17 R0 行 + 6 False 行 + AzimBridge |
| rest35 | 35 | `FhbSeamTinyCert`、`QitnpeaBoxBank`（3 盒数据）、`ZtgJoint` 的 root 对齐、**`Glvfcvk4Kit`（整族零模块）**、`PemkwuKit`、`BixpcgwKit` | FHB/QITNPEA/ZTG/IXPOTPA/Gamma23/TEWNSCJ/PA25 投影 |
| Tsk3 | 3 | `WkguesbCover`（**零模块**）、`IyouObfCover`、`RibcyxuOrdCone` | `IysSlotsCond`、`OxRibcyxu*`、`RcysFaceSlot` |
| direct4 | 4 | 无（`rcases` dispatch 本体真推导） | `Nli.lean:4847/5514` 等 |
| hLP | 1 | `LpBoundCertData`（42,889 载荷）、`LpTerminalPinning`、**`LpCoverBridge`** | `checkDualCMTF`、`LPCert`、`LPRecipeG5Bridge`、`W6Align`、189 条 `T*.lean` |

### 2.3 六个真正的语义桥（其余全是数据/发射）

1. **`OxXSpaceBridge`**：HOL prep 在 x 空间（`x_i = y_i²`），Lean 债在 y 空间。
   `ox-xspace-prep-recon-w1` 实测 **107/107** 盒端点 = y 端点平方、表达式在 `x=y²` 处
   等于 `−LHS`（403 点/债，残差 ≤3.22e-15）。这是**唯一**必须新写数学的 Ox 件。
2. **`T11BranchEmitter`**：755 的 7 槽（main/eulerA/c234/c126/c135/s45/s56）展平为
   4–10 条标量析取，需要把「分支函数族」编成 `PosTree6` 兄弟序；HOL 的
   `Main_estimate_ineq.template_hex` 展开（`:893-947`）是规格。
3. **`KcQuadIneqBridge`**：`ineq119_tauVEF`/`ineq120_tauVEF`
   （`lp_ineqs_quads-compiled.hl:63-230`）在 Lean 零命中（`rg -li` 空）；
   它们把 `quad_3862621143_revised` / `quad_4240815464_a` + `3287695934` 转成
   tauVEF 形。Kc 16 条 ESSENTIAL 全等这两条。
4. **`FhbSeamTinyCert`**：`B_seam_tiny = [2.58, 2hplus]×[2,17/8]^5`（0.054% 体积）
   的 centered-2 机证 + `S_y2/S_y4` 两板 3 轨道 `√deltaY` 去根凹性。
5. **`RibcyxuOrdCone`**：8 条 coord-cmp 是 ordered-cone 的补集，需点级 case split
   覆盖；**不是** wlog（见 §1.1 判读）。
6. **`LpCoverBridge`**：`AllLpTerminalCertified ids → lpArchiveCertificatesDebt`。
   `LPRecipeG5Bridge` 给了 `GraphData → rowSat → ¬contravening` 的语义核，
   `W6Align` 给了 19,715 条 `CertOf`，缺的是把 per-record 证书按
   `LPIds`（19,237 root + 4,403 easy + 19,438 hard）**串成逐图终端树**的那一层。

---

## §3 缺失模块优先级（`out/module_priority.tsv` 21 行）

### P0（跨族关键路径 / 解锁最多 / 所有大债共同依赖）——5 条

| # | 模块 | 解锁 | 依据 |
|---|---|---|---|
| M-01 | `PrepCoverEmitter`（G-OX-2） | **262** 债（Ox107+rest35+Tsk3+LP117） | 324 个子债里 262 条都是「prep 盒 → cover」；不统一就每族重写一遍。`Cover6`/`MTree` 已就位，只缺 translator |
| M-02 | `OxXSpaceBridge`（G-OX-1） | 107 债 / 995,048 叶 | 唯一需新数学的 Ox 件；盒/表达式对账已 107/107 做完 |
| M-03 | `Gamma4ValueDag` 泛化（G-OX-3） | **147** 债（Ox + Tsk + FHB/QITNPEA/ZTG 的 γ4 值件） | `ox-debt-map-w1` §0.3：一个 DAG 家族覆盖全部 147 条 open Ox 数学债；已有 432 单实例 |
| M-04 | `LpCoverBridge`（G-HLP-3） | hLP 终端（42,889 记录） | LP 链上唯一剩余 sorry；语义核 + 对齐已落库 |
| M-05 | `LpBoundCertData` + pinning（G-HLP-1/2） | 42,889 记录 | 门的另一半；纯 deferred-compute，非设计风险 |

### P1（单族关键 / 解锁一个大战役）——6 条

| # | 模块 | 解锁 | 依据 |
|---|---|---|---|
| M-06 | `T11BranchEmitter` | 31 债 | T11 最大解锁面；4 条 uniform 走 main-only |
| M-07 | `KcQuadIneqBridge` | 16 债（+ 同时喂 LP 的 q3/q4 行） | 一条桥换 16 条，Kc 里性价比最高；3 条 False 行已在树等原子；`LP ∩ Kc = 28/28` 使这条桥对 LP117 也有效 |
| M-08 | `WkguesbCover` | 1 债 / 636,934 叶 | 单债天花板（53% 的 42 债叶量）；parity 结论要先立 |
| M-09 | `LpIneqPrepCert`（per-id） | 107 债 | 第二大子债族；与 T11/Ox 共机 |
| M-10 | `T11MainOnlyKit` + `T11TripleStmtBridge` | 4 债 + 35 条语句对齐 | 最便宜的 T11 胜；顺带把 35 条陈述钉死 |
| M-11 | `QitnpeaBoxBank` | 14 债 | rest 最大族；叶数普查已精确（3,478/12,547/7,841 等） |

### P2（可延后 / 只解锁小债）——10 条

`ZtgJointBank`(10)、`FhbSeamTinyCert`(2)、`Glvfcvk4Kit`(5)、`CayleyRKit`(1 但 13,079 CPU·s)、
`IyouObfCover`(1)、`RibcyxuOrdCone`(1)、`IxpotpaKit`(1)、`Gamma23` 数据(8)、
`KcLpAtomBridge`(9，被 M-09 阻塞)、`T11DirectRouteKits`(33，异质路线)。

**排序理由（不只看条数）**：
1. **先共享后单件**：M-01 一次服务 262/324，任何单族专用 emitter 都是重复投资。
2. **先语义后数据**：M-02/M-03/M-04/M-07 是"没有就写不出证明项"的桥；
   其余是"有桥但缺载荷"的发射。桥错一次，载荷全部报废。
3. **先大债后小债**：M-08（1 条 636k 叶）排在 M-11（14 条 470k 叶）之前，
   因为它单独决定 42 债叶量的 93%，也是 585 基座之外唯一「单债即战役」的件。
4. **成本不是判词**：所有 `est_lines` 都是 [EST]，按已落库同构件校准
   （`NliKit` 416、`NliUnifiedX` 399、`PackedRuleXTight` 337、`MTree` 335、
   `OxAtanBridge` 335、`CoverTree` 291、`FhbSeamKit6` 377、`StmtBridge` 403、
   `LPRecipeG5Bridge` 1,316）；Ox 桥用 `ox-xspace-prep-recon-w1` 的 G1–G6 分解值。

---

## §4 UNRESOLVED 与风险

1. **`nliTskWKGUESBsym` 叶数两个值**：本车道 azure gz 去重聚合 **636,934**，
   `atan2_42.tsv` 记 **636,861**（Δ=73）。**UNRESOLVED**：不知哪一轮是 HOL 定稿
   （可能是两次 urban run 的 pass 计数差）。不做平均、不选边；parity 卡必须钉死一轮。
2. **T11-755 总叶**：本车道 **12,447,113** vs `t11-debt-map-w1` **12,290,919**
   （+156,194，1.3%）。同上，**UNRESOLVED**（run/去重口径差）。
3. **`GLFVCVK4` 族（已补细，不再是盲区）**：5 条同为 `OXLZLEZ.mod 'gamma_qx'` 的
   case 生成物，**不是** 5 条独立数学：
   - `GLFVCVK4 2477216213`（3 析取：`γ4>0 ∨ norm2hh<(hplus−hminus)² ∨ rad2>2`，
     tag **`Split[0;1;2;3;4;5]`** = 按"哪条边 critical"的 6 路 split）与
     `GLFVCVK4a 8328676778`（2 析取，`γ4/2 + beta_bump_force > 0 ∨ rad2 > 2`，
     tag `Split[0;3]`，"all edges critical or subcritical"）是
     **`gamma_qx` 的两条假设**（`merge_ineq.hl:5022-5025` `gamma_qx_hypl`）。
   - 3 条 y4 变体（`Jun2012` tag，`ineq.hl:624/650/676`）的 `doc` **逐字相同**
     （"Non-quarter, non beta-half, eta126>1.34, y3 y5 subcritical ==> gwt>0.0057"），
     只改 "Case: y4 critical / y4 supercritical / y4 subcritical" + 盒与
     `Split[0;1;3]` / `Split[0]` / `Split[0;1]`。⇒ 是同一论证的 3 个 y4 状态盒，
     **无解析临界点捷径的注记**。原版无捷径，Lean 侧只需按 `Split[...]` 生成
     对应 case 树（比"整族零考古"低风险）。
   - 残留 **UNRESOLVED（窄）**：`Split[...]` 索引到 Lean 盒切分的映射表未建
     （HOL 的 split 语义在 `break_case_log`/`split_map` 侧，本车道未逐 index 解码）。
4. **`nliKcblrqcAzimTriLo`（5735387903）不重复计数**（已解，非 UNRESOLVED）：
   kc census 归 `CHAIN`，两件套 = 几何桥 + 机器 5735387903。`AzimBridge.lean:245
   kcAzimTriLo_of_lp573` 已把桥写好；`5735387903` 本身是 `lpIneqsIds` 成员且在
   atlas 中 `open`（`Nli.lean:5390`），**已计入 LP117 的 117 条**。同理
   `5490182221`（`7a948d74` 真证）与 `2570626711` 已闭、**不在** 117 内。
   ⇒ 9 条 Kc CHAIN 的 LP 原子缺口**全部落在 LP117 账内**，两本账不交叉计数。
5. **`hLP` 的 HOL 成本无实测**：原版 README 说「全部 LP 验证约 15 小时
   （Mac mini 2GHz）」，但**没有 per-record 时间**；本车道拒绝按 15h/43,078 平摊，
   标 **UNRESOLVED**。
6. **`W6Data` 的 19,715 vs 43,078**：`W6Data.lean:73-82` 记 `dataAll = 19,715` 图，
   `LPIds` 记 43,078 **终端记录**（19,237 root + 4,403 easy + 19,438 hard）。
   两者是「图」与「记录」两个粒度，**不是矛盾**；但 `19,237+4,403+19,438 = 43,078`
   与 `W6Data` 的 19,700+15 = 19,715 **不是同一分层**，本车道未找到二者的显式
   换算表，标 **UNRESOLVED**（不影响 M-04 的设计，只影响其载荷清单的选择）。
7. **`IYOUOBF sharp v2` 未做逐叶考古**：其 azure 记录是 1 语句 0 pass（sharp 支走
   `sharp_theorems.hl` 精确 `prove`），本车道未读该 `prove` 的 8 条等式细节；
   因该债已闭，按「不重开已闭件」跳过，标 `NOT_NEEDED` 而非 UNRESOLVED。
8. **M-02 已有部分（编排者 2026-12-04 补）**：`OxXSpaceBridge.lean`（306 行）
   已**落库 `39f7de4e1`**，把 **`xOxF_sq : HOL_expr(y²) = −LeanLHS(y)`** 证成
   标准三，另有 `solYSum_eq`/`vol4f_eq`/`gchi_eq_lin`；`OxXSpaceCert.lean`
   （285 行）同批落库（`xbox_fold_none`/`prefix_fold_some`，`[propext]`，
   值通道 NO-GO 证据）。⇒ M-02 剩余 = **107 条陈述级装配**（record 分支 +
   盒对应），410–720 行 [EST] 应在落库后复测；桥的身份引理本身不是缺口。
   `MTree`/`MTreeN1i30` 也已落库（`8326bf953`），M-01 的 cover 地基可用。
9. **M-01 已有部分（编排者 2026-12-04 补）**：`ox-prep-cover-pilot-w1` 判 **GO**，
   `OxPrepCover.lean`（254 行：4 个 prep op 语义 + 精确 `QR` 切点 +
   `cover_point`）+ `OxPrepCoverInstances.lean`（543 行：`n1_i7` 2 叶 /
   `n1_i30` 1 叶 e2e + `xOxI7_sq`）已落库 **`ad596d62a`**；27 条 axioms 标准三。
   实测：`Split[...]` 在 `ineqs0.txt` **0 次**（Oxl 只需 bisect/frac）；
   全量 [EST] **≈12k 行发射数据**（4,426 叶 + 4,319 节点 + ~2.7k e2e），
   **瓶颈 = 4,426 条 x-space 叶证书**（G7 值通道，仍未测）。

---

## §5 证据索引

| 主题 | 文件:行 / 快照 |
|---|---|
| 债务口径与 367 分解 | `docs/priority-queue.md:52-64`；`docs/nli-debt-atlas.tsv`（364 行）；`docs/nli-obligation-nodes.tsv` |
| 方法基线（454 行全 HIGH） | `docs/nli-original-proof-retriage-2026-12-01.tsv`；`.md` §1–§2 |
| Ox 107 / 42 对账 / DAG | `~/c17_backup/lane_snapshots/ox-debt-map-w1/OX_DEBT_MAP.md` §0–§1；`work/ox107.tsv`；`work/atan2_42.tsv` |
| Ox x↔y 桥规格 | `ox-xspace-prep-recon-w1/XSPACE-PREP-RECON.md` §0；`out/bridge_gaps.tsv`；`out/prep_tree_4.tsv` |
| RIBCYXU 9 析取判读 | `ox-ribcyxu-9disj-scout-w1/ARCHAEOLOGY.md:9-40` |
| FHB 原版考古 + R2-Hybrid | `fhb-hol-arch-w1/ARCHAEOLOGY.md` 发现 ①②③④；`PARITY_CARD_FHB.md` |
| QITNPEA 三盒叶数 | `qitnpea-sibling-census-w1/DELIVERY.md` §0（3,478 / 12,547 / 7,841） |
| Kc 25 普查 | `kc-quickwin-census-w1/DELIVERY.md` §0；`census.tsv` |
| T11 76/35/41 与分支 | `t11-debt-map-w1/T11_DEBT_MAP.md` §0/§1.3/§2；`t11_debt_map.tsv` |
| T11 每债成本 | `t11-quickwin-census-w1/t11_census.tsv` |
| atan2/DAG 节点普查 | `taylor-cert-unit-audit-w1/MATAN_TAG_CENSUS.tsv`（42 行） |
| azure 逐语句 pass | `taylor-cert-hol-t1-w1/data/azure_stmt_pass.tsv.gz`（46,578 行）→ 本车道 `out/azure_by_prep.json` |
| WKGUESB HOL | `ineq.hl:281-300`；`prep.hl:35321-35366`；`break_case_log.hl:22672` |
| IYOUOBF HOL | `ineq.hl:204-258`；`prep.hl:35407-35445`；`break_case_log.hl:10374` |
| T11 生成器 | `main_estimate_ineq.hl:882-947`（`template_hex`/`mk_ineq_hex`/循环） |
| 755 HOL 消费 | `mk_all_ineq.hl:149-160`；`terminal.hl:24-44` |
| Kc 配方 | `tame/ssreflect/KCBLRQC.vhl:637-662`（`ineq_table` 20 条）、`:689-738`（`lp_data` 27 行）、`:741-746`（求和）、`:754-878`（装配/BDJYFFB） |
| Kc case50 解析证明 | `KCBLRQC-compiled.hl:526-575` |
| Kc q3/q4 供给 | `formal_lp/hypermap/ineqs/lp_ineqs_quads-compiled.hl:63-230` |
| LP 两对象 | `formal_lp/hypermap/ineqs/lp_ineqs.hl:39-51`（`lp_ineqs` 定义）；`verify_all.hl:1-129`（终端） |
| LP Lean 侧 | `Assembly.lean:222`；`Text/LP/LPCert.lean:61-77`；`Kepler/LP/ColMajor.lean:773/809`；`Text/LP/LPRecipeG5Bridge.lean`；`LP/W6Align.lean:47-56` |
| Lean 共享栈 | §2.1 逐行；`NliKit.lean:155/315`、`PackedRuleXTight.lean:163/261`、`NliUnifiedX.lean:64/329/365`、`NliBridge.lean:143/178`、`Cover6.lean:90`、`MTree.lean:82-149` |
| 复跑脚本 | `scripts/parse_hol.py`、`scripts/azure_agg.py`、`scripts/map_main109.py`、`scripts/build_debt_arch.py`、`scripts/build_gaps.py` |

### 5.1 复跑

```
python3 -I scripts/parse_hol.py  <repo-root>
python3 -I scripts/azure_agg.py  ~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/data/azure_stmt_pass.tsv.gz out/azure_by_prep.json
python3 -I scripts/map_main109.py <repo-root>
python3 -I scripts/build_debt_arch.py <repo-root>
python3 -I scripts/build_gaps.py
```
（全部只读；输出只落 `out/`；主仓零写。`parse_hol.py` 需先于其余三个。）

---

## §6 POSTSCRIPT — P0 复核（2026-12-04 编排者，基于当日新实测）

> 本文 §3 的 P0/P1/P2 是**生成时点**的排序（假设 x-space prep + 值 DAG 是主路线）。
> 当日后续四条实测改变了假设，P0 需要按下面重读；**不是**否定 §3 的结构逻辑
> （共享/语义/大债），而是给「解锁数」和「成本」加条件。

### 6.1 新证据（均已落库或快照）

1. `ox-hol-split-parity-w1`：HOL 规则 split + kit pass，叶数 **1.30–2.27×**（≤3× 带），
   零失败叶；但**值证书 per-leaf 27.9–56.5 s**（`ox-leaf-checker-cost-w1`），
   107 投影 **9.95–19.5×**。**M-01 的 leaf fleet 成本比 §1.7 的 2.43 s/叶高一个量级。**
2. **ERRATA**：`pCheckXT` 10.96 s/叶是**包含性检查**，不是值证书（tag-11 tight 值 7 阶
   + 常量导数 caps；tag-10 `pAtanJet` 全常量）；唯一值证书路径 = tag-11 wide delegated。
   `ox-ribcyxu` aware 2.69× 的单价口径待按值证书复核（OPEN）。
3. `ox-prep-cover-pilot-w1` GO：prep 4 op → `cover_point` 已落库（`ad596d62a`）；
   通用 254 行，`Split[...]` 在 Oxl 语料 0 次；107 全量 ≈12k 行发射数据。
   **覆盖层不再是瓶颈，叶证书才是。**
4. `ox-prep-leaf-channel-probe-w1`：**数值 `TWO-LEAF`**——每 prep 叶 4 mono + 1 pass
   （5 节点、1 证书/债）；但 **sound Hessian 包络缺件**（`∂²/∂³` 自然区间
   228–37,396×/10^5–10^6；TM/一阶均失败）。
   **`ox-aa-hessian-probe-w1` 判 `AA-NO-GO`**（当前 DAG × 整箱 order-3 AA：
   H 包络 57×–1.96e5×，5 节点树 FAIL；失效是 rigor 成本，余项 = 实际偏差的
   8.3e3–1.5e5 倍；guard 反而全 PASS）。唯一希望 = DAG 解析改写（未测）。

### 6.2 修订后的 P0（按新假设）

| # | 模块/研究 | 新定位 | 理由 |
|---|---|---|---|
| M-04 | `LpCoverBridge` | **P0 不变** | LP fleet 收尾（42,603/42,889）；hLP 唯一剩余 sorry；与 Ox 成本问题正交 |
| M-05 | `LpBoundCertData` + pinning | **P0 不变** | 数据半边，fleet 产物即载荷；gate M-04 |
| M-01 | `PrepCoverEmitter` | **P0，但 Ox 份额条件化** | rest/Tsk/LP 仍需；**若 route A（5 节点树）成立，Ox107 不走 prep**，解锁数 262→约 155；且叶证书单价 27.9–56.5 s 使「解锁」= 昂贵的乘法器 |
| **P0-A（降为研究）** | **DAG 解析改写 + 再试 AA/5 节点树** | **研究 P1** | AA 探针判 `AA-NO-GO`（当前 DAG × 整箱 order-3 AA）：H 包络 57×–1.96e5×（目标 2.14×），5 节点树 mono 全 FAIL；失效是 rigor 成本（余项 = 实际偏差的 8.3e3–1.5e5 倍），不是模型精度。唯一希望 = 把 `t=−Δ4/√(4x1Δ)`/`solY` 12 项改写成良条件形式（中间 H ≤ 末量 10×）——未测 |
| **P0-B（升为 Ox 主路径）** | **packed 原生 atan（真一阶/二阶括号）+ check/slack 融合** | **P0（成本可行性）** | 分裂路线值证书 27.9–56.5 s/叶 ⇒ 9.95–19.5×；要回 3× 带需 ~5–6× 降本（融合 ~1.8–1.9× + 原生 atan ≥1.7× + halfatn² + 二阶降维）；它同时服务 rest/Tsk/LP 的 prep-box 证书 |
| M-02 | `OxXSpaceBridge` | **P1（Ox 可绕过）** | 身份引理已落库（`39f7de4e1`）；剩余 107 条陈述装配只服务 x-space replay；**route A 在 y 空间建树，不需要它**；Tsk/rest 的 x-space prep 仍可能需要 |
| M-03 | `Gamma4ValueDag` | **P1（证书角色待定）** | 值 DAG 仍是表达式/数据资产，但证书路线被 per-leaf 成本 gate；若 AA 成立，AA jet 取代其证书角色，DAG 退为表达式来源 |

> **更新（2026-12-04 22:04）**：LP fleet 已完成 **42,889/42,889 bound 叶**、fail=0、
> **46.5–46.6 CPU·h**（投影 0.91×）、零 sorryAx；快照 `lp-dat-fleet-w1/COMPLETE-20261204`
> （SHA `f1da1724…`）。⇒ **M-05 的数据半边已就绪**，M-04 `LpCoverBridge` 接线成为
> LP 链上唯一的剩余结构件。

### 6.3 口径提醒

- §1.7 的 **23,877,492 pass 叶 ≈ 6,203 CPU·h 是 HOL 单价口径**；按我们的
  值证书 27.9–56.5 s/叶，未经 cost 工程会是 **~10–20×（6–12 万 CPU·h）**。
  引用 P0「解锁数」时必须同时引用单价，否则会重犯 10.96 s 的错误。
- `covers_debts` 仍不可相加（M-01/M-03 都覆盖 Ox107，但一个是 cover、一个是
  DAG/数据）；route A 成立时二者对 Ox 都可绕过。
- 本 POSTSCRIPT 只改排序解读，不改 §0–§5 的历史正文；数字以后续 pq 为准。

### 6.4 后续路线图登记（2026-12-05）

GLFVCVK 的 `Split[...]` 解码/五盒共享生成器路线，以及 WKGUESB 的
「5 析取剪枝 → 有序锥 → aware 传播 → 分层成本闸」路线，已登记在
[`nli-ox.md`](nli-ox.md) §2.14。两项均为**设计已记录、尚未发车**；
本文保持考古快照，不复制其后续执行状态。

### 6.5 连续语义生产线的基础资产（2026-12-05）

`semantic-close-chain-w1` 已交付三项通用模块，编排者独立重编与 21 条
关键公理探针均为标准三、零 `sorryAx`：

- `Text/LP/LPCoverBridge.lean`：`lpArchiveCertificates_of_cover` 的冻结签名
  接线形；债务本体仍等待 M-05、`LpGeoCore`、全族语义与 ℝ 终端引理链。
- `Nli/Kc/QuadIneqBridge.lean`：q3/q4 均值桥与两条 R0 接线形；16 essential
  仍受上游 LP 原子 gate。
- `TaylorSecond/NLI6/T11Branch755.lean`：4 uniform 与 `4_4_4` 的展平桥和
  根约化；叶 fleet 尚未执行，后续先补 30 triple 并做有界 packed pilot。

三项均为基础资产，未接既有债，**SORRIED 不变**；不得据此把 M-04/M-06/M-07
标为完成。
