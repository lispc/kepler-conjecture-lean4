# DELIVERY — nli-debt-atlas-w1（2026-11-30）

> 工单：`nli-debt-atlas-w1`（零 Lean；用户 2026-11-30 批「发」）。
> 基线：主仓 HEAD `d1ebd2f9`（2026-11-30，工作树 tracked 零改动）。
> 状态：**完成（待编排者审阅/落库）**。本车道不落库、不 push；`patch.diff` 交编排者。

## 0. 纪律与范围

- **零 Lean**：未调用 `lake` / `lean` / `auto_gate.sh` / 地图仪器；脚本纯 Python 标准库。
- **主仓只读**：车道全部工作在 `/tmp/nli-debt-atlas-w1/`；主仓 `git status --porcelain` 为空。
- **不改 pq 正文**：491 只从 `docs/priority-queue.md` 文件头读取对账，不写 pq。
- **不复制 split_map 进库**：`split_map.tsv` 按工单只读引用 `~/c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv`；脚本默认路径同此，可用 `--split-map` 覆盖。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `patch.diff` | 三件：新增 `scripts/nli_debt_atlas.py`、新增 `docs/nli-debt-atlas.tsv`、`docs/README.md` 加 1 行用法注记 |
| `nli_debt_atlas.py` | 生成器/自检脚本副本（与 patch 内一致） |
| `nli-debt-atlas.tsv` | 默认产物：491 数据行 + 表头（open-only） |
| `nli-debt-atlas-full.tsv` | `--include-closed` 证据：542 数据行 = 491 open + 51 closed |
| `logs/` | 自检/摘要/刹车测试原样日志与退出码 |
| `SHA256SUMS` | 本目录全部文件（0 symlink） |

## 2. 产物与列定义

### 2.1 `docs/nli-debt-atlas.tsv`（默认 491 行）

表头：

```
declaration	family	subdebt_seq	registry_id	status	file_line	engine_tag
```

| 列 | 语义 |
|---|---|
| `declaration` | Lean 声明名（裸名；本批全部在 `Kepler.Assembly` namespace） |
| `family` | `Ox` / `LP` / `T11` / `Kc` / `rest` / `Tsk` / `Pack`（SPLIT_MAP.md §1–§4 + 名字前缀） |
| `subdebt_seq` | `split_map.tsv` 数据行 1-based 全序（1..496）；非子债顶桩为 `-`。open-only 文件里的缺号 = 已闭子债 |
| `registry_id` | `split_map.tsv` 的 registry id（可含空格，如 `OXLZLEZ 6346351218 0 0`、`r=0 row (0,3)`）；非子债为 `-` |
| `status` | `open` / `closed`（默认文件只含 open；`--include-closed` 才出现 closed） |
| `file_line` | 仓根相对路径 + 声明头 1-based 行号，如 `lean/Kepler/Nli/Assembly/Nli.lean:1667` |
| `engine_tag` | 闭合路线/ENGINE 标签；来源与分布见 §4。无法继承时脚本显式写 `UNKNOWN` |

行序：`Ox → LP → T11 → Kc → rest → Tsk → Pack`；族内按 `subdebt_seq`（非子债按 `file_line`）。
`subdebt_seq` 是全局序（Ox 1–230、LP 231–357、T11 358–466、Kc 467–496），不是族内序号。

**默认件 = 491 open 行**，与工单 §3 的自检口径逐字一致（行数 = 两个源文件内 `:= sorry` 总数）。
**全表 = `--include-closed`**：542 行 = 491 open + 51 closed；用于查已闭件，不替代默认 491 台账。

### 2.2 `scripts/nli_debt_atlas.py`

纯标准库；只读以下来源：

1. `lean/Kepler/Nli/Assembly/Nli.lean`（461 个 `:= sorry` 桩）；
2. `lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean`（30 个 Kc 原子桩）；
3. `~/c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv`（496 行；只读）；
4. `docs/priority-queue.md` 文件头（声明级 SORRIED 数）；
5. campaign 路由表（脚本内钉定的 census 21/85/3、NLI52 rest/tsk route_tag、§1.1 `*Ids` 判定）。

扫描口径：

- 先按 Lean 注释语法移除块注释（支持嵌套）与行注释（双引号字符串原样保留），保持字符偏移/行号不变；
- 再找顶层声明头（`theorem`/`lemma`/`def`/…，含 `private` 等修饰），声明体只认**恰为** `:= sorry` 的桩；
- 同时记录最近前置 `/-! ##/###/####` 标题块，用于「所在块」标注与族交叉核对（§3.3）。

CLI：

```bash
python3 scripts/nli_debt_atlas.py                 # 校验 + 写 docs/nli-debt-atlas.tsv
python3 scripts/nli_debt_atlas.py --check         # 只校验，不写
python3 scripts/nli_debt_atlas.py --include-closed # 491 + 51 全表
python3 scripts/nli_debt_atlas.py --summary       # 族/标签/对账摘要
# 可选：--repo / --split-map / --pq / --out
```

### 2.3 `docs/README.md` 用法注记

在「### 债在哪」的「现役」条目后加 1 行（patch 内 `docs/README.md` 唯一改动）：

```
- [`nli-debt-atlas.tsv`](nli-debt-atlas.tsv) — **NLI `:= sorry` 桩机读台账**（491 open 行，列 = declaration/family/subdebt_seq/registry_id/status/file_line/engine_tag；由 `python3 scripts/nli_debt_atlas.py` 生成，`--check` 自检 open 数 = 两源文件内 `:= sorry` 数 = pq 文件头 491，不一致拒写；`--include-closed` 出 496 具名件全表 491+51。勿手改。）
```

## 3. 对账与自检

### 3.1 491 口径：桩普查 vs pq 构成（**重要差异**）

两边总额都是 491，但**成员集合不同**：

| 口径 | 构成 | 说明 |
|---|---|---|
| 本台账（`:= sorry` 桩） | 37 `nliRest*` + 4 `nliTsk*` + 5 `*Ids` 桩 + 445 未闭子债 = **491** | 工单 §3 的「Nli.lean 461 + KcSplit 30」 |
| pq 文件头 | 37 rest + 4 tsk + **4 直挂** + 445 未闭子债 + **1 hLP** = **491** | pq 的「490 `nli*` + 1 hLP」 |

差异原因：

- **4 直挂**（`nliOx3q1h` / `nliLpIneqs` / `nliMainNonlinearTerminalV11` / `nliKcblrqcIneqDef`）的证明体不是 `:= sorry`：它们分别由 `nliOx3q1hIds` / `nliLpIneqsIds` / `nliMainNonlinearTerminalV11Ids` / 30 条 Kc 原子纯组合装配，故不在桩普查内，但**仍经证明项传导 sorryAx**（pq 的「直挂整件仍传导 sorry」）。
- **hLP**（`Kepler.Assembly.lpArchiveCertificatesDebt`，`lean/Kepler/Assembly.lean:222`）是 `:= by sorry`，不是 `:= sorry`，也不在本脚本的桩口径内。
- 本台账多出的 5 条桩是 `*Ids` 影子：`nliOx3q1hIds`、`nliLpIneqsIds`、`nliMainNonlinearTerminalV11Ids`、`nliKcblrqcIneqDefIds`、`nliPackIneqDefAIds`（均 `:= sorry`）。
- 4 直挂 + hLP = 5 条，`*Ids` = 5 条，恰好总额相同。**这不是逐成员同一集合，pq 维护时不要拿 atlas 的族计数直接替换 pq 的「4 直挂 / 1 hLP」分解。**

建议（本车道不改 pq）：pq 文件头若要保持逐成员口径，可加一句「491 桩台账另见 `docs/nli-debt-atlas.tsv`；其 491 = 445 子债 + 37 rest + 4 tsk + 5 `*Ids`，与本节 4 直挂 + 1 hLP 的 491 成员不同、总额相同」。是否落这句由编排者裁决。

### 3.2 split_map 496 = 445 open + 51 closed

| 族 | split_map 子债 | open 子债 | closed 子债 | 非 split open（`*Ids`） | atlas open | atlas closed（full） |
|---|---:|---:|---:|---:|---:|---:|
| Ox | 230 | 184 | 46 | 1 | 185 | 46 |
| LP | 127 | 127 | 0 | 1 | 128 | 0 |
| T11 | 109 | 104 | 5 | 1 | 105 | 5 |
| Kc | 30 | 30 | 0 | 1 | 31 | 0 |
| rest | 0 | 0 | 0 | 37 | 37 | 0 |
| Tsk | 0 | 0 | 0 | 4 | 4 | 0 |
| Pack | 0 | 0 | 0 | 1 | 1 | 0 |
| **合计** | **496** | **445** | **51** | **46** | **491** | **51** |

- 46 Ox 线性：split_map 注记 `linear-linarith` ∩ 名字前缀 `nliOx3q1h_n0_i`（`6ed400a5`）。
- 5 T11：`nliT11_4717061266` / `nliT11_8405387449`（GLUE，2）+ `nliT11_4828966562` / `nliT11_6459846571` / `nliT11_6843920790`（MATH-REDUCE，3）（`c25ef645`）。
- 脚本断言：`closed_observed`（源文件里已非 `:= sorry` 的 split 子债）必须精确等于上述 51；已闭件回退成 sorry、或新增未登记闭件，都会触发刹车且不写文件。

### 3.3 块注释交叉核对

扫描同时记录最近前置 `/-! ##/###/####` 标题块（「所在块」标注）。Nli.lean 六个 `分量 N/6` 块与名字前缀族一致性：**0 mismatch**。

| 分量块 | 声明数 | 其中桩 | 期望族 | 实测 |
|---|---:|---:|---|---|
| 1/6 `pack_nonlinear_non_ox3q1h` | 4 | 0 | 混合（rest/tsk/cell3 顶件） | 无族断言 |
| 2/6 `ox3q1hP25` | 232 | 185 | Ox | 全部 Ox |
| 3/6 `main_nonlinear_terminal_v11` | 111 | 105 | T11 | 全部 T11 |
| 4/6 `LpIneqs` | 131 | 128 | LP | 全部 LP（含 2 条 LP 查询服务引理） |
| 5/6 `PackIneqDefA` | 2 | 1 | Pack | 全部 Pack |
| 6/6 `KcblrqcIneqDef` | 2 | 1 | Kc | 全部 Kc |
| 无 `分量` 标题（W2b/1a 等） | 97 | 41 | 不适用 | — |

`NliKcblrqcSplit.lean` 的 30 条声明全部 `nliKcblrqc*`（脚本另有断言）。

### 3.4 自检命令与原样输出

见 `logs/`。关键结果：

```
$ python3 scripts/nli_debt_atlas.py --check
stubs: Nli.lean 461 + KcSplit 30 = 491 == pq 491  OK
split_map: 496 = 445 open + 51 closed  OK
top-level stubs: 46 {'Kc': 1, 'LP': 1, 'Ox': 1, 'Pack': 1, 'T11': 1, 'Tsk': 4, 'rest': 37}  (37 rest + 4 Tsk + 5 *Ids)
atlas rows: 491 (open 491, closed 0)
PASS (--check: 不写文件)                       # rc=0

$ python3 scripts/nli_debt_atlas.py --check --include-closed
atlas rows: 542 (open 491, closed 51)
PASS (--check: 不写文件)                       # rc=0
```

（车道内运行加了 `--repo ~/repos/kepler-conjecture-lean4`；落库后在仓根默认路径可直接跑。）

### 3.5 失败刹车实测（都在临时输出路径上，未触碰主仓）

| 注入 | 预期 | 实测 |
|---|---|---|
| pq 文件头 491 → 490 | 报差值、不写 | `ERROR: 文件内 := sorry 总数 491 != pq 文件头 SORRIED 490（差值 +1）——不写文件`，rc=1，目标文件不存在 |
| 已闭 T11 列表删 1 条（50 条） | 报漂移、不写 | `ERROR: 已闭清单 50 != 51`，rc=1，目标文件不存在 |

日志：`logs/drift-pq.log`、`logs/drift-closed.log`。

## 4. `engine_tag` 来源与分布

优先级：split_map 注记（经 campaign 词表归并）→ campaign 逐名路由表 → 族默认 → `UNKNOWN`。

| tag | 默认 491 | 全表 542 | 来源 / 备注 |
|---|---:|---:|---|
| `CORNER-TABLE` | 184 | 184 | Ox 184 γ4；SPLIT_MAP 注记 `gamma4-corner`，campaign NLI52 `nliOx3q1h` route_tag |
| `LP-GATED` | 156 | 156 | LP 127 子债 + LP `*Ids` 1 + Kc 27 行/False/tausum + Kc `*Ids` 1；SPLIT_MAP 注记 `lp-table`/`row-LP-pool-shared`/`false-row-…`/`tausum-row-…`，NLI52 `nliLpIneqs`/`nliKcblrqcIneqDef` = LP-GATED |
| `FARM-EMIT` | 85 | 85 | T11 census 默认（85 支） |
| `CERTTM2-ENGINE` | 30 | 30 | rest 27 + Tsk 3；NLI52 rest/tsk 默认 |
| `ENGINE-LEAF` | 19 | 19 | T11 census 21 − 已闭 2 GLUE |
| `ZTGIJCF4-KIT` | 10 | 10 | `nliRestZTGIJCF4_*`；NLI52 |
| `VACUOUS-IDS` | 3 | 3 | campaign §1.1：`nliOx3q1hIds` 230/230、`nliPackIneqDefAIds` 5/5、`nliMainNonlinearTerminalV11Ids` 100/109 经 `certLookupDomain → True` 回落；**是记账警告，不是证明状态** |
| `KC-GEOM-BRIDGE` | 2 | 2 | Kc 2 条 azim 三角原子（split 注记 `azim-tri-lo`/`azim-tri-hi`；路线标签按在飞 `kc-geom-bridge-map-w1` 派生） |
| `GLUE-CANDIDATE` | 1 | 1 | Kc `nliKcblrqcAzimNontri`（split 注记 `azim-nontri-GLUE-CANDIDATE`；campaign 已判 legacy 小样不足，需全量重发或新数学 + 几何桥） |
| `MATH-REDUCE` | 1 | 50 | 默认仅 `nliTskIYOUOBFsharpv2`（NLI52）；全表 +46 Ox 线性 +3 T11 MATH 已闭件 |
| `GLUE` | 0 | 2 | 全表 2 条 T11 已闭 GLUE（`4717061266`/`8405387449`） |
| `UNKNOWN` | 0 | 0 | 当前映射全覆盖；代码对未登记的 note/名字显式输出 `UNKNOWN`，不静默留空 |

说明：

- T11 的路线以 campaign §1.9 census 的逐 branch `route_tag`（ENGINE-LEAF 21 / FARM-EMIT 85 / MATH-REDUCE 3）为准；split_map 的 `LP-shared` 注记是 registry 共享维度的第二条信息，不覆盖路线。9 条 T11 子债同时带 `LP-shared` 注记，其 census 路线为 6 FARM-EMIT + 3 ENGINE-LEAF。
- `KC-GEOM-BRIDGE` 是**派生标签**（不是 census/NLI52 的既有值），依据在飞 `kc-geom-bridge-map-w1`（pq §8 2026-11-30 ③）；若该车道收线后改判为纯接线或改走证书，应更新脚本的 `NOTE_TO_ENGINE`。

## 5. 验证

- `patch.diff` 在干净最小树（`git apply --check` + 实际 apply）通过；新文件路径 `a/scripts/... b/scripts/...`、`a/docs/... b/docs/...`，无 `/tmp` b 侧路径。
- 应用后的 `scripts/nli_debt_atlas.py --check --summary` rc=0（输出见 `logs/`）。
- 产物默认 491 行、全表 542 行；无重复声明名（脚本断言 + TSV 复查）。
- 本目录 `find -type l | wc -l` = 0；`SHA256SUMS` 覆盖全部交付文件。

## 6. 限制 / UNRESOLVED（明确适用范围）

1. **静态口径，非编译器警告**：脚本是纯文本 `:= sorry` 普查；没有跑 Lean，不能替代 `declaration uses sorry` 的编译器核对。当前两边数字一致（491 = 461 + 30），但以后若要引用「警告数」需另跑编译。
2. **只认恰为 `:= sorry` 的桩**：`:= by sorry`（hLP）与 `:= by … sorry …`（若以后出现）不计入；这是工单给定的 491 口径，不是「所有 sorryAx 声明」全集。
3. **外部依赖**：`split_map.tsv` 按工单不复制进库；脚本默认读 `~/c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv`，缺失时明确报错（`--split-map` 可覆盖）。`split_map` 的 496 行与四个族行数（230/127/109/30）是钉死契约；上游若变，脚本按漂移拒绝。
4. **已闭清单硬编码**：46 Ox 线性前缀 + 5 T11 具名。以后新闭一件，需同批更新脚本的 `CLOSED_*` 与 pq；否则脚本先报漂移（这是有意的防错，不是故障）。
5. **路由标签是「闭合路线」而非证明状态**：`VACUOUS-IDS` 是 campaign §1.1 的回落警告；`GLUE-CANDIDATE` 是候选（campaign 已判 legacy 小样不足）；`KC-GEOM-BRIDGE` 是在飞勘察标签。引用 tag 时不要把它当成「该债已可闭」。
6. **4 直挂 + hLP 不在本台账 491 行内**：它们不是 `:= sorry` 桩，但仍是 sorryAx 传导点。本台账通过它们消费的 `*Ids`/子债行间接覆盖；若需要「所有传导声明」的台账，应另建一层（不要把本文件直接改口径）。
7. **`docs/README.md` 现有「现役」条仍写 2026-11-27 仪器基线 SORRIED 48**：本车道未改（数字只引用不抄，且该条属于入口层旧基线）；atlas 的 491 只以 pq 文件头为准。

## 7. 交付路径与哈希

- 快照：`~/c17_backup/lane_snapshots/nli-debt-atlas-w1/`
- 基线 HEAD：`d1ebd2f9af7b4bdbdc3da1c5931f7b7244d8d514`（2026-11-30）
- 主仓 tracked：零改动；未落库、未 push。
- 哈希：见同目录 `SHA256SUMS`。
