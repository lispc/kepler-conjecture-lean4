# goodlist-w3 — 交付（波三：14 条 `*_top_*` / `*_archive_pre` 去公理）

**一句话结论：14 条 `native_decide` 公理（`top_no_finals`×4、`top_bounds`×4、`archive_pre`×4、
`top_replay`×2）全部改成内核分片 + 符号链，`Cert*.lean` 只换证明体（−28/+32 行，语句零改动）。
逐条 `#print axioms` 干净：4 条**完全无公理**、8 条 `[propext]`、2 条 `[propext, Quot.sound]`。
根面预期 `601 → 587`（总行 `605 → 591`）。**

基线 HEAD **`f686ca1a`**；交付日期 2026-11-06。判 **DONE（14/14）**；
Pent/Hex `top_replay` 按指令留波四（§8 给了实测 gap 与估算）。

---

## 0. 范围

| 项 | 本轮 | 状态 |
|---|---|---|
| `{C}_top_no_finals` ×4 | Tri/Quad/Pent/Hex | ✅ 转 kernel（**无公理**） |
| `{C}_top_bounds` ×4 | 同上 | ✅ 转 kernel（`[propext]`） |
| `{C}_archive_pre` ×4 | 同上 | ✅ 转 kernel（`[propext, Quot.sound]`） |
| `{C}_top_replay` | 只 Tri/Quad | ✅ 2 条 |
| `{C}_top_replay` | Pent/Hex | ⛔ 本轮不动（波四） |
| `CertShards/**` 580 片、585 条 `Graphs.*_shard_*`、`same_0..3`/worklist、`tri_shard_0..4` | —— | **零改动** |

---

## 1. 变更清单

`patch.diff`（292,008 B，238 文件）：**234 A / 4 M / 0 D**，`git apply --check` 在 `f686ca1a` 上 **RC=0**。

| 类别 | 数量 | 内容 |
|---|---|---|
| **A** | 233 | `Kepler/Graphs/`：`ReshardDefs`（1）+ `ArchivePre{Tri,Quad,Pent,Hex}` 及分片（202）+ `TopFinals*`（4）+ `TopBounds*` 及分片（18）+ `TopReplay{Tri,Quad}` 及分片（8） |
| **A** | 1 | `lean/scripts/gen_top_shards.py`（上述 233 个文件的生成器） |
| **M** | 4 | `Cert{Tri,Quad,Pent,Hex}.lean`：**只** +import、换 14 条证明体、每文件 +1 行 ERRATA |

分片粒度：`archive_pre` / `top_bounds(Hex)` = **100 项/片**；`top_replay(Quad)` = **50 项/片**；
其余类目单片全类（`top_no_finals` 4 类、`top_bounds` Tri/Quad/Pent、`top_replay` Tri、`archive_pre` Tri）。

---

## 2. 六个附加条件逐条对照（都可机械复查）

1. **`Cert*.lean` 只动两类行** ✅
   生成脚本用 `difflib` 断言：删除行只能是 `  native_decide` 或 `… := by`；新增行只能是
   `import Kepler.Graphs.<Combiner>` / `… := <combiner>All` / 每文件 1 行 ERRATA。
   计数：**−28 / +32**（28 = 14×(1 行 `:= by` + 1 行 `native_decide`)，32 = 14 import + 14 `:= …All` + 4 ERRATA）。
   **语句文本另有独立断言**：每条定理 `theorem <name> :` 与 `:= …` 之间的文本新旧**字符相同**。
   28 个删除行 + 32 个新增行已原样贴进 `Evidence.md` §5。
2. **禁止循环 import** ✅ 15 个组合/定义模块做**传递 import 闭包**（脚本解析 `lean/**/*.lean`），
   **没有一个能到达 `Kepler.Graphs.Cert{Tri,Quad,Pent,Hex}`**；直接 import 面只到
   `CertCheck` / `CertData.*` / `ArchiveData.*` / `ReshardDefs` / 本族分片（表见 `Evidence.md` §7）。
3. **陈述逐字相同** ✅ 14 对 `#check @<native>` / `#check @<combiner>` 输出**成对逐字符相同**
   （`Evidence.md` §6 有 14 行对照表 + 原文示例）；更强的证据是 4 个 patched `Cert*.lean` 各自 rc=0
   —— `:= <combiner>` 只有在类型相同的情况下才成立。
4. **组合定理自身干净** ✅ `f686ca1a` 基线上逐条重跑（`logs/PCertAxioms.out`，逐字）：
   - 4 条 `does not depend on any axioms`（`*_top_no_finals`）
   - 8 条 `[propext]`（`*_top_bounds`）
   - 2 条 `[propext, Quot.sound]`（`tri/quad_top_replay`）+ 4 条 `[propext, Quot.sound]`（`*_archive_pre`）
   - **未动的两条** `pent_top_replay` / `hex_top_replay` 仍显形为
     `…_native.native_decide.ax_1_1`（证明本波没有误碰）。
5. **枚举面零改动** ✅ `git diff` 证明：`CertShards/**`、`tri_shard_0..4`、`same_0..3`、
   `worklist` 相关行**一行未变**（patch 里只有上面 238 个文件）。
6. **Cert 段可剥离** ✅ `patch.diff` 的 Cert 段 = **第 6640–6859 行**（`CertHex` → `CertPent` →
   `CertQuad` → `CertTri` 四个文件，220 行 diff；6860 行起是 233 个新文件 + 生成器）；另附两个**独立可应用**的 patch：
   - `patch_cert_section.diff`（10,686 B，只含 4 个 Cert 文件）
   - `patch_without_cert.diff`（281,322 B，剥离 Cert 后的 B 形态）
   三个 patch 都 `git apply --check` **RC=0**。

**ERRATA 注记**（按你的要求，不改原文）：每个 `Cert*.lean` 的模块 docstring 里各加 1 行，
列出该文件已转 kernel 的定理名并说明"陈述未动、不再是 native_decide"。

---

## 3. 验收（`#print axioms`）

- **233 个新模块**：`f686ca1a` 基线上全量重编，**233/233 rc=0**；逐片公理集见 `Evidence.md` §3。
- **14 条转换后的定理**（`logs/PCertAxioms.out`）：
  - `tri/quad/pent/hex_top_no_finals` → `does not depend on any axioms`（4）
  - `tri/quad/pent/hex_top_bounds` → `[propext]`（4）
  - `tri/quad/pent/hex_archive_pre` → `[propext, Quot.sound]`（4）
  - `tri/quad_top_replay` → `[propext, Quot.sound]`（2）
- **4 个 patched `Cert*.lean` 单文件重编 rc=0**：Tri 110.27 s / Quad 1.84 s / Pent 5.93 s / Hex 6.38 s。
- **根面算术**：`601 − 14 = 587`（native ax），总行 `605 → 591`。601 是 `f686ca1a` 的实测值；
  **本车道不重打根面**（按指令由你编 `Assembly`+`Final`）。

---

## 4. 量化（单进程、并发 1，f686ca1a 基线）

| 族 | 模块数 | 墙钟 | 峰值 RSS |
|---|---|---|---|
| `archive_pre`（Tri 1 + Quad 14 + Pent 162 + Hex 25） | 202 | 726.6 s | 2.33 GiB |
| `top_no_finals`（4） | 4 | 5.6 s | 1.40 GiB |
| `top_bounds`（Tri 1 + Quad 1 + Pent 1 + Hex 15） | 18 | 61.4 s | 4.32 GiB |
| `top_replay`（Tri 1 + Quad 7） | 8 | 90.0 s | **7.68 GiB**（Quad S003） |
| `ReshardDefs` | 1 | 0.5 s | 1.36 GiB |
| **合计（233）** | **233** | **≈884 s = 0.246 核时** | 7.68 GiB（离 8 GiB 红线 0.32） |
| 4 个 `Cert*.lean` 重编 | 4 | 124.4 s | 1.70 GiB |

最贵的三项：`ArchivePrePent` 161 片 596.9 s（3.7 s/片）；`TopReplayQuad` 6 片 88.6 s；
`CertTri` 单文件 110 s（含它自带的 5 条 native 枚举分片，与本次改动无关）。

---

## 5. 复现性

- 交付的 233 个文件 = `lean/scripts/gen_top_shards.py` 的原样输出；同参数重跑
  **233/233 逐字节相同**（`same=233 diff=0 missing=0`，命令与参数见 `Evidence.md` §8）。
- 233 个文件与实际编译的源文件 `cmp` 全同（在 patch 应用后的树上复核过）。

---

## 6. 协议遵守

- 工作区 `/tmp/goodlist-w3/`；主仓 `git status --short` **全程为空**（tracked 零改动）。
- 只用独立 `nice -n 19 lake env lean <单文件>`（`-o` 到硬链接农场），**并发恒 1**；
  8 GiB RSS 看门狗 + 600/1800 s 超时。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；未 `git commit`；禁词零命中
  （新增行里只有生成器 docstring 的散文出现 `native_decide` 字样，代码零）。

---

## 7. 交付物

`~/c17_backup/lane_snapshots/goodlist-w3/`：

| 文件 | 内容 |
|---|---|
| `patch.diff` | 238 文件（234 A / 4 M），基线 `f686ca1a`，`git apply --check` RC=0 |
| `patch_cert_section.diff` | 只含 4 个 `Cert*.lean`（B 形态剥离用） |
| `patch_without_cert.diff` | 剥离 Cert 后的其余 234 个文件 |
| `DELIVERY.md` | 本文 |
| `Evidence.md` | 14 条映射 + 233 片逐片汇表 + 组合定理公理原文 + Cert 逐行 diff + `#check` 并排 + 无环证明 + 复现性 |
| `TIMING_clean.tsv` | 每模块只留最后一次 rc=0 |
| `TIMING_failures.tsv` | 全部失败尝试（45 行，含一次模块路径写错的空跑，见下） |
| `logs/` | 每个模块的 lean stdout/stderr |
| `gen_top_shards.py` | 生成器（与 patch 一致） |
| `scripts/` | 看门狗 / 批跑器 / 清洗器 / Cert 补丁器 / patch 组装器 |

`TIMING_failures.tsv` 的 45 行里有 **43 行是一次性失误**：批跑列表误用了 `lean/Kepler/...` 前缀
（应为 `Kepler/...`），每行 0.47 s、rc=1，未产生任何 olean；改正后全量重跑通过。保留是为了不掩盖失误。

---

## 8. 波四 gap（Pent/Hex `top_replay`）

| 目标 | 实测 | 可行粒度 | 估算 |
|---|---|---|---|
| Pent `top_replay`（754 项） | 6 项/片：121/126 片过，5 片（S043/S055/S056/S078/S100）8.06 GiB 被杀；**4 项/片在最坏偏移 258/600 实测 28.27 s / 7.08 GiB** | **4 项/片** | 189 片 × ~14 s ≈ **44 min** |
| Hex `top_replay`（1,363 项） | 未跑；8 项探针 26.43 s / 7.42 GiB（0.75 GiB/项） | 4 项/片（约 5.2 GiB） | 341 片 × ~13 s ≈ **74 min** |

两条都要新增一个「按节点分片 + `List.range` 切片」的组合子；本轮已把
`all_drop_of_split_b`/`all_of_take_drop_b` 泛化到任意谓词，可直接复用。
剩余根面：`587 → 585`。

---

## 9. 未做 / 风险

1. **根面 587 未在本车道实测**（`Assembly` 归你）。本车道实测到的是 14 条定理与 233 片的公理集。
2. `top_replay` 的 `next_tame` 是**按项吃内存**，Quad 50/片已到 7.68 GiB（刚好过线内）；
   若你希望更保守，可把 Quad 改成 25/片（多 6 个文件、约 +40 s）。
3. `CertTri.lean` 单文件重编 110 s，全花在它自带的 5 条 `tri_shard_*` native 枚举上；
   这 5 条本轮按条件 5 一行未动。
4. 波三的 233 片全部在 `f686ca1a` 基线上重编过（不是复用波二的 olean），
   `TIMING_clean.tsv` 里每一行都对应一次真实进程。
