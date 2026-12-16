# goodlist-w2 — 交付（goodList 波，范围冻结版）

**一句话结论：20 条 `goodList*` `native_decide` 公理改成 100 图/片的内核重切后全部真空消除；
根面预期 `621 → 601`。组合层（`GoodListChain` + `GoodListAll`）实测 rc=0、
`[propext, Quot.sound]`，不是绕过。185/185 新分片逐片 `#print axioms = [propext, Quot.sound]`。**

交付日期 2026-11-06；开工 HEAD `5ed1bb16`（patch 的 diff 基线也是它）。
交付时主仓 HEAD 已推进到 **`62b3ce56`**（8 笔落库全是 docs/其它模块）：
`git diff --name-only 5ed1bb16..62b3ce56 -- lean/Kepler/Assembly lean/scripts/gen_goodlist_shards.py`
**为空**（本 patch 的 208 个路径零改动），`git apply --check` 在 `62b3ce56` 上 **RC=0**。
判 **DONE（goodList 波）**；第二波 16 条按指令只留状态、不进 patch（§8）。

---

## 0. 范围（按 2026-11-06 范围收敛指令）

| 波次 | 内容 | 本轮状态 |
|---|---|---|
| 第一波（**交付**） | `goodList*` 20 条公理：Hex 3 + Pent 17；621 → **601** | ✅ 编译 + 组合层全绿 |
| 第二波（**不进 diff**） | 16 条 `*_top_*` / `*_archive_pre`：601 → 585（理论上限） | 已试编并验收 **14/16 条**（缺 Pent/Hex 的 `top_replay`），状态见 §8 |

`patch.diff` 里**只有** `lean/Kepler/Assembly/`（goodList 分片 + `GoodListAll` + `GoodListChain`）
与 `lean/scripts/gen_goodlist_shards.py`；无任何 `Cert*.lean` / `Graphs/` 改动。

---

## 1. 变更清单

`patch.diff`（232,166 B，208 文件）：**20 D / 186 A / 2 M**，`git apply --check` **RC=0**。

| 类别 | 文件 | 说明 |
|---|---|---|
| **D** 20 | `GoodListShardPent{00..16}.lean`、`GoodListShardHex{00,01,02}.lean` | 每文件恰一条 `native_decide` 定理，整文件删除 |
| **A** 185 | `GoodListShardPentS{00..99,100..160}.lean`（161）、`GoodListShardHexS{00..23}.lean`（24） | 100 图/片，`set_option maxRecDepth 1000000 / maxHeartbeats 0 in theorem … := by decide +kernel`，逐文件 `#print axioms` |
| **A** 1 | `GoodListChain.lean` | 手写纯内核组合子 `all_drop_of_split`（§3 根因） |
| **M** 1 | `GoodListAll.lean` | 生成器重生成的 import/组合改写；**四个类总定理 + `goodListArchiveAll` 陈述一字未动** |
| **M** 1 | `scripts/gen_goodlist_shards.py` | `KERNEL_RESHARD = {"Tri":100,"Quad":100,"Pent":100,"Hex":100}`；`allGood*` 加 `maxHeartbeats 0`；组合链改符号链；`#print axioms` 增到四个类总+archive |

**删除面 = 恰好被真证的声明**：20 个文件各 1 条定理；585 条 `Kepler.Graphs.*_shard_*` 未触碰；
没有 `sorry` / `admit` / `axiom` / 新写 `native_decide`。

禁用词机械扫描（新增行）：`grep "^+" patch.diff | grep -E "\b(sorry|admit|native_decide)\b|^\+axiom "`
只命中 **185** 行，且 185 行**逐字相同**，都是分片头 docstring 的散文
`信任模型：kernel \`decide +kernel\`（无 native_decide；100 图/片）`；**代码行零命中**。

---

## 2. 验收（`#print axioms`，逐条实测）

- **185/185 新分片**：`rc=0`，逐片 `#print axioms` = `[propext, Quot.sound]`
  （无 `ofReduceBool`、无 `sorryAx`、无 native ax）。原始 stdout 在
  `logs/GoodListShard{Pent,Hex}S*.out`，汇表在 `Evidence.md` §2。
- **组合层**（`logs/GoodListAll_final.out`，逐字）：

```
'Kepler.Assembly.allGoodTri' depends on axioms: [propext, Quot.sound]
'Kepler.Assembly.allGoodQuad' depends on axioms: [propext, Quot.sound]
'Kepler.Assembly.allGoodPent' depends on axioms: [propext, Quot.sound]
'Kepler.Assembly.allGoodHex' depends on axioms: [propext, Quot.sound]
'Kepler.Assembly.goodListArchiveAll' depends on axioms: [propext, Quot.sound]
```

  `GoodListAll`：**1.40 s / 1.41 GiB / rc=0**；`GoodListChain`：**1.40 s / 1.40 GiB / rc=0**，
  `all_drop_of_split` = `[propext]`。
- **根面算术**：`621 − 20 = 601`。621 是 `5ed1bb16` 落库后的实测值（该 commit message 的验收节）；
  20 是本笔删除的公理名数（`#print axioms` 是去重名集合）。**本车道没有重打根面**：
  `Assembly.lean` 单文件重编在**导入期 4.28 s 就 8.12 GiB**，被 8 GiB 红线杀（`logs/Assembly.out`），
  按 AGENTS §4 归编排者。**601 是算术预期，不是本车道实测值** —— 本车道实测到的是：
  185 片与 `goodListArchiveAll` 的公理集，以及「组合层不引入任何新公理」。

---

## 3. 组合层根因与真修（对应你看到的 `GoodListAll 137` / `GoodListChain 1`）

先说读盘口径：`TIMING.tsv` 是 **append-only 逐次采样**，同一模块会有多行；rc=137 是
**看门狗 SIGKILL**（不是 137 个 error），rc=1 是早期错误。本车道最终行全部 rc=0；
清洗后的 `TIMING.tsv`（每模块只留最后一次 rc=0）与 `logs/TIMING_failures.tsv`（全部失败尝试）分开放。

**根因**：第一版 `GoodListAll` 用 `all_of_take_drop` 右嵌套串 Pent 的 161 片，第 i 层要证

```
(List.drop 100 (List.drop (100*i) PentData)) =?= List.drop (100*(i+1)) PentData
```

这是 **16,080 图字面量的大具体列表 defeq**，每层都要按 `drop` 展开。实测：

| 尝试 | 结果 |
|---|---|
| 200k 心跳（默认） | 10.02 s 超时（`error: (deterministic) timeout at isDefEq`，`logs/GoodListAll.attempt1_hb200k.out`） |
| `maxHeartbeats 0` | **92.58 s 冲到 8.03 GiB → SIGKILL** |
| 符号链 `all_drop_of_split`（本次交付） | **1.40 s / 1.41 GiB / rc=0** |

**真修**（不是放宽判据）：新增 `Kepler/Assembly/GoodListChain.lean`，`all_drop_of_split` 只做
`List.take_append_drop` + `List.drop_drop` + `List.all_append` 的符号重写，唯一的算术是字面量
`m+n`；链上每一环的 `h2` 与下一环的结论**语法相同**，全程不展开 `PentData`/`HexData`。
组合链形状：`all_of_take_drop S0 (all_drop_of_split S1 (… (all_drop_of_split S159 S160)))`。

逐字比对（`patchbase` = `5ed1bb16` 的 `GoodListAll.lean`）：
- 五个陈述（`allGoodTri/Quad/Pent/Hex`、`goodListArchiveAll`）**逐字相同**；
- `allGoodTri` 段与 `goodListArchiveAll` 段**逐字节相同**；
- `allGoodQuad` 段：陈述不变，**证法**由右嵌套 `all_of_take_drop`（12 层）换成同构的符号链
  `all_of_take_drop S00 (all_drop_of_split S01 (… S12))`，分片集合与结论一字不差
  （统一成一种组合机制，避免两份链并存）。

---

## 4. 量化（单进程、并发 1）

| 类 | 片数 | 图数 | 墙钟合计 | s/图 | 峰值 RSS 均值 / 最大 |
|---|---|---|---|---|---|
| Pent | 161 | 16,080 | **3,624.8 s** | 0.2254 | 7.32 / **7.61 GiB** |
| Hex | 24 | 2,373 | **531.7 s** | 0.2241 | 6.95 / **7.15 GiB** |
| 合计 | **185** | **18,453** | **4,156.5 s = 1.155 核时** | 0.2252 | 7.61 GiB（离 8 GiB 红线 **0.39 GiB**） |

最慢单片刻意保留：Pent 38.43 s（仍远低于 600 s 超时）；最慢不触 8 GiB 红线。
⇒ 100 图/片作为**硬上界**再次成立（不加粒度）；199 片全类方案余量仍约 80×（阈值 100 核时）。

---

## 5. 复现性

- **切类前的反向验证**：用未切 Pent/Hex 的生成器（`KERNEL_RESHARD={"Tri","Quad"}`）重跑，
  仓库现有 20 个 native 文件 + `GoodListAll` + Tri/Quad 14 片**逐字节相同** ⇒ 切类只影响 Pent/Hex。
- **切类后的正向验证**：用交付的生成器重跑两次，199 片 + `GoodListAll` 逐字节相同；
  与**实际编译的源文件**也逐字节相同（`diff -rq` 无输出）。
- 命令与输出见 `Evidence.md` §6。

---

## 6. 协议遵守

- 工作区 `/tmp/goodlist-w2/`；主仓 `git status --short` **全程为空**（tracked 零改动）。
- 只用独立 `nice -n 19 lake env lean <单文件>`（`-o` 到硬链接农场），**并发恒 1**；
  8 GiB RSS 看门狗 + 600 s/1800 s 超时（`scripts/run_one.sh`，随快照）。
- 未跑 `lake build` / `auto_gate.sh` / `e2e_reach_map` / `global_reach_map` / `orphan_histogram`；
  未 `git commit`。
- 硬链接农场：`LEAN_PATH` 只读捕获一次 → 逐目录 `cp -al` 成单一搜索根（沿用 pilot 的教训：
  “叠加目录”不工作）。主仓 olean 未被改写（写前 `rm -f` 断硬链接）。

---

## 7. 交付物

`~/c17_backup/lane_snapshots/goodlist-w2/`：

| 文件 | 内容 |
|---|---|
| `patch.diff` | 208 文件（20 D / 186 A / 2 M），基线 `5ed1bb16`，`git apply --check` RC=0 |
| `DELIVERY.md` | 本文 |
| `Evidence.md` | 185 片逐片汇表 + 组合定理原文 + 复现性 + 根因 |
| `TIMING.tsv` | 9 列带表头（`phase/tag/module/graphs/wall_s/peak_rss_gb/rc/axioms/note`）；每模块只留最后一次 rc=0；`phase=1` = 本波，`phase=2` = 第二波（parked）|
| `logs/` | 每个分片的 lean stdout/stderr；失败尝试（含 rc=137 现场）；生成器输出 |
| `GoodListChain.lean`、`gen_goodlist_shards.py` | 交付的两个非生成器/生成器源文件（与 patch 内容一致） |
| `scripts/` | `run_one.sh`（8 GiB 看门狗）、`run_batch.sh`、`clean_timing.py`、`make_evidence.py`、`make_patch_goodlist.sh` |
| `second_wave/` | 第二波生成器 `gen_top_shards.py` + `patch_cert.py`（**不在 patch 里**，供下一波用） |
| `TIMING_all_cleaned.tsv` | 含第二波的完整清洗表（第一波 + parked） |

---

## 8. 第二波（16 条 `*_top_*` / `*_archive_pre`）——**不进本 patch**，只留状态

按范围冻结指令，这部分**不在 `patch.diff` 里**，`Cert*.lean` 一行未改。已试编的实测（供你排第二波）：

| 类目 | 形态 | 实测（本车道） | 公理集 |
|---|---|---|---|
| `{C}_top_no_finals`（4 条） | `(CTop.all (fun g => !g.final))`，单文件/类 | Tri 1.38 s / Quad 1.38 s / Pent 1.40 s / Hex 1.39 s | **`does not depend on any axioms`**（4/4） |
| `{C}_top_bounds`（4 条） | `(List.range CTopChildren.length)`，Hex 需 100/片 ×14 | Tri 1.37 / Quad 2.30 / Pent 9.01（4.32 GiB）/ Hex 14 片 1.8–5.0 s + 组合 1.39 s | `[propext]`（4/4） |
| `{C}_archive_pre`（4 条） | 与 goodList 同形，谓词 `preIsoTestB`；100 图/片 = 199 片 | Pent 161 片 562.0 s（3.49 s/片，2.33 GiB）/ Hex 24 片 78.2 s / Quad 13 片 40.5 s / Tri 1 片 | `[propext, Quot.sound]`（4/4） |
| `{C}_top_replay`（4 条） | `(List.range CTop.length)`，`next_tame k` 是**贵谓词** | Tri 单文件 2.0 s ✅；Quad 50/片 ×6 + 组合 ✅（13.8 s/片，7.68 GiB 峰值）；Pent 6/片 ×126：**121 片 rc=0**，5 片（S043/S055/S056/S078/S100）在 8 GiB 触线被杀，组合未过；Hex 6/片 ×228 **未跑**（≈19–26 s/片） | Tri/Quad `[propext, Quot.sound]`；Pent 121 片 `[propext, Quot.sound]`（缺 5 片）；Hex 未测 |

- 第二波的生成器、分片与组合子已在工作区（`/tmp/goodlist-w2/gen_top7`、`src/Kepler/Graphs/`），
  但**不在 patch 里**，也没有改任何 `Cert*.lean`。
- 关键实测边界：`top_replay` 的 `next_tame` 是**按项吃内存**（Hex ≈0.6–0.75 GiB/项、Pent 最坏 ≈0.9–1.1 GiB/项），
  6 项/片仍会被个别 Pent 节点打穿（5/126）⇒ 第二波要么降到 ≤4 项/片，要么改「逐节点定理 + 符号链」；
  `archive_pre` 的 `preIsoTestB` 比 `goodListB` 便宜约 6 倍（Pent 3.49 s/100 图 vs 22.5 s/100 图）。

---

## 9. 未做 / 风险

1. **根面 601 未在本车道实测**（Assembly 重编导入期即 8.12 GiB）。请编排者重打
   `#print axioms the_kepler_conjecture_e2e`；预期 = 621 − 20，且 `goodListPent\*`/`goodListHex\*`
   的 native ax **0 命中**。
2. 组合层的 1.40 s 是在**热 FS 缓存**下测的（199 个 olean 刚生成）；冷缓存预计多几秒，不影响判据。
3. `TIMING.tsv` 里第二波的行标了类目；第一波请只看 `Kepler/Assembly/GoodListShard*`、
   `GoodListChain`、`GoodListAll`。
4. 若编排者对「删除面 = 20 条 native 声明」需要机械闸：建议判据
   「20 个被删文件的陈述逐字出现在 185 个新文件的 100 图切片中 + 新面零
   `native_decide/sorry/axiom` + `goodListArchiveAll` 公理集 ⊆ 标准三」，本车道三条都实测过
   （`auto_gate.sh` 规则 2 只认 sorry，不覆盖本形态）。
