# Phase 4 prep R1 剩余批车道 — 交付报告

日期：2026-10-23
工作树：`/tmp/p4p9`（main HEAD `9fd7af4e` 的 APFS 克隆，`.lake` 暖）
纪律：全程 `nice -n 19`；Lean 同一时刻只构建一个目标（串行 shard 构建，无
`-j/-K`）；求解单并发；未跑 `auto_gate.sh`；未 git add/commit/push；未改
`lean/Kepler/Text/*`；未改冻结陈述；0 `native_decide`/`admit`/`sorry`/新 axiom。

---

## 0. 结论

**4/4 全部 closed**，全部 plain 证书一次闭合（`--prec 64 --max-nodes 4000000`），
全部模块 `lake build` 绿，4 个 `_pos` 均为标准三
`[propext, Classical.choice, Quot.sound]`。

| # | idv | module | 叶数 | 命中 | shards | 求解 s | 编译合计 s | build 墙钟 s | axioms |
|---|---|---|---|---|---|---|---|---|---|
| 1 | prep-3078028960 | C3078028960 | 1358 | main 542 + disj:0 816 | 16 | 0.02 | 263 | 270 | 标准三 |
| 2 | prep-JNTEFVP 1 | CJNTEFVP_1 | 3142 | main 3142 | 43 | 0.05 | 493 | 493 | 标准三 |
| 3 | prep-2073661826 | C2073661826 | 5929 | main 5929 | 85 | 0.05 | 932 | 932 | 标准三 |
| 4 | prep-4680581274 delta issue-cayleytr0 | C4680581274deltacayleytr0 | 5422 | main 4144 + disj:0 1278 | 62 | 0.27 | 2395 | 2739* | 标准三 |

\* case4 墙钟含一次 Shard1 失败 + 修复（见 §3），编译合计只计成功构建。
四条合计 15,851 叶，编译合计 4,083 s（单核口径），车道墙钟约 1h35m。

`check_axioms.log` 原文（独立 `lake env lean` 复核）：

```
'Kepler.Interval.Cases.C3078028960_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.Cases.CJNTEFVP_1_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.Cases.C2073661826_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.Cases.C4680581274deltacayleytr0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 1. 输入与求解

case JSON 从 prep2 快照复制，语义零改动：

| idv | case 文件 | md5 |
|---|---|---|
| prep-3078028960 | prep-3078028960.json | 7a3bd88255894fcfbd96bdd5d373cd55 |
| prep-JNTEFVP 1 | prep-JNTEFVP_1.json | 934eb6d722666c6372f4292cbec79b30 |
| prep-2073661826 | prep-2073661826.json | 50406e258feca5bb69b50bf07e227ad9 |
| prep-4680581274 delta issue-cayleytr0 | prep-4680581274_delta_issue-cayleytr0.json | d34c58b1e7c1d78b8b8ace9789a34cc3 |

求解命令（4 条相同，仅文件名不同）：

```sh
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb \
  pipeline/interval/out/r1rest/cases/<case>.json \
  --prec 64 --max-nodes 4000000 \
  --cert pipeline/interval/out/r1rest/certs/<key>_plain.cert.json
```

| idv | leaves | nodes | 阶梯128 | wall |
|---|---|---|---|---|
| prep-3078028960 | 1358 | 2715 | 2173 | 0.02 s |
| prep-JNTEFVP 1 | 3142 | 6283 | 3141 | 0.05 s |
| prep-2073661826 | 5929 | 11857 | 5928 | 0.05 s |
| prep-4680581274 delta issue-cayleytr0 | 5422 | 10843 | 6699 | 0.27 s |

全部无需 `--tm`、无需提高 max-nodes；plain 证书叶数与队列探针逐项一致。

### disj 命中检查

- case1：cert 命中 `main 542 / disj:0 816`，按 `BBTreeD` 发射，终定理为
  `∃ g ∈ Goals, g.eval ρ`（`bb_sound_disj`），未把主支变成未证。
- case4：cert 命中 `main 4144 / disj:0 1278`，同样 `BBTreeD`。
- 两例均无 `var_lt` 命中（已核对全部 leaf hit 字符串）。

---

## 2. 发射

```sh
nice -n 19 python3 pipeline/interval/emit_lean.py \
  <case.json> <cert.json> lean/Kepler/Interval/Cases/<Mod>.lean --shard-leaves=128
```

| module | shards | 发射 wall | 源码大小 |
|---|---|---|---|
| C3078028960 | 16 | 0.11 s | 840 KB |
| CJNTEFVP_1 | 43 | 0.20 s | 2.0 MB |
| C2073661826 | 85 | 0.39 s | 3.9 MB |
| C4680581274deltacayleytr0 | 62 | 0.31 s | 3.4 MB |

- 四条均纯多项式（无 sqrt/trans/ite），走 plain `BBTree`/`BBTreeD`，
  只 `import Kepler.Interval.CertBool`；未用 `--mixed-tm`，未 import `CertG`。
- 禁词扫描（模块 + 全部 shard）：0 `native_decide` / `sorry` / `admit` /
  `CertG` / 新 `axiom`。
- disj 模块根文件的 `Tree` 类型为 `BBTreeD 6 ...Goals`，最终定理为存在析取。

---

## 3. 构建

串行驱动 `pipeline/build_case.sh`：逐 shard 先删
`{olean,ilean,trace,hash}` 再 `nice -n 19 lake build <target>`，随后根模块；
每 shard 的 rc/墙钟写入 `logs/build_<Mod>_times.tsv`，日志逐 shard 保留。

### 3.1 事件：case4 Shard1 recursion depth（已修）

- 首次 `C4680581274deltacayleytr0.Shard1` 失败：
  `maximum recursion depth has been reached`（叶 `by decide` 处）。
- 原因与 P2 #466 同型：v1 发射器的 `shard_file()` 只写
  `set_option maxHeartbeats 0`，未写 `maxRecDepth`；本条 shard 内树深
  超过默认 1000（case1–3 树浅，未触发）。
- 修复：该模块 62 个 Shard 文件各加一行
  `set_option maxRecDepth 1000000`（零其他改动，无证明体变化）；
  并给 `emit_lean.py` 的 `shard_file()` 补同一行，使重发射可复现。
- 已核验：用打补丁后的发射器重发 case4 到 `/tmp`，根文件与 62 个 shard
  与交付文件逐字节相同（`diff -rq` 无输出）。
- 失败日志存档 `logs/build_C4680581274deltacayleytr0_Shard1_FAIL_recDepth.log`；
  修复后 Shard1 rc=0 / 39 s。
- **`emit_lean.py` md5 由 main 的 `2444df255dbce100ac355764ad9069fc`
  变为 `5652fcd951eecdfefff3175001725f3f`（仅此一行差异）。**

### 3.2 根模块原文

```
ℹ [8681/8681] Built Kepler.Interval.Cases.C3078028960 (4.0s)
info: .../C3078028960.lean:48:0: '..._pos' depends on axioms: [propext, Classical.choice, Quot.sound]

ℹ [8708/8708] Built Kepler.Interval.Cases.CJNTEFVP_1 (4.3s)
info: .../CJNTEFVP_1.lean:75:0: '..._pos' depends on axioms: [propext, Classical.choice, Quot.sound]

ℹ [8750/8750] Built Kepler.Interval.Cases.C2073661826 (4.7s)
info: .../C2073661826.lean:117:0: '..._pos' depends on axioms: [propext, Classical.choice, Quot.sound]

ℹ [8727/8727] Built Kepler.Interval.Cases.C4680581274deltacayleytr0 (4.8s)
info: .../C4680581274deltacayleytr0.lean:94:0: '..._pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

所有 shard 日志均含 `Build completed successfully`；case4 的 62 个成功
shard + 1 个失败存档，其余三条分别 15/43/85 个 shard 全绿。

---

## 4. 逐条时间表

| # | idv | 求解 | 发射 | shard 编译合计 | root | build 墙钟 |
|---|---|---|---|---|---|---|
| 1 | prep-3078028960 | 0.02 s | 0.11 s | 256 s | 7 s | 270 s |
| 2 | prep-JNTEFVP 1 | 0.05 s | 0.20 s | 486 s | 7 s | 493 s |
| 3 | prep-2073661826 | 0.05 s | 0.39 s | 925 s | 7 s | 932 s |
| 4 | prep-4680581274 delta issue-cayleytr0 | 0.27 s | 0.31 s | 2388 s | 7 s | 2739 s* |

逐 shard 明细：`logs/build_<Mod>_times.tsv`（`shard, rc, wall_s`）。
case4 最慢 shard 120 s，其余多数 15–60 s。

---

## 5. 产物 md5

| 文件 | md5 |
|---|---|
| cases/prep-3078028960.json | 7a3bd88255894fcfbd96bdd5d373cd55 |
| cases/prep-JNTEFVP_1.json | 934eb6d722666c6372f4292cbec79b30 |
| cases/prep-2073661826.json | 50406e258feca5bb69b50bf07e227ad9 |
| cases/prep-4680581274_delta_issue-cayleytr0.json | d34c58b1e7c1d78b8b8ace9789a34cc3 |
| scerts/3078028960_plain.cert.json | b4efa10c37207de3a3440066ba76cf78 |
| scerts/JNTEFVP_1_plain.cert.json | 2daf801b676889875b38c1628c4b88a2 |
| scerts/2073661826_plain.cert.json | 90d518395ab37bd73398e8559d9f1f36 |
| scerts/cayleytr0_plain.cert.json | b1916caecc819e9c8e829574ca9143fc |
| C3078028960.lean | 17b67c4bf529d3951fdeb44f1f85d7fd |
| CJNTEFVP_1.lean | 6c617d6e34c35cc6ac349807d56be515 |
| C2073661826.lean | a193ea5a222d78d9223fbc74ca5d30b3 |
| C4680581274deltacayleytr0.lean | f331a2e59e81d58657fb0d036fc88aac |
| pipeline/emit_lean.py | 5652fcd951eecdfefff3175001725f3f |

全部文件（含 4 个 Base + 206 个 shard 源文件、日志）的 md5 见 `MD5SUMS`。

---

## 6. 雷区新增

- **#470** v1 发射器的 `shard_file()` 未写 `maxRecDepth`：叶数/树深较大的
  记录（本例 5422 叶、62 shards）单 shard 内深链会让叶 `by decide` 触发
  默认 1000 递归上限。发射后对每个 Shard 补
  `set_option maxRecDepth 1000000`（与 P2 #466 同一修法）。
- **#471** `lake env lean -` 不接受 stdin；axioms 复核要写临时 `.lean`
  文件再 `lake env lean <file>`。

---

## 7. 快照内容

`~/c17_backup/lane_snapshots/r1rest/`：

- `DELIVERY.md`, `PROGRESS.md`, `MD5SUMS`
- `lean/Kepler/Interval/Cases/`：4 个根模块 + 4 个 shard 目录
  （Base + 16/43/85/62 Shards）
- `cases/`：4 个 case JSON
- `scerts/`：4 个 plain 证书
- `pipeline/`：`emit_lean.py`（含 #470 一行修复）、`build_case.sh`
- `logs/`：solve/emit/逐 shard build/root/check_axioms、4 份 times TSV、
  case4 失败日志存档、`raw/`
- 未包含：`.lake` 产物、任何 `native_decide`、git 操作。

## 8. 复现

```sh
# 证书
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb <case>.json \
  --prec 64 --max-nodes 4000000 --cert <key>_plain.cert.json
# 发射（case4 需要打过 #470 补丁的 emitter，或发射后给 shard 补
#       set_option maxRecDepth 1000000）
nice -n 19 python3 pipeline/interval/emit_lean.py <case>.json <cert>.json \
  lean/Kepler/Interval/Cases/<Mod>.lean --shard-leaves=128
# 构建（串行；脚本逐 shard 删 olean 后构建，再根模块）
pipeline/interval/out/r1rest/build_case.sh <Mod> <nshards> 1
# axioms
cd lean && nice -n 19 lake env lean ../pipeline/interval/out/r1rest/logs/check_axioms.lean
```
