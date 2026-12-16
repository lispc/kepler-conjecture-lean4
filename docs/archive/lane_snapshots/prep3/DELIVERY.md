# Phase 4 prep P3 车道 — prep-2125338128 main+TM 混合整树内核闭合

日期：2026-10-23
工作树：`/tmp/p4p3`（main HEAD `6014bf6d` 的 APFS 克隆）
模块：`Kepler.Interval.Cases.C2125338128M`（P2 的 202 叶样本叫 `CBench2125M`，
本全树记录按发射器命名规则为 `C2125338128M`）
纪律：全程 `nice -n 19`；Lean 构建同一时刻只跑一个 `lake build`（每批 4 个
目标、Lake 默认并行，无 `-j/-K`）；求解单并发；每批前查 `memory_pressure`；
未跑 `auto_gate.sh`；未 git add/commit/push；未改 `lean/Kepler/Text/*`；
未改任何冻结陈述；未用 `native_decide`/`sorry`/`admit`/新 axiom。

---

## 0. 结论（先行）

1. **132/132 shards 全绿**，零构建失败、零重试（两次暂停是调度/内存原因，
   不是证明失败）。根模块 build 绿：
   `Build completed successfully (8799 jobs)`，根模块本身 5.3 s。
2. **根定理标准三**：
   `'Kepler.Interval.Cases.C2125338128M_pos' depends on axioms:
   [propext, Classical.choice, Quot.sound]`。
   抽查 tm 叶最密 shard 1/12/13 的 `Covers` 定理均为
   `[propext, Quot.sound]`（更小的子集，无 sorryAx）。
3. **证书**：TM 证书 46,099 叶 / 92,197 节点（39,532 main + 6,567 tm），
   求解 0.65–0.67 s；与 P2 基准叶数逐项一致。重跑证书 md5 与交付证书
   完全相同（确定性）。
4. **发射**：`--mixed-tm --shard-leaves=512`，132 shards，29 MB
   （shard 源 30,231,006 B + 根 56 KB），2.77 s。结构检查全过：
   132 条根 import、每 shard `maxRecDepth 1000000`、
   6,567 个 `.taylorLeaf ... TMParams.empty (by decide)`、39,532 个 `.leaf`。
5. **成本**：逐 shard 编译时间合计 **33,290.9 s ≈ 9h15m**（单核口径；
   纯 tm 512 叶 shard 824–882 s ≈ 1.6–1.7 s/叶；main 叶 0.15–0.7 s/叶）。
   P2 的 1.33 s/叶 / 3.1 CPU-h 外推偏低，主因是 main 叶 shard 也不便宜。
   4 路批处理把 shard 阶段墙钟压到 **4h40m**（含 ~32 min 内存暂停）。
6. **车道总墙钟 4h45m**（08:04–12:49），6h 时间盒内完成，无部分交付。

---

## 1. 重解 TM 证书

输入 case JSON 与 P2 快照逐字节一致：
`md5 = 8ea50a8a7dca504b922665d906ee1beb`。

```sh
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb \
  pipeline/interval/out/cases_prep/prep-2125338128.json \
  --tm --prec 64 --max-nodes 4000000 \
  --cert pipeline/interval/out/p3/2125_tm.cert.json
```

实测（`logs/solve_2125_tm.log`）：

```
[bb_arb] CLOSED: leaves=46099  nodes=92197  (阶梯128=46098 256=46098  union=0)
[bb_arb] TM: att=6567  valid=6567  invalid=0  closed=6567  thresh=1
[bb_arb] TM invalid 原因: guard-INDET=0  guard跨0=0  div越零=0  abs跨0=0
         sqrt/log底非正=0  未知=0
real 0.67 s
```

- 证书 22,765,262 B，`md5 = 4b870d5adff8aa930efce26193147b14`。
- 确定性复核：同命令重跑到 `logs/recheck_tm.cert.json`，md5 完全相同。
- 命中分布：main 39,532 / tm 6,567（从证书 leaves 逐项统计）。

## 2. 整树发射

```sh
nice -n 19 python3 pipeline/interval/emit_lean.py \
  pipeline/interval/out/cases_prep/prep-2125338128.json \
  pipeline/interval/out/p3/2125_tm.cert.json \
  lean/Kepler/Interval/Cases/C2125338128M.lean \
  --mixed-tm --shard-leaves=512
```

输出：`wrote ...C2125338128M.lean + Base/Shard1..132 (mixed main/TM BBTreeM,
46099 leaves, 132 shards)`，2.77 s。

发射后核对（全部通过）：

| 检查项 | 结果 |
|---|---|
| 根模块 import 数 | 132（`Shard1`..`Shard132`，无缺） |
| shard 文件数 | 133 = Base + 132 Shards |
| 源码总大小 | 30,231,006 B shard + 56 KB 根（du 29 MB） |
| 每 shard `maxRecDepth 1000000` | 132/132 |
| `.taylorLeaf` 叶 | 6,567，形态均为 `.taylorLeaf box TMParams.empty (by decide)` |
| `.leaf` 叶 | 39,532 |
| 禁词扫描 | 0 `native_decide` / `sorry` / `admit` / 新 `axiom` |
| Name/import 雷区 | 只 import `CertMixed`（不经 `CertG`）；`BBTreeM.leaf` 2 参数、`.taylorLeaf` 3 参数 |

## 3. 构建调度与批次

前 4 个 shard 用串行单目标构建（每 shard 1800 s 上限），随后按编排者
调度改为并行批次：一个 `lake build` 传 4 个目标，Lake 默认并行，无
`-j/-K`；每批前 `memory_pressure`，<55% 降 2、<50% 暂停；目标 shard
的 `{olean,ilean,trace,hash}` 在构建前删除，确保真实重编（日志均出现
`Built ...ShardN`，无缓存假绿）。

串行段（`logs/build_progress.tsv`）：

| shard | rc | 墙钟 s |
|---|---|---|
| 1 | 0 | 875.8 |
| 2 | 0 | 881.9 |
| 3 | 0 | 824.4 |
| 4 | 0 | 827.8 |

批次段（`logs/build_batch_progress.tsv`；4 shards/批）：

| batch | shards | rc | 墙钟 s | 采样峰值 RSS GB | min free % |
|---|---|---|---|---|---|
| 1 | 5-8 | 0 | 1101.9 | 26.4 | 78 |
| 2 | 9-12 | 0 | 1330.6 | 7.4* | 65* |
| 3 | 13-16 | 0 | 445.4 | 21.8 | 67 |
| 4 | 17-20 | 0 | 327.9 | 21.5 | 69 |
| 5 | 21-24 | 0 | 287.4 | 21.8 | 72 |
| 6 | 25-28 | 0 | 343.3 | 21.8 | 73 |
| 7 | 29-32 | 0 | 323.3 | 22.1 | 74 |
| 8 | 33-36 | 0 | 341.6 | 21.9 | 70 |
| 9 | 37-40 | 0 | 354.9 | 21.5 | 68 |
| 10 | 41-44 | 0 | 341.9 | n/a* | n/a* |
| 11 | 45-48 | 0 | 439.8 | 21.9 | 73 |
| 12 | 49-52 | 0 | 389.7 | 22.0 | 72 |
| 13 | 53-56 | 0 | 255.8 | 21.9 | 75 |
| 14 | 57-60 | 0 | 266.7 | 22.0 | 78 |
| 15 | 61-64 | 0 | 185.5 | 22.0 | 78 |
| 16 | 65-68 | 0 | 218.4 | 22.3 | 78 |
| 17 | 69-72 | 0 | 196.3 | 22.1 | 78 |
| 18 | 73-76 | 0 | 212.5 | 21.8 | 78 |
| 19 | 77-80 | 0 | 209.0 | 21.9 | 78 |
| 20 | 81-84 | 0 | 239.9 | 22.2 | 78 |
| 21 | 85-88 | 0 | 219.1 | 21.7 | 78 |
| 22 | 89-92 | 0 | 135.9 | 21.9 | 80 |
| 23 | 93-96 | 0 | 181.0 | 22.1 | 80 |
| 24 | 97-100 | 0 | 217.8 | 22.0 | 80 |
| 25 | 101-104 | 0 | 195.9 | 22.0 | 80 |
| 26 | 105-108 | 0 | 190.3 | 22.1 | 80 |
| 27 | 109-112 | 0 | 197.6 | 21.9 | 80 |
| 28 | 113-116 | 0 | 152.9 | 22.0 | 80 |
| 29 | 117-120 | 0 | 189.3 | 22.2 | 80 |
| 30 | 121-124 | 0 | 231.1 | 22.2 | 80 |
| 31 | 125-128 | 0 | 226.5 | 22.2 | 80 |
| 32 | 129-132 | 0 | 174.8 | 22.4 | 80 |

\* batch 2 与 batch 10 期间编排者两次下调度指令，driver 被 SIGSTOP
以阻止启动下一批；当前 lake 子进程独立跑完，结果由日志与 olean 核验。
batch 2 的峰值/空闲为抽样值；batch 10 无采样值，墙钟取日志文件
birth→mtime（341.9 s）。

时间线：

- 08:04 lane 开始；08:05 求解；08:06 发射；08:07 首个 shard 构建。
- 10:52–11:24 主机内存告警暂停（P3 活跃构建降为 0，oleans 保留）。
- 12:45 最后一个 shard（129-132）绿；12:47 根模块绿；12:48 axioms 核验。
- shard 阶段墙钟 08:07–12:47 = **4h40m**；车道总墙钟 **4h45m**。
- 逐 shard 编译时间合计 33,290.9 s（单核口径 9h15m），4 路并行 + 调度
  把墙钟压进时间盒。

### 3.1 每 shard build 时间表

`tm`/`main` 为该 shard 的叶数；`wall_s` 为该 shard 的真实编译秒数
（串行段取 driver 墙钟，批次段取 lake 的 `Built ... (Ns)`）。

| shard | tm | main | bytes | wall_s |
|---|---|---|---|---|
| 1 | 512 | 0 | 327822 | 876 |
| 2 | 512 | 0 | 333252 | 882 |
| 3 | 512 | 0 | 333092 | 824 |
| 4 | 512 | 0 | 338522 | 828 |
| 5 | 512 | 0 | 334539 | 1065 |
| 6 | 512 | 0 | 339969 | 1085 |
| 7 | 512 | 0 | 339809 | 1085 |
| 8 | 512 | 0 | 345239 | 1098 |
| 9 | 512 | 0 | 334539 | 1298 |
| 10 | 512 | 0 | 339974 | 1310 |
| 11 | 512 | 0 | 339814 | 1311 |
| 12 | 512 | 0 | 345244 | 1327 |
| 13 | 256 | 0 | 165040 | 441 |
| 14 | 32 | 0 | 20557 | 78 |
| 15 | 14 | 0 | 9688 | 49 |
| 16 | 73 | 145 | 144711 | 186 |
| 17 | 12 | 467 | 314238 | 324 |
| 18 | 12 | 467 | 313740 | 322 |
| 19 | 0 | 165 | 108489 | 50 |
| 20 | 0 | 410 | 267980 | 235 |
| 21 | 12 | 474 | 317059 | 284 |
| 22 | 0 | 158 | 103612 | 42 |
| 23 | 0 | 236 | 155805 | 83 |
| 24 | 0 | 410 | 267502 | 205 |
| 25 | 12 | 481 | 321208 | 339 |
| 26 | 0 | 164 | 107286 | 59 |
| 27 | 0 | 233 | 153494 | 102 |
| 28 | 0 | 224 | 147823 | 97 |
| 29 | 0 | 355 | 235358 | 240 |
| 30 | 0 | 373 | 241745 | 245 |
| 31 | 0 | 249 | 163529 | 119 |
| 32 | 0 | 417 | 276255 | 319 |
| 33 | 0 | 257 | 166406 | 137 |
| 34 | 0 | 421 | 274165 | 337 |
| 35 | 0 | 360 | 237568 | 266 |
| 36 | 0 | 367 | 241982 | 274 |
| 37 | 0 | 240 | 160239 | 148 |
| 38 | 0 | 388 | 251153 | 288 |
| 39 | 0 | 256 | 167569 | 156 |
| 40 | 0 | 421 | 277995 | 351 |
| 41 | 0 | 265 | 171420 | 146 |
| 42 | 0 | 427 | 277906 | 337 |
| 43 | 0 | 383 | 252352 | 297 |
| 44 | 0 | 378 | 248874 | 289 |
| 45 | 0 | 243 | 161717 | 160 |
| 46 | 0 | 336 | 220957 | 259 |
| 47 | 0 | 211 | 140487 | 133 |
| 48 | 0 | 477 | 315082 | 434 |
| 49 | 0 | 301 | 201227 | 193 |
| 50 | 0 | 487 | 312923 | 387 |
| 51 | 0 | 365 | 237097 | 249 |
| 52 | 0 | 359 | 231532 | 237 |
| 53 | 0 | 293 | 188051 | 116 |
| 54 | 0 | 491 | 320845 | 252 |
| 55 | 0 | 316 | 204435 | 132 |
| 56 | 0 | 228 | 149273 | 80 |
| 57 | 0 | 402 | 261531 | 197 |
| 58 | 0 | 278 | 182819 | 103 |
| 59 | 0 | 487 | 317369 | 264 |
| 60 | 0 | 366 | 236845 | 165 |
| 61 | 0 | 262 | 171891 | 92 |
| 62 | 0 | 325 | 213815 | 138 |
| 63 | 0 | 387 | 255511 | 183 |
| 64 | 0 | 359 | 233381 | 156 |
| 65 | 0 | 278 | 179815 | 97 |
| 66 | 0 | 443 | 291827 | 216 |
| 67 | 0 | 247 | 160450 | 79 |
| 68 | 0 | 386 | 252052 | 171 |
| 69 | 0 | 412 | 268232 | 194 |
| 70 | 0 | 368 | 243340 | 170 |
| 71 | 0 | 276 | 181584 | 101 |
| 72 | 0 | 330 | 216205 | 139 |
| 73 | 0 | 218 | 144391 | 66 |
| 74 | 0 | 450 | 296305 | 210 |
| 75 | 0 | 300 | 199813 | 119 |
| 76 | 0 | 319 | 208227 | 125 |
| 77 | 0 | 209 | 138253 | 61 |
| 78 | 0 | 455 | 298545 | 206 |
| 79 | 0 | 298 | 197889 | 114 |
| 80 | 0 | 277 | 184599 | 103 |
| 81 | 0 | 362 | 241917 | 180 |
| 82 | 0 | 457 | 295335 | 237 |
| 83 | 0 | 394 | 253683 | 190 |
| 84 | 0 | 358 | 230686 | 158 |
| 85 | 0 | 265 | 172597 | 88 |
| 86 | 0 | 294 | 188579 | 101 |
| 87 | 0 | 226 | 146707 | 67 |
| 88 | 0 | 487 | 317379 | 216 |
| 89 | 0 | 349 | 228113 | 133 |
| 90 | 0 | 278 | 180793 | 96 |
| 91 | 0 | 287 | 186253 | 101 |
| 92 | 0 | 257 | 166445 | 82 |
| 93 | 0 | 364 | 237153 | 160 |
| 94 | 0 | 316 | 205337 | 124 |
| 95 | 0 | 327 | 214839 | 136 |
| 96 | 0 | 387 | 255181 | 178 |
| 97 | 0 | 359 | 233191 | 141 |
| 98 | 0 | 248 | 162899 | 79 |
| 99 | 0 | 475 | 309977 | 215 |
| 100 | 0 | 247 | 160295 | 75 |
| 101 | 0 | 388 | 252923 | 175 |
| 102 | 0 | 367 | 242669 | 165 |
| 103 | 0 | 416 | 270679 | 193 |
| 104 | 0 | 278 | 182895 | 98 |
| 105 | 0 | 297 | 195562 | 110 |
| 106 | 0 | 231 | 151378 | 69 |
| 107 | 0 | 425 | 281510 | 188 |
| 108 | 0 | 319 | 210214 | 124 |
| 109 | 0 | 307 | 201660 | 117 |
| 110 | 0 | 241 | 157756 | 75 |
| 111 | 0 | 431 | 284590 | 195 |
| 112 | 0 | 327 | 214870 | 130 |
| 113 | 0 | 282 | 187654 | 104 |
| 114 | 0 | 364 | 242944 | 150 |
| 115 | 0 | 305 | 197212 | 111 |
| 116 | 0 | 267 | 172172 | 87 |
| 117 | 0 | 390 | 253660 | 178 |
| 118 | 0 | 330 | 213712 | 133 |
| 119 | 0 | 337 | 220264 | 141 |
| 120 | 0 | 398 | 260938 | 187 |
| 121 | 0 | 338 | 220860 | 142 |
| 122 | 0 | 398 | 260858 | 189 |
| 123 | 0 | 443 | 294197 | 228 |
| 124 | 0 | 330 | 216096 | 135 |
| 125 | 0 | 266 | 173468 | 89 |
| 126 | 0 | 470 | 309793 | 224 |
| 127 | 0 | 362 | 237374 | 152 |
| 128 | 0 | 289 | 191424 | 107 |
| 129 | 0 | 372 | 246964 | 172 |
| 130 | 0 | 289 | 191344 | 109 |
| 131 | 0 | 372 | 246784 | 171 |
| 132 | 0 | 336 | 226345 | 151 |

## 4. 根验证（原文）

`logs/build_root.log` 末行：

```
ℹ [8799/8799] Built Kepler.Interval.Cases.C2125338128M (5.3s)
info: Kepler/Interval/Cases/C2125338128M.lean:163:0:
  'Kepler.Interval.Cases.C2125338128M_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
Build completed successfully (8799 jobs).
```

`logs/check_axioms.log`（tm 最密 shard 抽查）：

```
'Kepler.Interval.Cases.C2125338128M_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Interval.Cases.C2125338128M_covers' depends on axioms: [propext, Quot.sound]
'Kepler.Interval.Cases.C2125338128MShard1Covers' depends on axioms: [propext, Quot.sound]
'Kepler.Interval.Cases.C2125338128MShard12Covers' depends on axioms: [propext, Quot.sound]
'Kepler.Interval.Cases.C2125338128MShard13Covers' depends on axioms: [propext, Quot.sound]
```

零 `sorryAx`；根 `_pos` 恰为标准三。

## 5. 失败 / 重试 / 暂停记录

- **无证明失败、无 shard 构建失败、无 retry**。
- 串行 driver 在 Shard4 完成后被编排者改为批量调度而终止；Shard5
  无残留 olean，由 batch 1 真实重编。被终止时的半截日志保留为
  `logs/build_C2125338128M_Shard5_killed_partial.log`（无
  `Build completed` 行，不构成构建结果）。
- batch 2（9-12）、batch 10（41-44）期间 driver 被 SIGSTOP；当前 lake
  子进程均独立完成（日志 `Build completed successfully (8670 jobs)`）。
  batch 10 的 driver 进程在暂停中被系统回收，状态由日志 + 4 个 olean
  人工核验后推进到 44；无重复构建。
- 10:52–11:24 主机内存告警（Pages free ~87 MB、swap 751 MB，其他车道
  并发构建）主动暂停；恢复时 memory_pressure 77%、主仓闸 Shard1 已结束。
  全程 swap 稳定在 751 MB，未增长。

## 6. 复现命令

```sh
# 1) 证书
nice -n 19 /tmp/p4prep/pipeline/tools/bb_arb \
  pipeline/interval/out/cases_prep/prep-2125338128.json \
  --tm --prec 64 --max-nodes 4000000 \
  --cert pipeline/interval/out/p3/2125_tm.cert.json

# 2) 发射
nice -n 19 python3 pipeline/interval/emit_lean.py \
  pipeline/interval/out/cases_prep/prep-2125338128.json \
  pipeline/interval/out/p3/2125_tm.cert.json \
  lean/Kepler/Interval/Cases/C2125338128M.lean \
  --mixed-tm --shard-leaves=512

# 3) shards（一次一个 lake build，4 个目标；默认并行，无 -j/-K）
cd lean
nice -n 19 lake build \
  Kepler.Interval.Cases.C2125338128M.Shard5 \
  Kepler.Interval.Cases.C2125338128M.Shard6 \
  Kepler.Interval.Cases.C2125338128M.Shard7 \
  Kepler.Interval.Cases.C2125338128M.Shard8
# ... 每次 +4，直至 Shard132

# 4) 根 + axioms
nice -n 19 lake build Kepler.Interval.Cases.C2125338128M
nice -n 19 lake env lean ../logs/check_axioms.lean
```

断点续跑：`logs/build_batch_driver.py C2125338128M 132 4 2700` 读取
`logs/batch_state.txt`（最后连续完成 shard）从下一批继续；构建前会删除
目标 shard 的 `{olean,ilean,trace,hash}` 保证真实重编。

## 7. 产物与 md5

根模块 + 132 shards + case JSON + cert 的逐文件 md5 见 `MD5SUMS`
（快照根目录）。关键项：

| 文件 | md5 |
|---|---|
| case JSON `prep-2125338128.json` | 8ea50a8a7dca504b922665d906ee1beb |
| cert `2125_tm.cert.json` | 4b870d5adff8aa930efce26193147b14 |
| root `C2125338128M.lean` | f509182a26e6da5cfc56ca42cc050b2d |
| `emit_lean.py` | 2444df255dbce100ac355764ad9069fc |
| `CertMixed.lean` | 42ff9e93e4068774a952159ee98c2cc7 |

快照 `~/c17_backup/lane_snapshots/prep3/`：

- `DELIVERY.md`, `PROGRESS.md`, `MD5SUMS`
- `lean/Kepler/Interval/Cases/C2125338128M.lean` + `C2125338128M/`
  （Base + 132 Shards）
- `lean/Kepler/Interval/CertMixed.lean`（内核件，provenance）
- `pipeline/emit_lean.py`、`pipeline/build_driver.py`、
  `pipeline/build_batch_driver.py`
- `scerts/2125_tm.cert.json`
- `cases_prep/prep-2125338128.json`
- `logs/`：solve/emit/每批 build/根 build/check axioms、两份进度 TSV、
  `shard_stats.tsv`、`shard_build_times.tsv`
- 未包含：plain 134,539 叶证书（本车道未生成）、`CBench2125M` 202 叶
  样本（在 prep2 快照）、`native_decide` 任何形式。

## 8. 未完成项

- 本记录无未完成项：证书、全树发射、132/132 shard、根 `_pos` 标准三、
  快照均已交付。
- 未做（按分工）：git 操作、`auto_gate.sh`、把 `CertMixed` 并入默认
  构建闭包、plain 134k 叶路线。若要把混合路径并入主链，建议把
  `CertMixed` 加入默认闭包并补纯内核 smoke 定理（沿用 P2 建议）。
- 备注：`CertG` 仍不可重编，本树未 import 它；`CertMixed` olean 在
  本车道 build 前已存在（08:04 暖克隆），构建日志显示 8665–8799 jobs
  的依赖重放，未出现 `CertMixed` 假绿。
