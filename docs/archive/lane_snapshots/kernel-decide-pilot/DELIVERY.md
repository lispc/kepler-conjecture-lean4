# kernel-decide-pilot — 纯测量交付

**一句话结论：`native_decide` → vanilla `decide` 在语义上成立（不引入新公理），
但在成本上不可行：单 shard ≈ 18–20 h（plain `decide`）/ 7.6–11.2 h（`decide +kernel`
最省路径），585 条 `_shard_*` 全量 ≈ **5,500–11,100 核时**，判 **INFEASIBLE**。

测量日期 2026-11-06，开工时仓库 HEAD `33821f6f`，Lean `v4.32.2`，macOS arm64 / 12 核 / 36 GB。
主仓 tracked 文件零改动。测量期间 HEAD 被**另一车道**推进到 `38c46b52`
（`lean/Kepler/Assembly.lean`，岛协议落库，非本车道）；已核验本测量的全部输入
（`CertCheck` / `Worklist` / `CertData.HexTop` / `ArchiveData.{Hex,Pent}` /
`TameEnum` / `Generator` / `GoodListDefs`）在 `33821f6f..38c46b52` 之间**无 diff**，
测量口径不受影响。

---

## 0. 协议与命令（写清用哪条）

`lake env` 只能在主仓（有 lakefile 的目录）里跑，所以采用工单允许的变体：在主仓
**只读地**捕获一次 `LEAN_PATH`，之后所有编译都在 `/tmp/kdpilot/` 里用裸 `lean` 执行，
cwd 不落在主仓，`.lake` 只读不写：

```sh
# 1) 捕获环境（主仓，只读，0.6 s）
cd ~/repos/kepler-conjecture-lean4/lean && lake env printenv LEAN_PATH > /tmp/kdpilot/LEAN_PATH.txt
# 2) native 侧（= native_decide 的编译执行成本）
cd /tmp/kdpilot && /usr/bin/time -p env LEAN_PATH="$(cat LEAN_PATH.txt)" \
  nice -n 19 lean native_shard.lean
# 3) 内核侧（工单指定的 -o 形式）
cd /tmp/kdpilot && /usr/bin/time -p env LEAN_PATH="$(cat LEAN_PATH.txt)" nice -n 19 \
  perl -e 'alarm(shift); exec(@ARGV)' 1800 \
  lean -o Kepler/Graphs/CertShards/Hex/K071.olean Kepler/Graphs/CertShards/Hex/K071.lean
```

- macOS 无 `timeout(1)`，用 `perl -e 'alarm(shift); exec(@ARGV)' <秒>` 做看门狗（SIGALRM）。
- 并发恒为 1 个 Lean 进程；每次 `nice -n 19`。
- 内核侧文件统一加 `set_option maxRecDepth 1000000` + `set_option maxHeartbeats 0`
  （不加 `maxHeartbeats 0` 会在默认 200000 心跳处直接 "maximum heartbeats exceeded"，
  那是另一条假阴性，与本测量无关）。
- **机器有噪声**：期间另有车道的 `lake build` 与多个 lean 在跑（load 3–6 / 12 核，
  有一次并发 lean RSS 11 GB）。所有墙钟如受影响只会偏慢，结论有 ≥4.5× 余量，不翻盘。

## 1. 基线：native 侧多快（编译执行，`#eval`）

| 对象 | 墙钟 | 说明 |
|---|---|---|
| 仅 import（CertCheck+HexTop+Worklist） | 1.54 s | 大 olean 是 mmap 懒加载，只有 1.5 s |
| 根 j=7100，fuel 4e6（真实 shard 表达式） | 5.84 s | 净 4.30 s；该根 1011 次 pop |
| 根 j=7100，fuel 100 / 1000 | 5.46 / 5.99 s | 净 3.92 / 4.45 s ⇒ 边际 **0.59 ms/pop** |
| **K071 全 shard（100 根，fuel 4e6）** | **108.96 s** | user 105.99 / sys 2.18，结果 `true` |

固定成本 ≈ 3.9 s 是 `buildBuckets HexData`（每个 `#eval` 付一次），不是 per-root 成本。

**pop 数实测**（`loopCount`，仅作测量仪器，语义与 `Kepler.Graphs.loop` 逐行一致，
不参与任何证明）：K071 全 shard = **653,824 pops**；抽样单根 7100=1011、7150=7862、
7199=3690（根间差 8 倍，不能拿单根乘 100）。

## 2. 内核侧单点测量（`native_decide` 换 vanilla `decide`）

先做小规模定率（用 fuel 截断构造**真**命题：fuel 不足时 `loop` 返回 `none`，
所以 `loop … k [x] = none` 对任意 k ≤ 所需 pop 数都为真，且强制内核精确做 k 次 pop）：

| 探测 | 墙钟 | 边际 |
|---|---|---|
| j=7100 fuel 100（`decide`） | 9.93 s / 11.45 s（两次） | — |
| j=7100 fuel 1000（`decide`） | 111.11 s | (111.11−9.93)/900 = **112.4 ms/pop** |
| j=7100 fuel 100 / 1000（`decide +kernel`） | 6.63 / 61.89 s | **61.4 ms/pop**（纯内核） |
| j=7150 fuel 500 / 2000（`decide +kernel`） | 17.44 / 80.62 s | **42.1 ms/pop**（第二个根） |

⇒ 纯内核 **42–61 ms/pop**；vanilla `decide`（meta whnf + 内核复核）≈ **99–112 ms/pop**。
对照 native 的 0.59 ms/pop（j=7100）：**内核/编译 ≈ 100–190×**（越便宜的根比值越大，
j=7150 达 ~400×）。所以"用 native 时间乘一个固定比值"会**低估**，用 pop 数×内核单价更稳。

**公理面（这是本测量唯一的"好消息"）**

- `theorem kprobe_100_ax : loop … 100 [HexFrontier[7100]!] = none := by decide`
  → `#print axioms` = `[propext, Classical.choice, Quot.sound]`（标准三，**无**
  `sorryAx`、**无** `Lean.ofReduceBool`）。
- **shard 原形状**、只留 1 根：
  `(List.range' 7100 1).all (fun j => decide (loop … 4000000 [HexFrontier[j]!] = some true)) = true := by decide`
  → 101.56 s，`#print axioms` = 标准三。
  ⇒ 陈述完全不改、数据完全不改，vanilla `decide` 就能闭合，且不留新公理。
  **技术可行，纯成本问题。**

**全 shard 尝试（工单第 2 步，硬上限 30 min）**

- 结果：**未完成**。记 `>1800 s`（按工单口径）。
- 实况：跑到 **376 s** 时 RSS **14.8 GB**、系统 free pages 仅 6,312（≈98 MB），
  机器开始挤压其它车道；我按止损原则 SIGKILL（记录在
  `logs/K071_vanilla_decide.observer.txt`），未产出 olean、无任何诊断输出。
- 为什么 376 s 就够定性：RSS 以 ≈39 MB/s 线性增长（1.8 GB@5 s → 4.5 GB@49 s →
  14.4 GB@345 s），按实测 19 h 的 shard 工作量外推需要 **~TB 级内存**。
  **这条路线不只是慢，是单进程内存装不下**；18–20 h/shard 本身还只是"若能跑完"的下界。

## 3. 规模换算（实测单 shard × 585）

用 **653,824 pops** × 实测单价：

| 路径 | ms/pop | K071 单 shard | × 585 条 `_shard_*` |
|---|---|---|---|
| vanilla `decide` | 98.9–112.4 | 64,700–73,500 s = **18.0–20.4 h** | **10,500–11,900 核时** |
| `decide +kernel`（最省） | 42.1–61.4 | 27,500–40,100 s = **7.6–11.2 h** | **4,450–6,550 核时** |

交叉校验：native 全量 = 585 × 109 s = **17.7 核时**；内核/native ≈ 300–630×，
与上表 4,450–11,900 核时一致（同一数量级，互相印证）。

再加 23 条 `goodList*`（第 4 步实测，量级远小于 585，可忽略但不算 0）：
至少 `>601 s/条` ⇒ ≥4 核时，按 100 图切片率外推约 2–6 核时。

**总计：约 5,500–11,100 核时。**

## 4. 便宜对照：23 条 `goodList*`

| 对象 | native | 内核 |
|---|---|---|
| `PentData.take 1000).all goodListB`（= `goodListPent00` 原文） | 7.68 s | `decide` **>902 s**（900 s 上限杀掉）；`decide +kernel` **>601 s**（600 s 上限杀掉，601 s 里只有 288 s CPU ⇒ 内存/GC 瓶颈） |
| `PentData.take 100`（1/10 切片） | 6.75 s | `decide +kernel` **24.96 s**，`#print axioms` = `[propext, Quot.sound]` |

**工单假设"23 条 goodList 可能秒级内核闭合"被证伪**：100 图 25 s 可以，1000 图（现有
shard 粒度）**15 分钟都不够**，且 100→1000 是超线性（10× 工作量换来 >24× 时间）。

但注意一个可操作的边角：23 × 1000 = 23,000 图，若按 **100 图**重切（230 片 × 25 s）
≈ **1.6 核时**（乐观；把超线性打 5 折算 ≤8 核时）。这属于**改分片粒度 = 施工**，
不在本测量范围，且需新生成 230 个文件，**未实测，标 UNRESOLVED**。

## 5. 判据

- 阈值：`FEASIBLE ≤100 核时` / `MARGINAL 100–1000` / `INFEASIBLE >1000`。
- 实测：585 条 shard = **4,450–11,900 核时**（最省路径也要 4.5× 阈值）。
- **判定：INFEASIBLE**（4.5–12× 超阈；且是内存不可行，不只是时间不可行）。

**这条终局路线现在能不能排：不能。** 建议继续挂 `native_decide` 债务，或在语义侧
（可验证检查器 + 更小证书，把 653,824 pops/100 根的搜索换成一次小检查）另找出口；
"全量 vanilla 化"不是一条可排期的路线。

## 6. 未做 / 明确不做

- 未做全量证书农场、未 `lake build`、未 `auto_gate.sh`、未跑地图仪器。
- 未改任何函数/数据/陈述；`loopCount` 只出现在测量文件里，且只用于数 pop。
- 未测 Tri/Quad/Pent 的 `_shard_*`（口径假定与 Hex 同构：同样 100 根 × fuel 4e6）。
  若某些 seed 的分片显著更小，结论有被稀释的可能，但 4.5× 的余量足以吸收。
- `_top_*` / `*_archive_pre` 那 16 条未单独测（它们求值的是 top 表而非 worklist，
  量级只会更小，不改变判定）。

## 7. 复现清单

`TIMING.tsv`（全部 21 行原始数据）、`logs/`（每条命令的 `/usr/bin/time -p` 输出）、
`*.lean`（native 探针、内核探针、shard 形状 1 根探针、`loopCount` 仪器）、
`Kepler/Graphs/CertShards/Hex/K071.lean`（vanilla `decide` 版，唯一改动是
`native_decide` → `decide` + 两个 `set_option`）。
