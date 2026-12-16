# DELIVERY — `certshard-code-shape-w1`（2026-11-21）

> 研究/小原型车道，**不落库**。主仓 tracked 零改动；585 公理面未动。
> 完整证据：`REPORT.md`、`data/measurements.csv`、`data/recovery_timings*.csv`、
> `prototype/`、`logs/`。

## 判词

**GO（条件式）— 推荐包 C1+C2+C3：median Pent 1.237×，p90 1.205×，HexR 1.298×（含 C4，C4 中性）。**

- **实测收益（median Pent 分片 `Pent/K100`，101.17 → 81.81 user-s）：
  1.237×（−19.1%）**，同语义、同陈述形状、`native_decide` RC=0。
  三项改动：C1 `ExcessAt` 单趟融合；C2 `buildBuckets` 排序/分组；C3 >15 顶点
  候选前置剪枝。
- **p90 实测（floor-p90 `QuadR/K071`）**：baseline 1,356.67 user-s →
  **C1+C2+C3 1,125.92 user-s = 1.2049×**，RC=0（含 C4 为 1,129.07，C4 中性）。
- **HexR root 5（主导家族）**：2,386.78 → **1,839.07 user-s = 1.2978×**，
  RC=0；[EST] 1,095 个 HexR 根按此比例可省 **~170 h**。
  **C4 归因已闭合**：Pent 全 loop +0.8%、p90 C1+C2+C3 1,125.92 vs 含 C4
  1,129.07 ⇒ **C4 中性/略负，推荐包 = C1+C2+C3**。HexR 1.298× 含 C4；按 C4
  中性预计 C1+C2+C3-only ≥1.298× [EST]。
- 没有发现需要改陈述/改公理数量的路线；全部候选是 **DEF-FIX**。

## 候选表（按实测份额）

| ID | 改法 | 实测收益 | 同语义证明义务 | 信任影响 | 建议 |
|---|---|---|---|---|---|
| C1 | `ExcessAt`：4 遍 per-vertex 扫描 → 1 趟（早退） | squander −30.8%；next_tame −9.4%；K100 总计约 −7–8% | `vstatsGo` ↔ `finalVertex/tri/quad/except`（~50–100 行） | 无（body 等价） | **GO** |
| C2 | `buildBuckets`：线性 `insertBucket` → 按 key 稳定排序 + 分组 | 9.36 s → 1.09 s（8.6×）；K100 −8.2% | `lookup` 逐 key 相等（mergeSort stable + group；~150–300 行） | 无 | **GO**（AFP 原版用 Trie 背书） |
| C3 | `generatePolygonTame`：先剪 `countVertices + added > 15` | 11.0% 候选可跳过构造；K100 −3.7% | `subdivFace` count 递推 + `tame10ub` 展开（~100 行） | 无 | **GO** |
| C4 | `ExcessTable`/`tame11b` 改 `zip vertices faceListAt` | sample 级 squander −33.5% / next_tame −16.8%，**全 loop 82.44 vs 81.81（+0.8%）**；0 mismatch | zip 逐位置等同 `facesAt` | 无 | **NO-GO（全 loop）** |
| C5 | 融合 `splitFace` 的 4 遍 `replacefacesAt` | **−19%（更慢）**，0 mismatch | — | 无 | **NO-GO** |
| C6 | `@[specialize] loop` | −0.7%（噪声） | 无 | 无 | **NO-GO** |
| C7 | `tame11b` degree/except 单趟融合 | 0% | — | 无 | **NO-GO**（单独做） |
| C8 | 移植 AFP `enumTab` iarray 缓存 | enum 仅占 1.2% | — | 无 | 不做 |
| C9 | 紧凑数据表示 | import 仅 0.68 s；RSS 地板 | — | manifest 重钉 | 不做 |

## 实测节省（Pent/K100，50 roots，fuel 50M）

| 变体 | user-s | 倍数 |
|---|---|---|
| baseline | 101.17 | 1.000× |
| C1+C2 | 87.72 | 1.153× |
| C1+C2+C3 | **81.81** | **1.237×** |
| C1+C2+C3+C4（p90 QuadR/K071） | 1,129.07 | **1.2016×**（baseline 1,356.67） |
| C1+C2+C3+C4（HexR root 5） | 1,839.07 | **1.2978×**（baseline 2,386.78） |

计时环境：本车道 1 lean + wt1 车道 `PentR2/K015` 编译（1 lean），pressure 1；
user+sys 为主。原始日志 `logs/ablation_*.log`、`logs/probe_combined2_K100.err`。

## 关键份额（实测，不猜）

- `--profile`：分片时间 **~99.9% = interpretation**（IR 解释器）；import 0.68 s，
  elaboration/typechecking <5 ms。
- K100：枚举 88%、`buildBuckets` 10.6%、final 路径 1.4%。
- 枚举内：`subdivFace` 38.8%、`polysizes/squander` 28%（其中 `ExcessTable` 占
  squander 的 ~85%）、`notame` 15.9%、duplicate-edge filter 9.8%、
  indexToVertexList 4.4%、enum 1.2%。
- `ExcessNotAtRec` 递归 ≤7 次/图，**不是**瓶颈；瓶颈是 per-vertex 的 4 遍扫描。

## 是否建议发施工车道

**建议发，但按条件式拆两段：**

1. **C1+C3**（证明面小、消费者少；预计 Pent 类 −11–12%）；
2. **C2**（证明面中等；固定费 −8.3 s/文件，对 1-root/5-root 小分片绝对收益最大）；
3. **先跑 C4 原型**（`prototype/bench_facelist.lean`）；若 C4 成立，p90 才过 1.2×，
   再把 C4 并入同一 DEF-FIX 提案。若不成立，本车道按 **PARTIAL** 收线，不烧
   Day-2/3 施工。

施工时必须走 `docs/def-fix-charters/`：等价性证明 + 受影响 shard 重编译 +
编排者亲跑 `#print axioms Kepler.the_kepler_conjecture_e2e`（标准三 ∪ 585）。
最大工程量不是数学，是 `Kepler/Graphs/ScoreProps.lean` 中展开 `ExcessAt`/
`ExcessTable`/`buildBuckets` 的引理重写（估 10–30 条）。

## UNRESOLVED / 诚实账

- **Hex 首次计时（已闭合 2 个）**：主仓 `.lake` **缺 `HexTop.olean`**；岛协议单编
  `HexTop.olean` 花 **1,072.92 s / 20.71 GB maxRSS / 295 MB olean**。计时：
  **HexR root 5 = 2,389.82 s（39.8 min）/ 2,386.78 user-s**；
  **Hex root 100 = 5.58 s / 4.49 user-s**。⇒ HexR（219 文件 / 1,095 根）是绝对
  大头，[EST] 全基座 replay ~770 h（1 根外推，方差未测）。**HexR root 5 fast：
  1,839.07 user-s = 1.2978×**（含 C4）。
- **p90 归因已闭合**：`QuadR/K071` C1+C2+C3 = **1,125.92 user-s（1.2049×）**；
  含 C4 = 1,129.07（C4 中性/略负）。**推荐包 = C1+C2+C3**。
  `QuadR/K051`（2.6 s 小分片）fast 无净收益（1.97 vs 1.99 user-s）。
- **C4 已判 NO-GO**：sample 级快，全 loop 中性/略负。
- **HexR 的 1.298× 含 C4**；C1+C2+C3-only 未在 HexR 上单测 [EST ≥1.298×]。
- **HexR 根间方差**：只测 1 个根；`~770 h` 是外推 [EST]，不是实测。
- **p90 最近秩是 `QuadR/K066`（1,476.63 s）**，fast 对照跑的是 floor-p90
  `QuadR/K071`；K066 未跑。
- 原型文件同时包含新旧 defs，真实 DEF-FIX 的 codegen 收益未单独测（保守下界）。
- `ScoreProps.lean` 重写量未逐条清点（估 10–30 条）。
