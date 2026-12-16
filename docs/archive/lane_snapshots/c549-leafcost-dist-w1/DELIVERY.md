# DELIVERY.md — c549-leafcost-dist-w1（C549 全案 1,753 叶内核编译成本分布实测）

车道：`c549-leafcost-dist-w1`（用户 2026-11-30 批「P0 测分布 都做」）。
工具链 **Lean 4.36.0**（`lean-toolchain` = `leanprover/lean4:v4.36.0`，Mathlib 436 口径）；
工作区 `/tmp/c549-leafcost-dist-w1/`；**主仓 tracked 零改动**（开工/收工 `git status --porcelain` 空）；
**本车道零落库、无 patch**（纯测量：不改任何数学/证书/kit/search 语义，禁 `native_decide`/`axiom`/`sorry`/`admit`，无 `lake build`）。

> 一句话结论：**每叶成本几乎是一个常数**（30 叶实测 CV **3.7%**，角叶 1125 与均值差 −1.0%）。
> 「角叶 485.75 CPU·s × 1,753 = 236 CPU·h」**不是最坏情形，就是中心估计**；
> 本批条件下实测均值 **558.4 CPU·s ⇒ 271.9 CPU·h**（Bootstrap 95% CI [268.5, 275.6]），
> 口径归一到 pilot 条件（同叶 1125 标定，r=1.137）为 **239.0 CPU·h**；
> 最坏叶外推保守上界 **304.2 CPU·h**（raw）/ **267.4 CPU·h**（归一）。
> 3 槽 wall 模型：**19.9–22.7 h**（12 核有效）～ **29.9–34.0 h**（8 核有效）。

---

## 0. §7.2 口径（开工即钉）

| 项 | 内容 |
|---|---|
| 原命题 | C549：`dihatn_x x1..x6 − 1.893 < 0` 于 `[4, 6.3504]⁶`（HOL ineq `5490182221`）。 |
| 当前方法 | HOL `m_taylor` 均值形式证书：`Kepler.Text.TaylorSecond` + `QitnpeaKit6` 的 `HOL2Jet6` 28 通道 + `errq6` + `pos_of_slack6`；每叶一份独立单文件证书（**92 节点 DAG / 36,890–36,891 行 / 2.32 MB**）。 |
| 原版证明对象/证书单位 | azure `verify_ineq0` 验证时重跑搜索；证书单位 = taylor pass cell（M10 判叶）+ 最宽维中点二分（M19）；`max_depth 200 / max_width 1e-10 / pp=6`。 |
| 本车道测的对象 | **单叶证书的 4.36 岛编译成本**（文件级 elaboration + kernel 全量，单一 `lean` 进程，`/usr/bin/time -l`），不是 kernel-only 重放。 |
| 全案叶数 | **1,753**（`mv2-onebox-pilot-w1` 忠实搜索；本车道逐叶重放复算，见 §2.1）。 |
| 预算/终止 | 本车道为**测量**，无数学终止判定；不产生任何 NO-GO 判词。 |

---

## 1. 方法

### 1.1 发射器参数化（车道侧，零库改动）

- 复用库内 `lean/scripts/qitnpeaemit/emit_leaf_v2.py::Emitter`（与 pilot 同一路径），车道侧驱动
  `work/emit_c549_leaf.py`：输入 `logs/c549_leaves.json` 的**任意叶下标**，发射单叶证书
  （定理名 `c549_leaf_<i>_pass`，文件尾内建 `#print axioms`），并把该叶的**精确有理 slack**
  写入 `meta/leaf_<i>.json`（用于 §2.2 漂移核对）。
- 发射产物与 pilot 角叶证书**逐字节同构**（仅 namespace / 定理名 / docstring 三处不同，见 §2.3）。
- 每叶：**92 节点；36,890–36,891 行；2,316,788–2,324,527 字节**（30/30 一致，节点数由 F549 表达式 DAG 固定）。

### 1.2 岛（island，复制式，0 symlink）

- `/tmp/c549-leafcost-dist-w1/leanroot/Kepler/Text/TaylorSecond/`：
  - 主仓 `.lake` 的 TaylorSecond oleans（267 个）`cp -R` 复制入岛（主仓只读）；
  - `QitnpeaTaylor6.lean`（快照 `qitnpea-hol2-lean-leaf-w1`，sha256 `0ab36628…`）编译入岛；
  - `QitnpeaKit6.lean`（冻结件 `lean/scripts/qitnpeaemit/kit/`，sha256 `aed63e5f…`＝快照副本）编译入岛；
  - `find -type l | wc -l` = **0**（开工/收工双查）。
- `LEAN_PATH = <island root> : /tmp/shard-precompile-436-w2/island/build/lib : <lake env LEAN_PATH>`；
  首个含 `Kepler/` 的 entry = 岛自身（自包含）。
- 一次性资产成本（另计，不摊入每叶）：**Taylor6 6.82 s / 2.84 GB；Kit6 9.92 s / 3.48 GB**（均 rc=0）。

### 1.3 分层抽样（30 叶，种子 20261130）

- **深度**（`work/replay_c549.py` 重放搜索得到，`logs/c549_leaves_depth.json`）：
  S 浅 `≤10`（286 叶）/ M 中 `11–12`（1,388 叶）/ D 深 `≥13`（79 叶；`20–34` 长尾 = 下标 1120–1135）。
- **盒位置**（`n_extreme` = 盒贴外域边界 `[4,6.3504]` 的坐标数）：
  corner `≥5`（380 叶）/ face `3–4`（1,135 叶）/ interior `≤2`（238 叶；搜索无 0 面叶）。
- 配额 S10 / M12 / D8；层内按位置类比例分配 + 每非空层 ≥1；**强制**：pilot 角叶 **1125**、
  最深叶 1124/1125（depth 34）、最浅可发射叶 1747/1750/1751/1752（depth 9）。
- 实际样本：**30 叶，depth 9–34；S 10 / M 12 / D 8；corner 13 / face 14 / interior 3**。
  名单 + 逐叶 box/upper 见 `logs/sample30.json` 与 `Evidence.tsv`（含 `lo`/`hi` 列）。

### 1.4 编译协议（串行，本车道 ≤1 lean）

- 每叶：`source ~/c17_backup/orch_guard.sh` → `guard_wait`
  （lean ≤3 ∧ lean 总 RSS <24 GB ∧ pressure <2 ∧ 非 orphan）
  → `nice -n 19 <lean 4.36.0> -R <island root> -o <olean> <单文件>` → `/usr/bin/time -l`。
- 记录：real / user / sys / maxRSS、rc、error 行数、`#print axioms` 原文。
- 日志：`logs/leaf_<i>.log{,.out,.time}`；逐叶汇总 `Evidence.tsv`。

### 1.5 环境（本批测量在**多车道并发**下完成 —— 口径必读）

- Apple M3 Pro，**12 核**（`hw.ncpu=12`），36 GB。
- 测量窗口 13:35–14:37 内系统 load average **≈ 12–31**（其它车道 2–3 个 lean 并发 + Python 搜索）。
  单片证书编译平均只拿到 **3.4–6.5 核**（pilot 静置态角叶 ≈6.4 核）。
- ⇒ **CPU·s 有系统性负载膨胀**；用**同一叶 1125** 对 pilot 做标定（§4.2）：
  本批 552.52 CPU·s vs pilot 485.75 CPU·s（**r=1.137**；wall ratio 1.281）。
- **本批数据的所有绝对值都应按此口径读**：raw = 本批条件；normalized = pilot 条件。

---

## 2. 关键核对（全部通过）

### 2.1 搜索重放（防发射漂移第一层）

`work/replay_c549.py` 以与 `mv2-onebox-pilot-w1/work/search_c549.py` **相同代码路径**重跑
（同一 `expr.py`/`jet6_v2.py`、同一 F549、同一 M10 判叶 + M19 二分）：

```
leaves=1753 internal=1752 maxdepth=34 time=174.8s
orig leaves=1753
mismatches: lo=0 hi=0 upper=0
```

**1,753 叶 lo/hi/upper 逐叶 0 不一致**。

### 2.2 search upper vs 证书终点（防发射漂移第二层）

`work/check_drift.py`：**30/30 PASS** —— 证书 `leafJet_slackQ` 的**有理文字值逐位等于**
`meta/leaf_<i>.json` 的 slack（`= -(v.hi + sum2q + errq/2)`），且 `float(slack) == -upper`（差 <1e-12）。
原文见 `logs/drift_check.txt`。

### 2.3 角叶复刻

叶 1125 发射体与 pilot `certs/C549CornerLeaf.lean` 逐字节同构：
`diff` 仅 **10 行**（namespace / 定理名 / docstring 段），证书主体 0 差异。

### 2.4 可发射性普查（本车道发现的**既有**缺口，非本车道引入）

`work/check_emittable.py` 对**全部 1,753 叶**检查 emitter 一元盒的 Lean 前提
（`sqrtUnaryBox: 0<I.lo`；`invUnaryBox: 0<I.lo ∨ I.hi<0`；`atnUnaryBox: |t|≤1`；`Ic` 与 `Ib` 两套盒）：

- **3/1,753 叶不可发射（0.17%）**，全部为 `inv` 的 `Ib = roundOut(VB(arg))` 跨零：
  叶 **80**（depth 5）`[-5.78e3, +5.91e3]`、叶 **506**（depth 5）同型、叶 **1677**（depth 4）`[-2.47e4, +2.49e4]`。
- 机理：`jet6_v2.IV.inv()` **无符号前提检查**（跨零区间静默返回 `[1/lo, 1/hi]`），
  而 Lean `invUnaryBox` 要求区间不跨零 ⇒ 发射时 `Or.inr (by norm_num)` 证 `I.hi<0` 失败。
  实测（叶 80 实编）：`error: unsolved goals ⊢ False` + `sorryAx`，rc=1（`logs/leaf_80.log.out`）。
- **含义**：(a) 这 3 叶的证书无法用当前 kit 形态发射，需再二分（每叶 +1 叶 ⇒ 全案 **≥1,756 叶**）；
  (b) 搜索对 `errq` 用了跨零 `Ib` 的 `UB['second']`，**不是合法包围** ⇒ 这 3 叶的 pass 判词
  目前应记 **UNRESOLVED**（非必然假，但未经 sound 包围背书）。
- 处置：本车道**只测量不改语义**；成本样本限制在 1,750 个可发射叶内（见 §6 移交建议）。

---

## 3. 实测结果（30/30 rc=0，30/30 标准三，0 error）

### 3.1 逐叶表（按 CPU·s 升序；wall 受外部负载影响，CPU 为稳健口径）

| idx | depth | class | pos | upper | slack | wall s | user s | sys s | CPU s | RSS GB | rc | err | axioms |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1747 | 9 | S | corner | -0.0354757 | 0.0354757 | 87.85 | 480.30 | 45.08 | 525.38 | 6.92 | 0 | 0 | std3 |
| 1124 | 34 | D | corner | -0.00812732 | 0.00812732 | 97.42 | 493.13 | 36.02 | 529.15 | 6.91 | 0 | 0 | std3 |
| 863 | 10 | S | face | -0.284117 | 0.284117 | 147.29 | 508.99 | 25.19 | 534.18 | 6.92 | 0 | 0 | std3 |
| 1049 | 11 | M | face | -0.0838327 | 0.0838327 | 113.70 | 500.22 | 34.55 | 534.77 | 6.96 | 0 | 0 | std3 |
| 1201 | 11 | M | face | -0.11583 | 0.11583 | 91.46 | 491.80 | 45.80 | 537.60 | 6.95 | 0 | 0 | std3 |
| 1126 | 33 | D | corner | -0.00521581 | 0.00521581 | 89.57 | 492.32 | 49.43 | 541.75 | 6.96 | 0 | 0 | std3 |
| 532 | 12 | M | face | -0.429615 | 0.429615 | 127.84 | 509.81 | 32.82 | 542.63 | 6.95 | 0 | 0 | std3 |
| 488 | 11 | M | face | -0.277698 | 0.277698 | 159.97 | 520.88 | 22.96 | 543.84 | 6.81 | 0 | 0 | std3 |
| 111 | 13 | D | corner | -0.073082 | 0.073082 | 122.03 | 495.41 | 48.57 | 543.98 | 6.94 | 0 | 0 | std3 |
| 180 | 11 | M | face | -0.190851 | 0.190851 | 125.96 | 513.02 | 36.99 | 550.01 | 6.96 | 0 | 0 | std3 |
| 1125 | 34 | D | corner | -9.89701e-05 | 9.89701e-05 | 97.18 | 496.80 | 55.72 | 552.52 | 6.89 | 0 | 0 | std3 |
| 1750 | 9 | S | corner | -0.034483 | 0.034483 | 92.82 | 502.79 | 49.85 | 552.64 | 6.95 | 0 | 0 | std3 |
| 624 | 11 | M | interior | -0.206712 | 0.206712 | 140.01 | 522.00 | 31.08 | 553.08 | 6.93 | 0 | 0 | std3 |
| 1731 | 10 | S | face | -0.193008 | 0.193008 | 91.26 | 505.74 | 47.77 | 553.51 | 6.97 | 0 | 0 | std3 |
| 201 | 11 | M | corner | -0.205112 | 0.205112 | 134.09 | 511.76 | 43.71 | 555.47 | 6.92 | 0 | 0 | std3 |
| 1752 | 9 | S | corner | -0.0936596 | 0.0936596 | 89.90 | 488.38 | 68.26 | 556.64 | 6.89 | 0 | 0 | std3 |
| 332 | 11 | M | face | -0.223136 | 0.223136 | 152.91 | 519.69 | 37.57 | 557.26 | 6.96 | 0 | 0 | std3 |
| 583 | 12 | M | face | -0.604017 | 0.604017 | 136.79 | 518.24 | 40.27 | 558.51 | 6.96 | 0 | 0 | std3 |
| 522 | 13 | D | corner | -0.524611 | 0.524611 | 156.02 | 527.07 | 35.02 | 562.09 | 6.38 | 0 | 0 | std3 |
| 1654 | 10 | S | face | -0.0040356 | 0.0040356 | 97.19 | 518.63 | 44.99 | 563.62 | 6.95 | 0 | 0 | std3 |
| 1751 | 9 | S | corner | -0.034483 | 0.034483 | 91.32 | 497.21 | 68.16 | 565.37 | 6.92 | 0 | 0 | std3 |
| 1140 | 17 | D | face | -0.0554601 | 0.0554601 | 87.22 | 488.43 | 77.10 | 565.53 | 6.96 | 0 | 0 | std3 |
| 502 | 10 | S | interior | -0.214175 | 0.214175 | 156.90 | 534.66 | 37.02 | 571.68 | 6.95 | 0 | 0 | std3 |
| 1133 | 23 | D | corner | -0.0155409 | 0.0155409 | 89.49 | 497.60 | 74.89 | 572.49 | 6.92 | 0 | 0 | std3 |
| 510 | 13 | D | face | -0.556672 | 0.556672 | 137.96 | 529.73 | 43.40 | 573.13 | 6.96 | 0 | 0 | std3 |
| 1045 | 11 | M | interior | -0.258952 | 0.258952 | 125.08 | 520.57 | 53.21 | 573.78 | 6.92 | 0 | 0 | std3 |
| 702 | 11 | M | corner | -0.313832 | 0.313832 | 127.09 | 538.23 | 41.70 | 579.93 | 6.96 | 0 | 0 | std3 |
| 1526 | 10 | S | corner | -0.0277565 | 0.0277565 | 98.94 | 520.49 | 67.27 | 587.76 | 6.96 | 0 | 0 | std3 |
| 1321 | 11 | M | face | -0.339986 | 0.339986 | 99.04 | 520.15 | 67.93 | 588.08 | 6.96 | 0 | 0 | std3 |
| 1255 | 10 | S | face | -0.162209 | 0.162209 | 100.46 | 542.72 | 81.94 | 624.66 | 6.92 | 0 | 0 | std3 |

（`axioms std3` = `[propext, Classical.choice, Quot.sound]`；完整 box 见 `Evidence.tsv` 的 `lo`/`hi` 列。）

### 3.2 分布统计（n=30，全部 rc=0）

| 指标 | min | p10 | median | mean | p90 | max | sd | CV |
|---|---|---|---|---|---|---|---|---|
| **CPU·s** (user+sys) | 525.38 | 534.71 | **556.06** | **558.37** | 580.71 | **624.66** | 20.54 | **3.68%** |
| wall s（受负载污染） | 87.22 | — | 107.08 | 115.49 | 153.22 | 159.97 | 24.76 | 21.4% |
| user s | 480.30 | — | 510.78 | 510.23 | — | 542.72 | 16.19 | 3.17% |
| sys s | 22.96 | — | 45.03 | 48.14 | — | 81.94 | 15.61 | 32.4% |
| maxRSS GB | 6.375 | — | 6.953 | 6.917 | — | 6.968 | 0.10 | 1.4% |

- CPU/wall（并行度）：min 3.40 / median 5.07 / mean 5.05 / max 6.48。
- **按深度**：S（10 叶）563.54 / M（12）556.25 / D（8）555.08（极差 1.5%，浅层略高，方向与 max 叶一致）。
- **按位置**：corner（13）555.78 / face（14）559.10 / interior（3）566.18（极差 1.9%，样本内噪声级）。
- 后分层加权（按 1,753 叶总体层权重）：**558.01 CPU·s**，Bootstrap 95% CI [551.04, 565.85] —— 与未加权均值一致。
- **角叶 1125 = 552.52 CPU·s = 均值 −1.0%**（pilot 同叶 485.75，见 §4.2）。
- **重尾判定：否**。CV 3.68%，p90/median = 1.044，max/median = 1.123；max 为浅叶 1255（depth 10, face，sys 81.94 为最大 sys）。
  成本由**固定的证书骨架**（92 节点 × 28 通道 × `norm_num`，36.9k 行）决定，与盒位置/深度基本无关。

---

## 4. 全案外推

### 4.1 CPU·h（两种口径 + 保守界）

| 口径 | 每叶 CPU·s | 全案 1,753 叶 |
|---|---|---|
| **本批实测均值**（raw） | 558.37 | **271.89 CPU·h**（Bootstrap 95% CI **[268.52, 275.57]**） |
| 后分层加权（raw） | 558.01 | 271.72 CPU·h [268.32, 275.54] |
| 中位数 | 556.06 | 270.77 CPU·h |
| p90 上界 | 580.71 | 282.77 CPU·h |
| **最坏叶（保守上界，raw）** | 624.66 | **304.17 CPU·h** |
| **pilot 条件归一**（r=1.1375） | 490.90 | **239.04 CPU·h** [236.07, 242.27] |
| 归一 + 最坏叶 | 549.18 | 267.39 CPU·h |

对比：现用「角叶 485.75 × 1,753 = **236.47 CPU·h**」。
- 角叶**不是**最坏情形；实测角叶在均值下方 1.0%，分布整体极窄。
- 因此 236 CPU·h 应视为**中心估计**（pilot 条件）；本批条件中心估计为 271.9 CPU·h；
  两口径的差全部来自**负载膨胀**（§4.2），不是叶间差异。

### 4.2 负载标定（同一叶 1125）

| | 本车道（14:15，load≈15） | pilot（12:30） | ratio |
|---|---|---|---|
| CPU·s | **552.52**（496.80+55.72） | **485.75**（427.93+57.82） | **1.1375** |
| wall s | 97.18 | 75.88 | 1.2807 |
| maxRSS GB | 6.894 | 7.415 | 0.930 |

注意：pilot 自身 `.time` 也含 6.74M involuntary context switches（12:30 亦有并发），
所以 485.75 **不是** lab-idle 值；归一后的 239 CPU·h 是「pilot 条件」而非物理下界。
本批 30 叶的 wall 与 CPU 无相关（corr = −0.039），说明膨胀是**窗口级系统负载**而非逐叶波动，
单叶标定（1125）是合理的一阶修正。

### 4.3 3 槽 wall（模型，非实测——本车道纪律 ≤1 lean）

模型：单片证书编译内部并行度 p = CPU/wall。静置态 p≈6.4（pilot）；3 槽并发需求 ≈19.2 线程 > 12 核
⇒ CPU 饱和，总 wall ≈ 总 CPU / 有效核数。

| 有效核数 | raw（271.9 CPU·h） | 归一（239.0 CPU·h） |
|---|---|---|
| 12（理想饱和） | **22.66 h** | **19.92 h** |
| 10 | 27.19 h | 23.90 h |
| 8 | **33.99 h** | **29.88 h** |
| 6 | 45.32 h | 39.84 h |

- 串行（1 槽，实测 wall 均值 115.5 s/叶，raw）：**56.24 h**；归一口径 **43.91 h**。
- **内存**：3 槽 × 6.92 GB = **20.75 GB**（max 20.91 GB）< 24 GB 护栏 ⇒ 3 槽可行但余量仅 3 GB；
  若同时有其它 lane 的 lean，实际可能被 guard 压到 2 槽（2 槽 wall = CPU/有效核数，与槽数无关，见上表）。
- **结论口径**：3 槽 wall = **20–23 h**（12 核有效）到 **30–34 h**（8 核有效）；
  推荐对外报 **≈20–34 h，中心 ≈23 h（raw）/ 20 h（归一）**，并注明是模型值。

### 4.4 不确定性分解

| 来源 | 量级 | 说明 |
|---|---|---|
| 统计（叶间） | ±0.5%（±1.4 CPU·h） | CV 3.68%，Bootstrap 95% CI |
| 负载标定 | ±14% | 1125 单叶标定；窗口负载 12–31 |
| 3 槽模型 | 12→8 有效核 ⇒ ×1.0–1.7 | 非实测，给出区间 |
| 非可发射叶 | +3 叶（+0.17%） | 见 §2.4，成本影响可忽略 |

**最坏情形上界（防意外）**：raw 304.2 CPU·h；归一 267.4 CPU·h。
若只看 CPU·h（推荐口径）：**240–272 CPU·h（中心 240–272），保守上界 304**。

---

## 5. 验收原文（`#print axioms`，30/30 标准三，0 error）

叶 1125（角叶，pilot 对照叶）：
```
'Kepler.Text.TaylorSecond.C549L1125.c549_leaf_1125_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
```
叶 1747（最浅可发射叶，depth 9）：
```
'Kepler.Text.TaylorSecond.C549L1747.c549_leaf_1747_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
```
叶 1124（最深叶之一，depth 34）：
```
'Kepler.Text.TaylorSecond.C549L1124.c549_leaf_1124_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
```
叶 1255（最高成本叶）：
```
'Kepler.Text.TaylorSecond.C549L1255.c549_leaf_1255_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

全样本核对：`axioms_standard3 = 30/30`，`sorryAx = 0`，`native_decide = 0`，`n_errors_total = 0`。
（失败件仅为样本外的叶 80：rc=1 + `sorryAx`，成因见 §2.4，不是证书语义问题。）

---

## 6. UNRESOLVED / 移交

1. **3 叶不可发射（§2.4）** —— 叶 80 / 506 / 1677（均为浅叶，`inv` 的 `Ib` 跨零）。
   - 建议（给编排者/后续车道，**本 lane 未做**）：把一元盒前提写进搜索的**判叶条件**
     （`inv`: `VB` 不跨零；`sqrt`: `VB.lo>0`；`atn`: `|VB|≤1`），不满足则继续二分。
     预期全案叶数 **1,753 → ≥1,756**（成本影响 +0.17%）。
   - 这 3 叶的搜索 pass 判词应记 **UNRESOLVED**（errq 的 `UB['second']` 非合法包围），
     不是数学否定；重二分后需重跑 `check_emittable` + 发射。
2. **3 槽 wall 是模型值**（本车道纪律 ≤1 lean，未做并发实测）。若需精确值，
   建议编排者在空闲窗口做 3 叶并发标定（同 1125/1124/1747），一次约 3 min。
3. **pilot 自身也非静置态**（6.74M involuntary ctx switches）。绝对「物理下界」未测；
   本报告一律用「pilot 条件」而非「idle」措辞。
4. **未测**：`Kepler.Text.TaylorSecond.*` 依赖 olean 的构建成本（已计入一次性资产 16.7 s，
   不随叶数增长）；`#print axioms` 的占比未单独剥离（含在每叶测量内）。
5. **过程事件（透明记录）**：编译循环在 29/30 时被平台 SIGKILL（非本车道判定，见
   `logs/leaf_1752.log` 的两条 compiling 行），叶 1752 由本车道立即重跑并 rc=0
   （`.time`/`.out` 均为重跑那次，0 残留 lean，orphan 自检通过）。该叶测量不受影响。
6. 本车道**无 patch、零落库**；`docs/priority-queue.md` 的更新属于编排者动作。

---

## 7. 证据清单

- `Evidence.tsv`：30 叶逐叶 index/depth/class/pos/nodes/lines/bytes/upper/slack/wall/user/sys/CPU/RSS/rc/errors/axioms/lo/hi。
- `logs/leaf_<i>.log{,.out,.time}`：30 叶编译日志原文（另含样本外叶 80 的 rc=1 失败件）。
- `logs/stats_summary.json`：统计/标定/外推的机器可读版。
- `logs/sample30.json`（样本+层定义）、`logs/c549_leaves_depth.json`（1,753 叶 depth/n_extreme）、
  `logs/emittable_all.json`（3 叶不可发射清单）、`logs/drift_check.txt`（30/30 PASS）、`logs/table.md`。
- `work/*.py|*.sh`：发射器驱动 / 重放 / 抽样 / 可发射性 / 编译 / 汇总脚本（车道侧，零库改动）。
- `SHA256SUMS`（0 symlink）。

---

## 8. 复测命令

```bash
cd /tmp/c549-leafcost-dist-w1
bash work/setup_island.sh                      # 岛（一次性，~17 s 编译）
python3 -I work/replay_c549.py                 # 重放 1,753 叶（~175 s）
python3 -I work/check_emittable.py --all       # 可发射性普查（~102 s）
python3 -I work/sample_leaves_emit.py          # 30 叶分层样本（种子 20261130）
python3 -I work/emit_c549_leaf.py --index <i> \
  --leaves ~/c17_backup/lane_snapshots/mv2-onebox-pilot-w1/logs/c549_leaves.json \
  --out leanroot/Kepler/Text/TaylorSecond/C549Leaf_<i>.lean --meta meta/leaf_<i>.json
bash work/compile_all.sh                       # 串行编译（guard_wait，≤1 lean）
python3 -I work/collect_evidence.py && python3 -I work/analyze.py
python3 -I work/check_drift.py                 # upper vs slack（30/30）
```
