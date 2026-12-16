# DELIVERY — `proof-share-irreducible-pilot-w1`

> 车道：`proof-share-irreducible-pilot-w1`（2026-12-01；Lean pilot；1 张 T11 叶）。
> 目标：验证「证明项共享 + `@[irreducible]` 检查器定义」能否压掉内核 zeta 重算与 olean 体积。
> 对象：`Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0`（149 节点，源 13,421 B）。
> 主仓 tracked 零改动；零 `lake build`；零新增 `axiom/sorry/admit/native_decide`；
> 不改陈述/定义。工具链 Lean 4.32.2（池 = 主仓 `.lake` 的 APFS 克隆，0 symlink）。

---

## §0 判词

**FAIL（两个杠杆均无效；限定对象：`T11Pilot/Leaf0`、Lean 4.32.2、证明侧改动）。**

- **证明项共享**：叶内唯一可共享的证明块（4 条边界 `norm_num` 证明，338,752 B =
  olean 的 28.8%）**实测压不掉**（提成 `rfl` 投影引理后 olean **+10,112 B**，kernel/wall 不变）；
  `leafCheck` 的证明项只有 **5,248 B = olean 的 0.45%**，无共享空间；检查器内部的
  `let`-绑定中间量（`dVB/dPB`）在 kernel 里**没有记忆化**，唯一真共享手段（字面量定理）
  被其 **~250 位未 round 中间量**的等式检查卡死在 `max recursion depth`（无法编译）。
- **`@[irreducible]`**：**内核不读 reducibility hints**，`decide +kernel` 13.2 s 一分不少
  （实测 13.8 s vs 基线 13.3–14.2 s，同一噪声带）；olean 不变。它只会在 **elaborator** 侧
  制造破坏面：`cert` 一旦 irreducible，`rfl : cert.lo = leafLo` 与 `target_pos` 的
  默认透明度 defeq 全部断掉；`opaque`（唯一内核级不透明）直接杀死 `decide`。
- **有价值的正面产物 = 解剖**：13.2 s 内核时间的 **99.5% 在 42 个导数通道**（value-only
  同 DAG 只 71 ms；形状+box 19 ms；Fold 遍历 4 ms），成本高度集中在 sqrt/inv/atan 链
  （单节点 sqrt idx71 = +2.82 s、atan idx98 = +1.81 s、idx126–149 块 = +5.6 s）。
  这为 `certkit-pilot-w1` 指明了真正杠杆：**检查器表示/定义**（DEF-FIX），不是证明项/opacity。

> 说明：判词只限定上述两个杠杆与上述对象；**不**判数学路线、不判 T11 分量表、
> 不判 SegKit/CertKit 设计。按 AGENTS §7.2，这不构成任何 NO-GO 外推。

### §0.1 交付物清单（快照 `~/c17_backup/lane_snapshots/proof-share-irreducible-pilot-w1/`）

| 文件 | 说明 |
|---|---|
| `DELIVERY.md` / `EVIDENCE.md` | 本文件 / 命令+RC+wall/kernel/olean/RSS+`#print axioms` 原文+池三查 |
| `src/` | 47 个变体/探针源（全在 `/tmp` 车道，非主仓）：4 个 Leaf0 臂 + 解剖变体 + 探针 |
| `work/` | `env432.sh` / `compile432.sh` / `run_2x2_interleaved.sh` / 解剖与生成脚本 / 提取数据 |
| `logs/` | 190 个日志（每次编译的 `.time` / `.out` / rc 行，含 12 次 2×2 交错轮） |
| `SHA256SUMS` | 全部文件逐字节校验（0 symlink） |
| `patch.diff` | **无**：主仓 tracked 零改动（本车道只读主仓；全部源码改动在 `/tmp` 的副本里） |

---

## §1 基线（实测）

| 指标 | 基线值 | 命令/来源 |
|---|---:|---|
| wall | **19.45 s**（profile 轮 18.6 s） | `logs/base1`, `logs/base_profile` |
| kernel（`--profile` type checking） | **13.3–14.2 s** | `logs/base_profile.time`, 2×2 |
| import | 3.1 s | 同上 |
| elaboration | 150 ms | 同上 |
| norm_num | 141 ms | 同上 |
| olean | **1,176,008 B** | `stat -f %z` |
| 源 | **13,421 B** | `wc -c` |
| RSS | **7.56 GB** | `/usr/bin/time -l` |
| 公理面 | leafCheck `[propext]` / leafShape `[propext]` / target_pos 标准三 | `#print axioms` 原文 |

---

## §2 2×2 汇总（share × irreducible，3 次冷编/格，交错轮次）

（数值为 3 次运行的 min–中位–max；完整逐次见 `logs/2x2_summary.txt`。）

| 格 | share | irreducible | wall (s) | kernel (s) | olean (B) | 源 (B) | RSS (GB) |
|---|---|---:|---:|---:|---:|---:|---:|
| A | 否 | 否 | 18.50 / **18.76** / 18.99 | 13.7 / **13.8** / 14.2 | 1,176,008 | 13,421 | 7.557–7.560 |
| B | 是 | 否 | 18.34 / **18.63** / 19.45 | 13.7 / **14.0** / 14.7 | 1,186,120（+0.86%） | 13,733 | 7.557–7.560 |
| C | 否 | 是 | 18.73 / **18.95** / 19.57 | 13.8 / **13.9** / 14.3 | 1,176,368（+0.03%） | 13,732 | 7.556–7.559 |
| D | 是 | 是 | 18.33 / **18.59** / 18.70 | 13.6 / **13.9** / 13.9 | 1,186,440（+0.89%） | 14,045 | 7.557–7.559 |

> 四格 kernel 中位差 ≤0.2 s（<1.5%），wall 中位差 ≤0.4 s（<2%）——**全部在噪声带内，
> 没有任何一格优于基线**。B/D 的 olean 各 +10,112 B（4 条 `rfl` 引理）；
> C/D 的 olean 另 +360/+320 B（两条 `attribute` 的元数据）；C 的源 +311 B、D +624 B。
> 结论：**share 不压 kernel/olean（olearn 反而变差），irreducible 完全中性**。

---

## §3 共享子 DAG 清单（解剖产出；file:line + 实测计数/字节）

| # | 共享子 DAG | 出现次数 / 字节 | 可提成 lemma？ | 实测结果 |
|---|---|---|---|---|
| 1 | `cert.lo/hi/cq/wq` 的 24 个 `toQ` 端点事实 | 4 条边界定理共用 60 次（lo 2×, cq 4×, hi 2×, wq 2× ×6 坐标） | 只在 `norm_num` 目标层面；`=` 形式在 4.32 的 `![...]`/`Vector` 强转上不可写 | **BLOCKED（前端）**：`ProbeVal.lean` `↑(![...] 2).n = …` unsolved |
| 2 | 4 条边界定理的 `norm_num` 证明项 | 338,752 B olean（28.8%）/ 24 目标；单条 ≈164 KB（`MicroBase` 991,792 − `V1Data` 827,392） | 用 `rfl` 投影引理 + 小 simp 集试过（`Leaf0Share1`） | **olearn +10,112 B（更差）**；kernel/wall 不变 |
| 3 | `leafCheck` 证明项 | 5,248 B olean（0.45%） | 否（`of_decide_eq_true rfl`） | 无共享空间 |
| 4 | `leafShape` 证明项 | 3,416 B olean（0.29%） | 否（`decide +kernel`） | 无 |
| 5 | `dMul/dInv/dSqrt/dAtan` 的 `let` 绑定 `VA/VB/PA/PB/UF/US` | 每个 Hessian 入口重算 1 次 ×36 入口（每个 mul/sqrt/inv/atan 节点） | 字面量定理 + 参数化引理（`dSqrt_e_body`） | **BLOCKED（字面量）**：未 round 中间量 ~250 位；`VB_lit := rfl` → `maximum recursion depth`（`maxRecDepth=10^6` 亦然）；同字面量单独 `#check` 通过 |
| 6 | 跨节点 `dVB/dPB` | 本叶 root 依赖锥 = **149/149**，无死节点；每节点的 `dVB` 只被本节点 Hessian 用 | 否（无重复消费者） | 无 |
| 7 | `AlignP` 的 149 条 `hstp*`（函数级 shape fold） | 已有（`F7881254908`/`AlignP.lean`），跨 110 叶共享 | 已做（非本车道） | 与本叶数值 checker 正交 |

**结论**：本叶不存在“同一个大子项在证明项里出现 N 次”的可共享 DAG；真正的重复发生在
**内核归约的定义内部**（`let` × 36 Hessian 入口），只能通过**改定义**（round/参数化）或
**换 checker**（直接传播 infl）来共享 —— 见 §5。

---

## §4 两杠杆的机制结论（带实测）

### A. 证明项共享
- 叶级：唯一可动的证明块 = 边界 `norm_num`（28.8% olean），**无收益**（+0.86% olean）。
- 检查器级：`decide +kernel` 的证明项 = 5 KB；13.2 s 是**内核重放**，不是证明项大小。
  想让内核少算，只能让**被重放的表达式**在定义上更便宜（DEF-FIX/新 checker），
  或者让中间结果变成 opaque 常量 —— 后者被 250 位字面量卡死（§3 #5）。
- 微基准（真实 idx71 `dSqrt` 节点，36 个 Hessian 入口）：naive `rfl` 臂 **1.44 s kernel
  / 328,760 B olean**（40 ms/入口）；shared 臂不可编译（字面量阻塞）。即“共享的潜在
  倍数 ~6×（每入口 98 个 QR.mul 重算 vs 16 个）”存在，但**表示代价先爆炸**。

### B. `@[irreducible]`
- `attribute [local irreducible] checkNLI6 evalStep Fold …` → `decide +kernel` rc=0，
  kernel 13.8 s（基线 13.3–14.2），**零收益**（内核忽略 reducibility）。
- `cert` 加 irreducible → `rfl : cert.lo = leafLo` 断（elaborator 看不见投影）；
  `target_pos` 也断（`leafB` 的盒 vs `ctxC.D` 的默认透明度 defeq）。
- `opaque` → `rfl`/`decide` 全断（唯一内核级不透明，不能用于“冻结”检查器计算）。
- olean：不变（定义体照存）。

---

## §5 DEF-FIX 边界

| 改动 | 语义 | 归类 | 本车道是否做 |
|---|---|---|---|
| `attribute [local irreducible]`（checker/data） | 不变（只是前端 hint） | 无需 SF/DEF-FIX | 做了（实测无效 + 破坏面） |
| `opaque` checker | 变（checker 不可归约，`decide` 死） | 不可用 | 只做破坏面记录 |
| 把 `dMul/dInv/dSqrt/dAtan` 改成接收预计算 `VB/PB`（或先 `roundQI` 中间量） | **变**（checker 定义变；陈述不变） | **DEF-FIX**（需 charter） | **不做**（工单红线：不改定义） |
| 新 checker：直接传播终端 `infl` 界（不物化 42 导数通道） | 变（新 checker + soundness 定理） | 新 checker（certkit 域） | 不做；给出测量依据 |

**可复算下界（本次实测）**：`checkNLI6` 的 13.2 s 中，非算术部分 = pre 19.4 ms +
Fold 4.2 ms + value 71 ms ≈ **95 ms（0.7%）**；**99.3% 是 42 个导数通道的区间算术**。
任何只在“Fold 结构/累加器/形状”上做文章的改动（含 SegKit 式分段）在本叶上界 ≈1.007×。

---

## §6 与 SegKit / CertKit 的叠加

- **SegKit（分段 fold + 字面交接）**：只改变“每次内核决定遍历多大的累加器”。本叶
  平凡 step 的整个 Fold = **4.2 ms / 13.3 s = 0.03%**，且 root 锥 149/149（无死节点）⇒
  SegKit 在本叶的理论上界 ≈ **1.0003×**；其 Ox 2.8–3.5× 收益来自那里更大的累加器/数据，
  **不可外推到 T11 Leaf0**；与本车道的两杠杆**不叠加**（没有可叠加的正收益）。
- **CertKit（数据化证书 + 线性 checker + 共享 DAG）**：与“通道级共享”方向一致，但必须
  落成**定义改变**（DEF-FIX）或**新 checker**；本车道的微基准（每入口 40 ms）与通道探针
  （value 71 ms）可直接作为它的 A/B 工装。
- **`@[irreducible]`**：与任何杠杆都不叠加（内核不看它）。

---

## §7 预算自报

- island 编译：**63 次**（见 `logs/`；全部 `nice -n 19 lean -j 1 --threads=1`，
  本车道任意时刻 ≤1 lean；峰值 RSS 7.6 GB ≤24 GB；pressure=1；0 `lake build`；0 `exec`）。
- 墙钟：约 2.5 h（含其它车道争用时的 guard 等待）。
- 主仓：**本车道写集合为空**（全程只读主仓；T11Pilot/Sound/Jet6/SegKit 零改动，
  `Leaf0.lean` mtime 保持 2026-11-30 22:42）。收线时工作树出现的 17 项改动
  （`Nli.lean` + 16 个 `TaumD1*`，mtime 23:18）来自并发车道，见 EVIDENCE §0.2。
  池 0 symlink / 13,749 oleans。
- 无新增 `axiom/sorry/admit/native_decide`；无陈述/定义改动；无删除。

---

## §8 UNRESOLVED

1. **Shared 臂的“共享倍数”**：只测到 naive 臂（1.44 s/36 入口）；shared 臂因字面量
   阻塞不可编译，**6× 的潜在倍数未实测**（只是 QR 操作计数的解析上界）。
   要实测它，必须先把 `dVB/dPB` 变成可字面量化的规模（= DEF-FIX round 中间量）。
2. **kernel 时间的“结构/算术”再分解**：`--profile` 只给段级 `type checking`；
   逐节点成本用前缀 fold 差分（§2.4）近似，单节点内部（dVB 重算 vs QI.mul）未分开。
3. **噪声**：机器上同时有其它车道 lean（0–3 个），wall ±5%、kernel ±5%；
   2×2 用交错轮次缓解，但非隔离基准。
4. **“21 通道”口径**：本叶 `Jet 6` = 43 通道（1+6+36）；提示中的 21 与本叶不符，
   本报告按 43 通道实测口径写。

---

## §9 交接给 `certkit-pilot-w1` / 后续量产

**可直接复用（无需 DEF-FIX）**
1. 前缀 fold 探针（`cert.nodes.take k` + `--profile type checking`）：定位重节点，
   本叶已定位（sqrt idx71 +2.82 s、atan idx74 +0.82 s、atan idx98 +1.81 s、idx126–149 +5.6 s）。
2. 通道探针（value-only `vStep` / 平凡 step / pre-only）：把 13.2 s 拆成 71 ms/4.2 ms/19.4 ms；
   任何新 checker 先跑这三个探针定位收益。
3. naive 36 入口微基准（`ShareNaive.lean`）：per-entry 40 ms，可直接用来 A/B 新的
   `dSqrt/dMul` 定义；**不要**再走“字面量共享”路线（已被 250 位中间量堵死）。
4. `--profile` + `/usr/bin/time -l` 的采集口径（kernel/wall/RSS/olean/源）。

**不要做（本车道已证无效/破坏）**
- 不用 `@[irreducible]` 期待 kernel 收益；不用 `attribute [irreducible]` 于导入常量
  （必须 `[local irreducible]`），更不要对 `cert` 等数据定义加 irreducible（会断
  `rfl`/`target_pos`）。
- 不用 `opaque` 包装 checker（`decide` 直接死）。
- 不要试图用 `norm_num` 的“投影提成”压边界 olean（实测 +0.86%）。

**建议的下一步（DEF-FIX 域）**
- 候选 1：`dMul/dInv/dSqrt/dAtan` 先 `roundQI` 中间量 `VB/PB`，再看 42 通道成本与
  literal 可行性（round 后回到 2^256 级，字面量检查可过）。
- 候选 2：新 checker 直接传播终端 `infl` 标量界（不物化 Hessian 36 通道）——
  数学上需要重新证 soundness（Taylor 界），属于 certkit/新 checker 工单。
- 这两个候选都能直接用本车道的探针工装量化；本车道不越界实现（不改定义）。
