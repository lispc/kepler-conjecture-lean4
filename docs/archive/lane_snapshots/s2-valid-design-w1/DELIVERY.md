# DELIVERY — `s2-valid-design-w1`（方向 2：S2 Valid discharge 路线设计研究）

- 车道：`s2-valid-design-w1`；工作区 `/tmp/s2-valid-design-w1`；
  快照 `~/c17_backup/lane_snapshots/s2-valid-design-w1/`。
- 主仓 `~/repos/kepler-conjecture-lean4` **tracked 零改动**
  （收线 `git status --short` 空，收线复核）。零 Lean：全程未编译/未运行任何
  `lean`；探针 = `tsk-s2-study-w1` 快照镜像引擎的 Python sound 区间算术只读复算。
- 详细对比与路线五要素：`DESIGN.md`；推荐路线卡：`CARD.md`。本文件只给判词、
  偏差/ERRATA、UNRESOLVED。

## 0. 判词（表版）

| # | 问题 | 结论 | 依据 |
|---|---|---|---|
| 1 | HOL 原版怎么保证二阶表正确 | **不是数据+假设，是组合式核内定理生成**：`m_taylor_interval`（含 dd_bounds）沿 AST 由 add/sub/mul/matan 规则合成，每 cell 验证时核内现算；磁盘证书零数值 | `DESIGN.md` §2：`m_taylor_arith.hl:311/451/531`、`m_taylor_arith2.hl:1198-1274`、`m_taylor.hl:419-425/482-505/741-763`、`m_verifier.hl:1495-1510`、`certificate.hl:18-36` |
| 2 | 核内逐叶重算（工单候选 a/d） | **NO-GO**：d2 通道 **86.0%** ops（med 1,127,511/1,311,215，n=48 [exact]）是 H 区间传播、不可压缩；全族 7.25–10.74× | 探针 A `data/hsplit.csv` + STUDY §2.0 继承口径 |
| 3 | 中间粒度（工单候选 b 的变体） | 均匀 d=2 **不行**（1,757/5,212=33.7% flip、K 锚 31/147 超 550）；**自适应细分行**：950 tree-node cell + 230 叶盒 cell = **clean 5,212 叶 100% 核内覆盖**，核内 decide 2.2–3.4 h central | 探针 B `data/cell_ad_d2.csv` / 探针 C `data/adaptive_cells.csv`（[exact 镜像复算]） |
| 4 | Bernstein（工单候选 c） | **NO-GO（对象不可用）**：atan1/√/abs 非多项式；BernsteinKit 只对多项式义务（ZTG 类），叶级 decide 实测 19.2 s–13.7 min/叶 | DESIGN §4-R3，`bernstein-kernel-pilot-w1/DELIVERY.md` |
| 5 | 推荐路线 | **R2 = 自适应 cell 粒度核内 d2 表 + 一次通用 Taylor 引理（hbound_valid）**；全族无条件闭合投影 central 14.1–17.5 h = **2.23–2.76× HOL ⇒ WITHIN-BAND（GO-CONDITIONAL）**；前置 = 单 cell Lean 单价探针（量产前置第 8 条） | DESIGN §4-R2/§5.1，CARD.md |
| 6 | fallback（R5：S2 保持核外义务） | 总系统口径成立（D5 2.31×/D1 0.874×/根面 D6 PARITY）；但 trust-base §2 逐类口径上 **S2 是唯一弱于 HOL 的环节**（核外 vs 核内定理），如实登记为子项缺口，不给 STRUCTURAL-DIFF 豁免 | DESIGN §5.2 |
| 7 | 对决策门 | **S1 闭包 GO（与 R 正交）**；**Design P 量产 GO-CONDITIONAL 维持**（前置 7 条 + 追加第 8 条）；量产不必等 R2（先档 ii 落库，R2 后置升级，叶形状零改动） | DESIGN §5.3 |

## 1. 与输入车道/工单候选的偏差与 ERRATA

1. **工单候选 b（169 shard 每张包络一条小证书）**：按工单原形态（包络支配核内化）
   **不是 discharge**——叶表 soundness 仍核外，只把包络构造核内化（R2-lite，
   DESIGN §4）。真正承 接「shard 层级」意图的是 **R2 的自适应 tree-cell 核内
   AD**——它把候选 b 从「支配检查」升级为「表本身的核内验证」。
2. **前车道「S2 当前表示下无全核内闭合形态」（STUDY §2.1γ）**：**在其两项论据
   范围内复核成立，但结论需收窄**——该判词的 (α)(β) 针对根盒(199)/逐叶(6,612)
   两端，(γ) 针对每节点证书字节爆炸；本车道的**中间粒度（tree-node 自适应
   cell，950+230）**两端都不撞：D2-NONE 通过细分消除（11.1%→按需细分）、紧度
   通过细分收敛（GOOD 闸）、字节 = cell 表（Int 6×6）非每节点证书。⇒ 修正式：
   「S2 在**固定粒度**表示下无全核内闭合形态；**自适应 cell 粒度**有
   WITHIN-BAND 形态（探针 C 实测）」。此为对前车道结论的**限定**，非翻案
   （其三档对比本身不变）。
3. **协调者 2026-11-30 输入已纳入**：① 64/199 根盒墙 + 方向反——R4 评估中
   明确 root-box 变体撞墙（DESIGN §4-R4）；② m2b 84.1% 与包络两构造不混——
   探针 B 与两者并列三行严格分账（DESIGN §3.2 对照列）；③ T3 包络 13 flip
   覆盖教训——记为 UNRESOLVED-5（straddle 侧 cell 划分需在 C2 后重跑探针）。
4. **m2b WORKORDER §3 路线 A「cell 粒度 199 条」判死**：其对象是**根盒**
   （64/199 D2-NONE + 84.1% flip），与 R2 的自适应 tree-node cell（探针 B/C
   实测 11.1% NONE→细分消除、flip→GOOD 闸）不是同一构造；R2 不与其判死冲突。

## 2. 本车道新事实（全部可复跑，`DESIGN.md` §8）

1. H 通道拆解：86.0% / 14.0%（`data/hsplit.csv`）——核内重算路线的硬下界。
2. d=2 均匀 cell 直跑 AD 全表（647）：NONE 72、flip 1,757、K 超 550 锚 31、
   python 总墙 143.2 s（`data/cell_ad_d2.csv`、`cell_summary_d2.json`）。
3. 自适应细分最终划分（GOOD = d2 OK ∧ lb>0 ∧ K 锚 ≤550）：950 tree-node
   cell（深度 d0–d5）+ 230 叶盒 cell；叶覆盖 4,982+230=5,212 全覆盖；
   发射期 python d2 总墙 286.5 s（`data/adaptive_cells.csv`、
   `adaptive_summary.json`）。
4. 包络 max 复算锚定：169 表 / 0 flip / 增长 1.201/1.694——从前车道公开数据
   逐位复现（纯函数；R5 fallback 的「可机器复算」性质再确认）。
5. HOL 考古 file:line 集（DESIGN §2）——六维卡的 D2/D3/D6 原值与出处。

## 3. UNRESOLVED（收线时点；全部限定「当前表示/当前引擎/当前预算」）

1. **cell decide 真实单价 ±2×**（继承 STUDY UNRESOLVED-7）：1-cell Lean 探针
   （量产前置第 8 条）钉死 wall/RSS/maxRecDepth 分段数；3× 判据只在双悲观角
   （单价 ×2 ∧ 无 import-min）被穿越（S0 口径 3.38×），探针前不自批。
2. **straddle 侧 cell 划分**：探针 B/C 只覆盖 5,212 clean；1,066 C2 转化叶并入
   cell 划分的重跑（T3 包络 13 flip 教训：覆盖集要显式）待 C2 车道存在后做；
   thin 334 走 TMHull 回落（其本身核内闭合，无 Valid 依赖）。
3. **`partial2Real` 二阶语义算子与 hbound_valid 行数**：[EST 100–600 行]，
   未实现未测（R2 kit 预算内）。
4. **Mathlib 多元→一维 Taylor 化的现成形态**未逐条核对（R2 通用引理前置）。
5. K 非锚叶分布 = [EST 增长×抽样]（与前车道同口径）。
6. N=16 全族核内重检、import-min FG 重测（继承：量产前置第 1/4 条）。

## 4. 红线核对

- 主仓 tracked 零改动（`git status --short` 空，收线复核）。
- 零 Lean（无编译、无 `lean` 进程、无 olean 触碰）；主仓 `.lake` 只读未触碰。
- 无新 axiom/sorry/native_decide（本车道不产 Lean 产物）。
- 数值结论全部带 [exact]/[sampled]/[EST] 标注（DESIGN.md）。
- 交付物 0 symlink（SHA256SUMS 收线时生成并核对）。
- §7.2：NO-GO 钉死对象见 DESIGN §5.1 表注（R1/R4 判「核内逐叶重算」方法、
  R3 判「Bernstein 用于本对象」适配性；不判数学命题真伪；预算无 PAUSE_COST——
  判据所需数字全部实测或继承实测）。
