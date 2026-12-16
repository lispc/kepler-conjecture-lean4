# DELIVERY — press-v5-pilot-w1（R1 压引理 + S4/V5 收敛实测；2026-12-01）

> 工单：Lean pilot（RIBCYXUsym 的 R1 压引理 + S4 和证书 + V5 值证书 + face 链复用）。
> 主仓 tracked 零改动；**patch.diff = 纯新增 1 文件**（R1 压引理，279 行）。
> 基线 HEAD `ef18366b7`（lean 源态与 `ff5de5459` 逐字节相同；该 commit 只改
> `docs/priority-queue.md`）；收线时主仓已推进到 `ba9f52f4`（其它车道），
> `git apply --check` 在该 HEAD 上仍 PASS。验收根面 589 行 sha256 未触碰。
> 工具链 Lean **4.32.2**（`leanprover--lean4---v4.32.2`）；车道池 = 主池
> `lean/.lake/build/lib/lean` 的复制式副本（13,716 olean，0 symlink）。
> 数字口径：`[M]` = 本车道实测（命令/日志见 `Evidence.md`）；`[R]` = 引用在库实测
> （recon 快照/`rcyd-close`）；`[EST]` = 带锚外推；`UNRESOLVED` = 缺数据。

## 0. 判词（一句话）

**R1 压引理闭（279 行，标准三，含两条 explicit premise：S4 和证书 + 对角链式法则）；
S4 未收敛（停在前沿 2,653 叶 @5,321 evals / pending 16）、V5 **越过 kill 线且未收敛**
（预算止 14,996 叶 @30,000 evals / pending 9）⇒ 按工单 `V5 >4,500 叶 ⇒ 停手` 条款
**不发射** `RcysV5Tree`/`rcysV5_slot`，`rcysV5_slot` = UNRESOLVED。按实测单叶代价重算，
**R1+V5 路线并不比 V6 便宜**：V5 终端 ≥14,996 × 26 s ≈ **108.3 CPU·h/张**；S4 和证书
（4 偏导和内核栈溢出 ⇒ 只能用 2×2 偏导树替代，112 s/叶）≈ **82.5 CPU·h**；一张
（Klein 搬运）合计 **≈190.8 CPU·h > V6 的 136.1 CPU·h**；三张（y3/y5/y6 钉）
≈ **407.4 CPU·h**。是 30 CPU·h 预算的 **6.4–13.6×**、HOL 原版（7.4866 CPU·h）的
**25–54×**。

**四条 ERRATA 级发现**（对象 = 本路线/本表示/本 checker，不是原命题）：
1. **recon 的 V5「趋势 2–3k 叶」是截断前沿的误推**：同一条轨迹（本车道逐位复现
   recon：3,500 evals → 1,745 叶 / pending 11）继续跑，叶数单调爬到 **14,996**
   （30,000 evals 预算止，仍未收敛），**V5 不比 V4 便宜**（V4 5,746@11.5k [R] ≈ V5
   同点同值）。
2. **face 链复用不可行（实测否证，不是估算）**：V5 接受叶的盒宽**均匀**（y1 宽
   0.0578 恒定、y2 宽 0.029–0.058，rlb 中位 2.2e-2），全盒都要细分；面链覆盖的是
   `[2, 2+2^-40]` 宽的四短槽，**没有一片 V5 叶落在面盒内**（面盒要求 3 个短轴宽
   ≤2^-40，V5 叶宽 2.9e-2）。叶数由 **TM hull 在宽 0.06 处 ~0.1 的二阶松散度**驱动
   （与角点无关）⇒ 换 split 启发式也救不了；唯一杠杆是更紧的证书表达式（DEF-FIX 级）。
3. **S4 和证书的发射形态被内核栈溢出挡住**：4 偏导和表达式 `(D2+D3)+(D5+D6)` 的
   `decide +kernel` **RC=134 `Stack overflow detected`**（单偏导 RC=0/39.2 s，2 偏导
   和 RC=0/55.6 s）。⇒ 只能用「2×2 偏导树 + 常数补偿」替代，且每叶 111 s（2×55.6）。
4. **R1 的对角链式法则缺口已钉死**（见 §2）：六条单槽 `gamma4fgcy_hasDerivAt_y*`
   都在库，`deltaY>0` 在宽盒上本车道已证（`rcys_deltaY_pos`，Δ≥96）；缺的是
   `gamma4fgcy · lmfun` 在 **6 维**盒上的 Fréchet 可微性（`atn2` 分支
   `|Δ4| < √(4·x1·Δ)` 的一致化，数值余量 0.32）。

## 1. 交付件

| 件 | 状态 | 说明 |
|---|---|---|
| **R1 压引理** `lean/Kepler/Nli/Banks/Tsk/RcysPressR1.lean` | **CLOSED（落库件）** | 279 行 / 13,546 B / olean 721,008 B；`#print axioms` = **标准三**（岛编 rc=0） |
| S4 和证书（规则 campaign） | **未收敛 + 发射形态阻断** | 停在 2,653 叶 @5,321 evals / pending 16 / failcap 0；4 偏导和 `decide +kernel` **栈溢出**（§3.1） |
| V5 值证书（规则 campaign） | **越 kill 线且未收敛，停手** | 预算止 **14,996 叶 @30,000 evals / pending 9 / failcap 0**（2,708 s）；≈108 CPU·h/张 |
| `RcysV5LeavesN*` / `RcysV5Tree` / `rcysV5_slot` | **未发射**（kill 线） | 发射器 `tools/emit_v5.py` 已就绪（2 叶探针已真编，见 §4） |
| face 链复用 | **NO-GO（实测）** | 见 §0 发现 2 |

## 2. R1 压引理（279 行；两条 explicit premise）

文件：`lean/Kepler/Nli/Banks/Tsk/RcysPressR1.lean`（纯新增，零 import 外溢：
`Gamma4Deriv8` / `Gamma4Wide` / `Gamma4Feed` / `NliBanks17` 全部在库）。

**陈述面**（全部逐字 = bank 盒 `ineq.hl:183`）：

* `rcysInBox`：`2.001 ≤ y1 ≤ 2·hminus`，`2 ≤ y2..y6 ≤ 2·hminus`。
* `rcys_sq_mem`：平方盒 ⊆ `g4wBox`（`[4, 7.02674064]⁶`）。
* `rcys_deltaY_pos`：宽盒上 `0 < deltaY`（经 `g4w_deltaX_bounds` 的 **Δ ≥ 96**；
  数值 min +128.06 [R]）。
* `rcys_lmfun_affine_deriv`：`t ≤ 2.46352 < 2·h0 = 2.52` 时 `lmfun` 在仿射支
  （斜率 `−1/(h0−1)`）。
* `rcysHasDerivAt_y2/3/5/6`：四条单槽偏导（`gamma4fgcy_hasDerivAt_y*` 的宽盒特化）。
* `rcysQuad`：四短轴偏导和 `Σ_{k∈{2,3,5,6}} (g4dDVolYk − g4dDVol4fk·L)`，
  `L = −1/(h0−1)`（= 对角压方向 `−d/dt` 的导数；S4 槽）。
* `rcysPress_r1`（**主定理**）：`hS`（全盒 `0 ≤ rcysQuad`）+ `hderiv`
  （`[0,tstar]` 上 `HasDerivAt (fun s => γ4(y1,y2−s,y3−s,y4,y5−s,y6−s)) (−rcysQuad(path t)) t`）
  ⇒ `γ4(pressed tstar) ≤ γ4(y)`。证明 = `antitoneOn_of_deriv_nonpos` + 路径盒 mem。
* `rcysPress_r1_y6`：`y6 ≤ y2,y3,y5` 时取 `tstar = y6 − 2`，**端点 `y6 = 2` 精确落座**
  ⇒ `γ4(y1, y2−y6+2, y3−y6+2, y4, y5−y6+2, 2) ≤ γ4(y)`。
* `rcysPress_r1_close_y6`：再取 V5 槽（`hv5` = `rcysV5_slot` 的形状，
  `∀ a b c d e, box → 0 < γ4 a b c d e 2`）⇒ **`0 < γ4 y`**（B 分支的完整闭账）。

**两条 premise 的状态**：

1. `hS`（S4 和证书）——**规则 campaign 未收敛**（§1）；形态 = `IysD2Expr+IysD3Expr+
   IysD5Expr+IysD6Expr` 的 `checkPosTMHullC` 覆盖树 + 已落库恒等式
   `iys_eval_D2/3/5/6`（`legacy/Kepler/Interval/Cases/IysClose.lean`，**注意**：该文件
   已移入 `lean/legacy/`，不在默认构建闭包，但池里有 olean；重新发射时建议在
   `Kepler/Interval/Cases/` 下原地重建这四条桥，避免依赖 legacy olean）。
2. `hderiv`（对角链式法则）——**未闭**：需要 `Fun p : Fin 6 → ℝ => γ4 (p 0) … (p 5)`
   在宽盒上的 `DifferentiableAt`（再由 `clm_apply_eq_sum_coord` + 六条单槽
   `HasDerivAt` 唯一性得到 `fderiv (Pi.single i 1) = D_i`）。缺的数学 = `atn2` 分支
   `|−Δ4| < √(4·x1·Δ)` 在宽盒上的一致化（数值余量 0.32 [R]）+ `sqrt`/`arctan`/
   `div` 的 Fréchet 闭包。**估 300–600 行**（> 工单 450 行止损线），未做。

## 3. S4 / V5 campaign 实测（逐位复现 recon 的 replica）

replica = `tm_leaf_lean.py`（`tsk-l23-reemit-w1` 12/12 kernel 校准 [R]），接受阈
`1e-9`、split = 最宽维、DF、`MAXDEPTH 48`；与 recon `propose_region.py` 同根盒/同规则
（本车道 `tools/propose_lane.py`，带树记录 + 120 s checkpoint）。

| campaign | 根盒 | 实测前沿 | failcap |
|---|---|---|---|
| **S4**（quad 和） | `[2.001⁻,2.46352⁺]×[2,2.46352⁺]⁵` | **2,653 叶 @5,321 evals / pending 16**（2,646 s，停手） | 0 |
| **V5**（值，pin y6） | 同上，`y6 ∈ [2, 2+2⁻⁴⁰]` | **14,996 叶 @30,000 evals / pending 9**（2,708 s，**预算止，未收敛**） | 0 |

V5 逐位复现 recon：`3,500 evals → 1,745 叶 / pending 11`（与 `propose_v5b.log` 完全一致）。
**recon 的「趋势 2–3k 叶」不成立**：同轨迹继续到 30,000 evals 预算止仍在 14,996 叶、
pending 9（`[R]` V4 在 11,500 evals 是 5,746 叶 / pending 9，同量级）。

**V5 叶形（实测，`out/V5_data.json`）**：接受叶的 y1 盒宽**恒为 0.0578**
（= 0.4625/8）、y2 宽 0.0290–0.0579、`rlb` min 5.47e-5 / 中位 2.21e-2 / max 1.07e-1。
⇒ 细分是**全盒均匀**的（不是角点驱动），面链（2⁻⁴⁰ 宽槽）无法覆盖任何一片 V5 叶。

### 3.1 S4 的发射形态被内核栈溢出挡住（本车道新发现，硬阻断）

recon 建议 S4 = `(IysD2+IysD3)+(IysD5+IysD6)` 单表达式 + `checkPosTMHullC` 叶（与 face
链同款）。实测**不可发射**：

| 探针（同一 S4 叶盒，`decide +kernel`） | 结果 |
|---|---|
| 单偏导 `IysD2Expr` | **RC=0**，39.2 s，11.65 GB RSS |
| 2 偏导和 `IysD2Expr + IysD3Expr` | **RC=0**，55.6 s，14.55 GB RSS |
| **4 偏导和 `(D2+D3)+(D5+D6)`** | **RC=134，`Stack overflow detected. Aborting.`**（反复复现） |

⇒ S4 和证书**不能**按 face 链同款单树发射。可用的替代形态只有"分片 + 常数补偿"：
`0 < (D2+D3)+c` 与 `0 < (D5+D6)−c`（两棵 2 偏导树，各 55.6 s/叶）⇒ `linarith` 合成
`0 < Σ`。但这要求每片能在*同一叶盒*上取到互补常数（等价于该叶盒上的和为正；可行），
代价 = **2 × 55.6 s/叶**。本车道未发射（kill 线 + V5 已越线）。

（另注：`iys_eval_D2/3/5/6` 桥在 `lean/legacy/`，不在默认构建闭包；池里有 olean。
重新发射 S4 时应在 `Kepler/Interval/Cases/` 原地重建这四条桥，避免依赖 legacy olean。）


## 4. 单叶代价与发射（实测锚）

| 量 | 实测 |
|---|---|
| V5 叶 kernel `decide +kernel` | **54.8 s / 2 叶 = 27.4 s/叶**（含模块 import ~2–3 s；12 叶/模块摊薄后 ≈24–26 s/叶）[M] |
| 该 2 叶模块 | 源码 21,569 B（10.8 KB/叶）、olean 318,720 B、**峰值 RSS 10.53 GB** [M] |
| 发射器 | `tools/emit_v5.py`（`--limit/--batch/--tree`；树格式与 `emit_face.py` 同源）；2 叶探针 **rc=0**，`#print axioms` 未跑（无槽定理） |
| 外推（14,996 叶，V5 预算止前沿） | **108.3 CPU·h/张**（26 s/叶），单 lean 串行 ≈ **4.5 天** |

## 5. 全债外推 vs 30 CPU·h（工单验收项；全部按本车道实测单叶代价）

单叶代价（实测，3 个真 kernel 探针）：**值表达式 26 s/叶**（2 叶 54.8 s）；
**单偏导 39.2 s/叶**；**2 偏导和 55.6 s/叶**；4 偏导和 = 栈溢出（不可发射）。

| 件 | 叶数（前沿，未收敛） | 单叶 | CPU·h |
|---|---|---|---|
| face（已落库） | 186（收敛 [R]） | — | **1.3** [R] |
| S4 和证书（替代形态：2×2 偏导树） | 2,653（停手，未收敛） | 111 s（2×55.6） | **82.5** |
| V5 y6 钉（值） | 14,996（预算止，未收敛） | 26 s | **108.3** |
| V5 y3 钉 + y5 钉 | ×2 | 26 s | **216.6** |
| **合计（1 张 V5 + Klein 搬运 + S4）** | 17.6k | | **190.8** |
| **合计（3 张 V5 + S4）** | 47.1k | | **407.4** |
| V6（全盒）对照 | 18,850（收敛 [R]） | 26 s | **136.1**（recon 口径 127） |

**判读**：
① 30 CPU·h 预算（= 4,500 叶）被 **6.4–13.6× 越过**；
② 相对 HOL 7.4866 CPU·h ⇒ **25–54×**（PARITY 卡 D5 的 [EST 3.6–13×] 应 ERRATA 为
**25–54×**；D1 的义务数比也从 [EST 42–156×] 修正为 **≥183×**：17.6k/96）；
③ **相对 V6 不再便宜**：最好的形态（1 张 V5 + Klein + S4）≈190.8 CPU·h **>** V6 136.1 CPU·h
（贵 1.4×）。
recon 的「V3 便宜 9.1×」「R1+V5 便宜 1.3–4.7×」都建立在**截断前沿 + 忽略 S4 单叶重量**
（4 偏导和 4× 重，且实际栈溢出）之上；
④ **阶梯在底部是平的**：face 186 → V3 2,064（收敛 [R]）→ V4 ≥5,746（未收敛 [R]）→
V5 14,996（预算止 [M]）→ V6 18,850（收敛 [R]）。V3 是唯一便宜的中间终端，但**压不到
它**：同时等速压永远只落 **1 钉**（min 那根），要到 V3 的 3 钉必须再压两轮，而
2 钉 slab 上的自由对和全负（`{3,5} {2,6}`/`{3,6} {2,5}` 在 B 的对称不动角双负 [R]）——
这就是 recon 的 common-negative 死点，本车道未推翻。

## 6. 是否触发 V6 fallback

工单 kill 线写作「V5 跑满预算仍 >4,500 叶 ⇒ 停手，报 exact pending 与 fallback V6 建议」。

**结论：V6（或等价的全盒值证书）是本表示/本 checker 下唯一经济上站得住的终端。**
理由（全部本车道实测）：

- V6 = 18,850 叶 / 136 CPU·h（26 s/叶）/ 5.7 天单 lean；**无新数学、无栈溢出、无
  legacy 依赖**，是唯一已收敛的完整终端 [R]；
- R1+V5 最好形态 ≈190.8 CPU·h（> V6 136.1），且还欠：① 300–600 行链式法则；② Klein 搬运
  （γ4·lmfun 的 V4 群不变性未形式化）；③ S4 的"2×2 偏导 + 常数补偿"发射器（未做）。
- 真正的便宜杠杆只有一个：**证书表达式紧度（DEF-FIX 级）**。V5 叶数由 hull 在宽
  0.06 处的 ~0.1 二阶松散度驱动，均匀分布于全盒；同样的 `checkPosTMHullC` 在 face
  （2 维、余量 8e-5）只需 186 叶。若把表达式换成因子化/rung 级重排使同宽盒的松散度
  降一个量级，叶数按 ~(err/val)^(d/2) 缩 ⇒ V5 可望落到千叶级、R1+V5 才可能真正便宜
  （UNRESOLVED，需 DEF-FIX 章程）。
- **不建议**在没有 DEF-FIX 的前提下推进 R1+V5 的全量发射：它比 V6 贵、且多三件未知量。

### 6.1 给编排者的三选项（按推荐序）

| 选项 | 代价（实测锚） | 欠什么 |
|---|---|---|
| **A. V6 全盒值证书**（fallback） | 18,850 叶 / 136 CPU·h / 5.7 天单 lean | 无（发射器/树/closer 全现成 [R]） |
| **B. DEF-FIX：证书表达式收紧后再评 R1+V5** | 未知；目标把宽 0.06 的松散度降 10× ⇒ V5 千叶级 | DEF-FIX 章程 + 一次 V5 复测 |
| **C. R1+V5 按现形态推进** | ≈190.8 CPU·h（1 张 + Klein + S4）或 ≈407.4（3 张） | 链式法则 300–600 行 + Klein 搬运 + S4 发射器（2×2 偏导 + 常数） |

（B 是唯一能让这条路线真正低于 V6 的路径；A 是唯一现在就能收线的路径。）

## 7. 残件（exact pending，UNRESOLVED）

1. **V5 精确收敛叶数**：**预算止于 30,000 evals / 14,996 叶 / pending 9 / failcap 0**，
   **未收敛**（趋势仍在 +0.5 叶/eval）。`out/V5_data.json` 的 accepted + tree 完整；
   **pending 明细丢失**（驱动收尾把 `pending` 写空——本车道 ERRATA，已在 `tools/propose_lane.py`
   修好；日志 2,708 s 行给出 count=9）。**不发射**。
2. **S4 精确收敛叶数**：停手于 **5,321 evals / 2,653 叶 / pending 16**；pending 明细见
   `out/S4_data.json`（DFS 单路径，深 1–20，宽 0.46→0.029）。
3. **S4 的发射形态**：4 偏导和内核栈溢出 ⇒ 必须用「2×2 偏导树 + 互补常数 + linarith」
   发射器（未写；每叶 111 s）。另：`iys_eval_D2/3/5/6` 桥在 `lean/legacy/`，需原地重建。
4. **R1 的 `hderiv`**（对角链式法则）：300–600 行，未做（> 450 行止损线）。
5. **Klein 搬运**（γ4·lmfun 在 V4 群 `{id,(23)(56),(25)(36),(26)(35)}` 下的精确
   不变性）：未形式化；若做，V5 只需 1 张而非 3 张。
6. **face 链 olean 缺失**：主池**没有** `RcysFace*` 的 olean（`a258a6da` 落库未入池，
   池时点早于该 commit）——本车道 V5 不依赖它，故未重建；但任何"复用面链"的后续
   车道必须先在池里编 17 个面模块（≈1.4 CPU·h，`rcyd-close` 实测 283–305 s/模块）。

## 8. 落库

`patch.diff` = **纯新增 1 文件**（`lean/Kepler/Nli/Banks/Tsk/RcysPressR1.lean`，
279 行）；`git apply --check` 在基线 `ef18366b7` 上 PASS；双侧 `a/lean/... b/lean/...`
头；零删除、零既有文件改动、零接线（`nliTskRIBCYXUsym` 保持 `:= sorry`，锥口径
443 不变）。

`#print axioms`（岛编，`probe/r1_island.lean`，原文见 `Evidence.md`）：

```
'Kepler.Text.rcysPress_r1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.rcysPress_r1_y6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.rcysPress_r1_close_y6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.rcys_deltaY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
