# DELIVERY — `ox-cover-builder-w1`（Ox 107 最小投影批：n1_i30 + 前 12 条）

> 车道 `ox-cover-builder-w1`（2026-12-03）。用户 2026-12-03「都准备发。先发一个。queue一个」，
> 本车道按 queue 触发。Base HEAD = `7da8ae4fe`。
> 工作目录 `/tmp/ox-cover-builder-w1/`；快照 `~/c17_backup/lane_snapshots/ox-cover-builder-w1/`
> （`DELIVERY.md` / `Evidence.md` / `logs/` / `probe/` / `SHA256SUMS`，0 symlink）。
> **主仓 tracked 零改动**（`git status --short` 空；见 §6）。**零 Lean 运行**（本车道未起 lean；
> 编译前护栏检查时在跑的 1 个 lean 属其它车道，RSS 6.57 GB，pressure 1）。

## §0 判词（一句话）

**0/12 闭合，STOP。** 工单指定的路线（DAG432 `-f''/S` + finite cover + `sRoot f` 对齐）
在第 1 步即不成立：**432 DAG 的语义根是无 atan、无 sqrt 的有理函数，而 12 条目标逐条含
`dihY`（= π/2 + atn2(√(4x₁Δ), −Δ₄)）——不存在 `sRoot f = 目标` 的对齐**；432 只能承担
「y4 二阶导 ≤ K」的凹性槽，而 5 条轴没有 AST、cover 不存在、对齐模板不存在
（本图 §2.2 与 `ox-debt-map-w1/OX_DEBT_MAP.md` §4.2/§8.1 一致）。
按工单的止损条款（「若某债的 DAG/目标对齐在 432 上不成立，停并报缺失引理/需换 413 的债清单」）
**停并报**；同时交付本轮**新的实测结构**：12 条各自可归约到 **10 个显式槽**
（4 条单调轴 + 2 条一维端点最小 + 4 个角点值），且 10 个槽的数值裕度全部为正、
已逐条量化（§2）。这条归约把 6D 值问题降成「4 个点值 + 6 个符号槽」（成本口径不同，未实测，不作带宽声明），
但**要真证仍需一个新引擎**（导数符号箱证书 + 4 个点值证书；§3/§4）。

## §1 已核实的事实（全部带出处，可复算）

### 1.1 12 条的陈述与盒（逐字来自 `Nli.lean`，未改）

`lean/Kepler/Nli/Assembly/Nli.lean`：`n1_i30`:2453、`n2_i44`:2813、`n3_i30`:2459、
`n1_i7`:1880、`n2_i31`:2479、`n1_i29`:2427、`n1_i43`:2785、`n2_i20`:2210、`n4_i28`:2415、
`n1_i40`:2707、`n2_i19`:2185、`n1_i26`:2350。12/12 在 HEAD `7da8ae4fe` 仍是 `:= sorry`
（逐名 `rg -c "theorem nliOx3q1h_<name> :.*:= sorry"` = 1）。
形状统一为 `c_g4·gamma4fgcy y lmfun + B·dihY y + a1·y1 + asum·Σ(y2,y3,y5,y6) + c
(+ bump(y1/2) − bump(y4/2) if n=1)`，单正性 `> 0`，无 `∨/∧/ite`。
盒表（机读解析自陈述本身，`logs/06_statement_parse.txt`）：
`y2,y3,y5,y6 ∈ [2, 2·hminus]`（`2·hminus ∈ [2.4635, 2.46352]`，`NliBanks17.nb17_hminus_bounds`；
本车道数值探测取中点 `2·1.2317544 = 2.4635088`），`y1`/`y4` 逐债见 `Evidence.md` 表 A。

### 1.2 432 DAG 的能力边界（这是 STOP 的直接原因）

- 节点词表（`OxCse432Data.lean:8-13`，histogram）：10 rat + 6 coord + 185 add + 57 sub +
  169 mul + **3 inv** + 2 lit = 432。**无 tag 6（sqrt）、无 tag 8/9/10/11（atan 族）**。
  `cseNodes_vocab`（`OxCse432.lean:314`）只证明「`s1TagOK`（= op ≤ 6 ∨ op = 10）∨ op = 7」；
  实际使用面更窄：0–5 与 7。
- `evalStep` 的 tag 语义（`TaylorSecond/NLI6/Sound.lean:150-186`）：0 rat、1 coord、2 add、
  3 sub、4 mul、5 inv、6 sqrt、7 literal、8/9 matan、10 atan（narrow）、11 atan（wide）。
  ⇒ 432 的语义根 `r.f` 是 **y1..y6 与两个字面值（A2 = 8·mm2/π、TWO_A1 = 4·mm1/π）的有理函数**。
- 12 条的目标含 `gamma4fgcy`（= `volY − vol4f`，含 `Real.sqrt`）与 `dihY`（含 `atn2`）。
  ⇒ **任何 `sRoot f = 目标` 的对齐在 432 词表内不可表达**（连 `volY` 都不可表达，缺 sqrt）。
  432 的真实对象是 `-f''/S`（二阶导，`OX_DEBT_MAP.md` §2.1 引
  `ox-chainidx2-fleet-w1/DELIVERY.md:9`、`ox-s2a-box1-rescan-w1/RESCAN.md` §1.1），
  它只能进 S2a 凹性链，不能给值。
- 已落库的实例只到「8 个样例叶的 `ValidA`」：`cse0Valid..cse7Valid`
  （`OxCse432.lean:349/396/…678`）= `∃ r root, ValidA r.f (nliBox cseCert_k) (nliData cseCert_k root)`；
  **没有 cover**（`rg 'cover' OxCse432*.lean` 只有 `coversJet` 的 hint 包含，无盒覆盖），
  **没有到 `gamma4fgcy`/`dihY` 的任何语句**（`rg gamma4fgcy OxCse432*.lean OxSlice*.lean` = 0）。

### 1.3 12 条的实测结构（本轮新证据；`logs/02`、`03`、`04`、`05`）

对每条债的 F（目标函数），在盒内：

| 结构 | 实测 | 裕度 |
|---|---|---|
| ∂F/∂y₂, ∂F/∂y₃, ∂F/∂y₅, ∂F/∂y₆ | **恒正**（12/12，坐标下降找最小值） | 最小 **0.0129**（n2_i19 y3），最大 0.193（n1_i30） |
| ∂²F/∂y₁² | **恒负**（12/12，5⁶ 结构网格 + 400 随机点采样） | 区间 [−1.14, −0.32]，**离 0 ≥ 0.32** |
| ∂²F/∂y₄² | n1 组（6 条）恒正 = 凸；n2/n3/n4 组（6 条）恒负 = 凹 | 区间 ±[0.13, 0.55]，**离 0 ≥ 0.13** |
| 4 角点值 `F(y1∈{lo,hi}, 2,2, y4∈{lo,hi}, 2,2)` | **12/12 全部 > 0**（30 dps） | 最小 **3.1177e-4**（n1_i29）；n2_i19 3.2952e-4；n1_i43 3.2605e-4 |
| 全盒最小（60k 随机/债 + 坐标下降；n1_i30 另加 200k 复核） | **= 上述 4 角点之一**（12/12 逐条吻合） | 同上 |
| `Δ(y²)` 盒内最小 | 112.50（n1_i29/n1_i26）… 143.25 | Δ ≥ 50 分支条件远远成立 |

⇒ **每条债可归约为 10 个显式槽**：`y2,y3,y5,y6` 单调（4）+ `y1` 一维端点最小（凹性，1）
+ `y4` 一维端点最小（凸或凹，1）+ 4 个角点值。逻辑：单调 4 轴把最小值推到
`(y1,y4,2,2,2,2)`；`f` 在 y1（凹）与 y4（一致曲率）上都满足「一维最小在端点」
（迭代端点替换，每步不增 F），故全盒最小 = 4 角点最小 > 0。
Lean-ready 残句见 `Evidence.md` §B。

**反例自检（重要，防错）**：初轮 4,000 随机点采样曾给出「∂F/∂y₁ 恒正」——**假的**。
加严坐标下降后在 10/12 条上找到负值（最小 −0.0293，n1_i7，落在 y1 = 上端点），
故最终归约 **不用** y1 单调，改用 y1 凹性（端点最小）。
这正是 AGENTS §7.1-11「数学断言先写反例探针」的一次实例。

### 1.4 12 条之间没有白捡的支配关系（`logs/07_domination.txt`）

逐对检查「盒包含 + 目标逐点 ≥」：7 对盒包含全部**不**支配（最小差为负，−1.8e-3 … −1.3e-1）
⇒ 12 条没有一条能由另一条免费得到（与 `ox-debt-map-w1` 的「5 条 n3 包含派生」不同批）。

## §2 为什么仍判 STOP（而不是「再做一点」）

真证的缺口不是「再补一个 cover」，而是三类**都不存在**的对象（逐条可核）：

1. **值 DAG + 对齐**：12 条的目标需要 18 个 `dihY` 的值（`vol4f` 的 6 + `solY` 4×3 = 18，
   `gamma4fgcy` 的 14 个独立 `atn2` 之外的 1 个 `dihY` 已含在内），必须以 tag 10/11 表达
   并逐节点对齐（`OxAtanBridge.dihY_eq_atn` 提供了语义桥，但**没有生成器、没有对齐折叠、
   没有实例**；`OxGamma4Cell0*` 的 413 节点 DAG 是 42 债 `gamma4fgcy` 单 cell 的实例，
   **同样没有 sRoot 对齐**（`OX_DEBT_MAP.md` §8.6），且其 1 个 cell 的 slack 0.3128
   是 42 债的宽裕量，对 12 条的 3e-4 无参考意义）。
2. **导数符号箱证书**（4 单调 + 2 曲率槽/债）：库内只有 `Gamma4Mono0/2` 对
   `[2,2.001]⁶` 这个 1e-3 宽小盒的 2 阶导上界（≤ 0.2138 之类，`Gamma4Mono.lean:8`、
   `Gamma4Mono2.lean:8`），**没有**本 12 条盒（宽 0.016–0.65）上的 1 阶/2 阶导符号证书；
   `Ox3q1hS2aBox5Y4.lean` 只有 `dihXf` 对 x1/x4/x5/x6 的**公式**（无 y 空间、无数值）。
   注意单调槽的裕度 0.013 vs 盒内导数变化 ~0.2–0.4 ⇒ 需要盒级 B&B（不是一次区间求值）。
3. **4 个角点值证书**（每点 18 个 `dihY` + `volY` sqrt + 6 项 lmfun 加权）：
   库内唯一完整先例是 `Ox3q1hCornerPilot`（legacy，1 个点 ~760 行（P0938 段 127–887）：
   12 个 solY 槽 × (eq + 32 项 arctan 级数界) + volY + S + D + g4）。
   12 条 × 4 角点 ≈ 48 个点、3.6–4 万行手写证书 ⇒ 单件远超 450 行止损线。
   另外 `OxAtanBridge.deltaX_ge_50_of_ybox` 的盒**不含** n1 组的 y4 ∈ [2.4635, 2.65]
   （该引理要求 y4 ≤ 2.463509）⇒ 连 Δ ≥ 50 的分支先决条件都需要一条扩盒引理
   （数值上成立：Δ ≥ 112.5，`logs/05`）。

**成本/带宽**（§7.3 口径）：按现有工具链，导数符号 B&B 每槽千级叶 × 0.3–3 s/叶
+ 点值证书 = 单债 ≥10–25 CPU·h 量级 ⇒ 12 条 ≥120–300 CPU·h，对 HOL 6.2 CPU·h
= **20–50× OVER-BAND**；与 `ox-s2a-box1-rescan-w1` 的「单族 645–810 CPU·h、P1/P2 闸 FAIL」
和 pq ERRATA「269.61–338.92 s/叶 = 75–242× OVER-BAND」同向。
且 pq 文件头 2026-12-02 用户定调为「**先把通用工具磨锐利（Hessian/Taylor 层），
不做单族捷径**」——本批的 432 路线正属后者。故本车道**不**以伪造/半证推进。

## §3 需换 413 的债清单（工单要求的第二项）

**12/12 全部需要值级证书（413 类 DAG 或点值证书二选一）**：`n1_i30`、`n2_i44`、`n3_i30`、
`n1_i7`、`n2_i31`、`n1_i29`、`n1_i43`、`n2_i20`、`n4_i28`、`n1_i40`、`n2_i19`、`n1_i26`。
原因：432 只承载 y4 二阶导，值不等式必须由值级证书给出（12 条的 18 个 `dihY` 值
既不在 432 词表内，也没有任何已对齐的值 DAG 实例）。
**另外 432 类在 y1 上也缺件**：本批的 y1 槽是二阶导（凹性），而现有 `-f''/S` AST
全部写死 `tau.index(4)`（`OX_DEBT_MAP.md` §8.1），y1 的 AST 不存在。
若走值 DAG 路线，12 条各需自己的（盒, B, 线性项, bump, 1/2）实例 + 对齐 + cover；
本车道未生成任何一条。若走点值路线，每债 4 个角点 × 18 个 `dihY` 的 arctan 界。

## §4 缺失引理 / 缺失对象清单（按优先级）

1. `OxValueDag_of_target`：把 12 条目标（18 `dihY` + 线性 + bump，n=1 另有 /2）发射成
   tag 0–7/10 DAG 的生成器 + 实例（当前只有 42 债单 cell 的 413 节点手写实例）。
2. `sRoot_f_eq_target`（对齐）：`AlignKit2.sRoot_f_eqP` 的 Ox 版，逐节点用
   `dihY_eq_atn`/`dihXf_eq_atn_sub|add`/`lmfun_div_two_eq_lin`/`lmfun_eq_zero`/`bump_range`
   收口；当前 0 条。
3. `cover_of_leafList`：值 DAG 的有限盒覆盖组合子（当前 0；`OxCse432` 的 8 叶不是覆盖）。
4. `d2_sign_boxes`：4 单调轴（∂F/∂y_i > 0）+ 2 曲率槽（∂²F/∂y1² < 0；∂²F/∂y4² 定号）
   的盒级证书工具；当前只有 `[2,2.001]⁶` 的 2 阶上界特例。
5. `deltaX_ge_50_widened`：把 `deltaX_ge_50_of_ybox` 的 y4 上界从 2.463509 扩到 2.6508
   （n1 组 6 条需要；数值 112.5–143.3 支持）。
6. `corner_value_12`：4 角点 × 12 条的点值证书（`g4v_corner_value_bounds` 现成，
   但 18 个 `dihY` 逐点 arctan 界需生成）。

## §5 交付物

- `Evidence.md`：盒/结构/角点值/资产边界/复现命令全表。
- `logs/01…07`：全部数值探测原始输出（`python3` 脚本在 `probe/`）。
- `patch.diff`：**NONE**（0 文件改动；无 Lean 产物可交）。`git apply --check` 无对象可跑。
  说明见快照 `NO_PATCH.txt`。
- `SHA256SUMS`：快照内全部文件（27 条 + 自身）；`find … -type l | wc -l` = 0。

## §6 纪律核对

- **HEAD 观察**：派单 Base = `7da8ae4fe`；本车道收尾时主仓 HEAD 已前进到 `2ebfa3bb0`
  （`7da8ae4fe..2ebfa3bb0` 只改 `docs/` 三文件，15 增 4 删，**无 Lean 源码改动**），
  12 条陈述与全部所读资产逐字不变。
- 主仓 tracked 零改动：`git -C ~/repos/kepler-conjecture-lean4 status --short` 空
  （本车道只读；`Nli.lean` 未改，12 条仍 `:= sorry`）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；未起 lean（编译前护栏：在跑 1 lean /
  RSS 6.57 GB / pressure 1，`ps` 实测）；无 `axiom`/`sorry`/`admit`/`native_decide` 新增。
- 未设 agent 超时；未动 42 条 atan2 债、`OxCse432`/`OxGamma4Cell0`/`Packed*` 定义、`.gitignore`。
- 不确定处一律标 UNRESOLVED（限「当前表示 / 当前引擎 / 当前预算」），不判数学 NO-GO：
  12 条命题本身**未被否证**，本车道只否证「432 + 现库件可端到端」这一条路线。
