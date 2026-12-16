# DELIVERY — ox-ribcyxu-9disj-scout-w1

> 车道：`ox-ribcyxu-9disj-scout-w1`（零 Lean / 只读主仓与原版 / 异步）。
> 基线 HEAD `41b02711e`（Lean 落库点 `c9b00f80c`）；工作目录 `/tmp/ox-ribcyxu-9disj-scout-w1`；
> 快照 `~/c17_backup/lane_snapshots/ox-ribcyxu-9disj-scout-w1/`。
> 主仓 tracked **零改动**；未跑 Lean / `lake build` / `auto_gate.sh` / 地图仪器；
> 快照 **0 symlink**。所有脚本 `python3 -I`。

## §0 一句话判词

**9 析取的 wlog/ordered-cone 装配不是数学缺口：它是 ~250–370 行机械 Lean（点级
`by_cases` + 三分 CoverTree），不需要 `gamma4fgcy` 对称性引理。真正的量是锥覆盖叶数
N_cert：本车道 exact-TM-hull replica 实测锥覆盖密度，外推 **N_cert ≈ 4,073–5,002**
（≈4–5×10³；UNRESOLVED 精确值）；packed B′ 终端（10.96 s/叶）⇒ **12.2–15.2 CPU·h**，
总量 **0.78–0.98× HOL 15.6 CPU·h**（带内）；但 **per-leaf 10.96/2.657 = 4.12× > 3×
（OVER-BAND，需用户明批）**。exact 终端（133.7–172.9 s/叶）在 N=4–5k 时 149–240 CPU·h
（9.5–15.4×）⇒ **NO-GO for exact fleet**。
「21,133 叶 fleet / 58.7 CPU·h」与「rcyd route C 127 CPU·h」均为单位错/未收敛快照（ERRATA，§4）。

## §1 9 析取的精确陈述

**HOL**（`reference/flyspeck/text_formalization/nonlinear/ineq.hl:183-200`）：

```
idv = "TSKAJXY-RIBCYXU sym";
盒: y1∈[2.001, 2·hminus], y2..y6∈[2, 2·hminus]
陈述: gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0
      ∨ y1<y2 ∨ y1<y3 ∨ y1<y4 ∨ y1<y5 ∨ y1<y6
      ∨ y2<y3 ∨ y2<y5 ∨ y2<y6
doc: "By symmetry, wlog y1 is largest and y2 is largest among y2,y3,y5,y6"
tags: [Marchal; Flypaper["OXLZLEZ";"TSKAJXY";]; Tex; Cfsqp; Xconvert; Branching]
```

**Lean**（`lean/Kepler/Text/PackingAuto21/Part01.lean:279-289`，逐字同；
目标 `lean/Kepler/Nli/Assembly/Nli.lean:759-763` `nliTskRIBCYXUsym := sorry`）。

8 个 coord-cmp（坐标/方向/常数）：

| # | 析取 | HOL 文字 | Lean 文字 |
|---:|---|---|---|
| 2 | y1<y2 | `(y1 < y2)` | `y1 < y2` |
| 3 | y1<y3 | `(y1 < y3)` | `y1 < y3` |
| 4 | y1<y4 | `(y1 < y4)` | `y1 < y4` |
| 5 | y1<y5 | `(y1 < y5)` | `y1 < y5` |
| 6 | y1<y6 | `(y1 < y6)` | `y1 < y6` |
| 7 | y2<y3 | `(y2 < y3)` | `y2 < y3` |
| 8 | y2<y5 | `(y2 < y5)` | `y2 < y5` |
| 9 | y2<y6 | `(y2 < y6)` | `y2 < y6` |

γ4 支：**严格** `0 < gamma4fgcy y1..y6 lmfun`（HOL `> &0`；sharp 支是 `>= &0`，不同）。
常数：`hminus`（`PackingAuto2.lean:512`）；Lean 包络 `2·hminus ∈ [2.4635, 2.46352]`
（`NliBanks17.lean:189`），`2·hminus < 2·h0 = 2.52`（同文件 195）⇒ lmfun 全在仿射支。
8 个 coord-cmp 的否定合取 = 有序锥 C（y1 最大；y2 在 {y2,y3,y5,y6} 中最大；y4 只 ≤ y1）。
**C 的盒体积份额 = 1/24**（精确：poset 30 个线性扩展 / 720；MC 0.04223±0.00055 复核）。

## §2 HOL 怎么证（两层机制）

### 2.1 bank 本身：`formal_ineqs` 区间证书机（整盒）

| 项 | 值 | 出处 |
|---|---:|---|
| prep 形式（x=y²，析取保持） | — | `prep.hl:35448-35491`；`tags=[Branching]`（`ineq.hl:181`） |
| partition 片 | **96** | `azure/results/ineqs/ineqs1.txt:5794-5889`（实测 96 条 `ineqm`） |
| 96 片体积和 vs root | 78.2548 vs 78.26 | `scripts/parse_hol_leaves.py`（= 分区整盒） |
| pass 箱 | **21,133** | 3 个 urban stdout 的 `pass =` 求和 |
| pass 分布 | min 74 / median 214 / max 529 | 同上 |
| 形式重放 | **56,136.9 s ≈ 15.6 CPU·h** | 96 个 `Time` 求和；单片 175–1263 s |
| C++ informal | 127 s / **81,114 cells** | `qed_log_2012.txt:605` |
| 证书单位 | `Result_pass(int,bool)`+`pp`，磁盘 0 数值 | `certificate.hl:18-36/80-104`；验证时 `m_taylor_cell_pass` 重算（`m_verifier.hl:1495-1510`） |
| 8 个 coord-cmp 的作用 | 每箱的**剪枝**（区间证出任一 `sqrt_xi - sqrt_xj < 0` 即过） | 95/96 片不整体落在任一 coord-cmp 区；pass 和 20,604（97.5%） |

⇒ **HOL 的 21,133 是整盒覆盖的 pass 计数，不是 8 个分支的叶数，也不是锥覆盖。**

### 2.2 wlog / ordered-cone：`merge_ineq.hl` 的 `REAL_WLOG_SIMPLEX` 族（下游，不是 bank 证明）

| 引理 | file:line | 用途 |
|---|---|---|
| `REAL_WLOG_SIMPLEX_LEMMA` | `merge_ineq.hl:1468` | 第一层 max（y1 最大） |
| `REAL_WLOG_SIMPLEX_SYM` | `:1490` | 派生对称 |
| `REAL_WLOG_SIMPLEX_LEMMA2` | `:1502` | 第二层 max（y2 在 {y2,y3,y5,y6} 最大） |
| **`REAL_WLOG_SIMPLEX`** | **`:1524`** | 合并；锥 = `y6≤y1 ∧ y5≤y1 ∧ y4≤y1 ∧ y3≤y1 ∧ y2≤y1 ∧ y3≤y2 ∧ y5≤y2 ∧ y6≤y2` |
| `REAL_WLOG_SIMPLEX_LEMMA2_LE` | `:1821` | min 版；`ztg4` 用（`:2315`） |
| `REAL_WLOG_SIMPLEX_3d` | `:3412` | 3 变量版；gamma3f 三胞用（`:3699`） |

* **全局 wlog**（一次 `MATCH_MP_TAC REAL_WLOG_SIMPLEX`），不是按支 case split；
  应用点 `merge_ineq.hl:1674-1690`（`TSKAJXY_DERIVED4`，从 `tsk` 假设出发）。
* 三条对称义务 = `gamma4fgcy_sym12/23/03`（`merge_ineq.hl:1235/1259/1283`）
  + `delta_y_sym` + `rad2_y_sym`；锥约束与 `ineq.hl:183` 的 8 个 `<` **逐对互补**。
* **bank 是 `tsk` 的假设被消费**；wlog 不参与 bank 的证明。
* sharp 支对照：`sharp_theorems.hl:102` `TSKAJXY_RIBCYXU_SHARP`
  = γ4(2,2,2,2,2,2)=0；HOL 验证 `cells(1)`/0 s（`qed_log_2012.txt:606`）；
  Lean 已有 `Gamma4Sharp.gamma4_at_regular`（`Gamma4Sharp.lean:192`）。

（逐条机制与原文见 `ARCHAEOLOGY.md`。）

## §3 Lean 缺口与规模（回答 Q3/Q4）

### 3.1 缺口（全部是机械件，无新数学）

已有：413 节点 tag-11 DAG（`OxRibcyxuData.lean:42`）、bridge（`OxRibcyxuBridge.lean:31`）、
pshapes widening + `sRoot_f_eq_shape`（`OxRibcyxuAlign.lean:37-147`）、exact 终端
`checkNLI6M`（133.74 s/叶，`OxRibcyxuData.lean:482`）、packed B′ `pCheckXT`
（10.96 s/叶，`PackedRuleXTight.lean:163/225/261` + `OxLeafTight.lean:66/129`）、
覆盖树骨架（`QACoverAssembly.lean:45-180`）、`ribBankBox`/`hminus` 包络
（`OxRibcyxuData.lean:524`、`NliBanks17.lean:189`）、explicit-premise 模板
（`IyouSharpV2.lean:728`）、三条 γ4 对称（`PackingAuto21/Part02.lean:3860/3886/3910`，
private；**闭 bank 不需要**，证 `TSKAJXY_DERIVED` 才要）。

缺（签名见 `GAP.md` §2）：

1. `ribCone`（8 条 ≥） + `bank_TSKAJXYRIBCYXUsym_of_cone`（点级 `by_cases` + `push_neg`）：
   **40–60 行**。
2. `RibConeLeaf` / `RibConeTree`（leaf / disj / node）/ `okB`/`ok` / `covers_cone`
   （`disj` 支用 `linarith` 与 C 矛盾）：**≈170–250 行**。
3. `assembly_bank` + root 包含：**40–60 行**。
   ⇒ **合计 250–370 行**，与 `QACoverAssembly.lean`（270 行）同量级；编译量级 10² s。

### 3.2 锥覆盖实测（关键量；SAMPLE/BUDGET 标注）

规则 = Lean 树的规则：盒完全落在某正 coord-cmp 区（`hi i < lo j`）→ disj leaf（零 cert）；
否则 exact TM-hull slack（413 节点 replica，L0 slack = 0.367620276 与落库件一致）> 0 → cert leaf；
否则按最宽维二分；只探与 C 相交的盒。

| 战役 | 结果 | cert 叶 | 覆盖 |
|---|---|---:|---|
| 角点邻域 `[2.001,2.051]×[2,2.05]^5` | **跑完**（257 eval，87 s） | **110** | 完全覆盖 C∩子盒（子盒 = C 的 0.16%） |
| 全盒锥 DFS high-first | BUDGET 6000，停于 4,372 eval（深叶有理数爆炸） | **1,728** | 盒体积 4.009% = **C 的 96.2%** |
| 全盒锥 DFS low-first | **跑完** 4,000 eval | **1,416** | 盒体积 0.0682% = **C 的 1.64%** |

密度与外推：
* high 区：1,728 叶覆盖 C 的 **96.2%**（密度 1,796 叶/单位 C 份额）。
* low 带（最难）：1,416 叶覆盖 C 的 **1.64%**（密度 86,510 叶/单位 C 份额）。
* 未覆盖 2.15% 的 C（low 带外侧）：按 low 密度的 1/2–1× 估 **929–1,858 叶**
  ⇒ **N_cert ≈ 4,073–5,002（记 ≈4–5×10³；UNRESOLVED 精确值，需 Phase 0 收敛）**。
* 标定：角点接受宽度 1/256（`logs/slack_corner.txt`）；bulk 1/32、high 1/16
  （`logs/branch_width.txt`）；分支可行（sqrt 参数区间）w≤1/8 全 OK。
* 每叶变动内容 = **42 个必要有理数**（6 个 lo + 6 个 hi + 9 个 sqrt×4；`cq/wq` 可由 lo/hi 导出，若物化则 60 个；op hist
  `{0:11,1:6,2:120,3:132,4:110,5:9,6:9,7:2,11:14}`），即 **336 B/叶**内容下界（物化 cq/wq 则 480 B）。

### 3.3 成本（N = 4–5×10³，实际外推区间 4,073–5,002）

| 终端 | s/叶 | N=3k | N=4k | N=5k | vs HOL 15.6 h |
|---|---:|---:|---:|---:|---|
| packed B′ `pCheckXT` | 10.96 | 9.1 h (0.59×) | 12.2 h (0.78×) | 15.2 h (0.98×) | 带内 |
| exact `checkNLI6M` | 133.74 | 111.5 h (7.1×) | 148.6 h (9.5×) | 185.8 h (11.9×) | OVER |
| exact 16-leaf marginal | 172.85 | 144.0 h (9.2×) | 192.1 h (12.3×) | 240.1 h (15.4×) | OVER |

⇒ **packed 是唯一可能带内的终端**；exact 在 N≥3k 时已 ≥9×，NO-GO（不是数学，是方法/表示）。

## §4 与 21,133 叶 fleet / rcyd route C / exact 1,014.7 h 的对照（两处 ERRATA）

**Q4 的直接回答**：9 析取 bank **既不是「替代 21,133 叶 fleet」，也不是「只替代 8 个 coord 分支」**。
实测锥覆盖 **N_cert ≈ 4–5×10³**（§3.2），即相对 HOL 整盒 pass 数缩到 ~1/4.5。
- 21,133 是 HOL 的**整盒 pass 箱数**（96 片），不是 Lean fleet，也不是锥计数。
- 8 个 coord-cmp 是**点级补集**：它们的否定合取 = 锥 C；装配把 cert 义务从整盒缩到 C（1/24），
  其余点由 `linarith` 关闭（零 cert）。所以是「**把 fleet 的覆盖域缩到 C**」，
  不是替代某个分支的证书。
- **ERRATA-1**：pq/`nli-campaign` 的「21,133 叶 × 10.96 s = 58.7 CPU·h」是
  HOL pass 数 × 我方 per-leaf 的**单位混乘**；只能当量级投影，不能当 fleet 已定。
- **ERRATA-2**：`rcyd-close-w1` DELIVERY 的「V6 ≈19k 叶 ⇒ 127 CPU·h」是
  3,600 s 截断快照：`rcys_data.json.gz` 实测 18,570 accepted 叶仅覆盖盒体积 **3.666%**
  （dim2–5 只探到上半 1/16）⇒ 全盒 ≥5.06×10⁵ 叶 ≈ **3,370 CPU·h**（24 s/叶），不是 127。
  「rcyd route C ~127 CPU·h」**不能**作为成本锚。
- **exact 1,014.7 CPU·h = 21,133 × 172.85 s** 同样是单位错；真实 exact 全量 =
  真实叶数 × 133.7–172.85 s（锥覆盖 N=4–5k ⇒ 149–240 h）。
- **`γ4/2 > 0.0057` 在 RIBCYXU 盒上为假**：盒上 γ4/2 最小 = **4.1169e-5**
  （角点 `(2.001,2,2,2,2,2)`；`logs/min_profile.txt`）。QITNPEA 的 margin 常数
  差 139×，RIBCYXU 的叶终端的 margin 必须 ≤4.1e-5（或按叶给）。

## §5 GO / NO-GO（只钉对象/表示）

| 对象/表示 | 判词 | 依据 |
|---|---|---|
| **9 析取装配本身**（`bank_…_of_cone` + 三分树） | **GO** | 250–370 行机械 Lean；无新数学；QACoverAssembly 同构；不需要 γ4 对称 |
| **packed B′ 锥 fleet（N≤15,366）** | **GO（条件）** | N 实测外推 **4,073–5,002**；总量 12.2–15.2 CPU·h = 0.78–0.98× HOL；条件 = Phase 0 收敛证明 N≤15,366 + D5 per-leaf 4.12× 用户明批 |
| **exact 终端锥 fleet** | **NO-GO（表示）** | 133.7–172.9 s/叶 ⇒ N=4–5k 时 149–240 h（9.5–15.4× HOL） |
| **「21,133 叶 fleet」** | **NO-GO（单位错）** | 21,133 是 HOL 整盒 pass 数；真实全盒 Lean 覆盖 ≥5×10⁵ 叶（rcyd 3.67% 快照），锥覆盖才是 10³ 量级 |
| **`γ4/2>0.0057` 终端** | **NO-GO（假陈述）** | 盒上最小 γ4/2 = 4.1169e-5；须改常数/按叶 margin |

D5 的明批请求（不得自批）：per-leaf **4.12×**（10.96 s vs HOL 2.657 s/pass）= `OVER-BAND`；
总量在带内（0.78–0.98×）**不构成豁免**。若用户只批总量不批 per-leaf，D5 记 OVER-BAND 且不推进 fleet。

## §6 工单（GO 时的最小车道）

**Phase 0（零 Lean，续跑本车道脚本）**：锥覆盖跑到收敛，出 `coneTree.json`：
每 cert leaf 的盒（6 有理端点）+ 每 disj leaf 的 (i,j)；**N_cert 实测值**。
判据：N_cert × 10.96 s ≤ 80 h（N≤26,277）且 ≤ 3× HOL（N≤15,366，packed）。

**Phase 1（装配，≤400 行，1 车道）**：`GAP.md` §2 的签名；树数据由 Phase 0 生成；
在 `OxRibcyxuData.ribBankBox`/`NliBanks17` 包络上闭合；标准三、零 sorryAx。
验收：`#print axioms bank_TSKAJXYRIBCYXUsym_of_cone`/`covers_cone` 标准三。

**Phase 2（fleet 发射）**：用现成 `emit_gamma4.build_dag`（换 lo/hi）+ `OxLeafTight`
模板；每叶 `pCheckXT = true`（`decide +kernel`，10.96 s/叶）；先 1 叶与 `ribCert`
逐节点 diff（只有 sqrt 括号/盒端点变）；生成器用 dyadic-outer 舍入控制有理数规模
（本车道实测深叶精确 Fraction 可慢到 >10 min/箱，见 §7 注）。
**建议共享 DAG 形态**（每叶只 42 有理 override）以把 D2/D3/D4 压到下界；
若 kernel 不能归约参数化 cert，则退回整叶物化（D2 74× 下界，需明批）。

**Phase 3（接线，编排者）**：`Nli.lean:763` `:= Kepler.Text.assembly_bank coneTree …`；
`#print axioms nliTskRIBCYXUsym` = 标准三、零 sorryAx；SORRIED 367→366；
patch 相对 `c9b00f80c`。

## §7 纪律与 UNRESOLVED

* 零 Lean、未跑 `lake build`/`auto_gate.sh`/地图仪器；主仓 tracked 零改动；
  快照 0 symlink；脚本全部 `python3 -I`；无 timeout。
* UNRESOLVED：
  1. **N_cert 收敛值**（本车道 BUDGET 3,276/3,752 eval；需 Phase 0 续跑）。
  2. **HOL peak RSS**（D5 的 RSS 分量无原版数据）。
  3. **`pass` 与 `cells` 的严格关系**（81,114/21,133 = 3.84；HOL 文档未定义）。
  4. 深叶 emitter 的精确 Fraction 可慢到 >10 min/箱（low-first 在 3,276 eval 后卡在
     一个深箱 >10 min）——这是 probe/生成器的工程项，不是 Lean 成本；生成器须用
     dyadic-outer 舍入（rcyd 的 `to_dy_outer` 同款）。
