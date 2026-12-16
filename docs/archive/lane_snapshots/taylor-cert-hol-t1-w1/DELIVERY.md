# DELIVERY — taylor-cert-hol-t1-w1（HOL `m_taylor_interval` 精确算术口径）

- **对象**：TaylorCert 的 order-2 point-center Taylor model **叶单元**（一次多项式 +
  二阶余项），与 HOL `m_taylor_interval` / `m_taylor_cell_pass` 同对象。
- **HOL 参照**：`reference/flyspeck/formal_ineqs/taylor/theory/multivariate_taylor.vhl:2411-2417`
  （`m_taylor_interval`）、`:2407-2410`（`second_bounded`）、`:33-36`（`m_lin_approx`）、
  `:781-783`（`m_taylor_error`）、`:1290-1318`（余项/上界）；
  搜索侧 `informal/informal_taylor.hl:61-141`、`informal/informal_search.hl:42-200`；
  replay 侧 `verifier/m_verifier.hl:291-315,1430-1455`、`verifier/certificate.hl:18-284`；
  生产参数 `azure/main_verifier.hl:34`（pp=6）、`verifier/m_verifier_main.hl:559`（max_depth=200）。
- **我方基线 commit**：`8fc11269187e4b17ba3e987700934933760bc004`（只读；零 Lean/零主仓改动）。
- **判定**：**OVER-BAND（需用户明批）** —— D5 每叶成本 **75–242×** HOL；D1/D3/D6 = PARITY，
  D2/D4 = STRUCTURAL-DIFF（已给可实现下界）。**另有两条单位口径 ERRATA 必须先入 pq。**

## 六维表（六维全量；证据见 `Evidence.md`，卡片见 `PARITY_CARD.md`）

| 维 | HOL 原值（出处） | 我方目标 | 倍率 | 判定 |
|---|---|---|---|---|
| D1 义务数 | 每 pass 叶 = 1 `m_cell_pass` ← 1 `m_taylor_interval`（4 合取）+ 1 上界 + 1 符号；数据事实 46（18 域 + 7 点 f/∇f + 21 箱 ∂²f），区间求值 28（`multivariate_taylor.vhl:2411-2417,33-36,2407-2410,1175-1184,1310-1318`）。族级：OXLZLEZ 230 prep 箱 → 7,318 语句箱 → **1,601,434 pass 叶**（中位 199/语句箱） | 每叶 1 `pos_of_slackN`；数据 56 区间端点（v2+g12+e42）+ 箱/中心/w 24 = 80 有理数（现 `Jet` 满矩阵 110）（`NLI6/Sem.lean:79-89`；`Jet6.lean:40-47`） | 1.0× | PARITY |
| D2 证书单位 | 磁盘 0 数值：`Result_pass(int,bool)` + 每节点 `{pp}`；分裂只存 (维,侧)，子域由 float 中点重算；f/∇f/∂²f 全在核内重算（`certificate.hl:18-26,197-284`；`m_verifier.hl:1430-1455`；`m_taylor.hl:741-767`） | 必须物化/证明 80 有理数/叶；`m_cell_domain` + `e_mem`（全箱）必须由 checker 认证 | 结构不可比 | STRUCTURAL-DIFF（SD-2；下界 500 B/叶） |
| D3 源码字节 | 叶路径手写源 **592,528 B / 15,580 行**（20 文件；命令 `Evidence.md` §E.7） | kit 318,116 B + 生成器 357,661 B = **675,777 B**；TaylorCert checker 未写（UNRESOLVED） | 1.14× | PARITY |
| D4 产物字节 | **≈0**（LCF 内存定理；证书树若落盘 ≈32–48 B/叶 [EST]） | 实测 `C549NLI0` olean **1,278,992 B**（93 节点叶；源 15,308 B）；内容下界 **500 B/叶**（`data/min_leaf_cert_sample.bin`） | vs 0 不可比；vs 下界 **2,558×** | STRUCTURAL-DIFF（SD-1；目标 ≤1.2× 下界 = 600 B/叶） |
| D5 计算成本 | 每 pass 叶 **1.402 s**（全量加权）/ **3.606 s**（OXLZLEZ）/ **2.172 s**（TSKAJXY）；每语句箱中位 199 叶（azure 日志实解析，`Evidence.md` §E.1） | 现引擎 **269.61–338.92 CPU·s/叶**（SAMPLE(2) 叶，736 节点 AST；未分段 967.10 s）；C549 93 节点叶单价 UNRESOLVED | **75–242×** | **OVER-BAND（需用户明批）** |
| D6 信任类别 | HOL Light 内核（LCF）+ ML 区间算术（只经内核原语）；search 不受信；无额外公理；区间值 = base-200 精确有理数（`float_theory.hl:28-44`；`interval_arith.hl:15-17`） | Lean 4 内核 + `decide +kernel`；kit 无 `axiom/sorry/admit/native_decide`；标准三 | 1.0× | PARITY |

## 结论摘要（HOL 的中心/二阶/余项口径，3–5 句）

1. **中心**：生产取盒中点（ML：`float_inv2 * (x + z)`，加法**上取整**；
   `informal_taylor.hl:61-77`；形式同式 `m_taylor.hl:244-260`），分裂取最宽 `w` 维、
   在父中心 `y_j` 处二分（`informal_search.hl:42-48,183-200`；C legacy
   `informal_code/interval_code/recurse.cc:541-551` 用 double 中点，舍入不同，不得混用）。
2. **f(c)、∇f(c)**：在点 `y` 的**退化区间** `[y,y]` 上做区间求值（不是精确点，
   是 base-200、pp 位、外向舍入的**区间**）；形式 replay 逐叶重算
   （`informal_taylor.hl:98-99`；`m_verifier.hl:1430-1455`）。
3. **二阶/Hessian**：**全箱** `∀x∈[x,z]` 的 ∂²f 区间（`second_bounded`,
   `multivariate_taylor.vhl:2407-2410`），不是点值；`dd_bounds_list` 下三角 21 项（n=6）。
4. **余项**：`err = Σ_i w_i (w_i|∂²_ii|_box + 2Σ_{j<i} w_j|∂²_ji|_box)`，
   上界 `f_hi + Σ_i w_i|df_i| + err/2`；形式定理 `m_taylor_error_lemma` 给
   `|f p − (f(y)+∇f(y)·(p−y))| ≤ dd_bound/2` ⇒ **多项式部分是一次（仿射），没有二次项**
   （`multivariate_taylor.vhl:781-783,1230-1235,1290-1318`；`real_taylor2_bound:737-743`）。
5. **判定/精度**：`interval_arith x (lo,hi) ⟺ lo ≤ x ≤ hi`；base=200、min_exp=50、
   pp=base-200 尾数位数、外向舍入；生产初始 pp=6、adaptive 每节点 pp∈[1,6]
   （`arith_options.hl:11,21`；`informal_nat.hl:125-160`；`azure/main_verifier.hl:34`；
   `informal_verifier.hl:137-157`）。

## 关键 file:line（全部）

见 `Evidence.md` §E.2–§E.10 的 40 条引用索引；下面是最关键的 10 条：

| 事实 | 位置 |
|---|---|
| `m_taylor_interval` = `m_cell_domain ∧ diff2c_domain ∧ m_lin_approx ∧ second_bounded` | `taylor/theory/multivariate_taylor.vhl:2411-2417` |
| `second_bounded` 全箱 ∂²f | `:2407-2410` |
| `m_lin_approx` 点 f/∇f | `:33-36` |
| `m_taylor_error`（全箱 Σ w_i w_j·abs(∂²)） | `:781-783` |
| `m_taylor_error_lemma`（仿射 + dd/2） | `:1290-1296` |
| informal 中点/w + 点 vs 箱求值 | `informal/informal_taylor.hl:61-77,98-103` |
| 最宽维二分 + 深度 200 | `informal/informal_search.hl:183-200`；`verifier/m_verifier_main.hl:559` |
| leaf checker（pass 分支） | `verifier/m_verifier.hl:291-315,1430-1455` |
| 证书树 = (int,bool)+pp，0 数值 | `verifier/certificate.hl:18-26` |
| 生产 `try_mono = failwith` | `azure/formal_ineqs-nat/informal/informal_search.hl:130` |

## PARITY CARD

完整卡片见 **`PARITY_CARD.md`**（六维 + 判定 + 消除路径/下界）。摘要：

- **D1 PARITY**、**D3 PARITY**、**D6 PARITY**；
- **D2 STRUCTURAL-DIFF（SD-2）**：HOL 0 数值、我方最小 80 有理数/叶；
  可实现下界 **500 B/叶**（80 × 50 bit，pp=6 base-200；实测样板
  `data/min_leaf_cert_sample.bin` = 500 B，文本版 2,791 B）；
- **D4 STRUCTURAL-DIFF（SD-1）**：HOL ≈0；实测最小叶 olean **1,278,992 B**
  （C549 93 节点），内容下界 500 B ⇒ 现表示 2,558× 下界，目标 ≤600 B/叶；
- **D5 OVER-BAND（需用户明批）**：75–242×；消除路径 ①736→93 节点（≈8×）
  ②每节点 0.37 s → HOL 0.02–0.04 s（≈10–18×）③证书携带局部链使内核只核 10² op；
  复测点 = C549 93 节点单叶 `decide` wall，目标 ≤4.3 s/叶。

## SPEC_NOTE（给两个下游 lane 的 3 个关键要求；全文 `SPEC_NOTE.md`）

1. **Hessian 必须是全箱包络**，不是点值：`∀x∈箱, ∂²_{j,i}f(x) ∈ H_int[i,j]`
   （HOL `second_bounded`）。只带 H(c) 的证书不 sound；要 sound 必须
   （a）重放 ∂²f 的区间表达式，或（b）点值 + 认证三阶/Lipschitz 界（HOL 无三阶机制，
   属新义务），或（c）细分到点值够用。
2. **多项式部分是一次**：`f(c) + ∇f(c)·(x−c)`，二阶只进 `err/2`；若 Phase 1 的
   「order-2」指二次多项式项，那是另一个对象（需三阶余项），不得标「HOL 同形」。
3. **箱/中心/w 与舍入口径必须显式**：证书带 `lo/hi/c/w` 并验 `m_cell_domain`
   （`w` 是 `max(y−x,z−y)` 的**上界**）；生成器与 checker 若用路径重算中点，必须
   同一种算术（base-200/pp/上取整）；`max_width=1e-10` 与 `eps` 在生产路径不读，
   不得写「宽度阈值终止」。生成器必须报 ε_H（箱包络宽度）与 ε_3（三阶余项）两量。

## ERRATA（必须先入 pq；证据 `Evidence.md` §E.1、`SPEC_NOTE.md` §C）

1. **「HOL 7,318 叶」= 语句箱数，不是叶数**：OXLZLEZ 230 个 prep.hl 箱 → 7,318 个
   azure 语句箱 → **1,601,434 个 pass 叶**（中位 199/语句箱）。`hashes.txt` 的
   7,318 与 `prep.hl` 的 230 是本车道实数的。
2. **「HOL 372.5 CPU·s/叶」= 每语句箱成本**（757.3 h / 7,318）；每 pass 叶实测
   **1.402 / 3.606 / 2.172 s**（全量 / OXLZLEZ / TSKAJXY）。我方「269.61–338.92 s/叶
   = 0.72–0.91× HOL」是**单位错**；正确是 **75–242× OVER-BAND**。
3. **「二阶数据按点算」= 错**（全箱）；**「m_taylor_interval 有二次项」= 错**（仿射）；
   **「HOL 紧度来自点精确二阶数据」= 因果错**（仿射点 f/∇f + 全箱 Hessian 区间 + pp=6）。
4. **oracle 72 叶不是同对象**（点 Hessian/二次项），只能当上限探针，不能当 parity 目标。

## UNRESOLVED（缺什么才能定）

1. **HOL 757.3 CPU·h 的阶段拆分**：日志只印总时间（搜索+形式），tex 表只对 9 条基准给
   formal 列；缺 OXLZLEZ 逐条的 formal/total 拆分 ⇒ 无法把 3.606 s/叶拆成
   「搜索 / 形式」两段。**缺**：原版运行时 `--print-formal-only` 或 tex 表全量。
2. **HOL 每叶表达式的 DAG 节点数**：我方 C549 是 93 节点；HOL 自身的 ∂²f 表达式 DAG
   节点数未测（只能从 `eval_interval_fun` 的 AST 数，需原版跑一次或静态数 AST）。
3. **我方 C549 93 节点叶的 kernel 单价**：本车道零 Lean，未测；8,608 族的
   269.61–338.92 s 是 `ox-s2a-box1-rescan-w1` 的 SAMPLE(2) 继承值（736 节点）。
4. **oracle 72 叶的构造**：是点 Hessian 代入 HOL err 公式，还是二次多项式 + 三阶余项？
   决定它是「不 sound 的诊断」还是「另一个对象」；缺 oracle 脚本/文档。
5. **adaptive pp 的节点分布**：生产 `find_p` 每节点 pp∈[1,6]；各 pp 的节点直方图未导出
   （日志只印进度）。
6. **TaylorCert 新 checker 的源码/olean 下界**：checker 尚未写；D3 的 675,777 B 不含它。
7. **硬件归一化**：HOL 时间是 azure 2014 VM，我方是本机；卡上倍率未做跨机校正
   （若校正，只会让 HOL 更慢、倍率更大，不改变 OVER-BAND 结论）。
8. **7,318 语句箱与 230 prep 箱的映射规则**：每原箱 31.8 子箱的生成在 `Scripts.exec`/prep
   脚本里，本车道未逐行核（只用了计数与 `ineqm` 语句形状）。
9. **HOL 全量 CPU·h 与既有 recon 的 4,245.3 h 不一致**：本车道从 `urban/` 得
   9,274.9 CPU·h（23,235 个有 pass+time 的唯一 id），`output/` 另有 1,010.6 h
   （5,183 个有 time 无 pass 的 id）；既有 recon 的 4,245.3 h / 15,965 条的去重口径
   无法从本解析复现。D5 只用「每叶」比值，不用总量；总量差异 UNRESOLVED。
10. **生产 `Verifier`/`verifier/interval_m/` 模块不在 `reference/`**：azure 日志加载了
   `verifier/interval_m/{report,interval_ops,univariate,line_interval,taylor}.hl`
   （见 `out-extra/.../stdout:107-112`），但 `reference/` 中不存在该目录；nat 驱动
   `azure/formal_ineqs-nat/verifier/m_verifier_main.hl:733-757` 调 `Verifier.run_test`。
   可读的只是 `formal_ineqs/`（非 nat）的 `M_verifier` 路径 + nat 的 `m_taylor.hl`
   （数学同式：`azure/formal_ineqs-nat/taylor/theory/multivariate_taylor.hl:1210-1217`）。
   ⇒ 生产 leaf checker 的**代码级**细节 UNRESOLVED；不影响本卡的数学口径与 per-leaf 时间。

## 给编排者的一句话行动建议

**先把两条单位 ERRATA 写进 `docs/priority-queue.md` 与 `docs/taylor-cert-layer.md`
（7,318 = 语句箱、每叶 1.4–3.6 s、D5 75–242× OVER-BAND 交用户明批），再按
`SPEC_NOTE.md` 的 80 字段全箱 Hessian 格式发 `taylor-cert-format-bench-w1`
（500 B/叶下界 + 3 条负控），不要按「每叶 0.72–0.91× HOL」的前提开生成器量产。**
