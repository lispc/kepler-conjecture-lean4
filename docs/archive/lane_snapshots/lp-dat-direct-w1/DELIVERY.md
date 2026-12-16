# DELIVERY — `lp-dat-direct-w1`（原版 `.dat` → Farkas → 内核 checker 端到端直导，LP pilot）

- 日期：2026-12-02。主仓 HEAD 收线时 `e410281a6`（开工时 `c94026be2`；期间其他车道推进，
  **本车道零 tracked 改动**，`git status --porcelain` 空）。
- 工具链：Lean **4.32.2**（`leanprover/lean4:v4.32.2`，`lean/lean-toolchain` 默认）。
- 工作目录 `/tmp/lp-dat-direct-w1/`；快照 `~/c17_backup/lane_snapshots/lp-dat-direct-w1/`
  （0 symlink）。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；未删既有 sorry；未改任何陈述/定义；
  未动 certtm/bb_arb；**未重跑 SoPlex**（全部数据从 `reference/flyspeck/formal_lp/glpk/binary/*.dat`
  解码 + `gen_farkas.py` 的族表实例化）。
- 输入结论来源：`hol-cert-import-recon-w1`（RECON.md / FORMAT_SPEC.md / sweep.py）；
  对比基线：`certkit-pilot-w1`、`lp-packed-fleet-w1`。

---

## §0 判词（严格限定对象）

**PASS（限定：`easy_4.dat` 的 3 个 bound 终端、当前表示/当前内核 checker/本机预算）。**

1. **证书数据直导成立**：`.dat` 的 `(precision, family, indices, int64 multipliers)` 经
   `parse_lpcert` + `gen_farkas.instantiate` 展开、追加 HOL lnsum 行（`-Σ ln ≤ -12`，
   10^(3p) 尺度，mult 1）后，得到 `LpFarkasCoreCol`；`farkas_precheck` 与 Lean 内核
   `farkasCheckCol` **双向一致**（3/3 终端；列和 ≡ 0、rhs 加权和 < 0）。
2. **族覆盖缺口在 checker 层被完全绕过（YES）**：
   - `gi342 t0` 需要 `yy10`（桥 `Fam` 79 构造子里没有）→ 内核 check PASS；
   - `gi630 t2` 需要 **11 个桥外族**（`azim2c, azim3c, ineq20, ineq52, ineq73, ineq74,
     ineq102, tau5h, tauB4h, yy10, yy15`）→ 内核 check PASS。
   - **直导的 Lean 侧完全不出现 `Fam`/`modelOf`/`rowOf`/族实例化**：数据是字面整数
     （稀疏行 + rhs + mults），checker 只做整数线性代数。因此
     **`lp-packed-fleet-w1` 的「809/1000 需要 62 个桥外族」这一缺口，对证书检查路径不再成立**
     （证明/数据层），无需扩 `Fam`、无需 DEF-FIX。
3. **但不能写成「债务可闭」（NO）**：同一份字面行要接回 `LpIneqs`/`lp_main_estimate`，
   仍需**逐族的语义覆盖桥**（把每个字面行证成模型行的弱化形）。直导只把「族类型封闭
   inductive + 每终端内核实例化」换成「字面行 + 逐族语义引理」，**不减少族语义的总量**；
   它去掉的是 **DEF-FIX 阻塞**（新族可纯新增，不改既有 `Fam`）。
4. **成本判词**：现有 checker 是 **O(rows×cols) 稠密**检查，直导可跑但**不可按现形态外推全库**
   （见 §6：≈1,950 CPU·h / ≈280 GB olean [EST]）。降本需要两个**纯新增**优化
   （O(nnz) 稀疏 checker、packed 数据），本车道未实现。

> 一句话：**数据能导、checker 认账、族缺口在 check 层绕过；语义桥与成本仍是下一张工单。**

---

## §1 终端表（本车道实测）

| 角色 | 文件 / 图 / 终端 | hid | p | rows | cols | nnz | 族数 | 桥外族 |
|---|---|---|---:|---:|---:|---:|---:|---|
| 对照（17 族全在桥内） | `easy_4.dat` #58 t0000 | 105844038257 | 3 | 96 | 104 | 242 | 17 | 0 |
| **809 缺族见证** | `easy_4.dat` #342 t0000 | 98820964802 | 3 | 409 | 277 | 893 | 64 | **1**（`yy10`） |
| 加压（多缺族） | `easy_4.dat` #630 t0002 | 47656451975 | 3 | 460 | 320 | 970 | 66 | **11**（见 §0.2） |

- 任务要求 1–2 个终端；本表 3 个 = 要求的 2 个（对照 + gi342）+ **1 个加压补充**（gi630 t2，
  11 缺族）；加压终端不改变判词，只加强「多缺族」证据。
- 下标是**分裂后**面表下标（`terminal_records`，recon §3.3/§6 的坑已按记录面表处理）。
- 行数 = constraints + targets + bounds + 1 行 lnsum；`nnz` 含 lnsum 行。
- `easy_4.dat` 全 bound（0 infeasible）；`gi630 t2` 是多终端图的第 3 个终端，证明分裂下标
  处理正确。

---

## §2 数据直导（Python 侧，零求解）

### 2.1 生成规则（与 recon/FORMAT_SPEC 一致）

1. 每终端：`decode_terminal` → `terminal_records` 取**分裂后**记录面表 → `Hyp`；
2. 对 `cons` / `tgts` / `bnds` 三段逐项 `instantiate(name, k, H, S=10^p)`：系数
   `floor(a·10^p)·D`，rhs `ceil(b·10^p·D)`（`D=10^p`；界族/目标族 `scaled=1`，
   `instantiate` 内建），乘子 = `.dat` int64 直译；
3. 追加 **HOL lnsum 行**：列 = 全部 `('ln', node)`，系数 `-10^(3p)`，rhs `-12·10^(3p)`，
   mult `1`（与 landed `LPRecipeG5Sample00.row3Main` 同形：`-1e9 / -12e9 / mult 1`）；
4. 列序：`qty_order`（azim…tau）+ 实例下标；稀疏存 `(col, coef)`；Lean 侧由
   `LpSparse.mk` scatter 成稠密列。

### 2.2 逐叶 precheck（`farkas_precheck` 镜像）

| 终端 | v=10^(3p) | 加 lnsum 前 rhs_sum | 余量 | 余量% | 加 lnsum 后 rhs_sum | 列和 | flags |
|---|---:|---:|---:|---:|---:|---|---:|
| sample00 | 1e9 | 11,895,471,773 | 104,528,227 | 0.87% | **-104,528,227** | 全 0 | 20 |
| gi342 | 1e9 | 11,589,874,210 | 410,125,790 | 3.42% | **-410,125,790** | 全 0 | 229 |
| gi630 t2 | 1e9 | 11,372,973,883 | 627,026,117 | 5.23% | **-627,026,117** | 全 0 | 178 |

- **残留恒等式**（不加 lnsum 行）：3/3 终端残差**恰好**在全部 `('ln',node)` 列上等于
  `+10^(3p)`、其余列精确 0（`ok_residual=True`）。这是 recon 1,134/1,134 抽样的同款结论在
  本车道 3 个真实终端上的复现。
- `flags` = `gen_farkas` 的 near-integer 提示（body 族系数贴近取整边界）；本车道 3 个 p=3
  终端均**未造成失败**，仅记账。
- 生成器 `gen/direct_import.py` **未改动** `parse_lpcert.py` / `gen_farkas.py`；recon 建议的
  "`core_of()` 放开 bound" 由本脚本新增的 `build_core()` 实现（约 250 行，含 Lean 发射与
  JSON 台账），对既有工具零 patch。

---

## §3 Lean 侧接线与实测（fresh 池；全部本机 `/usr/bin/time -l`，`nice -n 19 lean -j 1 --threads=1`）

### 3.1 表示

- 叶子只 import **已有** `Kepler.Text.LP.farkasCheckCol` / `farkasCheckCol_sound`（`LPFarkas.lean`）
  与 `farkasCheck_rowCoreOf`（`LPFarkasCM.lean` 的车道 flat 拷贝 `LPFarkasCMFlat`）；
  **未新增 checker、未改陈述**。
- `LpSparseKit.lean`（36 行，纯定义）把稀疏行 scatter 成 `LpFarkasCoreCol`；内核 `decide`
  展开它后检查的是**稠密核**，soundness 仍由 landed `farkasCheckCol_sound` 承担。
- 每叶四个声明：`core_shape`（`coreShapeCol`）、`core_check`（`farkasCheckCol`）、
  `row_check`（行主序像经 `farkasCheck_rowCoreOf`）、`core_unsat`（`farkasCheckCol_sound` 的
  直接实例）。
- `set_option maxRecDepth 100000` / `maxHeartbeats 0`（与 landed `Kepler/LP/T*.lean` 同款）。

### 3.2 实测（同一 fresh 池；`decide = 全叶 wall − 仅数据模块 wall`）

| 表示 | 终端 | rows×cols | wall/s | 仅数据/s | decide/s | RSS/GB | olean/B | 源/B | 源/行 | RC |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **sparse** | sample00 | 96×104 | **7.28** | 2.01 | 5.27 | 2.27 | **1,135,096** | 6,829 | 92 | 0 |
| **sparse** | gi342 | 409×277 | **76.45** | 8.07 | 68.38 | 9.68 | **3,874,864** | 21,178 | 253 | 0 |
| **sparse** | gi630 t2 | 460×320 | **97.32** | 8.63 | 88.69 | 11.87 | **4,255,736** | 23,073 | 278 | 0 |
| dense | sample00 | 96×104 | 10.94 | — | — | 1.82 | 4,666,368 | 37,666 | 146 | 0 |
| dense | gi342 | 409×277 | 325.30 | — | — | 6.25 | 61,357,648 | 361,125 | 320 | 0 |

- **sparse vs dense**：同一终端同一数据，gi342 从 325.30 s → 76.45 s（**4.25×**），
  olean 61.36 MB → 3.87 MB（**15.8×**）；dense 的 olean 几乎全由字面量构成
  （data-only 61.34 MB vs 全叶 61.36 MB）。**dense 字面量表示是本车道的负结果，不入推荐路线。**
- sparse 的 RSS 反而更高（gi342 9.68 GB vs dense 6.25 GB）：scatter 在内存里建稠密列 +
  稀疏数据同时在世。仍在 24 GB 护栏内。
- 每 cell 的 decide 成本：0.53 / 0.60 / 0.60 ms（近似线性）。
- 数据模块成本：≈0.019 s/行、≈9.4 KB olean/行；定理只加 ~15 KB olean。
- 空洞性负控（`ProbeNegative`）：把 sample00 的第一个 mult 从 1 改成 2，
  `farkasCheckCol badCore = false` 内核 PASS（`[propext]`）⇒ checker 非空转。

### 3.3 公理面（逐字，`#print axioms`；见 Evidence E3）

```
'LpDatSample00S.core_shape' does not depend on any axioms
'LpDatSample00S.core_check' depends on axioms: [propext]
'LpDatSample00S.row_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'LpDatSample00S.core_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LpDatGi342S.*' 同形
'LpDatGi630S.*' 同形
```

**零 `sorryAx`；核心算术门 `core_check` 只要 `[propext]`（比标准三还窄）；soundness 面标准三。**
`bad_rejected` 也 `[propext]`。

---

## §4 与 Y/D / packed 的对比

| 路线 | 对象 | rows×cols / nnz | wall/s | olean/B | 备注 |
|---|---|---|---:|---:|---|
| **本车道 sparse 直导** | gi342（409行） | 409×277 / 893 | **76.45** | **3,874,864** | 本文；check-only（无覆盖桥） |
| 本车道 sparse 直导 | sample00（96行） | 96×104 / 242 | 7.28 | 1,135,096 | 对照 |
| 本车道 sparse 直导 | gi630（460行） | 460×320 / 970 | 97.32 | 4,255,736 | 11 缺族 |
| certkit **landed** `LPRecipeG5Sample00`（完整终端） | 96 行 | 96×150 | 27.39 | 1,883,968 | certkit E3；**含语义桥/rowsValid/terminal**，非 check-only |
| Y/D landed A0（`PilotCM204880136538`） | 915v×3882r | 8,056 nnz | 87.03 | 27.3 MB | `INTERFACES-LP` §4；**不同终端** |
| Y/D b2 packed（同 pilot） | 同上 | 同上 | ~1.06–1.21× A0 | **395,784** | `INTERFACES-LP` §6 |
| packed fleet sample00 | 96 行 | 96×150 | 16.31 | 232,600 | 用 landed recipe 行（桥的 rhs 取整口径，见 §5.2；**不是 .dat 行**） |
| packed fleet gi233 | 295 行 | 295×557 | 120.89 | 278,128 | 同上；557 全变量域 |

**口径警告（必须随数字一起引用）**：

1. **不同终端**，不能按行数线性对比。可比的是**每 nnz**：本车道 76.45 s / 893 nnz ≈
   **86 ms/nnz**；Y/D A0 87.03 s / 8,056 nnz ≈ **10.8 ms/nnz** ⇒ 本路线每单位数据贵 **~8×**。
   原因是 `farkasCheckCol` 是 **O(rows×cols) 稠密**（113k cells），Y/D 的 `checkDualCMT` 是
   **O(nnz)**。
2. **olean**：本车道 3.87 MB（409 行）vs b2 0.40 MB（3,882 行，4× 大终端）⇒ 每终端约 **40×**
   更肥。根因是 Lean **字面 `Int` 的 olean 成本 ≈1.4 KB/元素**（与 certkit E2b 的
   `List Nat` 拟合同量级），不是证书数据本身大。
3. **数据量本身确实小**：本车道 409 行 / 893 nnz vs Y/D 3,882 行 / 8,056 nnz
   （recon §7 的「小 ~5×」在本终端是 **9.0× nnz**：8,056/893；行数 9.5×：3,882/409）。小数据没有转化成小 olean，因为表示法
   而不是数据量是瓶颈。
4. **同终端 sample00 的 check-only 对照**：本车道 7.28 s（decide 5.27 s）/ 1,135,096 B，
   certkit 的 **landed 完整终端** 27.39 s / 1,883,968 B（其 `ProbeLpDecide` 纯 decide 探针为
   **7.48 s**，`[propext, Quot.sound]`）。即：**check-only 口径下本车道 decide 5.27 s vs
   7.48 s（1.4× 快，列数 104 vs 150）；但 landed 多做了语义桥/rowsValid/terminal，那 20 s
   的差不是本路线能省的。**
5. packed fleet 的 sample00/gi233 用的是 **landed recipe + 桥内 79 族实例化**，与本车道的
   `.dat` 字面行**不是同一份行数据**（两者的约束 rhs 取整口径不同，见 §5.2）；不能把它的
   olean 当作本路线的对照。

---

## §5 覆盖桥：绕过什么、不绕过什么、要多少行

### 5.1 两层结论

- **证书检查层（数据 → `farkasCheckCol`）**：**完全绕过**族覆盖缺口。3 个终端（1 个 0 缺族、
  1 个 1 缺族、1 个 11 缺族）全绿；Lean 侧不含任何族名/族类型。`lp-packed-fleet-w1` 的
  「809/1000 需要 62 个桥外族」对**这道门**不再成立。
- **语义覆盖桥（字面行 ↔ `LpIneqs`）**：**不绕过**。每个字面行仍要证成对应模型行的
  弱化形；缺的 62 族仍要逐族写语义。区别是：
  - 既有桥 `Fam` 是**封闭 inductive**，加族 = 改定义 = **DEF-FIX**；
  - 直导的字面行**不引用 `Fam`**，新族可在**新模块纯新增**（新 inductive 或直接逐族
    `sem`/`model`/`spec` 三元组），**不需要 DEF-FIX**。
  - 每族成本可复用既有桥的实测锚：`semOf` 114 行 + `modelOf` 190 行 + `computeRow_sound`
    322 行 = **626 行 / 79 族 ≈ 7.9 行/族**；通用机械层 690 行（`LpG5Bridge.lean` 1,316 行）。

### 5.2 两个必须写进下一张工单的实现缺口

1. **rhs 取整口径不同**：`.dat` 直导（`gen_farkas`）对约束行的 rhs 是
   `ceil(b·10^(2p))`（行尺度 10^p × D=10^p）；既有桥 `emitRow` 是
   `ceil(b·10^p)·10^p`。二者都合法（直导行**更强**：rhs 更小），但**不逐字相等**。
   例：`azim_sum_neg` p=3 直导行 rhs `-6,283,185`（mult 235）vs 桥行 `-6,283,000`。
   ⇒ 覆盖桥需要一个 ~25–35 行的变体 `emitRow'`/`emitRow_valid'`
   （系数 `floor(a·10^p)·10^p`，rhs `ceil(b·10^(p·(mul+1)))`）。**不能直接复用**
   `row3*_spec`（它钉死桥口径）。
2. **常数表示不同**：`gen_farkas` 用 55 位十进制常数；桥 `piM/sol0M` 是 16 位 GLPK
   model 常数。**p=3 下数值核对 962 行、0 差异**（把 π/sol0/c1/r218/s8 换成 16 位后重算
   floor/ceil，见 Evidence E9）；p=4–7 未逐条核对。接桥需要 ~10–20 行的逐常数 `norm_num`
   事实（或一个区间引理），以及 `s8`/`r218` 的桥内常数（`LpG5Bridge` 目前只定义
   `piM/sol0M/spiM/tgtM/inv052M/lndefM`）。

### 5.3 本终端桥的行数（EST，非实测）

| 项 | gi342（1 缺族） | gi630 t2（11 缺族） |
|---|---:|---:|
| 既有通用机械（复用） | 690 行（已有） | 690 行（已有） |
| 既有 79 族语义（复用） | 626 行（已有） | 626 行（已有） |
| **新增族** | `yy10`（`ye ≤ 2.52`，1 项）≈ **5 行** | 11 族（1–7 项/族：4 head/sum + 5 body + 2 bound）≈ **80–120 行** |
| `emitRow'` 变体 + 证明（共享） | 25–35 | 25–35 |
| 常数对表（共享） | 10–20 | 10–20 |
| lnsum/`main` 行桥（参数化） | ~20（landed `row3Main` 块 486–505 实测 20 行） | ~20 |
| 每终端接线（`colOf`/`hcol`/`rowsValid`/`terminal`） | 40–60 手写 | 40–60 手写 |
| recipe/图数据（可生成） | ~100–200 | ~120–220 |
| **合计（新增，含生成）** | **≈200–300 行** | **≈300–450 行** |

> **不是** recon §2 的 2,500–5,000 行：那是**全库 216 族 + HOL `formal_lp` 接口语义**的
> 总量，本表是**单终端增量**（gi342 的 63/64 族、gi630 的 55/66 族已由既有桥覆盖）。

---

## §6 全库 42,889 bound 终端的直导估工（不含债务闭合桥）

### 6.1 实测标定

- 数据转录：`gen/direct_import.py` 单终端 ~1.1 s（含重复解析整个 `.dat`；批量按文件解析一次
  后，recon 全量转录估计 30–60 min 单核）。**≈1–2 CPU·h**。
- Lean 叶（sparse，fresh 池）：
  `wall ≈ 1.0 + 0.019·rows + 0.0006·rows·cols`（3 点拟合：5.27/68.38/88.69 s decide；
  0.53–0.60 ms/cell）。
- 中位终端（recon：平均 717 行；cols 取 ~350 [EST]）：
  `1 + 13.6 + 150.6 ≈ 165 s`。
- 全量：**42,889 × 165 s ≈ 7.1e6 s ≈ 1,950 CPU·h**（范围 1,400–2,900，随 cols 250–450）。
  3 并发 ≈ 27–30 天墙钟（本机本池）。
- olean：≈9.4 KB/行 → 717 行 ≈ 6.8 MB/终端 → **≈280 GB**（+ 源 ~1.3 GB）。
  **现盘 6 GB 可用，不可行。**

### 6.2 结论与 blocker 清单

**按现形态（landed 稠密 checker + 字面量数据）不可全量落库**：时间 ≈6× Y/D 模型
（326 CPU·h）；olean ≈280 GB ≈ **17×** b2 路线总量（42,889 × ~0.4 MB ≈ 17 GB）。

**两条纯新增优化（本车道未实现，估工见下）**：

1. **O(nnz) 稀疏 Farkas checker**：现在的 `coreColSumCol` 对每列扫全部行；稀疏行下只需
   `Σ_{j∈nnz} m_j a_ji = 0`（O(nnz) + O(cols)），soundness 可直接镜像
   `farkas_combo_evalCol`（~150–250 行，含证明）。按 893–970 nnz vs 113k–147k cells，
   预计 kernel 部分降 **10–100×**（→ ~1–5 s/终端）；数据 elaboration（~14 s）成为主项。
2. **packed 数据表示**：把稀疏行 + rhs + mults 打成一个 `Nat`/hex + 单趟解码（packed fleet
   的 `packedRecipe` 已验证 273 KB olean/叶）；预计 olean **~0.3–0.5 MB/终端 ≈15–25 GB**，
   elaboration 降到 ~3–5 s。
   ⇒ 两项都落地后的**乐观估计 [EST]**：**60–100 CPU·h、15–25 GB olean**，与 packed fleet
   的目标（141 CPU·h）同量级；但**未实测**，不得写进账本。

**Blocker（不含债务闭合桥）**：

- B1 覆盖桥的 62 族语义（§5）——**真正的债务闭合 blocker**，直导不消除；
- B2 `emitRow'` rhs 口径变体 + 常数对表（§5.2）；
- B3 稠密 checker 的 O(rows×cols) 成本（需 B-opt-1）；
- B4 字面 `Int` 的 olean 成本（需 B-opt-2）；
- B5 p=6/7 未在 Lean 实测（余量 3e-5–9e-5；本车道 3 终端均 p=3）；
- B6 记录 ↔ 产物 id 钉定（与既有 Y/D 路线同一缺口，`LPSchema` 已落、`LPAll` 未接）；
- B7 每终端 `maxRecDepth` 设置必须由消费者重复（本车道探针踩过：未设 ⇒
  `maximum recursion depth` + `sorryAx` 的错误态；见 Evidence E7）；这不是数学问题，
  但量产模板必须内置。

---

## §7 预算自报

- Lean 单文件岛编 **≈30 次**（含探索/失败/重跑），本车道**始终 ≤1 lean**；峰值 RSS
  **11.87 GB**（gi630 叶；当时无其他 lean）。全局 pressure 1。
- CPU（user）合计 ≈ **0.15 CPU·h**；墙钟 ≈ 2.5 h（含读码、生成器、fresh 池重建、3 叶 ×2 表示）。
- 未触发 kill 线：零 `lake build`、零 `exec`、零 SoPlex、零 certtm、零 tracked 改动、
  零禁词声明。

---

## §8 UNRESOLVED / ERRATA

- **U1（池新鲜度，ERRATA 级）**：主仓主池的
  `lean/.lake/build/lib/lean/Kepler/Text/LP/LPFarkas.olean`（sha256 `2f35d9db…`，601,048 B）
  **与 HEAD 源码的新鲜重编不逐字节相同**（`679326a5…`，600,736 B）。最接近的匹配是
  **9bb3694f7 之前**的源码重编（601,056 B；差 8 B 与路径拼写一致），即主池很可能是
  **import-slim 之前的陈旧 olean**。本车道按 §7.1-19 **改用车道 fresh 链**：
  fresh `LPFarkas` → `LPFarkasCMFlat` → `LpSparseKit` → 3 叶；**§3 全部数字来自 fresh 链**。
  结论不变（9bb 只改 import，不改 `farkasCheckCol`/soundness 的陈述），但**其他 import
  LPFarkas 的车道应复核自己的池**。
- **U2**：3 个终端全是 p=3；p=4–7（尤其 p=6/7 的 827+33 叶）**未在 Lean 实测**。
  recon 的 Python precheck 覆盖了 p=3..7 抽样 1,134/1,134，但没有 Lean 侧证据。
- **U3**：`LpTerminalCertified`（bound 冻结谓词，`checkDualCMTF`）**未做**。recon 断言同一份
  数据满足 `AᵀY = v·c`、`bᵀY < 12v`（D=v），本车道只做了 Farkas 通道 A；通道 B 需要
  `LPCM` 的 objective/columns 数据与 `d`（ITree 深度），是下一张工单。
- **U4**：`gi630` 的 11 缺族中，`ineq20/ineq52` 的 rhs 是 12 位十进制
  `-0.98340048347`；桥的 `modelOf` 若用同一字符串则 `rfl`，若用更短常数则需对表——未验证。
- **U5**：全库估工是 **3 点拟合 + 中位假设**，不是实测；cols 中位数未从 recon 表取得
  （recon 只给行数/非零数）。标 [EST]。
- **U6**：`hard_7`（9,080 终端，最大图）未取终端；本车道只用 `easy_4.dat`（与 packed fleet
  同一族覆盖缺口口径）。
- **BUDGET_EXHAUSTED：无**。任务 1–6 全部完成；未完成项都是显式 UNRESOLVED 或下一张工单。

---

## §9 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`、`measurements.tsv`、`SHA256SUMS`。
- `src/`：`LpDatSample00S.lean`、`LpDatGi342S.lean`、`LpDatGi630S.lean`（3 个 sparse 叶）、
  `LpSparseKit.lean`（36 行 scatter 定义）、`LPFarkasCMFlat.lean`（树内 `LPFarkasCM.lean`
  的 flat 拷贝，供池内 import）；`src/experiments/`：dense 叶 2 个（负结果对照）。
- `gen/`：`direct_import.py`（数据直导 + Lean 发射 + JSON 台账）、`select.py`（缺族选择）、
  `env.sh`、`compile_one.sh`。
- `probes/`：import 地板、公理面、负控、recheck。
- `out/`：3 个 `*.core.json`（稀疏行 + 列语义 + rhs/mults + 元数据）。
- `logs/`：全部编译 `.out`/`.err`（含 stale-pool 的早期 run，文件名带 `_fresh` 的是本报告数字）。
- **`patch.diff`：无**（主仓 tracked 零改动；全部工作在 `/tmp/lp-dat-direct-w1/`）。
