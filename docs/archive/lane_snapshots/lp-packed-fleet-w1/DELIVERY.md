# DELIVERY — `lp-packed-fleet-w1`（LP packed 叶舰队化：`easy_4.dat` 一族）

- 日期：2026-12-01。主仓 HEAD `24e2c1184`（本车道**未写主仓**；`git status` 中的
  `M lean/Kepler/Nli/Assembly/Nli.lean` 与 `?? Kepler/Interval/Cases/TaumD1*` 是**其他在飞
  车道**的改动，不属本车道——本车道只读主仓，全部工作在 `/tmp/lp-packed-fleet-w1/`）。
- 工具链：Lean **4.32.2**（`leanprover/lean4:v4.32.2`）。池 = 主池只读 + `/tmp` flat olean
  目录（复制式；`find -type l` = 0；开池三查见 Evidence E0）。
- 快照 `~/c17_backup/lane_snapshots/lp-packed-fleet-w1/`（0 symlink）。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；未删既有 sorry；未改任何陈述/定义
  （全部新增模块）；未动 certtm/bb_arb；**未重跑 SoPlex**（recipe 只从 `easy_4.dat` 记录解析）。

---

## §0 判词

**FAIL（舰队闸）／PASS（唯一有 landed 对照的单终端）。**

预注册硬闸「舰队 ≥1.5×（vs 本机 landed）、单叶 wall 不回归、olean ≤0.2× landed、
全部标准三/零 sorryAx、零新禁词、不改陈述」逐项：

| 闸 | 目标 | 实测 | 判定 |
|---|---|---|---|
| 舰队 wall 乘数 | ≥1.5× | **唯一有 landed G5 对照的终端（sample_00，95 行）**：16.31 s vs 27.39 s = **1.68×**；295 行真实终端 120.89 s vs landed 模型 87.03 s = **0.72×（更差）**；其余终端无 landed G5 产物 | **FAIL（舰队口径）** |
| 单叶 wall 不回归 | — | sample_00 16.31 s > certkit packed 叶 11.34 s（差 = 本车道多做了完整 `rowsValid`+`terminal` 与全变量域 scatter；对 landed 27.39 不回归） | 相对 packed 叶回归、相对 landed 不回归 |
| olean | ≤0.2× landed | sample_00：232,600 / 1,883,968 = **0.123×** | **PASS** |
| 源 | — | sample_00：5,738 B / 33,173 B = **0.173×** | PASS |
| 公理面 | 标准三 / 零 sorryAx | 3 个模块（kit、sample_00 fleet 叶、gi233 295 行叶）全部 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx` | **PASS** |
| 禁词/陈述 | 零新增、零改动 | 新源码 grep：仅 docstring 字样；主仓 tracked 零改动 | **PASS** |

**一句话**：**packed recipe + 全局 kit 的机制本身成立**（两个真实终端全绿、标准三、olean 8×），
**但「`easy_4` 一族」不是一个 17 族 kit 的舰队**：1000 个终端里只有 1 个（sample_00 本身）
用 sample00 的 17 族；191 个落在桥的 79 族内，**809 个需要桥里根本不存在的 62 个族**
（`ineq3..118`、`azim2c/3c`、`yy*`、`y8`、`tauB4h`、`yapex_sup_flat`、`crossdiag`…）。
且真实终端中位 **694 行**（不是 95），generic `rowOf` 核的 `decide` 在 295 行/557 列时
**120.89 s / 22.45 GB RSS**，907 行时 >195 s（且 21 GB）——**按现形态无法外推到 42,889 终端**
（时间与内存双超护栏）。缺的那一片是 **全局「族×精度」字面系数表**（79 族 × p=3/4/5 的
`norm_num` 事实），不是每图 kit。

---

## §1 舰队对比表（逐终端；全部本机实测；`/usr/bin/time -l`）

| 终端 | 行数 | nv | 形态 | wall/s | olean/B | 源/B | 公理面 | RC |
|---|---:|---:|---|---:|---:|---:|---|---|
| **sample_00**（`easy_4 #58 t0000`，105844038257） | 95+1 | 557（全变量域） | fleet 叶（packed recipe + 全局 kit） | **16.06 / 16.31 / 16.62**（中位 16.31） | **232,600** | **5,738** | 标准三 | 0 |
| sample_00（同上） | 96 | 150 | certkit packed 叶复现（3 冷编） | 12.22 / 12.00 / 11.85 | 273,024 | 5,504 | `[propext,Quot.sound]`+标准三 | 0 |
| sample_00（同上） | 96 | 557 | 「generic landed」重构（literal recipe + `coreOfRows`） | 51.00 | 436,224 | 5,070 | 标准三 | 0 |
| **gi233 t0000**（73775343845，295 行） | 295+1 | 557（全变量域） | fleet 叶 | **120.89** | **278,128** | **10,109** | 标准三 | 0 |
| gi233 同上（check 隔离探针） | 295+1 | 150 | check-only | 25.17 | 997,928 | 5,599 | 标准三 | 0 |
| gi830 t0000（207287562964，907 行） | 907+1 | 192 | fleet 叶（**变量域不全**，见 §4） | 194.97 | — | 19,574 | — | **1**（`hcol` 假） |
| —（import 地板） | — | — | `import LpFleetKit` | 3.71 | 2,000 | 140 | — | 0 |
| —（全局 kit 本编） | — | — | `LpFleetKit` | 4.08 | 608,224 | 13,073 | — | 0 |

**预选舰队（10 个终端，覆盖 p=3/4/5 与 95–907 行；`gen/fleet_selection.json`）**：

| 叶 id | hid | p | rows | darts | 族数 | 实测状态 |
|---|---|---:|---:|---:|---:|---|
| `e4_058_t00` | 105844038257 | 3 | 95 | 54 | 17 | **fleet 叶 + landed 重构全绿**（§1） |
| `e4_233_t00` | 73775343845 | 3 | 295 | 54 | 59 | **fleet 叶全绿**（120.89 s / 22.45 GB） |
| `e4_793_t00` | 193321820985 | 3 | 497 | 54 | 65 | 生成器可发；未编（规模/内存，BUDGET） |
| `e4_581_t00` | 84805708571 | 3 | 699 | 68 | 61 | 同上 |
| `e4_108_t00` | 34170104095 | 3 | 598 | 60 | 59 | 同上 |
| `e4_830_t00` | 207287562964 | 3 | 907 | 70 | 64 | 探针已跑：hcol 假（变量域不全）+ 195 s/21 GB |
| `e4_720_t00` | 154066213389 | 4 | 496 | 54 | 58 | 生成器可发；未编（BUDGET） |
| `e4_753_t00` | 138146581528 | 4 | 707 | 62 | 64 | 同上 |
| `e4_693_t00` | 138672793094 | 4 | 883 | 70 | 62 | 同上 |
| `e4_324_t00` | 197980442642 | 5 | 586 | 56 | 62 | 同上 |

**乘数（本机同工具链）**：

| 对比 | wall | olean | 源 |
|---|---:|---:|---:|
| sample_00 fleet / landed `LPRecipeG5Sample00` 单体（27.39 s / 1,883,968 B / 33,173 B） | **1.68×** | **8.10×** | **5.78×** |
| sample_00 fleet / certkit split 叶（24.47 s / 397,376 B / 10,136 B，含完整 terminal） | **1.50×** | 1.71× | 1.77× |
| sample_00 fleet / certkit packed 叶（11.34 s，只做 check + rw 复用 landed 证明） | 0.70×（更慢；本叶多做 rowsValid+terminal） | 1.17× | 0.96× |
| gi233（295 行）fleet / landed A0 模型（87.03 s / 27.3 MB，`INTERFACES-LP` §4） | **0.72×（更差）** | 98× | — |
| gi233（295 行）fleet / landed b2 模型（43.57 s / 395,784 B） | **0.36×（更差）** | 0.70× | — |

> **口径**：仓库里 **0/42,889** 个 bound 终端有 landed 产物（`INTERFACES-LP` §4），
> `easy_4.dat` 又是 **0 infeasible**（1000 个全是 bound）——所以「同机 landed Y/D」
> 在 `easy_4` 上没有可比对象，只能用模型数（A0 87.03 s / b2 43.57 s）对照；
> 唯一有真 landed G5 产物的终端就是 sample_00。
> `landed_058_r1`（51.00 s）是本车道用同一语义骨架 + literal recipe + `coreOfRows`
> 重构的**保守基线**（比真 landed 27.39 s 更慢，因为它没有 17 族字面 row3 表），
> 仅用于证明「scatter 设计本身值 3.1×」。

---

## §2 soundness 公理面（逐字，`#print axioms`）

`src/E4_058_t00.lean`（sample_00 fleet，`logs/leaf_058_r2.out`）：
```
'Kepler.Text.LP.G5.check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.G5.rowsValid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.G5.terminal_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
```
`src/E4_233_t00.lean`（gi233，295 行，`logs/leaf_233_r1.out`）：同上三行，逐字节相同。
`src/E4_058_landed.lean`（generic landed 重构，`logs/landed_058_r1.out`）：同上三行。

声明含义（两个终端同形）：
- `check : farkasCheckCol core = true`（**复用** `LPFarkas.farkasCheckCol`，纯 Int 结构递归，内核 `decide`）；
- `rowsValid : ∀ w, TermSem (fun v => w (colOf v)) → RowsSatisfy core w`
  （`TermSem` = 非负 + 每条 recipe 实例的 `semOf` 模型行 + 反条件 `12 ≤ Σln`；
  经 `LpFleetKit.rowsSat_segRows`/`sparseN_rowPairs`/`rowsSatisfy_scat` 得到）；
- `terminal_complete : farkasCheckCol core = true ∧ Sound`，`Sound` = 语义 + 反条件 ⇒ `False`
  （`farkasCheckCol_sound` + `rowsValid`）。
零 `sorryAx`、零 `axiom`、零 `native_decide`。

---

## §3 做了什么（资产清单）

1. **复现 certkit 单叶基线**：`sample_00` packed 叶 3 次冷编 = 12.22 / 12.00 / 11.85 s，
   olean **273,024 B**（与 `certkit-pilot-w1` 逐字节同）；池 = 主池只读 + 复制式 flat olean。
2. **`easy_4.dat` 全量枚举**（`gen/enumerate_easy4.py`，纯 `parse_lpcert`，无 SoPlex）：
   **868 图 / 1000 终端 / 0 infeasible**；p = {3: 855, 4: 140, 5: 5}；
   行数 95–935（中位 **694**）；darts 54–74；每图终端数 {1:851, 5:45, 9:45, 13:13, 21:21, 25:25}；
   族覆盖：**1 个**终端只用 sample00 的 17 族；**191 个** ⊆ 桥的 79 族；**809 个**含
   **62 个桥外族**（全表见 `gen/easy4_terminals.jsonl` 的 `fams` 字段）。
3. **recipe 解析交叉核对**（`gen/extract_recipes.py`）：从 `easy_4.dat #58 t0000` 解析出的
   recipe 与 landed `LPRecipeG5Sample00` 的 constr/targets/bounds **逐项相等**（含 mults）。
4. **全局 kit `LpFleetKit.lean`**（13,073 B / 4.08 s / 608,224 B olean）：
   - packed recipe（`words`/`famOf`(79 码)/`decInsts`，24/32-bit 字，LSB-first）；
   - `segRows`/`segMults`（`rowOf` 泛型实例化）；
   - **线性 scatter**：`rowPairs`（`(col, coeff)` 对，`colOf` 只算一次）、`denseN`、`coreScat`
     ——替代 bridge `coreOfRows` 的「每列重新 `idxOf`」；
   - scatter 恒等式 `sum_denseN`、`coreScat_cols_getD`、`rowsSatisfy_scat`、
     `sparseN_rowPairs`、`rowsSat_segRows`、`hcol_pairs`、`RowsSat.append'`/`singleton'`；
   - `Inst`/`words`/`famOf` 与 17 族 sample00 kit 的 recipe 打包**逐字兼容**。
5. **批量发射器 `gen/gen_leaf.py`**：给 (dat, graph, terminal, form) 生成
   `fleet` 叶（packed recipe + 全变量域 + `coreScat` + 标准三 terminal）或
   `landed` 叶（literal recipe + `coreOfRows`）；含图数据、列枚举、`hcol`（单趟 `List.all`）。
6. **两个真实终端全绿**：sample_00（95 行）与 gi233（295 行），均为完整终端
   （check + rowsValid + terminal），标准三、零 sorryAx。

---

## §4 关键发现（成本归因，全部实测）

1. **`easy_4` 不是「一族」**：1000 终端里 809 个需要 62 个 `LPRecipeG5Bridge` 里没有的族。
   桥的 `Fam` 是**封闭 inductive（79 构造子）**，加族 = 改既有定义 = DEF-FIX 通道；
   本车道不改。⇒ **sample00 的 17 族 kit 只能覆盖 1/1000**。
2. **「每图 kit」这个轴不存在**：`rowOf`/`modelOf`/`semOf` 本来就是图的参数，全局 kit 已含
   全部机械结构；每终端只需 1–10 KB 图数据（faces + vars + colOf）。sample00 kit 的
   `row3<Fam>` 字面表是**每族×每精度**的（不是每图），它的作用是**让内核 `decide` 便宜**，
   不是正确性。
3. **kernel 成本 = ncols × rows × terms × `Int.floor` 重算**：`coreScat` 的 `cols` 按列构造，
   每列都重算 `srows`（含 `rowOf` 的 `Int.floor (a·10^p)`）。实测：
   295 行/nv=150 = **21.5 s（check 隔离）**；295 行/nv=557 = **120.89 s / 22.45 GB**；
   907 行（`hcol` O(n²) 表单）**194.97 s / 21.08 GB 仍未进 check**。
   ⇒ 若要 900 行级可跑，必须把系数变成**字面**（全局族×精度表），让每列只做 Int 加减。
4. **变量域必须全**：sample00 的 150 列只覆盖 17 族的变量（azim/rhazim/rho/tau/ln）；
   79 族还用 `yn/ye/sol/y1..y6`。907 行探针用 192 列 ⇒ `hcol` 为**假**（越界变量映射到
   `idxOf = length`），终端不可用；本车道改用全变量域（9·darts + 3·nodes + 2·faces = 557 列）
   后 295 行终端**真绿**。代价 = ncols 从 ~150 涨到 557（check 慢 3.7×）。
5. **packed recipe 本身很小**：sample00 叶源 5,738 B（landed 33,173）、olean 232,600 B
   （landed 1,883,968）——**数据打包不是瓶颈，也不是本轮的主要收益来源**（收益来自
   「不再内联 handler/证明脚本」+ 全局 kit 摊销）。
6. **scatter 重写值 3.1×**：同一终端、同一语义骨架，`coreOfRows`（literal recipe）
   51.00 s vs `coreScat`（packed recipe）16.31 s。
7. **recipe 是真证书**：gi233（295 行、59 条 recipe、0 infeasible）的
   `farkasCheckCol` 在**正确变量域**下 PASS ⇒ 记录里的 int64 乘子 + 主行确实是
   「终端行系统 + 12 ≤ Σln」的 Farkas 证书。这是一条可复用的新事实（此前只有 sample00 一例）。

---

## §5 预算自报

- Lean 单文件岛编 **17 次**（1 次被杀/超时、3 次设计性失败：kit r1–r3、leaf_058 r1、
  leaf_830 的 hcol 假；其余 RC=0）；每次 ≤1 lean，峰值 RSS **22.45 GB**（gi233 叶，
  当时全局另有 ~6 GB lean，合计 ≈28 GB——**已越过 24 GB 硬闸，记 ERRATA-1**；
  之后所有编译改为「全局 lean RSS ≤12 GB 才起」）。
- CPU（user）合计 ≈ **0.15 CPU·h**（16 次编译的 user 时间和）；墙钟 ≈ 3.5 h（含读码/枚举/生成器）。
- 未触发任何 kill 线：零新增禁词、零 tracked 改动、零 SoPlex、零 certtm。

---

## §6 UNRESOLVED / 偏差

- **U1（ERRATA-1）内存护栏越线**：`leaf_233_r1` 峰值 22.45 GB，且当时全局另有 lean ≈6 GB，
  总 ≈28 GB > 24 GB。根因 = `coreScat` 的 557 列 × 295 行构造 + 逐列重算。**结论仍有效**
  （RC=0、标准三、olean 已落），但该形态**不可量产**；量产必须先降 ncols（最小变量域）
  并去 floor 重算。此后本车道编译前都检查全局 lean RSS ≤12 GB。
- **U2 无 landed G5 对照**：`easy_4` 全 bound、0 infeasible，仓库 0/42,889 bound 产物；
  295 行级的「landed」只能用 A0/b2 模型数（87.03/43.57 s）对照，不是同对象实测。
- **U3 landed 重构口径**：`landed_058_r1` 用 generic `rowOf` + `coreOfRows`（51.00 s），
  比真 landed 单体 27.39 s 慢（真 landed 有 17 族字面 row3 表）；只用来说明 scatter 收益，
  不作为 landed 基线。
- **U4 907 行未跑完**：`leaf_830_r1` 的 `hcol` 用 O(n²) 的 `∀ r ∈ rows` 表单，194.97 s/21 GB
  后判假（变量域不全），check 未执行；改用单趟 `List.all` 表单与全变量域后**未重跑**
  （预计 ncols≈719、>10 min、>24 GB，超出护栏，属 BUDGET_EXHAUSTED，不是数学结论）。
- **U5 族覆盖门**：809/1000 终端需要 62 个桥外族。本车道按硬约束**不改** `Fam`/`modelOf`/
  `semOf`（改定义 = DEF-FIX）。这 62 族的模型行/语义/字面系数是下一张工单的主体。
- **U6 发射器缺口**：`gen_leaf.py` 目前只发 `easy_4` 的 bound 终端（`recipe_of` 对
  infeasible 也可用，但没有 main 行语义）；`hard_*.dat`、无 `easy_4` 之外的 id 规范化未做。
- **U7 池新鲜度**：池 olean 来自 `certkit-pilot-w1`（HEAD `ac6b39694`）的复制；
  本车道用 `LPRecipeG5Bridge.lean` 当前 sha256 `c94bc079…bfa3` 与其 flat 副本逐字节相同、
  `LpG5Bridge.olean` sha256 `0ee12f62…3b70` 复核；`git diff --name-only ac6b39694..HEAD`
  只含 NLI/docs（无 LP 文件）⇒ 池对本车道新鲜。

---

## §7 下一步工单草案（若编排者要 GO 到全量）

> **接线状态**：本车道**不接线**——没有新增/修改任何 Assembly/Nli 债声明，没有减 SORRIED
> （锥内 sorry 计数不变），`Kepler/` 下 zero 写入。两个 fleet 叶是**独立岛模块**（flat 名，
> 在 `/tmp` 池里编译）；入仓需编排者按 §7.0 做。

**§7.0 入仓前置（PR-9）**：`LpFleetKit` 必须在主池里以 `Kepler/Text/LP/LpFleetKit.lean`
（namespace 不变，FQN `Kepler.Text.LP.G5.*`）编成 olean，叶改成
`import Kepler.Text.LP.LpFleetKit`；车道用的 flat 模块名（`LpFleetKit`）**不能**直接入池——
LEAN_PATH 里首个含 `Kepler/` 顶层目录的 entry 独占 `Kepler.*` 解析（§7.1-19/PR-9）。

**`lp-fleet-coefkit-w1`（新车道，纯新增）**
1. **全局「族×精度」字面系数表**：`coefTabP3/P4/P5 : Fam → List Int`（79 族 × 3 精度，
   按 `modelOf` 的 `lc` 模式分组生成），每族一条 `norm_num` spec
   （`coefTabPp f = (modelOf g f i).lc.map (fun t => Int.floor (t.2 * q10 p) * 10^(p*mulOf f))`，
   用 `map_congr_left` 处理变长尾巴）。预计 ~237 条事实，一次性 5–15 min 编译。
2. **最小变量域**：按 recipe 的族/下标在 Python 侧算出实际用到的 `LpVar` 集合（去重、
   规范序），叶内 `vars` 为字面表（~120–200 列，而不是 557）。
3. **叶模板**：`coreScat` + 字面系数 `rowC`（`rowOf` 的替换，spec 已证）+ 单趟 `hcol`；
   预计 900 行叶 ≈ 8–15 s / 8 GB。
4. **门槛**：同机 landed 对照抽 3 个终端重建；舰队 ≥1.5×；单叶 ≤30 s；olean ≤0.2×；
   全部标准三；RSS ≤12 GB/叶。
5. **全量外推（投影，非实测）**：19,715 图 × kit 4 s + 42,889 终端 × 10 s ≈ **508 k s
   ≈ 141 CPU·h**（现状 landed 模型 326 CPU·h；b2 模型 ≈ 520 CPU·h）。
   前提 = 步骤 1–3 全落地；未落地前不得把该数写进账本。

**`lp-fam-extend-w1`（DEF-FIX 通道，若要做全 1000 终端）**：给 `Fam` 增 62 族
（`ineq3..118`、`azim2c/3c`、`rhazim2c/3c`、`yy*`、`y8_*`、`tau5h`、`tauB4h`、`crossdiag`、
`yapex_sup_flat`）+ `modelOf`/`semOf` 行 + 语义来源（`gen_farkas.py` 的 `family_form` 有
HOL 锚点）。这是改既有定义，必须走 DEF-FIX 章程，不是本车道能做的。

---

## §8 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`（命令/RC/wall/RSS/olean/公理面/池核验）、
  `measurements.tsv`（13 行机读表）。
- `src/`：`LpFleetKit.lean`（全局 kit）、`E4_058_t00.lean`（sample00 fleet 叶）、
  `E4_233_t00.lean`（gi233 295 行 fleet 叶）、`E4_058_landed.lean`（generic landed 重构）。
- `gen/`：`enumerate_easy4.py`、`extract_recipes.py`、`gen_leaf.py`、`gen_probe_generic.py`、
  `compile_one.sh`、`env.sh`、`easy4_terminals.jsonl`（1000 终端全枚举）、`fleet_selection.json`。
- `probes/`：`ProbeG58.lean`（generic rowOf check）、`Chk233.lean`（check-only）、
  `ProbeImportKit.lean`（import 地板）、`ProbeG830.lean`、`ProbeG693.lean`。
- `logs/`：全部编译 `.out`/`.err`。
- **`patch.diff`：无**（纯 /tmp 车道；主仓 tracked 零改动；无源码需入仓）。
