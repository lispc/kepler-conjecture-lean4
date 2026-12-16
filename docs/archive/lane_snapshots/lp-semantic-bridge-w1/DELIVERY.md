# DELIVERY — `lp-semantic-bridge-w1`（`.dat` Farkas 数据 → Lean LP 终端语义，pilot）

- 日期：2026-12-02。开工/收线主仓 HEAD `bd8b5ba0`（`git status --porcelain` 空，**本车道零 tracked 改动**）。
- 工具链：Lean **4.32.2**（`lean/lean-toolchain` 默认）；工作目录 `/tmp/lp-semantic-bridge-w1/`；
  快照 `~/c17_backup/lane_snapshots/lp-semantic-bridge-w1/`（0 symlink）。
- 合规：零新增 `axiom`/`sorry`/`admit`/`native_decide`；未删既有 sorry；未改任何既有陈述/定义；
  未动 certtm/`bb_arb`；**未重跑 SoPlex**；零 `lake build`；零 `exec` 起 lean；本车道始终 ≤1 lean
  （全局 ≤2，pressure 全程 1）。
- 输入：`hol-cert-import-recon-w1`（FORMAT_SPEC / 终端分布）、`lp-dat-direct-w1`（`.dat` 直导 +
  `farkasCheckCol` PASS）、`lp-sparse-packed-checker-w1`（`farkasCheckSp`/`farkasCheckPacked` +
  4 终端 packed 数据）、landed `LPRecipeG5Bridge` / `LPRecipeG5Sample00`（模型行与 sample00 终端）。

---

## §0 判词（严格限定对象）

**① `easy_4.dat #58 t0000`（sample_00，p=3）：PASS（完整终端桥，零 sorryAx，标准三）。**

- 归档 `.dat` 证书的字面核心（96×104，`.dat` 乘子 + HOL lnsum 行）**由内核 `decide` 逐字段等于**
  上一车道的 packed 解码核（`datCore_eq_packed`，公理面 `[propext, Quot.sound]`）；
- 该核心过 landed 稠密 checker（`datCore_check`，经 `farkasCheckSp_toDense`）且另有独立
  `decide` 复检（`datCore_check_direct`，`[propext, Quot.sound]`）；
- **95/95** 归档行的 `.dat` 字面值 = `emitRowDat`（`.dat` 取整口径）作用于 landed 模型行
  `modelOf g00 3 fam i` 的逐行结果（12 个约束族逐族证明，5 个界/目标族与 landed 口径重合）；
- 每个归档行在满足 landed 语义终端 `Sample00Sem` 的点上成立（`datRowsValid`）；
- **终态**：`sample00Dat_terminal_complete : farkasCheckCol datCore = true ∧ sample00DatSound`，
  其中 `sample00DatSound = ∀ w, Sample00Sem (w∘colOfDat) → 12 ≤ Σln → False`。
  **公理面 = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。**

**② `easy_4.dat #342 t0000`（gi342，p=3，缺族见证）：PARTIAL（限定当前表示/本终端）。**

已交付（全部内核过、标准三）：
1. 分裂后图数据 `g342` + 归档 recipe `giRecipeIn`（63 个 in-`Fam` 条目）+ `yy10` 实例；
2. **终端命题 `SemGi`**：变量非负 + 每条归档模型行实例 + `yy10` 实例 + contravening（`12 ≤ Σln`）；
3. **`giRowsSat`**：`SemGi` ⇒ 全部 63 个 in-`Fam` 族的 `.dat` 口径计算行成立
   （一套通用证明，`rowValidOfDat`，无逐族字面化）；
4. **`yy10` 作为纯新增闭合**（不动 `Fam`、无 DEF-FIX）：`semOfYy10`/`modelOfYy10`/`rowOfDatYy10`、
   字面 `.dat` 行（系数 `10^6`、rhs `2,520,000`）的等式 **与** 语义有效性；
5. 该终端**新索引形状**的 7 个代表族字面行 spec：`ln_def`（node label）、`ln_def_neg`（独立取整：
   `-1924·10^3` / rhs `-4,846,153`）、`y1_def`（node-of-dart）、`y4_def`（next-dart）、
   `edge_sym`（opposite dart）、`RHA`、`sol_sum3`（face-sum 列表）；
6. 归档 packed 核心过 landed 稠密 checker（`giPacked_dense_check`）；
7. **数据面逐行对齐（机器证据，Python，非内核）**：`gen/model_check.py` 对 gi342 的
   **407/408** 行证明 `.dat` 字面行 = `emitRowDat(modelOf)`，唯一例外 = `yy10`（已本地闭合）。

**未交付（量化残差）**：其余 **57 个 in-`Fam` 族**的字面行 spec（约 **1,300–1,400 行**机械生成；
模板已在 19 个族上验证：sample00 的 12 族 + gi342 的 7 族）+ 字面核心装配（同 sample00 §4–§6，约 150 行）。
**不写「gi342 债务已闭」**。

**③ 全局：NOT DONE，且本车道不主张。** `checker PASS` 仍然 ≠ 债务可闭（§5 逐条给出还差什么）。

> 一句话：**`.dat` 证书的 check 层与语义层已经在 sample00 上端到端接通（标准三、零 sorryAx）；
> gi342 的语义半与缺族 `yy10` 已在核内闭合，剩余的只是 57 族机械字面 spec（模板已 19 族验证）。**

---

## §1 终端与 Lean 侧命题映射（逐字段）

| 角色 | 文件 / 图 / 终端 | hid | p | rows×cols | nnz | in-`Fam` 族 | 桥外族 |
|---|---|---|---:|---:|---:|---:|---:|
| 对照（完整闭合） | `easy_4.dat` #58 t0000 = sample_00 | 105844038257 | 3 | 96×104 | 242 | 17 | 0 |
| 缺族见证（PARTIAL） | `easy_4.dat` #342 t0000 | 98820964802 | 3 | 409×277 | 893 | 63 | **1（`yy10`）** |
| 加压（仅 Python 数据面） | `easy_4.dat` #630 t0002 | 47656451975 | 3 | 460×320 | 970 | 53 | **11** |

Lean 侧映射（file:line 均为 landed/本车道文件）：

| 对象 | Lean 位置 | 说明 |
|---|---|---|
| 列/终端编号 | `lean/Kepler/Text/LP/LPRecipeG5Sample00.lean:74` `colOf` | sample00 的 150 列全枚举；本车道另建 `.dat` 104 列序 `colOfDat`（`LpSemBridgeSample00.lean` §1） |
| 归档 recipe | `LPRecipeG5Sample00.lean:122` `sample00Recipe` | 12 约束条目 + 1 目标 + 4 界；**与 `.dat` 的 (family, idxs, mults) 逐项相同**（Python 对表 95/95，0 mismatch） |
| 乘子向量 | `LPRecipeG5Sample00.lean:558` `sample00Mults` | `.dat` int64 直译 + lnsum 的 `1` |
| 语义终端 | `LPRecipeG5Sample00.lean:754` `sample00Sound`、`:771` `sample00_terminal_complete` | `Sample00Sem`（landed 结构，17 族 premise）+ contravening ⇒ False |
| 模型行 | `LPRecipeG5Bridge.lean:462` `modelOf`（`:333` `semOf`，`:451` `mulOf`） | 79 族精确有理线性式；本车道**未改**，只在 `.dat` 取整口径下复用 |
| 落地取整桥 | `LPRecipeG5Bridge.lean:178` `emitRow`、`:201` `emitRow_valid` | rhs `⌈b·10^p⌉·10^(p·mul)`（**不等于** `.dat` 口径） |
| 本车道 `.dat` 取整桥 | `src/LpSemKit.lean` `emitRowDat` / `emitRowDat_valid` | rhs `⌈b·10^(p·(mul+1))⌉`（`.dat`/`gen_farkas` 口径） |
| 终端投核 | `LPRecipeG5Bridge.lean:1189` `coreOfRows`、`:1218` `rowsSatisfy_iff_sparse`、`:1274` `sparseCheck_sound` | 语义行 → 稠密核心 → checker 矛盾 |
| checker | `lean/Kepler/Text/LP/LPFarkas.lean:326` `farkasCheckCol`、`:443` `farkasCheckCol_sound` | 标准三 soundness |
| `.dat` 核心数据 | `LpPackedSample00.core` / `LpPackedGi342.core`（前车道快照，`LpPackedCheck.decodePacked`） | 单 `Nat` packed，内核 `decide` PASS |

> **`LpIneqs` 的位置（必须写清）**：`lean/Kepler/TextCapstone.lean:920` 的 `LpIneqs` 是 HOL
> `lp_ineqs` 的 **127 条字面不等式注册表**（`AllCertified idsLpIneqs`，`:910`/`:915`），
> **不是** LP 终端证书的接口。LP 终端证书进入的是 `linear_programming_results`
> （`TheNonlinearInequalities` 的第四分量共享 `LpIneqs` 前提；`INTERFACES-LP` §1）：
> 本车道的**终端命题** = 该定理的**逐终端分量** `语义模型行 ∧ contravening ⇒ False`
> （与 landed `sample00Sound` 同形），不触碰 `LpIneqs` 注册表本身。

---

## §2 语义桥（三层，纯新增）

### 2.1 层 A：`.dat` 取整口径的算术核（`src/LpSemKit.lean`，181 行）

- `emitRowDat mul p m`：系数 `⌊aᵢ·10^p⌋·10^(p·mul)`、rhs `⌈b·10^(p(mul+1))⌉`；
- **`emitRowDat_valid`**：模型行 `ΣaᵢPᵢ ≤ b` + `P ≥ 0` ⇒ 发射行成立。与 `emitRow_valid`
  同一证明骨架，rhs 只取整一次（`.dat` 口径）。**一个 45 行引理覆盖全部 79 族**；
- `rowOfDat`/`computeRowDat_sound`（rfl）/ **`rowValidOfDat`**（79 族一个证明）；
- `emitRowDat_zero`：`mul=0` 时与 landed `emitRow` **同一行**（5 个界/目标族的复用依据）；
- `mainRowDatLit`/`mainRowDatLit_eq`/`mainRowDatLit_valid`：`.dat` 的 `-Σln ≤ -12 @ 10^(3p)`
  字面主行 = landed `mainRow p=3`，contravening ⇒ 行成立。

**为什么必须新加一层**：`gen_farkas`/HOL 对约束行取 `ceil(b·10^(2p))`（先乘 `10^p` 再取整），
landed 桥取 `ceil(b·10^p)·10^p`（先取整再缩放）。二者都是合法弱化，但 `.dat` 行更紧
（例：`azim_sum` p=3 rhs `6,283,186` vs 桥 `6,284,000`）——**不能**用 `emitRow_valid` 覆盖
`.dat` 行；`emitRowDat_valid` 是缺失的那一块。

### 2.2 层 B：逐族字面行对齐（sample00：17/17；gi342：7 代表 + 数据面 407/407）

每族 2–3 个声明（def + `norm_num` spec + rowValid），实测 **19–25 行/族**：

- sample00：12 个约束族（`azim_sum(_neg)`、`rhazim_sum`、`tau_sum3/4/5_neg`、`rho_def`、
  `tau4/5`、`ineq114/115/120`）新建 `.dat` 字面行；5 个界/目标族直接复用 landed `row3*`
  （`emitRowDat_zero` 保证同一行）。
- gi342：7 个代表族覆盖该终端全部新形状（node label / node-of-dart / next-dart / opposite
  dart / face-sum 列表 / 独立取整的 `_neg`）。`yy10` 完整闭合（spec + 语义有效性）。

`.dat` 行不是"重新发明"：spec 的右端就是 `rowOfDat g 3 fam i`（= `emitRowDat` 作用于 landed
`modelOf`），字面值来自归档数据；等式由 `norm_num`（p=3 常数）关闭。

### 2.3 层 C：终端装配（仅 sample00 完整）

- `datRows` = 归档 recipe 顺序的 96 行（95 行 + 主行）；`datCore = coreOfRows colOfDat 104 …`；
- **`datCore_eq_packed`**：`datCore` 的 `nvars/cols/rhs/mults` **由内核 `decide` 等于**
  `spToDense (decodePacked Wc Wr Wm packed)` —— 即**字面值 = 归档 `.dat` 数据**（无 Python 漂移）；
- `datCore_check`（经稀疏 checker 桥）/ `datCore_check_direct`（独立 `decide`）；
- `datRowsValid`（`RowsSatisfy`）→ `sparseCheck_sound` → `sample00Dat_terminal_complete`。

### 2.4 公理面（逐字，见 Evidence E4/E5）

```
'sample00Dat_terminal_complete'   depends on axioms: [propext, Classical.choice, Quot.sound]
'giRowsSat'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'datCore_eq_packed'               depends on axioms: [propext, Quot.sound]
'datCore_check_direct'            depends on axioms: [propext, Quot.sound]
'rowValidOfDatYy10'               depends on axioms: [propext, Classical.choice, Quot.sound]
```

**零 `sorryAx`；数据对齐与独立复检只要 `[propext, Quot.sound]`（比标准三更窄）。**

---

## §3 数据面逐行对齐（Python 机器证据）

`gen/model_check.py`：把 `LPRecipeG5Bridge.modelOf` + `.dat` 取整口径在 Python 里**独立重实现**，
与归档 `.dat` 核的行逐项比较（系数多重集合 + rhs，精确整数）。

| 终端 | 比较行数 | 完全一致 | 不一致 |
|---|---:|---:|---|
| sample00 #58 t0 | 95 | **95** | 0 |
| gi342 #342 t0 | 408 | **407** | 1（`yy10`，不在 `Fam`） |
| gi630 #630 t2 | 459 | **447** | 12 行 / **11 族**（`azim2c, azim3c, yy10×2, yy15, tauB4h, tau5h, ineq52, ineq73, ineq74, ineq102, ineq20`） |

这**不是**内核证据（Python 重实现可能错），所以 sample00 的同一事实另有内核证明
（`datCore_eq_packed`：字面核心 = packed 归档核）；gi342 由 7 个 Lean spec + 该表共同支撑。
两套独立实现（Python / Lean `norm_num`）在 19 个族上一致。

另：**常数表示**：`gen_farkas` 用 55 位十进制 π/sol0/c1/r218/s8，桥用 16 位 GLPK 常数。
本车道的 95 + 407 + 447 行在 p=3 上全部一致（与 `lp-dat-direct` E9 的 962 行 0 差异同向）；
p=4–7 **未验证**（U1）。

---

## §4 缺口量化

### 4.1 单终端（实测行数）

| 项 | sample00（已闭） | gi342（残差） |
|---|---:|---:|
| 图数据 + recipe + 列序（生成） | 30（`datVars`）+ 0（recipe 复用 landed） | 75（faces/recipe/yy10）+ 75（`datVarsGi`，未做） |
| 12/63 族字面行（def + spec） | 218（12 族） | 7 族已做 ≈136；**57 族 ≈1,083** |
| 逐族 rowValid | 57（12 条） | 1 套通用（已完成）；余 57 族 ≈60（或 dispatch 60） |
| 核心 + 数据对齐 + 终端 | 137（§4–§7） | **≈150**（同模板） |
| 模块总计（实测） | **550 行** | **374 行（已完成部分）** |
| 残差 | **0** | **≈1,300–1,400 行（机械/生成）** |

### 4.2 全库 42,889 终端（修订估计，替换 recon 的 2,500–5,000）

- **共享族层**：recon 216 族，其中 **79 族已 landed**（`semOf` 114 + `modelOf` 190 +
  `computeRow_sound` 322 ≈ 626 行）；**62 个桥外族** × 19–25 行/族 ⇒ **≈1,200–1,550 行**
  （纯新增；`yy10` 已示范，无需 DEF-FIX）。
- **共享装配/模板**：kit 181 + 终端模板 ≈200 ⇒ ≈380 行。
- **手写增量合计 ≈1,600–1,950 行**（在 landed 2,096 之上）；低于 recon 的 2,500–5,000，因为
  79 族模型行与取整核已存在。
- **每终端数据**（生成，不计手写）：recipe ≈30–70、`datVars` ≈30–75、核心/对齐/终端模板
  ≈100–150 ⇒ **≈160–300 行/终端**，与 `.dat` 导入数据同量级（42,889 × ≈200 ≈ 8.6M 行生成数据，
  与 packed 路线的 1.3–1.6 GB 源同量级）。
- **成本风险**：本车道的 `datCore_eq_packed` 是**稠密** O(rows×cols) `decide`（sample00 96×104
  合计 40.5 s / 7.5 GB 含两次）；gi342 规模未实测。量产应用**逐族 spec**（每族一次、与实例无关）
  替代稠密相等，或改稀疏相等（U2）。

---

## §5 「checker PASS → 债务可闭」还差什么（本车道逐条回答）

1. **取整口径**：`.dat` 行（rhs 取整在 `2p`）≠ landed 桥行（rhs 取整在 `p` 再缩放）。
   `farkasCheck` 只证明「这组字面行无有理解」——**与 LP 模型无关**。缺口 = 逐族证明
   「字面行 = `emitRowDat`(模型行)」。**已解决**：`emitRowDat_valid`（81 族通用）+ 逐族 spec
   （sample00 17/17 内核；gi342 7/64 内核 + 407/408 Python）。
2. **桥外族**：gi342 的 `yy10`（全局 62 族）。**已示范纯新增闭合**（无 DEF-FIX、不改 `Fam`）；
   每族 ≈10–25 行。
3. **常数表示**：55 位（数据生成）vs 16 位（桥）。p=3 上 3 个终端 × 949 行全一致；
   p=4–7 需逐族常数一致引理（U1）——**这是 p≥4 量产的真实缺口**。
4. **主行（lnsum）**：`.dat` 的 `-1e9/-12e9`（p=3）与 landed `mainRow` 在 p=3 定义等值；
   其它 p 需 `mainRowDatLit` 的 p-泛化（U3）。
5. **终端组装**：语义行 → 稠密核心 → checker 矛盾（sample00 已做；需要每终端一份 recipe 数据
   + 约 100 行模板）。
6. **全局接口（本车道不做，仍是最大块）**：
   - 终端树 → 每记录 → 42,889 的**覆盖桥**（`LPCoverage.lean` 267 行快照未入仓；import 环）；
   - 记录 ↔ 产物模块**钉定**（`LPSchema.LpTerminalPin` 已落，`LPAll:553` 未接）；
   - `LpIneqs`（127 条注册表）与 LP 终端**无关**；LP 终端进入的是
     `linear_programming_results` 的逐终端分量，接通全局仍需 `lp_main_estimate` 与 archive 图链。
   ⇒ **本车道的 PASS 只到「单终端语义矛盾」；`nliLpIneqs`/hLP 未闭，也不因本车道减少一条 sorry。**

---

## §6 预算自报

- Lean 单文件岛编 **17 次有计时日志**（13 个模块 + 4 个探针）；另有模块迭代失败重跑 10 次
  （同 tag 覆盖，日志不存）；本车道始终 ≤1 lean（全局最多 2，另一车道 1 个）；峰值 RSS **7.69 GB**（fresh `LPRecipeG5Sample00`），本车道交付件峰值 **7.50 GB**
  （sample00 桥）；全局 pressure 全程 1，swap 稳定。
- CPU（user）合计 ≈ **0.28 CPU·h**；墙钟 ≈ 5 h（读码、池重建、4 个新模块 × 多轮编译、3 终端
  Python 对表、交付）。
- 触线：零 `lake build`、零 `exec`、零 SoPlex、零 certtm、零 tracked 改动、零禁词声明。
- **未触发 BUDGET_EXHAUSTED。**

---

## §7 UNRESOLVED / 风险

- **U1（p≥4 常数对齐）**：55 位 vs 16 位常数只在 p=3 验证（95+407+447 行）。p=4–7 的逐族
  spec 需要常数一致引理（或改用 55 位模型常数的新 `modelOf` 变体，但那是定义改动 → DEF-FIX）。
- **U2（稠密数据对齐的扩展性）**：`datCore_eq_packed` 是 O(rows×cols) 内核 `decide`；gi342
  规模（409×277）与中位终端（≈717×350）未测。量产建议逐族 spec（与实例无关，一次证明）。
- **U3（主行 p-泛化）**：`mainRowDatLit` 固定 p=3 字面；其它 p 需 `ceil(-12·10^(3p))` 的
  通用引理（整数情形 trivially 等值，但未写）。
- **U4（桥外族清单）**：gi630 t2 有 11 族桥外（`azim2c, azim3c, ineq20, ineq52, ineq73, ineq74,
  ineq102, tau5h, tauB4h, yy10, yy15`）；本车道只闭合 `yy10`。
- **U5（全局接口）**：覆盖桥/记录钉定/`lp_main_estimate` 未动；`LpIneqs` 未动（与终端无关）。
- **U6（变量列语义的 label/position 约定）**：`.dat` 的 node 族列用 **node label**、
  dart 族列用 **dart position**、`sol/tau` 用 face 下标；本车道的 `colOfDat`/`datVars` 按此
  构造并由 `datCore_eq_packed` 内核验证（sample00）。其它终端的列序由 `gen/emit_vars.py` 生成。

---

## §8 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`、`measurements.tsv`、`SHA256SUMS`。
- `src/LpSemKit.lean`（181 行，通用 `.dat` 取整语义核）、`src/LpSemBridgeSample00.lean`（550 行，
  完整终端）、`src/LpSemBridgeGi342.lean`（374 行，语义半 + `yy10` + 7 代表族）。
- `patch.diff`：**纯新增** 3 文件（`a/lean/... b/lean/...`，`git apply --check` PASS）。
  **依赖**（也是纯新增，来自前车道快照，本 patch 未包含）：`lean/LpSparseCheck.lean`、
  `lean/LpPackedCheck.lean`（`lp-sparse-packed-checker-w1` 的 patch）+ `lean/LPFarkasCMFlat.lean`
  + 两个生成的数据叶 `lean/LpPackedSample00.lean` / `lean/LpPackedGi342.lean`。
- `gen/`：`model_check.py`（Python 重实现 + 3 终端逐行对表）、`emit_vars.py`（`.dat` 列 →
  `LpVar` 列表）、`emit_gi342.py`（faces/recipe 片段）、`env.sh`、`compile_one.sh`、`guard.sh`、
  `build_chain.sh`、`build_packed.sh`。
- `probes/`：`P1_floor.lean`（内核不可算 `Int.floor/ceil` 的负结果）、`P2_kfloor.lean`
  （`Rat.num/den` 同样不可算）、`P3_final_probe.lean`/`P4_axioms_all.lean`（公理面复检）。
- `out/`：`datVars_sample00.txt`、`gi342_frag.txt`、`model_check_{58,342,630}.json`、
  各模块 olean。
- `logs/`：17 次有计时的编译 `.out`/`.err`（含 P1/P2 两个负结果探针；模块迭代的失败轮同 tag
  被覆盖，失败摘要见 §2.1/E2 与开发记录）。
