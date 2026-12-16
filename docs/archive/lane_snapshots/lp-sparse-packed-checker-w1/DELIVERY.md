# DELIVERY — `lp-sparse-packed-checker-w1`（O(nnz) 稀疏 checker + packed 单 `Nat` 数据）

- 日期：2026-12-02。主仓 HEAD（收线时以 `git rev-parse HEAD` 为准，见 Evidence E0；本车道
  **零 tracked 改动**，`git status --porcelain` 空）。
- 工具链：Lean **4.32.2**（`lean/lean-toolchain` 默认）；工作目录 `/tmp/lp-sparse-packed-checker-w1/`；
  快照 `~/c17_backup/lane_snapshots/lp-sparse-packed-checker-w1/`（0 symlink）。
- 输入来源：`lp-dat-direct-w1`（`.dat` 直导 + dense 成本基线）、`certkit-pilot-w1`
  （单 `Nat` 打包先例）、`hol-cert-import-recon-w1`（终端分布）。
- 合规：零新增 `axiom`/`sorry`/`admit`/`native_decide`；未删既有 sorry；未改任何既有陈述/定义；
  未动 certtm/`bb_arb`；**未重跑 SoPlex**（只读 `.dat` + 在库 `parse_lpcert`/`gen_farkas`）；
  零 `lake build`、零 `exec`、本车道并发 ≤1 lean。

---

## §0 判词（严格限定对象）

**PASS（限定：`easy_4.dat` 的 3 个既有终端 + 1 个中位终端；当前表示/当前内核/本机预算）。**

1. **O(nnz) 稀疏 checker 成立**：`LpSparseCheck.farkasCheckSp` 只遍历非零元（列主序稀疏列
   + 32 分块的乘子表），对 4 个终端全部通过；对损坏实例（首个 mult +1）全部拒绝。
2. **与 landed `farkasCheckCol` 的判词一致**：`farkasCheckSp_toDense`（标准三）给出
   稀疏通过 ⇒ 分散后的稠密 `farkasCheckCol` 通过；同数据比较探针证明新 `spToDense` 核与
   `lp-dat-direct` 的旧 dense 核**逐字段相同**；对损坏实例，`farkasCheckCol (spToDense bad)`
   直接 decide 为 `false`（sample00 尺度）。
3. **packed 单 `Nat` 数据成立**：每终端数据打成一个 `Nat`（按终端选择 cw/rw/mw 字段宽度），
   单趟解码；`decodePacked packed = 字面稀疏核` 在 4 个终端由内核 `decide` 证明（零公理），
   另有独立 Python round-trip（同 4 终端，含负控位翻转）。
4. **成本**（4 终端实测，fresh 池；直接对比同机 `lp-dat-direct` 现形态）：

   | 终端 | 旧形态 wall | 新 packed wall | 加速 | 旧 olean | 新 packed olean | olean 缩小 |
   |---|---:|---:|---:|---:|---:|---:|
   | sample00（96 行） | 7.20 s | **1.22 s** | 5.9× | 1,135,024 B | **30,376 B** | 37.4× |
   | gi342（409 行） | 74.95 s | **2.44 s** | 30.7× | 3,874,792 B | **36,640 B** | 105.8× |
   | gi630 t2（460 行） | 95.54 s | **2.49 s** | 38.4× | 4,255,664 B | **37,520 B** | 113.4× |
   | med694（695 行，中位） | 198.61 s | **3.40 s** | 58.4× | 6,129,200 B | **42,256 B** | 145.0× |

5. **全库 42,889 终端投影 [EST]**：**≈41–55 CPU·h / ≈1.8–2.2 GB olean**（源 ≈1.3–1.6 GB），
   **进入并优于**任务目标带 60–100 CPU·h / 15–25 GB olean。对手册 `lp-dat-direct` 的
   42,889 ≈1,950 CPU·h / ≈280 GB [EST] 为 **≈35–48× / ≈130–155×** 降本；按本机实测
   median 198.61 s 外推旧形态 ≈2,367 CPU·h / ≈263 GB，则 **≈43–58× / ≈120–145×**。
6. **不写“债务可闭”**：本车道只交付 checker/数据表示；**语义覆盖桥（字面行 ↔ `LpIneqs`/
   `lp_main_estimate`）未做**，checker PASS 不等于债务闭合（与 `lp-dat-direct` §0.3 同口径）。

---

## §1 两个纯新增件（不接线）

### 1.1 `LpSparseCheck`（checker 层，纯定义 + 证明）

- `LpFarkasCoreSp`：`cols : List (List (Nat × Int))`（列主序稀疏支持，`(row, coef)` 行号严格
  递增）+ `rhs : List Int` + `mults : List (List Nat)`（32 个一块，末块补 0）。
- `farkasCheckSp : LpFarkasCoreSp → Bool` =
  ① `rhs.length ≤ mults.length * 32`（乘子覆盖）；
  ② 每列 `sortedRows`（行号严格递增）+ 行号 < rhs 长；
  ③ 每列 `spDot c mults == 0`（只遍历 support；乘子按 `chunkGet` 读，≤ j/32 + j%32 个 cons）；
  ④ `coreRhsSum rhs (multsFlat mults rhs.length) < 0`。
- `spToDense`：把稀疏列分散成 landed `LpFarkasCoreCol`（`range nrows` 查表；乘子用
  `multsFlat` 展开）。**不读主池旧 olean**（fresh 链，见 Evidence E0）。
- `farkasCheckSp_toDense`：稀疏通过 ⇒ 分散后稠密 `farkasCheckCol` 通过（标准三）。
- `farkasCheckSp_sound`：checker 通过 ⇒ 稀疏行系统（行 j 的约束 = `Σᵢ A[i,j]wᵢ ≤ rhs_j`，
  `A` 为稀疏查表系数）无 ℚ 解；经 landed `farkasCheckCol_sound`，标准三。
- 支撑引理：`spDense_dot_eq_spDotF`（稠密列点积 = 稀疏 support 和，需有序 + 在界）与
  `spDotF_eq_spDot`（扁平乘子表 = 分块查表）。两件都只依赖 `LPFarkas` 的
  `coreColDot`/`coreRhsSum`，未改既有定义。

### 1.2 `LpPackedCheck`（数据层，纯定义 + 一个转发定理）

- 格式（LSB first）：`nrows:16, ncols:16`；每列 `count:16` + `count × (row:16, coef:cw-zigzag)`；
  然后 `nrows × rhs:rw-zigzag`，`nrows × mult:mw`（decoder 直接切成 32 块，末块补 0）。
  **cw/rw/mw 按终端取最小位宽**（pj 终端由生成器算出，以字面 divisor `2^cw` 等传给
  `decodePacked`）；4 个 p=3 终端实测 `31/35/19–20` bits。
- `decodePacked (Wc Wr Wm : Nat) (s : Nat) : LpFarkasCoreSp`：结构递归，**每个字段恰好读一次**；
  数据本身是一个 `Nat` 字面量。
- `farkasCheckPacked = farkasCheckSp ∘ decodePacked`；`farkasCheckPacked_sound` 直接转发
  `farkasCheckSp_sound`（标准三）。
- 数据等价：每终端探针 `ProbeDecEq*` 用内核 `decide` 证明
  `decodePacked Wc Wr Wm packed = 字面稀疏核`（**不依赖任何公理**）。

### 1.3 生成器（快照 `gen/`，不入 patch）

- `gen/pack_emit.py`：`build_core`（复用 `direct_import.py`，与 `lp-dat-direct` 同一
  `parse_lpcert`/`gen_farkas` 路径）→ 列主序稀疏 → 位宽/打包 → 发射
  `LpSpLit<Name>` / `LpPacked<Name>` / `LpPackData<Name>` / `ProbeDecEq<Name>`。
- `gen/roundtrip.py`：独立 Python 按 `LpPackedCheck` 的同一格式解包，4/4 与源数据逐字段一致，
  且“首 mult +1”的位翻转在解包后精确可见（负控的位偏移正确）。
- `gen/neg_emit.py`：负控 + 同数据探针发射；`gen/collect.py`：measurements.tsv 汇总。

---

## §2 逐终端实测（fresh 池；`/usr/bin/time -l`；`nice -n 19 lean -j 1 --threads=1`）

### 2.1 新形态

| 终端 | rows×cols | nnz | widths c/r/m | packed bits | packed wall/s | user/s | RSS/GB | packed olean/B | 源/B | 稀疏字面量 wall/s | 稀疏字面量 olean/B | data-only/s | decode-eq/s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sample00 | 96×104 | 242 | 31/35/20 | 18,350 | **1.22** | 0.86 | 1.52 | **30,376** | 6,481 | 1.81 | 910,448 | 0.18 | 1.27 |
| gi342 | 409×277 | 893 | 31/35/19 | 68,521 | **2.44** | 2.01 | 1.70 | **36,640** | 19,019 | 6.01 | 3,508,736 | 0.28 | 4.16 |
| gi630 t2 | 460×320 | 970 | 31/35/19 | 75,582 | **2.49** | 2.06 | 1.72 | **37,520** | 20,784 | 6.86 | 3,938,144 | 0.29 | 4.78 |
| med694 | 695×427 | 1,470 | 31/35/19 | 113,484 | **3.40** | 2.96 | 1.84 | **42,256** | 30,262 | 11.51 | 5,732,032 | 0.42 | 8.83 |

- “稀疏字面量”列 = 同一份数据不打包（`List (List (Nat×Int))` + 分块 mults 字面量），
  用来把 checker 收益与数据表示收益分开：gi342 6.01 s / 3.51 MB vs 老形态 74.95 s / 3.87 MB
  ⇒ **checker 本身 ≈12.5× 加速，字面量 olean 几乎不变**；packed 叶再降到 2.44 s / 36.6 KB。
- packed 叶的成本分解（med694）：data-only 0.42 s（Nat 字面量本身）+ import/装配 ≈1.0 s
  + decode+check ≈2.0 s；checker 摊到 nnz ≈1.3 ms/个非零元（老形态 ≈0.6 ms/cell ×
  296,765 cells ≈178 s）。

### 2.2 旧形态（`lp-dat-direct` 现形态，本机 fresh 池复现）

| 终端 | wall/s | user/s | RSS/GB | olean/B | 源/B |
|---|---:|---:|---:|---:|---:|
| sample00 | 7.20 | 6.79 | 2.26 | 1,135,024 | 6,829 |
| gi342 | 74.95 | 73.73 | 9.68 | 3,874,792 | 21,178 |
| gi630 t2 | 95.54 | 93.97 | 11.87 | 4,255,664 | 23,073 |
| med694 | 198.61 | 194.95 | 22.12 | 6,129,200 | 34,034 |

- 与 `lp-dat-direct` 快照数字（7.28 / 76.45 / 97.32 s；olean 1,135,096 / 3,874,864 / 4,255,736）
  逐项一致（≤2%），说明两次 fresh 链可比。

### 2.3 判词一致性 / 负控

- `ProbeSameDenseSample00`（7.49 s）/ `ProbeSameDenseGi342`（99.37 s / 15.11 GB）：新
  `spToDense` 核与旧 dense 核的 `cols`/`rhs`/`mults`/`nvars` 逐字段 `decide` 相等
  （各 `[propext]`）⇒ 两边检查的是**同一份数据**。
- `ProbeNegPacked*`、`ProbeNegSp*`：首 mult +1（sample00 235→236、gi342 1→2）后
  `farkasCheckPacked = false` / `farkasCheckSp = false`（`[propext]`）。
- `ProbeNegDenseSample00`：同一损坏数据在 landed 稠密 checker 上 `farkasCheckCol = false`
  （直接 decide）⇒ 通过/拒绝两个方向都一致。
- `ProbeDensePosSample00`：对 packed 叶的 `spToDense` 核直接 decide `farkasCheckCol = true`
  （不经桥）⇒ 桥非空转。

---

## §3 全库 42,889 投影（[EST]，限定当前表示/引擎/本机）

### 3.1 标定

- 4 点（p=3，min/median/max 附近）拟合：`wall ≈ 0.80 + 0.00177 × nnz` 秒
  （1.22/2.44/2.49/3.40 对应 nnz 242/893/970/1470；留一残差 ≤0.06 s）。
- recon 抽样 1,121 终端的分布：rows 均值 716.6 / 中位 728；**nnz 均值 1,506.6 / 中位 1,523 /
  p90 1,780 / max 2,105**；p 分布 p3 57% / p4 33% / p5 8% / p6 1%（p7 未入抽样）。
- 位宽随 p 增大（p4–p6 的 cw/rw/mw 约 35–64 bits），按 +10% 计。

### 3.2 投影

| 项 | 估算 | 依据 |
|---|---:|---|
| 单终端 wall（均值 nnz 1,507） | **≈3.5 s** | 拟合 + 实测 4 点 |
| 全库 CPU·h | **≈41–55** | 42,889 × 3.47–4.5 s（含 +10% p 宽余量） |
| 全库 olean | **≈1.8–2.2 GB** | 42,889 × 42,256 B（中位叶实测）×1.0–1.2 |
| 全库源 | **≈1.3–1.6 GB** | 42,889 × 30,262 B |
| 对照 `lp-dat-direct` 现形态 | ≈1,950 CPU·h / ≈280 GB [EST] | 其 §6 |
| 降本 | **≈35–48× CPU / ≈130–155× olean** | 上两行 |

**结论：进入并优于 60–100 CPU·h / 15–25 GB 目标带。** 注意这是 **EST**（4 个 p=3 终端的
实测拟合 + 分布假设），p=4–7 未逐个实测；`hard_7`（max 987 行）未取终端（见 §7）。

---

## §4 公理面（逐字，见 Evidence E2/E3）

```
'LpPacked*.core_check'   depends on axioms: [propext]
'LpPacked*.dense_check'  depends on axioms: [propext, Classical.choice, Quot.sound]
'LpPacked*.row_check'    depends on axioms: [propext, Classical.choice, Quot.sound]
'LpPacked*.core_unsat'   depends on axioms: [propext, Classical.choice, Quot.sound]
'ProbeDecEq*.decode_eq'  does not depend on any axioms
'LpSparseCheck.farkasCheckSp_toDense' / '..._sound' : [propext, Classical.choice, Quot.sound]
```
- **零 `sorryAx`**；核心算术门 `core_check` 只要 `[propext]`（比标准三还窄）；
  数据等价 `decode_eq` 零公理；soundness/桥/负控各标准三或 `[propext]`。
- 既有 `Kepler.Text.LP.farkasCheckCol_sound` = 标准三（fresh LPFarkas，Evidence E0）。

---

## §5 消掉/未消掉的成本项

**消掉（实测）**：
- 稠密 `O(rows×cols)` 内核遍历：改为 `O(nnz)` 列遍历（gi342 每叶 decide ≈68 s → ≈5 s
  的稀疏字面量口径；packed 口径 ≈2.4 s）；
- 字面 `Int`/`Nat` 元素的 olean 成本（≈1.4–2.0 KB/元素）：改为单 `Nat`（≈1.15–1.3× 二进制
  大小），gi342 3.87 MB → 36.6 KB（105.8×）；
- 大终端的内存：gi630 11.87 GB → 1.72 GB（6.9× 低）。

**未消掉（明确交班）**：
- 每叶固定成本 ≈1.0 s（Lean 启动 + 导入 `LPFarkas`/kit），即全库固定 ≈11–12 CPU·h；
- checker 的 `Int` 乘法与 cons 遍历 ≈1.3 ms/nnz（可再用 row 重排 / 树形乘子表压，
  本轮未做）；
- 语义覆盖桥：字面行 ↔ `LpIneqs`/`lp_main_estimate`（62 桥外族、`emitRow'` rhs 口径、
  常数对表）——**不在本车道范围，checker PASS 不是债务可闭**；
- 记录 ↔ 产物 id 钉定（`LPSchema` 已落、`LPAll` 未接）仍然是下一张工单。

---

## §6 交接：全库量产接口与风险

**接口**（全在快照 `src/`，namespace 见文件头）：
- `LpSparseCheck.LpFarkasCoreSp` / `farkasCheckSp` / `spToDense` / `farkasCheckSp_toDense` /
  `farkasCheckSp_sound` / `spRowSum`；
- `LpPackedCheck.decodePacked (Wc Wr Wm : Nat) (s : Nat)` / `farkasCheckPacked` /
  `farkasCheckPacked_sound`；
- 每叶模板：`Wc/Wr/Wm` 字面 divisor + `packed : Nat` + `core := decodePacked Wc Wr Wm packed`
  + `core_check`（`by decide`）+ `dense_check`（桥）+ `rowCore`/`row_check`（`LPFarkasCM` 换向）
  + `core_unsat`（soundness）。
- **每叶必须 `set_option maxRecDepth 100000`**（沿用 `lp-dat-direct` B7 坑；否则
  `maximum recursion depth` + `sorryAx` 错误态）。

**风险/约束**：
1. **16-bit 头/行号/列计数上限 65,535**：recon max rows 987、max nnz/col 远小于此；若将来
   出现更大的终端，需把 16 改成 20/24（生成器与 decoder 同步改）。
2. **位宽由生成器选择**：cw/rw/mw 必须覆盖该终端所有 zigzag 值（生成器有 assert）；p=7 的
   `mults[0]=10^21` 与 lnsum rhs `12·10^21` 已纳入（rw 至少 75 bits），4 个实测终端是 p=3。
3. **池**：主池 `LPFarkas.olean` 仍可能是 import-slim 前旧件（`lp-dat-direct` U1）；本车道
   全部数字用 fresh 链（Evidence E0）。量产必须先修池或按 §7.1-19 开 fresh 链。
4. **模块位置**：本快照的 kit 是**扁平模块**（`LpSparseCheck` / `LpPackedCheck`，`lean/` 顶层，
   与 `CellSound.lean` 同型），patch 纯新增、不接线；若要入 `Kepler.Text.LP.*`，需机械改
   namespace/import（陈述与证明零改动），由编排者按落库流程做。
5. **语义桥接口**：`spRowSum` 的语义就是“逐行稀疏系数 × 权重”，覆盖桥只需把每个字面行
   证成模型行的弱化形（系数/rhs 逐行），**不需要**再经过 `farkasCheckCol` 的稠密表示；
   `farkasCheckSp_sound` 直接消费该语义。
6. **不能把本车道当债务闭合**：`core_unsat` 的假设是“该终端稀疏行系统无 ℚ 解”，
   到 `LpIneqs` 还差每个字面行 ↔ 模型行的语义桥（`lp-dat-direct` §5 的 B1/B2）。
7. **`decide` 是 +kernel 检查的**（`by decide` 的证据项被内核复核过；`[propext]`），
   未使用 `native_decide`/precompile。

---

## §7 预算自报

- Lean 单文件岛编 **≈43 次有计时日志**（另有若干无计时的探索/失败重跑）；本车道
  **始终 ≤1 lean**；峰值 RSS **22.12 GB**（旧形态 med694，watchdog 未触发）；其余
  ≤15.11 GB（同数据 gi342 探针）；全局 pressure 全程 1。
- CPU（user）合计 ≈ **0.15 CPU·h**；墙钟 ≈ **2.5 h**（含读码、生成器、fresh 池、原型、
  4 终端 ×3 形态、旧形态复现、负控/同数据探针）。
- 触线：零 `lake build`、零 `exec`、零 SoPlex、零 certtm、零 tracked 改动、零禁词声明。
- **未触发 BUDGET_EXHAUSTED**；未完成项都是显式 UNRESOLVED 或下一张工单。

---

## §8 UNRESOLVED / ERRATA

- **U1（p=4–7 未实测）**：4 个实测终端全是 p=3；p4–6 的位宽/成本按 +10% 建模，p=7 只有
  位宽覆盖论证（rw ≥75 bits），**没有 Lean 实测**。投影因此标 [EST]。
- **U2（median 终端选择）**：选 `easy_4.dat #15 t0`（hid 29351946380，694 行 + lnsum = 695 行，
  nnz 1,470），与 recon 的 rows 中位 728 / nnz 中位 1,523 同量级；不是严格统计中位样本。
- **U3（旧形态 median 的内存）**：旧形态 median 实跑完成（198.61 s / 194.95 user / peak RSS 22,119,972,864 B = 22.12 GB / olean 6,129,200 B），**在 24 GB 单进程护栏内**（watchdog 阈值 24,000,000 KB 未触发，pressure 全程 1，swap 稳定 4.48 GB）。
- **U4（解码的渐近复杂度）**：`decodePacked` 是单趟顺序除法，位数 n 时约 O(n²) 位操作；
  4 个实测规模下 data-only ≤0.42 s，未成为瓶颈；更大终端（>2,000 nnz）若 decode 抬头，
  可用分块 Nat（多字面量）或除治（divide-and-conquer）解码，**但会改变“单 Nat”形态**，
  需用户裁决。
- **U5（池新鲜度）**：主池 `LPFarkas.olean` 的 sha 与 HEAD fresh 重编不同（`lp-dat-direct` U1
  同款；本车道 fresh 链 `679326a5…`，600,736 B）。量产前必须复核。
- **U6（`hard_7` 未取终端）**：最大图 `hard_7`（9,080 终端、max 987 行）未取实测终端；
  投影用 `easy_4`/recon 分布外推。
- **ERRATA（无）**：本轮未发现上方数字需要更正的错误。

---

## §9 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`、`measurements.tsv`、`SHA256SUMS`。
- `src/`：`LpSparseCheck.lean`、`LpPackedCheck.lean`（两个纯新增件）；4 终端 ×
  `LpSpLit*/LpPacked*/LpPackData*/ProbeDecEq*`；旧形态 4 叶（`LpDat*S.lean`）+ `LpSparseKit.lean`；
  `LPFarkasCMFlat.lean`；负控/同数据/直接 decide 探针；`LpProtoKit.lean` + `LpProtoMed694.lean`
  （原型，仅测量，不交付）。
- `gen/`：`pack_emit.py`、`direct_import.py`（前车道）、`find_gi.py`、`roundtrip.py`、`neg_emit.py`、
  `collect.py`、`env.sh`、`compile_one.sh`、`run_new.sh`、`run_old_med.sh`、`run_probes.sh`。
- `out/`：`*.pack.json`（4 终端元数据/位宽/位串长度）、`Med694.old.json`、关键 olean。
- `logs/`：全部编译 `.out`/`.err`（含失败/重跑）。
- `patch.diff`：**纯新增** `lean/LpSparseCheck.lean` + `lean/LpPackedCheck.lean`（双侧
  `a/lean/... b/lean/...`；`git apply --check` PASS；不接线）。
