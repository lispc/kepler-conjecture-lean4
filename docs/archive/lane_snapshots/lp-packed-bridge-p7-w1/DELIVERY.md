# DELIVERY — `lp-packed-bridge-p7-w1`

**p=7 / MED / H7 终端层：稠密 `decide` → sparse/packed checker + 行对齐桥（研究 pilot）**

- 日期：2026-12-02。开工 HEAD `87ff85440`；**主仓 tracked 文件零改动**（纯新增，patch 未 apply，在快照）。
- 工作目录 `/tmp/lp-packed-bridge-p7-w1/`；快照 `~/c17_backup/lane_snapshots/lp-packed-bridge-p7-w1/`（0 symlink）。
- 工具链：Lean **4.32.2**（主仓默认池 `.lake`，只读）+ `lp-semantic-bridge-full-w1` 的 olean（只读复用）。
  单文件岛编 `nice -n 19 lean -j 1 --threads=1`，本车道 **≤1 lean**；编译前过 `~/c17_backup/orch_guard.sh`。
- 合规：**零新增 `axiom`/`sorry`/`admit`/`native_decide`**；**未改**任何既有陈述/定义；未接线
  `nliLpIneqs`/hLP、SORRIED 不减；未动 certtm/`bb_arb`；零 `lake build`、零 `auto_gate.sh`、
  零地图仪器、零 `exec` 起 lean；池复制式、0 symlink。

---

## §0 判词

**PASS（三个目标终端全部内核通过，`_sound` 标准三、零 `sorryAx`）。**

| 终端 | 对象 | p | 行×列 | `_sound` 公理面 | 稠密旧路线 |
|---|---|---:|---|---|---|
| **P7** | `hard_14.dat` graph #0 terminal #44 | 7 | 691×417（.dat 列；dense 417+1 padding） | `[propext, Classical.choice, Quot.sound]` | **>34 min 未收 / 外推 >24 GB（RESOURCE-PAUSED，未证）** |
| **MED** | `easy_15.dat` #153 t0（median 行数） | 3 | 736×451 | `[propext, Classical.choice, Quot.sound]` | 未发起（资源闸） |
| **H7** | `hard_7` g0 t1 | 4 | 657×415 | `[propext, Classical.choice, Quot.sound]` | 未发起（资源闸） |

三个终端的 `_check` 类定理公理面：`sp_check`/`packed_check` = `[propext]`；`rows_eq`/`align` =
`[propext, Quot.sound]`；`rhs_align` = `[]`。**全链无 `sorryAx`。**

`_sound` 的**陈述与稠密终端逐字相同**（§2），因此这不是"换了个定理"，而是同一终端的同一
矛盾，只是检查器从 O(cells×idxOf) 的稠密 `farkasCheckCol (T.coreOf lit)` 换成了
O(nnz) 的 packed 证书 + 显式 O(nnz) 数据对齐桥。

---

## §1 方法（三层，全部标准三）

### 1.1 复用（只读，未修改）

- `lean/LpSparseCheck.lean`（landed）：`farkasCheckSp`（O(nnz) 稀疏检查器）、
  `spRowSum`、`spToDense`、`farkasCheckSp_toDense`、`farkasCheckSp_sound`（标准三）。
- `lean/LpPackedCheck.lean`（landed）：单 `Nat` packed 格式 `decodePacked`、
  `farkasCheckPacked`、`farkasCheckPacked_sound`。
- `lp-semantic-bridge-full-w1`（待落库）的 `LpTermX`/`LpSemKitX`/`LpSemFamX`/`LpCoreX`/
  `LpLitP3/P4/P7`：`TermX`、`LpVarX`、`semOfX`、`rowOfDatX`、`rowValidOfDatX`、
  `litRowP{p}` 与 `litRowP{p}_spec`、`sparseSumX`、`lsum_eq_sparseSumX`、`getD_map_of_ltX`、
  `getD_memX`。
- `/tmp/lp-dat-fleet-w1/gen/{direct_import.py,pack_emit.py}`：`.dat` → 稀疏核（含精确
  Farkas 预检）与 packed 编码器（只读复制到本车道 `gen/`）。
- `lp-semantic-bridge-full-w1/gen/{emit_term.py,famforms.py,emit_lit.py}`：语义列/实例/
  字面行顺序（只读复制；本车道只按原逻辑读取，不改原文件）。

### 1.2 新增 1：`LpPackedAlign.lean`（通用对齐桥，334 行）

核心是两件事（均**与终端无关**、只依赖 landed + semantic-lane 的定义）：

1. `alignOk cols rows idxs sp : Bool` —— **一次内核 `decide`** 的数据检查：
   - `sp.cols.length = cols.length`、`idxs.length = rows.length`、逐行 `idxs`/`rows` 等长；
   - **term 方向**：每个字面行项的列号 `i` 在界、`cols.getD i = 该项变量`、
     `spLookup (sp.cols.getD i) j = 该项系数`；
   - **stored 方向**：每个 packed 列元素 `(j,a)` 满足 `j < rows.length` 且
     `termCoefAt rows[j] idxs[j] i = a`（`termCoefAt` 按列号聚合行内系数，重复项累加）。
2. `spRowSum_eq_sparseSumX` —— **对齐主定理**：由 `alignOk` 的逐项/逐存数据前提推出
   `spRowSum sp j (fun i => P (cols.getD i)) = sparseSumX P rows[j]`。
   证明链：`spLookup = termCoefAt`（find? 命中/未命中两向 + 非零必有见证项）→
   `rowSumIdx_eq_grouped`（按列聚合 = 逐项和）→ `hvar` 换回语义变量。

`alignOk` 的 `match sp with ⟨colsSp,…⟩` 让 packed 核只**解码一次**（避免 417 次重复 decode）。

### 1.3 新增 2：逐终端模块（数据叶 + 证明叶）

每终端两个文件（生成器 `gen/gen_terminal.py`，确定性；同一输入重复生成字节相同）：

- `LpPacked<TAG>Data.lean`：`g` / `cols` / `insts` / `mults`（与稠密终端同一数据路径）、
  `Wc/Wr/Wm`、单 `Nat` `packed`（hex）、`sp := decodePacked`、`rowsLit`（`litRowP{p}` 顺序的
  字面行）、`rowIdx`（逐项 packed 列号）、`rhsLit`。
- `LpPacked<TAG>.lean`（证明叶，85 行，oleans ≈ 61 KB）：
  - `sp_check : farkasCheckSp sp = true`（`decide`，O(nnz)）；
  - `packed_check : farkasCheckPacked Wc Wr Wm packed = true`（与 `sp_check` 定义同一）；
  - `dense_check : farkasCheckCol (spToDense sp) = true`（landed scatter 桥，无稠密 decide）；
  - `rows_eq : rowsLit = T.rowsOf litRowP{p}`（**字面行即语义行**，`decide`）；
  - `rhs_eq`；`align : alignOk cols rowsLit rowIdx sp = true`（`decide`，O(nnz)）；
  - `rhs_align : rhsOk rhsLit sp = true`（`decide`）；
  - `_align j P`：逐行对齐推论（对齐主定理 + `alignOk` 抽取引理）；
  - `_sound`：**与稠密终端同陈述**的终端矛盾（§2）。
- 生成器自检（Python，精确整数）：`.dat` 预检（Farkas 列和逐列 0、rhs 和 <0、residual =
  +v·ln）、列序/乘子/rhs 与 `emit_term.py` 语义路径逐项一致、字面行项数 ≥ nnz。

---

## §2 与稠密口径等价的依据

### 2.1 陈述逐字相同

稠密 lane（`lp-semantic-bridge-full-w1`）生成的 `LpTermP7.lean`：

```lean
theorem P7_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < P7.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ P7insts, semOfX P7g (fun v => w (P7.colOf v)) e.1 e.2) :
    False
```

本车道 `LpPackedP7.lean`：

```lean
theorem P7_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < P7.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ P7insts, semOfX P7g (fun v => w (P7.colOf v)) e.1 e.2) :
    False
```

MED / H7 同（`MED.ncols`/`MED.colOf`/`MEDinsts`/`MEDg`、`H7*`），签名逐字一致（`:=` vs `:= by`
之外零差异）。`T`（`TermX`）的 `g/p/cols/insts/mults` 数据与稠密 lane 同源（`emit_term.py`
的 `columns`/`insts`/`mults` 路径），Python 侧逐项相等已核（`out/*.meta.json` + `analyze.py`）。

### 2.2 证明链（每步的内核证据）

1. **字面行 = 语义行**：`rows_eq : rowsLit = T.rowsOf litRowP{p}`（kernel `decide`）；
   配合既有 `litRowP{p}_spec : litRowP{p} f g i = rowOfDatX g p f i`，
   得 `rowsLit` 行 = `rowOfDatX` 行（语义发射行）。
2. **rhs 一致**：`rhs_eq` + `rhs_align : sp.rhs = rhsLit`。
3. **packed 矩阵 ↔ 字面行**：`align : alignOk cols rowsLit rowIdx sp = true`（kernel `decide`，
   O(nnz)），给出 term/stored 两向逐项相等；主定理
   `spRowSum sp j (fun i => P (cols.getD i)) = sparseSumX P (rowsLit.getD j [])`。
4. **语义可行 ⇒ 稀疏行满足**：`rowValidOfDatX`（`.dat` 取整合法引理，标准三）给
   `rowSatX P (rowOfDatX …)`；`lsum_eq_sparseSumX` 转成 `sparseSumX P … ≤ rhs`；
   经 1/3 得 `spRowSum sp j … ≤ sp.rhs_j`。
5. **矛盾**：landed `farkasCheckSp_sound sp sp_check _ hsat`（标准三）。
   注意此处**不需要** `T.coreOf lit`（稠密核根本未被构造），也不需要 `T.mults`
   与 packed 乘子对齐——`farkasCheckSp_sound` 的陈述只涉及 `sp.cols`/`sp.rhs`，
   乘子只在检查器内部出现。

### 2.3 与 landed packed 资产的关系

`LpPackedSample00`/`LpPackedGi342`（landed）的 `decode_eq` 探针验证的是
"packed Nat 解码 = 独立发射的列主序字面核"；本车道把这条等式**升级成对语义行的对齐**
（`rows_eq` + `alignOk`），因为终端层需要的是"packed 矩阵 = 语义发射行"，而不只是
"packed = 某个字面核"。`alignOk` 的 term/stored 双向检查在 695×427 同形数据上
（本车道 S58/P7/MED/H7 及既有 Med694 规模）全部通过，并有负控（§Evidence）。

---

## §3 逐终端实测（rc / wall / RSS / olean）

工具链 4.32.2，单进程 `lean -j 1 --threads=1`，`/usr/bin/time -l` 计峰值 RSS；
oleans 为 `-o out/<Mod>.olean` 的字节数。**数据叶 = `LpPacked<TAG>Data`，证明叶 = `LpPacked<TAG>`。**

| 终端 | rc | 生成 wall | 数据叶 wall / RSS / olean | 证明叶 wall / RSS / olean | packed-only `decide` wall / RSS |
|---|---|---|---|---|---|
| **P7** | 0 / 0 | **0.45 s** | 105.56 s / 6.26 GB / 11,527,656 B | **64.00 s / 12.69 GB / 61,184 B** | **7.94 s / 6.04 GB**（直证 `farkasCheckPacked` 8.10 s / 6.05 GB，`[propext]`） |
| **MED** | 0 / 0 | 2.55 s | 113.91 s / 6.28 GB / 12,213,760 B | **72.15 s / 13.64 GB / 61,224 B** | **8.06 s / 6.06 GB** |
| **H7** | 0 / 0 | 26.24 s\* | 104.00 s / 6.24 GB / 11,388,736 B | **60.46 s / 12.24 GB / 61,184 B** | **7.78 s / 6.02 GB** |
| S58（pilot） | 0 / 0 | 2.42 s | 7.39 s / 5.73 GB / 2,285,656 B | 8.06 s / 5.97 GB / 61,200 B | （模块内） |

\* H7 生成 26.2 s 主要是读 `hard_7.dat`（120 MB marshal）与全图终端枚举，非 packed 编码。

**规模数据**：P7 691 行 × 417 列（.dat），nnz 1421（含 lnsum 行），packed 宽度
coef=71 / rhs=75 / mult=47 bit，214,633 bit（hex 53,647 位）；MED 736×451、nnz 1526、
31/35/19 bit、118,714 bit；H7 657×415、nnz 1434、41/45/26 bit、135,057 bit。

**目标线对照（如实）**：

| 目标线 | 结果 | 判定 |
|---|---|---|
| packed 生成 <2 s | P7 0.45 s；MED 2.55 s；H7 26.24 s（含 120 MB 读盘） | P7 ✓；MED 接近；H7 ✗（读盘主导） |
| `decide` <10 s | **packed 检查 7.78–8.06 s / 6.0–6.1 GB** | ✓（三个终端全达标） |
| 对齐 `decide`（附加层） | 57.7 s / 12.7 GB（P7 单测） | ✗ 目标线外（见 §4） |
| RSS <8 GB | packed-only 6.0–6.1 GB ✓；证明叶（含对齐）12.2–13.6 GB ✗ | 部分；仍 <24 GB 全局护栏 |
| olean <1 MB | 证明叶 61 KB ✓；数据叶 11.4–12.2 MB ✗ | 部分（见 §4） |

---

## §4 边界与下一步（资源层，不是数学 NO-GO）

**已达成**：P7/MED/H7 的终端矛盾在 packed 路径上内核闭合、标准三、零 sorryAx；
packed 检查本身 7.8–8.1 s / 6.0 GB，达到目标线；证明叶 olean 61 KB。

**未达标的两项及原因（实测，非外推）**：

1. **行对齐 `decide` ≈ 50–60 s / 峰值 12–14 GB**。`alignOk` 的两个方向各含一次
   `O(nnz × 平均行/列下标)` 的随机访问（term 方向 `cols.getD`、stored 方向 `rows.getD`）；
   内核每次 `Nat` 下标递减都新建 bignum，实测 ~45 s/方向（P7 term/stored 分量各 44 s）。
   这不是解码重复（`match sp` 已把解码钉成一次；`decode_eq` 规模实测 8.8 s/1.7 GB）。
   **可选优化（未在本 pilot 实施，按收益排序）**：
   (a) 单趟递归版 term/stored 检查（`zip` 遍历，去掉 `List.range`+`getD` 的二次代价）；
   (b) stored 方向改"计数+单射"判据（每列 `len(support) = #该列 term`，去掉随机访问）；
   (c) 按行/按列切块成多个 `decide` 片段（Bool 引理拼装），把峰值压到单片段；
   (d) `rowIdx`/`rowsLit` 分块成 `List (List ...)` 的 64 块，`getD` 先块后项。
2. **数据叶 olean 11.4–12.2 MB**。其中语义终端数据（`cols`/`insts`/`rowsLit`/`rhs`）
   是主体——这是**稠密 lane 每终端同样要付的成本**（其 460–484 行终端 olean 3.0–3.2 MB，
   P7 若走稠密外推 ~4.5 MB；本 pilot 多付的是 `rowsLit`（1421 项字面行）以换取 O(nnz) 对齐）。
   packed 证书本体（单 `Nat`，hex 29.7–53.6k 位）与证明叶合计 <100 KB。若需把"certificate"
   与"semantic terminal data"拆开计账，可把 `LpPacked<TAG>Data` 再拆成
   `LpPacked<TAG>Core`（packed Nat + 解码，<100 KB）与语义数据叶。

**明确不做的**：不把 `decide` 换成 `native_decide`；不引入新公理；不为了让对齐变快而改
语义行的表示/陈述（`rows_eq` 必须钉住 `litRowP{p}` 行本身）；不接线、不减 SORRIED。

---

## §5 合规清单

- 零新增 `axiom`/`sorry`/`admit`/`native_decide`（`#print axioms` 全链见 Evidence）。
- 未改任何既有陈述/定义：`LpSparseCheck`/`LpPackedCheck`/`LpTermX`/`LpSemKitX`/`LpSemFamX`/
  `LpCoreX`/`LpLitP*` 零触碰；新增文件只 import。
- 主仓 tracked 零改动（`git status --porcelain` 空；patch 只新增 7 个未跟踪文件，未 apply）。
- 未接线 `nliLpIneqs`/hLP、SORRIED 不减；未动 certtm/`bb_arb`。
- 零 `lake build`、零 `auto_gate.sh`、零地图仪器；唯一 lean 调用为单文件岛编，本车道 ≤1 lean，
  编译前 `orch_guard.sh` 等待通过；未 `exec` 起 lean；池复制式、快照 0 symlink。

---

## §6 依赖与落库建议

- **前置依赖**：本 patch 的 7 个文件 import `LpPackedAlign → LpPackedCheck/LpSparseCheck/
  LpSemKitX/LpTermX`，以及 `LpLitP3/LpLitP7/LpLitP4`。其中 `LpPackedCheck`/`LpSparseCheck`
  已 landed；`LpTermX`/`LpSemKitX`/`LpSemFamX`/`LpCoreX`/`LpLitP3/P4/P7` 属于
  `lp-semantic-bridge-full-w1` 的待 apply patch（16 文件）。**建议同批落库**（先语义 lane，
  后本 lane；或合并成一个 patch 批次）。
- 落库后建议的验收命令（编排者亲跑，非车道转述）：
  - `#print axioms Kepler.Text.LP.G5.P7_sound` / `MED_sound` / `H7_sound`
    = 标准三；
  - `#print axioms …P7sp_check` = `[propext]`；
  - 由 `Kepler.Final`/`nliLpIneqs` 侧接线不在本 lane 范围（未动）。
- patch 文件清单（7 个，`a/lean/... b/lean/...`，`git apply --check` PASS）：
  `LpPackedAlign.lean`、`LpPackedP7Data.lean`、`LpPackedP7.lean`、
  `LpPackedMEDData.lean`、`LpPackedMED.lean`、`LpPackedH7Data.lean`、`LpPackedH7.lean`。
  S58 pilot（`LpPackedS58Data`/`LpPackedS58`）只在快照，不入 patch（与 landed 稠密 S58 重复）。

---

## §7 UNRESOLVED

- **U1（对齐 `decide` 成本）**：50–60 s / 12–14 GB，超"<10 s / <8 GB"目标线；已实测定位为
  两向随机访问的内核 `getD` 成本，优化方案见 §4（未实施，属工程优化，不影响正确性判词）。
- **U2（数据叶 olean）**：11.4–12.2 MB，主体是语义终端数据（与稠密 lane 同类成本）；
  "olean <1 MB"仅对 packed 证书本体 + 证明叶成立（合计 <100 KB）。
- **U3（H7 生成 26 s）**：`hard_7.dat` 120 MB marshal 读取主导；非 packed 编码成本。
- **U4（p≥4 常数等价 U1-of-semantic-lane）**：沿用语义 lane 的 U1（16 vs 55 位常数
  经验闭合、未写成 Lean 引理）；本 lane 不改变该状态。
- **U5（量产铺开）**：本 pilot 只证 3 个终端（+S58），未铺全库；铺开需先做 §4 的
  (a)–(d) 优化之一，否则每终端 12–14 GB 峰值会限制并发（全局 24 GB 护栏下同时最多 1–2 个）。
- **U6（`T.mults` 与 packed 乘子未对齐）**：`_sound` 不依赖乘子对齐（`farkasCheckSp_sound`
  的陈述只涉及 `cols`/`rhs`）；若未来要把"archived mults = packed mults"也钉进内核，
  需补一条 `multsFlat sp.mults = T.mults` 的 `decide`（未做，非必需）。

---

## §8 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`、`SHA256SUMS`、`measurements.tsv`、`patch.diff`。
- `src/`：`LpPackedAlign.lean` + `LpPacked{P7,MED,H7,S58}{Data,}.lean`（S58 为 pilot）。
- `gen/`：`gen_terminal.py`（终端模块生成器，自检+确定性）、`analyze.py`（.dat/语义路径
  交叉核对）、`env.sh`/`compile_one.sh`/`final_chain.sh`，以及只读复制的
  `direct_import.py`/`pack_emit.py`/`emit_term.py`/`famforms.py`/`emit_lit.py`。
- `probes/`：`ProbeAPI`、`ProbeDecEq`、`ProbeP7{Check,RowsEq,Rows,Align,Rhs,Term,Stored}`、
  `Probe{MED,H7}Check`、`ProbeS58Neg`（4 条负控）。
- `logs/`：逐模块 `.out`（含 `#print axioms` 原文）/`.err`（`/usr/bin/time -l`）。
- `out/`：全部 oleans + `*.meta.json`。
