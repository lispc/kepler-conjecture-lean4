# DELIVERY — `lp-align-share-w1`

**LP family/precision 共享 align：226 族 × 5 精度 = 1,130 个共享行模板 + 单趟 row-major 检查器；
P7 A/B 旧 align 66.99 s → 新 23.47 s（净 61.7 → 18.2 s，3.4×），`_sound` 同陈述探针 24.20 s、标准三、零 sorryAx。**

- 日期：2026-12-02。主仓 tracked **零改动**（纯新增 patch 14 文件 4,652 行，未 apply）。
- 工作目录 `/tmp/lp-align-share-w1/`；快照 `~/c17_backup/lane_snapshots/lp-align-share-w1/`（0 symlink，27 MB）。
- 工具链：Lean **4.32.2**（主仓 `.lake` 只读；语义/数据叶/packed 车道 `out/` 的 olean `cp -p` 进本车道 `ref/`；0 符号链接）。
  单文件岛编 `nice -n 19 lake env lean -j 1 --threads=1`；本车道 ≤1 lean；编译前 `~/c17_backup/orch_guard.sh` 的 `guard_wait`；
  零 `lake build`、零 `auto_gate.sh`、零地图仪器、零 `exec` 起 lean。
- 合规：**零新增 `axiom`/`sorry`/`admit`/`native_decide`**；未改任何既有陈述/FQN/定义；未接线 `nliLpIneqs`/hLP；
  SORRIED 不减；未动 certtm/`bb_arb`。
- **未新建 `lean/LpPackedP7.lean`**：按编排者 2026-12-02 转达，P7 落库叶使用 `lp-generic-sound-w1` 的同 FQN 版本；
  本车道只交 A/B 探针（`probes/`）与共享 kit，不产生竞争 leaf。

---

## §0 判词（分项如实）

| 目标 | 目标值 | 实测 | 判定 |
|---|---|---:|---|
| P7 align（旧 → 新） | ≤15 s | **66.99 → 23.47 s wall（净 61.7 → 18.2 s）** | **未达 ≤15 s**（超 ~3 s；3.4× 改善） |
| 证明叶整体 | ≤30 s | **24.20 s**（`P7_sound_share2` 新陈述同 P7_sound，含 align+长度+装配；import 5.25 s 在内） | **PASS** |
| 标准三、零 sorryAx | `[propext, Classical.choice, Quot.sound]` | `P7_sound_share2` = 标准三；kit 全链标准三；模板 `litRowP{p}_eq` = `[propext, Quot.sound]` | **PASS** |
| 226×5 = 1,130 共享行 | 1,130 行模板 + 结构共享定理 | **1,130 行**（`famRowsF/FamX{p}` 5 精度）+ 5 条 `litRowP{p}_eq` | **PASS** |
| 全库语义层 | ≤200 CPU·h | **≈216 CPU·h**（42,889 × 18.2 s，仅 align）；按图共享（19,715）后投影 **≈119–143 CPU·h** | **未达（仅 align 口径）**；按图共享后可达 |
| 终端只引用实例/packed rowIdx/mults | — | 新检查器只需 `insts`、`rowIdx`、`mults`、`cols`（+ 分块视图）；**不再需要 packed 证书本体**（`farkasCheckSp` 路线可整体旁路） | PASS（设计） |

**结论**：共享行模板（1,130）+ 单趟无 `getD` 随机访问的 row-major 检查器已成立、全链标准三；
P7 证明叶整体 24.2 s 达标，但 align 本体 18.2 s 未到 15 s。卡点已定位：**核内逐项强制 `litRowP7` 行变量
（图函数 `dr/dk/el/faceOf`，691 行 × ~2–6 项）≈12 s**，不是列表遍历（分块后 lookup/acc 各 ~1–3 s）。见 §6。

---

## §1 共享行模板（1,130 = 226 × 5）

新增 `LpAlignSlot.lean`（224 行，槽语法）+ 每精度两件（`LpAlignFamP{p}A/B`，共 10 文件）：

- `DForm`（`dr | dk k | next/prev/opp`）、`NForm`（`el | face k | raw | fst/snd`）、`VK`（20 种变量）、
  `VSlot(F)`、`BRow(F/X)`（`one | mapDarts nodeDarts/pk | mapNodes`）、`termsOfF/X`。
  该语法覆盖 `LpLitP3..P7` 全部 **57 种不同变量表达式**（含 `(dr g i).1`、`nextDart (oppDart (dk g 3 i))` 等复合形）。
- `famRowsF{p} : Fam → List BRowF`（79 族）、`famRowsX{p} : FamX → List BRowX`（226 族）、`famRhs*{p}`，
  共 **1,130 行**模板数据（生成器 `gen/parse_lit.py` + `gen/emit_tmpl.py`，从 `LpLitP{p}` 源解析生成）。
- **结构共享定理** `litRowP{p}_eq`：`LpLitP{p}` = 模板行求值，逐族 `rfl`（动态块 `nodeDarts/pk/elements`
  经 `mapModels` 语法逐字镜像，故 `rfl` 成立）。公理面 `[propext, Quot.sound]`（比标准三更窄）。

| 件 | 行 | olean B | 编译 wall / RSS |
|---|---:|---:|---:|
| `LpAlignSlot` | 224 | 1,453,872 | 6.04 s / 5.67 GB |
| `LpAlignFamP3A` / `P3B` | 491 / 172 | 3,734,432 / 228,088 | 7.25 / 6.27 s |
| `P4A` / `P4B` | 491 / 172 | 3,808,280 / 228,088 | 7.36 / 6.44 s |
| `P5A` / `P5B` | 491 / 172 | 3,824,480 / 228,088 | 6.76 / 6.37 s |
| `P6A` / `P6B` | 491 / 172 | 3,835,496 / 228,088 | 6.85 / 6.36 s |
| `P7A` / `P7B` | 491 / 172 | 3,836,096 / 228,088 | 6.38 / 6.16 s |

共享 kit 一次付 **≈21.6 MB olean**（slot + 5×(A+B)），42,889 终端摊 **504 B/终端**。
`*A` 491 行超 §7 的 ~450 行止损线：纯生成机械数据（同一先例 `LpTermPackFam` 642 行），非手写结构卡点。

---

## §2 共享检查器（单趟、无 `getD` 随机访问）

### 2.1 `LpRowMaj.lean`（449 行）：flat 单趟检查器 + 共享 Farkas 桥

- `RMData`（row/idx/mult/rhs）；`addAt/addRow/colAcc` 列累加器（一趟）；
- `alignRM cols ds`：逐行列身份（`cols[idx k] = var k`）+ 列和全零 + `Σ mult·rhs < 0`，一次 `decide`；
- `alignCore_sound` / `alignRM_sound`：`rowSumIdx_eq_grouped`（既有）→ 重组
  `Σ_j mult_j·rowSumIdx_j = Σ_i colSum_i·w_i` → 0 ≤ rhsSum < 0 矛盾。全链标准三。

### 2.2 `LpRowMaj2.lean`（366 行）：分块（chunked）检查器

核内 **每个 list-cons 步 ~70–100 μs**（本车道与 generic-sound 车道独立测到同一量级），
flat 417 列随机访问 = O(nnz×417) ≈ 13 s（读）+29 s（累加器）。分块版把列表与累加器都存成
**宽 20 的分块列表**（终端数据叶给 21×20 字面块，末块 pad 3 个 dummy）：

- `chunkAt`/`chunkAddAt`（固定宽 20，无逐块 `List.length`）；`rowChunkAcc` 逐行**一趟**同时做
  列身份与列累加；`alignFold2`/`alignRM2` 单 `decide`；
- `chunkAt_flatten`、`flatten_chunkAddAt/Row/ColAcc`、`zeroChunks` 桥：分块累加器的 flatten
  = flat `colAcc`，故 `alignRM2_sound` 直接复用 `alignCore_sound`。全链标准三。

### 2.3 `LpTermRM.lean`（298 行）：终端装配 + 语义桥

- `sparseSumX_cons`、`rowSumIdx_eq_sparseSumX`：`sparseSumX P row` = `rowSumIdx row idx (w ∘ cols.getD)`；
- `rmDataT`/`rmDataGo`（三元并行列表 → `List RMData`）+ 长度/getD 精确引理；
- `TermX.soundRM`（flat）与 `TermX.soundRM2`（chunked）：**结论与 `TermX.sound` 逐字相同**
  （非负变量 + 每个族实例真陈述 ⇒ False），前提换为「共享模板行 = `.dat` 发射行」（`hlit`）+
  row-major 检查通过 + 长度侧条件。**不需要 packed 证书**（不构造 `coreOf`，不用 `farkasCheckSp`）。

```
theorem TermX.soundRM2 (T : TermX) (p : Nat) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ f g i, lit f g i = rowOfDatX g p f i) (idxs : List (List Nat))
    (hlenIdx : idxs.length = T.insts.length) (hlenMults : T.mults.length = T.insts.length)
    (colsChunks : List (List LpVarX)) (hnle : T.cols.length ≤ colsChunks.flatten.length)
    (h20 : ∀ c ∈ colsChunks, c.length = 20)
    (hcols : T.cols = colsChunks.flatten.take T.cols.length)
    (hcheck : alignRM2 T.cols.length colsChunks (rmDataT T lit idxs) = true)
    (w : Nat → ℚ) (hpre : ...) : False
```

---

## §3 P7 A/B（同机、同工具链、单 lean）

`probes/`（**只探针，不是竞争 leaf**）：

| # | 定理 | wall | 净 wall（−5.25 s import） | RSS |
|---|---|---:|---:|---:|
| 旧 | `P7alignOld`（data-leaf 版 `alignOkF` + `P7rowAt`） | **66.99 s** | 61.7 s | 13.28 GB |
| A1 | `P7alignShare`（`LpRowMaj.alignRM` flat 单趟） | 52.75 s | 47.5 s | 10.47 GB |
| A2 | `P7alignShare2`（`alignRM2` 分块） | **23.47 s** | **18.2 s** | 7.06 GB |
| B | `P7_sound_share2`（`TermX.soundRM2`，同 `P7_sound` 陈述） | **24.20 s** | 19.0 s | 7.07 GB |

- A/B：wall **2.85×**、净 **3.4×**、峰值 RSS **1.88×** 下降。
- `P7_sound_share2` 公理面：`[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。
- 对照：generic-sound 车道同日独立测得旧 align **68.9 s**、薄叶 86–89 s；本车道旧 align 66.99 s 与其一致。
- 证明叶三件对照（旧叶 = align 66.99 + rhs_align ~5.8 + sp_check ~4.0 + import 5.0 ≈ 82 s）：
  新路线 align 23.47 + 长度/装配 0.7 + import 5.0 ≈ **24.2 s**，且**不需要 sp_check / rhs_align**（省 ~10 s）。

### 3.1 分段 profile（P7，全部实测，见 `logs/`）

| 段 | 净 wall | 探针 |
|---|---:|---|
| import 基线 | 5.25 s | `A0_base` |
| 691 行仅强制 spine（`length`） | 6.0 s | `P7S_rows`（11.27−5.3） |
| **逐项强制行变量（图函数）** | **≈12 s**（由 var/acc 段反推） | `P7D_var`/`P7E_var` 减 rows |
| flat 列读 `cols.getD`（1421 项 × 平均 200 cons） | +13.3 s | `P7S_cmp`（24.57−6−5.3） |
| flat 累加器 `addAt`（1421 更新 × ~200 cons） | +28.5 s | `P7S_acc`（39.79−6−5.3） |
| 旧 align（`getD` 随机访问 + stored 方向） | 61.7 s | `P7G_old` |
| 分块列读（固定宽 20，无 `List.length`） | ≈1–3 s | `P7E_var`（20.96−5.3−rows） |
| 分块累加器 | ≈1–3 s | `P7E_acc`（18.50−5.3−rows） |
| base-2^1024 编码列和探针（未走证明） | ≈3 s | `P7S_enc`（14.10−5.3−rows） |

**根因**：不是索引/解码，而是**核内 cons 步成本 ~70–100 μs**（两端车道独立复现）；
分块把 O(ncols) 随机访问压掉后，剩余主项是行变量的图函数求值（`dr g i` 每次重建 `darts = faces.map listPairs |> flatten`）。

---

## §4 全库 42,889 投影

| 项 | 当前实测口径 | 42,889 终端 |
|---|---|---:|
| align（分块单趟） | 18.2 s / 终端 | **≈216 CPU·h**（仅 align；超 200） |
| align + 装配/长度 | ≈19 s / 终端 | ≈226 CPU·h |
| 若按图（19,715）共享行求值（终端/图 = 2.18） | ≈10–12 s / 终端（投影） | **≈119–143 CPU·h ✓** |
| 共享模板 kit 一次性 | 21.6 MB olean | 504 B/终端摊 |
| 新检查器 kit 一次性 | 2.1 MB olean（RowMaj+RowMaj2+TermRM） | 49 B/终端摊 |
| 每终端新数据（分块列，当前**字面**） | 1.56 MB olean | **67 GB（FAIL）** |
| 每终端新数据（分块列**打包**成 21 个 `Nat`，未实现解码桥） | ≈21 KB（估） | ≈0.9 GB（估） |
| 既有 packed cols（不分块） | 45.9 KB olean（P7 Data 45,888 B） | 2.0 GB |

**是否还需按 graph 共享？** 两条独立理由都指向「需要」：
1. **CPU**：18.2 s/终端 → 216 CPU·h 超 200；行求值 ~12 s 是主项，同图终端（2.18 个/图）共享
   行/数据后投影 119–143 CPU·h 达标；
2. **字节**：分块列若走字面数据，67 GB 不可量产；必须打包（21 Nat/终端），或改为按图共享
   「已求值行/数据表」（19,715 图）。

---

## §5 与既有车道的接口 / 落库路线

1. **共享 kit**（本 patch 14 文件）先落：`LpAlignSlot` → `LpAlignFamP{p}A/B`（5 精度）→ `LpRowMaj` →
   `LpRowMaj2` → `LpTermRM`。依赖（不随本 patch 提供，与 `lp-data-leaf-pack-w1` 相同）：
   `LpLitP{p}`/`LpSemFamX`/`LpSemKitX`/`LpCoreX`/`LpTermX`（`lp-semantic-bridge-full-w1` 待落）、
   `LpPackedAlign`（`lp-packed-bridge-p7-w1` 待落）、landed `LpSparseCheck`/`LpPackedCheck`/`LpSemKit`。
2. **P7 叶**：按编排者指示，落库叶使用 `lp-generic-sound-w1` 的 `lean/LpPackedP7.lean`（同 FQN/陈述）。
   接线方式（**未做，属编排者**）：把该叶的 `P7align` 换成
   `P7alignShare2`（`alignRM2` 单 `decide`），`P7_sound` 改调 `TermX.soundRM2`；
   `P7sp_check`/`P7packed_check`/`P7rhs_align` 可保留（FQN 不变），但新路线**不再依赖**它们，
   从叶里删掉可再省 ~8–10 s。
3. **数据叶**：需给终端加 21×20 的分块列（生成器 `gen/cols_chunks.py` 可产出；P7 探针数据在
   `probes/P7ColsChunks.lean`）。量产前必须改为**打包**（每块一个 `Nat` + 共享 `decodeCols`），
   否则 olean 1.56 MB/终端不可行。

---

## §6 UNRESOLVED（当前表示/当前预算内）

1. **U1（align 18.2 s > 15 s）**：主项 = 行变量的图函数求值（~12 s）。路径（未实施）：
   ① **datum-cache 模板**：`mkDatum g i = {dr, dk3..6, el, face3..6, …}`（每 index 一次图函数），
   模板槽改为 `d.field` 投影（O(1)）；同图 2.18 终端共享后投影行求值 ≈2–4 s → align ≈8–11 s。
   需重证 `litRowP{p}_eq`（datum 字段定义下 `rfl` 应仍成立），属下一车道。
2. **U2（分块列字节）**：字面分块 1.56 MB olean/终端 → 67 GB。必须打包（21 Nat/终端 + 共享解码）；
   `chunkAt` 对打包块的定义/正确性引理（decode→getD 桥）未实现。
3. **U3（全库 CPU）**：仅 align 18.2 s → 216 CPU·h，超 200；按图共享（19,715）后投影 119–143。
   同 U1 的 datum-cache 是同一件工程。
4. **U4（p=3..6 未跑终端 A/B）**：5 精度模板均已编译、`litRowP{p}_eq` 标准三；只对 p=7 做了
   `decide` 终端的 A/B（p=3..6 的终端数据/`decide` 规模不同，未测）。
5. **U5（与 generic-sound 叶的合并）**：本车道不产出 P7 leaf（按指示）；`soundRM2` 与
   `LpTermSound.TermX.soundSp` 的替换/保留由编排者决定。
6. **U6（`sp` 路线旁路）**：新路线不需要 `farkasCheckSp`/packed 证书；是否在量产中彻底去掉证书
   （只剩 insts/rowIdx/mults）是数据格式决策，本车道未改任何既有证书数据。

---

## §7 合规 / 快照

- 零新增禁令 token：`rg 'sorry|admit|^axiom|native_decide' src/*.lean` 仅命中 doc 注释（"no `axiom` …"）。
- 主仓 `git status --porcelain` 空；patch `git apply --check` PASS（14 new files, 4,652 insertions，
  `a/lean/... b/lean/...` 双侧，未 apply）。
- 车道 `find -type l | wc -l` = **0**；快照 `~/c17_backup/lane_snapshots/lp-align-share-w1/`：
  `src/ gen/ probes/ logs/ out/ patch.diff DELIVERY.md Evidence.md measurements.tsv SHA256SUMS`
  （SHA 覆盖全部常规文件）。
- 测量条件：单 lean（guard 取槽）；P7 旧 align 66.99 s 与 generic-sound 车道 68.9 s 同日互证；
  其余件均单进程。
