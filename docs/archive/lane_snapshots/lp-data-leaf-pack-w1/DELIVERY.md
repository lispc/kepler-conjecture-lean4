# DELIVERY — `lp-data-leaf-pack-w1`

**P7 数据叶方案 C：11.53 MB olean → 语义数据叶 45,888 B（Core+Data 86,952 B），源 66,243 B ≤70 KB，
`_sound` 标准三、零 sorryAx，align 74–90 s / 13.3 GB。**

- 日期：2026-12-02。开工 HEAD `9c426a848`；主仓 tracked **零改动**（纯新增 patch，未 apply）。
- 工作目录 `/tmp/lp-data-leaf-pack-w1/`；快照 `~/c17_backup/lane_snapshots/lp-data-leaf-pack-w1/`（0 symlink）。
- 工具链：Lean **4.32.2**（主仓 `.lake` 只读 + 两条既有车道 `out/` 的 olean 复制进本车道 `ref/`，`cp -p`；
  无 symlink）。单文件岛编 `nice -n 19 lake env lean -j 1 --threads=1`，本车道 **≤1 lean**；
  编译前 source `~/c17_backup/orch_guard.sh` 的 `guard_wait`；零 `lake build`、零 `auto_gate.sh`、
  零地图仪器、零 `exec` 起 lean。
- 合规：**零新增 `axiom`/`sorry`/`admit`/`native_decide`**；`P7_align`/`P7_sound` 陈述与旧证明叶
  **逐字节相同**（§3）；未接线、SORRIED 不减、未动 certtm/`bb_arb`。

---

## §0 判词

**方案 C PASS（数据叶 olean / 源 / 编译 / U1 / `_sound` 五条目标全中；recon 的 45–51 KB 估计命中）。**
方案 B 回退**未启用**。

| 指标 | 目标 | 旧（`lp-packed-bridge-p7-w1` 实测） | **新（本车道实测）** | 判定 |
|---|---|---:|---:|---|
| 语义数据叶 olean（Core+Data） | ≤524,288 B | 11,527,656 B（同一件含 g） | **86,952 B**（Core 41,064 + Data 45,888） | **✓ 132.6×** |
| 数据叶 olean（含 P7 的 per-graph 模块） | ≤524,288 B | — | **192,784 B**（+Graph 105,832） | ✓ 59.8× |
| 语义数据叶源码（Core+Data+Graph） | ≤70 KB | 195,453 B | **66,243 B**（54,617+10,742+884） | **✓** |
| Core 编译 | <10 s / <8 GB | — | **2.32 s / 1.46 GB** | ✓ |
| Data 编译 | <10 s / <8 GB | 105.56 s / 6.26 GB | **5.17 s / 5.50 GB**（import 主导） | ✓ |
| Graph 编译（按图，一次） | <10 s / <8 GB | — | **5.10 s / 5.49 GB**（import 主导） | ✓ |
| U1 证明叶（含 align） | ≤100 s / ≤14 GB | 64.49 s / 12.69 GB（align 单件 57.41 s / 12.67 GB） | **73.96 / 89.79 s，13.30 / 13.31 GB**（两轮） | **✓** |
| `#print axioms P7_sound` | 标准三、零 sorryAx | `[propext, Classical.choice, Quot.sound]` | **`[propext, Classical.choice, Quot.sound]`** | ✓ |

旧新总计（数据+证明）：11,588,840 B → 86,952+79,088 = **166,040 B**（69.8×；P7 的 graph 模块另计 105,832）。

**四条关键实测结论**（probe 见 §5）：
1. **内核归约无共享**：对「计算出来的 691 行列表」`getD 690` 单次 ≈ **6.9 s**（`P_z2`），
   `alignOk` 直接吃派生 rows 是 O(n²)（外推 ~2.7 h，未发起）。
2. **`List.idxOf` 在 `LpVarX` 上 ≈ 70 ms/次**（417 次比较，每次重算 `dr g k`）；在 align 里现推
   rowIdx 不可行：`alignOkF` + 派生 `idxAt`（idxOf）实测 **248.65 s / 23.41 GB（FAIL）**。
3. **`P7g` 字面 ≈ 101 KB olean**（recon 估 3 KB，低 30×）：必须按图共享（19,715 图）。
   拆出 per-graph 模块后 Data 叶 **45,888 B**，与 recon 的 45,116 B 估计相差 1.7%。
4. **列值物化**（packed 里存字面 dart 对/节点值，而不是 `dr g k` 调用）让 `idxOf`/`BEq` 不再重算图函数；
   这是 align 从 248 s 回到 ~55 s 的一半原因，另一半是 `alignOkF` 单行计算 + packed rowIdx。

---

## §1 件与 patch

patch `patch.diff`（`git apply --check` PASS，6 个**新文件**、1,105 行；`a/lean/... b/lean/...` 双侧）：

| 文件 | 行 | 源 B | olean B | 作用 |
|---|---:|---:|---:|---|
| `lean/LpTermPackFam.lean` | 642 | 13,882 | 1,031,472 | **共享一次**：`FamX` 226 值 code 双射（79 `Fam` + `main` + 146 `.dat` 族；452 行生成 + 190 行证明） |
| `lean/LpTermPack.lean` | 203 | 7,708 | 294,896 | **共享一次**：`decodeCols`（kind + 字面 dart 对/节点值）、`decodeInsts`、`decodeMults`、`decodeRowIdx`、`getD_map_elim`、`LpPackedAlign.alignOkF` + `alignOk_eq_alignOkF` |
| `lean/LpPackedP7Graph.lean` | 39 | 884 | 105,832 | **按图共享**（19,715 图）：`P7g` 超图字面 |
| `lean/LpPackedP7Core.lean` | 30 | 54,617 | 41,064 | 证书本体：`P7Wc/Wr/Wm` + `P7packed`（53,647 hex）+ `P7sp` |
| `lean/LpPackedP7Data.lean` | 67 | **10,742** | **45,888** | 语义数据叶：4 个 packed `Nat` + 解码后的 `P7cols/P7insts/P7mults/P7rowIdx` + `P7rowsLit/P7rhsLit := rowsOf/rhsOf` + `P7` |
| `lean/LpPackedP7.lean` | 124 | 5,607 | 79,088 | 证明叶：`rows_eq`/`rhs_eq := rfl`；`P7align` 走 `alignOkF` + `P7rowAt`；`sp_check`/`_align`/`_sound` 陈述逐字不变 |

共享 kit 一次付 1,326,368 B olean（Fam + Pack），42,889 终端摊 **31 B/终端**。

**依赖（与既有车道相同，patch 不重复提供）**：`LpLitP7`/`LpSemFamX`/`LpSemKitX`/`LpCoreX`/`LpTermX`
（`lp-semantic-bridge-full-w1`，recon §9 要求先落库）、`LpPackedAlign`（`lp-packed-bridge-p7-w1`）、
主仓已落 `LpPackedCheck`/`LpSparseCheck`/`LpSemKit`。`LpPackedP7Data`/`LpPackedP7` 若相对 packed
lane 是**替换**（同名同 FQN、新体）；相对主仓是**新增**（主仓无这些文件）。本车道不接线、不改依赖件。

**打包格式**（LSB-first，16-bit count 头；解码器收 divisor）：

| Nat | 位宽 | P7 位数 | P7 hex |
|---|---|---:|---:|
| `P7colsPacked` | kind:5 + a + b（P7 a=5, b=4；**字面值**） | 5,850 | 1,463 |
| `P7instsPacked` | fam:8 + idx:8 | 11,063 | 2,766 |
| `P7rowIdxPacked` | rows:16 + 每行 len:4 + pos:9 | 15,569 | 3,893 |
| 证书 `P7packed` | 71/75/47 bits（原样） | 214,587 | 53,647 |
| `P7mults` | **0 B**：`(P7sp.mults.flatten).take P7insts.length`（证书派生） | — | — |

`P7multsPacked`（47 bit，8,112 hex）+ `decodeMults` 在 kit 里实现并在负控里对拍（`dec_mults` PASS）；
P7 数据叶用 0 B 的证书派生形式（recon 方案 C 的显式选项），源码留余量。

---

## §2 A/B：方案 C vs 失败路线

| 变体 | 结果 | 证据 |
|---|---|---|
| **C（交付）**：`alignOkF` + `P7rowAt` 单行计算 + packed rowIdx + 字面列值 | **PASS**：证明叶 73.96–89.79 s / 13.30–13.31 GB（三轮） | `logs/PROOF3/4/5.*` |
| **V1（实测 FAIL）**：`alignOkF` + `P7rowAt` + **派生 `P7idxAt`（`P7cols.idxOf`）** | **FAIL** 248.65 s / 23.41 GB（>120 s/>16 GB 闸） | 首轮 `logs/PROOF.{out,err}`（随快照；当轮 `_fun` 两条证明有类型错，`rw` 以 sorry 代入后 `decide` 照样跑完，时间/内存为真实） |
| **V0（未跑，外推）**：字面 `alignOk` 吃派生 rows（无 `alignOkF`） | 由 `P_z2` 单次 `getD 690`≈6.9 s 外推 ~2.7 h（**不是实测**，故未发起） | `P_z2` |
| 方案 B（rows 也 packed） | **不需要**；packed rows 仍是计算 def，不解决随机访问 | §5 |

U1 达标机理：`alignOk_eq_alignOkF` 把 `rows.getD j []`/`idxs.getD j []` 换成 `rowAt j`/`idxAt j`（每行只算一次
单行，`litRowP7` ~5 ms/行）；`idxAt` 用 packed rowIdx（纯 `Nat` 解码，无 `LpVarX` `idxOf`）；
`P7cols` 解码成字面 `(a,b)` 对/节点值，`idxOf`/`BEq` 不再重算 `dr P7g k`。
对齐单件 ≈ 55 s（= 证明叶 74–90 s − import 4 s − `sp_check` 8 s − `rhs_align` 6 s），不高于旧字面 align 57.41 s。

---

## §3 陈述不变（逐字）

`P7_align` + `P7_sound` + `#print axioms` 尾段与 `lp-packed-bridge-p7-w1/src/LpPackedP7.lean` **逐字节相同**：

```
$ diff <(sed -n '/theorem P7_align/,$p' old) <(sed -n '/theorem P7_align/,$p' new)
（空 = IDENTICAL）
```

`P7rows_eq : P7rowsLit = P7.rowsOf litRowP7` / `P7rhs_eq : P7rhsLit = P7.rhsOf litRowP7`
陈述不变，证明由 `decide`（旧 8.78 s）变为 **`rfl`**。`P7align` 的**陈述**不变
（`alignOk P7cols P7rowsLit P7rowIdx P7sp = true`），证明走定义同一的 `alignOkF`。
`P7g`/`P7cols`/`P7insts`/`P7mults`/`P7`/`P7rowsLit`/`P7rhsLit` 的 FQN 与值不变（值由 §5 的 `decide` 探针钉死）。

---

## §4 全库 42,889 投影（P7 为 median 代理，实测口径）

| 方案 | 单终端 | 总量 | 0.5 MB 档（21.44 GB） |
|---|---:|---:|---|
| 现状（旧数据叶） | 11,527,656 B | 494.41 GB | FAIL |
| **C 数据叶（Core+Data，g 按图共享）** | 86,952 B | **3.73 GB** + 图 2.09 GB = **5.82 GB** | **PASS** |
| C + 证明叶 79,088 B | 166,040 B | **9.21 GB** | PASS（数据叶口径） |

⇒ 量产模板必须把 `<TAG>g` 提到 per-graph 模块（同图 42,889/19,715 ≈ 2.2 终端/图也划算；且 55% 的旧数据叶是 g 的重复）。
0.1 MB 档（数据叶 4.29 GB）仍超（5.82 GB），只剩「证明叶参数化 + 按图共享」两条路（recon §6，未做）。

---

## §5 探针（全部 PASS）

- **存档字面量等值**（`ProbeP7DecodeEq`，36.95 s / 6.43 GB，0 error；graph 拆分后 EQB2 重跑同 0 error）：
  `arch_cols/insts/mults/rows/rowIdx/rhs` 全部 `= 新数据叶值`；`arch_mults_cert` 钉「证书派生 mults = 存档」。
- **负控**（`ProbeP7Neg`，9.09 s / 5.83 GB，0 error；graph 拆分后 NEG3 重跑同）：
  `dec_mults`（47-bit 解码 = 存档）；`neg_mults/neg_cols/neg_insts`（翻 1 bit ⇒ 解码值变）；
  `neg_sp`（证书 `+1` ⇒ `farkasCheckSp = false`）；`neg_align`（row 0 索引置 417 ⇒ `alignOk = false`）。
- **Python 往返**（`gen/pack.py`）：4 格式独立 encode/decode 逐一相等 + 每格式翻位负控 PASS。
- **内核成本探针**：`P_z2`（2×`getD 690` = 17.78 s）、`P_full`（一次全行计算 7.81 s）、
  `P_cost_idx2`（20×`idxOf` ≈ 1.3 s 净 ⇒ ~70 ms/次）、`P_cost_row`（20×单行 `rowAt` ≈ 0.3 s 净）。
- **模块归因**：`V_data_gonly`（只 `P7g`）= 106,040 B；`V_data_nothm` = 156,520 B；
  `V_data_zeronat`（打包 Nat 置 0）= 162,832 B ⇒ 旧 166 KB 数据叶里 g 101 KB、打包值 3.4 KB、其余 defs/定理。

---

## §6 量产模板（参数化，已用 P7 回归到逐字节相同）

```bash
# <TAG> 例：S58/MED/H7；LEAF = 旧 packed 数据叶；PROOF_LEAF = 旧证明叶（尾段复用）
TAG=S58 LEAF=/path/LpPackedS58Data.lean python3 -I gen/extract.py
TAG=S58 python3 -I gen/cols_literal.py      # 由图算字面 dart 对/节点值
TAG=S58 python3 -I gen/pack.py              # 4 格式 + 往返 + 翻位负控
TAG=S58 PROOF_LEAF=/path/LpPackedS58.lean python3 -I gen/emit.py
TAG=S58 python3 -I gen/emit_probes.py       # 存档等值 / 负控探针
```
- `TAG=P7` 回归：`diff` 6/6 文件 **逐字节相同**（`/tmp/before` vs `src`；graph 拆分后的基线另存）。
- p 不同的终端自动切 `LpLitP{p}` / `litRowP{p}`；位宽 `wa/wb/wlen/wpos/mw` 逐终端由数据算出。
- 共享 kit（`LpTermPackFam`/`LpTermPack`）全库只落一次；`<TAG>g` 每图一次（模板按图去重）。

---

## §7 UNRESOLVED / 边界（当前表示与当前预算内）

1. **`P7rowIdx` 不是 0 B 派生，而是 3,893 hex 的 packed 值**：`P7cols.idxOf` ≈70 ms/次，现推不可行（实测）。
   packed 值与 recon 四叶 4,623 项 0 失配 / 本车道 Python 往返一致；Lean 侧 `arch_rowIdx` 对存档逐值核对。
   **未做**：每终端 `decide` 证明 `P7rowIdx = P7rowsLit.map (…idxOf…)`（≈1,400 次 idxOf ≈ 100 s/终端，量产不可接受）。
2. **`P7g` ≈101 KB olean**（recon 估 3 KB 低 30×）；已拆 per-graph 模块，投影按图共享（5.82 GB 数据侧）。
3. **对齐 ~55 s/终端**（旧 57.4 s）：未做「单趟 zip / 计数论证」进一步优化；若全库 ~55 s/终端不可接受，
   下一步是把 `alignOk` 重写成 row-major 一趟（transpose 或计数引理）——**不是**本车道承诺（U1 已达标）。
4. **`LpTermPackFam` 642 行 > §7 的 ~450 行止损线**：其中 452 行是生成的双射（SPEC §4 估 600–700 行），
   非手写结构卡点；按「生成机械件」处理并记录。
5. 未接线 `nliLpIneqs`/hLP、未减 SORRIED、未跑全库量产（按工单只做 P7 1 终端 + 模板）。

---

## §8 合规 / 快照

- 零新增禁令 token（`rg 'sorry|admit|^axiom|native_decide' src/*.lean` 仅命中 doc 注释的 Trust 行）。
- 主仓 `git status --porcelain` 空；patch `git apply --check` PASS（6 new files, 1,105 insertions）。
- 车道 `find -type l | wc -l` = **0**；快照 `~/c17_backup/lane_snapshots/lp-data-leaf-pack-w1/`：
  `src/ gen/ probes/ out/ logs/ patch.diff DELIVERY.md Evidence.md SHA256SUMS`（SHA 覆盖全部常规文件）。
- 测量条件：证明叶三轮 73.96 / 89.56 / 89.79 s（后两轮机器上另有负载；RSS 13.30–13.31 GB 稳定）；
  其余件均为单 lean 时段。
