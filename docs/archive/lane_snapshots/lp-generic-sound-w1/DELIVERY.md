# DELIVERY — `lp-generic-sound-w1`

**generic `TermX.soundSp` + 104 行瘦叶交付（olean −36.3%、源 −21.8%、9/9 陈述逐字相同、标准三）；
墙钟目标 ≤15 s 未达（86–89 s，align 占 78%）——逐段实测证明「通用重放」不是成本，
「逐终端 align 的 `getD` 索引访问」才是；拆分与 handoff 见 §5。**

- 日期：2026-12-02。主仓 HEAD `e34ab288a`；主仓 tracked **零改动**（纯新增 patch，未 apply）。
- 工作目录 `/tmp/lp-generic-sound-w1/`；快照 `~/c17_backup/lane_snapshots/lp-generic-sound-w1/`（0 symlink）。
- 工具链 Lean **4.32.2**；池 = 主仓 `.lake` 只读 + 三条既有车道 `out/` 的 olean **复制**进本车道 `ref/`
  （`cp -p`，无 symlink）。单文件岛编 `nice -n 19 lake env lean -j 1 --threads=1`，本车道 **≤1 lean**；
  编译前 source `~/c17_backup/orch_guard.sh` 的 `guard_wait`；零 `lake build`、零 `auto_gate.sh`、
  零地图仪器、零 `exec` 起 lean。
- 合规：**零新增 `axiom`/`sorry`/`admit`/`native_decide`**（`rg` 仅命中 doc 注释的 Trust 行，同既有车道）；
  9 个声明的**陈述逐字相同**（§4.1）；未接线、SORRIED 不减、未动 certtm/`bb_arb`。

---

## §0 判词

| 工单目标 | 结果 | 判定 |
|---|---|---|
| §1 审计 proof leaf（generic vs 终端数据特化，分段 wall/kernel） | 完成：3 段 `decide` + 2 行 `rfl` + 通用重放；分段表见 §3 | PASS |
| §2 参数化 `TermX.sound`（陈述不变） | **`TermX.soundSp`** 落库（+ 终端无关的 `LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk`），§2 | PASS |
| §3 瘦叶只留 `exact generic_sound …` + 必要 `decide`；**≤15 s** | 瘦叶 104 行 / 4,382 B / **85.96–88.79 s** / 13.32–13.34 GB / olean **50,376 B**；**15 s 未达**（§5） | **目标未达**（原因已定量拆分） |
| §4 align 仍占大头则写拆分 + 留给 `lp-align-share-w1` | align **68.9 s 净（78%）**；全字面数据实测仍 62 s ⇒ 不是数据表示问题；拆分与建议见 §5/§6 | PASS |
| 标准三、零 sorryAx | §4.2 原文 | PASS |
| 纯新增、不改陈述/FQN、不接线、不减 SORRIED | patch 2 新文件；9/9 陈述 IDENTICAL；主仓 tracked 零改动 | PASS |

**一句话结论**：删掉每终端 ~65 行通用重放后，证据墙钟只降 **≈0–1 s（远小于 5 s 轮间噪声）**、
olean 降 **36.3%**、源降 **21.8%**；真正的大头是 `P7align` 的 `decide`（68.9 s），其成本由
**内核 `getD` 逐脊访问**决定（实测 ≈72 µs/cons 步；691 行列表第 j 次访问 ≈ j×72 µs），
**换字面数据不解决**（all-literal align 仍 ≈62 s 净）。15 s 目标需要「单趟 align 检查器」
（无 `getD` 索引）+ rhs 单趟/字面，属排队中的 `lp-align-share-w1` 及后续数据表示工作，见 §5/§6。

---

## §1 交付件与 patch

`patch.diff`（相对主仓 HEAD `e34ab288a`，`git apply --check` PASS，2 个**新文件**，双侧 `a/lean/… b/lean/…`）：

| 文件 | 行 | 源 B | olean B | 编译（实测） | 作用 |
|---|---:|---:|---:|---|---|
| `lean/LpTermSound.lean` | 132 | 5,723 | 62,368 | 5.86 s / 5.64 GB（`G_sound`） | **一次**：generic `TermX.soundSp` + `spRowSum_eq_sparseSumX_of_alignOk` |
| `lean/LpPackedP7.lean` | 104 | 4,382 | 50,376 | 85.96 / 88.79 s；13.32–13.34 GB | P7 瘦叶：数据 `decide` + `P7_align`（generic 桥）+ 一次 generic 应用 |

一次性 generic 成本 5.86 s；42,889 终端摊薄后每终端源 +0.13 B、olean +1.45 B。
每终端净省 **1,225 B 源 / 28,712 B olean**。

**依赖（patch 不重复提供）**：`LpPackedP7Core`/`LpPackedP7Data`/`LpPackedP7Graph`/`LpTermPack`/
`LpTermPackFam`（`lp-data-leaf-pack-w1` 的 6 文件 patch，本车道取前 5 件）、`LpPackedAlign`
（`lp-packed-bridge-p7-w1`）、`LpTermX`/`LpLitP7`/`LpSemFamX`/`LpSemKitX`/`LpCoreX`
（`lp-semantic-bridge-full-w1`）、主仓已落 `LpPackedCheck`/`LpSparseCheck`/`LpSemKit`。
**冲突声明**：`lp-data-leaf-pack-w1` 的 patch 也含 `lean/LpPackedP7.lean`；本车道的同名文件是
**替换**（同 FQN、同陈述、瘦体）。两者同时落库时以本车道为准（先 apply 6 文件，再覆盖证明叶；
或从该 patch 中去掉 `LpPackedP7.lean` 一件）。

---

## §2 generic 定理（签名逐字）

`lean/LpTermSound.lean`：

```lean
theorem LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk (sp : LpSparseCheck.LpFarkasCoreSp)
    (cols : List LpVarX) (rows : List (List (LpVarX × Int)))
    (idxs : List (List Nat)) (P : LpVarX → ℚ) (j : Nat)
    (halign : alignOk cols rows idxs sp = true) (hj : j < rows.length) :
    LpSparseCheck.spRowSum sp j (fun i => P (cols.getD i LpVarX.dummy))
      = sparseSumX P (rows.getD j [])
```

```lean
theorem TermX.soundSp (T : TermX) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ (f : FamX) (g : GraphData) (i : Nat), lit f g i = rowOfDatX g T.p f i)
    (sp : LpSparseCheck.LpFarkasCoreSp) (idxs : List (List Nat))
    (halign : LpPackedAlign.alignOk T.cols (T.rowsOf lit) idxs sp = true)
    (hrhs : LpPackedAlign.rhsOk (T.rhsOf lit) sp = true)
    (hcheck : LpSparseCheck.farkasCheckSp sp = true)
    (w : Nat → ℚ)
    (hpre : (∀ i, i < T.ncols → 0 ≤ w i) ∧
      (∀ e ∈ T.insts, semOfX T.g (fun v => w (T.colOf v)) e.1 e.2)) :
    False
```

瘦叶的终端特化部分（全文 104 行，其中通用重放 = 0）：

```lean
theorem P7_align (j : Nat) (hj : j < P7insts.length) (P : LpVarX → ℚ) :
    LpSparseCheck.spRowSum P7sp j (fun i => P (P7cols.getD i LpVarX.dummy))
      = Kepler.Text.LP.G5.sparseSumX P (P7rowsLit.getD j []) := by
  have hlen : P7rowsLit.length = P7insts.length := by
    rw [P7rows_eq]; simp only [TermX.rowsOf, List.length_map]; rfl
  exact LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk P7sp P7cols P7rowsLit P7rowIdx P j
    P7align (by rw [hlen]; exact hj)

theorem P7_sound (w : Nat → ℚ)
    (hpos : ∀ i, i < P7.ncols → 0 ≤ w i)
    (hpre : ∀ e ∈ P7insts, semOfX P7g (fun v => w (P7.colOf v)) e.1 e.2) :
    False :=
  TermX.soundSp P7 litRowP7 (fun f g i => litRowP7_spec f g i) P7sp P7rowIdx
    P7align P7rhs_align P7sp_check w ⟨hpos, hpre⟩
```

通用定理覆盖旧叶 `P7_sound` body（50 行）的全部内容：实例遍历、`rowValidOfDatX` 语义桥、
`lsum_eq_sparseSumX`、`getD_map_of_ltX` 行列对齐、`farkasCheckSp_sound` 收口；
`P7_align`（15 行）的全部内容（`spRowSum_eq_sparseSumX` 的 5 条前提提取）移入 generic 桥。
每终端不再重放这些证明项（`P7_align` 保留原 FQN/陈述，证明变成 generic 桥的一行应用）。

---

## §3 分段 wall / kernel（`--profile` 不可用，改用岛编 + 微探针）

**方法说明**：Lean 4.32.2 CLI **没有** `--profile`；`set_option profiler true` 无输出；
`set_option trace.profiler true` 使原本 12 s 的 `rhs_align` 探针 >5 min 未完成（已 kill，`logs/PROF2.*` 空）。
因此分段归因用**逐件岛编**（同 import 闭包的基线相减）+ **微探针定量**。所有数字为本机实跑，
`/usr/bin/time -l` wall / peak RSS，原始输出在 `logs/`。

### §3.1 proof leaf 分段（新数据叶，单件岛编）

| 段 | 探针 | wall | 净（− 近似基线） | RSS |
|---|---|---:|---:|---:|
| import-only（`LpPackedP7Data`） | `S0_base` | 6.37 | — | 5.49 GB |
| `P7sp_check`（`farkasCheckSp P7sp`，cert 单趟解码+校验） | `S1_sp` | 10.35 | **3.98** | 6.06 GB |
| `P7rhs_align`（`rhsOk P7rhsLit P7sp`） | `S2_rhs` | 12.17 | **5.80** | 6.11 GB |
| `P7align`（`alignOkF` + `P7rowAt` + packed `P7rowIdx`） | `S3_align` | 75.24 | **68.87** | 13.30 GB |
| `P7rows_eq`/`P7rhs_eq`（`rfl`） | `S4_rows` | 6.15 | **0.0** | 5.63 GB |
| 通用定理文件本身 | `G_sound` | 5.86 | ~0.3（纯证明项） | 5.64 GB |
| import 闭包（瘦叶全部 import，无声明） | `IMP_THIN` | 4.99 | — | 5.49 GB |

（`S0_base` 6.37 与 `IMP_THIN` 4.99 是不同 import 面的基线，差在测量批次/负载；均 <6.5 s。）
三段 `decide` 合计 ≈ 78.7 s + import ≈ 5 s ⇒ ≈ 84 s，与 `CHECKS`（全部 `decide`、无 sound）实测
**84.48–89.38 s** 一致。

### §3.2 通用重放 vs generic 应用（近乎背靠背，4 个文件）

| 文件 | 内容 | wall | RSS | olean |
|---|---|---:|---:|---:|
| `CHECKS` | 旧叶全部数据 `decide`（sp/rhs/align/rfl），**无** `P7_align`/`P7_sound` | 84.48 s | 13.31 GB | 36,600 B |
| `CHECKS2` | `CHECKS` + **generic 版** `P7_align` | 89.38 s | 13.32 GB | 43,704 B |
| `THIN7` | 最终瘦叶（`CHECKS2` + generic 应用 `P7_sound`） | **88.79 s** | 13.32 GB | 50,376 B |
| `BL_leaf3` | 旧叶（`CHECKS` + 旧 `P7_align` + 旧 `P7_sound`） | **88.91 s** | 13.32 GB | 79,088 B |

⇒ **`CHECKS2` 89.38 / `THIN7` 88.79 / `BL_leaf3` 88.91 三点差 <0.6 s**：旧重放与 generic 应用的
证明项成本都**低于 5 s 轮间噪声**（`CHECKS` 84.48 与 `CHECKS2` 89.38 是同一批 `decide` 的两次运行，
本身差 4.9 s，即噪声底）。可测的收益在**字节**：olean 79,088 → 50,376（−36.3%）。

### §3.3 align 内部（全字面数据：旧字面 rows/cols/idx + `LitSp` 字面 core，`EXTRA_OLD`）

为了判断“换数据表示能否救 align”，把 `P7sp` 也解成字面 `LpFarkasCoreSp`（`gen/lit_sp.py`，
probe-only，6,586,408 B olean）并把旧车道的字面 rows/cols/idx 一起用上：

| 段 | 探针 | wall | 净（− ≈7 s import） |
|---|---|---:|---:|
| 字面 core import | `LIT_base` | 1.49 | — |
| 只做 idx 越界判定（691 行 × 2.06 项，`getD` 索引） | `TGETD` | 42.25 | **35.2** |
| + `cols.getD idx == row.var`（LpVarX `BEq`） | `TCMP` | 50.76 | **43.8** |
| + `spLookup (col idx) j == row.coef` | `TLOOKUP` | 50.94 | **43.9** |
| stored：只做 `p.1 < rows.length` | `SGETD` | 11.93 | **4.9** |
| stored：`termCoefAt (rows.getD p.1) … == p.2` | `SCOEF` | 50.30 | **43.3** |
| **完整 `alignOk`（全字面）** | `LIT_align` | **69.38** | **≈62** |
| 完整 `alignOk`（旧叶字面 rows + 计算 core） | `O1_align` | 73.15 | ≈67.6 |

**结论：即使 rows/cols/idx/core 全是字面数据，align 仍 ≈62 s（而非预期 ≤5 s）。**
成本在内核**逐题索引访问本身**，不在数据表示，也不在 `litRowP7` 重算。

### §3.4 内核访问成本模型（微探针定量）

同一 import 基线下，对 691 行字面列表做 N 次 `P7rowsLit.getD j []`：

| N | 探针 | wall | 净（−5.70 基线） | 拟合 |
|---:|---|---:|---:|---|
| 1 | `M_ROWGETD_1` | 5.75 | 0.05 | j=0 |
| 100 | `M_ROWGETD_100` | 6.14 | 0.44 | Σj=4,950 × 72 µs = 0.36 |
| 691 | `M_ROWGETD` | 22.97 | 17.27 | Σj=238,395 × 72 µs = 17.2 |
| 1000 | `M_ROWGETD_1000` | 39.03 | 33.33 | 238,395+309×691=451,914 × 72 µs = 32.5 |

⇒ **`getD` 每走一个 cons 脊 ≈ 72 µs**（本数据/本机/本内核），故 `getD j` ≈ j×72 µs，
**N 次随机访问 ≈ 3.6e-5·N² s**（超线性）。`alignOkF` 每行 ~6 次 `rowAt` + ~6 次 `idxAt`
（`rowAt j` 内含 `P7insts[j]?` 的 j 步脊走/解码），stored 段另有 1,421 次 `rows.getD p.1` + 417 次
`colsSp.getD i` ⇒ 总访问 ≈10k 次、每次涉及 j 步脊走/重算 ⇒ 数十秒，与 68.9 s 吻合。
（旁证：`P7sp.cols.getD` 417 次 = 6.8 s 净 ≈16 ms/次；`spLookup` 1,421 次 = 9.5 s 净 ≈6.7 ms/次；
`M_LOOP691/1421` 空循环 ≈0.1 s，排除迭代开销。）

---

## §4 A/B：旧 proof leaf vs 新瘦叶

| 指标 | 旧（`lp-data-leaf-pack-w1` 叶，本机复测） | **新（本车道）** | Δ |
|---|---:|---:|---:|
| 源 | 5,607 B / 124 行 | **4,382 B / 104 行** | −1,225 B (−21.8%) / −20 行 |
| olean | 79,088 B | **50,376 B** | **−28,712 B (−36.3%)** |
| wall（本机） | 86.95 / 89.83 / 88.91 s | 85.96 / 88.79 s | **≈ 0**（<5 s 轮间噪声） |
| peak RSS | 13.31–13.32 GB | 13.32–13.34 GB | ≈ +0.02 GB |
| 每终端通用重放 | 15 行 `_align` + 50 行 `_sound` | **0**（generic 桥一行 + 一次应用） | — |
| 9 声明陈述 | — | **9/9 逐字 IDENTICAL**（§4.1） | 0 |
| `#print axioms P7_sound` | `[propext, Classical.choice, Quot.sound]` | 同左 | 0 |

一次性成本：`LpTermSound` 5,723 B 源 / 62,368 B olean / 5.86 s；42,889 终端摊薄后每终端源
+0.13 B、olean +1.45 B。

### §4.1 陈述逐字比对（9/9 IDENTICAL）

```
P7_sound IDENTICAL      P7_align IDENTICAL     P7align IDENTICAL
P7rhs_align IDENTICAL   P7sp_check IDENTICAL   P7rows_eq IDENTICAL
P7rhs_eq IDENTICAL      P7packed_check IDENTICAL  P7dense_check IDENTICAL
```

（比对方法：取 `theorem <name>` 到首个 `:=` 的文本，旧叶
`lp-data-leaf-pack-w1/src/LpPackedP7.lean` vs 本车道 `src/LpPackedP7.lean`。）

### §4.2 `#print axioms`（`logs/THIN7.out` 原文）

```
'Kepler.Text.LP.G5.P7sp_check' depends on axioms: [propext]
'Kepler.Text.LP.G5.P7packed_check' depends on axioms: [propext]
'Kepler.Text.LP.G5.P7rows_eq' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.P7_align' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.G5.P7align' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.P7rhs_align' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.P7_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

零 `sorryAx`。generic 定理（`logs/NEG.out`）：

```
'Kepler.Text.LP.G5.TermX.soundSp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LpPackedAlign.spRowSum_eq_sparseSumX_of_alignOk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## §5 align 拆分与 ≤15 s 目标

瘦叶墙钟分解（以 `THIN7` 88.79 s 为准）：

| 成分 | s | 占比 |
|---|---:|---:|
| `P7align`（`alignOkF` decide） | 68.9 | **77.6%** |
| `P7rhs_align` | 5.8 | 6.5% |
| import 闭包 | 5.0 | 5.6% |
| `P7sp_check`（信任锚） | 4.0 | 4.5% |
| `P7_align`（generic 桥）+ generic 应用 + `rfl`/杂项 | 5.1 | 5.7% |

**≤15 s 未达，且不是本车道能补的差**：
1. 实测 `THIN7` − align = **19.9 s**：即使 align 完全免费，剩余（import 5.0 + sp_check 4.0 +
   rhs_align 5.8 + generic/杂项 5.1）仍 >15 s；还需把 rhs_align 5.8 s 压到 ~1 s；
2. align 的 68.9 s 由 §3.3 证明**不是数据表示**（all-literal 仍 62 s），而是 §3.4 的 `getD` 脊访问；
   唯一有效路线是**单趟 align 检查器**（按行/列顺序一次走完，不 `getD` 索引），
   预计 1–3 s（依据：`farkasCheckSp` 单趟遍历 417 列 + 691 rhs + 1,152 mults 仅 4.0 s；
   单趟 align 的数据量同阶）；
3. `lp-align-share-w1` 的「family/precision 共享」与本条**正交**：共享减少终端数上的重复，
   不消除单终端内的 `getD` 超线性；两者需同时做才能进 ≤15 s。

**给 `lp-align-share-w1` 的定量交接**：本车道已把 (a) 每段净成本、(b) `getD` 72 µs/脊步模型、
(c) all-literal 反证（62 s）、(d) 单趟目标的参照物（`farkasCheckSp` 4.0 s）全部入档；建议该车道
直接以「单趟 align 检查器 + 数据侧单趟可消费 rows」为首要设计，而不是先做字面数据或仅做共享。

---

## §6 负控（`logs/NEG.out`，RC=0，0 error）

```
'Kepler.Text.LP.G5.neg_sp' depends on axioms: [propext]
'Kepler.Text.LP.G5.neg_align' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.neg_cols' does not depend on any axioms
```

- `neg_sp`：证书 `P7packed + 1` ⇒ `farkasCheckSp (decodePacked …) = false`（翻转 bit 被拒）；
- `neg_align`：`P7rowIdx` 第 0 行首索引改为 417（越界、保持行长）⇒ `alignOk … = false`；
- `neg_cols`：`P7colsPacked + (1<<<16)`（首项 kind 翻位）⇒ 解码列 ≠ `P7cols`。

---

## §7 UNRESOLVED / 边界（当前表示、当前引擎、当前预算内）

1. **≤15 s 未达**（85.96–88.79 s）。原因与拆分见 §5；属方法层（align 检查器形态 + 数据表示），
   不是 `TermX.soundSp` 或瘦叶结构的问题。`TermX.soundSp` 本身证明检查 ≈0.3 s。
2. **`--profile`/`trace.profiler` 在 4.32.2 不可用**（§3 方法说明；`PROF2` 超 5 min 已 kill，
   日志为空）。kernel 归因改用「同基线岛编相减 + 微探针按 N 标定」，已给出 72 µs/脊步的拟合
   （3 点误差 <10%），但不是内核级逐函数 profile。
3. **字面 core 不可量产**：`LitSp` 6,586,408 B olean（≈1.4 KB/元素）证实
   `LpPackedCheck` 头注释的「字面 List 数据 ~1.4–2.0 KB/元素」；42,889 终端 ≈283 GB。
   故 §5 的单趟 align 必须直接吃 packed 表示（单趟解码），不能回退字面。
4. **未做单趟 align 检查器**（>450 行/需完整等价性证明，超出本车道止损；见 §5 交接）。
5. **`P7_align` 保留**（同 FQN/陈述），证明从 15 行直证改为 generic 桥一行应用；
   旧叶的 `_sound` body 完全由 `TermX.soundSp` 取代。
6. **未跑全库量产**（按工单只做 P7 1 终端 A/B + 模板）。

---

## §8 合规 / 快照

- 零新增禁令声明（`grep -nE '\b(sorry|admit|axiom|native_decide)\b' src/*.lean` 仅命中
  `LpTermSound.lean:23` 的 Trust 注释行）。
- 主仓 `git status --porcelain` = 空；patch `git apply --check` PASS。
- 车道 `find -type l | wc -l` = **0**。
- 快照 `~/c17_backup/lane_snapshots/lp-generic-sound-w1/`：
  `src/ gen/ probes/ out/ logs/ patch.diff DELIVERY.md Evidence.md measurements.tsv SHA256SUMS`。
- 测量条件：align 类探针 13.3 GB RSS；证明叶 85.96 / 88.79 s（另有同负载 `CHECKS2` 89.38、
  `BL_leaf3` 88.91 用于 Δ 归因；机器上另有其它车道 lean 时取上界）。
