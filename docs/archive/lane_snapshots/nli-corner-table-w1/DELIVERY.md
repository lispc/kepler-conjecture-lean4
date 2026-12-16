# DELIVERY — `nli-corner-table-w1`（CornerTable 通用模块 + QITNPEA 首实例）

日期 2026-11-28 ｜ 基线 HEAD `88700aa9` ｜ 工具链 `leanprover--lean4---v4.32.2`
（`$HOME/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean`）｜ 主仓 tracked 零改动。

产物：`patch.diff`（sha256 `7210631c09ed9e53eec6d3bf4b840283647d56d7b5839dbaf929fe562e02b01e`），
5 个新增文件，`+1404` 行，零删除。`git apply --check` 在 pristine `88700aa9` 上 PASS；
落库时主仓已前进到 `2cee63b7`（`qitnpeaemit` 落地），补丁在 `2cee63b7` 上重跑
`git apply --check` 亦 PASS（纯新增文件，无冲突面）。

---

## 0. 一句话结论

1. 通用 API **`Kepler.Nli.Core.CornerTable`**（163 行）落成：`RowCert` / `checkRows` /
   `checkRows_decide` / `checkRows_sound` / `checkTable` / `checkTable_sound` /
   `cornerLB_two` / `cornerLB_two_table`。只用 `List` / `Bool` / `ℝ` / Mathlib，
   **零 QITNPEA 依赖**。
2. QITNPEA 成为**第一个实例**，T1–T4 拆成 4 个模块（互相 import），
   **8 条声明的 statement 与快照逐字相同**（机器比对，见 `logs/signature_check.log`）。
3. 三件公理**与快照一致**：

| item | axioms（本车道实测，4.32.2） | 快照 `ORCH_ERRATA` §1 |
|---|---|---|
| `QITNPEATable.checkRows_decide` | `[propext]` | `[propext]` ✓ |
| `QITNPEATable.cornerLB_two` | `[propext, Classical.choice, Quot.sound]` | 同 ✓ |
| `QITNPEATable.rowComp_sound` | `[propext, Classical.choice, Quot.sound]` | 同 ✓ |

4. **超额一件**（ERRATA §2 明示可升级）：`cornerLB_two_closed` —— 三条括号假设
   `PiBracket`/`Mm1Bracket`/`Mm2Bracket` 由落库的 `Kepler.Text.gamma4-val` 引理直接消去，
   **无外部输入**，标准三。`kepler.Text.Gamma4Val` 在 4.32.2 pool 下 `import` 正常
   （探针 `probe_g4v.lean`，见 Evidence §5）。

---

## 1. 任务 1 —— 先确认原三件在 4.32.2 下 RC=0

按探针 `build.sh` 的同一拼装法把 T1–T4 合回一份
（`/tmp/nli-corner-table-w1/base/T_corner.lean`，1096 行），在本车道树（`88700aa9`）+
4.32.2 复制池上单进程编译：

```
RC=0, 0 errors, 22.02 s, 6.52 GB peak RSS   (logs/base_T_corner.log)
'QITNPEATable.checkRows_decide' depends on axioms: [propext]
'QITNPEATable.cornerLB_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.rowComp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.dihYAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.sqrtD_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

⇒ 与 `qitnpea-table-probe-w1` 的 `ORCH_ERRATA.md` §1 逐条一致，`[propext]` 不是拼装
或环境伪影。**快照 T1 头里「`Gamma4Val.olean` 不可加载 / 需要 `Gamma4ValP` 改名」
的说明已过期**（见 §7 ERRATA），本次不使用 `Gamma4ValP`，也不再有显式 π/mm1/mm2 假设
之外的任何外部输入。

---

## 2. 任务 2 —— 通用 API：`lean/Kepler/Nli/Core/CornerTable.lean`（163 行）

命名空间 `Kepler.Nli`；import `Mathlib.Data.List.Basic` + `Mathlib.Data.Real.Basic`；
`set_option autoImplicit false`。

```lean
structure RowCert where
  check : List ℤ → Bool                        -- 核内可判定的检查
  val   : List ℤ → ℝ                          -- 被界定量（实例里是 gamma4fgcy）
  bound : ℝ                                   -- 被认证的阈（numeral/numeral）
  sound : ∀ r, check r = true → bound < val r -- 每实例证一次（严格界）

-- 单证书表
def     checkRows        (c : RowCert) (rows : List (List ℤ)) : Bool      -- rows.all c.check
theorem checkRows_decide (c) (rows) : checkRows c rows = true ↔ ∀ r ∈ rows, c.check r = true
theorem checkRows_sound  (c) (rows) (h : checkRows c rows = true) : ∀ r ∈ rows, c.bound < c.val r
theorem checkRows_pair   (c) (r₁ r₂) : checkRows c [r₁, r₂] = (c.check r₁ && c.check r₂)
theorem checkRows_two_sound (c) (r₁ r₂) ...

-- 异质表（每行一个证书；真实 corner battery 的形状）
def     checkTable       (t : List (RowCert × List ℤ)) : Bool             -- t.all (fun p => p.1.check p.2)
theorem checkTable_decide (t) : checkTable t = true ↔ ∀ p ∈ t, p.1.check p.2 = true
theorem checkTable_sound  (t) (h : checkTable t = true) : ∀ p ∈ t, p.1.bound < p.1.val p.2
theorem checkTable_pair   (c₁ c₂) (r₁ r₂) : checkTable [(c₁,r₁),(c₂,r₂)] = (c₁.check r₁ && c₂.check r₂)

-- 两行通用版（= 快照 cornerLB_two 的可复用形）
theorem cornerLB_two (c₁ c₂) (r₁ r₂) (h : c₁.check r₁ && c₂.check r₂ = true) :
    c₁.bound < c₁.val r₁ ∧ c₂.bound < c₂.val r₂
theorem cornerLB_two_table (c₁ c₂) (r₁ r₂) (h : checkTable [(c₁,r₁),(c₂,r₂)] = true) : ...
-- 辅助：RowCert.holds（严格）/ RowCert.holds_le（非严格）
```

公理（实测，`logs/island_CornerTable.log`）：

```
'Kepler.Nli.checkRows_decide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.checkRows_sound'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.checkTable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Nli.cornerLB_two'     depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.1 为什么 `checkRows_decide` 是 `[propext]`（而通用层是标准三）

- 通用 `checkRows_decide` 是**反射 ⇔**（`List.all_eq_true` + `ℝ` 字段），实测标准三：
  `[propext, Quot.sound]` 来自 `List.all_eq_true`；`Classical.choice` 来自 statement 里的
  `ℝ`（探针：`probe_real_refl (x : ℝ) : x = x` 本身就是标准三；`List.all_eq_true` 在纯
  `ℕ` 语境下只有 `[propext, Quot.sound]`）。
- QITNPEA 的 `checkRows_decide` 是**核内求值**，只有 `[propext]`：表 `Bool` 由
  `Dyadic.ble`/`blt` 这些 `decide`-型原语搭成，其 `Int` 比较的 `Decidable` 证明分量
  带 `propext`（探针：`Dyadic.ble`/`blt` 归约恰为 `[propext]`；`Dyadic.isNN ⟨4,0⟩ = true`
  为无公理；纯 `Int` 的 `decide` Bool 检查 `p_raw` 也是 `[propext]`）。
  归约本体是**纯 kernel**：无 `native_decide`、无 `Classical.choice`、无 `Quot.sound`。

---

## 3. 任务 3 —— QITNPEA 实例（4 个模块，互相 import）

| 文件 | 行 | 内容 | import |
|---|---|---|---|
| `lean/Kepler/Nli/Kernels/Qitnpea/QitnpeaTableCore.lean` | 244 | T1：`isqrt`/`isqrt_spec`/`sqrtD`/`sqrtDI`/`qLo`/`qHi`/`qI`（2^-80 表算术） | `Kepler.Interval.Trans`、`Sqrt`、`Kepler.Text.SphereKit`、`PackingAuto20`、`PackingAuto2` |
| `…/QitnpeaTablePoly.lean` | 615 | T2：常量区间、`PiBracket`/`Mm1Bracket`/`Mm2Bracket`、`deltaI`/`deltaX4I`、`lmfunAt`、`dihYAt`+`dihYAt_sound`、`volYLo`/`abI` | `…QitnpeaTableCore` |
| `…/QitnpeaTableRow.lean` | 221 | T3：`rowDih`/`rowL`/`rowS`/`rowD`/`rowComp` + **`rowComp_sound`** | `…QitnpeaTablePoly` |
| `…/QitnpeaTable.lean` | 161 | T4：`tblA`/`tblB`/`checkRow`/`checkRows`/`certA`/`certB`/`checkRows_sound`/`checkRows_decide`/`cornerLB_two`/`cornerLB_two_closed`/`checkTable_decide` | `…QitnpeaTableRow`、`Kepler.Nli.Core.CornerTable`、`Kepler.Text.Gamma4Val` |

（目录用既有 CamelCase 约定 `Qitnpea…`，模块名字与任务里的 `QITNPEATable` 对应；
**namespace 仍是 `QITNPEATable`**，所以 FQN `QITNPEATable.checkRows_decide` 等不变。）

### 3.1 逐字不变 & 唯一改动的证明

机器比对（`logs/signature_check.log`）：`tblA`、`tblB`、`checkRow`、`checkRows`、
`checkRow_sound`、`checkRows_sound`、`checkRows_decide`、`cornerLB_two` 的声明
（去掉证明体）与快照 `T4_table.lean` **逐字符相同**。

T1/T2/T3 的正文（从各 part 的 section 标记到 `end QITNPEATable`）与快照 diff 为
**IDENTICAL**（`diff` 输出为空，仅加头/import/namespace 前言）。

唯一的语义级改动（**证明**，不是陈述）：
`checkRows_sound` 不再逐行调 `checkRow_sound`，而是
```lean
have h' : (certA hbpi hm1 hm2).check tblA && (certB hbpi hm1 hm2).check tblB = true := by
  simpa [checkRows, certA, certB] using h
simpa [certA, certB] using
  Kepler.Nli.cornerLB_two (certA hbpi hm1 hm2) (certB hbpi hm1 hm2) tblA tblB h'
```
即 QITNPEA 真的走通用 API（不是复制粘贴）。另有 1 条 docstring 修正：
`PiBracket` 的「not importable in this checkout」改为按 ERRATA 的现状（见 §7）。

### 3.2 三件公理（island 重建，`logs/island_QitnpeaTable.log`）

```
'QITNPEATable.checkRows_decide' depends on axioms: [propext]
'QITNPEATable.cornerLB_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.rowComp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.dihYAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.sqrtD_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QITNPEATable.cornerLB_two_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`cornerLB_two_closed`（新增，无假设）：
```lean
theorem cornerLB_two_closed :
    (114 : ℝ) / 10000 < rowG4 tblA ∧ (57 : ℝ) / 10000 < rowG4 tblB :=
  cornerLB_two ⟨Kepler.Text.g4v_pi_bounds_d8.1, Kepler.Text.g4v_pi_bounds_d8.2⟩
    Kepler.Text.g4v_mm1_bounds Kepler.Text.g4v_mm2_bounds
```

---

## 4. 任务 4 —— ox3q1h / ZTG 最小用法

**通用部分**（可直接用）：`RowCert`、`checkTable`/`checkTable_sound`（N 行一次判定）、
`cornerLB_two`（两行）、`checkRows_sound`（同证书多行）。
**非通用部分**（各自必须自备）：`rowComp_sound` 那一层的行级可靠性——QITNPEA 的
`rowComp_sound` 是针对它自己的 `solY`/`dihY`/`vol4f` 组合证的；ox3q1h/ZTG 的 γ4 表达式
不同（`ZTGG4Corners`/`Ox3q1hChain*`），必须给各自的「`checkRow` 通过 ⇒ 阈值 < val」引理。

最小配方（以 ZTG 为例，模板见 `QitnpeaTable.lean`）：

```lean
-- 0) 各自的支撑（不是通用层）：ZTG 自己的 γ4 行级引理 + 阈值比较
--    checkRowZ : ℤ → ℤ → List ℤ → Bool        （Dyadic/Int 算术，一个 Bool）
--    checkRowZ_sound : checkRowZ n d r = true → (n:ℝ)/d < ztgVal r   （各自证）

open Kepler.Nli

-- 1) 每角点一个 RowCert（bracket 依赖用参数带进来，与 QITNPEA 同构）
noncomputable def certZ (thrN thrD : ℤ) (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    RowCert where
  check := checkRowZ thrN thrD
  val   := ztgVal
  bound := thrN / thrD
  sound := fun r h => checkRowZ_sound thrN thrD r hbpi hm1 hm2 h

-- 2a) 两角点（与 QITNPEA 形状一致）
theorem ztgCornerLB_pair (hbpi hm1 hm2) :
    (thrA : ℝ) / dA < ztgVal rowA ∧ (thrB : ℝ) / dB < ztgVal rowB :=
  cornerLB_two (certZ thrA dA hbpi hm1 hm2) (certZ thrB dB hbpi hm1 hm2) rowA rowB
    (by decide)          -- ← 唯一的 kernel 判定；公理预期 [propext]（Dyadic/Int 检查）

-- 2b) N 角点（推荐；D1 从「每角点一条义务」降到「一张表一次决定」）
def ztgTable (hbpi hm1 hm2) : List (RowCert × List ℤ) :=
  [(certZ 114 10000 hbpi hm1 hm2, row0), (certZ 57 10000 hbpi hm1 hm2, row1), …]

theorem ztgTable_decide (hbpi hm1 hm2) : checkTable (ztgTable hbpi hm1 hm2) = true := by decide

theorem ztgAllCorners (hbpi hm1 hm2) :
    ∀ p ∈ ztgTable hbpi hm1 hm2, p.1.bound < p.1.val p.2 :=
  checkTable_sound _ (ztgTable_decide hbpi hm1 hm2)
```

要点（本车道实测口径）：

- `check` 必须是**核内可归约的 Bool**（`decide`-型算术、`List.getD`、`Dyadic.blt` 都行；
  `Nat.sqrt`/`Rat`/`Real` 上的 `decide` 不行）。
- 文件头要留 `set_option maxHeartbeats 4000000` / `set_option maxRecDepth 4000000`：
  QITNPEA 的 `decide` 需要它们（本车道 Table 模块 16.3 s / 6.56 GB peak）。
- 命名注意：实例若 `open Kepler.Nli` 又自定义 `checkRows`，同名会遮蔽；QITNPEA 的做法是
  不 open、全部写全名（`Kepler.Nli.checkTable` 等）。
- 若 `check` 走的是 Dyadic/Int 层，`decide` 的公理预期 `[propext]`（实测）；纯 `ℕ` 层的
  `decide` 可以无公理（探针 `probe_list`）。

---

## 5. 任务 5 —— 验证（全部亲跑，日志在 `logs/`）

| 项 | 结果 |
|---|---|
| 基线（T1–T4 合拼，88700aa9 + 4.32.2 pool） | RC=0，0 error，22.02 s，6.52 GB（`base_T_corner.log`） |
| 车道池内 5 模块顺序编译 | 5×RC=0，5×0 error（`final_*.log`） |
| **pristine `88700aa9` + 补丁 + 全新复制池**（`pool2`，9481 olean，symlink 0） | `git apply --check` PASS；apply 后 5×RC=0，5×0 error（`island_*.log`） |
| 三件公理 | 见 §3.2（与快照一致） |
| 无新 `axiom`/`sorry`/`admit`/`native_decide` | 扫描仅命中头注释里的「No `axiom` / `sorry` / …」字样，无声明（`logs/forbidden_scan.log`） |
| 8 条 statement 逐字 | `logs/signature_check.log` = ALL EIGHT STATEMENTS IDENTICAL |
| 主仓 tracked 零改动 | `git status --short --untracked-files=no` 空；`git diff --stat` 空 |
| 车道 lean 并发 | 全程 ≤1 个自己的 lean；起编前查 pressure=1、其它 lean ≤2 |

模块成本（island 重建，`/usr/bin/time -l`）：

```
CornerTable        0.97 s   1.37 GB
QitnpeaTableCore   4.10 s   5.71 GB
QitnpeaTablePoly   4.48 s   5.73 GB
QitnpeaTableRow    4.15 s   5.71 GB
QitnpeaTable      16.32 s   6.56 GB   (含 2 角点 28 个 dihY 槽的 kernel decide)
```

落库顺序（island 协议，单进程逐个）：
`CornerTable` → `QitnpeaTableCore` → `QitnpeaTablePoly` → `QitnpeaTableRow` → `QitnpeaTable`。
lakefile 不需要改：`[[lean_lib]] name = "Kepler"` 的 `globs = ["Kepler.*"]` 自动收录；
默认 4.36 构建（`KeplerText`）不受影响（这些模块不在 TextCapstone 闭包里）。

---

## 6. 通用/非通用边界（写清，避免下一车道误解）

| 组件 | 通用？ | 位置 |
|---|---|---|
| `RowCert` / `checkRows*` / `checkTable*` / `cornerLB_two*` | **通用** | `Kepler.Nli.Core.CornerTable` |
| `isqrt` / `sqrtD` / `sqrtDI` / `qLo` / `qHi` / `qI`（核内可归约算术） | 技术可复用但按 QITNPEA 实例放在 `Qitnpea` 下；ox3q1h/ZTG 若要同一套算术，建议先按 DEF-FIX 章程讨论再上移 | `QitnpeaTableCore` |
| `deltaI`/`deltaX4I`/`lmfunAt`/`dihYAt`/`PI_I`/`abI`/`volYLo` | QITNPEA 特化 | `QitnpeaTablePoly` |
| `rowComp` + **`rowComp_sound`** | QITNPEA 特化（γ4 组合是它的 `vol4f`） | `QitnpeaTableRow` |
| `tblA`/`tblB`/`certA`/`certB`/`checkRows`/三件 | QITNPEA 实例 | `QitnpeaTable` |

---

## 7. ERRATA

1. **快照 `T1_core.lean` 头（探针 §8）的 `Gamma4ValP` 说明作废**：`Kepler.Text.Gamma4Val`
   在 4.32.2 pool 下 `import` RC=0，`g4v_pi_bounds_d8` / `g4v_mm1_bounds` /
   `g4v_mm2_bounds` 三条均标准三（探针 `probe_g4v.lean`）。本次不用 `Gamma4ValP`，并把
   三条括号做成可消去的假设（`cornerLB_two_closed`）。`QitnpeaTablePoly.lean` 里
   `PiBracket` 的 docstring 已按此更正。
2. **`checkRows_decide` 的 `[propext]` 来源**（探针实测）：不是 `decide` 本身，而是表
   `Bool` 里 `Dyadic.ble`/`blt`（`decide` on `Int` 不等式）的 `Decidable` 证明分量。
   归约是纯 kernel，故无 `Classical.choice`/`Quot.sound`。`Dyadic.isNN ⟨4,0⟩ = true`
   为无公理、纯 `Int` 的 `decide` Bool 检查为 `[propext]`、纯 `ℕ` 列表 `decide` 无公理。
3. **`checkRows_sound` 的证明换了路由**（陈述不变）：由「逐行 `checkRow_sound`」改为
   「`certA`/`certB` + 通用 `cornerLB_two`」。这是本任务的**目的**（QITNPEA = 首实例），
   不是规避。
4. **命名**：任务书写的文件名 `Qitnpea/QITNPEATable.lean`，实际用目录既有 CamelCase 约定
   `Qitnpea/QitnpeaTable*.lean`（同目录已有 `Qitnpea12ArctanSeries.lean`）；namespace
   与所有 FQN 仍为 `QITNPEATable.*`，不影响任何下游引用（本模块此前不在主仓，无引用方）。
5. **快照 T4 的 `checkRows` 是 `def`（可计算）**，`checkRows_decide` 用 `by decide`；本车道
   原样保留。新增的 `checkTable_decide` 通过 `← checkRows_eq_checkTable` 复用它，
   **不触发第二次 kernel 判定**（省 ~10 s）。

---

## 8. 限制 / 未做

- 未做 `lake build`、未跑全树、未跑 auto_gate、未跑地图仪器（按 §3/§4）。
- 未接任何锥：`QitnpeaTable` 不被 `Kepler.Final` / `Kepler.TextCapstone` import，
  也未改 `Kepler/Nli/Assembly*`；落库后是否挂到 NLI 债面由编排者裁决。
- 未实测 D1/D5 的新数字（探针的 0.081×/4.9 s 是它的口径）；本车道只报模块成本
  （§5 表）。若要把「一张表 n 角点」的总账刷新进 `docs/nli-campaign.md` §1.4.1/§8.9，
  建议用 `ztgTable` 形状落地后统一实测。
- `checkRows`（单证书多行）在 QITNPEA 无消费者（两角点阈值不同），保留它是因为任务书
  指定 `rows.all check` 形状；真实 N 角点表应走 `checkTable`。

## 9. 建议的 pq 账本行（编排者落库时用；本车道未改 `docs/`）

```
2026-11-28 nli-corner-table-w1: 落 Kepler.Nli.Core.CornerTable（通用 RowCert/checkRows/
checkTable/cornerLB_two，标准三）+ QITNPEA 首实例 4 模块（Core 244/Poly 615/Row 221/
Table 161，+1404 行）。三件公理 = 快照（checkRows_decide [propext]；cornerLB_two /
rowComp_sound 标准三）；新增 cornerLB_two_closed 无假设标准三。island 重建 5×RC=0。
patch sha256 7210631c…；apply-check PASS on 88700aa9。
```
