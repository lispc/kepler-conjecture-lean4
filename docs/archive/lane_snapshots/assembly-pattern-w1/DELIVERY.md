# DELIVERY — lane `assembly-pattern-w1` (Lean 4.36 Wave 1-C)

- 基线 HEAD：`8de76453`（主工具链 4.32.2；主仓 tracked 零改动，未 commit/push）
- 车道工作目录：`/tmp/assembly-pattern-w1/`
- 快照：`~/c17_backup/lane_snapshots/assembly-pattern-w1/`
- 日期：2026-11-26

## 0. 一句话结论

`lean/Kepler/Assembly.lean` 的三处 `Equiv.ofBijective_apply` 重写在 **4.36 实测 3/3 失败**
（`simp only [Equiv.ofBijective_apply]` 变成 unused simp arg，紧随其后的 `rw [coe_toFinset]`
报 `motive is not type correct`）。已按 09/12 样板改写三处 proof body（**陈述逐字未动**），
4.32 直编 RC=0 / `error:`=0 / 33.2–33.7 s / 9.50 GB（与基线同为 33.7 s / 9.49 GB），
`#print axioms` 与基线**逐字节一致**（585 native_decide + 标准三，零 `sorryAx`）。
4.36 侧为 **fragment 级**证据（探针 RC=0），**不是全模块**：全模块 4.36 直编在
`Assembly.lean:27 import Kepler.NliBanks16` 快速失败（该 olean 不在 4.36 池，43 个 import 中仅 5 个有 4.36 olean）。

## 1. 测量（先测，未投机改）

探针 `/tmp/assembly-pattern-w1/probes/AssemblyFragment.lean`：逐字复刻
`evalEdgeHypermapOfFan` / `evalNodeHypermapOfFan` / `evalFaceHypermapOfFan` 三个 `have hif` 块
（含 `show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b) …) d = _` 与
`if d ∈ dart1OfFan V E` 分支形态），import `Kepler.Text.Fan` + `Kepler.Text.PlanarityComponent`
（二者 4.36 olean 在 `/tmp/lean436-blockers-w1/pool436candidate`）。

| 工具链 | RC | error | 备注 |
|---|---|---|---|
| 4.32.2（主仓 LP） | 0 | 0 | 探针忠实（1.74 s / 2.48 GB） |
| 4.36.0（pool436candidate） | **1** | **6**（3×unused-simp 警告 + 3×rw 失败） | 9.56 s / 2.66 GB |

4.36 的三处失败形态完全一致（探针行号 42 / 57 / 73，对应 Assembly 3693 / 3707 / 3722 的下一行 `rw`）：

```
AssemblyFragment.lean:40:15: warning: This simp argument is unused: Equiv.ofBijective_apply
AssemblyFragment.lean:42:8: error: Tactic `rewrite` failed: motive is not type correct:
  fun _a => (Equiv.ofBijective (fun a => if a ∈ _a then eFanPair V E a else a) ⋯) d = …
```

即：`simp only [Equiv.ofBijective_apply]` 不再点燃 ⇒ `Equiv.ofBijective … ⋯` 头未被归约
⇒ 紧随的 `rw [(finite_dart1_fan hfan).coe_toFinset]` motive 不 type correct。
4.36 打印的相关声明（`logs/probe436fix.log`）：

```
@Equiv.ofBijective_apply : ∀ {α β} (f : α → β) (hf : Function.Bijective f) (a : α),
  (Equiv.ofBijective f hf) a = f a
@[implicit_reducible] def Equiv.ofBijective : … (f : α → β) → Function.Bijective f → α ≃ β
```

结论：**4.36 需要修**（与 MIGRATION 的“同模式存量”判断一致，且首次拿到实测）。

## 2. 修复（仅 proof body；陈述零改动）

`patch.diff`（+36 / −18，1 文件）改三处：Assembly.lean 原地行号 3688/3710/3730 的 `have hif` 块。

每处统一配方（与 `09-fan-compat.diff` / `12-planaritycomponent-436.diff` 同）：

1. `have hs : ↑(hypermapOfFan x V E hfan).darts = dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset`
2. `have hset_{e,n,f} : Set.BijOn (e/n/fFanPair …) (dart1OfFan V E) (dart1OfFan V E)`（三件构造与 `Fan.hypermapOfFan` 内部同款）
3. `have hmem : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := by rw [hs]; exact hd`
4. `show extendPerm (hypermapOfFan x V E hfan).darts (e/n/fFanPair …) (bijOn_res hs hset_…) d = _`
5. `rw [apply_extendPerm_of_mem hmem, if_pos hd]`

依赖的 `apply_extendPerm_of_mem` / `bijOn_res` 在 **HEAD 的 `lean/Kepler/Text/Fan.lean` 已存在**
（1180/1188/1137 行），本车道**不需要动 Fan.lean**。

- 保留的旧形态（三个定理尾部 `rw [hif, if_pos hd]`、`show (d.2, inverseSigmaFan …) = _`、
  `rw [inverse_sigma_fan_eq_inverse1 … (by rw [pairSetComm]; exact hd)]`）未改。
- **陈述零改动**：三处 `have hif : … = if d ∈ dart1OfFan V E then … else d` 与三个 `private theorem`
  的签名逐字相同；未走 SF 通道（无需）。
- 禁用面零触碰：无新增 axiom/sorry/admit/native_decide；未调 maxHeartbeats/maxRecDepth。

`git apply --check` 对主仓 HEAD `8de76453`：**PASS**（主仓 `git status` 仍空）。
车道期间主仓 HEAD 前移到 `f9ba8cba`（3 笔 docs-only commit）；`git show HEAD:lean/Kepler/Assembly.lean`
sha256 = `3816185c2d14748b309d1e4d65c10ab2294e292136ff2fac9563196272a44fad`，与 `8de76453`
**完全相同**（基线与车道副本同 hash），`git apply --check` 在 `f9ba8cba` 再次 PASS。

## 3. 4.32 验证（全模块直编，允许且必需）

在 `/tmp/assembly-pattern-w1/repo`（lean/ 的 rsync 副本，排除 .lake/.git；主仓 `.lake` 只读）
用 4.32.2 + `-R repo -o /tmp/assembly-pattern-w1/pool/Kepler/Assembly.olean` 直编：

| 对象 | RC | `error:` | wall | peak RSS |
|---|---|---|---|---|
| 候选（patched）run1 | 0 | 0 | 42.64 s | 9,459,728,384 B (9.46 GB) |
| 候选（patched）run2 | 0 | 0 | **33.20 s** | 9,495,478,272 B (9.50 GB) |
| 基线（HEAD 原件） | 0 | 0 | **33.71 s** | 9,485,877,248 B (9.49 GB) |

run1 的 42.6 s 是冷缓存噪声（同一二进制同一命令 run2 33.2 s）；CPU user time 128.06 s / 123.66 s
vs 基线 124.96 s。⇒ 单调不恶化：RSS +0.1%，wall 在噪声内。

候选 olean：`/tmp/assembly-pattern-w1/pool/Kepler/Assembly.olean`
sha256 `ec43bfde…f5351`，12,770,672 B（基线 `a98361d8…de0c`，12,764,936 B）；
`strings` 内含 `apply_extendPerm_of_mem`（基线 0 次）⇒ 候选探针确实加载了新 olean。

## 4. 公理对照（baseline olean vs 候选 olean，三路 + 两条加强）

探针 `/tmp/assembly-pattern-w1/probes/AxiomCompare.lean`，两次仅差 LEAN_PATH 首项
（主仓 `.lake/build/lib/lean` vs 车道 pool）。输出 **逐字节一致**
（`diff` 空，记为 `AXIOM_OUTPUT_IDENTICAL`）：

```
'Kepler.Text.avoids_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.finish_avoids_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.continuous_set_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.hypermapOfFanNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.assembly' depends on axioms: [propext, Classical.choice, Quot.sound,
   … 585 条 Kepler.Graphs.*_native.native_decide.ax_1_1 …]
```

- 计数：`native_decide.ax` **585**；`sorryAx` **0**（两路都 0）。
- `hypermapOfFanNeg`（Assembly.lean:4140）是消费三处 patched 私有件的公开定理，标准三。
- `assembly` 为装配脊柱根面：标准三 + 585 地基，与基线完全相同（无新增信任面）。

## 5. 4.36 验证（fragment 级，非全模块）

- **fragment**：`probes/AssemblyFragmentFix.lean`（同三目标 + 修复配方，陈述逐字同 Assembly）
  4.36 RC=**0**，`error:`=0（1.63 s / 2.66 GB；仅 `if_pos` 已弃用警告 7 处，warning-only）。
  同文件在 4.32 也 RC=0（1.71 s / 2.48 GB）⇒ 配方双工具链自洽。
- **全模块 4.36 直编（只跑一次，快速失败）**：RC=1，2.34 s，
  `repo/lean/Kepler/Assembly.lean:27:0: error: object file
  '/tmp/lean436-blockers-w1/pool436candidate/Kepler/NliBanks16.olean' of module Kepler.NliBanks16 does not exist`。
  即**第一个缺失 import = `Kepler.NliBanks16`**（43 个真 import 中只有 5 个有 4.36 olean：
  `Kepler.Statement`、`Kepler.Text.Fan`、`Kepler.Text.PackingAuto2`、`Kepler.Text.Hypermap`、
  `Kepler.Assembly.GoodListDefs`；其余 38 个缺）。未绕、未造桩。

## 6. 全树同模式清单（只读 census）

`inventory.tsv`：`git grep "Equiv.ofBijective_apply"` 命中 **23 文件 / 80 处**，逐处给出
`file / line / decl（命名空间限定）/ decl_line / pool436_olean / recipe / in_comment / snippet`。

- 80 处 **全部在代码**（in_comment=no），无注释误命中。
- `recipe` 分类：`v4-unfold-simp-unfold` **39**、`extendPerm-inline` **30**、`other` **11**。
  - `v4-unfold-simp-unfold` = 与 Assembly 三处同配方（`unfold …extendPerm` → `simp only [Equiv.ofBijective_apply]` → `unfold …res`），Wave 2 优先按 09/12 配方批量处理。
  - `extendPerm-inline` = 单个 `simp only [extendPerm, Equiv.ofBijective_apply, …res, if_true/if_false]`（如 `TameLp.hypermapOfList`、`TameList67.hypermapOfListG`），与 Fan.lean 已修的 `comp_eq_one` 同型。
  - `other` = `simpa [σ, Equiv.ofBijective_apply]`（`PackingAuto14` 11 处，`Fin 3` 置换，非 hypermap 品）。
- **4.36 olean 覆盖：23 个模块里 0 个有 olean**（pool436candidate 的 35 个 Text olean
  与这 23 个模块零交集）⇒ 这批存量在 4.36 侧全部尚不可模块级验证。

## 7. 未决 / 边界（如实标注）

- **UNRESOLVED（限定）**：4.36 下 `Kepler.Assembly` **全模块**不可编译（38/43 import 缺 olean），
  因此“三处修复在 4.36 全模块上下文”（尤其 Assembly 的两个实例盾
  `attribute [-instance] Kepler.Text.dartDecEq3`、`attribute [local instance 0] dartDecEq2`
  与 4.36 实例解析的交互）**未实测**；现有 4.36 证据仅到 fragment 级（不含实例盾）。
  适用范围：当前 4.36 依赖集 + 当前 pool436candidate。
- `if_pos` 在 4.36 已弃用（建议 `ite_eq_left`），仅警告；未替换以保 4.32 兼容
  （Assembly 原有 `rw [hif, if_pos hd]` 也是同一弃用面）。
- 车道 pool 复制自主仓 `.lake` 后 `find -type l` 有 **1 条继承符号链接**
  `Kepler/LP/W6Align/W6Align -> …/Kepler/LP/W6Align`（2026-11-19 事故遗留，主仓 `.lake` 内仍在，
  非本车道产生）；已从车道 pool 删除，pool 现 0 symlink。**主仓该链接未动**（只读纪律），
  建议编排者清理并复查。
- 未跑任何禁止项：无 `lake build`、无 `auto_gate.sh`、无地图仪器、无 `lake update`、
  无 subagent、无联网；并发 lean 恒 ≤1（guard_wait 每次通过）。
