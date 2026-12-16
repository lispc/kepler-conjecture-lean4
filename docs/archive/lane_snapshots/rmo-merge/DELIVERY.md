# DELIVERY — lane `rmo-merge`

**目标**：把 `Kepler.Text.real_model_ox3q1h_merge`（`lean/Kepler/Text/PackingAuto25.lean:9930`，体
`sorry` 在 `:9954`）换成真证明。

**裁决：BLOCKED**（上游是空桩 `ox3q1hP25 : Prop := sorry` + 缺一枚联合不等式；不是工程难点，
是语句级缺件）。**主仓 tracked 文件零改动**，未落任何 patch。

HEAD 基线：`59229e30483f1d7171255528ddeb24d4f8f99a03`（2026-11-06）。
所有机器证据见 `Evidence.md`，原始输出见 `logs/`。

---

## 1. 一行摘要

`#print axioms` 的验收语言对本件**在数学上不可达**：目标陈述的类型里带 `hox : ox3q1hP25`，
而 `ox3q1hP25` 是 `def … : Prop := sorry`；Lean 的 `#print axioms` 会**穿过类型**展开该 def
并报出 `sorryAx`。实测对照：同形状但 def 体 sorry-free 的假设类型 ⇒ `does not depend on any
axioms`；def 体是 `sorry` 的假设类型 ⇒ `[sorryAx]`。所以**即使写出完全无 `sorry` 的证明体、
且一次都不碰 `hox`，本件的 `#print axioms` 也仍然是**
`[propext, sorryAx, Classical.choice, Quot.sound]`。

第二条独立堵点：HOL 证明的真正承重步 `Merge_ineq.ox3q1h_merge`（13 变量联合不等式，
`reference/flyspeck/text_formalization/nonlinear/merge_ineq.hl:536-575`）在 Lean 树里**没有对应语句**：
`hox` 是不透明 Prop（无合取结构、无消去子）；`pack_nonlinear_non_ox3q1h` 的 81 条 bank 经机器普查
**全部是 6 变量单胞不等式**（0 条 >6 变量、0 条 ≥2 个 `gamma4fgcy`）；全树也没有任何 13 变量 /
4×`gamma4fgcy` 的联合语句。

第三条（辅助量化）：把库里**所有**适用于该构型的单胞下界（`real_model_gamma_qu` / `gaz4` / `gaz6` /
`gamma_qx` / `a_spine5`）在方位角单纯形上取最优，最坏情形总和仍 **−0.0171 < 0**；差的那 0.017
正是联合证书的内容，不能用单胞 bank 拼出来。

---

## 2. 机器证据（决定性，均可复跑）

### R1（决定性）验收语言不可达

| 探针 | 内容 | `#print axioms` 实测 |
|---|---|---|
| `probe1.lean` | `theorem probe_hyp_only (h : ox3q1hP25) : True := trivial` | `[sorryAx]` |
| `probe1.lean` | 现目标 `real_model_ox3q1h_merge` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `probe2.lean` | 对照：`def probeCleanProp : Prop := ∀ n, n = n`（sorry-free）+ 同形假设 | `does not depend on any axioms` |
| `probe2.lean` | 对照：`def probeDirtyProp : Prop := sorry` + 同形假设 | `[sorryAx]` |
| `probe4.lean` | `ox3q1hP25` 本体 | `[sorryAx]` |
| `probe5.lean` | `#print ox3q1hP25` | `def … : Prop := sorry` |

结论：`sorryAx` 的来源不是证明体，而是**陈述类型**。要满足验收，必须先让 `ox3q1hP25` 有
sorry-free 的本体（DEF-FIX + 证书），这与工单「绝对不要碰 `ox3q1hP25`」直接冲突。
（本车道遵守工单，未碰。）

### R2（独立）HOL 承重不等式在 Lean 无语句

- HOL 目标的证明体在 `lean/scripts/packing/OXLZLEZ3.hl:6099-6239`，其中
  `INTRO_TAC Merge_ineq.ox3q1h_merge []`（`:6195`）是唯一把四项 gg 变成符号不等式的一步。
- 该不等式本体：`reference/flyspeck/text_formalization/nonlinear/merge_ineq.hl:536-575`，
  形如 `ox3q1h ==> ∀ y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14, <盒约束> ==>
  (dih_y + dih_y + dih_y + dih_y = 2π) ==> γ/2 + beta_bump_force_y + γ + γ + γ > 0`
  —— **13 变量 + 角和解约束**，由 230 条 `OXLZLEZ 6346351218 i n`（`ineqdata3q1h.hl` 46 record × 5 支）
  经 `partial_merge` 合并而来（`merge_ineq.hl:23,30-31,92`）。
- Lean 侧：无 `ox3q1h_merge` / `ox3q1hMerge` 声明；`ox3q1hP25` 为不透明 Prop（`#print` 只出 `sorry`），
  因此 `hox` 无法投影出任何不等式；81 条 `bank_*` 普查全部 6 变量单胞（`logs/bank_census.out`）；
  全树扫描「≥4 个 `gamma4fgcy` 或 ≥4 个 `dihY` 的语句」只命中 Γ4 角点 kit 与 capstone 接线件，
  没有联合 4-quarter 语句。

### R3（辅助量化）单胞 bank 的缺口

`logs/percell_bound_gap.out`：在 `0.606 ≤ a`、`a < 2.8`、`Σa = 2π` 的可行域上，
`F(a0) + 3·G(a_q)` 的最小值 = **−0.017100**（`a0 = 2.0572`，三季度各 `1.4087`），
其中 `G = max(−0.0057, −0.0659+0.042a, −0.0142852+0.00609451a)`、`F = max(0, 0.0560305−0.0445813·a0)`
全部来自**已验标准三**的在库引理。即：现有单胞材料最多只能给到 −0.0171，闭合必须靠联合证书。

---

## 3. 侦察复核结果（引用全对，但漏了承重件）

侦察给的 13 个 Lean 引用**行号全部正确**，且 `#print axioms` 实测**全部 = 标准三**
（`c_4_azim_mcell_dih_y` 8749 / `GG_MCELL_QUARTER` 9115 / `GG_MCELL_BETA` 9162 / `MCELL4_DOMAIN` 8982 /
`real_model_sum_azim` 9811 / `LEAF_RANK_PERIODIC` 2700 / `periodic_sum` PA3:493 / `real_periodic_data` 7889 /
`s_leaf` 391 / `gg_mcell` 397 / `azim_mcell` 404 / `leaf_rank` 431 / `pack_nonlinear_non_ox3q1h` PA21:968）。

**但侦察漏了 HOL 的第 17 个引用 `Merge_ineq.ox3q1h_merge`，并把它误当作可以由 `hox` 免费获得。**
这正是本件的唯一缺口，见 ERRATA-2。

---

## 4. 解封需要做什么（给编排者，按依赖序）

1. **DEF-FIX（语句级）**：把 `ox3q1hP25` 从 `def … : Prop := sorry` 改为显式合取
   —— 源在 `reference/flyspeck/text_formalization/nonlinear/ineqdata3q1h.hl`（46 record × 5 支 = 230 条），
   构造法见 `merge_ineq.hl:78-92`（`ox n i` / `ox_conj n` / `ox3q1h_term`）。用户已冻结，需放行。
2. **证书**：证 230 条（或至少证 `partial_merge` / `ox3q1h_merge` 的 Lean 对应语句）。
   一条 `ox3q1h_merge` 就够本件用：13 变量 + `dihY` 四角和 = 2π 的前件。
3. 之后本件才是侦察预估的 ~150 行装配：
   `n = 4`（`hsize.2` + 大合取首项）→ `periodic_sum` 化四项和 → `GG_MCELL_BETA`(i) +
   `GG_MCELL_QUARTER`(i+1,i+2,i+3) → 盒约束由 `MCELL4_DOMAIN` + 大合取供 →
   角和解由 `c_4_azim_mcell_dih_y` + `real_model_sum_azim` 供 → 代入 merge 不等式。

在 (1)(2) 之前，任何"证明"只能是：编造不等式（违禁）／用 `False.elim` 造假（违禁）／
把 `ox3q1hP25` 改成 `True` 类占位（假桩，违禁）。故本车道止损。

---

## 5. 产物

`~/c17_backup/lane_snapshots/rmo-merge/`

| 文件 | 说明 |
|---|---|
| `patch.diff` | **0 字节**（无代码改动）。空补丁 `git apply --check` 返回 `RC=128 No valid patches in input`；加 `--allow-empty` 返回 `RC=0`。 |
| `patch.empty.diff` | 同上（0 字节，供 `--allow-empty` 通道） |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 机器证据全文 |
| `probe1..5.lean` | 可复跑探针（`lake env lean` 单文件，RC 全 0） |
| `logs/probe1..5.log` | 探针原始输出（含每条 `#print axioms`） |
| `logs/bank_census.{py,out}` | 81 条 bank 普查 |
| `logs/percell_bound_gap.{py,out}` | 单胞下界缺口量化 |
| `logs/greps.txt` | 缺件 grep 证据（含 `Oxl_def.hl` 不在仓内） |
| `logs/hol_target_OXLZLEZ3_6099-6239.hl.txt` | HOL 目标证明原文 |
| `logs/hol_ox3q1h_merge_merge_ineq_536-575.hl.txt` | HOL 联合不等式原文 |
| `logs/lean_target_span_9929-9954.txt` | Lean 目标冻结陈述原文 |

## 6. 纪律

- 全程只在 `/tmp/rmo-merge/` 与快照目录写文件；主仓 tracked 文件零改动
  （`git status --porcelain` 仅剩**进场前既有**的 `lean/Kepler/Text/LocalConcl.lean` 修改，
  diff md5 `4cbbb11e74e41c7db008e0dd5a6d4f6c`，与本车道无关，未触碰）。
- 只跑独立 `nice -n 19 lake env lean <单文件>`，串行（并发 1），5 次全部 RC=0 / 0 error。
- 未跑 `lake build`、`scripts/auto_gate.sh`、`e2e_reach_map` / `global_reach_map` / `orphan_histogram`；未 `git commit`。
- 未引入、未建议 `axiom` / `sorry` / `admit` / `native_decide`；未改任何陈述；未碰 `certifiedIneqHolds_pilot`；未碰 `ox3q1hP25`。

## 7. ERRATA

1. **ERRATA（行号，轻微）**：HOL 目标证明实际止于 `OXLZLEZ3.hl:6239`（`:6238` 为 `]);;`，
   `:6239` 为 `(* }}} *)`），侦察写 `:6099-6240` 多算 1 行（6240 为空行）。不影响任何结论。
2. **ERRATA（承重，重要）**：侦察说"16 个 Lean 引用全部已真证"并宣称 `hox` 只是假设参数。
   **机器证据反驳**：HOL 证明在 `:6195` 调用 `Merge_ineq.ox3q1h_merge`，而 Lean 侧该语句不存在；
   `hox : ox3q1hP25` 是不透明 Prop（`#print` 只出 `sorry`），不可消去。`hox` 不是"无需触碰的参数"，
   它是本件唯一的数学内容来源，且当前为空。
3. **ERRATA（记账，佐证）**：`ox3q1hP25` docstring 写 HOL 源 `Oxl_def.hl` —— 该文件**不在仓内**；
   真源 `reference/flyspeck/text_formalization/nonlinear/ineqdata3q1h.hl` + `…/merge_ineq.hl` 在仓内。
   与 `docs/priority-queue.md:205` ⑤ 的既有 ERRATA 一致，本车道以 `ls`/`find` 复核确认。
