# DELIVERY — lane `la6-points-w8`（POINTS_IN_HAFL_CIRCLE + 链上两件）

## 1. 一句话结论

**`POINTS_IN_HAFL_CIRCLE` 已闭（34 行净增），并顺势闭掉依赖刚解锁的
`CONDS_IN_V_PRIME_NUM` 与 `DETERMINE_FV2`；三件 `#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`，LA6 own-sorry 20 → 17。**
standalone `lake env lean` RC=0，kit 单文件 3 hunks（+103/−6），对收工
HEAD `061059da` 的 `git apply --check` PASS，且 base+kit 与 `Work.lean`
逐字节相同。

## 2. 闭件表

| 件名（statement 逐字冻结） | Lean 行（Work） | HOL | 净增 | axioms |
|---|---|---|---|---|
| `POINTS_IN_HAFL_CIRCLE` | 2904（证明 2914–2949） | local_lemmas1.hl:3894（79 行） | 34 行 | `[propext, Classical.choice, Quot.sound]` |
| `CONDS_IN_V_PRIME_NUM` | 3039（证明 3048–3092） | local_lemmas1.hl:4759（57 行） | 43 行 | 同上 |
| `DETERMINE_FV2` | 3107（证明 3114–3138） | local_lemmas1.hl:4935（~55 行） | 20 行 | 同上 |

- 基线/收工 sorry warning：20 → **17**（`logs/baseline.log` /
  `logs/workcheck_final.log`）；无新 sorry、无 sorry 搬移。
- 三件证明均只消费已绿件：`DETERMINE_FV`（w7 已落库 `dab88283`）、
  `POINT_PRESENTED_IN_RHOND1`、`LOCAL_FAN_ITER_RHO_NODE_IN_V`、
  `LOFA_IMP_DIS_ELMS23`、`LT_CARD_MONO_LOFA`。未消费任何仍-sorry 件。
- 证明骨架见 `Evidence.md` §4。

## 3. COVEX_OF_LOFA_HALF_CIRCLE 侦察（只侦察，未动工）

`COVEX_OF_LOFA_HALF_CIRCLE`（LA6:2951，HOL 3973，677 行）仍 **双重封锁**：

1. **HAFL 上游 5 sorry 未动**：`HAFL_CIRCLE_FORM_LOCAL_FAN`（LA6:2795）
   的 5 个直接前提 —— LA10 `LVDUCXU`(:730)、`LOCALIZE_PRESERVE_FACE`(:486)、
   `DARTS_E_PRIME_GT1_SWITCH`(:651)；LA3 `IMP_FAN_V_PRIME_E_PRIME`(:1763)、
   `ELMS_OF_HYPERMAP_HYP`(:1306)。LA10 共 19 sorry 且无 olean（不可 import）。
2. **MONO_AZIM_AS_BTA_I 三角残量**（HOL 6448，~480 行）：LA35 仅到条件链
   `COVEX_OF_LOFA_HALF_CIRCLE_p35 (hlf) (hsand : covexSandwich_p35)`；
   `covexSandwich_p35`（LA35:28170）是 def，唯一入口
   `covexSandwichOfCore_p35`（LA35:28258）把它归约到逐 dart 的 `hcore`；
   `MONO_AZIM_AS_BTA_I_p35`（LA35:28123）只证抽象单调性，切片波 GATE-B 未闭。
   LA35 该区间 0 sorry 是条件化所致（全文件其余 47 sorry）。

**结论**：等 HAFL 与 LA35 GATE-B 同时收口后再排；本车道不重复。

## 4. 下一个链件（已解锁，未开工）

`CONDS_IN_V_PRIME_NUM2`（LA6:3094，HOL 4816）：依赖已全绿
（`POINT_PRESENTED_IN_RHOND1` w/v 互换、刚闭的 `CONDS_IN_V_PRIME_NUM`
w/v 互换、`CARD_V_TWO_HAFL_CIRCLE`(LA6:2941 已证 `n+n'=|V|`)、
`LOFA_IMP_ITER_RHO_NODE_ID`）。HOL ~40 行；Lean 估 60–90 行（v/w 轨道
与 `ITER_ADD` 对齐）。本轮为控制范围未启动。

## 5. kit 删除面核对

- `kit.diff`：**单文件 3 hunks，+103 / −6**；无 import 改动。
- 删除面恰 6 行（`od -c` 核对）：3 行 `  sorry` + 3 行 statement 末
  `… :=`（新增侧仅 `… := by`，类型逐字未动）。
- statement 冻结：三件 base vs Work 去 ` by` 后逐字节 `cmp` OK
  （sha256 `cd9f7ede…` / `93f5ec2c…` / `bc399fd1…`）。
- `grep '^+' kit.diff | grep -c sorry` = **0**。
- apply-check（收工复核 HEAD `43820313`，工作树 `LocalAuto6.lean` sha256
  `6634a354…` = HEAD blob `eed8b167`）：**PASS**；base+kit 复现 = `Work.lean`
  sha256 `e243d9de…`。

## 6. 预算自报

- 工具调用 ≈ 65 / 120；墙钟 ≈ 10 min / 3 h（02:00 → 02:10）。
- standalone `nice -n 19 lake env lean` 编译 8 次（基线 1、dev 4、
  终版/探针 2、+1），**并发 1**；未用 `lake build`、未用 `auto_gate.sh`、
  未用官方地图仪器。
- 收敛：POINTS 首轮 RC=0；DETERMINE_FV2 首轮 RC=0；CONDS 经 2 轮
  （`h` 遮蔽、∃ 绑定下 `rw` 见证）后 RC=0。2-strike 未触发。
- 主仓 tracked/untracked 零写入（全程只读 + `git apply --check`）。

## 7. 风险

1. **kit 比最小交付多两件**：若只要 POINTS，可只取第一 hunk
   `@@ -2910,8 +2910,42 @@`；另两件为链上刚解锁的净收益，且 axioms 已验。
2. **base 已落库**：开工 HEAD `a66781fa` → 飞行 `dab88283`（w7 DETERMINE_FV）
   → `061059da` → 收工复核 `43820313`（m1a-root-w6）；`LocalAuto6.lean`
   HEAD blob `eed8b167` 自始至终未变（= base），apply-check 在 `061059da`
   与 `43820313` 两次 PASS；若后续又推进该 blob，需按 3 hunks rebase
   （冲突面小）。
3. **`hw` 遮蔽 warning**：`CONDS_IN_V_PRIME_NUM`/`DETERMINE_FV2` 的 statement
   首个 `hw : w ∈ V` 被尾部同名方程遮蔽，证明中由
   `hw ▸ LOCAL_FAN_ITER_RHO_NODE_IN_V` 重建；新增 2 条 unused-variable
   warning，无 RC/axioms 影响；statement 冻结不能改名。
4. **未消费仍-sorry 件**：三件 `#print axioms` 无 `sorryAx`；即使 LA10/LA3
   的 5 件仍 sorry，本 kit 不引入 `sorryAx`。
5. **COVEX/HAFL 硬封锁**：在 LA10 localize 簇（19 sorry）与 LA3 两件收口、
   且 LA35 GATE-B 给出无条件 `covexSandwich_p35` 前，不要排期 COVEX；
   否则只能条件/伪闭。
6. **CONDS2 可接力**：依赖已全绿，建议下一波直接排；注意 v/w 轨道互换后
   `hcol/hsub/hHS`（`INSERT_COMM`）与 `n+n'=|V|` 的模算术，估计 60–90 行。
