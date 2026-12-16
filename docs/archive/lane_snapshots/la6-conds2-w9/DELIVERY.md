# DELIVERY — lane `la6-conds2-w9`（CONDS_IN_V_PRIME_NUM2 + PROVE_THE_SLICE_ASSUMPTION）

## 1. 一句话结论

**`CONDS_IN_V_PRIME_NUM2` 与主链件 `PROVE_THE_SLICE_ASSUMPTION` 双闭**
（+303/−4，单文件 2 hunks），两件 `#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`；LA6 own-sorry **17 → 15**。
standalone `nice -n 19 lake env lean` RC=0，kit 对收工 HEAD `59701272`
（其 `LocalAuto6.lean` blob `e243d9de…` = 开工 base）的 `git apply --check`
PASS，且 base+kit 复现与 `Work.lean` 逐字节相同。

## 2. 闭件表

| 件名（statement 逐字冻结） | Lean 行（Work） | HOL | 净增 | axioms |
|---|---|---|---|---|
| `CONDS_IN_V_PRIME_NUM2` | 3094（证明 3104–3156） | local_lemmas1.hl:4816（~40 行） | +54 / −2 | `[propext, Classical.choice, Quot.sound]` |
| `PROVE_THE_SLICE_ASSUMPTION` | 3498（证明 3503–3748） | local_lemmas1.hl:5647（~180 行） | +249 / −2 | 同上 |

- 基线/收工 sorry warning：**17 → 15**（`logs/baseline.log` /
  `logs/workcheck_final.log`）；`grep '^  sorry$'` 同为 17 → 15；
  无新 sorry、无 sorry 搬移、无新顶层声明（theorem 计数 118 = 118）。
- `CONDS_IN_V_PRIME_NUM2`：消费 w8 已绿的 `CONDS_IN_V_PRIME_NUM`
  （w/v 互换）、`POINT_PRESENTED_IN_RHOND1`、`CARD_V_TWO_HAFL_CIRCLE`、
  `LOCAL_FAN_ITER_RHO_NODE_IN_V`；骨架见 `Evidence.md` §3。
- `PROVE_THE_SLICE_ASSUMPTION`：w3 曾标 “依赖仍 sorry 的
  `AZIM_COND_FOR_COPLAR`（+ HOL KCHMAMG/HKIRPEP 路线）”；实测本轮该件
  **全部依赖已绿**（`AZIM_COND_FOR_COPLAR` 已证；`KCHMAMG`/`HKIRPEP`/
  `CVLF_COLLINEAR_CIRCULAR_LUNAR`/`WEDGE_IN_FAN_LOFA_DETER2`/
  `AFF_SUB_PLANE`/`AFF_GT_*`/`COLL_IN_AFF_GT_*`/`azim_eq_*_iff_alt` 等
  全部 `#print axioms` 为标准三）。按 HOL 的 circular/lunar 双支重写，
  骨架见 `Evidence.md` §4。**未消费任何仍-sorry 件。**

## 3. 主链缺口侦察（只侦察 + 已顺手闭掉可闭件）

`THE_SLICING_INTO_2_LEMMA`（HOL 5580）的 HOL 证明只有两步：
`COVEX_OF_LOFA_HALF_CIRCLE2` + `SUM_INTERIOR_AGL_LEMMA`。当前缺口：

1. **`COVEX_OF_LOFA_HALF_CIRCLE` / `…2`**（LA6:2951/2962，sorry）：
   仍双封锁 ——（a）HAFL 上游 5 件（LA10 `LVDUCXU` /
   `LOCALIZE_PRESERVE_FACE` / `DARTS_E_PRIME_GT1_SWITCH`，LA3
   `IMP_FAN_V_PRIME_E_PRIME` / `ELMS_OF_HYPERMAP_HYP`；LA3 两件本轮
   `#print axioms` 实测含 `sorryAx`，LA10 仍 17 own-sorry 且不可 import）；
   （b）LA35 `MONO_AZIM_AS_BTA_I` 三角残量（GATE-B，w8 结论未变）。
2. **`SUM_INTERIOR_AGL_LEMMA`**（LA6:3231，sorry）：直接消费
   `HAFL_CIRCLE_FORM_LOCAL_FAN2`、`INTERIOR_ANGLE_LEM_SLICING_FAN2`、
   `INTERIOR_AGL_EQ`（均 sorry，根仍是 HF1/HF2）；其余引用件
   （`DETERMINE_FV2`/`CARD_V_TWO_HAFL_CIRCLE`/`CONDS_IN_V_PRIME_NUM(2)`/
   `POINTS_IN_HAFL_CIRCLE`/`DETER_RHO_NODE`/`IVS_RHO_NODE1_DETE`/
   `ITER_CARD_MINUS1_EQ_IVS_RN1`/`LOFA_IMP_ITER_RHO_NODE_ID2`）全绿。
   落地时 HOL `SUM_UNION`/`SUM_EQ` 需本地重证（仓库中仅 PackingAuto24
   private `p24_setSum_union`，不可 import；~30 行）。
3. **`INTERIOR_ANGLE_LEM_SLICING_FAN`/`…2`、`INTERIOR_AGL_EQ`**：根缺口
   分别为 HF2、HF1+HF2、HF1；`DETERMINE_FV2` 已绿。
4. **`EJRCFJD`**：HOL 证明 = `ASSUME_TAC2 PROVE_THE_SLICE_ASSUMPTION`
   + `MATCH_MP_TAC THE_SLICING_INTO_2_LEMMA`。本轮后它只剩
   `THE_SLICING_INTO_2_LEMMA` 一个缺口；THE_SLICING 一绿即近乎一步可闭。
5. **`HAFL_CIRCLE_FORM_LOCAL_FAN/2`**：上游 LA10 3 件 + LA3 2 件，未动。
6. 其余：4 个早期解析巨人（`ARCV_DETER_DIRECTION` 缺
   `NOT_EQ_IMPCOS_ARC`/`COLLINEAR_SCALE_ALL` 等未移植件、
   `ARCV_EQ_IMP_NORMIZE`、`AZIM_AND_ARCV_EQ_IMP_PARA`、`LUNAR_DEFORM_INJ`）、
   `ALL_TO_THE_NONPARALLEL_PART`（形变连续性巨人）无绿依赖路线。

**排期建议**：下一步不要排 THE_SLICING/SUM/COVEX（均被 HF1/HF2 锁死）；
优先 LA10 sweep（`LVDUCXU`/`LOCALIZE_PRESERVE_FACE`/
`DARTS_E_PRIME_GT1_SWITCH`）或 LA3 两件，任一收口后再回 LA6。

## 4. kit 删除面核对

- `kit.diff`：**单文件 2 hunks，+303 / −4**（不含 `---/+++` 头），无 import 改动。
- 删除面恰 4 行：
  - `-      i = 0 ∨ n ≤ i ∧ i < V.ncard :=` → `… := by`
  - `-  sorry`（CONDS2）
  - `-      ¬ Collinear ℝ ({0, z, t} : Set V3) :=` → `… := by`
  - `-  sorry`（PROVE_THE_SLICE_ASSUMPTION）
  即仅被闭件 sorry 行与其 statement 末行 `:=`（逐字冻结，新增侧仅 `:= by`）。
- statement 冻结：base vs Work 提取两件声明文本（去 `by`）逐字相同（脚本核对：
  `FROZEN` / `FROZEN`）。
- `grep '^+' kit.diff | grep -c sorry` = **0**；`grep '^+' | grep -c theorem` = **0**。
- apply-check：`git apply --check -p1 kit.diff` 于主仓（收工 HEAD
  `59701272`，worktree `LocalAuto6.lean` = HEAD blob `e243d9de…`）**PASS**；
  base+kit 重放与 `Work.lean` `cmp` **IDENTICAL**。

## 5. 预算自报

- 工具调用 ≈ 78 / 120；墙钟 ≈ 02:10 → 02:36，约 **26 min / 3 h**。
- standalone `nice -n 19 lake env lean` 编译 11 次（基线 1、dev 8、
  终版 1、axioms 1），**并发 1**；未用 `lake build`、未用 `auto_gate.sh`、
  未用官方地图仪器。
- 收敛：CONDS2 经 3 轮（hpair 方向 ×2、h 遮蔽）；PROVE 经 6 轮
  （`hcl.1`/obtain 清 h、`Coplanar.subset` 同名歧义、set 等式、rw 方向、
  auto-bound v/w 不可命名）。2-strike 未触发。
- 主仓 tracked/untracked 零写入（全程只读 + `git apply --check`）。

## 6. 风险

1. **auto-bound `v`/`w` 不可命名**：`PROVE_THE_SLICE_ASSUMPTION` 的
   `v w` 是 auto-bound implicit，证明体内无法按名字引用；本轮用
   `key _ _ hv hw …` 从假设反推 + `simpa [Set.pair_comm]`。后续改该证明
   时勿尝试写 `v`/`w`（会报 unknown identifier）。
2. **`obtain` 清 hypothesis**：`obtain ⟨…⟩ := h` 会移除 `h`；本轮在
   `hFAN` 提取上踩过一次。需保留时用 `have … := by obtain …; exact …`。
3. **`Coplanar.subset` 同名歧义**：`open Kepler.Geom` 下
   `Coplanar.subset` 会解析到 `_root_.Coplanar`（?m 参数），本轮改为
   `plane_p2` 展开直接构造 `⟨u,v,w,⊆⟩`。
4. **kit 基于新 HEAD**：w8 三件已随 `59701272` 落库，base 即 HEAD blob
   `e243d9de…`；若 `LocalAuto6.lean` 再被别的车道推进到该 blob 之后，
   需按 2 hunks rebase（冲突面仅两处 statement 末行）。
5. **未消费仍-sorry 件**：两件 `#print axioms` 无 `sorryAx`；HF1/HF2 与
   LA3 两件仍 sorry 不影响本 kit。
6. **CONDS2 的 `hw` 遮蔽 warning**：statement 首个 `hw : w ∈ V` 被尾部
   轨道方程遮蔽，证明内用 `hw ▸ LOCAL_FAN_ITER_RHO_NODE_IN_V h hv n`
   重建；statement 冻结不能改名。
