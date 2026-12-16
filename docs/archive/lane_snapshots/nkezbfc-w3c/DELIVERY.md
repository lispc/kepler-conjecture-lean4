# DELIVERY — wave C-W3c：stepB ¬B 缺口支总装 + 收口

- 车道：`nkezbfc-scout`（stepB 指定车道，W3c 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW3c.lean`（lane 工作副本 `/tmp/nkezbfc-w3c/Kepler/Text/`）
  - Patch：`patch_w3c.diff`（新增 `lean/Kepler/Text/LocalFanStepBW3c.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w3c_final.log`（最终岛编译 + 内嵌 `#check`/`#print axioms`）

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **147**（≤450） |
| 公开定理 | **4** |
| 私有件 | 2（`pW3c_card_EE` / `pW3c_azimCycle`；BW3bII 的对应件是 private） |
| 探针 | 内嵌 `#check` + `#print axioms` 各 4 条 |

```
'Kepler.Text.pW3_propagation'          depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3c_gap_contradiction'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3c_angle_ge_pi_of_gap'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3c_sol_nonneg_of_gap'   depends on axioms: [propext, Classical.choice, Quot.sound]
```

四件均**标准三**。

## 2. 逐字陈述

```
@Kepler.Text.pW3_propagation :
  ∀ {V E FF}, convexLocalFan_p2 V E FF → generic_p2 V E →
    ∀ {v w}, v ∈ V → w ∈ V → v ≠ w →
      azimInFan_p2 (v, rhoNode1_p2 FF v) E < Real.pi →
        affGt {0} {v, w} ⊆ wedgeInFanGt_p2 (v, rhoNode1_p2 FF v) E →
          ∀ x ∈ FF, affGt {0} {v, w} ⊆ wedgeInFanGt_p2 x E

@Kepler.Text.pW3c_gap_contradiction :
  convexLocalFan_p2 V E FF → generic_p2 V E →
  (¬ ∃ v w, v ∈ V ∧ w ∈ V ∧ ∀ e ∈ FF, affGt {0} {v, w} ⊆ wedgeInFanGt_p2 e E) →
  v ∈ V → 3 < V.ncard →
  interiorAngle1_p2 0 FF v < Real.pi →
  (¬ ∀ i < V.ncard, azim 0 v ((rhoNode1_p2 FF)^[1] v) ((rhoNode1_p2 FF)^[i] v) = 0 ∨
      azim … = azim 0 v ((rhoNode1_p2 FF)^[1] v) ((rhoNode1_p2 FF)^[V.ncard - 1] v)) →
  False

@Kepler.Text.pW3c_angle_ge_pi_of_gap :
  （同上，但无 `interiorAngle1 < π` 前提）→ Real.pi ≤ interiorAngle1_p2 0 FF v

@Kepler.Text.pW3c_sol_nonneg_of_gap :
  （同 `pW3c_gap_contradiction` 的完整前提）→ 0 ≤ solLocal_p9 E FF
```

## 3. 路线

1. `pW3_propagation`：对 `x ∈ FF` 用 `pW3c_card_EE`/`pW3c_azimCycle`（本地重证）把
   `azimInFan_p2 x E` 化为 `azim 0 x.1 x.2 (ιx.1)`；`hconv x hx` 给 `≤ π`；
   `by_cases hpi : azim … = π`：是 → `pW3a_affGt_subset_wedge_pi`（W3a）；
   否 → `lt_of_le_of_ne` 得 `< π` → `pW3b_affGt_subset_wedge_lt_pi`（W3b-ii）。
2. `pW3c_gap_contradiction`：`pW1_gap_setup` 取 `(i, w, …, hbase, e, heFF, hebad)`；
   `hvw : v ≠ w` 由 `hgt0 : 0 < azim 0 v (ρv) w` 反证（`w = v ⇒ azim = 0`）；
   `haz` 由 `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9` + `hint`；
   `pW3_propagation … e heFF` 给出 `affGt {0}{v,w} ⊆ wedge e`，与 `hebad` 矛盾。
3. `pW3c_angle_ge_pi_of_gap`：`by_contra` + `not_le` ⇒ `hint`，调 2。
4. `pW3c_sol_nonneg_of_gap`：`False.elim`（2）。

**`hNKE` 之外的槽**：无。四件都不含任何新前提；`hNKE` 完全不在本文件的依赖面
（它只在 WSEWPCH 的 generic 支使用，与本支无关）。

## 4. W4–W6 分段建议与第一波边界（B 支，HOL 2049-2614 = 566 行）

| 波次 | HOL 段 | 行数 | 内容 | Lean 估 |
|---|---|---|---|---|
| **W4**（第一波） | G 2049-2270 | 222 | u 侧：`u ∈ affGt{0,v}{ρv}`（EGHNAVX flat-run 集合包含 @i，需 `bta i = 0`）+ u 侧 telescope（`AFF_GE_EQ_AFF_GE_UNION_p9`）+ u 侧 dart 级包含 | 170-280 |
| **W5a** | H 2271-2405 | 135 | w 侧前半：`ivs u ∈ affGe{0}{v,u}`、`ρu = w`/`ιw = u`、w 侧 telescope 起步 | 165-275 |
| **W5b** | I 2406-2498 | 93 | w 侧后半（telescope 归纳 + `w ∈ affGt{0,v}{ιv}` 的 dart 级用法） | 120-220 |
| **W6** | J+K 2499-2614 | 116 | 收尾 dart（`ρw ∈ affGe{0,w}{v}`）+ 三面角 K（`VOLUME_SOLID_TRIANGLE` / `MEASURABLE_BALL_AFF_GT` / `AZIM_DIVH` / 体积非负 ⇒ `0 ≤ solLocal_p9`） | 150-250 |

- **第一波边界（W4）**：只交 u 侧（HOL 2049-2270），以**条件引理**形式接收
  W2b 的跳跃索引（`bta i = 0 ∧ bta(i+1) = last`）与 `u = vv i` / `w = vv(i+1)`，
  不依赖 W7。输出：`u ∈ affGt{0,v}{ρv}`、u 侧 telescope 等式族、
  u 侧 dart 包含。若实测 >280，拆 W4a（telescope 归纳）/ W4b（点包含 + dart 级）。
- **依赖预案**：整段 B 支依赖 EGHNAVX 的两个 flat-run 合取（W1/W2b 已机器确认
  其前件为 `bta i = 0` / `bta(i+1)=last`）；K 段另需 WAVE_C_STEPB_PLAN 列出的
  `MEASURABLE_BALL_AFF_GT` 本地桥（10-20）与 `NOT_COPLANAR_NOT_COLLINEAR`
  （10-15）——W6 开工前先 `#check` 这两件，别在案发现场造桥。
- W7 总装（三分支）：`¬B` → 本文件的 `pW3c_angle_ge_pi_of_gap` 直接填
  `angle_bound` 槽；`B` → `pW2b_jump_exists` → W2 D/E/F → W4-W6；`ncard=3` →
  `SOL_LOCAL_FAN_POS_CASE3_p9`。

## 5. stepB 账本（W3c 落库后）

- ¬B 半边已封顶：`pC_stepB_of_angle_bound` 的 `angle_bound` 现在可由
  `pW3c_angle_ge_pi_of_gap` 在 `¬B` 分支直接供给（`hint` 取 `not_le` 的形式）。
- 剩余：B 支 u/w 分解（W4-W6，566 HOL） + W7 三分支总装（~100-180）。

## 6. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：最终编译前 `ps` 两次均 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW3bII`（传递 BW3bI/BW3a/…/LA14），
  无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。
