# DELIVERY — wave C-W1（B 段 + C 段）：stepB 缺口支设置

- 车道：`nkezbfc-scout`（stepB 指定车道，W1 批）；主仓 HEAD `c4b89500`；**主仓零改动**，只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW1.lean`（lane 工作副本 `/tmp/nkezbfc-w1b/Kepler/Text/`）
  - Patch：`patch.diff`（新增 `lean/Kepler/Text/LocalFanStepBW1.lean`；`git apply --check` OK，
    空树应用逐字节相同）
  - 日志：`logs/w1h.log`（最终岛编译 + 4 条探针）

## 1. 件数 / 行数

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **199**（≤315 预算） |
| 公开定理 | **4** |
| 探针 | 4 条 `#print axioms` |

四件：

1. `pW1_gap_index`：EGHNAVX + `¬B` ⇒ `∃ i < k-1, 0 < bta i < bta(k-1)`（B 段核心）。
2. `pW1_azim_last`：`azim 0 v (ρv) (ιv) = bta(k-1)`（HOL NKEZBFC.hl:1864）。
3. `pW1_base_incl`：基 dart 切片包含 `affGt {0}{v,w} ⊆ wedgeInFanGt_p2 (v,ρv) E`
   （HOL:1832-1860，C 段核心）。
4. `pW1_gap_setup`：缺口支汇总——`¬B` + 违反点 `v`（`interior<π`）+ `3<ncard` ⇒
   `∃ i w, 0<i ∧ i<ncard ∧ w=ρ^[i]v ∧ 0<azim 0 v (ρv) w < azim 0 v (ρv) ιv ∧
    基 dart 包含 ∧ (∃ e∈FF, ¬包含)`（坏 dart 由 `¬chord` 给出）。

## 2. 岛编译 RC

```bash
cd lean
nice -n 19 lake env lean -R /tmp/nkezbfc-w1b \
  -o /tmp/nkezbfc-w1b/build/Kepler/Text/LocalFanStepBW1.olean \
  /tmp/nkezbfc-w1b/Kepler/Text/LocalFanStepBW1.lean
```

**RC=0**（编译前池内 `bin/lean` = 0；零 error / 零 warning）。

## 3. axioms 输出（逐字）

```
'Kepler.Text.pW1_gap_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW1_base_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW1_azim_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW1_gap_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
```

四件均 **标准三**。

## 4. W1 边界（按用户授权：缺口支完成 + B 支挂起）

- **已完成（B 段缺口支 + C 段）**：轨道/方位定义、EGHNAVX 单调性/非负性、
  `¬B` 缺口索引、`0<i`、基 dart 切片包含、`¬chord` 坏 dart 提取。
- **B 支（`B := ∀i<k, bta i=0 ∨ bta i=last`）未收口，且探查结论比预估更重**：
  EGHNAVX 的 flat-run 合取给出的是**其它点**（`vv j`, `j≠0`）的 `interior = π`，
  不是违反点 `v` 本身；因此 B 支不能靠「bta 0 / bta 1 的短矛盾」收口，而是需要
  **同一套三点求和 + 三面角（K 块）机制**。⇒ B 支应并入 W7 总装
  （`by_cases B`：B 支走求和坍缩 + 三面角；¬B 支走 `pW1_gap_setup`），
  不是独立的 20–40 行引理。
- `pW1_gap_setup` 显式带 `hB : ¬B` 与 `hk4 : 3 < V.ncard` 两个假设；W7 负责
  k=3 分支（`SOL_LOCAL_FAN_POS_CASE3_p9`）与 B 支。

## 5. 与后续波次的接线

- **W2（D+E+F）**：在 `pW1_gap_setup` 的输出上——中间点 `interior=π`（D）、
  三点集 `s={v,u,w}` 与 Σ 坍缩（E）、`s` 中有点 ≥π 的情形（F）。
- **W3–W6**：对 `pW1_gap_setup` 的坏 dart `e` 做 u/w 侧并集分解。
- **W7**：`by_cases hB`；`¬B` → `pW1_gap_setup` → W2–W6；`B` → 求和坍缩 + 三面角；
  `V.ncard = 3` → `SOL_LOCAL_FAN_POS_CASE3_p9`。最终 `pC_stepB` 三分支。

## 6. 闸门自查

- 禁词（code lines）：`sorry`/`admit`/`native_decide` **NONE**；`axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 检查 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepB`（C0；C0 只 import LA14），无直接 LA7 import。
