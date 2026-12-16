# DELIVERY — wave C-W2（D+E+F）：跳跃索引的中间角、Σ 坍缩、F 分支

- 车道：`nkezbfc-scout`（stepB 指定车道，W2 批）；主仓 HEAD `c4b89500`（W1 落库前）；
  **主仓零改动**，只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW2.lean`（lane 工作副本 `/tmp/nkezbfc-w2/Kepler/Text/`）
  - Patch：`patch_w2.diff`（新增 `lean/Kepler/Text/LocalFanStepBW2.lean`；
    `git apply --check` OK，空树应用逐字节相同）
  - 日志：`logs/w2a8.log`（最终岛编译 + 3 条探针）

## 0. 接口修正（必读）

**D 的索引不是 W1 `pW1_gap_setup` 的缺口索引。** HOL 的证明锚（`NKEZBFC.hl:1877-1953`）先证

> `∃ i < k-1, bta i = 0 ∧ bta (i+1) = bta (k-1)`（“跳跃索引”）

再用 EGHNAVX 的两条 flat-run 合取得到 `j ≠ 0,i,i+1` 的 `interior(vv j) = π`。
W1 的缺口索引满足 `0 < bta i < bta(k-1)`，flat-run 前件为假，**不能**用于 D。
因此本件把 D/E/F 写成**跳跃索引**版本：

- **B 支**（全 0/全 last）证跳跃索引存在（W2b 或 W7 的小件），再实例化 D/E/F；
- **¬B 缺口支**不使用 D（它走 W1 的 C + W3–W6 的弦矛盾）。

`pW1_gap_setup` 的形状不变（W1 已落库）；本件不修改它。

## 1. 件数 / 行数

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **192**（≤450） |
| 公开定理 | **3** |
| 探针 | 3 条 `#print axioms` |

三件：

1. `pW2_interior_eq_pi`（**D**）：`hk : V.ncard = k`、`3<k`、`i<k-1`、`0<i`、
   `bta i=0`、`bta(i+1)=bta(k-1)` ⇒ `∀ j, 0<j → j<k → j≠i → j≠i+1 →
   interiorAngle1_p2 0 FF (vv j) = π`。
2. `pW2_sum_collapse`（**E**）：由 D 得
   `setSum V (interior−π) = setSum {v, vv i, vv(i+1)} (interior−π)`。
3. `pW2_some_ge_pi_nonneg`（**F**）：若 `∃ x ∈ {v,u,w}, π ≤ interior x`，则
   `0 ≤ solLocal_p9 E FF`（`SOL_LOFA` + 坍缩 + 三点下界 `-2π`）。

## 2. 岛编译 RC

```bash
cd lean
nice -n 19 lake env lean -R /tmp/nkezbfc-w2 \
  -o /tmp/nkezbfc-w2/build/Kepler/Text/LocalFanStepBW2.olean \
  /tmp/nkezbfc-w2/Kepler/Text/LocalFanStepBW2.lean
```

**RC=0**（编译前池内 `bin/lean` = 0；零 error / 零 warning）。

## 3. axioms 输出（逐字）

```
'Kepler.Text.pW2_interior_eq_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW2_sum_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW2_some_ge_pi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

三件均 **标准三**。

## 4. 与后续波次的接线

- **跳跃索引存在性**（B 支，HOL 1877-1884）：`B`（全 0/全 last）⇒ 要么全 `bta=0`
  （则 `interior v = 0`，与 `INTERIOR_ANGLE1_POS` 矛盾），要么存在跳跃索引
  `i<k-1` 且 `bta i=0, bta(i+1)=last`。这是 W2b（或 W7）的小件；本件假设它已给出。
- **¬B 缺口支**：W1 的 `pW1_gap_setup` 给出缺口索引 `i`、弦端点 `vv i`、基 dart 包含、
  坏 dart `e`；W3–W6 对 `e` 做 u/w 侧并集分解，最终由 `¬chord` 矛盾收口。
- **W7 总装**：`by_cases B`；`¬B` → `pW1_gap_setup` → W3–W6；`B` →
  （跳跃索引存在）→ `pW2_interior_eq_pi` → `pW2_sum_collapse` →
  `by_cases (∃x∈s, π≤interior)`：是 → `pW2_some_ge_pi_nonneg`；否 →
  三点全 <π（W3–W6 的几何 / 或另一支）；`V.ncard=3` → `SOL_LOCAL_FAN_POS_CASE3_p9`。

## 5. 闸门自查

- 禁词（code lines）：`sorry`/`admit`/`native_decide` **NONE**；`axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 检查 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW1`（W1，传递 C0/LA14），无直接 LA7 import。
