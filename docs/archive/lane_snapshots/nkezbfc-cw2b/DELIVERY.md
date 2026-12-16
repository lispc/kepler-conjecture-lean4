# DELIVERY — wave C-W2b：B 支跳跃索引存在性

- 车道：`nkezbfc-scout`（stepB 指定车道，W2b 批）；主仓 HEAD `c4b89500`；**主仓零改动**，只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW2b.lean`（lane 工作副本 `/tmp/nkezbfc-w2b/Kepler/Text/`）
  - Patch：`patch_w2b.diff`（新增 `lean/Kepler/Text/LocalFanStepBW2b.lean`；
    `git apply --check` OK，空树应用逐字节相同）
  - 日志：`logs/w2b2.log`（岛编译 + 探针）

## 1. 函数依赖（对着 HOL NKEZBFC.hl:1877-1884 逐项列）

| 依赖 | 作用 |
|---|---|
| `convexLocalFan_p2 V E FF` | 取 `INTERIOR_ANGLE1_POS`；`pW1_azim_last` 的 `interior v = bta(k-1)` |
| `v ∈ V` | 同上 |
| `V.ncard = k`、`3 < k` | 归纳/算术；`k-1 < k` |
| `hiter : ∀i, ρ^[i]v = vv i` | `bta 0` 退化 + `pW1_azim_last` |
| `hbta : ∀i, azim 0 v (vv 1) (vv i) = bta i` | 同上 |
| **`B : ∀i<k, bta i = 0 ∨ bta i = bta(k-1)`** | B 支假设：归纳步的二分 |
| **不使用** `interior v < π` | 矛盾来自 `interior v = bta(k-1) > 0` vs 全零 |

结论：`∃ i, i < k-1 ∧ bta i = 0 ∧ bta (i+1) = bta (k-1)`。

**陈述自查（¬B 下为假）**：缺口索引满足 `0 < bta i < bta(k-1)`，不满足 flat-run 前件，
且一般不存在 0→last 的跳跃（例如中间值全在 (0,last) 内严格递增）；因此本件必须带 `hB`，
不能对 ¬B 支使用。

## 2. 件数 / 行数

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **72**（≤450） |
| 公开定理 | **1**：`pW2b_jump_exists` |
| 探针 | 1 条 `#print axioms` |

## 3. 岛编译 RC

```bash
cd lean
nice -n 19 lake env lean -R /tmp/nkezbfc-w2b \
  -o /tmp/nkezbfc-w2b/build/Kepler/Text/LocalFanStepBW2b.olean \
  /tmp/nkezbfc-w2b/Kepler/Text/LocalFanStepBW2b.lean
```

**RC=0**（编译前池内 `bin/lean` = 0；零 error / 零 warning）。

## 4. axioms 输出（逐字）

```
'Kepler.Text.pW2b_jump_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**标准三**。

## 5. 与 W7 的接线（B 支三步链）

```
B 支（hB : ∀i<k, bta i = 0 ∨ bta i = bta(k-1)）
  1. pW2b_jump_exists hcl hv hk hk4 hiter hbta hB
     ⇒ ∃ i<k-1, bta i=0 ∧ bta(i+1)=last
  2. pW2_interior_eq_pi hcl hv hk hk4 hi hi0 hcol hiter hbta h0 hlast
     ⇒ ∀ j≠0,i,i+1, interiorAngle1_p2 (vv j) = π
  3. pW2_sum_collapse hcl hv hk hiter hD
     ⇒ setSum V (interior−π) = setSum {v, vv i, vv(i+1)} (interior−π)
  4. by_cases (∃ x ∈ {v, vv i, vv(i+1)}, π ≤ interior x):
     是 → pW2_some_ge_pi_nonneg hcl hsV hcollapse hge ⇒ 0 ≤ solLocal_p9
     否 → 三点全 <π（进入 W3–W6 的几何 / 或另一支，按 W7 决定）
```

## 6. 闸门自查

- 禁词（code lines）：`sorry`/`admit`/`native_decide` **NONE**；`axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 检查 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW2`（W2，传递 W1/C0/LA14），无直接 LA7 import。
