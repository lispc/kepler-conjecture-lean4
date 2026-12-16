# DELIVERY — vaslin-w12（VASYYAU V12：`LINDIH_11_p23` 真证）

- 车道：`vaslin-w12`；工作区 `/tmp/vaslin-w12-wt`（detached worktree）
- 起点 HEAD：`2782b2f5`（V11 落库，PWE2 真证）
- 交付件：`lean/Kepler/Text/LocalAuto23Vas.lean` 单文件，`patch.diff`（+144/−3，165 行，1 hunk）
- **判词：PASS**。`LINDIH_11_p23` 的 `sorry` 真证，目标件 `#print axioms` =
  `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）；其余 13 条公开声明 axioms
  与 HEAD 逐行相同（2 条仍 `sorryAx`：`LEMMA_PWE3_p23`/`LEMMA_PWE4_p23`，11 条不变）。
- 删除面：恰 1 条 `sorry`（`LINDIH_11_p23` 本体）；另 2 行是陈旧 `NEEDS: … (opaque)`
  注释被替换，无任何陈述/定理删除。新增 2 条 **private** 辅助定理，公开陈述 14 条一字未动。

## 1. 证明结构（HOL ↔ Lean）

| HOL `JOTSWIX.hl:3291-3370` | Lean |
|---|---|
| `ASM_CASES_TAC delta_y y1..y6 < &0` 成立即 `ASM_REWRITE_TAC[]` 收 | `by_cases hneg : deltaY … < 0` ⇒ `Or.inr hneg` |
| `REWRITE_TAC[Sphere.dih_y;LET_THM]` + `GMATCH_SIMP_TAC Merge_ineq.lindih_lt`（取 `u = atn (sqrt #3.86)`，`tan u = sqrt 3.86`） | `lindihpi_lt_y_small_p11 (b := 3.86)`（`LocalAuto11.lean:765` = HOL `lp_details.hl` `lindihpi_lt_y_small`；经 `LocalAuto21` 已在 import 闭包） |
| `REAL_LT_MUL_EQ` 三条前件（`0<a`、常数界、`0<Δy`） | 全部内化在 `lindihpi_lt_y_small_p11` 的 `hb`/`hd` 前提 |
| `INTRO_TAC (Terminal.get_main_nonlinear "9368433105")`（结论 `delta4_y > 0`） | `h "9368433105" (by simp [mainNonlinearTerminalV11Ids_t11])` → `mainEstimate_9368433105` |
| `INTRO_TAC (Terminal.get_main_nonlinear "8405387449")`（结论 `4·x1_delta_y < 3.86·delta4_squared_y ∨ delta_y < 0`） | `h "8405387449" (by simp [mainNonlinearTerminalV11Ids_t11])` → `mainEstimate_8405387449` |
| `REWRITE_TAC[Sphere.x1_delta_y;Sphere.delta4_squared_y;Sphere.y_of_x]` 与箱对齐 | `x1DeltaY_t11 ≡ x1DeltaY_p11`、`delta4SquaredY_t11 ≡ delta4SquaredY_p11`（def 体逐字同，defeq），`simpa only [四个 def]` 一行桥接 |
| `Pack1.bp_bdt`、`SQRT_POS_LE`、`SQRT_POW_2`、`REAL_LT_SQUARE_POS`、`REAL_LT_RMUL_EQ`、`TAN_ATN` 平方桥 | 内化在 `lindihpi_lt_y_small_p11`（内部 `la11_sqrt_lt_sq` 走 `Real.sq_sqrt`+平方单调） |
| 数值收尾 `Flyspeck_constants.calc `atn (sqrt #3.86) < #1.1`` | `vas12_atan_sqrt_386_lt`（零证书，见 §2） |

## 2. `a` 的取法与数值收尾

- **不能**用 `mi_lindihpi_lt_y`（PA21:3450，π 形）：其结论是 `dihY < π − arctan a`，而
  `arctan a ∈ (−π/2, π/2)` ⇒ 右端恒 `> π/2 > 1.1`，与本目标（`dihY < 1.1 < π/2`）不同形。
  HOL 用的是 **锐角版** `lindih_lt`（`merge_ineq.hl:2660`），其 y 形对应件
  `lindihpi_lt_y_small_p11` 本就在闭包内 ⇒ **零新增 import**（比 `import PackingAuto21`
  或文件内复证 lindih 都省；DELIVERY 记录此选择）。
- 取 `b = 3.86`（HOL `tan2lower`），`lindihpi_lt_y_small_p11` 给
  `4·x1Δy < 3.86·Δ₄y² ↔ dihY < arctan (√3.86)`。
- 数值尾 `arctan (√3.86) < 1.1`（HOL `calc` 区间证书；本车道零证书复证，私有定理）：
  1. 补角恒等式（Mathlib `Real.arctan_inv_of_pos`）：
     `arctan (√3.86) = π/2 − arctan z`，`z = (√3.86)⁻¹`。
  2. `z² = 50/193` 精确（`Real.mul_self_sqrt`）；`z ≥ 508986/10⁶`（由
     `√3.86 ≤ 10⁶/508986`，`Real.sqrt_le_sqrt` + `Real.sqrt_sq` + `inv_le_inv₀`）。
  3. 六项 Taylor 下界 `arctan z ≥ S₆(z) = z·F(z²)`，
     `F = 1 − (50/193)/3 + (50/193)²/5 − (50/193)³/7 + (50/193)⁴/9 − (50/193)⁵/11 > 0`
     （私有复证 `vas12_arctan_ge_taylor6`，FTC 于 0，误差 `+u¹²/(1+u²) ≥ 0`；
     PA25:15727 `p25_arctan_ge_taylor6` 同款，避免 import 重模块 `PackingAuto25`）。
  4. 有理夹逼：`S₆(z) ≥ (508986/10⁶)·F > 0.4707965 > π/2 − 1.1`（`Real.pi_lt_d6`：
     `π/2 − 1.1 < 3.141593/2 − 1.1 = 0.4707965`）⇒ `arctan (√3.86) < 1.1`。

## 3. 新增声明（均 private，不改信任面）

1. `vas12_arctan_ge_taylor6`：`arctan t ≥ t − t³/3 + t⁵/5 − t⁷/7 + t⁹/9 − t¹¹/11`（`t ≥ 0`）。
2. `vas12_atan_sqrt_386_lt`：`arctan (√3.86) < 1.1`。

两者均无 `sorry`/`axiom`/`native_decide`；目标件 axioms 已机器验证为标准三（见 Evidence）。

## 4. 依赖 axioms（实测）

- `Kepler.Text.LINDIH_11_p23` = `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。
- 其余 13 条公开声明：与 HEAD 基线逐行相同（`diff` 仅目标行）；2 条仍
  `[propext, sorryAx, Classical.choice, Quot.sound]`（PWE3/PWE4），11 条不变。
- 基线来源：主仓 `.lake` 的 HEAD olean（mtime 2026-11-14 03:29，V11 闸产出；其 sorryAx
  面恰为 V11 记录的 3 条 LINDIH/PWE3/PWE4，自证一致）。

## 5. 编译与闸

- 岛编（raw `lean -o /tmp/vaslin-w12-wt/iso/LocalAuto23Vas.olean`，LEAN_PATH 指主仓
  `.lake`，1 lean 进程，`orch_guard.sh` 放行）：**RC=0，error 0**；
  `declaration uses sorry` 2 条（PWE3:3500 / PWE4:3518），**3 → 2**；
  峰值 RSS 8.13 GB / 197.94 s。
- 警告仅 2 条既有（2849 unused simp arg、3068 `Set.mem_diff` deprecated），非本车道引入。
- `git apply --check -p1 patch.diff` 在干净 `2782b2f5` worktree **RC=0**；应用后与编译件
  逐字节相同（sha1 `65ffff61…`）。

## 6. 禁项核查

- 无新增 `axiom`/`sorry`/`admit`/`native_decide`（patch 新增行 grep 零命中）；
- 陈述逐字未动；删除面 = 恰 1 条 `sorry` + 2 行陈旧注释；
- 未跑 `lake build`/`auto_gate.sh`/地图仪器；主仓 tracked 零改动；未 commit/push。
- 行数：补丁 +144/−3（软线 450 行内）；文件 3393 → 3534 行。

## 7. UNRESOLVED

- 无。备注：`LEMMA_PWE3_p23`/`LEMMA_PWE4_p23` 的 `sorry` 仍在（不在本单范围）；本模块仍为
  DAG sink（无 Lean 模块 import 它），根面不受影响。
