# DELIVERY — vaspwe3-w13（VASYYAU 闸族 V13：`LEMMA_PWE3_p23`）

## 0. 判词

**PASS（目标件真证）**。`lean/Kepler/Text/LocalAuto23Vas.lean` 中
`LEMMA_PWE3_p23`（HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:3370-3647`，
278 行）的 `sorry` 已真证：

```
'Kepler.Text.LEMMA_PWE3_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 岛编：RC=0，`error` 计数 **0**，`declaration uses sorry` **2 → 1**（仅剩 PWE4，
  `LocalAuto23Vas.lean:3821`）。
- 探针：目标件标准三；其余 **13 名 axioms 与 HEAD 逐行相同**（PWE4 仍
  `[propext, sorryAx, Classical.choice, Quot.sound]`，其余 12 条标准三）。
- patch：单文件 **+304 / −1**（`patch.diff`，sha1 `c3912bba…`），
  干净 HEAD worktree `git apply --check -p1` **RC=0**。
- 陈述逐字未动（见 Evidence E5，14 行 statement 与 HEAD `diff` 为空）。
- 删除面**恰 = `LEMMA_PWE3_p23` 一条 `sorry`**（HEAD 行 3514）；PWE4 及其余声明一字未动。
- 未新增 `axiom` / `sorry` / `admit` / `native_decide`（新增行 grep 无命中）。

## 1. HOL ↔ Lean 对照

HOL 段：`JOTSWIX.hl:3370-3647`（`LEMMA_PWE3`）。证明骨架与同文件 V10 `PWE1`（:2706）、
V11 `PWE2`（:2994）同族，差异集中在 hypothesis 组合与 registry：

| HOL 步 | 行 | Lean 对应 |
|---|---|---|
| `get_main_nonlinear "2073661826"`（长对角） | 3491 | `h207 := h "2073661826"`；def `mainEstimate_2073661826`（LA1:1520） |
| `DIHV_EQ_DIH_Y` + `dih_y_sym` + `delta4_y_imp_obtuse` | 3510-3515 | `DIHV_EQ_DIH_Y_4PT_B`（LocalAuto38Bridge:600）+ 私有 `vas10_dihY_swap23`（:2692）+ 私有 `vas10_obtuse_of_delta4`（:2674） |
| `vv_split_azim_generic` / `AZIM_DIHV_SAME_STRONG` | 3532-3559 | `vv_split_azim_generic_p22` / `AZIM_DIHV_SAME_STRONG`（同 PWE1） |
| `LINDIH_11`（短对角；`y4 = dist(v(p+3),v(p+2)) = 2`） | 3573 | `LINDIH_11_p23`（本文件 :3466，V12 真证） |
| `get_main_nonlinear "5550839403 delta"` | 3602 | `h555d := h "5550839403 delta"`；def LA1:1472 |
| `get_main_nonlinear "5550839403"` | 3610 | `h555 := h "5550839403"`；def LA1:1478（结论 `< 2.0`） |
| `dih_y_mono`（`y4: cstab ↓ dist(p+1,p+2)`） | 3614 | `dih_y_mono_p22`（LocalAuto22:4398） |
| 尾：`dih_y(A) + dih_y(B) < 3.1 < pi` | 3636-3647 | `linarith [Real.pi_gt_d2]`（2.0 + 1.1 = 3.1 < 3.14） |

### 1.1 与 PWE1/PWE2 的 registry / 参数差异（任务要求突出）

1. **长对角 registry 换代**：PWE1/PWE2 用 `6184614449`（六参
   `‖v(p+1)‖,‖v(p+2)‖,‖v p‖, dist(p+2,p), dist(p+1,p), dist(p+1,p+2)`，y4 门限 3.3，
   y1..y3 ≤ 2*h0，y5/y6 ≤ 2*h0）；PWE3 用 **`2073661826`**（同六个位，但
   **y4 门限 3.55**、y1..y3 ≤ **2.52**、y5 ≤ **2.52**、y6 ∈ **[2.52, 3.01]**）。
   于是 case split 从 `3.3` 变为 **`3.55`**；y6 下界 `2.52` 正是 hypothesis
   `hd2 : 2*h0 ≤ dist(v(p+1),v(p+2))`（`2*h0 = 2.52`），上界 `3.01` 由
   `b(p+1,p+2) ≤ cstab`（`hbc` + `hab (p+1)`）。
2. **短对角 registry 换代**：PWE1 的 `1348932091`/`5557288534` 双盒在 PWE3 换成
   **`5550839403 delta` / `5550839403`**（六参 `‖v p‖,‖v(p+1)‖,‖v(p+2)‖, cstab,
   dist(p,p+2), dist(p,p+1)`；上界 y5 ≤ **3.55**、y6 ≤ **2*h0**、结论 **`dihY < 2.0`**，
   不是 1.7/1.4）。只用**一个** mono 传递（y4: cstab ↓ 实际
   `dist(v(p+1),v(p+2)) ≤ cstab`），PWE1 的第二个 `2*h0` 盒在 PWE3 被 `LINDIH_11` 取代。
3. **短对角反面用 `LINDIH_11`（V12 件）而非双 registry 盒**：`y1 = ‖v p‖ = 2`、
   `y4 = dist(v(p+3),v(p+2)) = 2`（来自 **`hd1`**，PWE1 无此 hypothesis）、
   `y5 ∈ [3.01, 3.55]`、`y6 = dist(v p,v(p+3))` 的**下界 `2*h0` 来自 `ha30`
   （`a(p+3) p = 2*h0`）**，上界 3.01 来自 `b(p+3,p+4) = cstab`（`ha30` + `hab (p+3)`
   反证第一支，`b` 周期性搬迁）。PWE1/PWE2 的 `ha31` 是 `2`，PWE3 是 `2*h0`，故新增
   `hb31c : s.b (p+3) p = cstab` 私有推导。
4. **结论 dihV 位序**：PWE3 目标 `dihV 0 (v(p+1)) (v p) (v(p+2))`（v2/v3 序与 PWE1 的
   `(v(p+1)) (v(p+2)) (v p)` 不同）⇒ 长对角桥 `DIHV_EQ_DIH_Y_4PT_B 0 (v(p+1)) (v p) (v(p+2))`
   后紧接 `vas10_dihY_swap23` + `dist_comm`，把桥输出的
   `dihY A B C D E G` 摆成 registry 形状 `dihY A C B D G E`；PWE2 的同款摆法与之一致。

## 2. 依赖 axioms（目标件）

`#print axioms Kepler.Text.LEMMA_PWE3_p23`
= **`[propext, Classical.choice, Quot.sound]`**（与 PWE1/PWE2 同口径）。

消费件审计（14 名全查，`logs/axioms_probe.lean`）：
目标件唯一变化；PWE4 仍 `sorryAx`（本车道不动）；其余 12 条逐行同 HEAD。

## 3. 行数

- patch：**+304 / −1**（单文件 `lean/Kepler/Text/LocalAuto23Vas.lean`；
  6 行 PROVED 注释 + 298 行证明体；删除 `sorry` 1 行）。文件 3534 → 3837 行。
- 新证明体：`LocalAuto23Vas.lean:3506-3819`（theorem 至 `linarith [Real.pi_gt_d2]`）。

## 4. 删除面

恰 1 条：HEAD `LocalAuto23Vas.lean:3514` 的 `LEMMA_PWE3_p23` 的 `sorry`
（patch 中唯一 `-` 内容行）。PWE4 的 `sorry`（HEAD:3532 / 新:3821）原样保留。

## 5. 禁项自检

- 未新增 `axiom` / `sorry` / `admit` / `native_decide`（`rg '^\+' patch.diff` 对四词零命中）。
- 陈述 14 行与 HEAD 逐字节相同（Evidence E5）。
- 其余 13 条声明零改动（patch 仅 2 个 hunk，均在 PWE3 区域；尾界止于 PWE4 docstring 前）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；编译 = 单 lean 进程（guard: lean≤2 /
  RSS≤20GB / pressure<2），`-o` 落 `/tmp/vaspwe3-w13/build`，主仓 tracked 零改动
  （`git status --short` 0 行）。
- 主仓 `.lake` 只读：岛编 olean 写 `/tmp`；探针用 symlink farm 覆盖，
  未写主仓 `.lake`（主仓 olean mtime 仍为 V12 闸的 04:06）。

## 6. UNRESOLVED

- 无（目标件闭合）。
- 本文件 PWE4 仍 1 条 `sorry`（显式在案，非本车道删除面）。
