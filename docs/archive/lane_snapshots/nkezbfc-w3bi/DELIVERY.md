# DELIVERY — wave C-W3b-i：JBDNJJB 严格符号 + `affGe_3_1` 表示 + W3-4 实例

- 车道：`nkezbfc-scout`（stepB 指定车道，W3b-i 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW3bI.lean`（lane 工作副本 `/tmp/nkezbfc-w3bi/Kepler/Text/`）
  - Patch：`patch_w3b_i.diff`（新增 `lean/Kepler/Text/LocalFanStepBW3bI.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w3bi_final.log`（最终岛编译 + 内嵌 `#check`/`#print axioms`）

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **395**（≤450） |
| 公开定理 | **4** |
| 探针 | 内嵌 `#check` + `#print axioms` 各 4 条 |

```
'Kepler.Text.pW3b_jbdnjjb_pos'                  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3b_crossdot_pos_of_azim_lt_pi'   depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3b_affGe_3_1_rep'                depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pW3b_not_coplanar_of_azim_between' depends on axioms: [propext, Classical.choice, Quot.sound]
```

四件均**标准三**；未消费 `JBDNJJB3_p9`（LA9:560）与 `aff_ge_3_1_rep_cross_dot_p9`
（LA9:2773）两个 `sorry` 桩（也**未改动**任何桩体）。

## 2. 逐字陈述（W3b-ii / 下游消费形）

```
@Kepler.Text.pW3b_jbdnjjb_pos :
  ∀ (u v w : V3), u ≠ 0 →
    ¬ Collinear3 0 u v → ¬ Collinear3 0 u w →
      ∃ c : ℝ, 0 < c ∧
        (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)
          = c * Real.sin (azim 0 u v w)

@Kepler.Text.pW3b_crossdot_pos_of_azim_lt_pi :
  ∀ (u v w : V3), u ≠ 0 →
    ¬ Collinear3 0 u v → ¬ Collinear3 0 u w →
      0 < azim 0 u v w → azim 0 u v w < Real.pi →
        0 < (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)

@Kepler.Text.pW3b_affGe_3_1_rep :
  ∀ (x v u w : V3), ¬ Coplanar {x, v, u, w} →
    0 < (crossProduct (v - x) (u - x)) ⬝ᵥ (w - x) →
      affGe {x, v, u} {w} =
        {y : V3 | 0 ≤ (crossProduct (v - x) (u - x)) ⬝ᵥ (y - x)}

@Kepler.Text.pW3b_not_coplanar_of_azim_between :
  ∀ {V E FF} {x : V3 × V3}, convexLocalFan_p2 V E FF → x ∈ FF →
    0 < azim 0 x.1 x.2 (ι x.1) → azim 0 x.1 x.2 (ι x.1) < Real.pi →
      ¬ Coplanar {0, x.1, x.2, ι x.1}
```

（`Coplanar` 为 `Kepler.Geom.Coplanar`，即 HOL 读法 `∃ a b c, s ⊆ affineSpan {a,b,c}`。）

## 3. 路线

1. `pW3b_jbdnjjb_pos`：公开 `azim_master`（Azim.lean:1000）的标架 spec 给出
   `v - x = r1(cosψ e1 + sinψ e2) + h1•u`、`w - x = r2(cos(ψ+θ)e1 + sin(ψ+θ)e2) + h2•u`
   （θ = azim），且**严格正性** `¬Collinear → 0 < r1/r2`；标架叉积展开
   （`pW3b_cross_e3_e1/e2` + `crossProduct` 线性桥）得
   `(u×v)·w = ‖u‖·r1·r2·sin θ`，`c = ‖u‖·r1·r2 > 0`。
   （HOL `Trigonometry2.JBDNJJB` 的严格符号内容；LA9:560 桩被绕开。）
2. `pW3b_affGe_3_1_rep`：`AFF_GE_3_1_p9`（LA9:2217，标准三）展开 + 平面分解
   （`pW3b_plane_decomp`，本地私有重证，来自 `cross_cross_eq_smul_sub_smul`），
   与公开 `aff_gt_3_1_rep_cross_dot` 同路线；LA9:2773 桩被绕开。
3. `pW3b_not_coplanar_of_azim_between`：消费公开 `properties_fully_surrounded`
   （Planarity:2372，标准三）——它内部已用 `AZIM_EQ_0_PI_EQ_COPLANAR` 的私有替代；
   取 `v := ιx.1, u := x.1, w := x.2`，两条边 `{ιx.1, x.1}`、`{x.1, x.2} ∈ E`
   由 darts `(x.1,x.2)`、`(ιx.1,x.1)` 经 `LOCAL_FAN_IN_FF_IN_ORD_PAIRS` 供给。

## 4. W3-4 的处置结论（**部分交付**，需记账）

- **已交付（W3b-ii 消费形）**：`pW3b_not_coplanar_of_azim_between`（§2 逐字）。
  这是 W3b-ii 唯一需要的方向（两个 3_1 片 `aff_gt_3_1_rep_cross_dot` 与
  `pW3b_affGe_3_1_rep` 的 `¬ Coplanar` 前件）。
- **未交付（一般形）**：`Coplanar {x,u,v,w} → azim x u w v = 0 ∨ = π` 的公开件
  **仍未落地**（UNRESOLVED-W3-4-b）。原因（机器证据）：树里已有 4 份 private 版本
  （Planarity:2272、LocalAuto6:6381、PackingAuto22:11651、PackingAuto25:15249），
  其证明依赖两个 private 助手（`exists_combo_of_mem_affineSpan3`、
  `complex_mul_of_span_two`），本地重证估 **120–160 行**；而 W3b-ii 不需要它
  （公开 `properties_fully_surrounded` 已够）。若 AQ12/AQ13 确需一般形，建议单开
  一小波（我可以照 private 证明移植，公开名建议 `pW3b_azimEqZeroOrPiOfCoplanar`）。
- **重要发现（Coplanar 读法不一致）**：`aff_ge_3_1_rep_cross_dot_p9` 桩用的是
  **Mathlib `Coplanar ℝ`**（秩 ≤2），而同工单要消费的公开 `aff_gt_3_1_rep_cross_dot`
  与 `properties_fully_surrounded` 用的是 **`Kepler.Geom.Coplanar`**（HOL 存在形）。
  本件统一取 Geom 读法（与公开消费者一致）；桩的 Mathlib 读法需桥接件才能混用
  （W3b-ii 不混用）。

## 5. 绕开的 LA9 桩清单

| 桩 | 位置 | 本件处置 |
|---|---|---|
| `JBDNJJB3_p9` | LA9:560 | 绕开：`pW3b_jbdnjjb_pos` 本地重证（更严格，`c > 0`） |
| `aff_ge_3_1_rep_cross_dot_p9` | LA9:2773 | 绕开：`pW3b_affGe_3_1_rep` 本地重证（Geom Coplanar 读法） |
| `PROPERTIES_AFF_GT_SUBSET_WEDGE_p9` | LA9:2780 | 不涉及（W3a 已绕开） |

## 6. W3b-ii 接线

1. `d := ιx.1`。由 `pW3b_crossdot_pos_of_azim_lt_pi (u := x.1) (v := x.2) (w := d)`
   得 `0 < N·d`（N = x.1×x.2），并给出 `(d×x.1)·x.2 = det[d,x.1,x.2] = N·d > 0`
   （三重积循环）。
2. `wedgeInFanGt_p2 x E` 在 `azim<π` 时 `= wedge 0 x.1 x.2 d`
   （`pW3a_card_EE`/`pW3a_azimCycle` 复用）→ `wedge_eq_affGt`（LuneVolume:646，
   标准三）→ `affGt {0,x.1}{x.2,d}`。
3. `inter_aff_gt_3_1_is_aff_gt_2_2`（PlanarityAuto14:468，标准三；取
   `x=0,u=x.1,v=d,w=x.2`）→ 两个 3_1 片，各用 `aff_gt_3_1_rep_cross_dot`
   （PlanarityAuto12:723，标准三）+ 上一步的两个 `hpos` ⇒ 目标化为
   `0 < N·z` 与 `0 < (d×x.1)·z`（z ∈ affGt {0}{v,w}）。
4. 非严格侧：`hconv x hx`（V ⊆ wedgeGe）+ `WEDGE_GE_EQ_AFF_GE`（LA5:2024）+
   `pW3b_affGe_3_1_rep`（两读法）⇒ `0 ≤ n·y`（n ∈ {N, d×x.1}，y = v,w,ρv,ιv）。
   （备选：`pW3b_jbdnjjb_pos` 把 `0 ≤ azim` 转成 `0 ≤ n·y`，不依赖 affGe 表示。）
5. 零情形矛盾：W3a 案例 1 的 BACCAB 论证**一般化**为
   `pW3b_norm_pos_of_not_both_zero (n)`：`n·v = n·w = 0 ⇒ v×w ∥ n ⇒ …`
   与 `0 < (v×ρv)·w`、`0 < (v×w)·ιv`（`CONDITION_INANGLE_CROSS_DOT_p9`）
   及 `n·ρv, n·ιv ≥ 0` 线性矛盾。对 n = N 与 n = d×x.1 各实例化一次。
6. `pW3a_decomp`（z = a•v + b•w，a,b>0）复用 + 线性收尾。

## 7. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**（注释里只出现桩名）。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：最终编译前 `ps` 两次均 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW3a`（传递 W2b/W2/W1/C0/LA14），
  无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。
