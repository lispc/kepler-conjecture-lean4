# DELIVERY — wave C-W3a：传播引理案例 1（扇角 = π）`pW3a_affGt_subset_wedge_pi`

- 车道：`nkezbfc-scout`（stepB 指定车道，W3a 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW3a.lean`（lane 工作副本 `/tmp/nkezbfc-w3a/Kepler/Text/`）
  - Patch：`patch_w3a.diff`（新增 `lean/Kepler/Text/LocalFanStepBW3a.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w3a_final.log`（最终岛编译 + 内嵌 `#check`/`#print axioms`）

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **374**（预算 320，+17%；见 §5） |
| 公开定理 | **1**：`pW3a_affGt_subset_wedge_pi` |
| 探针 | 内嵌 `#check` + `#print axioms` 各 1 条 |

```
'Kepler.Text.pW3a_affGt_subset_wedge_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**标准三**（未消费 LA9:2780 的 `sorry` 桩 `PROPERTIES_AFF_GT_SUBSET_WEDGE_p9`）。

`#check` 逐字（即 W3b/W3c 可消费的槽形）：

```
@Kepler.Text.pW3a_affGt_subset_wedge_pi :
  ∀ {V E FF}, convexLocalFan_p2 V E FF → generic_p2 V E →
    ∀ {v w}, v ∈ V → w ∈ V → v ≠ w →
      azimInFan_p2 (v, rhoNode1_p2 FF v) E < Real.pi →
        affGt {0} {v, w} ⊆ wedgeInFanGt_p2 (v, rhoNode1_p2 FF v) E →
          ∀ {x}, x ∈ FF →
            azim 0 x.1 x.2 (ivsRhoNode1_p2 FF x.1) = Real.pi →
              affGt {0} {v, w} ⊆ wedgeInFanGt_p2 x E
```

## 2. 岛编译 RC

```bash
cd lean
nice -n 19 lake env lean -R /tmp/nkezbfc-w3a \
  -o /tmp/nkezbfc-w3a/build/Kepler/Text/LocalFanStepBW3a.olean \
  /tmp/nkezbfc-w3a/Kepler/Text/LocalFanStepBW3a.lean
```

**RC=0**，0 error / 0 warning（编译前 `ps` 两次均 0 个 `bin/lean`）。

## 3. 证明路线（HOL `NKEZBFC.hl:871-972` 案例 1）

1. `pW3a_card_EE` / `pW3a_azimCycle`：dart `x ∈ FF` ⇒ `EE x.1` 基数 2 且
   `azimCycle(EE x.1) = ι x.1`（`LOFA_CARD_EE_V_1` + `DETER_RHO_NODE` +
   `LOFA_IMP_EE_TWO_ELMS` + `AZIM_CYCLE_TWO_POINT_SET`）——即 UNRESOLVED-W3-3 的
   `LET_TAC` 绑定 `d = ι x.1` 的机器化。
2. `wedgeInFanGt_p2 x E` 在 `azim 0 x.1 x.2 (ι x.1) = π` 时严格半空间化：
   `AZIM_PI_WEDGE_CROSS_DOT_p9` ⇒ 目标变为 `∀ z ∈ affGt {0}{v,w}, 0 < (x.1×x.2)·z`。
3. `pW3a_base_unfold`：基包含展开为 `affGt {0}{v,w} ⊆ wedge 0 v (ρv) (ιv)`。
4. `CONDITION_INANGLE_CROSS_DOT_p9`（LA9:2147，已落）给出两个严格叉积点积：
   `0 < (v×ρv)·w` 与 `0 < (v×w)·ιv`。
5. `pW3a_wedgeGe_nonneg`：`hcl.2` 的闭楔 + `AZIM_PI_WEDGE_GE_CROSS_DOT` 给出
   `0 ≤ (x.1×x.2)·y`（y = v, w, ρv, ιv）。
6. `pW3a_decomp`：`aff_gt_inter_aff_gt` + `affGt_pair_iff` 两次 ⇒
   `z = a•v + b•w`（a,b > 0）；系数唯一性在 `Fin 3 → ℝ` 世界用 `crossProduct` 完成。
7. 反证 `(x.1×x.2)·v = (x.1×x.2)·w = 0`：BACCAB（`cross_cross_eq_smul_sub_smul`）
   得 `v×w = μ•N`；两个交叉点积恒等式把 `0 < (v×ρv)·w`、`0 < (v×w)·ιv`
   化为 `-μ(N·R) > 0`、`μ(N·I) > 0`，与 `N·R ≥ 0`、`N·I ≥ 0` 线性矛盾。
8. 收尾：`(x.1×x.2)·z = a((x.1×x.2)·v) + b((x.1×x.2)·w) > 0`。

## 4. 依赖审计（UNRESOLVED-W3-2 结案：无缺失，全部定位）

| HOL 名 | Lean 对应 | 位置 |
|---|---|---|
| `CROSS_CROSS_DET` / `CROSS_LAGRANGE` | `cross_cross_eq_smul_sub_smul` / `cross_cross_eq_smul_sub_smul'` | Mathlib `LinearAlgebra/CrossProduct.lean:175/185` |
| `DOT_CROSS` / `CROSS_TRIPLE` | `triple_product_permutation` / `dotProduct_comm` | 同上 `:98` / `Data/Matrix/Mul.lean` |
| `CROSS_SKEW` | `cross_anticomm` | 同上 `:72` |
| `DOT_LZERO` / `DOT_EQ_0` | `dot_cross_self` / `dot_self_cross` / `dotProduct_self_eq_zero` | 同上 `:94/:87` / `Matrix/DotProduct.lean:77` |
| `REAL_LT_MUL_EQ` / `REAL_LE_MUL_EQ` | `nlinarith` + `mul_pos/mul_nonneg` | Mathlib |
| `SIN_POS_PI` | `Real.sin_pos_of_pos_of_lt_pi`（W3b 用） | Mathlib |
| `AZIM_PI_WEDGE_CROSS_DOT` | `AZIM_PI_WEDGE_CROSS_DOT_p9` | LA9:2081（标准三） |
| `AZIM_PI_WEDGE_GE_CROSS_DOT` | 同名 | LA5:6058（标准三） |
| `CONDITION_INANGLE_CROSS_DOT` | `CONDITION_INANGLE_CROSS_DOT_p9` | LA9:2147（标准三） |
| `WEDGE_LUNE` / `WEDGE_GE_EQ_AFF_GE` | `wedge_eq_affGt`(LuneVolume:646) / `WEDGE_GE_EQ_AFF_GE`(LA5:2024) | W3b 用，均已在库 |
| `JBDNJJB` / `aff_ge/gt_3_1_rep_cross_dot` | `JBDNJJB3_p9`(LA9:560) / `aff_ge_3_1_rep_cross_dot_p9`(LA9:2773) / `aff_gt_3_1_rep_cross_dot`(PlanarityAuto12:723) | W3b 用，均已在库 |
| `AZIM_EQ_0_PI_EQ_COPLANAR` | **无公开同名件**（只有 `Planarity.lean:2268` 的 private `azim_eq_0_or_pi_of_coplanar`） | **W3b 的 UNRESOLVED-W3-4**：需本地重证或找公开替代 |

## 5. 预算说明（374 > 320，+17%）

- 超线原因：案例 1 实际含两块（严格半空间化 + BACCAB 系数矛盾），且系数唯一性/
  叉积恒等式必须在 `Fin 3 → ℝ` 世界重做（V3 级 `cross3_p9` 加法/齐次没有公开件，
  自建会超更多行）。
- **未截断、未凑数、证明完整**（RC=0、标准三、探针内嵌）。按 `64892e87`（729/600,
  +21%）先例申请接受；若必须 ≤320，可把 §3 第 7 步抽成独立 private 引理文件
  （改动仅搬移，不减证）。

## 6. W3b / W3c 接线

- **W3b（案例 2：`azim 0 x.1 x.2 (ι x.1) < π`）**：HOL `:973-1234`。
  走 `wedge_eq_affGt`（`wedge = affGt {0,x.1}{x.2,ιx.1}`）+ 两个
  `aff_ge/gt_3_1_rep_cross_dot` + `JBDNJJB3_p9`；需先补 `AZIM_EQ_0_PI_EQ_COPLANAR`
  的公开替代（UNRESOLVED-W3-4）。
- **W3c（总装 + 缺口支收口）**：
  1. `hconv x hx : azimInFan_p2 x E ≤ π` 展开 ⇒ `azim 0 x.1 x.2 (ι x.1) ≤ π`；
  2. `by_cases hpi : azim 0 x.1 x.2 (ι x.1) = π`：是 → `pW3a_*`；否 → `pW3b_*`（< π）；
  3. 得 `pW3_propagation : ∀ x ∈ FF, affGt {0}{v,w} ⊆ wedgeInFanGt_p2 x E`；
  4. `pW1_gap_setup` 的坏 dart `e ∈ FF` 与 3 直接矛盾 ⇒ `¬B` 缺口支闭合。
- 主定理前提与 `pW1_gap_setup` 输出的对齐：
  `haz := (CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9 hcl v hv) ▸ interiorAngle1_p2 0 FF v < π`
  （W3c 里写成 `pW1_gap_setup` 的违反点内角）；`hbase` 直接取 `pW1_gap_setup` 的第 4 合取；
  `hx : x ∈ FF` 取坏 dart 的成员性；`hpi` 由 W3c 的 `by_cases` 供给。

## 7. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**（文件头注释里只出现桩名，非代码）。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：最终编译前 `ps` 两次均 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW2b`（传递 W2/W1/C0/LA14），无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。
