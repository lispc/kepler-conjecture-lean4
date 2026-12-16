# DELIVERY — wave C-W3b-ii：传播引理案例 2（扇角 < π）

- 车道：`nkezbfc-scout`（stepB 指定车道，W3b-ii 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW3bII.lean`（lane 工作副本 `/tmp/nkezbfc-w3bii/Kepler/Text/`）
  - Patch：`patch_w3b_ii.diff`（新增 `lean/Kepler/Text/LocalFanStepBW3bII.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w3bii_final.log`（最终岛编译 + 内嵌 `#check`/`#print axioms`）

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **495**（预算 450，+10%；见 §5） |
| 公开定理 | **1**：`pW3b_affGt_subset_wedge_lt_pi` |
| 私有件 | 12 个（标量桥 / 分解 / 一般法向量矛盾；全标准三） |
| 探针 | 内嵌 `#check` + `#print axioms` |

```
'Kepler.Text.pW3b_affGt_subset_wedge_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**标准三**；只消费 W3b-i 的 `pW3b_crossdot_pos_of_azim_lt_pi` /
`pW3b_affGe_3_1_rep` / `pW3b_not_coplanar_of_azim_between`，未触碰任何 LA9 桩。

## 2. 逐字陈述（W3c 的输入）

```
@Kepler.Text.pW3b_affGt_subset_wedge_lt_pi :
  ∀ {V E FF}, convexLocalFan_p2 V E FF → generic_p2 V E →
    ∀ {v w}, v ∈ V → w ∈ V → v ≠ w →
      azimInFan_p2 (v, rhoNode1_p2 FF v) E < Real.pi →
        affGt {0} {v, w} ⊆ wedgeInFanGt_p2 (v, rhoNode1_p2 FF v) E →
          ∀ {x : V3 × V3}, x ∈ FF →
            azim 0 x.1 x.2 (ivsRhoNode1_p2 FF x.1) < Real.pi →
              affGt {0} {v, w} ⊆ wedgeInFanGt_p2 x E
```

## 3. 路线（HOL `NKEZBFC.hl:973-1234`）

1. `unfold wedgeInFanGt_p2` + `pW3bII_card_EE`/`pW3bII_azimCycle`（本地重证）⇒
   `wedge 0 x.1 x.2 d`（d = ιx.1）。
   **新陷阱（本地已绕）**：`wedgeInFanGt_p2` 里的 `wedge` 是 `Kepler.Text.wedge`
   （PackingAuto15:122），而 `wedge_eq_affGt` 是 `Kepler.Geom.wedge`（Azim:63）；
   两者体逐字相同，用 `rfl` 桥接后 `rw` 即可（已实测）。
2. `wedge_eq_affGt`（LuneVolume:646，标准三）⇒ `affGt {0,x.1}{x.2,d}`。
3. `inter_aff_gt_3_1_is_aff_gt_2_2`（Geom `Coplanar` 读法）+ 两次
   `aff_gt_3_1_rep_cross_dot` ⇒ 目标 = `0 < (d×x.1)·z` 与 `0 < N·z`（N = x.1×x.2）。
   两个 `hpos`：`pW3b_crossdot_pos_of_azim_lt_pi (x.1, x.2, d)` 给 `N·d > 0`，
   `(d×x.1)·x.2 = det[d,x.1,x.2] = N·d`（三重积循环 `pW3bII_triple_cyclic`）。
4. 非严格侧（y ∈ V）：`hconv x hx` + `WEDGE_GE_EQ_AFF_GE`（`azim<π` 时
   `wedgeGe = affGe {0,x.1}{x.2,d}`）+ **`AFF_GE_2_2_p9`**（LA9:2466，标准三）
   直接分解 `y = t1•0 + t2•x.1 + t3•x.2 + t4•d`（t3,t4 ≥ 0），算
   `N·y = t4·(N·d) ≥ 0`、`(d×x.1)·y = t3·(N·d) ≥ 0`。
   **此步不经任何 Coplanar 前件** ⇒ 完全规避 Mathlib `Coplanar ℝ` / Geom
   `Coplanar` 两读法混用（W3b-i 记账的陷阱）。
5. 零情形：`pW3bII_norm_pos (n)` —— W3a 案例 1 的 BACCAB 矛盾一般化到任意
   法向量（`n ≠ 0` + 四个非负点积 + 两个严格基包含符号 ⇒ `n·v`/`n·w` 不同时为 0），
   对 n = N 与 n = d×x.1 各实例化一次。
6. `pW3bII_decomp`（本地重证 `affGt{0}{v,w}` 的两正系数分解）+ `dot3_p9` 线性
   ⇒ `n·z = a(n·v) + b(n·w) > 0`（a,b>0）。
7. `hcop_main` / `hcop1` 由 `pW3b_not_coplanar_of_azim_between`（Geom 读法）
   重排集合得到。

## 4. 与 W3c 的接线（`pW3_propagation` 目标形）

W3c 只需（~30 行）：

```
theorem pW3_propagation (hcl) (hg) (hnc) {v} (hv) (hk4) (hB) :
    ∀ x ∈ FF, affGt {0}{v, w} ⊆ wedgeInFanGt_p2 x E
```

1. 由 `pW1_gap_setup` 取 `v, w : V3, hv, hw, hvw, hbase`（基包含）与坏 dart 的
   `x ∈ FF`（同一 `w`/`x` 槽）；
2. `haz : azimInFan_p2 (v,ρv) E < π` 由 `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9`
   + 违反点内角 < π 供给（W3a 同款）；
3. `by_cases hpi : azim 0 x.1 x.2 (ιx.1) = Real.pi`
   - 是 → `pW3a_affGt_subset_wedge_pi`（W3a，已落库）；
   - 否 → 需要 `azim < π`：由 `hconv x hx` 的 `azimInFan x E ≤ π`
     展开 + `¬(azim = π)` + `azim ≥ 0` 得 `< π`；再调
     `pW3b_affGt_subset_wedge_lt_pi`（本件）；
4. 对坏 dart `e` 用传播结论（`∀x∈FF` 包含）与 `¬chord` 的矛盾直接收口。

注意：`pW3a_affGt_subset_wedge_pi` 与 `pW3b_affGt_subset_wedge_lt_pi`
的前提逐字同形（只差 `= π` / `< π`），W3c 的 `by_cases` 两臂可直接套用。

## 5. 预算说明（495 > 450，+10%）

- 超线原因：W3a 的三个 private 助手（`pW3a_decomp`/`pW3a_cross_ne_zero`/
  `pW3a_base_unfold`）不可跨文件消费，本件本地重证约 **+120 行**；
  主线本体（两法向量符号 + 3_1 两片 + 收尾）约 **375 行**，在 200–300 之上，
  因为要把「两法向量符号论证」与完整收尾一次交齐（未截断）。
- **未截断、未凑数、证明完整**（RC=0、标准三、探针内嵌）。按 `64892e87`
  （729/600，+21%）/ `LocalFanStepBW3a`（374/320，+17%）先例申请接受。

## 6. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**（注释里只出现桩名）。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：最终编译前 `ps` 两次均 0 个 `bin/lean`；单文件编译。
- import 面：`import Kepler.Text.LocalFanStepBW3bI`（传递 BW3a/W2b/W2/W1/C0/LA14），
  无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。
