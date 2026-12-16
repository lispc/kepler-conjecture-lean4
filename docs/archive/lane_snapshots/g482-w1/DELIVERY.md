# DELIVERY — 车道 g482-w1（general_482 战役 wave 1）

- 主仓：`~/repos/kepler-conjecture-lean4`；工作副本 `/tmp/g482-w1/`；交付 `~/c17_backup/lane_snapshots/g482-w1/`。
- **HEAD 在本波中发生移动**：开工 `9ac1bc89`；编排者中途落库 `38d64102`（g482kit：`simplex_unique_p21` / `mk_simplex_uniq_p21` 用 `LocalAuto21Kit` 的 byte-identical 孪生真证替换）。**最终 patch 已 rebase 到 `38d64102`**，`git apply --check` 通过。
- 结论：**in-scope 3/3 全绿**（`mk_planar_unique_p21` / `mk_planar2_continuous_p21` / `collinear_expand_p21`），3 件 `#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`（零 sorryAx，same-run 探针）。
- `deform_simplex_684_pent_p21`（#4）：按编排者裁定本波不做。**其缺口已因 `38d64102` 缩窄为「只剩自身 270 行证明」**——两件 kit 前置现已真证（探针 standard three），其余 kit（`PQCSXWG1_SYM_p21`/`PQCSXWG2_ATREAL_p11`/`NONPLANAR_OPEN_p14`/`continuous_nbd_pos_p21`/`epsilon_*`/`NORM_CROSS_LE_p37`）全 clean；本件不受 sorryAx 上游阻塞，纯属 wave 2 体量项。
- 主仓：本车道**零文件改动**（工作全在 `/tmp`）；`git status` 现有 3 个 modified（`LocalAuto1.lean`/`LocalAuto25.lean`/`LocalConcl.lean`）**属于其它车道，本车道未触碰**。

---

## 1. 逐件表（HOL 行段 / 证法一句 / 实测）

| # | 件（`lean/Kepler/Text/LocalAuto21.lean`） | HOL（`scripts/local/CUXVZOZ.hl`） | 证法一句 | 状态 |
|---|---|---|---|---|
| 1 | `mk_planar_unique_p21` | :839-973（~135 行） | 平移到 `e1=v1-v0,e2=v2-v0`；取 `n=e1×(e1×e2)`（`e1⊥n`、`span{e1,n}=span{e1,e2}`）；两距离等式 ⇒ `(x-x')·e1=0`、`(x-x')·(x+x')=0`；写 `x=p e1+q n`、`z=x-x'=b n`，由 `|x|²=|x'|²` 得 `b(2q-b)|n|²=0`；叉积射线条件 `t•(x×e1)=x'×e1` 得 `b=(1-t)q`；`t>0` 迫使 `b=0`（`n≠0` 分支）或 `n=0` 直接 `z=0`；故 `x=x'` 再平移回 `v3=v3'` | **CLOSED**（标准三） |
| 2 | `mk_planar2_continuous_p21` | :974-1003（~30 行） | `unfold mkPlanar2`；自建 `continuousAt_cross3_p21`（`NORM_CROSS_LE_p37` + 双线性差恒等式 + squeeze）；`upsX` 展开后 `fun_prop` 处理多项式；`Real.sqrt`/除法/`smul` 逐层组合 | **CLOSED**（标准三） |
| 3 | `collinear_expand_p21` | :1004-1029（~26 行） | 不走 affDim：`collinear_iff_finrank_le_one` 给 `2 ≤ finrank(vectorSpan {0,v1,v2})`，`vsub_mem_vectorSpan`+`direction_affineSpan` 给 `v1,v2,v3 ∈ vectorSpan{u,v,w}`；`finrank_span_le_card` 夹出 `span{v1,v2}=vectorSpan{u,v,w}`（dim 2）；`Submodule.mem_span_pair` 取 `t1,t2` | **CLOSED**（标准三） |
| 4 | `deform_simplex_684_pent_p21` | :533-804（270 行） | 不在本波（编排者裁定）。**现行缺口**：只剩本体（两层 `mkSimplex1` 形变 + 连续性/coplanarity 管理）；前置 `mk_simplex_uniq_p21` 与全部 PQCSXWG/NONPLANAR_OPEN kit 现已 clean | **BLOCKED（wave 2）** |

**删除面（patch 统计）**：`499 insertions(+), 15 deletions(-)`。15 条删除 = **恰 3 条目标 `sorry`** + 12 条原 `-- DISCHARGES/NEEDS` 注释；**零声明删除、零签名/陈述改动、docstring 原样保留**（`mk_planar_unique`/`mk_planar2_continuous` 的 docstring 均原字面在 patch 中未变，后者因插入助手位置做过一次移动，最终保持原 docstring 紧贴声明）。

## 2. 新增私助件（全部 `private`，`g482_` 前缀，无重名）

`g482_finrank_pair_le`（`span{a,b}` 的 finrank ≤ 2，经 Finset/`finrank_span_le_card`）、`g482_image_vsub3`（平移三点集像）、`g482_span_zero_insert`（`span{0,a,b}=span{a,b}`）、`g482_mem_span_of_coplanar`（共面 + 非共线 ⇒ `v3-v0 ∈ span{v1-v0,v2-v0}`，dim 夹逼）、`g482_norm_decomp`（正交分解 norm²）、`g482_cross_add_smul`/`g482_cross_self`（叉积双线性/自零）、`g482_n_formula`/`g482_n_perp`（`n` 的坐标恒等式与 `e1⊥n`）、`g482_pair_li`/`g482_pair_li_fin`（非共线 ⇒ `![v1-v0,v2-v0]` 线性无关，含 WithLp 搬运）、`g482_cross_ne`（`cross3 e1 e2 ≠ 0`，Mathlib `crossProduct_ne_zero_iff_linearIndependent`）、`g482_n_cross_ne`（`n×e1 ≠ 0`）、`continuousAt_cross3_p21`（叉积沿曲线连续）。合计 +499 行（含证明体与注释）。

## 3. 搬债审计

- **新证明引用的每个件均 clean**：`#print axioms` 对三件目标 same-run 读取 = `[propext, Classical.choice, Quot.sound]`，故其引用闭包内无 `sorryAx`。
- 直接引用的库件：`direction_affineSpan`、`vsub_mem_vectorSpan`、`collinear_iff_finrank_le_one`、`Submodule.finrank_mono`/`eq_of_le_of_finrank_eq`、`Submodule.mem_span_pair`、`finrank_span_eq_card`、`crossProduct_ne_zero_iff_linearIndependent`、`NORM_CROSS_LE_p37`、`VectorSpan`/`span` API —— 均为 Mathlib/本闭包已证件。
- **未引用任何 sorried 件**；未新增 axiom/sorry/admit/native_decide。
- 地图：三件均非新增声明（原文件内已有 sorried 声明），无新增 SORRIED 行；`deform_simplex_684_pent_p21` 保持原 `sorry`（未动）。

## 4. 勘误 / 情报

1. **HEAD 移动**：开工 `9ac1bc89` 的 Section A 两件（`simplex_unique_p21`/`mk_simplex_uniq_p21`）当时仍 `sorry`（本车道开工探针确认 sorryAx）；编排者 `38d64102` 已用 `LocalAuto21Kit.simplex_unique_w2`/`mk_simplex_uniq_w2` 真证替换。最终 patch 基于 `38d64102`，未回退这两件。
2. **#4 判词更新**：原判 BLOCKED 的理由（kit 两件 sorryAx）**已消失**。现 `deform_simplex_684_pent_p21` 的唯一缺口是本体 270 行（HOL :533-805），上游全 clean；建议 wave 2 直接开。
3. **stale-olean 陷阱实证**：若用池内旧 olean 做 `#print axioms`，本车道观察到幻影结果（旧池：`simplex_unique_p21` 报标准三、我们三件报 sorryAx，正好相反）。最终 Evidence 全部用 **same-run 探针**（在 fixed 文件尾追加 `#print axioms` 同一编译进程读取）。
4. **警告谱**：新 HEAD 基线 = 17 warnings，**全部是 `declaration uses sorry`**；改后 = 14，**同样全部是 sorry warning**、零其它警告 —— 恰失 3 条 = 被真证声明数。旧 HEAD 基线 19 条同构。

## 5. 验收自检

- 整文件岛编（新 HEAD + patch）：**RC=0 / 0 error / 14 warnings / 14 `declaration uses sorry`**（`logs/final_rebased.log`）。
- same-run 探针（`logs/probe_rebased2.log`）：
  - `mk_planar_unique_p21` → `[propext, Classical.choice, Quot.sound]`
  - `mk_planar2_continuous_p21` → 同上
  - `collinear_expand_p21` → 同上
  - `simplex_unique_p21` / `mk_simplex_uniq_p21` → 同上（HEAD 已证）
  - `deform_simplex_684_pent_p21` → `[propext, sorryAx, Classical.choice, Quot.sound]`（未动，如预期）
- `git apply --check patch.diff`（对 `38d64102`）：**PASS**；`git apply --stat`：`lean/Kepler/Text/LocalAuto21.lean | 514 +++...`，`499 insertions(+), 15 deletions(-)`。
- `git status`：3 个 modified 文件均为**其它车道**（LocalAuto1/25/LocalConcl），本车道零触碰；`/tmp/g482-w1/` 以外无本车道产物。

## 6. 预算自报

约 105 次工具调用（≤180），墙钟约 2 h（≤4 h）。未跑 `lake build`/`auto_gate.sh`/地图仪器；全部单文件岛编串行。

## 7. 下波建议

1. **`deform_simplex_684_pent_p21`**（HOL :533-805，270 行）：前置全 clean（`mk_simplex_uniq_p21` 已证；`PQCSXWG2_ATREAL_p11`/`NONPLANAR_OPEN_p14`/`continuous_nbd_pos_p21`/`epsilon_*`/`PQCSXWG1_SYM_p21`/`NORM_CROSS_LE_p37` 均 clean）。可直接复用本波 `continuousAt_cross3_p21` 与 `LocalAuto21` 内既有 edge23 证明作模板。
2. 之后 wave 2 的 `deform_planar_p21` / `deform_planar_second_version_p21` 可直接消费本波 `mk_planar_unique_p21` + `mk_planar2_continuous_p21`。
