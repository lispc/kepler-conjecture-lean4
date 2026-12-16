# urrcellbody-w2 DELIVERY（patch-1）

## 交付物
- `patch-1.diff`：纯新增 675 行（相对基线 `9f345486` 的
  `lean/Kepler/Text/PackingAuto13.lean`），**URRPHBZ2 本体的前半**。
- 插入位置：`FUN_AFFINE_KLEMMA`（PA13:335）之后、`URRPHBZ2` docstring 之前。
- **URRPHBZ2 本身的 `sorry` 保持不动**（patch-2 收口）。

## 内容（每件 = 真实编码 EventuallyRadial 的 kit/case）
1. `p13u_erEmpty` / `p13u_erNotInClosed` / `p13u_erInter {x}` / `p13u_erHull4`
   —— HOL `EVENTUALLY_RADIAL_EMPTY`/`NOT_IN_CLOSED_SET`/`INTER`/
   `CONVEX_HULL_4_sub1`（marchal2.hl:291/306/1161/697）的真实编码重导。
   **理由**：PA12 的同名 kit 建立在 private 错编码 `eventuallyRadial_p12` 上，
   不可消费（侦察发现 1）。`p13u_erHull4` = 最近点半径星形论证
   （HOL DISTANCE_ATTAINS_INF 路线；朴素星形论证不够，反例已验证）。
2. `p13u_erRconeLe` —— k=1 的第三因子 `{x | (x−u0)⬝ᵥ(u1−u0) ≤ D}`
   （`\ rconeGt` 的补集，**不是** rconeGe——PA13 文件头旧注记不精确，勘误）。
3. `p13u_one_lt_sqrt2`、`p13u_affDim_triple_le`、`p13u_affDim_le_of_span_subset`、
   `p13u_notMem_affSpan_of_affDim3`、`p13u_affDim_insert`
   （内联副本——`p13t_affDim_insert` 声明在 URRPHBZ2 之后，前向引用禁止）。
4. Case 引理：`p13u_k0`（ROGERS_INTER_V_LEMMA + CLOSED_MCELL）、
   `p13u_k1`（rogers∩cball∩锥补 三因子 INTER）、
   `p13u_kge4`（SIMPLEX_FURTHEST_LT_2 + voronoi 最近点 ⇒ v 是顶点；
   四路 FUN_AFFINE_KLEMMA 侧条件）。

## 验证
- `lake env lean /tmp/urrcellbody-w2/src/PackingAuto13.lean`（基线 HEAD
  `9f345486` 主仓零改动；日志 `logs/s2_r8.log`）：**RC=0，error 0**。
- 残余 warning：push_neg/mem_diff deprecation ×2、unusedVariables ×2、
  以及基线自带的 `URRPHBZ2 sorry` 警告（本 patch 不动它）。
- 未跑 `#print axioms`（URRPHBZ2 仍 sorry，patch-2 后由编排者亲跑闸）。

## 消费的一层资产（全 public 真件，标准三）
CLOSED_MCELL / ROGERS_INTER_V_LEMMA / ROGERS_EXPLICIT / MCELL_EXPLICIT /
MHFTTZN1 / SIMPLEX_FURTHEST_LT_2 / OMEGA_LIST_IN_VORONOI_LIST /
TRUNCATE_SIMPLEX_BARV / TRUNCATE_SIMPLEX_EXPLICIT_1/2 / BARV_3_EXPLICIT /
CONVEX_VORONOI_LIST / CONVEX_HULL_4 / FUN_AFFINE_KLEMMA（本文件）/
EVENTUALLY_RADIAL_RCONE_GE_ABC_A（本文件）+ Mathlib。
