# la14-kczxlle-w12 — DELIVERY

一句话结论：4 个未移植件（`AZIM_SCALE_ALL` / `AFF_GT_MONO_LEFT` / `UIVNNRR2` / `AFF2_VEC0`）
全部以 private kit 落进 LA14，并在此之上把 `KCZXLLE_p14` 与 `KCZXLLE_SYM_p14` 双双闭合；
6 件 `#print axioms` 全部恰 `[propext, Classical.choice, Quot.sound]`，LA14 own-sorry 8 → 6。
`XIV_ECAU` / `XIV_ECAU_BACK` 侦察完成：KCZXLLE_SYM 不再是缺口，唯一剩余的 own-sorry 阻塞是
`XIV_DEFORMATION_p14` 本身。

- 开工 HEAD：`0c1d5a6093c5ceef78134ac71b1685f1ac0645b1`
- 收工复核 HEAD：`27fb643c4db993549b6e839ea50c9ad489c8a2e6`（LA14 自开工起零改动：
  `HEAD:lean/Kepler/Text/LocalAuto14.lean` 与 base 副本 sha256 完全相同）
- kit base：`0c1d5a60:lean/Kepler/Text/LocalAuto14.lean`（= 收工 HEAD 同文件）
- base sha256：`a4f78dd7062da286b4e324a225aec5df3631f5834ad60de0a8b53dafb160a454`
- kit sha256：`589aff15ed3da7930fd2d7dc1451b95f913b30cf436c98a1a9cbf3a260b79843`
- Work sha256：`e28f9b220c514a613c06d630818a2b9bb9a60b643a5382ba83ad47475f7a74ac`
- diff sha256：`68c230e5594582a23823c8f052819a8a29d2df773f494427e52bc1ada708e4a7`
- 编译：`nice -n 19 lake env lean` 单文件 standalone。Work（`Ports.lean`，imports LA14）RC=0；
  **kit 全文件**（`Kit_LocalAuto14.lean`，5092 行）RC=0、0 error；Evidence 版（kit + 8 条
  `#print axioms`）RC=0。
- 收工复核：`git apply --check` PASS @ `27fb643c`；把 diff 打到 `HEAD:…LocalAuto14.lean`
  上重放，产物与 kit **sha256 IDENTICAL**（`logs/hashes.log`、`logs/apply-check.log`）。

## 闭件表

| # | 件名 | 文件（kit 行号） | 证明一句 | axioms |
|---|------|------------------|----------|--------|
| 1 | `w12_azim_scale_all`（HOL `AZIM_SCALE_ALL`） | `Kit_LocalAuto14.lean:1939` | 退化支用 `w12_collinear3_smul2`（非零缩放保持原点共线）逐支改写；非退化支对 `azim_master` 的 ON 标架表示按 `b/a`、`c/a` 重标定，再经 `azim_eq_of_spec` 唯一性收口。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `w12_affGt_mono_left`（HOL `AFF_GT_MONO_LEFT`） | `:2006` | `Affsign` 见证 `f` 延拓为 `if z ∈ s∪t then f z else 0`，两次 `Finset.sum_subset` 把向量和与标量和搬到大有限集。 | 同上 |
| 3 | `w12_affGt_empty_eq_affineSpan`（HOL `UIVNNRR2 = AFF_GT_EQ_AFFINE_HULL`） | `:2093`（另 `w12_affGt_empty_subset_affineSpan:2052`） | ⊆ 半支：取 `p ∈ support`，把 `∑ f w • w` 改写成 `p + ∑ f w • (w − p)`，差向量进 `direction`，`vadd_mem_of_mem_direction` 收口。⊇ 半支：`mem_affineSpan_iff_eq_affineCombination` + `affineCombination_eq_linear_combination` 得 `y = ∑ w' i • i`，用 `sum_image`/`sum_subset` 把子类型有限和搬到 `hs.toFinset`。 | 同上 |
| 4 | `w12_aff2_vec0`（HOL `AFF2_VEC0`） | `:2186` | ⊆：`affineSpan_le_toAffineSubspace_span` + `Submodule.span_insert_zero` + `mem_span_singleton`；⊇：`smul_vsub_rev_vadd_mem_affineSpan_pair`（`line[ℝ,w,0]` 换序）。 | 同上 |
| 5 | `KCZXLLE_p14` | `:2424`（body 一行 `exact w12_kczxlle …`） | 见下「KCZXLLE 证明骨架」；`w12_kczxlle` 在 `:2231`。 | `[propext, Classical.choice, Quot.sound]` |
| 6 | `KCZXLLE_SYM_p14` | `:2435`（body 三行） | `hord` 左支直接 `KCZXLLE_p14`；右支经 `AZIM_EQ_0_SYM2`（LA5 公开件）交换 `j/k` 后套 `KCZXLLE_p14`。 | 同上 |

新增 private 面（12 条，全部无 public 面变化）：
`w12_lineMem_smul` / `w12_smul_lineMem` / `w12_collinear3_smul2_fwd` / `w12_collinear3_smul2`
（AZIM_SCALE_ALL 的共线腿）、`w12_azim_scale_all`、`w12_affGt_mono_left`、
`w12_affGt_empty_subset_affineSpan` / `w12_affGt_empty_eq_affineSpan`、`w12_aff2_vec0`、
`w12_conv02_extract`（`conv0_p2 {a,b}` 的 `α β > 0` 系数抽取，support 件）、
`w12_kczxlle`、`w12_kczxlle_sym`。

### KCZXLLE 证明骨架（w12_kczxlle）

1. **平面性** `∀ m ≤ r, u m ∈ affineSpan {0,u0,u1}`：`m = 0` 直接 `mem_affineSpan`；
   `m ≥ 1` 用公开件 `AFF_GT_MONO`（`LocalAuto5:7748`，`S = Y = {u1}`，把 `{u1}` 从右因子挪进左因子）
   + 本波 `w12_affGt_empty_subset_affineSpan`。
2. **共面** `Coplanar {0,u i,u j,u k}`：四点逐个落进第 1 步的平面。
3. `AZIM_COND_FOR_COPLANAR` 给出 `azim = 0 ∨ azim = π`；`= 0` 支即闭。
4. `= π` 支：`LDURDPN` 给出 `x ∈ affineSpan {0,u i} ∩ conv0 {u j,u k}`。
   - `x = c • u i`：本波 `w12_aff2_vec0`。
   - `x ∈ affGt {0,u0}{u1}`：本波 `w12_conv02_extract` 抽 `x = α•u j + β•u k`，`u j`/`u k` 各自经
     `affGt_pair_iff`（或 `j = 0` 时取 `0•u1 + 1•u0`）写成 `c_j•u1 + h_j•u0`，合并后 u1 系数
     `α c_j + β c_k > 0`，再经 `affGt_pair_iff` 回装（**不需要** `CONVEX_AFF_GT`）。
   - `c > 0`：`x` 与 `u i` 的 `(u1,u0)` 系数比对，用 LA14 私有 `not_collinear_dep_p14` 得
     `c·a = t3 > 0`；`i ≠ 0` 同法（否则 `t3 = 0` 矛盾）。
   - `x ∈ wedge`：`wedge_eq_affGt`（`Geom/LuneVolume:646`）+ 公开件 `CONV0_SUBSET_AFF_GT`
     （`LocalAuto5:7729`），条件 `0 < azim`/`< π` 取自已闭 `YBTASCZ3/2_p14`，非共线取自已闭
     `collinear_cross_p14`。
   - 方位角换 `x = c • u i`：本波 `w12_azim_scale_all`（`a = b = 1`, `c > 0`）。
   - 两支收口：`i < j` 用 `AZIM_COMPL_EXT`（`PackingAuto6:3489`）+ `YBTASCZ2/3` 得
     `azim uj ui ≥ π ≥ azim uj uk`；`k < i` 用 `sum3_azim_fan`（`TopologyFan:1137`）+
     `azim_nonneg` 得 `azim uj ui = azim uj uk + azim uk ui ≥ azim uj uk`。两支都与 wedge 的
     `azim uj ui < azim uj uk` 矛盾。

## 4 个 port 件的 HOL 锚与 port 方式

| HOL 引理 | HOL 锚 | 本轮处理 |
|---|---|---|
| `AZIM_SCALE_ALL` | `lean/scripts/flyspeck_multivariate.ml:2373`（`AZIM_SCALE_ALL` 段；仓内打印的 binder 行有 `!a v w1 w2` 残缺，实际消费形即 `a,b,c > 0` 三标量，见 `ZLZTHIC.hl:239/888` 的 `MESON_TAC[AZIM_SCALE_ALL]` 用法） | 闭包内**无**公版（`w5cC_azim_scale` 在 `LocalAuto31:1240`，LA31 不在 LA14 闭包，import 会新增 11 个模块）。**private port**：逐行复刻 LA31 的 `w5cC_{lineMem_smul,smul_lineMem,collinear3_smul2_fwd,collinear3_smul2,azim_scale}` 链，改 `w12_*` 名；原语 `azim_master`/`azim_eq_of_spec` 在闭包内的 `Geom/Azim.lean:1000/937`。零新 import。 |
| `AFF_GT_MONO_LEFT` | `lean/scripts/flyspeck_multivariate.ml:1215`（`!s s' t. s SUBSET s' ==> aff_gt s t SUBSET aff_gt s' t`） | 闭包内无同名公版；近亲 `ConformingAuto17:1195` 的 `affGt_mono_base` 是 private 且不在闭包。**private port**，并显式补 `(s' ∪ t).Finite`：Lean 的 `Affsign` 带有限见证，缺它命题为假（反例 `s = {0}, s' = univ, t = ∅`）。 |
| `UIVNNRR2 = AFF_GT_EQ_AFFINE_HULL` | `reference/flyspeck/text_formalization/trigonometry/trig3.hl:192`（`let UIVNNRR2 = AFF_GT_EQ_AFFINE_HULL;;`；语义 `aff_gt X {} = aff X`，由 `local_lemmas.hl:5077` 的 `REWRITE_RULE[…AFF_GT_EQ_AFFINE_HULL; GSYM aff]` 用法确认） | **private port 为两件**：`w12_affGt_empty_subset_affineSpan`（无界 ⊆ 半支）+ `w12_affGt_empty_eq_affineSpan`（`s.Finite` 下全等式；无限集时 `Affsign` 无见证、等式为假）。 |
| `AFF2_VEC0` | `reference/flyspeck/text_formalization/trigonometry/trig2.hl:2648`（`aff {vec 0, w} = {x | ?k. x = k % w}`） | **private port**：⊆ 走 `affineSpan_le_toAffineSubspace_span` + `Submodule.span_insert_zero` + `Submodule.mem_span_singleton`；⊇ 走 `smul_vsub_rev_vadd_mem_affineSpan_pair`。 |

## KCZXLLE 剩余缺口逐条

无。`KCZXLLE_p14` / `KCZXLLE_SYM_p14` 本波闭合；两件 statement 与 base **逐字 IDENTICAL**
（`logs/statement-freeze.log`：492 / 534 字符）。相对 HOL 证明的两处**编码性**偏离（非缺口）：

1. HOL 在平面性一步用 `UIVNNRR2`（GSYM 改写成 `aff_gt {0,u0,u1} {}`）+ `AFF_GT_MONO`；
   Lean 侧 `AFF_GT_MONO` 已是公开件，末段改吃本波 `w12_affGt_empty_subset_affineSpan`。
2. HOL 在 wedge 一步用 `AFF_GT_MONO_LEFT`；Lean 侧改用同闭包内的公开件
   `CONV0_SUBSET_AFF_GT`（`LocalAuto5:7729`），`w12_affGt_mono_left` 作为独立 port 件保留。

## XIV_ECAU / XIV_ECAU_BACK 侦察（仅侦察，未动工）

- HOL `XIV_ECAU`（`ZLZTHIC.hl:2562`）与 `XIV_ECAU_BACK`（`:2938`）的证明都只是薄包装：
  `MATCH_MP_TAC XIV_DEFORMATION` + `INTRO_TAC KCZXLLE_SYM`（XIV_ECAU 另用
  `Polar_fan.AZIM_DIHV_SAME_STRONG` 把 `azim = 0` 转成 `dihV = 0`）。
- 逐条状态：
  1. `KCZXLLE_SYM`：**本波已闭** ✔（不再阻塞）。
  2. `AZIM_DIHV_SAME_STRONG`：**已闭公版** `LocalAuto7:587`（`[propext, choice, Quot.sound]` 级）；
     LocalAuto7 不在 LA14 闭包，但 `LA14 → LA7` 与 `LA7 → LA14` 双向无环（脚本实测），
     需在 LA14 增 1 条 `import Kepler.Text.LocalAuto7`。
  3. `XIV_DEFORMATION_p14`（`LocalAuto14.lean:3772`）：**仍是 own sorry**，两件 XIV 都以它为前提
     ⇒ 本波即使补 import 也无法闭，唯一剩余阻塞就是它。
- 结论：XIV_ECAU(_BACK) 已从「KCZXLLE 阻塞」变为「只差 `XIV_DEFORMATION_p14`（+ LA7 import）」。

## per-file kit 删除面核对

- `kit-LocalAuto14.diff`（**删除 4 行**）：恰为 `KCZXLLE_p14` / `KCZXLLE_SYM_p14` 语句体末的
  两条 `  sorry`，加两条过时 docstring 的 `NEEDS: azimuth-cycle ordering kit.` 标记行（docstring
  正文其余逐字未动，**两条 theorem 语句行零改动**）。无声明删除、无 sorry 搬移、无 public 面改动。
- 新增面：541 行 private kit + 2 行 public 证明体；**0 新 import**、0 新 sorry、0 新公理、
  0 `native_decide`、0 `admit`。
- 两件 statement 归一化后逐字 `IDENTICAL`（`logs/statement-freeze.log`）。
- LA14 own-sorry：**8 → 6**（`logs/sorry-count.log`，bare `  sorry` 行 8 → 6）。
- 禁碰面复核：kit 全文 0 处引用公共 `zlz_azim`（SF-99 冻结件）。

## 预算自报

- 调用 ~100 / 120；墙钟 ~40 min（00:50–01:30，含约 15 min 等其它车道重建 `.lake` olean）。
- 2-strike：`w12_aff2_vec0` 与 `w12_affGt_empty_eq_affineSpan` 各吃 2 次修正（均一次成形后只改
  `affineSpan`/`Submodule` 的强转与 setOf 展开），未触发止损。
- 并发 ≤3（实际单文件串行）；只跑 `nice -n 19 lake env lean`，未跑 `lake build` / auto_gate.sh。

## 风险

1. **共享 `.lake` 抖动**：施工期其它车道在重建（`PackingAuto13/18/22/23/24`、`PolyAuto7`、
   `LocalAuto9/15/34/37`、`ConformingAuto14` 等的 olean 多次瞬时消失）。本轮所有编译都带
   「missing-olean 重试」循环，最终三次全绿；但收工后若主仓再全量重建，kit 的验证需重放一次。
2. **私有名依赖**：kit 引用 LA14 私有 `collinear2_p14` / `not_collinear_dep_p14` /
   `cross3_ne_p14` / `collinear0_smulR_p14` / `coe_*`（均在插入点之前）。若未来波次重命名/删除
   这些私有件，kit 会在编译期失败（不会静默错）。
3. **编码性弱化**：`w12_affGt_mono_left` 带 `(s' ∪ t).Finite`、`w12_affGt_empty_eq_affineSpan`
   带 `s.Finite`——均为 Lean `Affsign` 有限见证的必然而非 port 误差，已在 docstring 注明。
4. `AFF_GT_MONO_LEFT` 与 `UIVNNRR2` 的 HOL 原式在 Lean 侧无界版本为假，若下游按 HOL 无界形消费
   需改用本 kit 的有限形（KCZXLLE 已按有限形消费）。
