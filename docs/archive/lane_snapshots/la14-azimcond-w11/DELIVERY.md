# la14-azimcond-w11 — DELIVERY

一句话结论：LA2 `LDURDPN` 与 LA6 `AZIM_COND_FOR_COPLANAR` 两件全部闭合，`#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`；LA14 `KCZXLLE` 链的两个核心前置已就位，但
`KCZXLLE_p14` / `KCZXLLE_SYM_p14` 本轮**只做缺口侦察、未动工**（剩余若干未移植件 `UIVNNRR2`/`AFF2_VEC0`/`AFF_GT_MONO_LEFT`/`CONVEX_AFF_GT` 等
+ 约 250–300 行平面/次序几何，按 2-strike + 预算纪律止损），`XIV_ECAU(_BACK)` 因此仍 blocked。

- 开工 HEAD：`34275b979cd8a99980259faf2f537ac0a0a95239`
- 收工复核 HEAD：`befe71cd60784f3baefb921f0b165217ec612dbb`（LA2 / LA14 自开工起零改动；
  **LA6 在飞中被 la6-slice-w4 落库 +988/−4 行**，见下）
- kit base：`34275b97:lean/Kepler/Text/LocalAuto2.lean`、`34275b97:lean/Kepler/Text/LocalAuto6.lean`
- base sha256：
  - LA2 `dd299bd2b26dc7ea505b2fd9e65062fb50ec3df007d0f49443c6974106b8f3bb`
  - LA6 `329565f4ca2707112b1e42ec64a49d09d8062929c178b96402ac82fdee791088`
- work sha256：
  - LA2 `d713ed2e5fcc4c2e08a28869fc6932161f5409a2bec50dcc5515b079e84c50c2`
  - LA6 `80a6182e10131a96fbe2d5b1a4b7d864654a636a2f713a0c4a12534cb257393a`
- kit sha256：`8062e207…`（LA2）、`4819e7e…`（LA6）；详见 `Evidence.md`
- **LA14 零改动**：本轮不产出 `kit-LocalAuto14.diff`（空 diff 无意义）；`base-LocalAuto14.lean`
  仅作对照留档。
- 编译：`nice -n 19 lake env lean` 单文件 standalone，两文件 RC=0、0 error；**并把两个 kit 叠到
  收工 HEAD（含 la6-slice-w4 落库内容）上重放后再次全绿**（`logs/merge-*`）。

## 闭件表

| # | 件名 | 文件（work 行号） | 证明一句 | axioms |
|---|------|------------------|----------|--------|
| 1 | `LDURDPN` | `LocalAuto2.lean:1922` | 先证私助件 `w11_azim_pi_iff_affLt`（HOL `AZIM_EQ_PI_ALT` 的实例）：由 `azim_master` 的 ON 标架表示 + `zOf` 投影，`azim = π` ⟹ `zOf(w) = −(r2/r1)·zOf(v)` ⟹ `w = −(r2/r1)•v + (h2+(r2/r1)h1)•u ∈ affLt{0,u}{v}`；反向由 `affLt` 三系数 `t3<0` + `azim_frame_spec` 得 `e^{iθ} = t3·r1/r2 < 0`，配合 `sin θ = 0`、`0 ≤ θ < 2π` 得 `θ = π`。再：正向由 `affLt` 系数构造平面 `affineSpan{0,u,v}` 与交见证 `(1/(1−t3))•(w − t3•v)`；反向直接吃 LA2 已证的 `AFF_CONV0_IN_AFF_LT` 回接 iff。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `AZIM_COND_FOR_COPLANAR` | `LocalAuto6.lean:1887` | 正向（azim = 0∨π ⟹ 共面）直接用 `ConicCapVolume.AZIM_EQ_0_PI_IMP_COPLANAR`；反向退化支由 `azim` 定义自带的 `if Collinear3 … then 0` 一步 `rw [azim, if_pos …]`，非退化支用本地 port 的 `w11_azim_eq_0_or_pi_of_coplanar`（`azim_frame_spec` + 共面坐标的 ℂ 实倍数 + `sin θ = 0` + `0 ≤ θ < 2π` 二分）。 | `[propext, Classical.choice, Quot.sound]` |

新增私助件（全部 `private`，无 public 面变化）：
- LA2：`w11_mem_affineSpan_triple`（:1715）、`w11_in_conv0_sub`（:1734）、`w11_affLt_coeffs`（:1764）、
  `w11_affLt_of_coeffs`（:1784）、`w11_azim_pi_iff_affLt`（:1812）
- LA6：`w11_exists_combo_of_mem_affineSpan3`（:1694）、`w11_complex_mul_of_span_two`（:1725）、
  `w11_azim_eq_0_or_pi_of_coplanar`（:1788）+ 新增 `import Kepler.Text.ConicCapVolume`（:37）

## 两个「不在 import 闭包」的 HOL 引理：名字与 port 方式

la6-sweep-w3 的判定复现无误——`AZIM_COND_FOR_COPLANAR` 双向缺的正是这两件：

| HOL 引理 | HOL 出处 | 本轮处理 |
|---|---|---|
| `AZIM_EQ_0_PI_IMP_COPLANAR` | `flyspeck_multivariate.ml:2771` | **已存在公开件** `Kepler.Text.AZIM_EQ_0_PI_IMP_COPLANAR`（`ConicCapVolume.lean:1495`）。它在 LA6 旧闭包外，但其自身闭包只有 `Mathlib + Geom.{Azim,AzimLemmas,SectorArea,Volume,WedgeVolume,Coplanar}`，**无环**（脚本实测不含 LA6），故在 LA6 增 `import Kepler.Text.ConicCapVolume` 直接消费。 |
| `AZIM_EQ_0_PI_EQ_COPLANAR` | `flyspeck_multivariate.ml:3161` | 闭包内无同名件；取 `AZIM_COND` 所需的**共面⟹0∨π 半支**，就地 port 为 private kit：`w11_azim_eq_0_or_pi_of_coplanar`（逐行取自 Planarity 的私有孪生 `azim_eq_0_or_pi_of_coplanar`，即同一 HOL 引理的解析移植）+ 两个被它引用的私助件 `w11_exists_combo_of_mem_affineSpan3`、`w11_complex_mul_of_span_two`。 |
| （附）`AZIM_DEGENERATE` | `flyspeck_multivariate.ml:2341` | **无需 port**：Lean 的 `azim` 定义本身带 `if Collinear3 … then 0` 退化分支，LA6 的两条退化支一步 `if_pos` 即闭。 |

## per-file kit 删除面核对

- `kit-LocalAuto2.diff`（288 行）：**删除 1 行**，恰为 `LDURDPN` 语句末行
  `… ¬((affineSpan ℝ ({0,u} : Set V3) ∩ conv0_p2 {v,w} : Set V3) = ∅)) := sorry`
  （`:= sorry` → `:= by`）。无声明删除、无注释删除、无 sorry 搬移。
- `kit-LocalAuto6.diff`（232 行）：**删除 3 行**，恰为
  1. 过时 docstring 行 `/-‑ HOL `AZIM_COND_FOR_COPLANAR` (local_lemmas1.hl:5620) — giant. -/`（去掉 "giant."）；
  2. 被闭件语句末行 `… ↦ Coplanar {v0,v1,w1,w2} :=`（`:=` → `:= by`，语句体其余逐字未动）；
  3. `  sorry`。
- 两件 statement 归一化后逐字 `IDENTICAL`（`logs/statement-freeze.log`，sha256 前缀
  `98c1d36c0aa066ba` / `445201423df04be2`）。
- 新增面：LA2 无新 import；LA6 新增 1 条 import + 3 个 private theorem。0 新 sorry、0 新公理、
  0 `native_decide`、0 公开声明改动。

## KCZXLLE 剩余缺口逐条（未闭）

对 `KCZXLLE_p14`（LA14:1882，HOL `ZLZTHIC.hl:681`）按 HOL 证明顺序逐项核对：

1. **平面性** `∀ n ≤ r, u n ∈ affineSpan {0,u0,u1}`：`AFF_GT_MONO` 已有（`LocalAuto5:7748`，公开）；
   HOL 的 `UIVNNRR2` 未移植，但其消费形只是 `affGt {0,u0}{u1} ⊆ affineSpan {0,u0,u1}`，
   需 ~15 行本地适配（系数展开或 `Affsign` 直取）。
2. **共面** `Coplanar {0,u i,u j,u k}`：由 1 直接得（~5 行）。
3. `AZIM_COND_FOR_COPLANAR`：**本轮已闭** ✔（消费不再混入 `sorryAx`）。
4. `LDURDPN`：**本轮已闭** ✔。
5. **π 支的 `conv0 {u j,u k} ⊆ affGt {0,u0}{u1}`**：
   - `j = 0`：用 `vuy1_p14` ✔（LA14 已闭）+ `affGt_pair_iff` ✔（`Geom/Aff:82`），~30 行；
   - `j ≥ 1`：`CONV0_SUBSET_AFF_GT` ✔（`LocalAuto5:7729`），但 HOL 的
     `CONV02_SU_CONV2` / `CONVEX_IM_CONV2_SU` / `CONVEX_AFF_GT` 在 Lean 侧缺公开件——
     `convex_affGt` 目前是 `Geom/SolidAngle:37` 的 **private**，需本地重证（~20 行），
     `conv0 ⊆ segment` 需 `segment`/`convex` 桥接（~25 行）。
6. `AFF2_VEC0`（未移植）：`x ∈ aff {0,u i} → ∃ t, x = t • u i`；
   Mathlib `mem_affineSpan_pair_iff_exists_lineMap_eq` 足够（~10 行）。
7. `AFF_GT_MONO_LEFT`（未移植）：左因子单调，`Affsign` 直写 ~20 行。
8. `AZIM_SCALE_ALL`：**已有公开件** `w5cC_azim_scale`（`LocalAuto31:1240`，LA31→LA14 无环可 import），
   或本地 port ~60 行。
9. `WEDGE_LUNE_GT` ✔（`Geom/LuneVolume:647` 公开 `wedge_eq_affGt`，LA14 闭包内）；
   `WEDGE_SIMPLE` **定义即得**——Lean 的 `wedge` 定义（`Geom/Azim.lean:64`）就是严格 azim 区间，无需移植。
10. `AZIM_COMPL_EXT`：`PackingAuto6:3490` 有公开件（不在 LA14 闭包），`azim_compl`
    （`Geom/AzimLemmas:318`，闭包内）同式可替代 ✔。
11. **末段次序矛盾**：`sum3_azim_fan` ✔（`TopologyFan:1137`）、`YBTASCZ2_p14`/`YBTASCZ3_p14` ✔
    （w10 已闭）、`AZIM_BASE_SHIFT_LE` ✔；HOL 的 case 分析折 Lean ~80–120 行。

结论：即便 3/4 已就位，5–11 仍需 **~250–300 行 + 6–8 个私助件**；本轮按「优先 1+2」纪律不启动，
以免留下半成品 hunk。`KCZXLLE_SYM_p14` 由 `KCZXLLE_p14` 对称化，随之留；
`XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` 的证明消费 `KCZXLLE_SYM`（HOL `ZLZTHIC.hl:2583` 在 `XIV_ECAU` 内、`:2968` 在 `XIV_ECAU_BACK` 内），故仍 blocked。

## 预算自报

- 工具调用约 88 次（上限 ~120）；墙钟约 40 分钟（上限 3h）。
- 并发 ≤ 2（全部 `nice -n 19 lake env lean` 单文件 standalone）；无 `lake build`、无 `auto_gate.sh`、
  无官方地图仪器；主仓零写入（收工 `git status` 中唯一的 `M` 是并发车道的 `LocalConcl.lean`，
  本车道三个目标文件都不在改动列）。

## 风险

1. **LA6 在飞中落库**：la6-slice-w4 在 `34275b97..befe71cd` 之间给 LA6 加了 +988/−4 行（插入点在
   本车道 hunk 之前，无文本重叠）。`kit-LocalAuto6.diff` 以开工 base 生成，在收工 HEAD 上
   `git apply --check -p1` RC=0（靠 offset），且 **把 kit 叠到收工 HEAD 文件后重编译 RC=0、axioms
   不变**（`logs/merge-compile-LocalAuto6.log`、`logs/merge-axioms-LocalAuto6.log`）。若后续再在
   `AZIM_COND_FOR_COPLANAR` 邻域落库，需重放/重生 hunk。
2. LA6 新增 `import Kepler.Text.ConicCapVolume` 会把该文件的闭包（约 1.6k 行 measure/体积代码）带给所有
   LA6 下游；无环但会略增构建面。若不希望引入，可改走「私拷 `AZIM_EQ_0_PI_IMP_COPLANAR`（~70 行
   + `ccv_mem_affineSpan_triple` 私件）」的替代路线。
3. `LDURDPN` 证明依赖 `Real.cos_add_pi`/`Real.sin_add_pi`、`Complex.exp_mul_I` 的 simp 形状与
   `nlinarith`；Mathlib 版本升级（repo 固定 v4.32.2）可能需要微调。
4. `w11_*` 私助件是新增名；将来的 dedup 波可考虑把 LA2 的 `w11_azim_pi_iff_affLt` 提升为公开件
   （它正是一条 HOL `AZIM_EQ_PI_ALT` 的可用移植），供 KCZXLLE 等复用。
5. 仅余 `push_neg` deprecation 与既有 unused-simp/unused-variable warning，无 error；两文件
   `declaration uses 'sorry'` 条数与 own-sorry 一一对应（LA2 31、LA6 24@收工HEAD叠加后）。
