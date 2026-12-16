# DELIVERY — vasnhx-w6（VASYYAU 闸族 V6）

## 1. 判词

**DONE / PASS**：`NehXmwh` 真证。

- 目标件 `Kepler.Text.NEHXMWH_p23`（HOL `JOTSWIX.hl:1171-1678`）的 `sorry` 已替换为真证。
- `#print axioms Kepler.Text.NEHXMWH_p23`
  = **`[propext, Classical.choice, Quot.sound]`**（零 `sorryAx`）。
- 起点 `7389ff6b`；工作树 `/tmp/vasnhx-w6-wt`；产物单文件
  `lean/Kepler/Text/LocalAuto23Vas.lean`，**+605 / −1**（删除面恰 1 行 = 原
  `NEHXMWH_p23` 的 `  sorry`）。
- 岛编（1 lean，`nice -n 19`，`-o` 落 worktree）：**RC=0，error 0**，
  `declaration uses sorry` **10 → 9**（其余 9 条 sorry 即 BZQNDMN/JOTSWIX/
  LEMMA_PWE1..4/LINDIH_11/ab4_2/ab4_sym，一字未动）。
- 其余 13 名 axioms 与 HEAD **逐行相同**（`logs/ax_diff.log` 只显示第 7 行目标件变化）。

## 2. HOL ↔ Lean 对照（`JOTSWIX.hl:1171-1678`）

| HOL 步骤（行号相对 1171） | Lean 实现（本车道 proof 内） |
|---|---|
| `BBprime2_v39` ← `unadorned_MMs`（15） | `hMM : v ∈ MMsV39 s` 直接展开 `MMsV39 → BBprime2V39 → BBprimeV39 → BBsV39`（MMsV39 定义即 `BBprime2 ∧ …`，无需 unadorned 桥） |
| `BBs_v39`（19） | `hBBs'`（`BBsV39 s v`，`hann/hpervS/hbnd/hconv0`） |
| `local_fan` / `CVX_LO_IMP_LO`（26） | `hconv : ConvexLocalFan …`（`hconv0 : s.k ≤ 3 ∨ …`，`hk=4` 消左支） |
| `BBs_inj`（35） | `BBs_inj_p21 s v 4`（`hinj`） |
| `interior_angle1 = azim`（38） | `INTERIOR_ANGLE1_AZIM_p22`（`hazim`，k=4 改写） |
| `LOCAL_FAN_AZIM_POS`（44） | `LOCAL_FAN_AZIM_POS_p22`（`hpos`） |
| `vv_split_azim_generic` ×2（59/64） | `vv_split_azim_alt_p21`（`hsum1` at `p+3`，`hsum2` at `p+1`） |
| 共线/共面事实（69-100） | `hnc`（`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`）、`hncop`（`AZIM_COND_FOR_COPLANAR`）、`g482w3_azim_cycle`（`h132/h301`） |
| `azim 0 vp v(p+1) v(p+3) < π`（81） | `ha013_lt`（`hang p` + `hazim p`） |
| `deform_simplex_edge_exists`（103） | `deform_simplex_edge_exists_p21 V (0) (id) (v(p+3)) (vp) (v(p+1)) 1`（`hdef/hfix/hdistf`；跨积符号经 `azim_lt_pi_cross_p14`+`dotProduct_comm`） |
| `deformation_BBs_ALT` + `ab4_assumption_reduction`（171） | `ab4_assumption_reduction_p23`（`ha_ab/hb_ab`）+ `deformation_BBs_ALT_p21`（`hBBdef`） |
| flat-angle skolem（159-169） | `hazPi`：`v i = v(p+2)` 支用 `hsucc/hadd3`+`hfix` 冻结三角；否则 `hang i` 使 `=π` 前件为空 |
| `deform_azim_sum` ×2（187/227） | `deform_azim_sum_p23` ×2（`hAall`/`hBall`；分支取右/左 disjunct） |
| `real_interval_contains_0_ball` / `NONPLANAR_OPEN`（266/277） | `NONPLANAR_OPEN_p14`（`hNP`）；区间部分由 `e7 ≤ 1 < y4` 直接得 `0 < y` |
| `WNWSHJT`（286） | `WNWSHJT_p14`（`hWall`：`azim 0 f(vp)t v(p+1) v(p+3) < π`） |
| `epsilon_hept`（303） | 7 重 ε 的等价 min 链：`e'`、`eBB`、`eA`、`eB`、`eNP`、`eW`、`1`（`epsilon_triple/pair` + 投影 `h7e*`） |
| `LEMMA_1834976363`（308-368） | `LEMMA_1834976363_p22 h y1..y6 (y4-e7) (y4+e7)`：`hx4`=`xrr_simple_lower/upper_bound_p22`（上界经 `s.b ≤ cstab=3.01 ≤ √15.53 < 4`）；`hsub`：对 `y∈Ioo(y4-e7,y4+e7)` 取 `t=y-y4`，`deltaY>0` 由 `g482w3_deltaY_pos`（顶点序 `(0,v(p+3),f,v(p+1))`）+ `dist` 恒等，`upsX>0` 由 `notcoplanar_imp_notcollinear_fan`+`g482w3_upsX_pos_of_not_col` |
| `MMs_minimize_tau_fun`（449-490） | `MMs_minimize_tau_fun_p21 s 4 v (fun i => f (v i) t)`；`periodic_sum` 展开 4 项（`hsum4/hSv/hSw`），azimuth 原子 `A*/B301/F*/G301/D/D'` + 四分裂 `hsum1/hsum2/hAall/hBall` 消去 `A123/A312` |
| `tau3_azim`/`tau3_taum_nonplanar`/`taum_sym2`（491-499） | `tau3_azim_p21`（triple `(vp|f, v(p+1), v(p+3))`，≤π 由 `ha013_lt` / `hWall`）+ `tau3_taum_nonplanar_p21` + `g482w3_taum_cyc`（`taum_sym2` 的循环形式） |
| 端点二选一（收口） | `by_contra` + `hab`（`a≤d≤b` 且 `d≠a,d≠b → a<d<b`）→ 1834 严格下降 vs 最小化 `≤`，`linarith` 反证 |

注：任务表里的 terminal registry `5541487347` 是 `TAUM_STD_POS_p23` 用的（非本件输入）；
本件实际消费的 registry 项是 `1834976363`（`LEMMA_1834976363_p22`，已证、标准三）。

## 3. 依赖件清单（名字 + 位置 + axioms）

全部 `#print axioms` 复核（`logs/ax_deps.log`），**无一含 `sorryAx`**：

| 件 | 位置 | axioms |
|---|---|---|
| `ab4_assumption_reduction_p23` | 同文件（V4） | propext, Classical.choice, Quot.sound |
| `deform_azim_sum_p23` | 同文件（V5） | propext, Classical.choice, Quot.sound |
| `deform_simplex_edge_exists_p21` | LocalAuto21.lean:793 | propext, Classical.choice, Quot.sound |
| `deform_simplex_decrease_edge23_p21` | LocalAuto21.lean（基件） | propext, Classical.choice, Quot.sound |
| `WNWSHJT_p14` | LocalAuto14.lean:3547 | propext, Classical.choice, Quot.sound |
| `deformation_BBs_ALT_p21` | LocalAuto21.lean:2568 | propext, Classical.choice, Quot.sound |
| `MMs_minimize_tau_fun_p21` | LocalAuto21.lean:4238 | propext, Classical.choice, Quot.sound |
| `tau3_azim_p21` | LocalAuto21.lean:4373 | propext, Classical.choice, Quot.sound |
| `tau3_taum_nonplanar_p21` | LocalAuto21.lean:4276 | propext, Classical.choice, Quot.sound |
| `taum_sym2` | LocalAuto38.lean:1670 | propext, Classical.choice, Quot.sound |
| `LEMMA_1834976363_p22` | LocalAuto22.lean:4614 | propext, Classical.choice, Quot.sound |
| `INTERIOR_ANGLE1_AZIM_p22` | LocalAuto22.lean:1897 | propext, Classical.choice, Quot.sound |
| `LOCAL_FAN_AZIM_POS_p22` | LocalAuto22.lean:1859 | propext, Classical.choice, Quot.sound |
| `INTERIOR_ANGLE1_POS` | LocalAuto5.lean:6435 | propext, Classical.choice, Quot.sound |
| `vv_split_azim_alt_p21` | LocalAuto21.lean | propext, Classical.choice, Quot.sound |
| `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` | LocalAuto14.lean | propext, Classical.choice, Quot.sound |
| `AZIM_COND_FOR_COPLANAR` | LocalAuto6.lean:6480 | propext, Classical.choice, Quot.sound |
| `notcoplanar_imp_notcollinear_fan` | PlanarityNotCut.lean:2298 | propext, Classical.choice, Quot.sound |
| `azim_lt_pi_cross_p14` | LocalAuto14.lean:1197 | propext, Classical.choice, Quot.sound |
| `scs_lb_2_p22` | LocalAuto22.lean:1999 | propext, Classical.choice, Quot.sound |
| `xrr_simple_lower/upper_bound_p22` | LocalAuto22.lean:1525/1535 | propext, Classical.choice, Quot.sound |
| `NONPLANAR_OPEN_p14` | LocalAuto14.lean:969 | propext, Classical.choice, Quot.sound |
| `deformation_subset_p14` | LocalAuto14.lean | propext, Classical.choice, Quot.sound |
| `epsilon_triple/pair_p21` | LocalAuto21.lean:436/429 | propext, Classical.choice, Quot.sound |
| `rho_rho_fun` | LocalAuto1.lean:189 | propext, Classical.choice, Quot.sound |
| `g482w3_azim_cycle` / `deltaY_pos` / `upsX_pos_of_not_col` | LocalAuto21.lean:4437/4459/4453 | propext, Classical.choice, Quot.sound |
| `BBs_inj_p21` | LocalAuto21.lean:2297 | propext, Classical.choice, Quot.sound |
| `periodic_mod_eq_p23` | LocalAuto23.lean | propext（更强） |

## 4. 行数与 patch

- `git diff --numstat`：`605  1  lean/Kepler/Text/LocalAuto23Vas.lean`
- `patch.diff`：617 行；`git apply --check -p1` 在干净 `7389ff6b` worktree **RC=0**。
- 目标件 proof 区间：文件行 418-1031（`theorem NEHXMWH_p23 … := by` 到
  `linarith [hy4'lt]`），含阶段注释约 613 行；其中新增 605 行、删除 1 行。

## 5. 删除面 / 禁项

- 删除面：`patch.diff` 的 `-` 行恰 1 条 = `  sorry`（`NEHXMWH_p23` 原体）。
- 新增行零 `axiom` / `sorry` / `admit` / `native_decide`（grep 计数 0）。
- 陈述逐字未动：起点/终点 415-427 行 `diff` 为空（13 行声明+docstring）。
- 其余 13 声明（含 9 条 sorry）一字未动。
- 主仓 tracked 零改动；`.lake` 零写入（主池
  `Kepler/Text/LocalAuto23Vas.olean` mtime 保持 22:29；本车道 olean 落
  `/tmp/vasnhx-w6-wt/lean/…`，探针用 `/tmp/vasnhx-w6/lp` symlink farm）。

## 6. UNRESOLVED / BLOCKED / 注记

- **UNRESOLVED：无**。
- **BLOCKED：无**。
- 规模注记：本件 605 行，超过 `~450 行` 软线。理由：派单指定的 HOL 原件即
  508 行（`JOTSWIX.hl:1171-1678`，含 7 个 ε 交错 + 两次 1834 区间论证）；
  无结构性卡死（未触发 3 轮同一卡点），按 HOL 结构一次贯通。如编排者要求
  拆分，可按 §2 表 A/B/C… 阶段切块，但本 patch 已是可独立过闸的单文件最小面。
- 小差异记录（非陈述改动）：HOL 用 `epsilon_hept` + `real_interval_contains_0_ball`；
  Lean 用等价的 7 重 min（`epsilon_triple/pair`）+ 直接 `e7 ≤ 1 < y4` 论证 `0 < y`；
  语义同、输入同、信任类别同。
- 复算入口见 `Evidence.md`。
