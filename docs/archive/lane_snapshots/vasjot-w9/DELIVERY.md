# DELIVERY — vasjot-w9 (VASYYAU 闸族 V9)

目标件：`lean/Kepler/Text/LocalAuto23Vas.lean` 的 **`JOTSWIX_p23`**
（HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:2204-2705`，502 行；
quad master：`dist(v p)(v(p+1)) < cstab ∨ dist(v p)(v(p+3)) < cstab`）。

## 0. 判词

**真证 / LANDED-READY（无 sorry、无新增禁项）。**

- `#print axioms Kepler.Text.JOTSWIX_p23` = **`[propext, Classical.choice, Quot.sound]`**
  （HEAD 侧同一命令 = `[propext, sorryAx, Classical.choice, Quot.sound]`）。
- 岛编 `LocalAuto23Vas.lean`：**RC=0 / `error` 计数 0**；
  `declaration uses sorry` **6 → 5**（剩 `LEMMA_PWE1/2_p23`、`LINDIH_11_p23`、`LEMMA_PWE3/4_p23`）。
- 删除面 **恰 = 1 行 `sorry`**（就是 `JOTSWIX_p23` 那一条）；其余 13 条声明（含 5 条 sorry）一字未动。
- 禁项：新增行里 `axiom` / `admit` / `native_decide` / `sorry` 计数 **0 / 0 / 0 / 0**。

## 1. 起点、基线与交付基座

| 项 | 值 |
|---|---|
| 发车 HEAD | `1b8040d9`（V8 落库后） |
| 交付时主仓 HEAD | `98d5c9db`（`ab9a1e2f`：`IUNBUIG_p18` + **`LEMMA_6843920790_p22` 真证**） |
| 车道 worktree | `/tmp/vasjot-w9-wt`（detached `1b8040d9`） |
| 目标文件 | `lean/Kepler/Text/LocalAuto23Vas.lean`，基线 2102 行，交付 2752 行 |
| 基线（`b/LocalAuto23Vas.lean.head`） | 岛编 RC=0、`error` 0、sorry-decls **6** |

目标文件在 `1b8040d9` 与 `98d5c9db` 之间**逐字节相同**
（`sha256 93593bf613f7928c645323de50476ad89e230ff4`），故 patch 在两个基座上都可落。

## 2. 路线（HOL → Lean 逐步对照）

家族：**反证 + tau 最小化**（V6 `NEHXMWH_p23` / V8 `BZQNDMN_p23` 的第三胞胎）。

| 步 | HOL（JOTSWIX.hl） | Lean（本件） |
|---|---|---|
| 0 | `MATCH_MP_TAC (arith ...)` + strip | `by_contra hcon`；`push_neg` 得 `cstab ≤ dist(v p)(v(p+1)) ∧ cstab ≤ dist(v p)(v(p+3))` |
| 1 | `BBprime2_v39`/`BBprime_v39`/`BBs_v39` 下降 + fan 数据 | A 段（与 V6/V8 逐句同型）：`hvBBp`、`hBBs'`、`hperv`、`hinj`、`hazim`、`hpos`、`hnc` |
| 2 | `interior_angle1 = azim`、`LOCAL_FAN_AZIM_POS`、`PROPERTIES_GENERIC_LOCAL_FAN_ALT` | `hazim` / `hpos` / `hnc` |
| 3 | `vv_split_azim_generic (p+3) 2 3`、`(p+1) 2 3` | G 段：`hsum1`（`vv_split_azim_alt_p21 (i:=p+3) (j:=p+1)`）、`hsum2`（`(i:=p+1) (j:=p+3)`） |
| 4 | `deform_simplex_edge_exists [V; λt.0; λt.--|t|; v(p+3); v p; v(p+1); 1]` | D 段：`deform_simplex_edge_exists_p21 (Set.range v) (fun _ => 0) (fun t => -|t|) (v (p+3)) (v p) (v (p+1)) 1` |
| 5 | `ab4_assumption_reduction2`（`hb3` 侧） | E 段：`ab4_assumption_reduction2_p23 ... hab hb3` |
| 6 | `deformation_BBs_ALT` + 平角 skolem（例外点 `p+2`） | F 段：`deformation_BBs_ALT_p21` + `hazPi` |
| 7 | `deform_azim_sum [v(p+3); v p; v(p+1); v(p+2)]` / `[v(p+1); v(p+2); v(p+3); v p]` | G 段：`deform_azim_sum_p23` 两次（同参数序，`hcase1`=`Or.inr`、`hcase2`=`Or.inl`，与 V6 完全一致） |
| 8 | `NONPLANAR_OPEN [0; f(v p); v(p+1); v(p+3); 0]` | H 段：`NONPLANAR_OPEN_p14` |
| 9 | `WNWSHJT [v(p+3); v p; v(p+1); f; -e'; e']` | I 段：`WNWSHJT_p14 (v (p+3)) (v p) (v (p+1)) f (-e') e'` |
| 10 | `epsilon_hept` | I 段：`epsilon_triple_p21` ×2 + `epsilon_pair_p21` ×2（`e1,e2,e3',e7`） |
| 11 | `LEMMA_6843920790`（`(a,b) ∋ y4` 上 `taum` 严格增） | J 段：`LEMMA_6843920790_p22 h y1 … y6 ⟨hy1lo,hy1hi⟩ ⟨hy2lo,hy2hi⟩ ⟨hy3lo,hy3hi⟩ ⟨hy4lo,hy4hi⟩ ⟨hy5gt,hx5hi⟩ ⟨hy6ge,hx6hi⟩ hd4pos` |
| 12 | `?e4 … dist + t ∈ real_interval(a,b)` + 取 `t<0` | K 段：`Metric.isOpen_iff.mp isOpen_Ioo` 取 `ρ`-球 ⊂ `(a,b)`；`epsilon_pair_p21 e7 ρ`；`t := -e8/2`（`|t| < e8`、`t < 0`）；`hmono (y4+t) y4` |
| 13 | `MMs_minimize_tau_fun` + `periodic_sum` + `rho_fun*azim` 展开 | L/M 段：`MMs_minimize_tau_fun_p21`、`hsum4`（periodic_sum）、`hgv_exp`/`hgw_exp` |
| 14 | `tau3_azim` / `tau3_taum_nonplanar` / `taum_sym2` → 反证收口 | O 段（N 段先命名 azim 原子）：`htau_base`、`htau_def`、`hstep`、`hmain`、`linarith [hy4'lt]` |

### 2.1 相对 V6 / V8 的实质差异（本件的「新数学」）

1. **入口是半内部区间**：`hsa : s.a p (p+1) < cstab`，且反证假设给
   `cstab ≤ dist(v p)(v(p+1))`；配合 `BBs` 的 `dist ≤ s.b p (p+1)` 与 `s.b ≤ cstab`
   得 **`dist(v p)(v(p+1)) = s.b p (p+1) = cstab`**（V6/V8 在严格内部，无此锁死）。
   这一步决定了下面只能「向下」变形。
2. **变形核 `g12 = -|t|`（HOL 同款）**，不是 V6/V8 的 `g12 = t`：因为 `b` 侧上界锁死，
   任何 `t > 0` 都会把 `dist` 顶出 `s.b`，所以变形必须是双侧收缩、且只用 `t < 0`。
   对应的 `ab4` 侧必须是 **`ab4_assumption_reduction2_p23`**（唯一带 `hb3`
   「只沿被变形边给上界」的版本，V7 落库）。
3. **单调性改用 `LEMMA_6843920790_p22`（HOL rel 315 的 684）而不是 V6/V8 的
   `LEMMA_1834976363_p22`（1834）**：1834 只给「区间内存在下降点」，方向不定；
   而本件只能向下变形，必须拿到**增区间**再取 `t<0`（HOL JOTSWIX 正是用 684）。
   684 在发车 HEAD 是 `sorry`，本车道运行中由 `iunbfinish-w2`（`ab9a1e2f`）真证落库，
   本件按已证消费并复核 `#print axioms` = 标准三。
4. **`xrr` 上界派生件**（HOL rel 354-359）：`xrr y1 y2 y6 ≤ 15.53` 由
   `xrr_simple_upper_bound_p22` + `y6 ≤ cstab ≤ √15.53` 现场派生（`hx6hi`）；
   `xrr y1 y3 y5 ≤ 15.53` 直接是入口 `hxrr`（注意 `dist_comm` 换序）。
   `3 ≤ y5` 由 `hdg` 的对角线 `cstab < dist(v(p+1))(v(p+3))`；`3 ≤ y6` 由反证假设。
5. `hang` 的例外点是 `p+2`（与 V6 同），因变形点 = `v p`，`hazPi` 的 `p+2` 支由
   `v(p+1),v(p+2),v(p+3)` 全部不动关闭。

## 3. 依赖 axioms（`logs/ax_deps.log`，30 件）

全部 `[propext, Classical.choice, Quot.sound]`（`periodic_mod_eq_p23` = `[propext]`），
**零 `sorryAx`**：

```
real_open_contains_real_interval_p22, xrr_simple_upper_bound_p22, xrr_sym_p22,
rho_bounds_p22, LEMMA_6843920790_p22, TRI_UPS_X_STRICT_POS,
deform_simplex_edge_exists_p21, ab4_assumption_reduction2_p23, deformation_BBs_ALT_p21,
deform_azim_sum_p23, NONPLANAR_OPEN_p14, WNWSHJT_p14, epsilon_triple_p21,
epsilon_pair_p21, MMs_minimize_tau_fun_p21, tau3_azim_p21, tau3_taum_nonplanar_p21,
g482w3_taum_cyc, g482w3_azim_cycle, g482w3_deltaY_pos, periodic_mod_eq_p23,
BBs_inj_p21, INTERIOR_ANGLE1_AZIM_p22, LOCAL_FAN_AZIM_POS_p22,
PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14, vv_split_azim_alt_p21, scs_lb_2_p22,
rho_rho_fun, notcoplanar_imp_notcollinear_fan, azim_lt_pi_cross_p14
```

函数定义（非定理、无 axioms）：`num1` / `xrr` / `deltaX` / `upsX` / `taum` / `rho`
（`SphereKit.lean` / `LocalAuto1.lean`），本次未改动。

## 4. 规模 / 删除面 / 禁项

```
$ git -C /tmp/vasjot-w9-wt diff --stat
 lean/Kepler/Text/LocalAuto23Vas.lean | 652 ++++++++++++++++++++++++++++++++++-
 1 file changed, 651 insertions(+), 1 deletion(-)

$ git diff -U0 | grep -cE '^-  sorry$'
1
$ git diff | grep -E '^\+' | grep -cE '\b(axiom|admit|native_decide|sorry)\b'
0
```

- 新增 `set_option maxHeartbeats 6000000 in`（scoped、纯性能开关，V8 先例），
  位置在 docstring 之前（避免 V8 ERRATA 记的「夹在 docstring 与 theorem 之间」语法错误）。
- patch 共 2 个 hunk：① +1 行 scoped option；② `-  sorry` → +650 行证明体。
- 陈述逐字未动：`theorem JOTSWIX_p23` 的签名/结论/diff 里都只出现在 context 行。

## 5. 验证（可复算）

见 `Evidence.md`。要点：

- 岛编（1 lean 进程、`GUARD_LEAN_MAX=2 GUARD_MEM_MAX_GB=20`）：`RC=0`，`error` 0，
  `declaration uses sorry` 5；oleans 落 `/tmp/vasjot-w9/LocalAuto23Vas.olean`
  （实测 210.8 s / 峰值 RSS 7.84 GB，`/usr/bin/time -l`，另有一条他车道 lean 并发时测得；
  单车道应更低。`logs/c4.log` + `logs/c4.time`）。
- 14 名 axioms 对比：HEAD vs 本车道**逐行相同，只有 JOTSWIX_p23 一行变化**（去掉 `sorryAx`）。
- `git apply --check -p1` 在 `98d5c9db` 干净 worktree **RC=0**；apply 后 sha256
  `8730b24c9cb22a7056be7570e0fe5f6d2938957e` 与本车道产物相同。

## 6. UNRESOLVED / 交接注意

1. **patch 基座前移**：发车 `1b8040d9`，交付 `98d5c9db`。目标文件逐字节相同，
   两基座都可 `git apply`（已在 `98d5c9db` 实测 RC=0）。若编排者再前移，只需确认
   `lean/Kepler/Text/LocalAuto23Vas.lean` 未被他人改动。
2. **本件消费 `LEMMA_6843920790_p22`**（`ab9a1e2f` 落库）。若该 commit 被回滚，
   本 patch 不能独立成立——备用产物：`b/LocalAuto23Vas.wip.lean` 是「自带 mono kit
   （从 `LocalAuto22` 的 private `La22TaumMonoKit` 逐字复制 362 行）+ 单侧下降引理」
   的自足版本，palette 与本 patch 相同（当时实测：RC=0、error 0、sorry 6→5、
   目标件标准三、13 名 axioms 同 HEAD）。两者取一即可，**不要混用**。
3. `set_option maxHeartbeats 6000000 in` 是性能开关；若编排者要收紧，改这一行即可
   （实测 5M 下 body 通过，6M 留余量）。
4. **无 UNRESOLVED 数学缺口**：本件不依赖任何 `sorry` 或新公理；
   未改动陈述、未删 `sorry` 假装关闭（删除面恰 1）。
