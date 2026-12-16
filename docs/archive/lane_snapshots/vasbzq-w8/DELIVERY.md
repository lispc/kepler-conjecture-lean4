# DELIVERY — vasbzq-w8（VASYYAU 闸族 V8）

## 1. 判词

**DONE / PASS**：`BZQNDMN_p23` 真证。

- 目标件 `Kepler.Text.BZQNDMN_p23`（HOL `JOTSWIX.hl:1679-2203`）的 `sorry` 已替换为真证。
- `#print axioms Kepler.Text.BZQNDMN_p23`
  = **`[propext, Classical.choice, Quot.sound]`**（零 `sorryAx`）。
- 起点 `6a3e4ea5`；worktree `/tmp/vasbzq-w8-wt`；产物单文件
  `lean/Kepler/Text/LocalAuto23Vas.lean`，**+607 / −1**（删除面恰 1 行 = 原
  `BZQNDMN_p23` 的 `  sorry`；另 +1 行为 `BZQNDMN_p23` 专属的
  `set_option maxHeartbeats 6000000 in`，见 §6）。
- 岛编（1 lean，`nice -n 19`，`-o` 落 `logs/c6.log`）：**RC=0，error 0**，
  `declaration uses sorry` **7 → 6**（其余 6 条 sorry 即 JOTSWIX/LEMMA_PWE1..4/
  LINDIH_11，一字未动）。
- 其余 13 名 axioms 与 HEAD **逐行相同**（`logs/ax_diff.log` 只显示第 8 行目标件变化）。
- 文件 1496 → 2102 行；证明体 `JOTSWIX.hl:1679-2203`（525 行 HOL）→ Lean 约 605 行
  （1397–2001，含分节注释）。超出 450 软线，未超 ~700 硬线；V6 605 行同档先例。

## 2. HOL ↔ Lean 对照（`JOTSWIX.hl:1679-2203`；突出与 V6 的差异）

V8 是 V6 `NEHXMWH_p23`（`JOTSWIX.hl:1171-1678`，本文件已证、标准三）的
`(p+3)`-opposite 孪生。总骨架沿用 V6，但**逐段按 HOL diff 平移**，非机械复制：

| HOL 步骤（行号） | Lean 实现 | 与 V6 的差异 |
|---|---|---|
| `MMs → BBprime2 → BBprime → BBs`（1679-1700） | 同 V6 展开链（`hvBBp/hBBs'`） | 无 |
| `local_fan`/`BBs_inj`/`interior_angle1=azim`/`LOCAL_FAN_AZIM_POS`（1701-1760） | `hconv/hinj/hazim/hpos` | 无 |
| `vv_split_azim_generic [v;4;p;2;3]`（1745） | `hsum1`：`vv_split_azim_alt_p21 (i:=p) (j:=p+2)` | V6 是 `(i:=p+3) (j:=p+1)` |
| `vv_split_azim_generic [v;4;p+2;2;3]`（1751） | `hsum2`：`vv_split_azim_alt_p21 (i:=p+2) (j:=p)` | V6 是 `(i:=p+1) (j:=p+3)` |
| `azim 0 (v(p+1)) (v(p+2)) (v p) ∈ (0,π)`（1765-1776） | `hB_pos` = `hpos (p+1)`、`hB_lt` = `hang (p+1)`；再经 `g482w3_azim_cycle`（x=v(p+1),y=v(p+2),z=v p）得 `A201`/`A012` 的 ∈(0,π) | V6 的核心角是 `A013`（`azim 0 (v p)(v(p+1))(v(p+3))`）；V8 的共面性判据用 `v(p+1)` 作基点 |
| `~coplanar {0,v p,v(p+1),v(p+2)}`（1780） | `hncop`：`AZIM_COND_FOR_COPLANAR (0,(v(p+1)),(v(p+2)),(v p))` + 集合换序 | V6 的集合是 `{0,v p,v(p+1),v(p+3)}`，基点 `v p` |
| `deform_simplex_edge_exists [V; id; const 0; v p; v(p+1); v(p+2); 1]`（1808） | `deform_simplex_edge_exists_p21 (Set.range v) id (fun _=>0) (v p) (v(p+1)) (v(p+2)) 1`；`hcross`：`(v(p+1)) ⬝ cross3 (v(p+2)) (v p) > 0`（`g482w3_cross_det_cyc` 循环置换） | V6：固定 `v p`、移动 `v(p+1)`，triple `(v(p+3),v p,v(p+1))`；V8：**固定 `v(p+1)`、移动 `v(p+1)` 本身**（deform 的 `v1`），triple `(v p,v(p+1),v(p+2))`，`hdist1` 变长边、`hdist2` 固定边 |
| `norm (f (v i) t) = norm (v i)`（1822-1831） | `hnormf`：`v i = v(p+1)` 支走 `(hdistf).2.2`，否则 `hfix` | V6 的分支点是 `v i = v p` |
| `ab4_assumption_reduction_sym`（1866） | `ab4_assumption_reduction_sym_p23`（V7 已证、标准三）；`hdistsym` 把 `hdist2` 换成 `dist (f(v(p+1))t) (v(p+2)) = dist (v(p+1)) (v(p+2))` | V6 用非 sym 版 + 固定边 `dist(v(p+3),f(v p)t)` |
| flat-angle skolem（1795-1807） | `hazPi`：`v i = v(p+3)` 支冻结三角 `(v(p+3), v p, v(p+2))`（`hsucc/hadd3` + `hfix`）；否则 `hang i` 使 `=π` 前件为空 | V6 冻结支是 `v i = v(p+2)`；V8 的 hang 排除点移到 `(p+3)` |
| `deform_azim_sum [v p; v(p+1); v(p+2); v(p+3)]`（1872） | `deform_azim_sum_p23` 第 1 次（`hAall`）：ha4=`A013`，hsum=`hsum1.symm`，hcase 取**右**支（冻结 `v p,v(p+2),v(p+3)`；要求 `0<A012<π`） | V6 该次是 `(v(p+3),v p,v(p+1),v(p+2))`、取右支冻结 `(v(p+3),v p,v(p+1))` |
| `deform_azim_sum [v(p+2);v(p+3);v p;v(p+1)]`（1891） | 第 2 次（`hBall`）：ha4=`E231`（`azim 0 (v(p+2))(v(p+3))(v(p+1))`），hsum=`hsum2.symm`，hcase 取**左**支（冻结 `v(p+2),v(p+3),v p`；要求 `0<A201<π`） | V6 该次是 `(v(p+1),v(p+2),v(p+3),v p)`、取左支冻结 `(v(p+1),v(p+2),v(p+3))` |
| `NONPLANAR_OPEN [const 0; const v p; f(v(p+1)); const v(p+2)]`（1926） | `NONPLANAR_OPEN_p14 (fun _=>0) (fun _=>v p) (fun t=>f(v(p+1))t) (fun _=>v(p+2)) 0`（`hNP`） | V6：`(0, f(v p), v(p+1), v(p+3))` |
| `WNWSHJT [v p; v(p+1); v(p+2)]`（1942） | `WNWSHJT_p14 (v p) (v(p+1)) (v(p+2)) f (-e') e'`（`hWall`）；`hWC` 化简为 `azim 0 (f(v(p+1))t) (v(p+2)) (v p) < π` | V6：`(v(p+3), v p, v(p+1))`，`hWC` 为 `F013` |
| `epsilon_hept`（1957） | 7 重 ε 等价 min 链：`e' → eBB → eA → eB → eNP → eW → e1 → e2 → e3' → e7 ≤ 1`（`epsilon_triple/pair_p21` + 投影 `h7e*`） | 同 V6 结构 |
| `LEMMA_1834976363`（1962-2075） | `LEMMA_1834976363_p22 h y1 y2 y3 y4 y5 y6 (y4-e7) (y4+e7)`，其中 `y1=‖v(p+2)‖, y2=‖v p‖, y3=‖v(p+1)‖, y4=dist(v p,v(p+1)), y5=dist(v(p+2),v(p+1)), y6=dist(v(p+2),v p)` | **六参数顺序按 HOL rel 313 重排**（V6 的 y1/y5/y6 顶点是 `v(p+3)`）；`hsub` 的 `deltaY` 用 `(u0,u1,u2,u3)=(0,v(p+2),v p,f)`、`upsX` 用 `(0,v p,f)` |
| `MMs_minimize_tau_fun`（2076-2100） | `MMs_minimize_tau_fun_p21 s 4 v (fun i => f(v i)t)`；`periodic_sum` 展开 4 项（`hSv/hSw`）；原子 `A012/A013/A023/A120/A230/A201/E231/B302/F012/F013/F120/F201/F230` | V6 原子集不同（`A013/A120/B301/A312/A231/A301/A123/D/F013/F120/F301/G301/D'`） |
| `tau3_azim`/`tau3_taum_nonplanar`/`taum_sym2`（2101-2115） | `htau_base`：triple `(v p,v(p+1),v(p+2))`；`htau_def`：triple `(f(v(p+1))t, v(p+2), v p)`（`taum` 两次 `g482w3_taum_cyc` 旋转） | V6 的变形 triple 是 `(f(v p)t, v(p+1), v(p+3))`；V8 因 `hWall` 给的是第二角 `<π`，必须用循环序 triple |
| 端点二选一（收口） | `by_contra` + `hab` → 1834 严格下降 vs 最小化 `≤`，`linarith` 反证 | 同 V6 |

## 3. 依赖件 axioms（全部 `#print axioms` 复核，`logs/ax_deps.log`，无一含 `sorryAx`）

| 件 | axioms |
|---|---|
| `ab4_assumption_reduction_sym_p23`（V7，本件重核） | propext, Classical.choice, Quot.sound |
| `deform_azim_sum_p23`（V5） | propext, Classical.choice, Quot.sound |
| `deform_simplex_edge_exists_p21` / `deformation_BBs_ALT_p21` / `MMs_minimize_tau_fun_p21` | propext, Classical.choice, Quot.sound |
| `tau3_azim_p21` / `tau3_taum_nonplanar_p21` / `g482w3_taum_cyc` / `g482w3_azim_cycle` | propext, Classical.choice, Quot.sound |
| `g482w3_deltaY_pos` / `g482w3_upsX_pos_of_not_col` / `g482w3_cross_det_cyc` | propext, Classical.choice, Quot.sound |
| `WNWSHJT_p14` / `NONPLANAR_OPEN_p14` / `deformation_subset_p14` / `azim_lt_pi_cross_p14` | propext, Classical.choice, Quot.sound |
| `LEMMA_1834976363_p22` / `INTERIOR_ANGLE1_AZIM_p22` / `LOCAL_FAN_AZIM_POS_p22` | propext, Classical.choice, Quot.sound |
| `vv_split_azim_alt_p21` / `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` / `AZIM_COND_FOR_COPLANAR` | propext, Classical.choice, Quot.sound |
| `notcoplanar_imp_notcollinear_fan` / `scs_lb_2_p22` / `xrr_simple_lower_bound_p22` / `xrr_simple_upper_bound_p22` | propext, Classical.choice, Quot.sound |
| `epsilon_triple_p21` / `epsilon_pair_p21` / `rho_rho_fun` / `taum_sym2` / `BBs_inj_p21` | propext, Classical.choice, Quot.sound |
| `periodic_mod_eq_p23` | propext（更强） |

## 4. 删除面 / 禁项 / 行数

- `git diff -U0 | grep -cE '^-  sorry$'` = **1**（恰 `BZQNDMN_p23`）。
- 新增行禁项扫描（`axiom`/`admit`/`native_decide`/`sorry`）= **0/0/0/0**。
- `git diff --stat` = `1 file changed, 607 insertions(+), 1 deletion(-)`。
- `git apply --check -p1` 在干净 HEAD worktree（`/tmp/vasbzq-w8-check`）= **RC 0**；
  应用后文件与车道文件 **sha256 完全一致**（`93593bf6…`）。
- 主仓 tracked 零改动；未 commit/push。

## 5. 验证口径

1. 岛编（单文件，`nice -n 19`，`-o /tmp/vasbzq-w8/LocalAuto23Vas.olean`）：
   **RC=0，error 0**，`declaration uses sorry` = 6（7→6）。见 `logs/c6.log`。
2. 探针（HEAD 侧用主池 olean；车道侧用 `/tmp/vasbzq-w8/lp` symlink farm）：
   14 名 axioms 仅第 8 行（目标件）变化；另 13 名逐行相同。
3. 依赖探针：32 件全部标准三（或更强），无 `sorryAx`。

## 6. 唯一偏离与说明（UNRESOLVED: 无）

- 证明体对 heartbeat 的需求略超文件全局的 5,000,000（V6 在 5M 内完成；V8 多出
  两个 `gz482w3_azim_cycle` 与一组更长的原子/rw 链）。实测：
  - 全局 5M：在 `hNP'` 处 `whnf` 超时（`logs/c2.log`，及声明级超时）；
  - 6M：RC=0、error 0（`logs/c4.log` 为全局 6M 实测）。
  - 最终形态在 `BZQNDMN_p23` 前加**仅作用本定理**的
    `set_option maxHeartbeats 6000000 in`，文件全局仍为 `5000000`（HEAD 原值），
    其余 13 条声明与选项逐字未动。这是纯性能开关，不改变任何陈述/证明义务；
    已记入本 DELIVERY 以免审计误判。
- 证明中未新增 `axiom`/`sorry`/`admit`/`native_decide`；未改陈述；未删其它 sorry。
- 卡点记录：首轮 11 error（`hC_pos` 口径错位、`set` 折叠后 rw 方向/自闭合、
  `tau3_taum_nonplanar` 的 `hNP` 集合序）；逐项按 HOL rel 与 kit 签名修正后清零。
  详见 `Evidence.md` E4。
