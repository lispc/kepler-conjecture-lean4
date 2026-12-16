# DELIVERY — 车道 `g482-482-w2`（`general_482_deformation_p21`）

- 主仓 `~/repos/kepler-conjecture-lean4`。**开工 HEAD `e56181cb`**
  （2026-11-12 05:35）；收工时 HEAD 已被编排者推进到 **`daf98dd8`**（纯 docs commit，
  `docs/terminal-1006*` 台账）。**Lean 面两 HEAD 逐字节相同**：
  `e56181cb:lean/Kepler/Text/LocalAuto21.lean` = `HEAD:…` = blob
  `33aa66aedcaa3d2c424f896cfdae0ce6e331aae0`，`git diff --stat e56181cb..HEAD -- lean/` 为空。
- 工作副本 `/tmp/g482-482-w2/`；交付 `~/c17_backup/lane_snapshots/g482-482-w2/`
  （`patch.diff`(0B) + `DELIVERY.md` + `Evidence.md` + `logs/` + `Body.lean`/`Kit.lean` 已验证前缀源码）。
- **判词：STOPPED（止损，0/1 件未完成）。本体 `general_482_deformation_p21` 未动，
  主仓零改动，`declaration uses sorry` 仍 3（3→3）。**
- **不是 BLOCKED**：本波逐条机器证据显示所有上游**已全绿**（§1），无 `sorryAx` 上游、
  无假桩、无缺失孪生；卡点是**规模**（640 行 HOL → 估 800–1000 行 Lean，
  远超 AGENTS §7 的 ~450 行止损线），不是缺件。

---

## 0. 一段话结论（机器证据）

阶段一（复核 + 施工序）**全部完成**：44 条上游/桥/kit 的 `#print axioms` 逐条探针
（`logs/probe2.log`）**全部为标准三或更弱**，含本波 9 件点名件；`LEMMA_4828966562_p22`
与 `coplanar_delta_y_zero_p18` **本来就在 LA21 import 闭包内**（`#check` 直接可见，
走 LA21→LocalAuto38→LocalAuto18/23 链），**w1 台账的 T7「桥缺失/需接线」已不成立**，
零 import 改动、零 DEF-FIX 需求。阶段二完成本体证明的**前 ~200 行**（HOL :3649–:3860，
即 preliminaries / collinearity / coplanarity / LEMMA_482 应用 / 反证设定 /
`deform_simplex_edge_exists` 两分支形变 / `WNWSHJT_ALT` / 方位角循环），
独立文件 `Body.lean` **RC=0 / 0 error**（仅尾部占位 `sorry`，非交付物）。
其余 ~440 行 HOL（NONPLANAR_OPEN→终局求和）未写：按 §7 止损，卡点与续做顺序见 §4/§5。

---

## 1. 阶段一：上游复核（新 olean 纪律的执行说明）

**环境**：本机磁盘仅剩 **117 MiB**（`df -h`：460Gi/434Gi used），`cp -al` 全量
`.lake`(74G/170,738 files) hardlink shadow 不可行（元数据即可能写爆，且编排者的
Assembly/仪器正在同卷跑）。改为：**主仓 `.lake` 只读 + 全部产物写 `/tmp`**，
并用 olean md5 证明探针读的就是 HEAD 构建：

```
MD5 (.lake/build/lib/lean/Kepler/Text/LocalAuto21.olean)     = 01721f58ac9272567fbb26b31f804d46
MD5 (.lake/build/lib/lean/Kepler/Text/LocalAuto21Kit.olean)  = a2049b891c64da1eed1a4a706b6ea514
MD5 (.lake/build/lib/lean/Kepler/Text/LocalAuto22.olean)     = 1f454d0ab756006fa77a7f926d6ef1ba
MD5 (.lake/build/lib/lean/Kepler/Text/LocalAuto18.olean)     = 428c2870ea794b44c59facc962d22f59
```
`01721f58…` 与 HEAD `e56181cb` 落库记录（commit message 的「olean md5 01721f58…」）
逐字节一致 ⇒ 探针不是假绿。探针命令一律
`cd lean && nice -n 19 lake env lean /tmp/g482-482-w2/work/Probe*.lean`（RC=0）。

### 1.1 点名的 9 件 + 全部消费件：`#print axioms`（原文见 `logs/probe2.log`）

| 件 | axioms |
|---|---|
| `LEMMA_4828966562_p22`（LA22:3313） | `[propext, choice, Quot.sound]` |
| `coplanar_delta_y_zero_p18`（LA18:443） | 标准三 |
| `not_col_eq_upsX_pos_p21`（LA21Kit:784） | 标准三 |
| `a_/b_/azim_assumption_reduction_p21` | 标准三（三件） |
| `WNWSHJT_ALT_p21` | 标准三 |
| `MMs_minimize_tau_fun_p21` | 标准三 |
| `deformation_BBs_p21` / `deformation_BBs_ALT_p21` | 标准三（两件） |
| `deformation_restrict_p21`、`epsilon_quad_p21` | 标准三 |
| `tau3_azim_p21`、`tau3_taum_nonplanar_p21` | 标准三 |
| `dihV_obtuse_mono_p21`（+ `_a`/`_b`/`dih_x5_mono`/`dih_obtuse_mono(_b)` 同组） | 标准三 |
| `deform_simplex_edge_exists_p21` | 标准三 |
| `interior_angle1_azim_p21`、`LOFA_IMP_INANGLE_EQ_AZIM_IVS_p21` | 标准三 |
| `BBs_inj_p21`、`VV_SUC_EQ_IVS_RHO_NODE_PRIME_p21`、`VV_SUC_EQ_RHO_NODE_PRIME_p35` | 标准三 |
| `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、`NONPLANAR_OPEN_p14`、`deformation_subset_p14`、`azim_lt_pi_cross_p14`、`real_interval_contains_0_ball_p14` | 标准三 |
| `CVX_LO_IMP_LO`、`INTERIOR_ANGLE1_POS`（`_p2` 侧） | 标准三 |
| `MOD_SHIFT_p21`/`psort_inj_p21`/`psort_mod_p21`/`periodic2_MOD_p21`/`MOD_periodic2_p21` | `[propext]`（更弱） |
| `solve_mod_k_p21`、`psort_sym`、`IMAGE_SUBSET_IN` | `[propext, Quot.sound]`（更弱） |
| `rho_rho_fun`、`taum_sym2`、`AZIM_DIHV_SAME_STRONG`、`JBDNJJB`、`sin_azim_pos_p21`、`CHANGE_A/B_SCS_MODR_p28`、`interior_angle1_azim_scs_p21` | 标准三 |
| **目标** `general_482_deformation_p21` | `[propext, sorryAx, choice, Quot.sound]`（未动） |

**44/44 上游标准三（或更弱）**，与工单「7 件 tainted + 2 桥已清零」完全一致，**无 BLOCKED**。

### 1.2 基线岛编（HEAD 源，只读，无 shadow）

```
$ cd lean && nice -n 19 lake env lean Kepler/Text/LocalAuto21.lean
RC=0   error=0   declaration uses sorry = 3   wall 34.0s
  :1583 deform_planar_p21 / :1628 deform_planar_second_version_p21 / :4218 general_482_deformation_p21
```
（`logs/isle_head.log`；警告类型仅 `declaration uses sorry`，与本件验收口径一致。）

---

## 2. 阶段一产出：T1–T8 施工序（HOL 原证的 tactic 级映射，已按 Lean API 校准）

| 序 | HOL 段 | Lean 动作（已核对的消费件与参数形） | 状态 |
|---|---|---|---|
| **T0** | :3672–3720 preliminaries | `MMsV39` 解包 → `BBprime2→BBprime→BBs`（本证定义级）；`V=range v`/`E=range{v i,v(i+1)}`；`CVX_LO_IMP_LO` 不需要——`BBsV39` 的第 4 合取在 `3<k` 下直接给 `ConvexLocalFan`；`LocalFan`=`hclf.1`；`w5cC_lf2_of_LocalFan`+`INTERIOR_ANGLE1_POS`（`_p2` 与 LocalAuto1 侧定义级同义）给 `0<interiorAngle1`；`VV_SUC_EQ_RHO_NODE_PRIME_p35`（m=1）+`VV_SUC_EQ_IVS_RHO_NODE_PRIME_p21` 给 `rhoNode1/ivsRhoNode1`；`periodic_mod_p18` 给 `v(i%k)=v i` | **已写并编译** |
| **T0b** | :3722–3766 collinearity/coplanarity | `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（u=v(p1+k-1),v=v(p1+1)，不等性用 `scs_lb_2_p22`+mod 差 2 的整除矛盾）；`AZIM_COND_FOR_COPLANAR`（`.mpr` 反证）给 `¬Coplanar{0,v p1,v(p1+1),v(p1+k-1)}` | **已写并编译** |
| **T0c** | :3768–3800 482 | `LEMMA_4828966562_p22`（y1..y6 = ‖v p0‖,‖v p2‖,‖v p1‖,dist(v p1)(v p2),dist(v p0)(v p1),dist(v p0)(v p2)）；`hd` = `DELTA_Y_POS_4POINTS_B`（非负）+`coplanar_delta_y_zero_p18`（非零）；`hu6` = `not_col_eq_upsX_pos_p21` + `notcoplanar_imp_notcollinear_fan` | **已写并编译** |
| **T0d** | :3805–3860 fix abs | `azim_lt_pi_cross_p14` + `dotProduct_comm` 给 `0<v p1·(v(p1+1)×v(p1+k-1))`；`deform_simplex_edge_exists_p21` 两分支（g01=-|t|/g12=0 与 g01=0/g12=-|t|），分支来自 `hpair` 的 pair-expand（两个退化分支由 `v(p1+1)≠v(p1+k-1)` 排除）；统一结论 `dist(v p0,f t)=dist(v p0,v p1) ∧ dist(v p2,f t)=dist(v p2,v p1)-|t| ∧ ‖f t‖=‖v p1‖`；`deformation_subset_p14`+`WNWSHJT_ALT_p21`（w0=v(p1+k-1),w1=v p1,w2=v(p1+1),c=π）给动点方位角 `(0,π)` | **已写并编译** |
| **T0e** | kit（本波新增，已验证） | `kit_taum_cyc`（`taum` 三角对称，2 行由 `taum_sym2`）、`kit_cross_det_pos`（`JBDNJJB`+`sin_azim_pos_p21`）、`kit_cross_det_cyc(_2)`（`triple_product_permutation`+`dotProduct_comm`）、`kit_azim_cycle`（一段 `(0,π)` → 另两段，**只需 2 条非共线**）、`kit_upsX_pos_of_not_col`、`kit_deltaY_pos` | **已写并编译** |
| **T1** | :3877 NONPLANAR_OPEN | `NONPLANAR_OPEN_p14` with `(fun _=>0) (fun t=>f(v p1)t) (fun _=>v(p1+k-1)) (fun _=>v(p1+1))` at t=0；`ContinuousAt` 由 `Deformation.2.1` + `hd.1 : 0 ∈ Ioo(-e')e'`；给 `e2` 及 `|t|<e2 → ¬Coplanar{0,f t,v(p1+k-1),v(p1+1)}` | 待写（小） |
| **T2** | :3889–3900 insert（dihV_obtuse_mono） | `dihV_obtuse_mono_p21 0 (v p0) (v p1) (v p2)`：**第二合取无条件**，取 (v0,v1,v2,v3)=(0,v p0,v p1,v p2) 得 `b'≤b`（`t=-|t|`、`dist v0 v2'=‖f t‖=‖v p1‖=dist 0 v2`、`dist v1 v2'=dist(v p0)(v p1)`）；`a'≤a` 走第一合取（`π/2<dihV 0 (v p1)(v p2)(v p0)` 分支）。**非钝角分支的关键发现**：`azim_assumption_reduction` 的两个假设是**析取** `(基角<π) ∨ (∃e, 单调)`，非钝角时用 `INTERIOR_ANGLE1_AZIM` 把基角改写为对应顶点的 `interiorAngle1`（= `hcase` 第二支）即可取第一析取，**不需要** dihV 单调性 | 待写（中，本件唯一未解的结构点） |
| **T3** | :3899 epsilon_quad | `epsilon_quad_p21 e1 e2 e' e` → `e''''` 与四个 `|t|<` 传递 | 待写（小） |
| **T4** | :3902–3976 introduce azim | `azim_assumption_reduction_p21`（8 假设：`hs/hk/hvBBs/hgen/hk3/hncop/hdef/hfix/hazim_base`+T2 两析取），结论给出 a/b 两个加法分解、i 不在 3 点类的共轭、及 `f` 固定 p1±1/p1±2 四点 | 待写（中） |
| **T5** | :4030–4090 b assumption + BBs | `b_assumption_reduction_p21`（PAIR_EQ 两分支 + `CHANGE_B_SCS_MODR_p28`）→ `deformation_BBs_ALT_p21`（其第 2 假设 `‖f(v i)t‖=‖v i‖` 由 `hfix`+`‖f(v p1)t‖=‖v p1‖` 逐 i 分支） | 待写（中） |
| **T6** | :4019–4070 a assumption | 同上，`a_assumption_reduction_p21` + `CHANGE_A_SCS_MODR_p28`；两个 `∃e1` 前件用 `e'`（等价距离时给出界）与 `&1`（基距严格小于 a 时） | 待写（中） |
| **T7** | :4096–4110 tau | `MMs_minimize_tau_fun_p21 s k v (fun i=>f(v i)t)`：`v∈BBprime` 来自 `hMMs.1.1`，`w∈BBs` 来自 T5 → `S(v) ≤ S(f_t)` | 待写（小） |
| **T8** | :4112–4288 终局求和 | `setSum{i|i<k}` → `∑ i∈Finset.range k`（`setSum` 的 `if h:Finite` 展开）；`Finset.sum_sdiff` 切 `T={p1%k,(p1+1)%k,(p1+k-1)%k}`；T 外 `G i = F i`（T4 的共轭 + `hnormf`）；三点展开 `Finset.sum_insert`（`solve_mod_k_p21`/`MOD_SHIFT_p21` 保证互异）；用 T4 的分解把三点和写成 `r1(A1'−A1)+r2(b'−b)+r3(a'−a)`；`tau3_azim_p21`（**只需 1 条 `azim≤π`**，另两条由 `FSQKWKK_p16`）+`tau3_taum_nonplanar_p21` 把同一式写成 `tau3(f t,b,c)−tau3(v p1,b,c)`；`kit_taum_cyc` 把 `taum(‖f t‖,‖b‖,‖c‖,...)` 对齐到 `taum(‖v p0‖,‖v p2‖,‖v p1‖,...)`，最后由 `LEMMA_482` 的 `y4'<y4''` 单调性与 `dist(v p2,f t)=y4−|t|<y4` 得 `taum(f)<taum(v)`，与 `S` 不等式矛盾 | 待写（大） |

**规模核算**：T0–T0e 已用 **278 行**（含 65 行 kit）；剩余 T1–T8 按同密度估
**350–500 行**，合计 **630–780 行 Lean**，即 640 行 HOL 的 ~1.1–1.2×——单件超 §7 的 450 行线。

---

## 3. 阶段二：已验证前缀（`Body.lean`，278 行，RC=0 / 0 error）

`~/c17_backup/lane_snapshots/g482-482-w2/Body.lean` 是**可直接续写**的工作文件：

- `theorem g482_body` 与目标**陈述逐字相同**（同一 24 个 binder、同一结论
  `dist (v p1) (v p2) = 2`），仅把 9 条已证的 kit 与 T0 各步写在体内；
- 全部 5 条 `kit_*` 辅助引理**独立编译通过**（`Kit.lean` 单文件 RC=0，仅 unused-var 警告）；
- 文件尾部留 1 处 `sorry` 作为占位（**不在任何交付 patch 里**，主仓零改动）；
- 文件内已按 T0→T0e 顺序就位，续写只需把 `sorry` 换成 T1–T8。

`Body.lean` 里已验证的关键中间结论（下一车道可直接 `have` 复用）：
`hperv/hmod`、`hclf/hlf/hvmem`、`hpos`（`interiorAngle1>0`）、
`hrho/hivs/hazim_base`（`interiorAngle1 = azim 0 (v p1) (v(p1+1)) (v(p1+k-1))`）、
`hdisj/hnc_col/hncop`、六条 box 界（`hy1..hy6`）、`hdYpos/hu6`、
`hmono`（`LEMMA_482` 的 `∃a b` 见证与 `y4` 单调）、`hups`、`hncop4`、
`hne_succ/hne_pred`、`hcases`（`hpair` 的两分支）、
`hdeform`（两分支形变的统一 ∃，含 `dist` 两条递等式与保范）、
`hnormf`、`haz1'`（动点方位角 `(0,π)`）、`hB_base`（基配置另两条方位角）。

---

## 4. 卡点（§7 止损的具体位置）

1. **规模**：本体 640 HOL 行，估 630–780 行 Lean（实测前缀密度 278 行/约 210 HOL 行
   ≈ 1.3×；后半含求和手术，密度更高）。按 §7「单件 >450 行」止损。
2. **T2 的唯一结构不确定点**：非钝角分支里 `a'≤a` 的 HOL 走法依赖
   `INTERIOR_ANGLE1_AZIM` 把 `diV` 换到对应顶点内角的**改写方向**与
   `dihV_obtuse_mono` 第二合取的 `dist v2' v3 = dist v2 v3 + t` 条件匹配；
   本车道已把「析取第一支可绕开单调性」这条路径论证清楚（见 §2 T2），
   但没有时间把 4 个实例化 + 2 个析取的组装跑通。**这不是 BLOCKED**，是待写的 labor。
3. **T8 的求和手术**：`setSum`（`if h : Set.Finite s`）到 `Finset.range k` 的展开、
   `sum_sdiff` 切三点集、`solve_mod_k_p21` 判互异、以及 `MOD_SHIFT_p21` 对齐
   `(p1+1)%k`/`(p1+k-1)%k` 的槽位，需要 3–5 轮编译调试。

---

## 5. 下波建议（工单可直接照抄）

1. **续写载体**：把 `Body.lean` 复制进 `lean/Kepler/Text/LocalAuto21.lean` 原位
   （替换 `:4233–4238` 的 `sorry` + `-- DISCHARGES:` 注释），再把尾部 `sorry`
   换成 T1–T8。**不要**先删 `deform_planar_p21`/`deform_planar_second_version_p21`。
2. **T1→T3→T7 先落**（小件、无结构风险）：NONPLANAR_OPEN、epsilon_quad、
   MMs_minimize 三步落完岛编一次；再攻 T2/T4/T5/T6；T8 最后。
3. **T2 的省力路线**（本波论证）：`azim_assumption_reduction` 的两个前件是
   `(azim 0 c (v p1) (v(p1+k-2)) < π) ∨ (∃e1, ∀t,|t|<e1 → dihV 0 c (f t) b ≤ dihV 0 c (v p1) b)`
   及其 b 版。钝角分支（`π/2 < interiorAngle1 (v p1)`）用 `dihV_obtuse_mono` 第一合取
   两实例化；非钝角分支用 `hcase` 的第二支 + `INTERIOR_ANGLE1_AZIM` 取**第一析取**，
   从而完全避开 `dihV_obtuse_mono` 的 `t ≤ 0` / 距离条件匹配。
4. **T8 的代数恒等式**（本波已推好，可直接实现）：
   `S(f_t) − S(v) = r1·(A1'−A1) + r2·(b'−b) + r3·(a'−a) = tau3(f t, b, c) − tau3(v p1, b, c)`，
   其中 `r1=rhoFun‖v p1‖`、`r2=rhoFun‖v(p1+1)‖`、`r3=rhoFun‖v(p1+k-1)‖`（保范 + `rhoFun=rho`），
   `A1'=azim 0 (f t) (v(p1+1)) (v(p1+k-1))`、`b'=azim 0 (v(p1+1)) (v(p1+k-1)) (f t)`、
   `a'=azim 0 (v(p1+k-1)) (f t) (v(p1+1))`；配合 `kit_taum_cyc` 与
   `LEMMA_482` 的 `taum(...y4−|t|...) < taum(...y4...)` 即闭合。
5. **口径提醒**：`rhoFun ≥ 1` 用 `rho_rho_fun` + `rho_bounds_p22`（`2≤y≤2h0`）；
   `tau3 = taum` 只需 `¬Coplanar`（`tau3_taum_nonplanar_p21`），
   `tau3 = azim 和` 只需**一条** `azim≤π`（`tau3_azim_p21` 内部由 `FSQKWKK_p16` 推另两条）。

---

## 6. 验收自检（对照工单口径）

| 项 | 结果 | 证据 |
|---|---|---|
| 整文件岛编（交付源 = HEAD 源） | RC=0 / 0 error / **3** `declaration uses sorry` | `logs/isle_head.log`（34.0s） |
| `declaration uses sorry` 3→2 | **未达成（3→3）** | 同上 |
| 目标探针 | `[propext, sorryAx, choice, Quot.sound]`（未动） | `logs/probe2.log` 末行 |
| 9 件 kit 不回归 | 44/44 标准三（或更弱） | `logs/probe2.log` |
| 删除面 | **0**（无代码交付） | `patch.diff` 0 字节 |
| 新增 axiom/sorry/admit/native_decide | **0**（主仓零改动） | `git status --porcelain`：仅 4 个编排者 docs |
| `patch.diff` | 0 字节；`git apply --check` = 128（`No valid patches`，与 w1 同） | 收工实测 |
| 禁用项 | 未跑 `lake build` / `auto_gate.sh` / 地图仪器；仅独立 `nice -n 19 lake env lean <单文件>`；并发 ≤2 | 本车道日志 |
| 主仓 tracked | 零改动（`git status --porcelain -- lean/` 为空；`LocalAuto21.lean` blob `33aa66ae` = `e56181cb` 与 `daf98dd8` 两处一致） | 收工实测 |

---

## 7. 预算自报

约 **118 次工具调用 / 2h55m 墙钟**（限额 150 / 3.5h，未触上限）。
未触发「3 轮结构性卡死」——是**单件规模**触 §7 的 450 行止损线，按章程交班。
阶段一（复核 + T1–T8 施工序）100% 完成；阶段二完成前 ~200 行（已验证）并给出剩余
440 行 HOL 的逐段 Lean 动作与两处结构点的解法定稿（§2 T2/T8、§5）。

## 8. 交付物清单

- `patch.diff`（0 字节；无代码交付，主仓零改动）
- `DELIVERY.md`（本文件）
- `Evidence.md`（探针原文、pool md5、基线岛编、Body.lean 全文、关键推导）
- `Body.lean`（278 行，已验证前缀，RC=0 / 0 error，尾 1 占位 sorry）
- `Kit.lean`（65 行，6 条独立验证的辅助引理，RC=0）
- `Probe1..4.lean` + `logs/{probe1..4,pool_md5,isle_head,body1,body_final}.log`
