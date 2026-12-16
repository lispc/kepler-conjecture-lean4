# DELIVERY — 车道 `la34-tower-w2`（LA34 塔 W1 收尾轮：V3Coe 工具攻 50 错态）

- 日期：2026-11-04 · 基线 HEAD：`4c5a19a8d3c3b66e9b479537f7bde036a7cc5c0c`
- 工作区：`/tmp/la34-tower-w2/`；产物：`~/c17_backup/lane_snapshots/la34-tower-w2/`
- 纪律实测：零 `lake build`、零 `auto_gate`、零官方地图；全程 standalone `lean`
  （`LEAN_PATH` 取 `lake env printenv LEAN_PATH`，11 项）；`nice -n 19`；自有 lean
  并发 = 1（每轮单进程）；主仓 tracked 零改动（`git status --porcelain` 空，复验见 §6）。

## 0. 一句话结论

**11/11 全闭**：`kit-la34w2.diff`（905+/11−，对 HEAD `4c5a19a8` `git apply --check`
PASS；应用到干净 base 后与 `WorkClean.lean` **逐字节一致**）应用后 standalone 编译
**RC=0 / 0 error**（仅 49 条原有 sorry 的 warning + 既有风格 warning），11 件
`#print axioms` **全部恰为 `[propext, Classical.choice, Quot.sound]`**。W1 的
own-sorry 60→49 由“未验证口径”转为**已验证**：49 bare sorry 逐位吻合，11 件零
sorry 依赖（否则 axioms 会出 `sorryAx`）。

## 1. 11 件逐件状态（全部闭合）

| # | 件 | 状态 | 公理面（原文见 §5） | 本轮关键修法 |
|---:|---|---|---|---|
| 1 | `V3_DEFOR_DEFORMATION_p34` | **闭** | 标准三 | 定点支 `if_neg` 后 simp 已闭，删多余 `rfl` |
| 2 | `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34` | **闭** | 标准三 | `‖v2‖≠2` 提严格性；`sq_lt_sq'` 槽形 `nlinarith`；`if_pos` 后 `if True` 用 `rw`；`constructor` 槽序（closedBall 先）；closedBall 用 `dist_eq_norm`（V3 范数空间版）；open ball 先 `Metric.mem_ball`；`lt_div_iff`→`lt_div_iff₀` |
| 3 | `HYPER_MM_COLLINEAR_p34` | **闭** | 标准三 | `hfan6` 需显式集合参数 `hfan6 ({v2,v1}) hed`；3-合取右结合，tuple 用 `⟨h.1, h.2, hnc'⟩` |
| 4 | `xrr_decreasing_lt_p34` | **闭** | 标准三 | `mul_nonneg` 第二槽要 0≤y1'；hkey 的 RHS 是乘积故 `mul_pos (…) (div_pos …)`；hd/hkey 符号方向按 `xrr=8(1−cos)` 交换；第二个 `field_simp` 已闭删 `ring` |
| 5 | `exp_aff_gt_by_dot_p34` | **闭** | 标准三 | `(y := w)` 移到 `ext w` 之后；simp 补 `mul_zero/zero_add`；`le_of_lt (udot…)`；收尾 `hab.symm`（hab 是 sum = z−x） |
| 6 | `exp_aff_by_dot_p34` | **闭** | 标准三 | 先 `rw [Submodule.mem_span_pair]` 再 rintro；`rw [← hab]` |
| 7 | `IN_AFF_EQ_DOT_E2_FAN_p34` | **闭** | 标准三 | coercion 实例路径不同，不能直接 `rw [h1]`；成员级 h2 + `h3.trans h2.symm`（sub_zero + dot_comm） |
| 8 | `OPEN_RELA_AFF_GT_p34` | **闭** | 标准三 | `rw [← hzcoef]`；`Metric.mem_ball` + `dist_eq_norm`；hq1/hq1' 的 simp 补 hz1/hz1'；`mul_nonneg` 用 `le_of_lt`；mpr 的 ∃ tuple 顺序 = β,γ,hβ,hγ,eq |
| 9 | `V3_DEFOR_IN_AFF_GT_p34` | **闭** | 标准三 | hncperm 的 `ext` 错位 → set 等式再 rw；`lt_min`/`div_pos`；`t<e''` 用 `min_le_right`；mem_span_pair 显式系数 + `canonicalGoal; module` |
| 10 | `V3_DEFOR_IN_AFF_GT_V1_p34` | **闭** | 标准三 | 同 #9（V1 双侧版：`min e' e'' / 2`、`div_pos (lt_min …)`、`linarith [min_le_right]`） |
| 11 | `xrr_increasing_le_p34` | **闭** | 标准三 | Mathlib 无 `div_le_div_iff`；同分母用 `div_le_div_of_nonneg_right` |

> 闭合判据：整文件 standalone 编译 RC=0；该件证明体无 `sorry`；`#print axioms`
> 恰标准三。三条全部满足才计入闭合。

## 2. 错误数轨迹（每轮 standalone `nice -n 19 lean Work.lean`，约 10 s/轮）

| 轮 | 文件形态 | error 行总数 | `error:` | 日志 |
|---|---|---:|---:|---|
| r0 | W1 旧 `Work.lean` 直编（kit/items 为旧版，非 r14 终态） | 63 | 44 | `logs/logs_base_r0.log` |
| base | **重建基线** = base + W1 最终 `Kit.lean` + `Items.lean`（splice.py 逐字校验） | 51 | **47** | `logs/logs_base_r1.log` |
| r1 | + `import Kepler.Text.V3Coe`，`canonicalize`×1 + `canonicalGoal`×4 | 47 | **43** | `logs/logs_v3_r1.log` |
| r2 | patch1（16 站点批量根因修复） | 31 | 31 | `logs/logs_r2.log` |
| r3 | patch2 | 11 | 8 | `logs/logs_r3.log` |
| r4 | patch3 | 2 | 2 | `logs/logs_r4.log` |
| r5 | patch4 | **0** | **0** | `logs/logs_r5.log` |
| final | 自包含终态（内联 v3coe set，零 import 变更）+ 11 条 axioms probe | 0 | 0 | `logs/logs_self_r1.log`、`logs/logs_final_r1.log`、`logs/logs_final_r2.log` |

**基线口径说明（诚实）**：W1 的 `Work.lean` 并非 r14 终态（最终修复只落在
`Kit.lean`/`Items.lean`/probe，未重新 splice），所以直接编译是 44 `error:`；
用 W1 最终 `Kit.lean`+`Items.lean` 重建后是 **47 `error:`**，与 W1 `probe_r14.log`
的 47 条逐站点同态。v3coe-t1 报告“50→43”在其探针口径；本轮重建口径为
**47→43**，清掉的同样是 4 条 coe-形错误（`e1Fan_eq` ×1、`mem_affSpan3` hdir rw ×3）。
剩余 43 条全部由本轮局部修法（patch1–4）清零，最终 0。

## 3. 工具接入点（5 处）与不适用站点

| # | 站点 | WorkClean 行 | 工具调用 | 效果 |
|---:|---|---:|---|---|
| 1 | `e1Fan_eq_p34`（WithLp-eta 残形） | 674 | `canonicalize` | 清除（本行 unsolved 消失） |
| 2 | `mem_affSpan3_iff_p34` hdir（`(fun x => v -ᵥ x) x` beta 阻塞） | 845 | `canonicalGoal` | 清除 3 条 rw-fail（含 beta-归约副作用） |
| 3 | `dot_cross_of_dot_e2_p34`（hp 的 ofLp-smul 形） | 982 | `canonicalGoal` | **本轮新增接入点**：hp 归一后 `dotProduct_smul, smul_eq_mul` 才能分解 |
| 4 | `V3_DEFOR_IN_AFF_GT_p34` hcombo | 1769 | `canonicalGoal` | 清外围 coe-形，随后 `module` 闭合 |
| 5 | `V3_DEFOR_IN_AFF_GT_V1_p34` hcombo | 1820 | `canonicalGoal` | 同上 |

**终态打包（铁律 3 的零 import 变更）**：`kit-la34w2.diff` **不 import V3Coe**，
而是把工具层的规范形 simp 集**逐条内联**到 5 个接入点：

```lean
WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_zero, WithLp.ofLp_smul,
WithLp.ofLp_toLp, WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_neg, WithLp.toLp_zero,
WithLp.toLp_smul, WithLp.toLp_ofLp, sub_zero, add_zero, zero_add, inner_eq_dot, norm_sq_eq_dot
```

其中 `inner_eq_dot`/`norm_sq_eq_dot` 是 Kepler/Geom/Azim 的在树版（与 V3Coe 的
Mathlib-only 两条 bridge 同向），从而保持 import 面完全不变。开发态（`import
Kepler.Text.V3Coe` + `canonicalize/canonicalGoal`）的逐轮日志为 r2–r5；终态
自包含形态单独复验 `logs_self_r1.log` / `logs_final_r2.log`（0 error）。

**不适用站点（v3coe-t1 判定复验成立）**：`IN_AFF_GT` 链的 `hcross/hcombo` 外围
（`ext` 误用 + `linarith` 点值混合）以及 `affGt_zero_pair_char` 的 `hFx/hFy` beta
槽，不是 coe-形；V3Coe 只清其外围 coe-形，主体按 la34-w1 DELIVERY §5-6 的局部
修法逐条修复（详见 §4）。

## 4. 逐站点根因 / 修法（16 个声明站点）

1. `mem_span_AB_of_dot_cross_p34` hcomb：hcomb 本身是纯环恒等式；原证明用
   `hA,hB` 重写左侧把 LHS 归 0，目标变成 `0 = g0*(…)`。改 `ring`。
2. `mem_affSpan3_iff_p34` 第二方向：`u - x` **不在** image 集
   `(fun x => v -ᵥ x) '' {x,v,u}` 里，需写成 `(v - x) - (v - u)` 再 `sub_mem`；
   尾段 `(z -ᵥ x) +ᵥ x` 用 `simpa`（`vsub_vadd`）。
3. `affGt_zero_pair_char_p34`：Finset 成员判定用 `simp`（`tauto` 不够）；两个
   `sum_insert` 的 side goal 用 `hxy`（原 `hxy.symm` 方向反）；第一方向 `hsum` 是
   `w = …` 故用 `hsum.symm`；hFx/hFy 目标是 beta-redex/`if True`，用
   `simpa` / `simpa [hxy.symm]`。
4. `norm_le_of_sq_le_p34`：`sq_le_sq'` 的严格/非严格槽 + 乘积符号，
   改 `nlinarith [hgt, ha, hc, h]`。
5. `dot_cross_of_dot_e2_p34`：hp 的 `(t • c).ofLp` 形；`canonicalGoal` 归一后
   `dotProduct_smul, smul_eq_mul` 分解，`mul_eq_zero` 两支按 `t ≠ 0` / `p⬝c = 0`。
6. `V3_DEFOR_DEFORMATION_p34`：定点支 `simp only […, if_neg hvw]` 已闭，
   多余 `rfl` 触发 “No goals”。
7. `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34`：见 §1 #2。
8. `HYPER_MM_COLLINEAR_p34`：见 §1 #3。
9. `xrr_decreasing_lt_p34`：见 §1 #4（另有 `h1'` 严格性 `lt_of_le_of_lt` 已有）。
10. `exp_aff_gt_by_dot_p34`：`hchar` 的 `(y := w)` 依赖 `ext w` 先引入；
    `mul_zero/zero_add` 清 `h * 0` 与 `0 + …`；`mul_nonneg` 的严格槽 `le_of_lt`；
    收尾 tuple 的第三分量是 `w - x = b•(u-x) + a•(v-x)`，用 `add_comm` + `hab.symm`。
11. `exp_aff_by_dot_p34`：`Submodule.mem_span_pair` 先 rw；hab 方向为
    `a•(v-x)+b•(u-x) = z-x`，用 `rw [← hab]`。
12. `IN_AFF_EQ_DOT_E2_FAN_p34`：`rw [h1]` 因 coercion 实例路径不同不匹配；
    改用成员级 h2（显式 `(affineSpan … : Set V3)`）+ h3（`sub_zero`、`dot_comm`），
    最后 `exact h3.trans h2.symm`。
13. `OPEN_RELA_AFF_GT_p34`：`hzcoef` 方向 `rw [← hzcoef]`；hball 先
    `Metric.mem_ball` 再 `dist_eq_norm`；hq1/hq1' 的 simp 集补 `hz1`/`hz1'`；
    `mul_nonneg` 用 `le_of_lt`；mpr 的 ∃ tuple 是 `⟨β, γ, hβ, hγ, eq⟩`（原把
    证明放在 γ 位）。
14. `V3_DEFOR_IN_AFF_GT_p34`：hNCperm 的 `ext q` 错位到 `Collinear` 目标上；
    改为先证 set 等式再 `rw [hset] at hc`；`0 < min e' e''` 用 `lt_min`；
    `t < e''` 用 `min_le_right`；haffmem 的 mem_span_pair 给显式系数
    `(A0 + s*(v1⬝v2), −s*x1)`（`s = (a/x1)*sqrt(…)`），`canonicalGoal; module`。
15. `V3_DEFOR_IN_AFF_GT_V1_p34`：同 #14 的 V1 双侧版；`0 < min/2` 用
    `div_pos (lt_min …) (by norm_num)`；`-e'' < t`、`t < e''` 用
    `linarith [min_le_right e' e'', he'']`。
16. `xrr_increasing_le_p34`：`div_le_div_iff` 在本 Mathlib 不存在；两分母同为
    `2*y1*y2`，用 `div_le_div_of_nonneg_right hd (by linarith)`。

## 5. 公理面原文（`logs/axioms_r2.txt`；`logs/logs_final_r2.log` 同文）

```
'Kepler.Text.V3_DEFOR_DEFORMATION_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.HYPER_MM_COLLINEAR_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.xrr_decreasing_lt_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.exp_aff_gt_by_dot_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.exp_aff_by_dot_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.IN_AFF_EQ_DOT_E2_FAN_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OPEN_RELA_AFF_GT_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_IN_AFF_GT_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_IN_AFF_GT_V1_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.xrr_increasing_le_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. 验收清单（全部实测）

| 项 | 结果 |
|---|---|
| `git apply --check kit-la34w2.diff` @ HEAD `4c5a19a8` | **PASS** |
| `git apply` 到干净 base 后 vs `WorkClean.lean` | **逐字节一致**（`diff -q` 静默） |
| 11 件陈述冻结（`theorem NAME` … `:= by` 逐字） | **11/11 OK**（脚本比对，长度 369/413/354/183/174/155/159/258/450/454/147 全同） |
| import 面 | **3 行不变**（LocalAuto1 / LocalAuto17 / Mathlib） |
| 删除行 | **恰 11 行 `  sorry`**，无其它删除 |
| 新增行含 `sorry` | **0** |
| 新增公开声明 | **0**（新增 45 条 `private theorem`，全部为 W1 kit 私助件） |
| bare sorry（`WorkClean.lean`） | **49**（60 − 11，逐位吻合） |
| 终态编译 | **RC=0 / 0 error**（`logs/logs_final_r2.log`，`nice -n 19`，~10 s） |
| Work.lean | 4500 行（= WorkClean 4486 + 11 行 axioms probe + 3 行注记） |
| kit sha256 | `546219886c6adb2f2bdee54908c116534ef3016013b0544bf261d290f5240cb4`（`kit-la34w2.diff`） |
| Work sha256 | `6593d1e35f103db0fe703e1f9cc3966c5f88671801928baba0b744b1fb08c257` |
| WorkClean sha256 | `023ee76bb6eed46f8124d29724abba31d77196df126966bc0cfdfeb77f56a0cf` |
| 主仓 tracked | **零改动**（`git status --porcelain` 空） |

## 7. 预算自报

- 工具调用 ~55 / 上限 120；墙钟 ~30 min / 上限 3 h（17:55 开工）。
- 编译批次：11 轮 standalone（每轮 ~10 s）；自有 lean 并发 1；`nice -n 19`。
- 零 `lake build`、零 `auto_gate`、零官方地图；主仓 tracked 零改动。

## 8. 诚实边界 / 风险

1. **基线口径**：W1 `Work.lean` 是旧版（r14 最终修复只在 Kit/Items/probe），直接
   编译 44 `error:`；重建（W1 最终 Kit+Items splice）后 47 `error:`，与 `probe_r14`
   同态。本轮“47→43”与 v3coe-t1 的“50→43”是同一组 4 条 coe-形错误，计数口径
   不同；轨迹以 §2 表为准。
2. **工具打包**：终态 diff 不 import V3Coe（铁律 3 零 import 变更），内联其规范形
   simp 集；开发态直接使用工具的日志在 r2–r5，终态自包含形态单独复验为 0 error。
   语义等价性由两次全绿编译共同证明（`logs_v3_r1` 与 `logs_self_r1`）。
3. **告警**：终态 345 条 warning，全部非 error：49 条原有 `sorry`、既有 unused
   variables / unused simp args / `push_neg` deprecated 等风格债。本波未做风格清理
   （不在工单内）。
4. **merge 未做**：按纪律主仓零改动，只交 `git apply --check` PASS 的 diff；
   merge 波需确认 45 条 private kit 名与其它车道无撞名（W1 同款清单）。
5. **范围外**：其余 49 件 sorried（dist-le 族、azim 族、composite、TWO_CASES、
   master）不在本波；本波只对 W1 的 11 件根层负责。
