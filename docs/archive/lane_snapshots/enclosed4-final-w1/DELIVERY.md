# DELIVERY — enclosed4-final-w1（LA38 enclosed 集群收官三件套 **3/3 DISCHARGED**，OCBICBY 4T3 收口供料全链）

车道：`enclosed4-final-w1`（lean 车道）。基线 HEAD：`1dcbe0cd`（2026-11-14 开工核面
`git log --oneline -3 -- lean/Kepler/Text/LocalAuto38.lean`：tau_x 解锁波后 LA38 未动；
交付前同命令复核未变）。**主仓 tracked 零改动**（全程 `/tmp/enclosed4-final-w1/`
工作区，`patch.diff` 由编排者应用）。

## 0. 判词

**FULL DELIVERY：三件全部真证，`#print axioms` 三件套均恰 `[propext, Classical.choice,
Quot.sound]`，编译 RC=0、error 0。**

- `CAYLEYR_5POINTS`（**新件**，LA38 enclosed 集群区，muR_ALT 之前）：树内原零命中。
- `enclosed4_lemma`（LA38 原 sorry）：body 真证，**陈述逐字未动**。
- `vv_enclosed4`（LA38 原 sorry）：body 真证，**陈述逐字未动**。
- LA38 sorry 计数 38 → 36（净 −2，每删一笔同 patch 有真证明；新 helper 零 sorry、
  零 axiom、零 native_decide）。

验证（logs/ 均本车道亲跑）：
- 直编 `lake env lean /tmp/enclosed4-final-w1/b/LocalAuto38.work.lean` → **RC=0、
  error 0**（logs/build16.log）。
- 拼接探针（`b/probe_axioms.lean` = 交付文件 + 文件尾 `#print axioms` 三条，
  主文件尾零 `#print`——全文件唯一 `#print` 字样在 HEAD 既有注释 LocalAuto38:113）：
  ```
  'Kepler.Text.CAYLEYR_5POINTS' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.enclosed4_lemma' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.vv_enclosed4' depends on axioms: [propext, choice, Quot.sound]
  ```
  （logs/probe_axioms.log 原文。）
- `git apply --check patch.diff` @ HEAD `1dcbe0cd` → **PASS**（本车道实测）。
- 陈述 byte 级对 diff 核对：两件的 theorem 头与 HEAD 逐字一致（diff 仅体部）。
- 预算：patch +725/−8（净 +717 行，**超 ≤450 行软预算**——原预算按「CAYLEYR 若
  >200 行可先交两件」设，实测三件一次全通；增量来自 13 个私 helper，把 HOL 散在
  tame_lemmas/collect_geom/leaf_cell 的 reflection/quadratic/spin 机件在 LA38 内
  自洽重建——逐个说明见 §2）。调用 ~20 lean，≤180 ✓。

## 1. 新 import（patch 头部 +3 行）

`PackingAuto12`（`AFF_GE_2_2`）/ `PackingAuto18`（chi_msb 族：`chi_msb_swap_23`/
`chi_msb_additive_d`/`CHI_MSB_ADDITIVE`/`AFFINE_IMP_CHI_MSB_0`/`CHI_MSB_COPLANAR`/
`POS_EQ_NOT_COPLANANR`/`coplanar_eq_coplanar_alt`/`delta_delta_x`）/
`LocalAuto21Kit`（`not_col_eq_upsX_pos_p21`）。环检验（传递闭包脚本）：
三者均不触达 LocalAuto38 ✓。四合一探针（LA38+三新 import 同文件）编译通过，零
命名冲突 ✓。

## 2. 逐件

### 2.1 `CAYLEYR_5POINTS`（新 theorem，HOL `CAYLEYR_5POINTS`，collect_geom2.hl:210-265）

- **陈述**：`∀ x1..x5 : V3, cayleyR (dist x1 x2 ^ 2) … (dist x4 x5 ^ 2) = 0`
  （10 个两两平方距槽 = HOL redo 族逐字口径）。
- **路线**（忠实复刻 HOL Nov-2014 redo 三板）：
  1. `p38_span4_cases`（HOL `lemma_span4_cases` :118-136）：四点中一点是其余三点
     线性组合。分支：(i) 六点两两不等 ⇒ `![a,b,c,d]` 线性相关
     （`LinearIndependent.fintype_card_le_finrank`：4 > finrank V3 = 3
     (`finrank_euclideanSpace`)，`Fintype.not_linearIndependent_iffₛ` 取 f g 差
     得 `∑ c' i • v i = 0` 且 `c' i₀ ≠ 0`，`fin_cases i₀` 四支各自用
     `inv_smul_smul₀` 解出显式系数）；(ii) 退化六分支（`by_cases` 级联，显式
     系数 0/0/1 型）。**linarith 不可用**（目标是 V3-值等式）——隔离步走
     `add_eq_zero_iff_eq_neg` .mp + `module` 收口（两个车道实烧雷区）。
  2. `p38_cayleyR_5points_simple`（HOL :176-206）：第五点为前三点（从原点）
     线性组合时行列式消失。全部平方距经 `Kepler.Geom.norm_sq_eq_dot`（‖x‖² =
     x⬝ᵥx）+ `WithLp.ofLp_sub` 化为点积，6 个点积原子 + t2 t3 t4 纯 `ring`
     （`unfold cayleyR` + maxRecDepth 65536）。
  3. `p38_cayleyR_perm2/3/4`（HOL 三处 `TYPIFY_GOAL_THEN` 循环置换恒等式，
     :238-262）：纯多项式恒等式，逐字抄 HOL 槽位表，ring 验证。
  4. 主定理：WLOG 平移到原点（HOL `CAYLEYR_5POINTS_WLOG_0` :140-；dist 换算走
     `sub_sub_sub_cancel_right`/`norm_sub_rev`），span4 四分支 + perm 对齐 +
     `dist_comm` 修整（分支顺序与 span4 析取序有一个错位，首版踩过、已对 HOL
     逐支核对）。
- 行数：陈述 5 + 证明 34；helper 簇 ~200 行。

### 2.2 `enclosed4_lemma`（HOL terminal.hl:1623-1740，陈述未动）

- **关键绕道（绕开 `cayleytrP38` 桩）**：HOL 证用 `LTCTBAN`（cayleyR 对 x45 二次，
  线性系数 cayleytr）+ `DISCRIMINANT_OF_CAY`。本证把线性系数 **inline 为
  `cayleyR (…, 1) − cayleyR (…, 0) − a`**（q 为二次 ⇒ β = q(1)−q(0)−α，纯
  恒等式，零 cayleytr）：
  - `p38_cayleyR_quadratic`（LTCTBAN 形，inline 系数）；
  - `p38_cayleyR_disc5`（GJWYYPS/DISCRIMINANT_OF_CAY 合成形：
    `L² − 4·a·c = 16·deltaY(…)·deltaY(…)`，槽位与 HOL `delta_x12 x13 x14 x23 x24
    x34`/`delta_x12 x13 x15 x23 x25 x35` 经 `delta_delta_x` 对上——两个 delta_y
    因子 = 树内 `DELTA_Y_POS_4POINTS (0,v0,v2,v1/v3)` 实例，非负性闭环）；
  - `p38_quadRootPlus_disc0`/`p38_quadRootPlus_gt`（HOL Tame_lemmas
    `quadratic_root_plus_disc0_eq`/`_gt_eq` 逐句重证：disc=0 ⇒ 根 = −b/2a；
    有较小第二根 ⇒ +根即大根，经 `abs_cases` + `div_le_div_of_nonneg_right`）。
- 主流程：`CAYLEYR_5POINTS (0,v0,v2,v1,v3)` 给 `x45v := dist v1 v3 * dist v1 v3`
  为根（muRP38 与 CM 实例槽位逐字对齐，`dist_comm v2 v1` 一处置换）；判别式
  ≥0；disc=0 分支直取；disc>0 分支用 **reflection**（`p38_reflection`，镜面
  span{0,v0,v2} 的法向 `v0 ⨯₃ v2`）造严格更小根：全部镜面距经
  `p38_dist_reflection_special`（HOL `dist_reflection_special`）保持
  （0/v0/v2 与法向正交：`dot_self_cross`/`dot_cross_self`），第二 CM 实例给
  反射点根，严格性 `y < x` 来自 `p38_dist_reflection_lemma`（HOL
  `dist_reflection_lemma`）+ chi 符号积 <0（chi=0 ⇒ `CHI_MSB_COPLANAR` ⇒
  `p38_coplanar_deltaY_zero`（HOL `coplanar_delta_y_zero` 向向重证，
  LocalAuto21 同名件在环内不可 import）⇒ 对应 delta=0 ⇒ disc=0 矛盾）；
  `p38_upsX_dot`（HOL `NORM_CROSS_PRODUCT_UPS_X`：ups_x = 4‖u×v‖²，Lagrange
  分量恒等式）给法向非零。
- 行数：体 ~185 行 + 7 私 helper ~180 行。

### 2.3 `vv_enclosed4`（HOL terminal.hl:1777-1930，陈述未动）

- 装配线（HOL 顺序）：球壳成员（`hsub (mem_range_self)`）；四点互异 **走
  `cycle_mod_inj_p38`（LA38:2231 私件，periodic+hinj ⇒ %4 相等）+ omega**——
  **不能** `hinj i (i+2) ⟨i<4,…⟩`（i 无界，首版 omega 假证明实烧）；
  `NONPARALLEL_BALL_ANNULUS40_ALT`（**v w 显式在前**）给三向非共线 +
  下界 2；`enclosed4_lemma` 实例化 (vv i, vv(i+1), vv(i+2), vv(i+3)) 结论槽
  逐字合一；hyp 1 经 `not_col_eq_upsX_pos_p21`（dist 形换算 pow_two）；
  chi 积 ≤0 的 dichotomy：`azim ≤ π`（`IN_V_IMP_AZIM_LESS_PI_ALT`（已证）+
  `vv_rho_node1`）与楔成员（`vv_azim_le`（j := i+2，`omega` 出
  `¬i%4=(i+2)%4`）+ `WEDGE_GE_AZIM_LE`）。
  - **azim < π 支**：`WEDGE_GE_EQ_AFF_GE` + `AFF_GE_2_2`（不连续经私拷
    `p38_th3a`——LocalFanStepW36 在环内）得 t1..t4 组合；chi 展开
    `chi_msb_swap_23` + `chi_msb_additive_d`（组合尾重排用 `module`）给
    积 = `-t4·χ · t3·χ = -t3·t4·χ² ≤ 0`。
  - **azim = π 支**（HOL `LDURDPN` 向）：`LDURDPN.mp` 取
    `line[ℝ,0,vv i] ∩ conv0_p2 {va,vb}` 非空；`Affsign` 展开双点正组合
    （权 fa fb > 0，和 1）；交点 chi 消失（`AFFINE_IMP_CHI_MSB_0`，
    `affineSpan_mono` 成员运输）；`CHI_MSB_ADDITIVE` 给
    `fa·χa + fb·χb = 0`；证书 `fa·fb·(χa·χb) = −(fa·χa)² ≤ 0`
    （`linear_combination`）+ `nlinarith`（除法步由 `mul_pos hfa hfb` 提示
    补齐）。
- 行数：体 ~150 行。
- **不消费** HOL 注记里的 `AZIM_LE_PI_EQ_DIHV`（:2726 旧注）——两条楔路线都
  不经 DIHV（与 enclosed4-w1 §7 勘误一致）。

## 3. 雷区实录（本轮新烧 + 确认旧条）

1. **`smul_dotProduct`/`dotProduct_smul` 的 RHS 是 `x • (…)`（smul 形）不是
   `x * (…)`**——和 `div_mul_cancel₀`（mul 形）不接：simp only 里补
   `smul_eq_mul`（坐标反射三件套全踩）。
2. **V3-值等式 `linarith`/`omega` 不可用**：span4 隔离步须
   `add_eq_zero_iff_eq_neg` .mp；rhs 归一 `module` 收口（纯恒等式时 simp only
   挂 assoc 不闭合，留 module 一行）。
3. `set_option maxRecDepth 65536 in` **声明级 + private 本工具链解析不稳**
   （探针里 docstring+private 组合行为不一致）——块首式（enclosed_sym 同款）
   稳。深嵌套多项式（unfold cayleyR + ring）必须 65536。
4. `rw [a, b, …]` 链原子性：链中任一失败全链回滚，但报错点给出的是已应用
   a 的中间目标——排查时先数 rw 次数（dist_zero_left/pow_two 的个数必须按
   前置 rw 换算后的剩余槽数点清：hcm2 是 3 个 dist_zero_left + 7 个
   pow_two，不是 4+10）。
5. `exact f (by nlinarith)`：by 块的期望类型在 exact 合一前是未实例化元变量，
   nlinarith 对着 ?a 跑必失败——先 `have hT : 显式类型 := by nlinarith` 再喂。
6. `lt_of_le_of_ne` 的第二参是 `a ≠ b` 不是 `0 ≠ a`；`div_eq_iff .2` 证的是
   `a/b = c` 方向，目标 `c = a/b` 要 `.symm`。
7. `fin_cases i₀` 后索引呈现 `c' ((fun i => i) ⟨0,⋯⟩)` 与 `c' 0` 不同字——
   `rw` 不接，用 `have hcne0 : c' 0 ≠ 0 := hcne`（defeq 赋值）换字。
8. §7.1-6 变体再确认：`rw` 只改首个匹配实例——`WithLp.ofLp_sub` 对嵌套
   `((x - t•n) - y).ofLp` 单次只劈外层；整簇用 `simp only [...ofLp_sub,
   ofLp_smul...]`（fixpoint）再点射。
9. 老坑复核：comment 无「减斜杠」收尾；rg 禁 `-rn`（本仓 rg 15 的 -r 是
   replace）；`#check` 探针 import 面四合一零冲突。

## 4. 对账本的勘误 / 情报

1. **enclosed4-w1 §3.2 判词「解锁后唯一缺口 = CAYLEYR_5POINTS」修正**：
   精确缺口 = CAYLEYR_5POINTS + 一批 HOL 散件（LTCTBAN/GJWYYPS/
   DISCRIMINANT_OF_CAY/quadratic_root_plus_disc0/gt_eq/dist_reflection_*/
   reflection_dot/NORM_CROSS_PRODUCT_UPS_X/coplanar_delta_y_zero/th3a）。
   cayleytr 可整体 inline 绕过（本证已示范），**cayleytrP38 桩不必解冻**。
2. quad4t3-w1 DELIVERY §2 的 4T3 收口骨架现在 **vv_enclosed4 已真证可用**：
   消费方式不变（`enclosed y.. = dist (vv (i+1)) (vv (i+3))` 逐字供给
   `quad_4680581274_derived` 链），LA38:2726/2814 旧 BLOCKED 注记随 patch
   一并删除（该注所提 DIHV 缺件本证不消费）。
3. LA38  sorry 面：38 → 36（enclosed4_lemma + vv_enclosed4 两笔同 patch 真证
   关闭；CAYLEYR_5POINTS 为净新增零债）。锥内 Text 章级 sorry 分解请编排者按
   §6 口径重算。

## 5. 产物清单

- `patch.diff`（+725/−8，LA38 单文件；`git apply --check` PASS @ 1dcbe0cd）
- `b/LocalAuto38.work.lean`（交付态 = milestone2）、`b/LocalAuto38.milestone1`
  （两件绿）、`b/LocalAuto38.lean.start`（起点）、`b/LocalAuto38.HEAD.lean`、
  `b/probe_axioms.lean`
- `logs/build16.log`（终态全文件 RC=0 error 0）、`logs/probe_axioms.log`
  （三条探针原文）；`logs/build1..15.log`（迭代轨迹）
- 本 DELIVERY.md
