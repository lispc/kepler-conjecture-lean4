# ContraFan W3 交付报告（etaY 盒界 + 外心恒等 + 终局矛盾）

- 车道：ContraFan 四点链 Wave-3（Lane Q）。工作区 /tmp/p4pD（APFS 克隆）。
- 基线：lane 文件 md5 f0c6fe24a4120efdaa5595f21db1e975（= W2 交付副本，3,578 行，
  动手前已核验），备份 /tmp/origContraFanDeep_w3.lean。
- 交付：**纯追加 +420 行**（3,578 → 3,998），唯一 tracked 改动 = ContraFanDeep.lean；
  diff 对备份 0 删改行（含新增 1 行 import，见下）；新内容禁词扫描
  （sorry/admit/native_decide）= 0；ContraFan.lean 本波未碰。
- 验收：
  - `lake env lean Kepler/Text/ContraFanDeep.lean`：**0 error**（EXIT=0）。
  - #print axioms 探针（/tmp 副本，语句置于 namespace 内）——W3 四件新定理
    全部 = **[propext, choice, Quot.sound] 标准三**，0 error。
  - 收笔终查带锁 `lake build Kepler.Text.ContraFanDeep`：**EXIT=0，
    "Build completed successfully (8692 jobs)"**，日志 0 error（仅存量风格类
    linter 警告，均为前波遗留）。

## 0. 唯一的结构性新增：import 一行

第 23 行新增 `import Kepler.Text.IneqClosureDefs`（scout 预案内：etaY/etaX 真体
所在模块；upsX 经 SphereKit 传递可见；无环已核——ContraFanDeep 是叶子模块，
IneqClosureDefs 闭包 {SphereKit, PackingAuto2} 无人回指）。属插入非删改，
闸门规则②删行检查不受影响。import 级冲突复查：本波新增可见根名仅
IneqClosureDefs 自有 decl（etaX/etaY/rad2X/x1DeltaX/aSpine5/bSpine5/matan/
rotate2–rotate6 等），与本文件及全消费者闭包无同名碰撞（PA21 的是 `eta_y`
蛇形名，不同名）。

## 1. 填证清单（按文件内顺序；行号 = 交付后 ContraFanDeep.lean）

| # | 定理 | 行 | HOL 锚点 | 一句话证法 |
|---|---|---|---|---|
| 0 | `cf4_etaP_box`（W3a 核心，private） | 3589 | Inequalities.hl:356-372 的盒式内核 | `P a b c := (11/5)·upsX a b c − abc` 在 [4, 6.3504]³ 上非负。**单体插值恒等式**替代「凹二次逐变量归结」：记 D := 6.3504−4，`D³·P(a,b,c) = Σ_8角点 权重·P(角点) + (11/5)·D³·Σ_{u∈{a,b,c}} (u−4)(R−u)`（一维恒等式 p(x)=弦(x)+q(x−l)(r−x) 三级迭代；`simp only [upsX]` 后 `ring` 一次验证，角点配对错误会直接 ring 失败故自带正确性检查）。8 个角点值 `norm_num [upsX]` 收口，权重与修正项 `mul_nonneg` 组装，末尾 D³>0 用 `mul_lt_mul_of_pos_left` + linarith 反证消因子 |
| 1 | `cf4_etaY_box`（**W3a**，private） | 3730 | `ETA_Y_4_POINTS_INEQ`（Inequalities.hl:356-372） | y_i ∈ [2, 2h0] ⟹ etaY y1 y2 y3² ≤ 11/5。x_i := y_i² ∈ [4, 6.3504]（`mul_le_mul_of_nonneg_left/right` 双向平方 + `two_h0`）；cf4_etaP_box 给 x₁x₂x₃ ≤ 2.2·upsX；upsX>0 由盒式与 x₁x₂x₃ ≥ 64 反证；etaY² = x₁x₂x₃/upsX（`simp only [etaY, etaX]` + `Real.sq_sqrt`）+ `div_le_iff₀` |
| 2 | `cf4_4pts_circumcenter`（**W3b**，private） | 3800 | `lemma_4_points_circumcenter`（CKQOWSA_4.hl:3866-4027） | ‖v1+v3‖ = 2·etaY ‖v2‖ ‖v4‖ (dist v2 v4)。①cf4_dot_of_dist2×4 ⟹ m·v2 = ‖v2‖²/2、m·v4 = ‖v4‖²/2（m := (v1+v3)/2，obtain-抽象化）；②交点 x 的 segment 表示（eX1/eX3）与锥表示（eC1/eC3）内积比较给 `(4−⟪v1,v3⟫)(u−u′) = 0`——两支均得 m = x 入锥（⟪v1,v3⟫=4 支经 cf4_norm_sq_sub 归零得 v1=v3；u=u′ 支 2u=1），HOL 的 affineSpan/circumcenter-唯一性绕开；③半径式纯内积代数：m = s₂v2+s₄v4 与两条 dot 方程 `linear_combination` 解出 s₂·2g = b(a−cv)、s₄·2g = a(b−cv)（g := ab−cv²），得 ‖m‖²·4g = ab·x3；`upsX a b (a+b−2cv) = 4g`（simp+ring）收口。**g>0 的免-Cauchy-Schwarz 路线**：恒等式 ‖a•v4 − cv•v2‖² = a·g（缩放差向量），g=0 ⟹ v2 ∥ v4 ⟹ 经 cf4_repr_unique（线性无关表示唯一）得 cv=0 ∧ a=0 与 a≠0 矛盾 |
| 3 | `cf4_4_points_contradiction`（**W3c**，**公开顶件**） | 3950 | `lemma_4_points_contradiction`（:4035-4092）+ `PARALLELOGRAM_LAW`（:4028） | False。estd_non_collinear_lemma 喂 W3b ⟹ ‖v1+v3‖ = 2·etaY…；内积展开平行四边形恒等式 ‖v1+v3‖²+‖v1−v3‖² = 2(‖v1‖²+‖v3‖²) = 16（e1 用 inner_add 双侧展开 + real_inner_comm，e2 = cf4_norm_sq_sub，linarith）；W3a 给 etaY² ≤ 11/5 ⟹ ‖v1+v3‖² ≤ 44/5；dist(v1,v3) ≤ 2h0 ⟹ ‖v1−v3‖² ≤ (2h0)² = 6.3504；`4·(11/5) + 6.3504 = 15.1504 < 16`（norm_num 判假，absurd 收口） |

## 2. 剩余 sorry

- ContraFanDeep.lean：0 → 0（纯追加；三件新定理 + 1 核心件全部自身完全证明）。
- 全链 e2e 直源仍为 1（ContraFan.lean:613 `LEMMA_4_POINTS_FINAL`），符合侦察预期
  （Deep 模块本波仍无人 import，恒 1）。

## 3. 三分类统计

- 机械未填：0（W3a/W3b/W3c 全闭合）。
- 卡桥或外部锚：0（外部锚 ETA_Y_4_POINTS_INEQ 以 W3a 角点论证等价替代，未移植）。
- 疑似假陈述：0。

## 4. 陈述问题清单

无。W3b 陈述按 HOL :3866-4027 重排（HOL 的 ballAnnulus 前提在 circumcenter
本体中未被使用——其仅进 contradiction 的 etaY 盒界——故 W3b 陈述不带环带前提，
W3c 带全；此为前提最小化，非语义弱化）。W3c 与 HOL :4035 前提逐字对齐
（annulus×2、2 ≤ dist(v2,v4) ≤ 2h0、穿锥、‖v1‖=‖v3‖=2、四交叉距=2、对边 ≤ 2h0）。

## 5. 给 W4/编排者的接线说明（ContraFan.lean:613）

**W4 终件建议名 `cf4_LEMMA_4_POINTS_FINAL`（加在 ContraFanDeep 末段，公开），
陈述照 ContraFan.lean:605-612 逐字**：annulus×4、两组对边 ≤ 2h0、六对距离 ≥ 2
⟹ `affGe {0} {v1,v3} ∩ affGe {0} {v2,v4} = {(0:V3)}`。装配四步（全部签名已核）：

1. `intro` + 反设：`Set.ext`/单点集反对称化后取 `p ≠ 0` 在双锥交内
   （p = 0 情形平凡）；
2. `cf4_cone_inter_imp_segment_conv hb1 hb2 hb3 hb4 h13 h24 hd13l hd24l hd12 hd14
   hd23 hd34 hd13 hd24 ⟨p, hp0, hpmem⟩`（ContraFanDeep:540，公开已证，**含 WLOG
   (v1,v3)↔(v2,v4) 对换**）⟹ `∃ w1 w2 w3 w4, …（w 链 annulus/距离全保）∧
   (segment ℝ w1 w3 ∩ convexHull ℝ (insert 0 {w2, w4})).Nonempty`；
3. `cf4_rotation_2_full`（:3538）消费上件 segment∩conv ⟹ v1′ v3′：
   ‖v1′‖=‖v3′‖=2、dist v1′v3′ ≤ 2h0、四交叉距**保持原值**（≥ 2）、锥交换 cone 形；
4. `cf4_rotation_1_full`（:2819）消费之 ⟹ 四交叉距**恰 2**、‖·‖=2 保、
   dist ≤ 2h0 保、锥交保；
5. `cf4_4_points_contradiction … |>.elim` 反证收口。

接线动作（编排者）：ContraFan.lean 头部加 `import Kepler.Text.ContraFanDeep`，
:613 `sorry` 一行替换为上述装配（估计 30-60 行假设 chase）；:598-603 的
DISCHARGES 注记同步改写为指向 `Kepler.Text.ContraFanDeep.cf4_LEMMA_4_POINTS_FINAL`。
**axiom 终判据**：`#print axioms Kepler.Text.ContraFan.LEMMA_4_POINTS_FINAL`
应只剩标准三。⚠ W3c 的 hd32/hd34 形是 `dist v3 v2 = 2`/`dist v3 v4 = 2`——
rotation_1_full 输出为 `dist v2 v3' = 2`/`dist v3' v4 = 2`，装配时 `dist_comm`
定向两处；rotation_2_full 输出的交叉距是"保持原值"形，喂 rotation_1_full 的
`2 ≤ dist` 前提需用原假设链（`hw1d2`-式桥接，W2 交付 §1 表有同型示例）。

## 6. 本波实测 API/战术雷区（继承 §5.3 并新增）

1. **`real_inner_comm` 参数反向再现（playbook §5.3 CF-4b 条的实测确认）**：
   `real_inner_comm x y : ⟪y,x⟫ = ⟪x,y⟫`——`rw [real_inner_comm a b]` 的
   匹配模式是 `⟪b,a⟫`（不是 ⟪a,b⟫）。要把 ⟪v2,v1⟫ 改写成 ⟪v1,v2⟫ 须写
   `real_inner_comm v1 v2`。当目标两侧都有同型内积时，"错误方向"可能碰巧
   收口（eX1 就是这样蒙混过关的），装配链里务必逐条核对。
2. **裸数值表达式会被 elaborator 推成 Float**：`have h : 0 ≤ (11/5)*(6.3504-4)^3
   := by norm_num` 推断出 `(0 : Float) ≤ …`——凡 ascription 里没有 ℝ 锚原子
   （向量/ℝ 类型变量），必须显式 `(0:ℝ)`、`(11:ℝ)/5`、`((6.3504:ℝ)-4)`。
   同型雷：`hd3 : 0 < ((6.3504:ℝ)-4)^3` 的 `^3` 不能省——恒等式里出现的是
   D³ 因子，写成 D 会导致 `mul_lt_mul_of_pos_left` 产出的原子对不上（本波
   `rwa … ; assumption` 假失败一例）。
3. **`Icc` 成员是原子**：`ha : a ∈ Icc 4 6.3504` 对 linarith 不透明——
   `0 ≤ 6.3504 - a` 必须 `by linarith [ha.2]`（喂投影），不能裸 `by linarith`。
4. **首参 by 块的 metavariable 陷阱（playbook §5.3 已录，本波 6 处返工）**：
   `le_trans (by norm_num) hy` / `mul_le_mul (h1) (h2) (by …) (by …)` 里
   位置靠前的 by 块在隐参未定时提前 elaboration 失败——一律显式 ascription
   `by norm_num : (0:ℝ) ≤ 2`。
5. **`mul_le_mul` 本版签名不合用**（第 3/4 参符号假设次序与训练数据不同）——
   平方不等式一律走 `mul_le_mul_of_nonneg_right` × `mul_le_mul_of_nonneg_left`
   的 `le_trans` 组合（本波替代后一次过）。
6. **`Real.sqrt_sq` vs `Real.sq_sqrt`**：前者 `√(a²) = a`、后者 `(√a)² = a`——
   按目标形状选；且非负性前提传**向量**（`norm_nonneg m`）而非实数
   （`norm_nonneg ‖m‖` 会产出二重范数 `0 ≤ ‖‖m‖‖`，静默错配）。
7. **`x / y • z` 解析为 `x / (y • z)`（§5.3 CF-4c 雷区再现）**：中点定义须写
   `((1:ℝ) / 2) • (v1 + v3)`，否则 elaborator 找 `HDiv ℝ V3 V3` 报错。
8. `norm_num at hs` 会把 `(2.52)^2` 折成 `3969/625` 而非 `6.3504` 字面——
   数值收口用 `linarith`（有理数原语内部等值）而非 `exact`。
9. `lt_or_le` 不存在（本文件两处），用 `lt_or_ge`；`push_neg` deprecation
   警告无害（W2 遗产第 9 条再现）。
10. etaY/upsX 消费纪律（scout 注记确认）：走 IneqClosureDefs.etaY /
    SphereKit.upsX（本波 import 后直用）；`PackingAuto21.eta_y` 蛇形同名件
    与 `LocalAuto6.upsX_p6` 均未触碰。

## 7. 构建与 axiom 面证据

- 迭代：`lake env lean Kepler/Text/ContraFanDeep.lean` 5 轮（24 → 17 → 2 → 1
  → **0 error**，EXIT=0）。
- axiom 探针（/tmp/axprobe.lean，#print axioms 置于 namespace 内）：
  `cf4_etaP_box` / `cf4_etaY_box` / `cf4_4pts_circumcenter` /
  `cf4_4_points_contradiction` 全部 `'…' depends on axioms:
  [propext, choice, Quot.sound]`，0 error。
- 终查：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
  Kepler.Text.ContraFanDeep` → **EXIT=0，"Build completed successfully
  (8692 jobs)"，0 error**（/tmp/w3_gatebuild.log）。
