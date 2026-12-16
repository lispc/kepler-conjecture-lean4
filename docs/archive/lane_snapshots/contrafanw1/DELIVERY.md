# ContraFan W1 交付报告（分离平面重装 + dot_of_dist2 + rotation1 家族）

- 车道：ContraFan 四点链 Wave-1（Lane I）。工作区 /tmp/p4pD（APFS 克隆）。
- 基线：lane 文件 md5 0d411e4a0654f23cf29f8d3a7d213ca2（= 主仓 HEAD @1355f2bc 逐字节一致）。
- 交付：纯追加 261 行（2602 → 2863），唯一 tracked 改动 = ContraFanDeep.lean；
  0 删改行（diff 对备份仅新增）；新内容 0 禁词（sorry/admit/native_decide 扫描为 0）；
  ContraFan.lean 本波未碰（W4 才接线）。
- 验收：带锁 `lake build Kepler.Text.ContraFanDeep` 自然退出 EXIT=0、0 error、
  "Build completed successfully (8689 jobs)"，无 sorry 警告（文件保持零 sorry）；
  四件新主定理 `#print axioms` = [propext, choice, Quot.sound] 标准三。

## 1. 填证清单（按文件内顺序，行号 = 交付后 ContraFanDeep.lean）

| # | 定理 | 行 | 一句话证法 |
|---|---|---|---|
| 0 | `cf4_ballAnnulus_mk`（helper） | 2610 | 环带成员构造方向（inBallAnnulus 之逆）：ballAnnulus = closedBall 0 (2*h0) \ ball 0 2 直接 sdiff 展开。 |
| 1 | `cf4_dot_of_dist2`（W1b） | 2618 | ‖v‖=2 ∧ dist v w=2 ⟹ inner v w = ‖w‖²/2：dist² 经 `dist_eq_norm` + `norm_sub_sq_real` 展开，linarith 收口。 |
| 2 | `cf4_separation_plane_4_points`（W1a，HOL CKQOWSA_4.hl:2870-3002 重装） | 2630 | n := ±(v2×v4)（cf4Cross_ne_zero/dot_left/dot_right kit，取号使 v1·n ≤ 0）；`cf4_LEMMA_3_POINTS_FINAL` 四次反用排四点入对面锥；v1·n=0 支经 `cf4_mem_affSpan3_of_inner_eq` 把 v1/v3 拉进 affineSpan 后用 `cf4_segment_intersects_aff_ge` / `cf4_segment_inter_aff_ge_ends` 排空；主支交点 dot 双表征（锥侧=0、段侧<0）矛盾 + v3·n=0 换端点支（segment_symm）。 |
| 3 | `cf4_rotation_1`（W1c，HOL :3003-3202） | 2717 | 分离法向 n 的反号性给 `cf4_rotation_about_axis`（d:=v2）的轴投影差非零前提；轴距全保（∀t c, dist(f t)(c•v2)=dist v1(c•v2)）给 ‖f t‖=‖v1‖ 与全 t 环带成员；`cf4_continuous_lemma_aff_ge`（v1:=v2,v2:=v4,w:=v3,h:=1）传递交不变量：全程有交支在 t=1 用 f 1 = a•v3+b•v2（a>0）的 dot 正侧矛盾排掉；首穿支三支 L3PF 排空得 dist(f x,v4)<2，`cf4_ivt_first_dec` 打靶 dist(f s,v4)=2，s ≤ x 保证交不变量继承。 |
| 4 | `cf4_rotation_1_full`（W1d，HOL :3203-3265） | 2819 | rotation1 四次调用（v1 绕 v2 → 落点 w1 绕 v4；v3 绕 v2 → 落点 w3 绕 v4），距离/范数逐项 chase，`segment_symm` + `Set.pair_comm` 处理段与锥 {v2,v4}↔{v4,v2} 换序。 |

HOL 对应消解：HOL 的 real^1 索引 / lift-drop / IN_INTERVAL_1 噪声在 Lean 侧
被 `cf4_rotation_about_axis` 的 `f : ℝ → V3` + `cf4_continuous_lemma_aff_ge` /
`cf4_ivt_first_dec`（Icc 0 1 直接作用）全部吸收；HOL 的 `dist_decreasing_ivt_lemma`
由既有 `cf4_ivt_first_dec` 替代。

## 2. 剩余 sorry

- ContraFanDeep.lean：0 → 0（本波纯追加，无既有 sorry；五件新件全部自身完全证明）。
- 全链 e2e 直源仍为 1（ContraFan.lean:613），符合侦察预期（Deep 模块无消费者，恒 1）。

## 3. 三分类统计

- 机械未填：0（W1 四件全闭合）。
- 卡桥或外部锚：0。
- 疑似假陈述：0（本波未发现新的陈述问题）。

## 4. 陈述问题清单

无。W1a 陈述按 HOL :2870-3002 逐字重装（内积用 `inner ℝ`，结论含严格不等号
v1·n < 0 ∧ 0 < v3·n）；W1c/W1d 与 HOL :3003-3202/:3203-3265 逐句对齐。

## 5. 给 W2 的地图笔记

### 5.1 rotation2 checkpoint 建议对侦察 §4 的执行意见

**维持侦察建议并具体化为两步交付**（W2c 是全计划最大单件，HOL :3379-3813 共 435 行）：

- 第一步先证中转陈述 `cf4_rotation_2_family`（建议名）：∃ f, Continuous f ∧
  f 0 = v1 − v2（平移后起点）∧ 距离双保（∀ t c, dist(f t + v2, v2 + c•(v4−v2)) =
  dist(v1, v2 + c•(v4−v2))，即保到平移轴 v2+ℝ(v4−v2) 全部点距）∧ 端点估计。
  该件完全自证、零 sorry，即使主件当波未闭合也可干净交付。
- 第二步主件消费中转件：`cf4_ivt_first_dec` 打靶 ‖f t + v2‖ 下穿 2 + W2a 投影
  helper 给端点 + W2b 把 segment∩cone 换形收尾。
- 平移注意：HOL 的轴是 v2+ℝ(v4−v2)（不过原点）；对 v := v1−v2、d := v4−v2 调
  `cf4_rotation_about_axis`，结论的距离族是 dist(f t, c•d)（原点系），平移回
  v2 侧时全部距离等式要逐项 +v2 搬运（dist 平移不变性，dist_add_left/right 或
  sub 端点换算，非 zero 处不能直接用 dist_zero_right）。
- W2b 的锥交换形（HOL :3266-3378）可直接复用本波已验的 `affGe_0_2_char` +
  `cf4_affSpan3_char`（显式二系数刻画都在，投影平面内是纯仿射代数）。

### 5.2 本波实测 API/战术雷区（W2 直接复用）

1. **rcases 诡异失败一例**：对 `cf4_segment_intersects_aff_ge` 的 3-way Or 结论
   `obtain ⟨a|b|c⟩ :=` 反复报 `w✝ : V3 → ℝ is not an inductive datatype`，
   而该 Or 类型经 #check 验证完全正常；同文件其它 3-way rcases（含
   cf4_continuous_lemma 结论的同类 Or）都正常。纯项级 `Or.elim` 绕过成功。
   W2 遇同型（尤其对 :2122/:1928 件结论做模式匹配）直接用 Or.elim / 核心
   cases，勿恋战。
2. `eq_or_lt_of_le hu`（u : 0 ≤ x）给出的等式方向是 **`0 = u`**（常量在左）——
   对含字面 0 的假设做 `rw [hu0]` 会把目标里的 0 全部改写成 u（本波 2 处返工）。
   用 `subst hu0`（自动全替）最稳。
3. `0 • v2` 形用 `zero_smul`；`smul_zero` 是 `a • 0` 形，方向别混。
4. `inBallAnnulus hb` 的顺序是 `⟨2 ≤ ‖v‖, ‖v‖ ≤ 2 * h0⟩`（下界在前）；
   构造方向用本波新 helper `cf4_ballAnnulus_mk`（private，同文件可用）。
5. linarith 不识别 dist 对称性：`dist v w` 与 `dist w v` 是不同原子——需要
   `rw [dist_comm]` 定向或把 `dist_comm a b` 作为方程喂进 linarith 参数
  （本波 rotation1_full 的 hd14 一处实证）。
6. `cf4_separation_plane_4_points` 参数序（W2c 消费方照抄）：
   `(hb1 hb2 hb3 hb4) (hd13l : dist v1 v3 ≤ 2*h0) (hd24l : dist v2 v4 ≤ 2*h0)
   (hd24 : 2 ≤ dist v2 v4) (hd12) (hd14) (hd23) (hd34) (hcross)`，
   结论 `∃ n, n ≠ 0 ∧ v2·n = 0 ∧ v4·n = 0 ∧ v1·n < 0 ∧ 0 < v3·n`。
7. `cf4_rotation_about_axis` 的轴投影差非零前提（hvw/hww）的证明套路：
   `congrArg (fun z : V3 => inner ℝ z n) hzero` 后
   `rw [inner_sub_left, real_inner_smul_left, h2n, mul_zero, sub_zero]`——
   轴上点 dot n 全为零使投影差保持 v1·n / v3·n 的符号（W2c 平移轴版本同型，
   只需把 h2n/h4n 换成轴向量正交性）。
8. `segment_symm`、`Set.pair_comm` 都可直接 rw（根命名空间/Mathlib 现成）。
9. Icc 0 x 的交不变量消费：`hallx s ⟨hs0, hsx⟩`——上界是 x **不是 1**（本波
   踩过 `le_trans hsx hx1` 的多余传递）。
10. `h0`（=1.26）与 `2 * h0`：数值字面量只在 `two_h0` 里出现，不等式一律留
    符号形 `2 * h0` 喂 linarith。
