# DELIVERY — lane la5-bank-w1（LA5 四银行桩续作：INTERSECTION_LEMMA → KCHMAMG 全四桩闭合）

- 基线: `6793ce36f3e251ef320d0b2f40f93b5df777d6b8`（BASE_COMMIT.txt；≥ 0e19d838 ✓；
  该 HEAD 已含 SF-55/56 落库与 w6b 部分交付 03e04319）
- 唯一改动文件: `lean/Kepler/Text/LocalAuto5.lean`（8246 → 9192 行）
- MD5: `753259fb6f067474dc6bae33ae13b21d`  Kepler/Text/LocalAuto5.lean
- 工作区: /tmp/la5-bank-w1/repo（git clone + `cp -Rc` 主仓 .lake 复用 olean；零 git 操作，
  主仓未动）
- env-lean 中间验证: `lake env lean Kepler/Text/LocalAuto5.lean` → **0 error、
  0 条 `declaration uses 'sorry'` 警告**（填证前 4 条）
- 锁构建终验: `Build completed successfully (8708 jobs)`，rc=0，LocalAuto5 olean
  重建 107s（lockbuild_final_excerpt.log）。
- axioms 审计（新 olean，axaudit_final.log）: 四枚全部
  `[propext, Classical.choice, Quot.sound]`，零 sorryAx ✓

## 1. 逐桩闭合清单

### 桩 1 — `INTERSECTION_LEMMA`（原 :4149，现 :4741 附近）
- 证明 = 新私件 `la5_int_core`（插于该定理前，含第三输出组件的强化版核）的 2 行消费。
- `la5_int_core`：从 crossing 数据（la5_affGt_extract / la5_affLt_extract 取
  d1•(v−x)+d2•(w−x) = s•(u−x)，0<d1,d2、s<0）+ z 的 barycentric 分解
  （`la5_span3_extract`：z−x = β•(v−x)+γ•(w−x)）出发布六情形树：
  - βγ 同正 / 同负 → 对 {v,w}，t := lineMap 路线（`la5_seg_member` 直接吃
    (a+b)•t = a•v+b•w 形，绕开全部符号分母）；离线出口 `hvsameline`
    （βγ 均非零时 v 不在 {x,z} 线上，系数比对 + smul_eq_zero）。
  - β=0（z 在 {x,w} 线）→ 对 {u,v}；γ=0（z 在 {x,v} 线）→ 对 {u,w}
    （t := (s/(s−d))u + (−d/(s−d))v/w，p_line_intro + p_seg_member + hinde/hinde2）。
  - β>0>γ → 对 {u,v}；β<0<γ → 对 {u,w}（witness 经 `la5_seg_split`
    （A+B=1 的两点组合减基点恒等式）+ 显式 hcore（smul_right_injective + 系数
    rw 链 + module）+ hoppo 离线出口）。
- 全部 6 支的第三输出（hcol → 首元离线）就位 —— w6b 报告的「余 12 处已定位 tactic
  级机械修」全部清偿，DEV_PROBE 骨架按 SF-55/56 后语义复核重写（见 §5 雷区）。

### 桩 2 — `EXISTS_INTERSECTION_PROPERPLY`（原 :4889）
- 同一核 + hcol：`obtain ⟨a, b, t, hsub, hmem, hoff⟩ := la5_int_core ...; exact
  ⟨a, b, t, hsub, hmem, hoff hcol⟩`。核的第三输出即 a ∉ aff{x,z} 结论。

### 桩 3 — `LOFA_V_SUBSET_AFF_HULL`（原 :4906）
- HOL 2990 轨道归纳全落地：V = orbit（LOCAL_FAN_ORBIT_MAP_V）；归纳步以
  EXISTS_INTERSECTION_PROPERPLY（x := 0, z := ρ^[n] v，z ≠ 0 由 0 ∉ V）取
  crossing 点对，经 AFF2_ITR_CONV0_IMP_SAME_ENDS 得 {a, ρ^n v} ∩ aff{0,ρ^n v} = ∅，
  折入 OZQVSFF（P := aff{v,w,0}，u₀ 经 IN_AFF_HULL_3 入平面）得下一迭代入平面；
  第二合取直接 LOCAL_FAN_IN_FF_NOT_COLLINEAR。
- 注意：DETER_RHO_NODE 在 LOFA 之后（同文件禁前向引用）——其 6 行证明
  （WRGCVDR_BIJ + epsilonFixed）已内联。

### 桩 4 — `KCHMAMG`（原 :5048，WSEWPCH circular 支主件）
- 装配（`have main ∀ p q, (p,q) ∈ FF → …` 吃 LOFA_IN_E_IMP_IN_FF 的双向 dart）：
  1. **角度半**：新私件 `la5_interior_angle_pi`——每个 V 点 z 经 EIP（x:=0, z:=z）
     + OZQVSFF 得 interiorAngle1_p2 0 FF z = π。
  2. **平面半**：A := affineSpan ℝ {p, q, 0}（plane_p2 构造 + LOFA_V_SUBSET_AFF_HULL
     给 V ⊆ A 与 ¬Collinear）。
  3. **e := p × q**：`∀ x ∈ A, e ⬝ᵥ x = 0` 由 la5_span3_extract（z = βp + γq）+
     dot_self_cross/dot_cross_self + dotProduct 线性。
  4. **cyclic**：LOOP_SET_DETER_FIRTS_ELMS（{ρ^n p | n < CARD V} = V）+ n ≤ CARD V
     的 insert 引理 → U := V；KOMWBWC 直接给 cyclicSet_p3 V 0 e、(ρ^i × ρ^[i+1]) ⬝ e
     正性、azimCycle 恒等。
  5. **逐点 azim 链**：azim < π 由 MIXED_PROD_POS_IMP_RANGE_AZIM（JBDNJJB 路线，
     hmix 由 la5_dot_cross_cyclic + dotProduct_comm 从 hpos 循环置换）；
     azim = dihV 由 azim_dihv_same（Geom.LuneVolume）；dihV = arcV 由新私件
     `la5_dihv_eq_arcv`（dihV unfold + 正交零化 + WHEN_A_B_POS_ARCV_STABLE）。
- KCHMAMG 消费 `circular_p2` 为 **SF-56 后新语义（affGt）** ✓；四前置
  OZQVSFF / KOMWBWC / FIRST_AZIM_CYCLE_EQ_RHO_NODE / LOOP_SET_DETER_FIRTS_ELMS
  及件 4 WHEN_A_B_POS_ARCV_STABLE、azim_eq_azim_iff（AzimLemmas 经 Fan 入闭包）
  全部已真并在闭包内（无需 import 变更）。

## 2. LA5 sorry 计数
- 前: 4 处真 sorry 桩（:4156 / :4897 / :4911 / :5056）
- 后: **0 处**；全文件 `declaration uses 'sorry'` 警告 0 条。

## 3. 行数与冻结自检
- 新增 989 行，删除 43 行，修改 0 行（8246 → 9192）。
- 删除行 = 恰好 4 条 `… := sorry` 陈述尾行 + 各桩 NEEDS 注记注释行；
  被删陈述前缀均在新增行逐字重现（`conv0_p2 ({a, b} : Set V3)) := by`、
  `¬(a ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) := by`、
  `¬ Collinear ℝ ({0, v, w} : Set V3) := by`、
  `azim 0 e v (rhoNode1_p2 FF v) < Real.pi))) := by` 各 1 处 ✓）。
- 新增行禁词 `sorry|admit|native_decide`：grep 0 命中 ✓。
- 陈述冻结：4 定理陈述文本一字未改 ✓。

## 4. 新增声明清单（全部自身零 sorry）
私件（`private`，同文件内消费）：
- `la5_span3_extract`（:4742 前）：三点 affineSpan 的 barycentric 提取
- `la5_line_intro` / `la5_line_extract`：line 成员 ↔ 数乘形式双向
- `la5_seg_split`：A + B = 1 的两点组合减基点恒等式
- `la5_int_core`：桩 1/2 共用核（情形式 witness 生成 + hcol → 首元离线出口）
- `la5_dihv_eq_arcv`：dihV 0 E x y = arcV 0 x y（E ⊥ x,y、0 < E·E）
- `la5_interior_angle_pi`：circular 情形的内角 = π（EIP + OZQVSFF 装配）
公开定理：4 桩本体（陈述冻结）。

## 5. 工艺雷区（本波新增，已同步 playbook 摘要）
1. `module` 不化符号分母（(β+γ)⁻¹ 当原子）——含变元分母的恒等式必须 field_simp /
   显式 scalar-have；w6b 骨架 12 处机械修的主要根因。
2. 本快照 `hd1.ne : 0 ≠ d1`（LT.lt.ne 与 playbook 记载相反）——用 `ne_of_gt hd1`。
3. `mul_div_cancel_left₀ (b) (ha : a ≠ 0) : a * b / a = b`——证 `c*(a/c)=a` 走
   `rw [mul_div_assoc', mul_div_cancel_left₀ _ hc]`。
4. `apply smul_right_injective` 后目标是 `(fun x => a • x)` beta-redex——必须 `show`。
5. `smul_eq_zero.mp` 分支序 = 标量在前、向量在后。
6. 本快照无 `div_add_div_same`——用 `← add_div` + `div_self`。
7. rcases/obtain **清源假设**（probe 阶段两次踩：hlo、hcl、h）——消费后还要用的
   先 `have xkeep := x`。
8. LA5 私件在 /tmp 探针中不可见——探针须拷贝（la5dcc_c / la5rot_c 模式）。
9. `Set.BijOn` 是三域结构（mapsTo/injOn/surjOn）：`.1` = MapsTo。
10. V3 的 `⬝ᵥ` 与 coe-dotProduct defeq 但非语法同——跨形重写必须 `show` 换形
    （hdotA / la5_dihv_eq_arcv 均此路线）。
11. `apply` 系的隐式槽若只出现在后续假设中（如 hcycaz 的 `ls`），obtain 解构会
    合成失败——显式 `(ls := q)` 钉死。

## 6. SF 提案
- 无。四桩陈述与 HOL local_lemmas.hl:2261/:2897/:2990/:3197 逐字同义
  （逐行核对），阻塞均在证明侧，本轮已全部清偿。

## 7. import 申报
- 零变动。LA5 头部 import 仍为 LocalAuto2 / LocalAuto3 / TopologyFan / Mathlib。

## 8. 构建与审计记录
- env-lean（迭代）: `lake env lean Kepler/Text/LocalAuto5.lean` → 0 error /
  0 sorry 警告（la5_all_green.log）。
- 锁构建（金标）: `lock_build nice -n 19 lake build Kepler.Text.LocalAuto5`
  于 /tmp/la5-bank-w1/repo —— **通过**：attempt 1 排队 ~65 min（他道持锁）+
  内存闸一次暂缓（<50%），attempt 2 获锁后 `Build completed successfully
  (8708 jobs)` rc=0（LA5-BANK-W1-BUILD-DONE）。以新 olean 复跑
  `#print axioms`（axaudit_final.log）: 四枚全部
  `[propext, Classical.choice, Quot.sound]`，零 sorryAx ✓。
- 探针: probe1.lean（p_int_core，绿）/ probe3.lean（LOFA，绿）/
  probe4.lean（KCHMAMG，绿）/ axaudit.lean —— 随快照存档。

## 9. 给后续车道的接口说明
- INTERSECTION_LEMMA 闭合解锁：全树消费点（EXISTS_INTERSECTION_PROPERPLY 已同轮
  闭合；更下游 LOFA 簇已全绿）。
- KCHMAMG 闭合即 WSEWPCH circular 支主件就绪；下游 W6c 接口（circular_p2 新语义
  affGt）直接消费。
- la5_int_core / la5_interior_angle_pi / la5_dihv_eq_arcv 均为 private——下游如需
  跨文件消费，走 SF 提案改公开（本车道不改）。
