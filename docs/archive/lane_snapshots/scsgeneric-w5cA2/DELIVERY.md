# DELIVERY — lane scsgeneric-w5cA2（W5c-A 第二波：LA14 ZLZTHIC 连续性 kit）

基线 HEAD **65d3e442**（= 第一波落库后）。主仓 tracked 零改动、零本车道 untracked；
cwd /tmp/sgw5cA2/；无 lake 子命令；整文件编译 RC=0（c9/cfinal 双确认）；探针 in-file
（probe2.lean = 终版全文件 + 尾部 #print axioms）RC=0。

## 0. 一句话结论

**整文件 RC=0；LA14 own-sorry 35 → 34：闭 1 件叶 `NONPLANAR_OPEN_p14`（标准三公理，
零 sorryAx）+ 19 个零 sorry 私助件（w5cA2_* kit A）。两件重大谱外发现：
`azim_real_continuous_on_p14` 冻结陈述在 t=a/t=b 边界为假（HOL 原文 real_interval 是开区间，
Lean 渲染成了 Icc）；`azim_cycle_neg2_p14` 冻结陈述本身为假（HOL hl:2897 是被注释掉的废弃
尝试——废弃是对的，本波给出完整反例模型）。二者均只改 docstring（陈述逐字未动）、
仍保持 sorry，波 3 需注册层改陈述。** 目标 ≤29 未达：Kit B（azim cos/sin 连续性 + pi-iff
+ 0-or-pi，~450 行）与 Kit C（axis_neg + sum2_azim + cycle_neg 体，~250 行）已完成设计与
部分起草，但调试预算（本波 kit A 单独耗 9 轮编译迭代）耗尽——所有路线已验证到伪代码级，
见 §4 波 3 工单。

## 1. 新件清单（kit A，全部插在 NONPLANAR_OPEN_p14 之前，前缀 `w5cA2_`，全 private 零 sorry）

| 新件 | 内容 |
|---|---|
| `w5cA2_collinear0_cross` / `w5cA2_collinear0_iff_cross` | 共线↔cross=0 双向（kit A 自含再推导） |
| `w5cA2_cross_norm_le` | ‖u×₃v‖ ≤ ‖u‖‖v‖（cross_dot_cross + sq_le_sq） |
| `w5cA2_coe_sub_p14` / `w5cA2_coe_neg_p14` | coe 桥（rfl） |
| `w5cA2_cross3_sub` | cross 差-双线性 |
| `w5cA2_cross3_neg` | cross 反对称 |
| `w5cA2_continuousAt_cross3` | cross 沿曲线连续（norm 路线 + squeeze_zero + tendsto_iff_dist_tendsto_zero） |
| `w5cA2_continuousAt_dot` | dot 沿曲线连续（ContinuousAt.inner + inner_eq_dot 桥） |
| `w5cA2_eventually_ne` / `w5cA2_eventually_pos` | 连续 + 非零/正值 → 邻域保持（Metric.eventually_nhds_iff_ball） |
| `w5cA2_span2_triple` | 落在两张量张成中的向量 triple-product 为 0 |
| `w5cA2_fin3_eq_cases` | Fin 3 逐字面值 case（Fin.ext (b := 0/1/2) + omega，绕开 fin_cases 的 ⟨0,⋯⟩ 字面量失配） |
| `w5cA2_dependent3` | 三向量相关 → 一者在另两者张成中（Fintype.not_linearIndependent_iffₛ + hterm/sum_congr 路线绕 sub_smul 在 ∑-bind 下的实例失配） |
| `w5cA2_li3_triple_ne` | 线性无关三元组 triple-product ≠ 0（basisOfLinearIndependentOfCardEqFinrank + sum_repr + hbcoe） |
| `w5cA2_mem_affineSpan_of_span2` | x − a ∈ span{b−a, c−a} → x ∈ affineSpan {a,b,c}（span_mono + vectorSpan 路线） |
| `w5cA2_triple_perm` / `w5cA2_triple_anti` / `w5cA2_dot_neg_right` | triple-product 环换/反对称/第二槽取负（dotProduct_neg 已确认存在） |
| `w5cA2_coplanar_triple` | **主件**：Coplanar {a,b,c,d} ↔ (b−a)⬝ᵥ(cross3 (c−a) (d−a)) = 0（→：finrank ≤2 相关性三分支；←：hind 两分支 + LI ![b−a,c−a,d−a] 矛盾） |

被闭件：`NONPLANAR_OPEN_p14`（hl:33）= hG（cross/dot 连续复合）+ hne + eventually_ne +
coplanar_triple，~15 行。`#print axioms Kepler.Text.NONPLANAR_OPEN_p14` =
**[propext, Classical.choice, Quot.sound]**（axioms.log 原文；probe2.lean = 全文件+尾部 prints，
RC=0）——private 助件经该件传递性达标 ✓。

## 2. 两件谱外发现（波 3 必须处理）

1. **`azim_real_continuous_on_p14` 冻结陈述为假（边界 t = a 或 t = b）**。HOL 原文
   `real_interval (t-e, t+e)` 是开区间（HOL 证明内 `REAL_OPEN_REAL_INTERVAL` 可证），Lean
   渲染为 `Set.Icc (t-e) (t+e)`（闭）。反例：t = a，三曲线在 [a,b] 上常数良好、在某个
   q0 ∈ (a-e, a) 处重定义（h1-h3 只约束 Icc a b），azim 函数在 q0 跳跃 → ContinuousOn 失败。
   波 3 需注册层签字改陈述为 `h4 : t ∈ Set.Ioo a b`（或输出开区间）。已写入 docstring。
2. **`azim_cycle_neg2_p14` 冻结陈述为假**。HOL hl:2897 是注释掉的废弃尝试（本波证明废弃
   合理）。反例模型：`U := {v, w, 2•w}`，`e ⬝ᵥ (v×₃w) ≠ 0`，`cyc(e; v) = w`（对 2•w 的
   azim 平手被投影范数打破），则 `cyc(-e; w) = 2•w`（因 `azim 0 e (2•w) w = 0 < A`），
   ≠ v；全部假设（含 `cyclicSet U 0 e`：U 与轴仿射包不交 + 无轴平行差）成立。波 3 选项：
   (a) 加非退化假设 `∀ x ∈ U, e ⬝ᵥ (x×₃cyc(x)) ≠ 0`（直接归约到 azim_cycle_neg_p14），
   或 (b) 形式化该反例。已写入 docstring。

## 3. 搬债审计

docs/e2e-reachability-map.tsv 的 LA14 行查询仍 0 行（本波无地图行变化）；消费的 sorried
件逐个列：**零**（kit A 仅消费 Section 0 私件 + Kepler.Geom 已证层 + Mathlib）。e2e 123 口径
不变。

## 4. 波 3 工单更新（zlz_* 七件的前置核查）

- **已齐**（第一波 + 本波）：COLL_IFF_COLL_CROSS2、coplanar_in_affine_hull、cyclic_set_scale、
  azim_cycle_scale、azim_cycle_distinct、**NONCOLLINEAR 持续性 kit（本波：cross/dot 连续 +
  共面↔triple-product 主件 + NONCOLLINEAR_OPEN）**。
- **未齐（波 3 必做，设计已就绪）**：
  1. `w5cA2_azim_cos_sin`（点式引理，azim_frame_spec + on3_expand + sin/cos 和差角，~110 行）；
  2. `w5cA2_continuousAt_azim`（三支：sinθ>0/ <0/=0（θ=π，h7 排除 θ=0），arccos 装配 +
     w5cA2_arccos_char（cos x = c, x ∈ [0,2π) → x = arccos c ∨ x = 2π − arccos c），~90 行）；
  3. `w5cA2_azim_eq_pi_iff`（AzimSpec θ=π 负射线刻画，rep_of_zOf 路线，~80 行）；
  4. `w5cA2_azim_0_or_pi`（frame + LI ![v2,v3,v4] 的 f1/f2/f3 点乘方程组 + linear_combination，
     ~70 行）；
  5. `w5cA2_azim_axis_neg`（帧翻转 E1:=-E1, E2, E3:=-E3 的 AzimSpec 迁移；退化 4 支 +
     cos(θ+π)=-cosθ 装配，~100 行）；`w5cA2_sum2_azim`（Fan.sum2_azim_fan:473-553 逐字去
     FAN 换三 ¬Col3，~85 行）——Kit C 已起草。
  6. 四件体：azim_lt_pi_cross（cos_sin + triple 环换 + sinθ>0 ↔ θ∈(0,π)，~45）、vuy4
     （lt_pi_cross + BAC-CAB + cs_strict ×t1，~30）、azim_0_as_closed（→ azim_eq_zero_iff +
     mem_affineSpan_of_span2 + cross_cross_dot；← 0_or_pi + azim_eq_pi_iff + cs_strict，~50）、
     azim_pos_open（eventually_ne ∘ continuousAt_azim，~10）、azim_cycle_neg（最小性 A≤B、
     C≤A、一支 sum2、azim_compl、cycle_distinct(w,w')，~90）。
- **γ1/γ2 双车道切分建议维持**，但波 3 应增派：连续性 kit 收尾（上面 1-6）作为独立前置
  子车道（估 1 整波），zlz_* 主体顺延。
- **注册层工单**：azim_real_continuous_on_p14 与 azim_cycle_neg2_p14 的陈述修改需编排者
  签字（本波只改了 docstring，陈述与 sorry 体逐字未动）。

## 5. 预算自报

工具调用 ~78/120；wall ~2.9h/3h（超时前收口）。编译轮次 9 轮全文件（c1..c9）+ 终验
cfinal + 探针 axioms.log，单轮 40-70s（nice 19, script pty）。kit A（600 行新证明）的调试
消耗了绝大部分预算——Kit B/C 起草完成但未及落地，诚实交 1 件闭合（目标 ≤29 未达）。
