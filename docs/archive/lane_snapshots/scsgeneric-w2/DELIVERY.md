# DELIVERY — lane scsgeneric-w2（JKQEWGV2_CASE_4_p23）

基线 HEAD **1911cc4a**；工作副本 /tmp/sgw2/；主仓 tracked 零改动（git status 干净）。
预算记账：工具调用 ~95/110；wall ~2.4h/2.5h。

## 0. 状态：**未闭合（部分交付 = 验证过的前置件 kit + 主装配蓝图 + 缺口清单）**

冻结陈述 `JKQEWGV2_CASE_4_p23` 的 `sorry` **保留**（净变化 0，未硬凑）。
本波产出 = 其闭合所需的**前置件 kit**（11 件 private、零 sorry、#print axioms 标准三、
整文件 RC=0、LA23 警告级不变）+ 完整装配蓝图（§4）+ 残差缺口（§5，估 0.5 波闭合）。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `kit-sgw2.diff` | 单文件 `lean/Kepler/Text/LocalAuto23.lean` +227/−0；`git apply --check` PASS（@1911cc4a 工作树实测）；插入 11 件 private `w2sg_*` 前置件（位置：TAUSTAR_EQ_TAU_STAR_IS_SCS_CASE_4_p23 之后、IS_EAR_V25_EQ_EAR_SY 之前）；冻结陈述零改动 |
| `Work.lean` | 应用后整文件（2669 行）；`lean Work.lean` **RC=0、0 error**、sorry 警告级不变（33 处 `declaration uses 'sorry'`，与主仓基线一致） |
| `Evidence.md` | 探针日志、API 陷阱清单、残差修法 |
| `probes/` | CleanCheck.lean（绿版块独立编译验证 RC=0）+ Probe2.lean（全量草稿含 6 件残差）+ 全部编译日志（p1a/p2a/p2n/p2q/cc*、full.log） |

## 2. 已验证件（CleanCheck.lean 独立编译 RC=0，11 件全净）

| 件 | 内容（HOL 对应） | 用途 |
|---|---|---|
| `w2sg_exp_real_zero/_pi` | `exp(iθ)=↑t` + θ∈[0,2π) ⇒ θ=0/π（angle_eq_of_exp_eq） | T1 尾 |
| `w2sg_azim_val_of_zOf_smul` | 两点极坐标表示 + `zOf z = ↑γ • zOf x` ⇒ (γ>0→azim=0) ∨ (γ<0→azim=π) | 二歧 dichotomy 核心 |
| `w2sg_tri_angle_pi` | 0 = αx+βy+γz（αβγ>0）⇒ 轴 y 处 azim 0 y x z = π ∧ azim 0 y z x = π（= TRI-ANGLE，S1） | witness 三角内角 π |
| `w2sg_vv_inj` | L1：i≠j<4 ⇒ vv i ≠ vv j（a i j ≥ 2 + BBs 距离下界） | 全部轮盘机械的相异性 |
| `w2sg_memE_iff` | {x,y} ∈ 边像 ↔ ∃ i<4, {x,y} = {vv i, vv ((i+1)%4)}（无序槽形） | E 成员判定 |
| `w2sg_affGt_pair` | x ∈ affGt {0} {a,b} ⇒ ∃ ν μ > 0, x = ν•a + μ•b（U1） | witness 系数提取 + functional |
| `w2sg_affLt_single` | x ∈ affLt {0} {u} ⇒ ∃ t > 0, x = −(t•u)（W2） | 同上 |
| `w2sg_normal_exists` | 法向泛函 n ⊥ v、⟨w,n⟩=‖n‖²>0（L8 前置） | functional 反证 |
| `w2sg_finrank_span_pair` | ¬Collinear3 0 a b ⇒ finrank (span{a,b}) = 2 | span 迁移 |
| + T1 内嵌（azim_frame_spec + rep_smul_of_zOf + angle_eq_of_exp_eq 组装） | | |

## 3. 主装配蓝图（§4 全设计已定，代码未写）

设 V = range vv、E = 边像、F = dart 像。前提：hFan : ConvexLocalFan V E F（BBsV39 第 4
合取，k=4 → 4≤3 假）；hta 展开得 tauFun V E F − dsv < 0。

1. ** witness 槽形**：{p,q} ∈ E ⇒ {p,q} = {vv i, vv ((i+1)%4)}（memE_iff）；u₀ = vv j
   （periodic）。affGt/affLt 展开（U1/W2）⇒ 0 = f₁•p + f₂•q + t•u₀（f₁,f₂,t>0）。
2. **三角 π**：T2 两次分组（轴 p 与轴 q）⇒ 三角形三内角各 π（两序）。
3. **平面化**：u₀ = slot (i+2) 或 (i+3)（omega）；succ-dart (vv i, vv ((i+1)%4)) ∈ F
   （F = range (vv m, vv (m+1))，succ 定向，见 Evidence §3.4）：
   - 楔 (vv i, vv ((i+1)%4))：∀z∈V, azim 0 (vv i) (vv ((i+1)%4)) z ≤ azim … (vv ((i+3)%4)) ≤ π
     （convexity 合取 + sigmaFan=other）；z := u₀ 处 = π（TRI-ANGLE）⇒ 4th 顶点 azim = π
     ⇒ T3（azim-π→span）⇒ ∈ span{vv i, vv ((i+1)%4)}。
4. **逐 dart π**：F-dart (vv k, vv ((k+1)%4))，σ = vv ((k+3)%4)：
   T1（frame + zOf 比 γr）⇒ γr>0→azim=0（坏支：wedge + azim_eq_zero_iff → p,q,u₀ ∈
   span{vv k} → fan6 矛盾）∨ γr<0→azim=π。
5. **和与终算**：F ⊆ darts、|darts| = 2·|E| = 8（Dih2k 首合取 + dart1OfFan 计数）⇒
   F.ncard = 4；Σ azimInFan = 4π；rhoFun ≥ 1（‖dart.1‖ ≥ 2 annulus）⇒
   tauFun ≥ 4π − 2(π+sol0) = 2π − 2sol0 ≥ π + 2 > 5；dsv ≤ s.d < 0.9
   （¬isEarV39 + J-边 b=cstab + dist ≤ b + 和非负）；linarith 矛盾。

## 4. k=5/6 复制方案

全套件以 k 符号化书写于辅助层，唯 memE_iff/ee_eq/sigmaFan/azimInFan 的 `% 4` 为 k=4 特化。
k=5/6：把 `% 4` → `% k`（omega→mod-算术）、ncard-ee 仍 = 2（轮判定不变）、
三角-平面化分支由 2(±)-slot 改为 slot-枚举（i±1, i±2；k=5/6 时 u₀-补集基数 2/3）；
F.ncard = k（dart1OfFan 计数 2k）；终算 tauFun ≥ kπ − (π+sol0)(k−2) ≥ 2π − 4sol0 > 5
（sol0 ≤ π/2 − 1，见 Evidence §4）。各 case 独立可并行（W2′ 波，估 1 波）。

## 5. 残差缺口（估 0.5 波 ≈ 40–60 行新码 + 2–3 轮编译）

| # | 残件 | 精确卡点与修法 |
|---|---|---|
| 1 | hwk-hme1'/hme2'（vv_inj 内） | simp-only 后单例支被求值为 True：`exact Or.inl trivial` / `Or.inr trivial`（p2p-p2r 往返已验证其他位置同型可用） |
| 2 | sigmaFan_eq 的 eps-predicate 槽 | `refine ⟨Or.inr trivial, hne.symm, ?_⟩`（membership 支 simp 后为 True；非 `trivial`）+ ∀ 支去冗余 rw（已在 p2q 修过一轮，余同型） |
| 3 | azimInFan_eq 的 ncard-rw | `Set.ncard_eq_toFinset_card` 后接 `Set.Finite.toFinset_insert`：内层 `(insert vb ∅).toFinset` 的 `by simp` 需 `Set.Finite (∅:Set V3)` 显式（`by simp` 卡在 Set.Finite ?m）——改用 `have htf : … = insert … (insert … (∅:Finset V3)) := by ext t; simp; rw [htf]`（p2l/p2o 已写出 htf 全文，可直接抄） |
| 4 | mem_span_of_azim_pi 的 hB' 尾 | 乘法重排链 `mul_assoc/mul_comm/mul_div_cancel_left₀` 的顺序（p2r 中 mul_div_cancel''/mul_div_cancel' 不存在于本 Mathlib；改 `mul_div_cancel_left₀ hr₁c (Complex.exp …)`，p2s 已验证该名存在） |
| 5 | 同上 hD 尾 | `rw [← mul_assoc ↑r₂ (Eψ) (-1:ℂ), mul_neg, ← hB', neg_mul] at hD; exact hD`（← mul_assoc 需显式实例化参数，p2s 已写） |
| 6 | inner_eq 尾 | field_simp 后余 `inner ℝ v (w − C•v)` 未展开：加 `rw [inner_sub_right, real_inner_smul_right]` 于 field_simp 后再 `ring`（p2n/p2s 已试，余一层内层展开） |

主装配（§3）未写码：依赖残件 1–6 落绿后为机械装配（TRI-ANGLE/T3/T1 全部已验证）。

## 6. 预算与纪律

- 调用 ~95/110；wall ~2.4h/2.5h（本波收官）。
- 主仓 tracked 零改动（git status 干净实测）；无 lake 调用；未触 lean/.lake 写路径。
- 新件全部 private `w2sg_*` 前缀；零 sorry/admit/native_decide；冻结陈述逐字未动。
