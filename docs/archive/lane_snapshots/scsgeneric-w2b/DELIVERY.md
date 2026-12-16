# DELIVERY — lane scsgeneric-w2b（JKQEWGV2_CASE_4_p23，续 scsgeneric-w2）

基线 HEAD **8241c7f3**（LA23 与 babc18af 一致）；工作副本 /tmp/sgw2b/；主仓 tracked
零改动（git status --porcelain 仅余一条他车道误写的未跟踪 p15.log，非本车道产物、未触碰）。

## 0. 状态：**未闭合（备料式交付 = 验证过的wheel套件 + 修正式残件，目标保持 sorry）**

冻结陈述 `JKQEWGV2_CASE_4_p23` 的 `sorry` 保留（净变化 0，未硬凑）。本波产出 =
其闭合所需的**主装配核心套件**：`w2sg_wheel_core`（k=4 轮盘 + circular witness ⇒
四个 dart 的 azimInFan 中三个顶为 π、第四个 ≥ 0，故 Σ ≥ 3π）+ 六残件修正式
（T3 / inner_eq / normal_exists / sol0 界）+ 坐标/二歧工具。整文件 Work.lean
RC=0、32 处 sorry 与基线一致、新件 #print axioms 全部标准三。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `kit-sgw2b.diff` | 单文件 `lean/Kepler/Text/LocalAuto23.lean` +510/−0；`git apply --check` PASS（@8241c7f3 实测）；插入 14 件 private `w2sg_*`，冻结陈述零改动 |
| `Work.lean` | 应用后整文件（3368 行）；standalone RC=0；sorry 32 处与基线一致 |
| `Evidence.md` | 探针日志、#print axioms 原文、API 陷阱档（接第一波编号） |
| `LA23head/LA23work/check/newblock1/newblock2` | 中间产物（基线、整文件、axioms 检查副本、两段插入块） |
| `probes/` | 第一波 Probe2.lean 与 p2q.log（残件起点参照） |

## 2. 新件清单（全部 private、零 sorry、零 native_decide、标准三）

| 件 | 内容 | 状态 |
|---|---|---|
| `w2sg_mem_span_of_azim_pi` | T3：azim = π ⇒ d ∈ span{a,b}（frame + rep_smul 路线，B'/D' 乘法重排已修） | 绿 |
| `w2sg_inner_eq` | 法向泛函内层恒等（set K + hm2 转移 + hkey 代换，已修） | 绿 |
| `w2sg_normal_exists` | L8 前置：n ⊥ v、⟨n,n⟩ > 0、⟨w,n⟩ = ⟨n,n⟩（n = w − (⟨w,v⟩/⟨v,v⟩)•v） | 绿 |
| `w2sg_arcsin_third_ge` / `w2sg_sol0_nonneg` / `w2sg_sol0_le_pi_half` | sol0 = π/2 − 3·arcsin(1/3) 的非负与 ≤ π/2 − 1 界 | 绿 |
| `w2sg_hncol_ne` / `w2sg_coll3_symm` / `w2sg_coord_uniq` | ¬Coll3 辅助、Collinear3(0,a,b) 对称、(a,b)-坐标唯一性 | 绿 |
| `w2sg_azim_plane_dich` | T1 平面版二歧：y = γ•x + δ•β ⇒ (azim = 0 ∧ γ > 0) ∨ (azim = π ∧ γ < 0) | 绿 |
| `w2sg_coll3_of_smul_sum` | 0 = f₁a + f₂b + tu（正系数）⇒ ¬Coll3 0 a u ∧ ¬Coll3 0 b u ∧ 三点非零 | 绿 |
| `w2sg_span_pair_eq` | 生成元同域 + finrank 2 ⇒ 子空间相等 | 绿 |
| `w2sg_neg_of_pos_mul_neg` (+') | 正积 + 一因子负 ⇒ 另一因子负 | 绿 |
| **`w2sg_wheel_core`** | **主装配核心**（见 §3） | 绿（maxHeartbeats 1.6M in） |

## 3. `w2sg_wheel_core`（主装配核心）

**陈述**：a b w₂ w₃ u、正系数 0 = f₁a + f₂b + tu、u ∈ {w₂, w₃}、四边 ¬Coll3、
三组 wedge ≤ 与 hpile ≤ π ⇒ `azim 0 a b w₃ = π ∧ azim 0 b w₂ a = π ∧ azim 0 w₃ a w₂ = π`。

**证明树**（~190 行）：
1. `w2sg_coll3_of_smul_sum`：¬Coll3 0 a u、¬Coll3 0 b u、三点非零。
2. TRI-ANGLE（`w2sg_tri_angle_pi`，第一波 landed）：azim 0 a b u = π ∧ azim 0 a u b = π。
3. T3 ⇒ u ∈ span{a,b}；坐标 (ξu, ηu)；hsum 坐标方程 ⇒ ξu = −f₁/t、ηu = −f₂/t（均负）。
4. **g₀ = azim 0 a b w₃ = π**：case A（u = w₂）经 wedge-at-u（π ≤ g₀ ≤ π）；case B（u = w₃）直接 = htri1。
5. w₃ ∈ span{a,b}（T3 on g₀）。
6. **g₁ = azim 0 b w₂ a = π**：case A 用 witness 坐标符号（χ(b,u) = f₁/t > 0、χ(b,a) = −1 < 0 ⇒ 二歧 γ < 0）；case B 经「BAD(1) 坍塌 z = u ⇒ 与 dich-1 的 γ' > 0 冲突」两路灭绝 ⇒ 只能 π。
7. **g₃ = azim 0 w₃ a w₂ = π**：case A 用「collapse-z=b + χ-和恒等（ht1/ht2 线性组合）+ δ₄ > 0」双支灭绝（degenerate b = c•w₃ 支由 δ₃ = ξu < 0 灭）；case B 经「wedge-at-3 z = b ⇒ π ≤ g₃ ≤ π」直接（wedge 的 π 来自 witness 坐标符号 + dich on azim 0 w₃ a b）。
8. 结论三元组按 case A/B 的 huw₂/huw₃ 重写回原索引形。

## 4. 主装配残余缺口（W2′ 一波可闭，估 ~150 行）

1. **w2sg_ee_eq / w2sg_ee_ncard / w2sg_sigmaFan_eq / w2sg_azimInFan_eq**（未入本 kit）：
   修正式已写到最后一层（ee_eq 的 hwk 反例块重构为 hset 元素匹配两支、
   ee_ncard 的 card_empty、sigmaFan 的 ε-槽 `Or.inr/inr trivial` 与 subst 分支、
   azimInFan 的 htf-_transfer），残余卡点为 `Set.mem_insert`-族在 V3 上的
   elaboration 顺序（见 wl.log 最后错误批次），预计 ≤2 轮编译。
2. **装配桥**（hinj/hncol/hwedge/hpile 从 ConvexLocalFan 的 FAN 投影提取，
   fan6 经 `insert 0 e = {0, x, y}` 与 Collinear3 展开对接）。
3. **w2sg_tau_lower**：wheel 三 π + 第四 dart azim_nonneg + rhoFun ≥ 1（annulus norm ≥ 2,
   2*h0−2 = 0.52 > 0）⇒ setSum ≥ 3π（F = 4-dart finset，card 4，per-term π·ρ ≥ π）
   ⇒ tauFun ≥ 3π − 2(π+sol0) = π − 2sol0 ≥ 2（sol0 ≤ π/2 − 1）。
4. **终算**：taustarV39（k=4 else 支）= tauFun − dsv < 0，dsv ≤ s.d（¬isEarV39 经
   s.k = 4 ≠ 3；setSum ≥ 0 经 dist ≤ b ≤ cstab）< 0.9，与 2 ≤ tauFun linarith 矛盾。

## 5. W2′（k=5/6）注意点

全套件以 k 符号化书写于辅助层（`% 4` 仅在 memE_iff/ee_eq/sigmaFan_eq/azimInFan_eq）；
k=5/6 时 `% 4 → % k`、三 π-结论由 wheel 的 4-slot 改 slot-枚举（i±1, i±2），
Σ ≥ (k−1)π − 坏 dart 补偿、终算 tauFun ≥ (k−2)π − (k−2)sol0 类似。`_hpileBW₂`
参数在本波未用（k=4 的 dich-1 良支无需 pile 上界），k=5/6 可能需要恢复。

## 6. 预算自报

工具调用 ~92/120；wall ~2h50m/3h（含恢复后延续）。编译轮 ~14 次（探针 ~10s/次、
Work.lean 整文件 ~2min/次）。主仓 tracked 零改动；无 lake 调用；未触
lean/.lake 写路径、/tmp/lfainteg、/tmp/pm12_oleans、/tmp/orch_*、/tmp/lane_*、他车道目录。
