# ContraFan W2 交付报告（投影 helper + segment_inter_conv + rotation2 家族）

- 车道：ContraFan 四点链 Wave-2（Lane M）。工作区 /tmp/p4pD（APFS 克隆）。
- 基线：lane 文件 md5 90421be01ff06afbc78ffe7018c706c6（= W1 交付副本，2863 行）。
- 交付：纯追加 **+715 行**（2863 → 3578），唯一 tracked 改动 = ContraFanDeep.lean；
  diff 对备份 0 删改行；新内容禁词扫描（sorry/admit/native_decide）= 0；
  ContraFan.lean 本波未碰。
- 验收：`lake env lean` 0 error；文件内 #print axioms 探针（/tmp 副本）——
  W2 九件新定理连同 W1 四件全部 = **[propext, choice, Quot.sound] 标准三**，0 error；
  终查带锁 `lake build Kepler.Text.ContraFanDeep` 结果见文末（排队执行）。

## 1. 填证清单（按文件内顺序；行号 = 交付后 ContraFanDeep.lean）

W1 四件落点不变（cf4_ballAnnulus_mk :2610 / cf4_dot_of_dist2 :2618 /
cf4_separation_plane_4_points :2630 / cf4_rotation_1 :2717 / cf4_rotation_1_full :2819）。
W2 新增（全部 private、自身完全证明）：

| # | 定理 | 行 | HOL 锚点 | 一句话证法 |
|---|---|---|---|---|
| 0a | `cf4Proj`（def）+ orth/self/id_of_orth/add/smul/dot_n 六件 kit | 2872-2916 | :131-174（PROJECTION_* 的存留件） | HOL `projection d w`（⊥ 残差）的 Lean 显式化；orth 分 d=0/≠0 两支（无 d≠0 假设）；add/smul 线性性走 module；dot_n 用 inner_sub_left + real_inner_smul_left |
| 0b | `cf4_projection_dist_le`（W2a） | 2932 | :267-283 PROJECTION_DIST_SPECIAL_LE | 残差-影子正交分解 + 勾股恒等式（pyth 局部件）：dist(x+shadow v,w)² = dist(x,pw)² + (lam−mu)²‖d‖²，hle 平方后 linarith |
| 0c | `cf4_mem_convexHull3` | 3004 | —（Mathlib Finset.mem_convexHull'） | 三点凸包成员的系数提取：w 0/w v2/w v4 拆和（fin_sum_three），t2+t4 = 1 − w0 ≤ 1 |
| 1 | `cf4_collinear_mk_smul` | 3033 | —（COLLINEAR_LEMMA 反向） | b = c•a ⟹ {0,a,b} 共线（p₀:=0, z₀:=a 的显式构造） |
| 2 | `cf4_rotation_2_family`（**W2c checkpoint 中转件**） | 3045 | :1395-1675 rotation_lemma_segments（非退化支吸收） | cf4_rotation_family_special 给族+dist-to-pu+锥成员；穿越不变量 = cf4_aff_ge_inter_segments（p := g t）；dist-to-qw：τ>0 主支 pu ∈ cone{qv,qw} ⟹ g t ∈ cone{qv,qw} ⟹ cf4_rotation_dist_decrease；**τ=0 退化支**（qw = κ•qv、κ ≤ 0）走 C–S 直接界（abs_real_inner_le_norm + 平方展开 nlinarith） |
| 3 | `cf4_segment_inter_conv`（W2b） | 3153 | :3266-3378 | 恒等式 (A) u(v1−v2)+u'(v3−v2) = t4•d+(1−t2−t4)(−v2)；cf4Proj 线性投影后与投影段穿越点 px 的 dot 方程联立：(1−t)a+tb=0（a<0<b）解唯一 ⟹ u = up；px 双表示比较 + pu ≠ 0 消标量 ⟹ tp = 1−t2−t4 ≥ 0；x 以 (t2,t4) 入凸包（cf4_smul_mem_convexHull3） |
| 4 | `cf4_pyth_axis` | 3249 | —（PITHAGO 模式） | ‖y + a•d‖² = ‖y‖² + a²‖d‖²（y ⊥ d），内积展开 ring |
| 5 | `cf4_rotation_2`（**W2c 主件**） | 3257 | :3379-3813 | 凸包分解 (u,t2,t4) → hull⊆cone 喂分离法向（早应用于 v1）→ 残差 dot 事实（qv,qw ≠ 0、pu ≠ 0 反证、¬coll{0,qv,pu}）→ iA/iProj 投影恒等式 → checkpoint 族 g → f t := g t + lam•d + v2（hf0、hf1n、hdist2/hdist4 勾股双保、W2a 两界 ‖f t‖≤‖v1‖ 与 dist(f t,v3)≤dist(v1,v3)）→ 情形 A（全程 ≥2）反证（continuous_lemma 在 h=1：全程支 f1·n=0 走 cf4_segment_inter_aff_ge_ends + L3PF；首穿支三支 L3PF）→ cf4_ivt_first_dec 打靶 ‖f s‖=2 → continuous_lemma 在 h=s（首穿支排空、全程支存续）→ 分离法向再应用于 f s → W2b 收尾（proj(f s−v2) = g s + 投影穿越不变量） |
| 6 | `cf4_rotation_2_full`（W2d） | 3547 | :3814-3865 | 两次 cf4_rotation_2（第二次 (v1,v3) ↔ (v3,w1) 换位 + segment_symm），四条到 v2/v4 距离原值保持；锥交 = 凸包交点提取系数（cf4_mem_convexHull3）入锥（affGe_0_2_char） |

HOL 对应消解：`rotation_lemma_segments`（:1395-1675，280 行）未单移——其非退化支被
「checkpoint + cf4_aff_ge_inter_segments」组合吸收，共线支在应用点被 qv·n < 0 < qw·n
（⟹ ¬coll{0,qv,pu}）排除；real^1 lift/drop 噪声被 Lean 侧 `f : ℝ → V3` +
`cf4_ivt_first_dec`（Icc 直接作用）吸收；`dist_decreasing_ivt_lemma` 由既有
`cf4_ivt_first_dec` 替代（同 W1）。

## 2. 剩余 sorry

- ContraFanDeep.lean：0 → 0（纯追加，无既有 sorry；九件新件全部自身完全证明）。
- 全链 e2e 直源仍为 1（ContraFan.lean:613），符合侦察预期（Deep 无消费者，恒 1）。

## 3. 三分类统计

- 机械未填：0（W2a/W2b/W2c/W2d 全闭合，checkpoint 中转件一并闭合）。
- 卡桥或外部锚：0。
- 疑似假陈述：0。

## 4. 陈述问题清单

无。各件与 HOL 逐句对齐：W2b/W2c/W2d 的前提-结论形状逐字核对
（:3266-3378 / :3379-3813 / :3814-3865）；结论 `norm v1' = 2` 的**精确 2**（非 ≤）
与 HOL 一致，是 IVT 首穿打靶的产物。

## 5. 给 W3（etaY 盒界 + 外心恒等 + 终局矛盾）的遗产

### 5.1 下游接口（W3b/W3c 直接消费）

- W2d 结论：`∃ v1' v3', annulus ∧ ‖v1'‖ = 2 ∧ ‖v3'‖ = 2 ∧ dist v1' v3' ≤ 2h0 ∧
  dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧ dist v2 v3' = dist v2 v3 ∧
  dist v3' v4 = dist v3 v4 ∧ segment[v1',v3'] ∩ cone{v2,v4} ≠ ∅`（**锥形**，喂 W3b
  外心件刚好）；配套 W1d `cf4_rotation_1_full` 结论是四交叉距离**恰 2** 形。
- W1 的 `cf4_dot_of_dist2`（‖v‖=2 ∧ dist v w=2 ⟹ inner v w = ‖w‖²/2）即 W3b 首子目标
  工具；四个交叉距离各用一次。
- W3b 的中点 m = (v1'+v3')/2 等距三条：`cf4_pyth_axis`/`cf4_norm_sq_sub`（:896）
  是现成代数件；半径式按 p25_radv_etay_core（PackingAuto25.lean:999，private）
  路线重推，annulus 距离 ≥ 2 给 ¬affineDependent + 三对互异（同 scout 注记）。
- W3c 的 8.8 + 6.3504 < 16 数值链：h0/2.52 记账走既有 `two_h0`（:56），不等式留
  符号形 `2 * h0` 喂 linarith（W1 遗产第 10 条仍有效）。

### 5.2 W2 新增可复用私件（同文件直接引用）

`cf4Proj` kit（orth 无 d≠0 假设版 / add / smul / dot_n / id_of_orth）、
`cf4_projection_dist_le`、`cf4_mem_convexHull3`（凸包系数提取，W4 终件装配大概率
还要用）、`cf4_collinear_mk_smul`、`cf4_rotation_2_family`（若 W4 需要"族"形态
可绕过主件直接取）、`cf4_pyth_axis`、`cf4_segment_inter_conv`。

### 5.3 W2 实测 API/战术雷区（W3 直接复用）

1. `eq_or_lt_of_le (h : a ≤ b)` 给 **a = b ∨ a < b**（左侧在前）；`rw [h]`/`rw [← h]`
   方向错会连环炸——第一步 rewrite 失败先查方向。
2. `obtain ... := hx` 清除 hx；后续要用就 `obtain ... := id hx`。
3. `rw [cf4Proj] at h` 只重写第一个实例化匹配项；全展开用 `simp only [cf4Proj] at h`。
4. `t4 • 0` 用 `smul_zero`，`0 • a` 用 `zero_smul`（方向别混，W1 遗产第 3 条再现）。
5. 内积减法/负号在**第一参数**用 `inner_sub_left`/`inner_neg_left`（HOL DOT_LSUB/
   DOT_LNEG 直译）；写 right 会 "did not find occurrence"。
6. `cf4_pyth_axis` 型「⊥ + 沿轴平移」勾股恒等式是距离双保的通用引擎，W3b 半径式
   计算可直接搬。
7. 成对系数恒等式先手推（W2b 的 (u−up)(v1n−v3n)=0 首版差因子 2：u'−up' = −(u−up)）。
8. L3PF/辅助引理应用处的 `_` 匿名参数（`hba 1 _ ...`）在隐参位置不合成——
   显式 `Set.mem_Icc.2 ⟨...⟩` 喂全。
9. `push_neg` deprecation 警告无害（文件内既有用法同款）。
10. rcases 对 `.Nonempty (∩)` 的三元解构 ⟨x, hxseg, hxcone⟩ 全波正常（W1 遗产第 1 条
    的诡异失败本波未复现；但 obtain 后变量清除问题第 2 条必须防）。

## 6. 构建与 axiom 面证据

- `lake env lean Kepler/Text/ContraFanDeep.lean`：0 error（收笔终查前多轮全绿）。
- #print axioms（/tmp 探针副本，语句置于 namespace 内）：9 件 W2 新定理 + 4 件 W1
  定理全部 `'...' depends on axioms: [propext, choice, Quot.sound]`，0 error。
- 带锁 `lake build Kepler.Text.ContraFanDeep`：**BUILD_EXIT=0，
  "Build completed successfully (8689 jobs)"**，日志 0 error（仅风格类 linter 警告）。
