# Lane V 交付 — y-kit W3（Face4/5/6 三 tau 件）侦察结案 2026-10-23

## 0. 侦察结论（打头，P 问题的最终答案）

**三件 `ineq_tau4/5/6_tauVEF_std` 本波零闭合（诚实止步）；真卡点比 W2 预估窄：**
**不需要 tau_fun_local/local_diag/local_std，但绕不开 `f_surr_localization_convex_local`。**

### 0.1 消费链（逐件，三件同构）

目标（K = 4/5/6，`0.206/0.4819/0.712 ≤ tauVEF_p2 V (ESTD V) f`，f = face d，
ncard f = K）
```
⟸ wk_f_surr_tauFun_eq_tauVEF（W2 已备，任意 E 可用）+ wk_dtameK（本波新增）
   dTame K ≤ tauFun V (ESTD V) f
⟸ hineq : JEJTVGB_std_concl 实例化于 (V', E', FF) := (vPrime V f, ePrime (ESTD V) f, f)
   + tauFun vPrime ePrime f = tauFun V (ESTD V) f（azim 桥）
```
HOL 原型 = FaceK 忠实链 `ineq_tauK_tauVEF`（:739/:831/:929）：apply
`f_surr_localization_convex_local` 得 c_local → apply JEJTVGB → 7 条前提 →
`tau_fun_local` 收口。Std 装配（:796/:893/:992）= 忠实链 + y5/y6/y8/y9_hi_std 界。

### 0.2 为什么其余形状全部不声音（穷举）

- `(V, ESTD V, f)`（全扇直配）：wedge 前提 `V ⊆ wedgeInFanGe x E` 几何为假
  （wedge 是 aperture < π 的扇面 sector，装不下环绕原点的全 V）。
- `(s, 面边集, f)`（s = 面顶点、排除 ESTD 弦边）：非边前提
  `{a,b} ∉ E'' → 2h0 ≤ dist` 在弦对上为假（弦对 ∈ ESTD V 距离可 < 2.52）。
- `LocalFan V' E' FF` 定义（LocalAuto1:157）强制 `⋃₀ E' ⊆ V'`，排除一切
  "E' = 全 ESTD V 且 V' ⊊ V" 的混合形状。
- 结论：唯一声音形状 = 局部化扇 (vPrime, ePrime, f)——正是 HOL 的选择。

### 0.3 各前提的绕行（W4 不必再卡这三件）

| HOL 前提/桥 | 绕行（Lean 侧） | 成本 |
|---|---|---|
| `tau_fun_local`（azim 不变性） | faceMap 圈定义性给 σ⁻¹(E)_{v_i}(v_{i-1}) = v_{i+1}；σ 往返得 σ(E)_{v_i}(v_{i+1}) = v_{i-1}；e' 侧 N_{e'}(v_i) = {v_{i-1}, v_{i+1}}（e_prime = 面 dart 的 underlying 边集，localization.hl:100）唯一候选 ε 同值 | ~80 行轨道簿记 |
| `local_diag` | LpFan.3 + ePrime ⊆ E + vPrime ⊆ V（vPrime ⊆ V 是 def 自带） | ~20 行 |
| `local_std` | Std 节不需要：边前提 = Packing V（≥2）+ wk_estd_dist_le（≤2h0，E = ESTD V 定义性） | ~20 行 |
| `packing_v_prime`/`v_prime_subset` | def 级（vPrime ⊆ V）+ Packing/V⊆ballAnnulus 对子集遗传 | 零 |
| azimInFan x e' ≤ π | FullySurrounded + azim 桥（azimDart < π） | 零 |
| FAN 0 vPrime ePrime | fan1/2/6/7 从 FAN 0 V E 逐条继承（ePrime ⊆ E、singletons(vPrime) ⊆ singletons(V) 后 fan6/fan7 陈述逐字相同） | ~40 行 |
| `LOFA_IMP_CARD_FF_V_EQ` | vPrime.ncard = K：面圈顶点两两相异（σ⁻¹ 于 N(v) 单射 + 反向归纳 + 轨道计数） | ~100 行 |

### 0.4 唯一真墙（W4 专项）

`ConvexLocalFan (vPrime, ePrime, f)` 的 wedge 前提：
`∀ x ∈ f, vPrime ⊆ wedgeInFanGe x ePrime`（面凸性：全部面顶点落在每个面 dart
的扇面 sector 内）。HOL 证明链：
`f_surr_localization_convex_local`（RNSYJXM-compiled.hl:327）←
`f_surr_localization`（同文件，产出 local/f_eq/azim_eq/wedge_eq 四件）←
`fully_surrounded_imp_conforming` + `Conforming.DARTSET_LEADS_INTO_SUBSET_WDART_FAN`
+ `Cfyxfty.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`（wdart/conforming 章，
全树未移植）。LocalFan/Dih2k 部分 = 受限超图轨道簿记（dart1(v',e') = f ∪
reverse f，2K 元；f 在 f 上与全扇 faceMap 逐点一致）——可行但量不小。

**W4 具名缺件清单（按依赖序）**：
1. `vPrime`/`ePrime` defs（localization.hl:97/100 逐字移植；`v_prime V FF =
   {v | v ∈ V ∧ ∃w, (v,w) ∈ FF}`、`e_prime E FF = {{v,w} | {v,w} ∈ E ∧ (v,w) ∈ FF}`；
   注意 e_prime 无弦问题，与"两端∈v_prime"直觉不同）；
2. 面圈顶点两两相异 + `vPrime.ncard = K`（K=4/5/6 同构递推，模板 wk_orbit3）；
3. azim 桥（§0.3 第一行）；
4. 受限超图 face 一致 + Dih2k；
5. **wedge（§0.4，唯一实质几何，需 wdart/conforming 章移植立项）**；
6. 装配（三件 ~30 行/件，§0.1 链 + y5/y6/y8/y9_hi_std 界）。

N 的 W3 计划中的 `v_prime4/5_eq`、`y78_eq/y9_eq`、`quad/pent_diags_imp` 属
**忠实链**（带 y-界假设的中间形 `ineq_tauK_tauVEF`）的基建——Std 装配不走它们，
W4 若只冲 `_std` 三件可全部跳过；`ineq_tauK_tauVEF` 忠实件仍卡 tau_fun_local 绕行件
+ local_diag/std（§0.3 已给绕行，若 W4 想连忠实件一起收，按 §0.3 顺序落）。

## 1. 填证清单（本波零目标闭合；新增 3 私件，全部自身完全证明）

| 件 | 证法 |
|---|---|
| `wk_dtame4` : dTame 4 = 0.206 | rfl（if 链核层可判定） |
| `wk_dtame5` : dTame 5 = 0.4819 | rfl |
| `wk_dtame6` : dTame 6 = 0.712 | rfl |

插入点：§3b（目标群之前，防前向引用）。W4 装配消费（bank 结论
`dTame (vPrime.ncard)` 折算数值）。

## 2. sorry 前 → 后

- 本文件定理证明 sorry：**4 → 4**（侦察结案 lane：perimeter + tau4/5/6 原位保留）。
- def 桩：0 → 0；新增 sorry：0。
- axiom 探针：无公开件变动（新增全 private 且零消费者）；三目标陈述/证明体
  逐字未动，仅 NEEDS 注记更新。

## 3. 三分类统计

- 机械已填：0。
- 卡桥或外部锚（三件，同一具名）：`ineq_tau4/5/6_tauVEF_std` —— 唯一真墙 =
  `f_surr_localization_convex_local`（§0.4），wdart/conforming 章未移植；
  其余缺件全部有绕行路线（§0.3）。
- 疑似假陈述：0。

## 4. 陈述问题清单

无。三目标陈述与 HOL finalized 形逐项同义（N 的 §2 结论复核维持）。
**勘误一条（N 的 WAVES.md §2）**："f_surr_localization_convex_local 不在
Face4/5/6 的消费面"不成立——FaceK 忠实链战术第一步即消费它
（lp_main_estimate-compiled.hl:752 `let_RULE f_surr_localization_convex_local`）。

## 5. 给下一波（W4/localization 线）的上下文笔记

1. **立项建议**：W4 = RNSYJXM 移植专项（f_surr_localization + 其 conforming
   依赖三件），落地后三件 Std 按本文件 §0.1 链机械收口（预估装配各 ~30 行，
   缺件 1-4 + 6 合计 ~250 行簿记 + 墙的移植量）。依赖章地图见 §0.4。
2. **绕行件优先落**：§0.3 的 azim 桥 + 顶点相异件与墙解耦，可先行（与
   perimeter lane 无冲突；全部 private、零消费、不增 e2e）。
3. **踩雷沉淀（供 §5.3）**：
   - `git diff` 在 /tmp 克隆里可能以落后 HEAD 为基线（本克隆 HEAD = c63e2f4b，
     落后主仓 W1/W2 落地段）——**lane diff 必须对动手前备份做**，勿信克隆内
     git diff（本波 1540 行假 diff 即此因）。
   - `wedgeGe 0 v w u = {z | 0 ≤ azim 0 v w z ∧ azim 0 v w z ≤ azim 0 v w u}`
     （PackingAuto2:271）；`wedgeInFanGe` 分支 `1 < (ee e.1 E).ncard`，else univ
     （LocalAuto1:163）。
   - `e_prime` 的 HOL 定义是**有向**的（(v,w) ∈ FF 给边 {v,w}），别按
     "两端 ∈ v_prime" 直觉重述——LocalAuto2 的 slicev/slicee/slicef_p2 是
     另一组（HOL localization.hl:149-153），语义不同，勿混淆。
   - `HasOrders`/`Dih2k`（LocalAuto1:143）的 `H.darts.card = 2 * k` 在受限
     超图上恰好成立（dart1(v',e') = f ∪ reverse f）——这是 LocalFan 展开的
     关键巧合，W4 直接用。
4. **dTame 折算链**：`dTame (vPrime.ncard)` 需先有 vPrime.ncard = K，再
   wk_dtameK——顺序不能反（dTame 对 ≠K 的参数落到 tgt = 1.541）。

## 6. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → EXIT=0，0 error
  （/tmp/w3_iter1.log）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.TameLp` → **EXIT=0，0 error，"Build completed
  successfully (8747 jobs)"**（/tmp/w3_finalbuild.log，内存空闲 90% 时起跑）。
- diff（对动手前备份 /tmp/origTameLp_w3.lean，md5 665666fa…）：**+53/−5**
  （删 5 行旧 NEEDS 注释；新增 48 行结案注记 + §3b 三私件；新增行零禁词）。
  三个 sorry 行原位未动。
