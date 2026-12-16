# DELIVERY — 车道 ejrcfjd-dw-HK-hkirpep-w1（HKIRPEP 链移植 · 非共线性最后一块）

## 0. 总状态
- 基底 = 合并基底 **M1g**（`/tmp/la35split/LA35Sfx31u.M1g.lean`，12,039 行），
  **纯文末追加** 457 行至 **12,496 行**；交付前
  `head -12039 LA35Sfx31u.lean | cmp - LA35Sfx31u.M1g.lean` → **PURE_APPEND_OK**。
- `kit-dw-HK.diff`（对 M1g，463 行）patch **正向 / 反向（-R）round-trip 均 cmp IDENTICAL**。
- 终态探针（probe.final.log）：**EXIT=0，0 error，新增块 0 warning**
  （基底既有 warning 未动；新增块无任何 budget/heartbeat 抬升，
  文件级 `set_option maxHeartbeats 5000000` 行未动（cmp 证明），
  新件 5 处 `set_option maxHeartbeats 400000 in` 探测器（件1/件2/件3/件5/件6），
  全部 400k 内过）。
- `#print axioms` 8 件 public 全部 `[propext, choice, Quot.sound]` 标准三
  （probe.axioms.log，EXIT=0）。
- 禁词 grep（sorry/admit/native_decide/open Classical）新增块 **0 实际命中**
  （唯一字样为块头注记「零 sorry」文档文字，NL 车道同款先例）。
- 主仓 tracked 文件零改动（git status porcelain 空，`lean/.lake/` 未触）。

## 1. 交付形态（多波接力 Wave 1：已闭子件 + 精确前沿，不伪闭）
HKIRPEP 链（约 1500+ 行 HOL）本波**底三件深水核渲染为 Prop 级前沿陈述**，
其上四件（件1/件2/件3/件5/件6）全部闭合并逐件编译验证。前沿关闭即全链解锁。

### 前沿件（Prop 级 def，陈述定型，本体待 Wave 2）
| 前沿 | 陈述 | HOL 对应 | 定尺（Wave 2 接续点） |
|---|---|---|---|
| **A** `hkOzqvsff_p35` | 凸局部扇 + hEE2 + 对径轴 (v,w)(c<0) + 离轴第三顶点 u ⟹ 顶点 u 内角平角 `interiorAngle1 0 FF u = π` 且 ρu、ιu ∈ span{u,v}（平面成员系数形渲染） | `OZQVSFF`（local_lemmas.hl:2056，体约 90 行） | 依赖 `LDURDPN`（LDURDPN.hl:69：`azim 0 u v w = π ⟺ 共面{0,u,v,w} ∧ aff{0,u} 穿 conv0{v,w}`）+ 扇形两邻居夹逼（`wedge_in_fan_ge` 展开 + `azim_in_fan ≤ π` + `LOFA_CARD_EE_V_1` + `AZIM_CYCLE_TWO_POINT_SET` + `MOST_EXPAND_IN_WEDGE_GE`）；LDURDPN 本身可在 Kepler.Geom AzimSpec 面独立闭 |
| **B** `hkAzimMono_p35` | Lunar 对径段：`∃ e, 轨道 dial 单调（k<m≤n ⟹ azim 0 e a ρ^[k]a < azim 0 e a ρ^[m]a）∧ azim 0 e a b = π` | `FIRST_AZIM_CYCLE_EQ_RHO_NODE`(ll:1204) + `RHO_NODE1_MONO_WITH_AZIM`(ll:4557) + 终点平角 | **KCHMAMG 四件套同级**（`LOCAL_FAN_IMP_CYCLIC_SET`、`RHO_NODE_IS_SUCCESEOR_AZIM`、`IDENTIFY_AZIM_CYCLE`(WRGCVDR)、`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`）+ `SEQUENCE_OF_RHO_NODE_IS_SUC`；e = v cross ρv（平面法向）。注意：与 Circular 支的 `KCHMAMG_p35`（LA35Pre 已定型 def）共享工具箱，闭一件可复用到另一件 |
| **C** `hkAzimCone_p35` | 平面扇 dial 桥：x = μ•a + ν•g、¬Collinear3 0 a g、dial(x) ∈ (0,π)、dial(g) ∈ (0,π) ⟹ x ∈ affGt {0,a} {g} | ll:4726 收口面（`azim ∈ (0,π) ⟺ aff_gt {0,v} {ρv}` 的独立渲染） | 线性代数 + AzimSpec 显式构造：e := a × ρa 正交补标架（Cauchy-Schwarz 严格 > 0 给 ν·(g 的 e₂-分量) > 0）；正向用 `Real.arctan2` + `AzimSpec` 构造；反向用同标架系数比对。**三前沿中最轻，可先行闭** |

### 已闭件（模前沿；逐件过编译）
| # | 件 | HOL 对应 | 说明 |
|---|---|---|---|
| 1 | `hkInteriorAnglePi_p35`（= **件1**） | `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（ll:4222）外壳 | 轴点情形 fan7 射线分离杀（HOL `FAN_IMP_NOT_IN_AFF_GE` ll:4034 面替代：c>0 案 + t≥0/t<0 两案全用 fan7 单例集分配律 + affGe 射线系数刻画）；离轴情形套前沿 A。π 与 ρu/ιu span{u,v} 系数结论全闭（模 A） |
| 2 | `hkHalfCircularPlane_p35`（= **件2**） | `HALF_CIRCULAR_IN_PLANE`（ll:4431） | 对径轨道段平面化归纳：b 在轴上 ⟹ 平面 aff{0,v,ρv} 含整条轴，b 免费落平面（免掉 HOL 的 HULL-monotone 循环）；归纳步 = 件1 步进引擎（ρz = ω•z + s•v）+ `kchOrbitCycle_p35` 窗口两两相异。**模件1 全闭** |
| 3 | `hkHalfCircleSubsetCone_p35`（= **件3**） | `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`（ll:4726）+ `GT100`（ll:5534）的 i≠0,1 | 最小命中指标 i₀（`nlPointPresented_p35`）；i₀=0 案 hab 杀、i₀=1 案 collinear{0,a,ρa} 杀（`nlLunarKitA1_p35` = LOCAL_FAN_CHARACTER_OF_RHO_NODE2 面）；中途迭代锥成员 = 件2 平面系数 + 前沿 B 单调（0 = dial(a) < dial(ρ^[l]) < dial(b) = π、dial(ρa) 同窗口）+ 前沿 C 桥。**模三前沿闭** |
| 4 | `hkHKIRPEP_p35`（= **件5**） | `HKIRPEP`（local_lemmas.hl:6027）的轨道-锥两半 = NL `hHK` 界面逐字 | i-半 = 件3 在 (a,b) 定向；j-半 = 件3 在 (b,a) 定向（LUNAR_COMM 平凡：Lunar 定义四支对称）+ 锥换生成元/换锚系数搬运：ιa = ρ^[j-1] b（`hkIvsDet_p35` dart 次坐标唯一 = IVS_RHO_IDD 面，经 `hkRhoInj_p35` ρ-V-单射 + `kchRhoDet_p35`）落 {0,b}-锥 ⟹ ρb 由 ιa 系数反解（除以 β₀）⟹ b = c•a 吸锚换位。**模三前沿闭**（搬运段全闭） |
| 5 | `hkSliceNoncollinearFull_p35`（= **件6**，public 终件） | `PROVE_THE_SLICE_ASSUMPTION` Lunar 支全形 | = `nlSliceNoncollinear_p35`（M1g 已闭）消费 `hkHKIRPEP_p35` 的 hHK 渲染件。**模三前沿闭** |
| — | private 5 件：`hkMemAffGeRayIn_p35` / `hkAffGeEmptyZero_p35` / `hkFan7RayKill_p35` / `hkRhoInj_p35` / `hkIvsDet_p35` | `AFF_GE_2`/`FAN7`/`FAN_IMP_NOT_IN_AFF_GE`/轨道计数/`IVS_RHO_IDD`+`PRE_IVS_RHO_NODE1_DETE` 消费面 | affGe 逐系数、fan7 单例分配律、ρ 单射（轨道周期计数，`nlCardTwoHalfCircle_p35` 同法）、ivs-determinism |

**件4（`HALP_CIRCLE_IS_INTERSECTION` ll:5653）处置**：GT100 的 i≠0,1 已折入件3；
HALP 的另一半（aff_gt ∩ V **⊆** 轨道段反向包含，经 `NOT_INTERSECTION_BWT_AFF_GTS`
ll:5295）经与 NL 车道逐支核验**不被 hHK 界面消费**（NL DELIVERY §1 同结论），
未渲染。HKIRPEP 的内角平角四支（INTERIOR_ANGLE_EQQ/AFF_IVS_RHO_NODE_EQQ/
CONVEX_LOFA_IMP_INANGLE_LE_PI/INTERIOR_ANGLE1_POS）同样不被消费，未渲染。

## 2. hHK 对接说明（下游消费形）
件5 结论与 M1g 中 `nlLunarKillAt_p35` / `nlSliceNoncollinear_p35` 的 `hHK`
形**逐字一致**（含 `2 ≤ i ∧ i < V.ncard` 保留 HOL 形、锥生成元 rho/ivs 槽位）：

```lean
hkHKIRPEP_p35 hOZ hMono hCone hfan hEE2 :
  ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b → Collinear ℝ ({(0:V3), a, b} : Set V3) →
    Lunar a b V E →
    ∃ i j : ℕ, 2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
      (∀ l, 0 < l → l < i → (rhoNode1 FF)^[l] a ∈ affGt {0, a} {rhoNode1 FF a}) ∧
      2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] b = a ∧
      (∀ l, 0 < l → l < j → (rhoNode1 FF)^[l] b ∈ affGt {0, a} {ivsRhoNode1 FF a})
```

**件6 展开形**（三前沿关闭后非共线性全链闭的唯一缺口）：
`hkSliceNoncollinearFull_p35 hOZ hMono hCone hfan hv hw hwv hsub hEE2`
= `nlSliceNoncollinear_p35 hfan hv hw hwv hsub hEE2 (hkHKIRPEP_p35 hOZ hMono hCone hfan hEE2)`。
即 Wave 2 只需给出 `hkOzqvsff_p35`、`hkAzimMono_p35`、`hkAzimCone_p35` 三个
Prop 的**证明项**（def 已定型，勿改签名），件1–件6 无需再动。

## 3. 证明路线要点（写法纪律相关）
- 件1 外壳的轴点杀 = **fan7 射线分离**（`FAN x V E` 第 6 合取
  `affGe {x} e1 ∩ affGe {x} e2 = affGe {x} (e1 ∩ e2)` 对单例集 + affGe 射线
  逐系数刻画 `hkMemAffGeRayIn_p35`（Affsign 直构，v=0 退化案分立）），
  替代 HOL 的 `FAN_IMP_NOT_IN_AFF_GE`（该件未入 LA35 面）。
- ρ-V-单射（`hkRhoInj_p35`）= `kchOrbitCycle_p35` 周期计数（p 窗口两两相异 +
  周期回座），m+1 = p 退化案经 `nlLunarKitA1_p35`（ρx ≠ x）杀——与
  `nlCardTwoHalfCircle_p35` 同法，无新几何。
- 锥换生成元/换锚（件5 搬运段）= `nlMemAffGtPair1_p35` 逐系数 + `b = c•a`
  吸锚 + 除以 β₀ 的显式标量恒等（`hbp` = `div_mul_cancel₀`、`hsc2` 经
  `ring` + `linarith`、`hcomb` 经 `add_smul` 正向 + congrArg）——免
  `CONV0_AFF_GT_EQ`/`COLL_IN_AFF_GT_AFF_GT_EQ` 端口。
- rw 烧点注意：`←` 方向重写含 metavar 的引理（← add_smul）在 Kepler 面
  keyed-matching 下不稳，已全部改显式 have + congrArg（NL 车道纪律同款）。

## 4. HOL 行号链（逐步对应表）
| HOL（local_lemmas.hl 除注明外） | 本块件 |
|---|---|
| OZQVSFF :2056 | 前沿 A `hkOzqvsff_p35`（陈述定型）；件1 离轴支消费 |
| FAN_IMP_NOT_IN_AFF_GE :4034 | `hkFan7RayKill_p35`（fan7 + affGe 射线系数替代） |
| FAN_SUB_NOT_EQ_COLL_IN_CONV0 :4090 | 件1 外壳 `c < 0` 案（fan7 同面直出，未单独端口） |
| LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI :4222 | **件1** `hkInteriorAnglePi_p35` |
| HALF_CIRCULAR_IN_PLANE :4431 | **件2** `hkHalfCircularPlane_p35` |
| FIRST_AZIM_CYCLE_EQ_RHO_NODE :1204 | 前沿 B（打包） |
| RHO_NODE1_MONO_WITH_AZIM :4557 | 前沿 B（打包） |
| LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT :4726 | **件3** 锥成员支 |
| NOT_INTERSECTION_BWT_AFF_GTS :5295 | 未渲染（反向包含不被界面消费，见 §1） |
| GT100 :5534（i≠0,1 支） | **件3** `2 ≤ i₀` 界 |
| AFF_GT_SAME_WITH_ENDS :5375 / CONV0_AFF_GT_EQ / COLL_IN_AFF_GT_AFF_GT_EQ :5488 | 件5 搬运段的逐系数替代（未端口） |
| AFF_IVS_RHO_NODE_EQQ :5578 | 件5 j-半换锚（ιa = ρ^[j-1] b 路线，更省） |
| HALP_CIRCLE_IS_INTERSECTION :5653 | 反向包含不渲染（§1）；其余折入件3 |
| HKIRPEP :6027 | **件5** `hkHKIRPEP_p35`（两半）+ **件6**（全形组装） |
| IVS_RHO_IDD（local_lemmas1.hl 面）/ PRE_IVS_RHO_NODE1_DETE | `hkIvsDet_p35` |
| LUNAR_COMM :5322 | 件5 hLBA（Lunar 定义对称，平凡） |

## 5. 预算自报（2× 口径）
- 全会话工具调用 ≈ **57 次**（侦察 ≈ 22、写块/修错编辑 ≈ 20、探针 **11 轮**
  （主探针 10 + axioms 1，全部 EXIT 齐全）、交付 ≈ 6、队列/杂项 ≈ 9）；
  2× 口径 ≈ **114 当量**，**微超 110 上限**，如实上报。
- 墙钟 ≈ **1.1 h**（02:23 → 03:27），2× 口径 ≈ 2.2 h，**在 2 h×2 内**。
- 超支原因：azim/smul 的 rw 方向与 Mathlib 引理名名差（smul_smul/add_smul
  keyed-matching、add_sub_cancel' 改名）共 5 轮探-修循环；侦察期
  HOL OZQVSFF/LL 链结构判读（避免端口 1500 行全链的前期定位）。

## 6. 文件
- `$S/LA35Sfx31u.final.lean`（终态全文，12,496 行 = M1g 12,039 + 457）
- `$S/append_block.source.lean`（追加块源，457 行）
- `$S/kit-dw-HK.diff`（对 M1g；正向 / 反向 -R patch round-trip 均 cmp IDENTICAL）
- `$S/probe.final.log`（EXIT=0，0 error，新增块 0 warning）
- `$S/probe.axioms.log`（EXIT=0，8 件 axioms 全 [propext, choice, Quot.sound]）

## 7. 给 Wave 2 的接续点（定尺）
1. **前沿 C**（最轻）：`hkAzimCone_p35` 线性代数 + AzimSpec 构造。
2. **前沿 A**：`hkOzqvsff_p35` —— 先闭 `LDURDPN`（Kepler.Geom 面独立件），
   再按 HOL ll:2056 的 sector 夹逼组装。
3. **前沿 B**（最重，KCHMAMG 同级）：`hkAzimMono_p35` —— azim 循环工具箱；
   与 Circular 支 `KCHMAMG_p35`（LA35Pre 已定型）共用四件套，建议同波双杀。
4. 三前沿闭后**无需再动本块任何件**：件1–件6 直接解锁，非共线性全链闭
   （`hkSliceNoncollinearFull_p35` 即终件 public 形）。
