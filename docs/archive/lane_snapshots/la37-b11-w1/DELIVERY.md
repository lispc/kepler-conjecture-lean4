# la37-b11-w1 DELIVERY — LA37 塔最后三件收口

## 0. 一句话结论

`SUB_LUNAR_DEFORM_LEMMA_p37` 已闭（标准三，LA37 own-sorry 3→2）；余下两件
`MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_p37` **在冻结陈述下不可证（陈述为假）**：
本仓 `Deformation` 把 HOL 的**开**区间 `real_interval (a,b) = {x | a<x<b}` 编码成
**闭**区间 `Icc a b`（LocalAuto1:129），于是 `Deformation f V a b` 只给
`a ≤ 0 ≤ b`，而 HOL 原文给 `a < 0 < b`。两件结论都对 `t ∈ (-e,e)`（含负侧）
量化，但 `hpin/haff` 只在 `Icc a b` 上约束 `f`；取 `a = 0` 时负侧 `f u` 完全不受
约束 ⇒ 结论可被打破（反例见 §4.1）。`SUB_LUNAR` 之所以可闭，正是因为它**显式**
带 `a < 0`、`0 < b` 两条假设（HOL 原陈述自带）。

## 1. 闭件表

| 件 | 证明一句 | 公理面 |
|---|---|---|
| `SUB_LUNAR_DEFORM_LEMMA_p37`（LA37:2250 work） | `w5cB3_affGt_window_all`（HOL 段 5 窗口：`∀u'∈V, f u' t ∈ affGt {0,v} {u'}`）→ 新增 `w5cB11_cover_edges`（段 7b：由 `HKIRPEP_ALT_p37` 弧索引证后继同半 + `w5cB4_cone_subset_of_half`/`w5cB11_cone_line_half` 把每条边像锥放进 `Hv` 或 `Hv'`）→ 新增 `w5cB11_sep_of_cover`（段 8：边锥半 × 目标顶点半 2×2 分派：同半 `COLL_IN_AFF_GT_INTER_EMPTY_p37`，异半 `AZIM_PI_LEMMA_p37` + `interiorAngle1 0 FF v < π`，边界目标 `AFF_LT_SUBSET_AFF11_p37` + `w5cB11_affGt_inter_line_empty`）→ `w5cB3_lunar_window` 收口 | `[propext, Classical.choice, Quot.sound]` |

新增 kit 全部净证，公理面同为标准三（见 Evidence §5）。

## 2. own-sorry base → work 逐条点名

| 位置 | base（20433651 / 收工前 HEAD 同文） | work（Work.lean） |
|---|---|---|
| `SUB_LUNAR_DEFORM_LEMMA_p37` | sorry（base 1775 行） | **已闭**（2250 行起，体 15 行 + 上方 495 行 private kit） |
| `MHAEYJN_CONVEX_LOCAL_FAN_p37` | sorry | sorry（未闭，§4） |
| `MHAEYJN_p37` | sorry | sorry（未闭，§4） |

own-sorry：**3 → 2**（`#print axioms SUB_LUNAR_DEFORM_LEMMA_p37` = 标准三）。

## 3. 新增 w5cB11 kit（全部 `private`，纯增；work 行号）

| 行 | 件 | 内容 |
|---|---|---|
| 1778 | `w5cB11_mem_affineSpan_pair_zero` | `z ∈ aff {0,v} → ∃c, z = c•v` |
| 1815 | `w5cB11_smul_mem_affineSpan_pair_zero` | `c•v ∈ aff {0,v}` |
| 1824 | `w5cB11_affGt_inter_line_empty` | `¬Collinear {0,v,dir} ⇒ affGt {0,v}{dir} ∩ aff{0,v} = ∅` |
| 1857 | `w5cB11_cone_line_half` | 边界点 + 半锥点生成锥 ⊆ 半锥（`p≠0`，`p≠q` 由上一行反证） |
| 1893 | `w5cB11_succ_half_v` | `HKIRPEP_ALT` 弧索引：`a ∈ Hv ∩ V ⇒ ρa ∈ Hv ∨ ρa = w` |
| 1919 | `w5cB11_succ_half_w` | 对偶：`a ∈ Hv' ∩ V ⇒ ρa ∈ Hv' ∨ ρa = v` |
| 1946 | `w5cB11_image_pair` | `(f · t) '' {a,b} = {f a t, f b t}` |
| 1960 | `w5cB11_cover_edges` | 段 7b 覆盖：`∀s ∈ image E, cone s ⊆ Hv ∨ cone s ⊆ Hv'` |
| 2078 | `w5cB11_sep_of_cover` | 段 8：覆盖 + 2×2 分派 ⇒ `hsep`（含 `hang : interiorAngle1 0 FF v < π`） |

未消费 `w5cB4_SUB_LUNAR_DF_cond`（B7 已裁定其 `hdv/hdw` 半锥槽不可满足）与
`w5cB9_SUB_LUNAR_DF_cond`（它定义在文件末尾、位于 SUB_LUNAR 之后；其体
`w5cB3_lunar_window` 一行，本件直接调用同一行）。

## 4. 未闭件缺口（逐条，精确到假设名与所需引理）

### 4.1 首要缺口（陈述层，非证明缺口）：`Deformation` 的区间是闭的，冻结陈述为假

- 事实：HOL `real_interval (a,b) = {x | a < x ∧ x < b}`（`reference/.../Multivariate/realanalysis1.ml:2997`，开区间），故 HOL `deformation f V (a,b)` 蕴含 `a < 0 < b`。
- 本仓：`Deformation`（LocalAuto1:129）= `0 ∈ Icc a b ∧ (∀v∈V, ∀r∈Icc a b, ContinuousAt (f v) r) ∧ ∀v, f v 0 = v`，只给 `a ≤ 0 ≤ b`。
- 冻结陈述（LA37 head，逐字）：`MHAEYJN_CONVEX_LOCAL_FAN_p37` 只有 `_hd : Deformation f V a b`，`_hpin/_haff` 都只在 `t ∈ Icc a b` 上；结论却 `∀t, -e < t ∧ t < e → …`。`MHAEYJN_p37`（`MHAEYJN_prop_p37`）同构。
- 反例（a = 0, b = 1）：取任一 `ConvexLocalFan V E FF` + `Lunar v w V E`，`u ∈ V\{v,w}`，令
  `f u t = u`（t ≥ 0），`f u t = u + (-t)•n`（t < 0），其余 `f x t = x`，其中 `n` 垂直于仿射平面 `aff {0,v,w,u}`、方向取使 `azim 0 (u+s•n) (ρu) (ivs u) > π` 的一侧（`s>0` 小；在 `s=0` 处该方位角 `= π`，随 `s` 线性离开，一侧必 `> π`）。
  则：`0 ∈ Icc 0 1` ✓，`f` 连续 ✓，`f · 0 = id` ✓，`hpin` 在 `[0,1]` 上成立（`f u t = u`）✓，`haff` 在 `[0,1]` 上成立 ✓；但 `t = -s`（任意小）时 `V'` 含 `u+s•n`，dart `(u+s•n, ρu) ∈ FF'`（原像 `(u,ρu) ∈ FF`）的 `azimInFan = azim 0 (u+s•n) (ρu) (ivs u) > π`，违反 `ConvexLocalFan` 的 `azimInFan ≤ π` 合取。故两件在冻结陈述下不可证。
- 修复（需主控/用户裁，二者都是 statement/definition 面改动，超出车道权限）：
  (a) 收紧 `Deformation`：`(0:ℝ) ∈ Ioo a b`（保留 `Icc` 上的连续性/钉住读取处不变；`Ioo ⊆ Icc`，消费侧仍得到 `a ≤ 0 ≤ b`）。影响面：需要检查所有**构造** `Deformation` 的站点补 `a<0<b`（多为上游输入，量小）。
  (b) 或按 `SUB_LUNAR` 先例，在 `MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_prop_p37` 的陈述上加 `_ha : a < 0`、`_hb : 0 < b`（与 HOL 语义等价，但违反"陈述逐字冻结"）。
  建议 (a)：一处定义修正，全部下游陈述保持逐字。

### 4.2 修复 4.1 后的残余证明缺口（凸性转移，HOL lunar_deform.hl:3644-4985 的 ~800 行）

已核对为**标准三、可直接消费**的物料：
`XRECQNS_UPDATE_p37`（LocalFan 像）、`AZIM_IN_FAN_RHOND_IVS_RHOND`（LA6:901）、
`WEDGE_IN_FAN_RHOND_IVS_RHOND`（LA6:917）、`LOCAL_FAN_FACE_FF_p37`、
`LOCAL_FAN_RHO_NODE_PROS2_p37`、`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`、
`LOFA_IN_V_SO_DO_RHO_NODE_V`、`IVS_RHO_NODE_DIFF_ID`、`LOCAL_FAN_RHO_NODE_IVS`、
`IVS_RHO_IDD`、`DETER_RHO_NODE`、`LOCAL_FAN_IMP_IN_V`、`LOCAL_FAN_FINITE_V`、
`CVX_LO_IMP_LO`、`AFF_GE_2_2`、`COLL_IN_AFF_GT_AFF_GT_EQ`、
`COLL_IN_AFF_GT_TOO`、`NOT_COLL_RHONODE_SND_POINT`、`LOCAL_FAN_ORBIT_MAP_V`。

残余缺口（按可切分程度）：
- **G1（中）rho/ivs 像恒等**：需 `rhoNode1 FF' (f a t) = f (rhoNode1 FF a) t`、
  `ivsRhoNode1 FF' (f a t) = f (ivsRhoNode1 FF a) t`（HOL 用
  `LOCAL_FAN_IMP_IN_V` + `DETER_RHO_NODE` / `IVS_RHO_NODE1_DETE`）。起点：
  已有 private `w5cB10_bij_and_map_comm`、`w5cB10_nodeMap_eq`/`edgeMap_eq`、
  `HYP_ISO_LEMMAA_p37`；需把 hypermap 的 map 交换律落到 `rhoNode1/ivsRhoNode1`。
- **G2（大，本件的真正硬核）三条例外 azim 不等式**（`a ∈ {u, ρu, ivs u}`；
  三者 t=0 处原值恰为 `interiorAngle1 0 FF a = π`，不能用连续性保号）：
  (i) `azim 0 (f u t) (ρu) (ivs u) ≤ π`；
  (ii) `azim 0 (ρu) (ρ(ρu)) (f u t) ≤ π`；
  (iii) `azim 0 (ivs u) (f u t) (ivs(ivs u)) ≤ π`。
  HOL 4020-4300 用轨道位置分派（`n < i` / `n = i-1` / `n = i` / `n = i+j-1` …）
  + `Fan.th3a` + `COLL_IN_AFF_GT_AFF_GT_EQ` + `AFF_GE_MONO_RIGHT` +
  `aff`/`affine hull` 归约。**额外阻断**：该段依赖
  `Local_lemmas1.DIJ_AFF_GE_PARTITION`，其 Lean 孪生 `DIJ_AFF_GE_PARTITION`
  （LocalAuto6:584）**仍是 sorry**（`#print axioms` 含 `sorryAx`）；照抄 HOL 路线
  必须先补它（或绕开，自证 `affGe {u,v}{w} = aff {u,v} ∪ affGt {u,v}{w}`）。
- **G3（中）楔包含**：`∀a∈V, V' ⊆ wedgeGe 0 (f a t) (f (ρa) t) (f (ivs a) t)`。
  拆分：`a ∉ {u,ρu,ivs u}` 且 `y ≠ u` 时三元组逐字不变，直接由 `_hcf` 的凸性；
  `a ∉ 例外` 且 `y = u` 时需"动点留在固定楔内"（`wedgeGe` 见
  PackingAuto2:271，仅两条 `azim` 非严格不等式，`t=0` 可取等号 ⇒ 纯连续性不够，
  需 HOL 的 `IN_CONV0_IMP_AFF_EQ1`/`AFF_GT_SUBSET_AFF_GE`/`DIJ_AFF_GE_PARTITION`
  型方向论证）；`a ∈ 例外` 时楔三点含动点，需 HOL 3990-4300 的
  "动楔 + 动点" 联合分派。
- **G4（小）有限窗口合并**：HOL `Deformation.MINIMIZE_OVER_MEMBERS` 未移植；
  可用 `V.Finite`/`FF.Finite` + `Finset.inf'`（LA37 已有 `Set.Finite.exists_min`
  先例）自建，或先对 `V × V` 的有限对集取 `iInf`。

### 4.3 `MHAEYJN_p37`

除 4.1/4.2（必须 `MHAEYJN_CONVEX_LOCAL_FAN_p37` 先闭；规则禁止消费仍 sorry 件）
之外只剩 ε 取 min 的 ~15 行装配：
`ε = min ε_convex ε_lunar`，凸分量来自 `MHAEYJN_CONVEX_LOCAL_FAN_p37`，
Lunar 分量来自 `SUB_LUNAR_DEFORM_LEMMA_p37`（已闭）；
两件的 `V'/E'/FF'` 形状逐字相同（`(fun z => f z t)` vs `(fun v => f v t)`，defeq）。
另注意：从 `Deformation` 取 `SUB_LUNAR` 所需 `a<0,b>0` 也卡在同一 4.1 编码缺口
（`V.Finite` 可由 `LOCAL_FAN_FINITE_V`，`x⊆V` 可由 `FAN` 的 `⋃₀E ⊆ V` 取得）。

## 5. kit 删除面逐行核对

`git apply -p1` diff 共 2 个 hunk，删除行仅 3 行：

| 删除行 | 判定 |
|---|---|
| `` -  sorry ``（base 1775，`SUB_LUNAR_DEFORM_LEMMA_p37` 的体） | 允许（被闭件的 sorry 行） |
| `` -`Lunar` conclusion survives the pinned deformation.  GIANT (sorry): `` | 允许（过时注释，改为 `PROVED (la37-b11-w1)` + 证明构成） |
| `` -needs the `Local_lemmas.HKIRPEP` + azim/cross iteration kit below. -/ `` | 允许（同上） |

其余为纯增（+495 行）。无语义删除、无 sorry 搬移、无其他件改动。
被闭件 statement 逐字未动（hunk 2 只触碰 `:= by` 的体）。

## 6. 预算自报

- 调用：~62 / 120；墙钟：~1h50m / 3h。
- 编译：`nice -n 19 lake env lean Work.lean` RC=0（~9 s，全文件），2 条
  `declaration uses 'sorry'`（仅余下两件），无 error。
- 禁项遵守：未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；并发 ≤1
  （逐次前台编译，nice 19）；未写主仓（`git status` 仅他车道提交，见 Evidence）。

## 7. 风险

1. **4.1 是裁量点**：在 `Deformation` 收紧前，余下两件不可能净证；若主控选择
   加 `a<0,b>0` 假设（方案 b），需同步 `MHAEYJN_prop_p37` 的 `_p34/_p28` 孪生，
   否则 twin 对表失配。
2. **G2 的 `DIJ_AFF_GE_PARTITION` 依赖仍 sorry**：若照 HOL 路线，需先补此件
   （它本身是 "giant"，LA6 44 own-sorry 之一），否则 G2 只能另辟证明。
3. 本波 kit 与 B9 接口并存但未消费 B9 条件件（`w5cB4_SUB_LUNAR_DF_cond`
   的 `hdv/hdw` 槽 B7 已裁定不可满足；`w5cB9_SUB_LUNAR_DF_cond` 在文件末尾，
   本件直接在 SUB_LUNAR 处调用同一行 `w5cB3_lunar_window`，语义等价）。
4. 主仓 HEAD 飞行：kit base = `20433651`；收工 `git apply --check -p1` 在
   `fb2f1ae1` 通过（LocalAuto37.lean 无人动，diff 只有一个 hunk 区）。
