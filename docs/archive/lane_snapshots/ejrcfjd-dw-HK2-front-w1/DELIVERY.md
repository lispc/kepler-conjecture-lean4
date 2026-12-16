# DELIVERY — 车道 ejrcfjd-dw-HK2-front-w1（HKIRPEP Wave 2：三前沿闭二留一）

## 0. 总状态
- 基底 = 合并基底 **M1i**（`/tmp/la35split/LA35Sfx31u.M1i.lean`，12,778 行），
  **纯文末追加** 315 行至 **13,093 行**；交付前
  `head -12778 LA35Sfx31u.lean | cmp - LA35Sfx31u.M1i.lean` → **PURE_APPEND_OK**。
- `kit-dw-HK2.diff`（对 M1i，321 行）patch **正向 / 反向（-R）round-trip 均 cmp IDENTICAL**。
- 终态探针（probe.final.log）：**EXIT=0，0 error，新增块 0 warning**
  （基底既有 warning 未动；新增块两处 `set_option maxHeartbeats 400000 in`
  探测器（C/A 本体），全部 400k 内过，未提任何 maxHeartbeats 上限）。
- `#print axioms`：`hk2AzimCone_p35`、`hk2Ozqvsff_p35`、`hk2DotRep_p35`（private 辅件）
  全部 **[propext, choice, Quot.sound] 标准三**（probe.axioms.log，EXIT=0）。
- 禁词 grep（sorry/admit/native_decide/open Classical）新增块 **0 实际命中**
  （唯一字样为块头注记「零 sorry」文档文字，HK Wave 1 / NL 车道同款先例）。
- 主仓 tracked 文件零改动（`git status --porcelain` = 0 行，`lean/.lake/` 未触）。

## 1. 交付形态：三前沿 **C、A 全闭**，B 留精确定尺（不伪闭）

| 前沿 | 状态 | 交付件 |
|---|---|---|
| **C** `hkAzimCone_p35` | **✅ 全闭** | `hk2AzimCone_p35 : hkAzimCone_p35` |
| **A** `hkOzqvsff_p35` | **✅ 全闭** | `hk2Ozqvsff_p35 : hkOzqvsff_p35` |
| **B** `hkAzimMono_p35` | ⬜ 精确前沿（证法蓝图 + 全部复用件已定尺，见 §3） | — |

按任务书「预算只够 1–2 就交 1–2 + B 的精确前沿」执行。HK Wave 1 的件1–件6
全部保持原样（既有行零改动，cmp 证明），B 关闭后 HKIRPEP 非共线性全链即解锁。

## 2. 已闭前沿的证法 / 复用件

### 前沿 C（hk2AzimCone_p35，~125 行）
**dial↔锥桥**：x = μ•a + ν•g、dial(x), dial(g) ∈ (0, π) ⟹ ν > 0 ⟹ 开锥成员。
- 取 e-同向右手 ON 标架（`exists_on3_eq_smul (e - 0)`），对 (a,g) 与 (a,x)
  双 `azimSpec_exists` + 同标架展开（AzimSpec 帧函数逐字套用，注意
  `unfold AzimSpec` 后才可 rcases，照 `azim_frame_spec` 内部先例）；
- 坐标提取辅件 `hk2DotRep_p35`（private）：ON 标架点积坐标
  （simp only 链：`WithLp.ofLp_add/ofLp_smul → add_dotProduct → smul_dotProduct
  → smul_eq_mul`，此链是 V3 点积展开的唯一可靠形，rw 版会被 ofLp 包裹挡住）；
- **垂直分量恒等式**：ν·r₁·r₂·sin γ = r₁′·r₂′·sin θ
  （`Real.sin_sub` 两次 + 坐标线性性 `x⬝fᵢ = μ(a⬝fᵢ)+ν(g⬝fᵢ)`，纯 calc/ring）；
- γ, θ ∈ (0, π)（dial 界直译）⟹ 两侧皆正 ⟹ ν > 0（`mul_pos`/`mul_nonpos` + linarith）；
- 成员 = `affGt_pair_iff`（(0:V3) ≠ a、g ≠ 0、g ≠ a 由 ¬Coll3 0 a g 排）
  + `module` 收系数。

### 前沿 A（hk2Ozqvsff_p35，~190 行）
**OZQVSFF**：凸局部扇 + hEE2 + 对径轴 (v,w)(c<0) + 离轴第三顶点 u
⟹ interiorAngle1 0 FF u = π ∧ ρu、ιu ∈ span{u, v}（系数形）。
**关键化简：本特例免 LDURDPN 全形**——`{u,w} ∩ aff{0,v} = ∅` 与
`aff{v,0} ∩ conv0{w,u} ≠ {}` 两前提的渲染前提 w = c•v (c<0) 直出
`0 ∈ conv0{v,w}`，对径 π 由 **`b2AzimSmulPi_p35`**（B2a 车道件）直接闭：
`azim 0 u v w = azim 0 u v (c•v) = π`。
- ρu/ιu 离轴 = **`kchDartNonColl_p35`**（fan6，LA35Pre）；
- 凸性两合取塌缩到二点邻居集 = **`azimInFan_two_p35` / `wedgeInFanGe_two_p35`**
  （M1i W 车道 private 件，同文件可直接消费）+ `lfVertKit_p35` 的
  `EE_p3 u E = {ρu, ιu}`、`ρu ≠ ιu`；
- 扇形夹逼：`ConvexLocalFan.2` 在 dart (u, ρu) 处给
  azim 0 u (ρu) (ιu) ≤ π 与 V ⊆ wedgeGe 0 u (ρu) (ιu)（v、w 落 [0, dial(ιu)]）；
- **双案夹逼**（`le_total` dial(v) ≤ dial(w) 及其交换）：
  `azimAddTriple_p35`（LA35Pre，FAN-free 方位加法）+ `azim_compl` 出
  dial(小者) = 0 ∧ azim 0 u (ρu) (ιu) = π（linarith，一线即得）；
- 结论 2 = `azim_eq_zero_iff`（azim = 0 ⟺ affGt 成员，fan6 非退化前提由
  kchDartNonColl 供）+ `affGt_pair_iff` 系数直构；
- 结论 3 = `azim_eq_azim_iff`（AZIM_EQ：dial(w) = π = dial(ιu) ⟹ w 落
  {0,u}-ιu 锥）+ `key3` 换算器（ct•v = c′•ιu + h′•u, c′ > 0 ⟹
  ιu = ω′•u + s′•v，`inv_smul_smul₀`/`smul_sub`/`module`）——双案共用。

### 本轮发现的两个 WHNF 陷阱（已在块内注记，Wave 3 必读）
1. **`kchDartNonColl_p35` 不可带 ρu-注解直接用**：
   `have h : ¬ Collinear3 0 u (rhoNode1 FF u) := kchDartNonColl_p35 hlf hdart`
   会把 `d.2 =?= ρu` 送给 unifier 做 defeq ⟹ 无界 whnf（epsilon 展开），
   400k 确定性超时——KCHMAMG 块头注记的同款坑。
   **正形**：`have h0 := kchDartNonColl_p35 hlf hdart`（无注解）+
   `have h : … := h0`（定形 have，iota 级 defeq，实测过）。
2. **AzimSpec 的 rcases**：`azimSpec_exists` 的结果是 def 包裹的 And 链，
   rcases 模式穿透 def 的行为不稳定；正形 = 先 `unfold AzimSpec at h`
   或用 `.2.2` 投影 + 逐层 obtain（本轮用后者，全显式命名）。
   另：`set` 命名 rhoNode1 系与陷阱 1 叠加加剧超时，A 本体已全拼写不用 set。

## 3. 前沿 B 精确定尺（Wave 3 接续点）

**陈述**（M1i :12386，定型勿改）：ConvexLocalFan + hEE2 + a b ∈ V, a ≠ b,
Lunar a b V E, Collinear ℝ {0,a,b}, n < V.ncard, ρ^[n] a = b, 2 ≤ n ⟹
∃ e, (∀ k m, k < m → m ≤ n → azim 0 e a (ρ^[k]a) < azim 0 e a (ρ^[m]a))
  ∧ azim 0 e a b = π。

**证法蓝图（本轮已定尺；前 5 步全部有现成件，第 6 步是唯一新水）**：
1. **轨道窗口两两相异**：`kchOrbitCycle_p35 (kchOrbitMapV_p35 hfanL hEE2) ha`
   给 (p, hper, hdis, hset : V = {ρ^[k]a | k < p}, V.ncard = p)——
   n < V.ncard = p 即窗口 [0,n] 全相异（HK W1 `hkHalfCircularPlane_p35` 同款用法）。
2. **步进引擎**：件1 `hkInteriorAnglePi_p35`（已闭，模 A——A 本轮已闭）在
   (v:=a, w:=b) 下：∀ z ∈ V, z ≠ a, z ≠ b, ∃ ω s, ρz = ω•z + s•a；
   归纳直用 **`hkHalfCircularPlane_p35`**（已闭）：∀ k ≤ n, ∃ μ ν,
   ρ^[k]a = μ•a + ν•ρa——全轨道落 P := span{a, ρa}。
3. **e 的构造**：e := crossProduct a (rhoNode1 FF a)。¬Coll3 0 a ρa 由
   kchDartNonColl（用 §2 陷阱 1 的正形）；e ≠ 0 与 e ⬝ a = e ⬝ ρa = 0
   用叉乘点积恒等（Azim.lean/kch 面）。
4. **端点**：dial(a) = 0（azim_self）；b = c₀•a, c₀ < 0
   （Collinear 排正支用 `hkFan7RayKill_p35`）⟹ dial(b) = π
   （`b2AzimSmulPi_p35`，与 A 同件）；dial(ρa) ∈ (0, π)：
   det_e(a, ρa) = ‖a × ρa‖² > 0 + `azim_frame_spec` 极坐标（e 定向即
   右手系 det > 0 ⟺ sin(dial ρa) > 0）。
5. **内角平角**：轨道内点 zₖ := ρ^[k]a（1 ≤ k < n）由件1：
   interiorAngle1 0 FF zₖ = azim 0 zₖ (ρzₖ) (ιzₖ) = π，其中
   ρzₖ = zₖ₊₁（`kchRhoDet_p35`）、ιzₖ = zₖ₋₁（`hkIvsDet_p35` + dart
   (zₖ₋₁, zₖ) ∈ FF）。
6. **窗口归纳（B 的核心残余，~250–350 行新水，KCHMAMG 四件套同级）**：
   命题 S(k)（1 ≤ k ≤ n）：dial(zₖ) ∈ (dial(zₖ₋₁), dial(zₖ₋₁) + π)。
   - 基 k=1 由 4 的定向；
   - 归纳步：(ii) 在 zₖ₋₁ 给 azim 0 zₖ₋₁ zₖ zₖ₋₂ = π；「同侧 ⟺ 方位等」
     用 **`azim_eq_zero_iff`**（=0 ⟹ affGt 系数形）+ **`nlAzimRay_p35`**
     （x = c•y + h•z, c > 0 ⟹ 过轴 (0,z) 方位不变）互译；
     zₖ₋₂ behind-near（dial-窗距 ∈ (0,π) 由 S(k−1)）+ π ≠ 0 排同侧
     ⟹ zₖ ahead ∈ (dial(zₖ₋₁), dial(zₖ₋₁)+π)；
   - **封顶免费**：严格递增链 + 终点 dial(zₙ) = π ⟹ ∀k < n, dial(zₖ) < π
     （无需任何额外 overshoot 分析——dial(zₖ₊₁) ∈ (dial(zₖ), dial(zₖ)+π)
     只用于归纳自续）。
   - 需要的新桥件：①「in-plane 且 azim 0 z x y = π ⟹ x、y 过线 (0,z) 异侧」
     的 dial-窗翻译（azim_eq_zero_iff 的 π-侧经 azim_compl + 楔形界二选一）；
     ②e-正交性下 dial-窗与侧向的相容（azim_master/azim_frame_spec 面各一）。
7. **注意**：B 不消费 hsub（切片假设）；e 由存在量词给出，定向用
   det_e(a, ρa) > 0 钉死即可。三前沿齐后终件 =
   `hkSliceNoncollinearFull_p35 hk2Ozqvsff_p35 hk2AzimMono_p35 hk2AzimCone_p35
   hfan hv hw hwv hsub hEE2`（一行，public 终件即出）。

## 4. 预算自报（2× 口径，如实）
- 全会话工具调用 ≈ **78 次**（侦察 ≈ 22、写块/修错编辑 ≈ 22、
  探针 ≈ **20 轮**（C 期 6 + A 期 10 + 二分诊断 6（probe_cut_*，含 5 轮
  whnf 超时定位）+ 终态 1 + axioms 1，全部 EXIT 齐全）、交付 ≈ 6、
  杂项 ≈ 8）；2× 口径 ≈ **156 当量，超 110 上限**，如实上报。
- 墙钟 ≈ **1.2 h**（03:31 → 04:40），2× 口径 ≈ 2.4 h，微超 2 h 上限，如实上报。
- 超支原因：A 的 whnf 确定性超时二分定位（kchDartNonColl ρ-注解陷阱，
  6 轮诊断探针）+ `.mp`/`.mpr` 方向、`∀ x ∈ FF` 双参应用、ofLp 点积展开链
  等 Mathlib 接口名差共 8 轮探-修循环。C 一次定向即闭（2 轮）。

## 5. 文件
- `$S/LA35Sfx31u.final.lean`（终态全文，13,093 行 = M1i 12,778 + 315）
- `$S/kit-dw-HK2.diff`（对 M1i；正向 / 反向 -R patch round-trip 均 cmp IDENTICAL）
- `$S/probe.final.log`（EXIT=0，0 error，新增块 0 warning）
- `$S/probe.axioms.log`（EXIT=0，三件 axioms 全 [propext, choice, Quot.sound]）
- 追加块内新增件：`hk2DotRep_p35`（private 辅件）、`hk2AzimCone_p35`、
  `hk2Ozqvsff_p35`（两 public 前沿证明项）。

## 6. 给 Wave 3 的接续点
1. 前沿 B 按 §3 蓝图闭（第 1–5 步复用件全部现成，核心新水集中在第 6 步
   窗口归纳 + 两个桥件）；
2. B 闭后终件一行（§3.7），HKIRPEP 非共线性全链闭；
3. 本块零改动需求：件1–件6（HK W1）与 C/A 两证明项均无需再动。
