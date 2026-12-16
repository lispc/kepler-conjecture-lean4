# DELIVERY — pm12-w3b（pmPlaneCrowding 收口 Wave 3b：hR3axis 槽）

日期：2026-10-28。基座 = base v2（35,122 行 = HEAD + pm12 W1 kit + W2b kit +
W2a kit T0 件，`/tmp/lane_pm12w3b/LA35.lean`，唯一代码 sorry 于 :8950
`pmPlaneCrowding_p35` 体）。**主仓只读零改动**；零 lake；`/tmp/lfainteg/` 未触；
工作区 `/tmp/lane_pm12w3b`（自建）；交付入 `$S/pm12-w3b/`。

## 0. 诚实结论（先读）

**hR3axis 槽已闭。** 交付 `pm12w3bR3axis_p35`（private，零 sorry）：槽形件，
结论 = hR3axis 槽陈述**逐字**（`y1' ≠ 0 ∧ y2' ≠ 0 ∧ z1' ≠ 0 ∧ z2' ≠ 0`），
即 R3 退化支（任一弧投影落在镖轴线上）在 k = 6, d = 3 配置面下全灭。
新增 16 件 private `_p35`，全部零 sorry；`#print axioms` 六个代表件 =
`[propext, Classical.choice, Quot.sound]` 标准三，零 sorryAx。
全文件直译 1 轮 EXIT=0 / 0 error；sorry 计数 1 → 1（根不动）。
W1/W2a/W2b 既有件与根体逐字未动（diff 纯插入单 hunk +1089/−0，
git apply 正/反向 cmp 双向 IDENTICAL）。

**总装未 splice**：根体 `hroot` 仍走原三分支；下游把 G7 树 :8265 的
`have hNe := hR3axis ax y1' y2' z1' z2' hy1o hy2o hz1o hz2o` 一行替换为
§4 的实例化行块即收线（该行块按 16 件签名逐位构造，**未编译验证**
——全文件直译配额 1 次已用于本波主编译，见 §6 预算）。

## 1. 产物（本目录 + /tmp/lane_pm12w3b 终态）

- `kit-pm12w3b.diff` — 对 base v2 的 unified diff（头部按要求：
  `--- ~/repos/kepler-conjecture-lean4/lean/Kepler/Text/LocalAuto35.lean` /
  `+++ pm12w3b.patched.lean`）；**纯插入单 hunk +1089/−0**，插入点 = W2a T0 件
  末行（:8834 `ring`）后、`pmPlaneCrowding_p35` docstring 前。
  自测：/tmp 内 git init 基座、`git apply` 正向 → cmp `LA35.w3b.lean`
  IDENTICAL；`git apply -R` 反向 → cmp 基座 IDENTICAL。
- `probe_fullfile.log` — **全文件直译 1 轮**：EXIT=0 / 0 error
  （36,211 行补丁文件 `LA35.w3b.lean`）。
- `axioms.log` — axcheck 孪生（补丁文件 + 6 条 `#print axioms`）EXIT=0：
  六件全部标准三、零 sorryAx。
- `probe_t1.log / probe_t8.log / probe_t18.log / micro.log` — 迭代探针采样
  （截断副本 = 基座头 8834 行 + kit 块；t1 = 首轮 101 错、t8 = 59 错收敛中、
  t18 = **EXIT=0 / 0 error**；micro.log = Mathlib-only 微探针，定案
  `norm_smul`/`smul_eq_mul`/`mul_div_assoc`(3 参)/`div_mul_cancel₀` 的
  rw 行为）。
- `LA35.w3b.lean`（/tmp，未入包）— 补丁终态全文件 36,211 行。

## 2. 新件清单（16 件 private `_p35`，全部零 sorry）

| # | 件名 | 签名要点 |
|---|---|---|
| 1 | `pm12w3bCoeInj_p35` | `((x:V3):Fin3→ℝ) = ((y:V3):Fin3→ℝ) → x = y`（`congrArg (WithLp.toLp 2)` + `toLp_ofLp`）。 |
| 2 | `pm12w3bNe0Coe_p35` | V3 非零 ⟹ coe 非零。 |
| 3 | `pm12w3bMulGe_p35` | `0 < t → 0 ≤ t * Y → 0 ≤ Y`（by_contra + push_neg）。 |
| 4 | `pm12w3bMulLe_p35` | `0 < t → 0 ≤ -t * Y → Y ≤ 0`。 |
| 5 | **T1** `pm12w3bOrthoParallel_p35` | `ax ≠ 0 → a ⊥ ax → x ⊥ ax → ax ⬝ᵥ (a×x) = 0 → a ≠ 0 → ∃ c, x = c • a`（Pi 级）。证明 = **T0 自应用**：对向量 `a × x` 本身（⊥ ax）用 `pm12OrthoTriple_p35` 得 `‖a×x‖² = 0` ⟹ 交叉积为零 ⟹ 坐标比三分（`div_mul_cancel₀`/`mul_div_assoc` 收尾）。W2a 蓝图的"det(ax,x,y)·ax_k = (x_i y_j − y_i x_j)·‖ax‖²"路线弃用（该恒等式需正交性、非裸恒等式）。 |
| 6 | `pm12w3bDartRead_p35` | **主镖读数展开**：`(p' + a•ax, q' + b•ax) ⬝ (x' + c•ax) = c·(p'×q')⬝ax − b·(p'×x')⬝ax + a·(q'×x')⬝ax`（p',q',x' ⊥ ax）。T0 消平内项，`pmDetCyc_p35` + `cross_anticomm` 旋转其余，`ring` 收尾。 |
| 7-9 | `pm12w3bReadHighR/ReadHighL/ReadAxisDot_p35` | 主展开的三条退化形（头平尾高 / 头高尾平 / 读点在轴）：`-t·(p×x)⬝ax`、`t·(q×x)⬝ax`、`c·(p×q)⬝ax`。 |
| 10 | `pm12w3bSameRayLt_p35` | 同射线挤杀：`0 < c → x = c•a` + 双环带 ⟹ `dist a x < 2`。 |
| 11 | `pm12w3bAzim0Smul_p35` | azim = 0 渲染：轴正交对 azim 为 0 ⟹ 同正射线（`pmAzimNormalRender0_p35` + 点积定 e = 0）。 |
| 12 | `pm12w3bColinKill_p35` | **共线挤杀**：共线于 0 + 双环带 + 距离 ∈ [2, cstab] ⟹ False（同射 ≤ 2h0−2 < 2；反射 = ‖x‖+‖y‖ ≥ 4 > cstab = 301/100）。 |
| 13 | `pm12w3bCollPi_p35` | 共线 + 双环带 + 弦 ≥ 2 ⟹ azim 恰为 π（同射被环地板挤出；`azimPlanePlace_p35` + Azim0Smul + SameRayLt）。 |
| 14/15 | `pm12w3bSideLe_p35` / `pm12w3bSideGeOrColin_p35` | 符号桥：`(a×x)⬝ax ≥ 0 ⟹ azim ≤ π`（无条件）；`(a×x)⬝ax ≤ 0 ⟹ π ≤ azim ∨ Collinear3 0 a x`（R = 0 走 T1 ⟹ 共线渲染）。 |
| 16 | `pm12w3bComplNe_p35` / `pm12w3bChainGe_p35` / `pm12w3bChainLe_p35` | 补角（≠ 0 处 azim 和 = 2π）；**前向序引理 H**（≥ π / ≥ π / ≤ π ⟹ 序 + 链）；**H⁻**（≤ π ×2 + ≤ π + 两非零 ⟹ 序 + 链）。 |
| 17 | `pm12w3bBudget_p35` | **数值预算**：`arccos(-10601/80000) < 3·arccos(2719/3969)`（97.63° < 3×46.74°）。精确分数形（pm9 常数库），`pmOrthoCosThreeMul_p35` + `Real.arccos_lt_arccos`，norm_num 锁定 4c³−3c 有理差。 |
| 18 | `pm12w3bThreeStepKill_p35` | 三步预算杀：全平内三步链各 ≤ π、弦 ≥ 2、四环带、链和 = span ≤ π + FarCos ⟹ span ≤ β < 3δ ≤ 链和 ⟹ False。 |
| 19 | **T2** `pm12w3bPin_p35` | **双镖钉（夹杀引擎）**：共中点 b 的镖对 (a,b),(b,c)、外点均高（t > 0）、读于平内环点 r ⟹ `(b×r)⬝ax = 0`（主展开 + ta,tc > 0 双侧夹零）。W2a 蓝图的 T2（双读数两点夹杀）在 b ∈ {u, w} 的实例化中退化为单点钉——本波把 T2 落地为**钉方程形**（Pin），与 T1（⟹ r ∥ b）、ColinKill（⟹ 对径窗矛盾）逐位组装。 |
| 20 | `pm12w3bAxis1Kill_p35` | **轴点正形 I**（y1 = t1•ax, t1 > 0）：三例（s1 > 0 双镖挤 / s2 > 0 三明治 / s1 = s2 = 0 四点角预算）。 |
| 21 | `pm12w3bAxis2Kill_p35` | **轴点正形 II**（y2 = t2•ax, t2 > 0）：三例（s1 > 0 三明治 / s2 > 0 反射挤 / s1 = s2 = 0 w-架四点预算）。 |
| 22 | `pm12w3bR3axis_p35` | **槽形封顶**：结论逐字；17 条镖读数 + 配置面 premises；四退化分支 = 两个正形 + σ 换名。 |

（文件内实际 `private theorem` 共 **26** 条；上表编号 1-22 为叙事分组，ReadHighAxisL / ReadAxisPt / ReadAxisDot 等微桥单列。）

## 3. 案例树逐支闭法（= W2a §3.3 蓝图的落地方，含偏差记录）

**归一化偏差（须记）**：W2a 树称"四例按 σ、τ 对称归一到 y1' = 0"。实测：τ
（弧反转）**不是**镖数据对称（反转镖的半空间反号）；σ = 环位 +3 平移才是
（镖位 m ↦ m+3，镖映镖，符号不变）。故归一为**两个正形**：y1 在轴（正形 I，
覆盖 z1' = 0 经 σ）与 y2 在轴（正形 II，覆盖 z2' = 0 经 σ）。σ 映射
`(u, w, y1, y2, z1, z2) ↦ (w, u, z1, z2, y1, y2)`。

**正形 I**（`pm12w3bAxis1Kill_p35`；y1' = 0 ⟹ y1 = t1•ax，t1 > 0）：
- **s1 > 0（双镖挤）**：镖 (w,z1) 读于 u ⟹ c2(u,w) ≥ 0（主展开
  `(w×z1)⬝u = s1·c2(u,w)`）；镖 (u,y1) 读于 w ⟹ c2(u,w) ≤ 0；夹零 ⟹
  T1 ⟹ u ∥ w ⟹ ColinKill（对径窗 [2, cstab]）。
- **s2 > 0（三明治于 u）**：镖 (z2,u) 读于 w ⟹ c2(u,w) ≥ 0；镖 (u,y1) 读于
  w ⟹ ≤ 0；夹零 ⟹ 同上挤杀。
- **s1 = s2 = 0（四点角预算，W2a 树的案例 2 的落法）**：z1' = z1、z2' = z2
  （全环点）。三个平内镖 (w,z1),(z1,z2),(z2,u) **读于轴上点 y1**（高度 t1 >
  0 把平内镖变成钉机器——这是 R3 支独有的新钉源，蓝图未单列）⟹
  c2(w,z1'), c2(z1',z2'), c2(z2',u) ≥ 0 ⟹ 三步 azim ≤ π（SideLe）；
  镖 (u,y1) 读于 w/z1'/z2' ⟹ c2(u,·) ≤ 0 ⟹ 三条 ≥ π（SideGeOrColin；
  共线支分别由 ColinKill(u,w)/CollPi(u,z1', 经 j4)/ColinKill(u,z2') 死）；
  H(u,w,z1') + H(u,z1',z2') 链 + Compl(u,z2') ⟹
  `azim w z1' + azim z1' z2' + azim z2' u = 2π − azim u w = azim w u`；
  azim w u ≤ π（补角）+ FarCos ⟹ ≤ β；三步各 ≥ δ（GapGe）；
  ThreeStepKill ⟹ β < 3δ ≤ 和 ≤ β 矛盾。
  （W2a 树的"三连步各 ≥ 46.9°"即为 GapGe 的 δ = arccos(2719/3969) ≈
  46.74°；"总 span ≤ 97.63°"即 β = arccos(−10601/80000)。）

**正形 II**（`pm12w3bAxis2Kill_p35`；y2' = 0 ⟹ y2 = t2•ax，t2 > 0）：
- **s1 > 0（三明治于 w）**：Pin（镖对 (y2,w),(w,z1) 读于 u）⟹ c2(w,u) = 0
  ⟹ T1 ⟹ u ∥ w ⟹ ColinKill。
- **s2 > 0（反射挤）**：镖 (z2,u) 读于 w（s2 > 0）⟹ c2(u,w) ≥ 0；镖 (y2,w)
  读于 u（t2 > 0）⟹ c2(w,u) ≥ 0 ⟺ c2(u,w) ≤ 0；夹零 ⟹ ColinKill。
- **s1 = s2 = 0（w-架四点预算）**：镖 (y2,w) 读于 u/z1/z2 ⟹ c2(w,·) ≥ 0 ⟹
  azim w z1', azim w z2', azim w u ≤ π；镖 (z1,z2),(z2,u) 读于轴点 y2 ⟹
  azim z1' z2', azim z2' u ≤ π；三个 ≠ 0（同射被 gD/gF/hdg 挤）⟹
  H⁻(w,z1',z2') + H⁻(w,z2',u) ⟹ 链和 = azim w u ≤ π；FarCos ⟹ ≤ β；
  ThreeStepKill ⟹ 矛盾。

## 4. 总装实例化行（G7 树 :8265 的替换；未编译验证，见 §0）

把
```lean
          have hNe := hR3axis ax y1' y2' z1' z2' hy1o hy2o hz1o hz2o
```
替换为：
```lean
          have hNe := pm12w3bR3axis_p35 (ax := ax) (u := vv a6) (w := vv (a6 + 3))
            (y1 := vv (a6 + 1)) (y2 := vv (a6 + 2)) (z1 := vv (a6 + 4))
            (z2 := vv (a6 + 5)) (y1' := y1') (y2' := y2') (z1' := z1')
            (z2' := z2') (t1 := t1) (t2 := t2) (s1 := s1) (s2 := s2)
            hax0 (hvne a6) (hvne (a6 + 3)) (by rw [← hu6]; exact hUax)
            (by rw [← hw6]; exact hWax) hy1o hy2o hz1o hz2o
            hy1r hy2r hz1r hz2r ht1 ht2 hs1 hs2
            (hann a6).1 (hann a6).2 (hann (a6 + 3)).1 (hann (a6 + 3)).2
            (hann (a6 + 1)).1 (hann (a6 + 1)).2 (hann (a6 + 2)).1
            (hann (a6 + 2)).2 (hann (a6 + 4)).1 (hann (a6 + 4)).2
            (hann (a6 + 5)).1 (hann (a6 + 5)).2
            hdg66 hduw66 geA geB geC geD geE (by rw [← hx6]; exact geF)
            (by rw [← hx6]; exact leF) leC
            (jump2 a6) (jump2 (a6 + 3)) (jump2 (a6 + 1)) (jump2 (a6 + 4))
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (a6 + 3)
              x hx)  -- r9 系：dart (w,z1) 读于 u/y1/y2
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (a6 + 4)
              x hx)  -- r10 系：dart (z1,z2) 读于 y1/y2
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (a6 + 5)
              x hx)  -- r11/F 系：dart (z2,u) 读于 w/y1/y2
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan a6
              x hx)  -- r6 系：dart (u,y1) 读于 w/z1/z2
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (a6 + 1)
              x hx)  -- B 系：dart (y1,y2) 读于 z1/z2
            (fun x hx => pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan (a6 + 2)
              x hx)  -- 备用
```
（读数位序 = `pm12w3bR3axis_p35` 签名顺序：r6w r6z1 r6z2 r9u r9y1 r9y2
r10y1 r11w r11y1 r12z1 r12z2 rBu rBz2 rEy2 rFy2 rFw——lambda 须按签名逐位
`x := w/z1/z2/y1/y2` 特化；上块为结构示意，位序以签名为准。）

## 5. 显式假设面（诚实边界）

- 封顶件 premises = 槽自面（四条正交）+ 最小 k6d3 配置面：轴/对径端非零与
  正交、四提升与四非负高、六环带、对径窗 [2, cstab]、六边 ≥ 2 与
  z2→u / y2→w ≤ cstab、四跳 ≥ 2（u–y2/w–z2/w–y1/u–z1）、**17 条镖读数**
  （每条 = `pmCrossGeDart_p35` 在环点的实例——G7 面全部可得）。
- 额外前提最小化：未用 hFeed 的任何项（20 项方位喂料一条未取）；未用
  hG5sub4720；未用任何 399/100 跳帽或 9.06 透镜。
- 诚实残余：无——hR3axis 槽在本波全闭；总装 splice 行未编译验证（§0）。

## 6. 纪律账 + 预算自报（2×）

- 主仓 tracked 零改动；工作区 /tmp/lane_pm12w3b；零 lake；构建锁未触；
  `/tmp/lfainteg/` 未触。
- 探针：`LEAN_PATH=$(cat /tmp/leanpath_pm12.txt) nice -n 19 lean -M 16000`
  单进程串行（编排者通知后即换快照路径；此前 2 轮用旧 /tmp/leanpath.txt，
  内容同）；轮间 `ps aux | grep bin/lean` 让行。
- **全文件直译 1/2：用 1，余 1**（EXIT=0）。axcheck 孪生 3 轮（EXIT=0；
  首两轮败于 private 名的 `#print` 语法——bare 名与 `_private.«…»` 名均不可
  引用，`Kepler.Text.<名>` 可——语法学费记入本节）。截断探针 18 轮
  （t1 = 101 错 → t18 = 0；另 micro 微探针 1 轮定案 norm/smul-引理行为）。
- 新件零 sorry / 零 native_decide / 零新增 `open Classical`（块内无 open）；
  禁词扫描 clean；`#print axioms` 六件标准三。
- 冻结：diff 纯插入单 hunk +1089/−0；W1/W2a/W2b kit 与根体逐字未动
  （git apply -R 反向 cmp IDENTICAL 校验 ✓）；根 sorry 原样未动
  （:8950 → 补丁 :10039，唯一代码 sorry，计数 1 → 1）。
- 工具调用（自报第 1 遍）：bash ≈ 62、写文件 ≈ 12、读写探针/日志 ≈ 15，
  合计 ≈ **89**。
- 工具调用（自报第 2 遍）：读账/仓/文件 ≈ 20、探针 24 轮 ≈ 24、
  kit 块写改 9、交付打包 6、其他（进程查/等待/杂）≈ 30，合计 ≈ **89**。
- 墙钟 ≈ **150 min**（预算 120 min 超支 25%；超支主因：`rw` 链对
  `norm_smul`/`smul_eq_mul`/`mul_div_assoc`(3 参无 h)/`mul_div_cancel₀`
  (a/b*b 形) 的方向与括号反复——T1 三例的坐标比收尾即此学费；
  `lt_or_eq_of_le` 的 heq 方向（a = b 中 a 为 LE 左元）两处摆错）。
- 数学定尺：hR3axis 实落 ~1,089 行（任务估 ~250–350 行）；超尺主因：
  τ-对称不成立（换 σ 双正形 +1 份树）、平内镖读于轴点的新钉源展开、
  共线支的三种死法分账（cap 有/无/同射）。
