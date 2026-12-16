# lkgrqui-planemiss7-w3 DELIVERY（LA35 (A) 缠绕提升 · pmPlaneCrowding_p35）

日期：2026-10-28。车道：lkgrqui-planemiss7-w3。结论：**未闭**（M0 维持，
sorry 账 5→5），但 **(A) 残支大幅收窄**：`pmPlaneCrowding_p35` 本体 Case
`θ_j < π` 全闭（Fork-2 落地），Case `θ_j = π` 由新闭件 `pmBRootReduce_p35`
归约到单一**缠绕序残根**（精确定尺见 §3）；新增 6 件全闭并实测标准三。
按硬上限（工具调用 ~70 / 墙钟 ~1h35m，留余量收尾）交付。

## 1. 已交付（本目录 + /tmp/pm7w3/ + 终态存档）
- `/tmp/LA35_row7v5_pm7.lean`：终态全文件（10,006 行 / 5 sorry 位，
  位置 4143 = pmPlaneCrowding 本体唯一残根 + 6417/8262/8277/8291 四处
  原 XWNHLMD 等无关根不动）。**全文件直译 exit 0（lean v4.32.2，零错）**。
- `kit-planemiss7-kit.lean`：11 个新件（全部 private `_p35` 新名、零 sorry、
  无 open Classical / native_decide；插入点 = `pmFork2Kill_p35` 之后）：
  1. `pmModNeGen_p35`：`(x+c)%k = x%k (0<c<k) ⟹ False`。
  2. `pmVvModNe_p35`：不同余 ⟹ 不同顶点。
  3. `pmNegCollA_p35` / `pmNegBNe_p35`：反向 a-线非共线束。
  4. `pmAzimOffPlaneNe_p35`：**离平面方位翻译器**——`x ∉ span(a,b) ⟹
     azim 0 a b x ≠ 0 ∧ ≠ π`（≠π 半经 `azim_eq_azim_iff` 到 `affGt {0,a}{−b}`）。
  5. `pmConeRingKill_p35`：**独立锥杀**——环顶点落闭锥 `affGe {0}{vv j,
     vv(j+1)}` 且避开镖对/循环邻位 ⟹ False（fan7 锥不交，脱离 Fork-2 上下文）。
  6. `pmNegSideOfPi_p35`：azim = π ⟹ 平面内坐标 `(γ, β)` 且 `β < 0`
     （负 b-侧；`azim_eq_azim_iff` 到 `−b`）。
  7. `pmB2AntiWedge_p35`：平面内 `e`（azim = π，离 b-线）⟹ **对极楔**
     `ce < 0 ∧ de < 0` 且 `azim 0 b e a = π`（`hne` 自 dartSpanNeCyc@(j+1)）。
  8. `pmEOffPlaneAux_p35` / `pmEOffPlaneOfLtPi_p35`：**Case-A 叉**——
     `θ_j < π` ⟹ `e = vv(j+2)` 离平面（Fork-2 输入）**或**负 a-系数幸存者
     （缠绕序幸存数据）；其余方位全灭（π 撞扇顶、锥内撞 pmConeRingKill）。
  9. `pmBRootReduce_p35`：**θ = π 根归约器**——d 渲染负 b-侧 + B1 半平面
     蕴含（e 离平面 ⟹ α_u, α_w ≥ 0，经 dart-(j+1) 半空间 + sin 桥严格化）
     + B2 对极楔蕴含（e 在平面 ⟹ 幸存者或对极楔 + dart-(j+1) 扇平瘪
     `azim 0 (vv(j+1)) e (vv j) = π`）。
- `kit-planemiss7-incremental.diff`：规范化双前缀
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`（746 行）；
  **apply-check PASS + roundtrip cmp IDENTICAL + reverse-check PASS**（实测）。
- `axcheck-pm7.out`：`#print axioms` 实测——
  `pmAzimOffPlaneNe_p35 / pmConeRingKill_p35 / pmNegSideOfPi_p35 /
  pmB2AntiWedge_p35 / pmEOffPlaneOfLtPi_p35 / pmBRootReduce_p35` 全部
  **[propext, choice, Quot.sound] = 标准三**；
  `pmPlaneCrowding_p35` / `TECOXBMv2_p35` 仍含 sorryAx（根未闭，见 §3）。

## 2. 本体重组（陈述冻结逐字）
- `pmPlaneCrowding_p35` + `sectorTriPlaneMiss_p35` 两块**后移**至
  `pmFork2Kill_p35`/kit 之后（kit 依赖序），`sectorTriCore_p35` 及下游不变。
- 本体新证体：prelude（hk4/hk3/hk0/hper/hinj/hfan/hfan' + 扇顶 `θ_j ≤ π`）
  → `have hroot : False := by sorry`（**唯一残根**，语义见 §3）→
  `rcases lt_or_eq_of_le hθle`：
  - `θ_j < π`：`pmEOffPlaneOfLtPi_p35` 叉 → 离平面根 `exact
    pmFork2Kill_p35 … heP hθlt`（**闭**）；幸存根 → hroot。
  - `θ_j = π`：`pmBRootReduce_p35` 三重归约数据入上下文 → hroot。
- sorry 账：5 → 5（本体保留唯一 sorry，语义从「全支」收窄到「缠绕序根」）。

## 3. 残根精确卡点（下一车道输入）
残根 R（本体 hroot，两叶共享）——**缠绕序（winding order）+ 度量挤压**：
- **R-tilt**（`θ_j < π` 叶，`pmEOffPlaneOfLtPi_p35` 右枝）：`e = vv(j+2)`
  满足 `e = ce•vv j + de•vv(j+1)`、`ce < 0`（正 b-半平面、a-轴负侧）。
  （早期定尺的「对极 a-射线」幸存者实为更宽的**负 a-系数楔**——
  azim-0 的 `affGt {0,a}{b}` 渲染只给 b-系数严格正，a-系数自由。）
- **R-flat**（`θ_j = π` 叶，`pmBRootReduce_p35` 数据）：
  `d = vv(j+k−1)` 平面内负 b-侧（`β_d < 0`）+ 下列之一：
  (a) `e` 离平面 ⟹ `α_u, α_w ≥ 0`（正 b-半平面端点对）；
  (b) `e` 对极楔（`ce, de < 0`）∧ `azim 0 (vv(j+1)) e (vv j) = π`。
- **杀法（未施工，定尺 ≈ 250–400 行）**：P 内环点沿 in-P run 的方位单调
  （`azimAddTriple_p35` 链 + 每步角 > 0 的角账）⟹ 环绕 0 整周 ⟹ 与
  `b i (i+1) ≤ cstab`（3 < k 全部成立）+ 旁圈半径 ≥ 2 的**步角下界**
  （`pmCosLe46_p35`/`pmHeightSq_p35` 族：cos 步角 ≤ −10601/80000 ⟹ 步角
  ≥ 97.6°，4 步 > 360°）矛盾；等价挤压路线 = 公共 run-邻点 `pmDiag2Squeeze_p35`
  （k=6 计数 conjunct 直给边弦 ≤ 2h0；k=4/5 用 ncard≤2/1 联立）。
- **关键免费引理（本车道实测的结构事实）**：凡两端点均在 P 的镖 i，
  `span(vv i, vv(i+1)) = P`（P-镖平面坍缩），故本体在**任意 in-P run 镖**
  处都可重入（pm6 定尺的 F-B/F-D 分支按 run 重编号后统一为 R-flat/R-tilt）；
  pm5 的 C 角翻译表（§②）在 θ = π 全支生效。

## 4. 纪律账
- 主仓 tracked 零改动；工作树唯一 untracked = `lean/Kepler/A2QITNPEAGlue.lean`
  （git status 实测，未触碰）。交付物全部写 /tmp/pm7w3/ 与本目录。
- 无任何 `lake` 子命令；未触 `lean/.lake/` 与构建锁 `/tmp/kepler_build_lock.dir`。
- 探针走 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean` 单进程串行
  （probe1–probe10 + v7 + axcheck，共 12 轮）；全文件直译 2 轮（第 1 轮为
  块移动装配草稿发现序缺陷，第 2 轮 exit 0 —— **≤2 限额用满**）。
- 草案零 sorry；`pmPlaneCrowding_p35` 陈述冻结逐字（diff 仅动 doc 体/证体）。

## 5. 若闭时的模板（未触发，留档）
`#print axioms Kepler.Text.pmPlaneCrowding_p35` = 标准三 + `TECOXBMv2_p35`
升标准三 + 全文件 sorry 位 5→4 + M0 −1。当前实测：两者仍含 sorryAx。
