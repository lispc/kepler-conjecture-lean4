# lkgrqui-planemiss8-w3 DELIVERY（LA35 (A) 缠绕提升 · pmPlaneCrowding_p35 残根 R）

日期：2026-10-29。车道：lkgrqui-planemiss8-w3。结论：**未闭**（M0 维持，
sorry 账 5→5），但残根 R 的**全部非缠绕支已武器化**：新增 12 件全闭件
（探针 5 轮 + 全文件直译第 1 轮 exit 0 + axcheck 实测**标准三**），其中两件
半空间全局化器已接入 `pmPlaneCrowding_p35` 体（Case A/B 三处叶全部接线，
陈述冻结逐字）。残余根收窄为**纯平面缠绕序 + 环向度量挤压**，并给出可施工
的正规轴方位链路线（见 §4，本车道的关键方法论产出）。按硬上限自报：工具
调用 ~36 / 墙钟 ~55 分钟。

## 1. 已交付（本目录 + /tmp/pm8w3/ + 终态存档 /tmp/LA35_row7v5_pm8.lean）
- `/tmp/LA35_row7v5_pm8.lean`：终态全文件（10,357 行；sorry 位 5 个 =
  4511 pmPlaneCrowding 本体唯一残根 + 6810/8655/8670/8684 无关根不动）。
  **全文件直译第 1 轮 exit 0（lean v4.32.2，零错）**。
- `kit-planemiss8-incremental.diff`（450 行；双前缀规范
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）：
  **apply-check PASS + roundtrip cmp IDENTICAL + reverse-check PASS**（实测）。
  插入点：`pmBRootReduce_p35` 之后、`pmPlaneCrowding_p35` 之前；另动本体
  证体（两处分支接线 + 残根注释）与 docstring pm8-status 段。
- `axcheck-pm8.out`：`#print axioms` 实测——12 件新件
  （pmCrossDotSelfL/R_p35、pmDotCrossSwap_p35、pmCrossSuccNeg_p35、
  pmCrossPredNeg_p35、pmTiltUpperHalf_p35、pmFlatAUpperHalf_p35、
  pmQuadSucc_p35、pmQuadPred_p35、pmCapQuadSucc_p35、pmCapQuadPred_p35、
  pmFlatSuccPi_p35）全部 **[propext, choice, Quot.sound] = 标准三**；
  `pmPlaneCrowding_p35` / `TECOXBMv2_p35` 仍含 sorryAx（根未闭）。

## 2. 新件清单（12 件，全部 private `_p35`、零 sorry、无 open Classical / native_decide）
代数核（4）：
1. `pmCrossDotSelfL_p35`：`(p×q)⬝ᵥp = 0`（slot-1 消零）。
2. `pmCrossDotSelfR_p35`：`(p×q)⬝ᵥq = 0`（slot-2 消零）。
3. `pmDotCrossSwap_p35`：`(p×q)⬝ᵥr = −((p×r)⬝ᵥq)`（三重积槽交换）。
4. `pmCrossSuccNeg_p35` + `pmCrossPredNeg_p35`（同一组算术）：面内渲染向量
   的叉积分解——`e = ce•a + de•b ⟹ cross(b,e) = −ce•cross(a,b)`、
   `x = γ•a + β•b ⟹ cross(x,a) = −β•cross(a,b)`。
全局化器（2，已接线）：
5. `pmTiltUpperHalf_p35`：**R-tilt/R-flat(b) 半空间全局化**——幸存者数据
   （`e = vv(j+2)` 面内 `ce < 0`）⟹ 全环顶点落在 dart-j 面的闭 `(a×b)`-侧
   （dart-(j+1) 半空间 + 负系数缩放）。
6. `pmFlatAUpperHalf_p35`：**R-flat(a) 半空间全局化**——`d = vv(j+k−1)` 面内
   负 b-侧 ⟹ 同上（dart-(j+k−1) 半空间 + `wedgeVvAddK` 折返）。
象限检测器（4）：
7/8. `pmQuadSucc_p35` / `pmQuadPred_p35`：面内 `x = α•a + β•b` 带严格在上的
   后继/前驱（`(a×b)·x′ > 0`）⟹ 强制象限 `α ≤ 0 ∧ β ≥ 0` / `0 ≤ α ∧ β ≤ 0`
   （pm7 DELIVERY 的 `det(x,x⁺,·)` 符号代数落地）。
9/10. `pmCapQuadSucc_p35` / `pmCapQuadPred_p35`：环级封装——全环全局化数据 +
   后继/前驱离面 ⟹ 象限结论（离面 ⟹ `azim ∈ (0,π)` ⟹
   `cross_dot_fully_surrounded_fan` 给严格 `> 0`）。
整平器（1）：
11. `pmFlatSuccPi_p35`：幸存者 `ce < 0` ⟹ `azim 0 b e a = π` ⟹
    dart-(j+1) 扇张恰为 π（`a = (−de/ce)•b + ce⁻¹•e`，`ce⁻¹ < 0`）——
    R-tilt 叶自动落入 R-flat 型数据。
接线（体，非新件）：
12. 本体 Case A 幸存枝 / Case B 面内枝 / Case B 离面枝三处均以
    `pmTiltUpperHalf_p35` / `pmFlatAUpperHalf_p35` 产出全环闭半空间数据
    （局部 `hup`，编译实测）；`pmBRootReduce_p35` 的 B2 对极楔叶的幸存者
    提取（`⟨hanti, -⟩` 分解）落地。

## 3. sorry 账与卡点
- sorry 账：5 → 5（本体唯一残根语义不变：缠绕序根；但其「叶数据」已全部
  升级为全环闭半空间 + 象限/整平数据，见 §4）。
- 卡点精确陈述：**平面缠绕序的极角账无法用现有栈内 azim 工具直接读出**——
  面内点对 dart-轴（`azim 0 (vv j) (vv(j+1)) x`）只取 {0, π}（半平面指示子，
  pmAzimPlanePos/Neg_p35），对缠绕完全退化。挤压杀（`pmDiag2Squeeze_p35`）
  需要 u,w,x₁ 三点共 0-面 + 弦 ∈ [2, 2h0]（k=6 计数 conjunct 直给、k∈{4,5}
  靠 ncard ≤ 2/1 联立），且 k=6 对径对（cyclic 距离 3）无公共邻点、必须走
  角账（3 步弧 ≥ 3×46.74° = 140.2° > 97.63° = 对径弦角上界，矛盾）——两条路
  都压在缠绕机制上。

## 4. 下一车道施工图（本车道关键产出：正规轴方位链）
**正规轴极角转译**：令 `n := crossProduct a b`（a = vv j, b = vv(j+1)），
面内点 y 的极角 = `azim 0 n a y` ∈ [0, 2π)——这是标准方位角（轴 ⊥ P、参考
半平面含 a），且 `azimAddTriple_p35`（FAN-free）与 `azim_compl` 直接适用：
- 链式加法：`azim 0 n a (vv m₂) = azim 0 n a (vv m₁) + azim 0 n (vv m₁) (vv m₂)`
  （在 `azim 0 n a (vv m₁) ≤ azim 0 n a (vv m₂)` 分支内）；
- 整周闭合：沿环一周 Σ步角 = 2π（`azim_compl`：`azim 0 n a y + azim 0 n y a = 2π`）；
- 步角账：相邻弦 ∈ [2, cstab] + annulus ⟹ 每步 ∈ [46.74°, 97.63°]
  （`pmCosLe46_p35` / `pmFarCos_p35`，点积桥到 azim 需 Real.cos 单调桥）；
- 对角账：`dist u w ≤ cstab`（hdist）⟹ 极角差 ≤ 97.63°；
- 杀法 A（角账，k=6 对径对专用）：两弧各 3 步 ⟹ min 弧 ≥ 140.2° > 97.63° 矛盾；
- 杀法 B（挤压，公共邻点在且两 edge good）：`pmDiag2Squeeze_p35` 喂入即赢；
- 杀法 C（象限收口，本车道新件）：cap 非空时 cap 两端的面内邻点落入象限，
  联合 book-j（θ_j < π ⟹ 面内 β ≥ 0）与 a-射线 `pmNotSameRay_p35` 收口。
定尺估计：正规轴转译 + 缠绕账 ≈ 250–350 行；k ∈ {4,5,6} 联立 ≈ 150–250 行；
挤压喂入 ≈ 100 行。合计 ≈ 500–700 行，一车道（110 调用）可闭合。

## 5. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）。
- 无任何 `lake` 子命令；未触 `lean/.lake/` 与构建锁 `/tmp/kepler_build_lock.dir`。
- 探针走 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean` 单进程串行
  （probe1–probe9 共 9 轮）；全文件直译 **1 轮 exit 0（≤2 限额余 1）**；
  axcheck 1 轮。
- 草案零 sorry；`pmPlaneCrowding_p35` 陈述冻结逐字（stmt7/stmt8 cmp
  IDENTICAL 实测）；未 `open Classical`、未 native_decide。
