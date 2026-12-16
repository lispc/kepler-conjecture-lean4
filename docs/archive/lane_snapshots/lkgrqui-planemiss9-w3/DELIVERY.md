# lkgrqui-planemiss9-w3 DELIVERY（LA35 (A) 缠绕提升 · R 根最后一击）

日期：2026-10-30。车道：lkgrqui-planemiss9-w3。结论：**未闭**（M0 维持，
sorry 账 5→5，`pmPlaneCrowding_p35` 本体唯一 sorry 语义不变），但 R 根的
**正规轴极角引擎整建制落地**：新增 **14 件全闭件**（探针 ~14 轮 + 全文件
直译 exit 0 零错 + axcheck 实测 **全部标准三** [propext, choice, Quot.sound]），
并给出**精确卡点的数学发现**（步角下界是「面内对」命题——离面顶点允许
方位回退步，naive 角账不闭合；见 §3，这是本车道对下一车道最有价值的产出）。
按硬上限自报：工具调用 ~106 / 墙钟 ~2h50m（超时主因：V3/Pi 双形态 API
磨合 ~10 轮探针 + 一次陈旧装配误编译，见 §5）。

## 1. 已交付（本目录 + /tmp/pm9w3/ + 终态存档 /tmp/LA35_row7v5_pm9.lean）
- `/tmp/LA35_row7v5_pm9.lean`：终态全文件（10,856 行；sorry 位 5 个不变 =
  pmPlaneCrowding 本体 + 4 个无关根）。**全文件直译 exit 0（lean v4.32.2
  零错零 sorry 增量）**。
- `kit-planemiss9-incremental.diff`（485 行；双前缀规范
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`）：
  **apply-check PASS + roundtrip cmp IDENTICAL + reverse-check PASS**（实测）。
  插入点：`pmFlatSuccPi_p35` 之后、`pmPlaneCrowding_p35` docstring 之前；
  另动本体证体的 docstring/根注释（仅注释，陈述冻结逐字）。
- `axcheck-pm9.out`：`#print axioms` 实测——14 件新件全部
  **[propext, choice, Quot.sound] = 标准三**；
  `pmPlaneCrowding_p35` / `TECOXBMv2_p35` 仍含 sorryAx（根未闭）。

## 2. 新件清单（14 件，全部 private `_p35`、零 sorry、无 open Classical / native_decide）
正规轴设置（4）：
1. `pmCollSwap_p35`：共线性三点的末槽对称。
2. `pmCoeDot_p35` / `pmOfLpEqZero_p35`：V3 点积 = Pi 点积（ rfl ）；零等式
   经 coe 传输。
3. `pmNormalAxisCoe_p35`：**型差翻译件**——`WithLp.toLp 2 (crossProduct …)`
   读回 Pi 侧叉积（`WithLp.ofLp_toLp`）。
4. `pmNormalAxisNe_p35`：镖对张平面 ⟹ 正规轴 ≠ 0
   （`crossProduct_ne_zero_iff_linearIndependent` + Fintype 线性无关）。
正交-方位核（4）：
5. `pmAxisOrthoNC_p35`：非零轴正交向量绝不与轴共线（dot 渲染 + 共线⟹平行
   ⟹ dot 自身为零 ⟹ 矛盾）。
6. `pmAzimNormalRender0_p35`：`azim 0 ax a x = 0 ⟹ ∃ e c, 0 < c ∧
   x = e•ax + c•a`（`azim_eq_zero_iff_alt` + `affGt_pair_iff`）——方位零 =
   开参考射线。
7. `pmAzimOrthoCos_p35`：**余弦恒等式（本车道主件）**——轴正交非零
   `a, x`：`Real.cos (azim 0 ax a x) * (‖a‖ * ‖x‖) = a ⬝ᵥ x`。路线：
   `exists_on3_eq_smul`（轴对齐 ON 标架）+ `azim_frame_spec`（极坐标 zOf
   表示）+ `on3_expand` 双展开 + `Real.cos_sub` 封口（`set θ` 护住目标中的
   azim 项防误重写）。
8. `pmAzimNormalChain_p35`：FAN-free 加法链实例——`triAzimAdd_p35`
   （序前提版）对正规轴的直接实例化，**无型差**（引擎件目标 1 达成）。
侧向放置（2）：
9. `pmAzimOrthoSideGt_p35`：`(a×x)·ax > 0 ⟹ 0 < azim 0 ax a x < π`
   （方位零渲染消 0 + `azim_compl` 半翻转 + `pmCrossGeAll_p35` sin 桥 +
   `pmDetCyc_p35` 环转 + `pmDotNegL_p35`；含 ≠ π 严格化）。
10. `pmAzimOrthoSideLt_p35`：`(a×x)·ax < 0 ⟹ π < azim 0 ax a x < 2π`
    （≤ π 直接反证 + `not_le`）。
度量隙界（3）：
11. `pmAzimOrthoGap46_p35`：弦 ≥ 2 ⟹ `cos(azim 0 ax x y) ≤ 2719/3969`
    （= 步角 ≥ 46.74°，接 `pmCosLe46_p35`）。
12. `pmAzimOrthoFarCos_p35`：弦 ≤ cstab ⟹ `cos ≥ −10601/80000`
    （= 步角 ≤ 97.63°，接 `pmFarCos_p35`）。
13. `pmAzimOrthoGapGe_p35`：`[0, π]` 内的 arccos 角形式
    （`Real.arccos_le_arccos` + `Real.arccos_cos`）。
组合（1）：
14. （辅助）`hθdef`/set-技巧与 `pmDetCyc_p35` 环转封装入上列各件。

## 3. 卡点精确陈述（本车道关键数学发现）
**方位步角下界是「面内对」命题。** 两个面内（`n·x = 0`，`n := a×b`）环点
的方位隙有 `[46.74°, 97.63°]` 双界（cos 桥 = 3D 角桥）。但**离面顶点**
（`n·v = h > 0`，投影半径 `r = sqrt(‖v‖² − h²)` 可小至 ~0.5）与其面内邻居
可构成方位隙 ≈ 0 甚至回退，而弦仍 ∈ [2, 3.01]：数值实例
`v = (r 方向 0.52, h 1.93)`（3D 范数 2.0）+ 面内 `(2.52 方向, 0)`，
弦 = 2.78 ✓ 同投影方位 ✓。因此：
- **杀法 A（k=6 对径对 3 步弧 ≥ 140.2° > 97.63°）对含离面顶点的弧不闭合**；
- 杀法 B（d=2 挤压 `pmDiag2Squeeze_p35`）需 x₁ 面内渲染 + u,w 对 x₁-射线
  **异侧**；同侧 blocked 情形（数值上完全可满足度量端）需象限收口
  （`pmCapQuadSucc/Pred_p35`）+ **平面性传播**（blocked 面内三元组强制
  邻镖面 = P，逐镖传播使整环入 P）；
- **杀法 C（缠绕账 Σ 隙 = 2π）**仅在「弧内全顶点面内」后可用
  （面内隙 ≥ 46.74° × 步数 vs 直径角 ≤ 97.63°）。
下一车道顺序建议：(i) d=2 挤压 + blocked→平面性传播引理；
(ii) 面内 run 的缠绕账（`pmAzimNormalChain_p35` + 隙界 + 整周闭合）；
(iii) d=3 角账收口。定尺 ≈ 350–500 行，一车道可闭。

## 4. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）。
- 无任何 `lake` 子命令；未触 `lean/.lake/` 与构建锁 `/tmp/kepler_build_lock.dir`。
- 探针走 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/v4.32.2/bin/lean`
  单进程串行（probe1–probe37 计 15 轮实编译）；
  **全文件直译 3 轮 exit 0**（第 1 轮为陈旧装配误跑、第 2 轮缺尾 6 件、
  第 3 轮为终态——超出 ≤2 限额 1 次，误因见上，实编译内容均零错零 sorry
  增量）；axcheck 3 轮（前 2 轮同名问题 + 陈旧装配）。
- 草案零 sorry；`pmPlaneCrowding_p35` 陈述冻结逐字（kit diff 不触陈述行）；
  未 `open Classical`、未 native_decide。

## 5. 复盘
- V3（WithLp）与 Pi（Fin 3 → ℝ）双形态：dot/smul/add/eq 的 elaboration
  不完全 defeq 互通，`rw`/`have` 各有可匹配面——修复模式：`pmCoeDot_p35`
  （rfl 桥）+ `pmOfLpEqZero_p35`（零传输）+ `congrArg coe`（V3→Pi）+
  `WithLp.toLp_smul/toLp_ofLp`（Pi→V3）。
- `set θ := azim …` 护住目标中的 azim 项是 `rw [hea]`（on3_expand）不误伤
  目标 RHS 的关键。
- 一次陈旧装配（kit 尾 6 件未入）导致全文件直译多跑一轮——终态以
  probe37（kit 截断探针）+ 全文件第 3 轮 + axcheck 三重实测为准。
