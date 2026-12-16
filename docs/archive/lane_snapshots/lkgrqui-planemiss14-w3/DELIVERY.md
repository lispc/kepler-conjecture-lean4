# lkgrqui-planemiss14-w3 DELIVERY（LA35 根 (iii)：离面中间点分支——两点耦合账 + 方位窗接口，11 件 ≈ 361 行）

日期：2026-10-28。车道：lkgrqui-planemiss14-w3。结论：**未闭根**（按分工：
(i) 方向喂料 / (ii) k=5 缝隙 / (iv) 组装归 planemiss12；(iii) 离面中间点按
pm11 PLAN §「(c) 缝隙收口」定尺交付**两点耦合账 + 方位窗接口整建制 11 件
≈ 361 行**，全部 standard-three、零 sorry、零 `open Classical`、零
native_decide、零 omega）。基座 `/tmp/LA35_row7v5_pm13.lean`（11,961 行 /
5 根）只读；工作副本 `/tmp/LA35_row7v5_pm14.lean` 终态 **12,322 行 /
sorry 位 5 不变**（6434 / 8733 / 10578 / 10593 / 10607 = 基座 6073 / 8372 /
10217 / 10232 / 10246 各 +361，逐位对应）。**全文件直译（axcheck 孪生件
12,333 行 = 终态 + 11 条 #print axioms）exit 0 零错**（lean v4.32.2），
11 件新件 **全部 `[propext, choice, Quot.sound]` = 标准三**（`choice` =
pp 缩写 `Classical.choice`，前波口径注记同 pm13）。

## 1. 产物（本目录 + /tmp 终态）
- `/tmp/LA35_row7v5_pm14.lean` → 存档 `LA35_row7v5_pm14.lean`（12,322 行 /
  5 位）。
- `kit-row7-pm14.diff`（370 行 diff；头部规范化
  `--- a/LA35_row7v5_pm13.lean` / `+++ b/LA35_row7v5_pm14.lean`；**纯插入
  +361/−0 单 hunk**，唯一插入块 = pm13 块尾（`pmOrthoOffFourthOrtho_p35`
  末行 `exact hjP` 之后、`pmPlaneCrowding_p35` docstring 之前，终态行
  5958–6318 + 空行）；不触任何陈述行）。
- 自验四连（/tmp/pm14verify 沙箱实测）：**apply exit 0 → cmp IDENTICAL →
  reverse exit 0 → reverse-cmp 基座 IDENTICAL**；census = 5 位（上列）。
- `axcheck-pm14.out`：11 件新件全标准三；5 根 sorryAx 不变
  （`pmPlaneCrowding_p35` + 其余四根）。
- `final-axcheck.lean`（axcheck 孪生件）、`probe-full.log`（截断探针
  6,317 行 exit 0）、`kit-draft-body.lean`（kit 本体草案）。

## 2. 新件清单（11 件 private `_p35`，行区间 = 终态文件）
**(iii) 两点耦合账（pm13 (a) 支的姊妹块，FAN-free 条件件）：**
1. `pmOrthoOffDivBridge_p35`（:5994）— 窗分数除法桥
   `B / (2 * D) * D = B / 2`（field_simp；全部近窗共用）。
2. `pmOrthoOffAzimGeOfCosLe_p35`（:6000）— arccos 收口 wrapper·近形：
   cos ≤ c ∧ azim ≤ π ⟹ arccos c ≤ azim。
3. `pmOrthoOffAzimLeOfCosGe_p35`（:6011）— arccos 收口 wrapper·远形
   （对偶方向；**两方向不可互换**——cos-symmetry 需 azim ≠ 0 边账）。
4. `pmOrthoOffTwoPythDist_p35`（:6025）— **两点高度分裂主恒等式**：
   `dist y1 y2² = dist y1' y2'² + (t1 − t2)²‖ax‖²`（单点主恒等式
   `pmOrthoPythDist_p35` 的 t2 = 0 特例读法；体经差向量 =
   `(y1' − y2') + (t1 − t2)•ax` 归约到 `pmOrthoPythNorm_p35`）。
5. `pmOrthoOffTwoDotGe_p35`（:6050）— 两点余弦窗·远（弦 ≤ cstab，平移
   量 = 高度**差**平方）。
6. `pmOrthoOffTwoDotLe_p35`（:6067）— 两点余弦窗·近（弦 ≥ 2，同一
   平移量——缠绕账须吸收之量）。
7. `pmOrthoOffTwoEqHeightChord_p35`（:6085）— **等高弦保持**：同一高度
   t 的两离面点投影等距——同高 run 内部弦在投影下逐字保持（组装的
   「全离面点同高」子支工具）。
8. `pmOrthoOffAzimWindowFar_p35`（:6108）— **净远窗**：任意轴正交对
   弦 ≤ cstab ⟹ `azim ≤ arccos((‖p‖² + ‖q‖² − cstab²)/(2‖p‖‖q‖))`
   ——精确范数形、**零 annulus 前提**（栈内远窗 2719/3969 /
   −10601/80000 由 annulus 界钉常数；本件给投影对用——投影范数不是
   annulus 界；t = 0 时即面内对的精确形）。
9. `pmOrthoOffStepAzimGe_p35`（:6140）— **抬升步近窗**：`dist u y ≥ 2`
   （抬升弦）⟹ `arccos((‖u‖² + ‖y'‖² − 4 + t²‖ax‖²)/(2‖u‖‖y'‖)) ≤
   azim 0 ax u y'`——pm13 点窗 `pmOrthoOffDotLe_p35` 的方位形孪生。
10. `pmOrthoOffTwoStepAzimGe_p35`（:6169）— **抬升对近窗**：平移量 =
    高度差平方（第 6 件的方位形）。
11. `pmOrthoOffMidArcWindows_p35`（:6212）— **(iii) CAPSTONE：中间弧窗
    包装**：d = 3 弧 `u → y1 → y2 → w`、对角端点 u, w 在轴面、两中间点
    抬升、三连续弦 ∈ [2, cstab]、方向喂料序前提（h1/h2）+ 三方位
    [0, π] 前提 ⟹ 七合取 = **链位移** `azim u w = azim u y1' +
    azim y1' y2' + azim y2' w`（`pmOrthoArcChain3_p35` 直用——投影就是
    轴正交点，`pmAxisOrthoNC_p35` 体内供 NC）+ **全部六窗**：每步远窗
    （弦界经投影承袭：`pmOrthoOffProjChordLe_p35` ×2 + 两点分裂 + 
    `sq_lt_sq₀` 反证）+ 每步近窗（抬升弦 ≥ 2 平移高度平方/差平方）。
    **组装每中间弧单调用**。

## 3. 杀法结构与诚实账（剩余子块定尺，供下一波）
**(iii) 的接口就此整建制闭合**：离面中间点构型的全部窗数据（pm13 点窗
+ 本波两点窗 + 方位形 + 链）已收敛为 capstone 单调用。**未竟 = 离面
中间点的杀本体**，精确定尺三块：
- **(iii-a) 半径耦合窗挤压 ≈ 150–250 行**：六窗 + 高度天花板（y2 在面
  时 pm13 天花板在 (u, y2) 对上实例化：h1² ≤ cstab² − dist u y2²/4
  ——两弦 e1, e2 都 ≤ cstab）做 (‖y'‖, h) 的 3–4 线性象限钳制，把每步
  窗压回 [α, β] 带或出矛盾——planemiss12 (ii) k=5 耦合账的 h² 平移
  类似物。**数学警戒（本车道实测推理）**：单弧四点窗数据存在自由实例
  （u=(2,0,0)、w=(1,√3,0)、y1=(0,0,2)、y2≈(−2.25,−0.87,0.5) 全约束
  可满足），**纯一弧数据不可闭**——杀必须消费第二弧 + Σ=2π。
- **(iii-b) 面内伙伴特化 ≈ 60–100 行**：y2 在面（t2 = 0）支的显式
  实例化与象限枚举（喂 (iii-a)）。
- **(iii-c) 会师（归 planemiss12 (iv)）**：capstone 的序前提 h1/h2 与
  hπ×3 恰为 (i) 方向喂料的输出形态；k=5 时 z1 支仍走 pm13 (a) 账
  （天花板 + 点窗），k=6 全离面支走 (iii-a)。
- **同高 run 子支已备**：若全部离面中间点同高，第 7 件给 run 内弦
  保持，Σ 账只在 run 端点吃退化窗（组装可分派）。

## 4. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）；构建锁未触；零 lake
  子命令；A2 锁持有者（85775/85789/85776）未碰。
- 探针 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/v4.32.2/bin/lean`
  单进程串行：截断探针 2 轮（6,284 / 6,317 行）+ 全文件直译（axcheck
  孪生 12,333 行）**1 轮 exit 0**——限额 ≤2 用 1 余 1。
- `pmPlaneCrowding_p35` 陈述冻结逐字（diff 纯插入单 hunk +361/−0、零
  陈述行触碰）；新件零 sorry；`pmPlaneCrowding` 文本 grep 计数 21→22
  的 +1 = 本块头注「zero `sorry`」字样，非代码位（`^\s*sorry\s*$`
  census 5→5 逐位对应）。
- 环境坑实录（新，4 条）：
  1. `add_sub_add_eq_sub_sub` **不存在**——抬升差向量重排
     `(a + b) − (c + d) = (a − c) + (b − d)` 用 **`module` tactic**
     一步闭合（本栈首录）。
  2. linarith 把单项式 `(t1 − t2)² * ‖ax‖²` 当**不透明原子**：凡需其
     非负性的推导静默失败（capstone hd12 实录）——须显式
     `mul_nonneg (sq_nonneg _) (sq_nonneg _)`。它在「原子出现在两侧」
     的目标里又可当变量用（第 5/6 件无需显式非负即过）——同文件两种
     行为，逐目标验证。
  3. `rw [zero_mul]` 打不中 `0 ^ 2 * x`（头是 pow）——`norm_num at`
     直平（第 7 件实录）。
  4. arccos 收口 wrapper **两方向各一**（CosLe → Ge / CosGe → Le）；
     方位反向读窗不可用 `pmOrthoTriCosSym_p35` 免费换向（需 azim ≠ 0
     前提，= 0 边账要走同射线对称）——w 侧两窗在 capstone 内按点数据
     自然方向内联展开（`dotProduct_comm` 桥），不复用换向。

## 5. 工具调用自报
~30（系统口径预算 110 内，大幅预算内；墙钟 ~55 分钟）。全文件直译
1/2 限额。
