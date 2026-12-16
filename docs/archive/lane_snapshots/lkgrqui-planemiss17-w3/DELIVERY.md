# lkgrqui-planemiss17-w3 DELIVERY（LA35 根 (ii) 耦合账消费接口预备：跳弦界条件形 CAPSTONE + c* 双常数引擎，9 件 = 445 行）

日期：2026-10-30。车道：lkgrqui-planemiss17-w3。结论：**(a) 跳弦上界
条件形 CAPSTONE `pmOrthoOffSubQuadKill_p35` 整建制落栈**（pm16 残支主件
`pmOrthoOffSubQuadResidue_p35` 的 49 条显式假设面逐字保留 + 2 条显式接口
假设 ⟹ False）+ **(b) c* 双常数引擎三件落栈**（泛型三帽三步引擎 + 9/4
耦合地板帽适配器 + 引擎验证实例）。全部 9 件零 sorry、零 `open Classical`、
零 native_decide、零 omega。基座 `/tmp/LA35_row7v5_pm16.lean`（13,026 行 /
5 根）只读；工作副本 `/tmp/LA35_row7v5_pm17.lean` 终态 **13,471 行 /
sorry 位 5 不变**（7583 / 9882 / 11727 / 11742 / 11756 = 基座 7138 / 9437 /
11282 / 11297 / 11311 各 +445，逐位对应）。**全文件直译 2 轮**（终态
13,471 行 exit 0 + axcheck 孪生 13,481 行 exit 0，限额 ≤2 恰用满）；
截断探针 4 轮（3 修错 + 1 绿，详 §5）。

## 1. 产物（本目录 + /tmp 终态）
- `/tmp/LA35_row7v5_pm17.lean` → 存档 `LA35_row7v5_pm17.lean`（13,471 行 /
  5 位）。
- `kit-row7-pm17.diff`（455 行 diff；双前缀
  `--- a/LA35_row7v5_pm16.lean` / `+++ b/LA35_row7v5_pm17.lean`；**纯插入
  +445/−0 单 hunk** `@@ -7020,6 +7020,451 @@`，唯一插入块 = `-- pm16
  axcheck tail` 标记行之后、`pmPlaneCrowding_p35` docstring 之前；不触
  任何既有行——与 pm12 落库零冲突）。
- 自验四连（/tmp/pm17verify 沙箱实测）：**apply exit 0 → cmp
  IDENTICAL → reverse exit 0 → reverse-cmp 基座 IDENTICAL**；census =
  5 位（上列；grep 松命中中 7542/7685/8445 均为注释文本，非代码位）。
- `axcheck-pm17.out` / `final-axcheck.lean`（axcheck 孪生 = 终态 + 9 条
  #print axioms）：**9 件新件全部 `[propext, choice, Quot.sound]` =
  标准三**（`choice` = pp 缩写 `Classical.choice`，pm13-pm16 口径注记同）；
  5 根 sorryAx 不变。
- `probe-truncated.log`（终轮截断探针 exit 0）、
  `drafts/block-pm17.lean`（块本体草案）、本 DELIVERY。

## 2. 新件清单（9 件 private `_p35`，行区间 = 终态文件）

**(a) 跳弦上界条件形（5 件）：**

1. `pmOrthoOffJumpCosPin_p35`（:7093）— **杀支三角常数**：杀支阈值
   `th0 := 2π − β − φ`（β := arccos(−10601/80000) ≈ 97.63°、
   φ := arccos(289/5875) ≈ 87.18°，th0 ≈ 175.19°）满足
   `cos th0 ≤ −9963/10000`。有理 sin 地板 `sin β ≥ 79294/80000`、
   `sin φ ≥ 11735/11750`（整数平方和验证），cos_add + 2π 周期搬迁。
2. `pmOrthoOffJumpThetaPi_p35`（:7148）— `th0 ≤ π`：`β + φ ≥ π` 精确
   （`cos β = −10601/80000 ≤ −289/5875 = −cos φ` 经 `cos(π − φ) = −cos φ`
   + arccos 反单调）。附 **`pmOrthoOffJumpThetaNonneg_p35`（:7167）**：
   `0 ≤ th0`（β, φ ≤ 2π/3）。
3. `pmOrthoOffJumpChordWindow_p35`（:7182）— **跳弦窗桥**（核心新件）：
   投影对 `(u, y2')` 环数据（⊥ 轴、`2 ≤ ‖u‖`、`2 ≤ ‖y2'‖`、跳弦抬升
   `y2 = y2' + t2•ax`、跳弦方位 `≤ π`）+ **跳弦上界
   `dist u y2 ≤ 399/100`** ⟹ `azim 0 ax u y2' ≤ arccos(−79201/80000)`
   （≈171.9°）。推导：两点 Pythagoras 丢高度项 + `pmDotNormDist` +
   `pmAzimOrthoCos` ⟹ `cos(azim)·‖u‖‖y2'‖ ≥ (4 + 4 − 399²/100²)/2 =
   −79201/20000`，对 `‖u‖‖y2'‖ ≥ 4` 出 `cos ≥ −0.9900125`。
4. **`pmOrthoOffSubQuadKill_p35`（:7240）— THE CONDITIONAL CAPSTONE**：
   `pmOrthoOffSubQuadResidue_p35` 的 **49 条显式假设逐字一条不少**
   （7 非零 + 6 正交 + 4 抬升 + 4 端点环 + hlt + 3 钳制 + 6 环弦上界 +
   ed/hdg + 6 环弦下界 + h1/h2 + hp1-3 + g1/g2 + hq1-3），加 **2 条显式
   接口假设**：
   - `hjr : (2:ℝ) ≤ dist u y2`（跳弦下界，isScsV39 环距-2 原有数据入面，
     证明体未消费——面完备性，诚实注记）；
   - `hjump : dist u y2 ≤ (399:ℝ) / 100`——**跳弦上界（pm12 (ii) 耦合账
     接口）**，形态 = 自然几何界常数化（耦合函数值的显式上界；见 §4
     对接清单的函数形态注记）；
   - `hpiu : azim 0 ax u y2' ≤ Real.pi`——跳弦对 π 界（方向喂料同族
     数据，与 hp1-3/hq1-3 同种；(i) 喂料现形态不含此件，**新增显式占
     位**）。
   结论 **False**。体 = 残支钉直调（175.2° 步和钉给
   `azim u y2' ≥ th0`，经 `pmAzimNormalChain_p35` 二步链 + cos 单调于
   [0,π] 得 `cos(azim u y2') ≤ −0.9963`）+ 跳弦窗（`cos ≥ −0.9900125`）
   linarith 夹死。
5. （件 2 之半已并入清单）——(a) 共 5 件：JumpCosPin / JumpThetaPi /
   JumpThetaNonneg / JumpChordWindow / SubQuadKill。

**(b) c* 双常数引擎（量力交付，4 件）：**

6. `pmOrthoOffArcThetaCapGen_p35`（:7303）— **θ-帽核心**（泛型）：
   `cos θ ≤ d < −10601/80000`、`θ ∈ [π, 2π]` ⟹ `θ + β < 2π`（2π 周期
   搬迁 + cos 单调反证骨架，pm16 ThreeCapGen 的 hrev 因子化）。
7. `pmOrthoOffArcTriCapGen_p35`（:7330）— **双常数（端/中异帽）三步
   引擎·泛型形**：三帽 `c1 c2 c3`（端/中异帽 = `c2 = c3`；pm16 统一帽
   引擎 = `c1 = c2 = c3`），阈值 `c1 + c2 + c3 ∈ [π, 2π]`、
   `cos(c1+c2+c3) ≤ d < cos β` ⟹ 三步 + β < 2π。**这是 pm16 账里
   c* ≈ 2.215「端步/中步异帽」引擎的形状**。
8. `pmOrthoOffCapFracEnd225_p35`（:7345）— **耦合地板帽适配器（9/4
   点）**：`2 ≤ p`（环下界）+ **`9/4 ≤ q`（耦合地板——pm12 (ii) 供给的
   小投影半径下界的显式形态）** ⟹ 窗分数 ≥ 1/3750（= (2, 9/4) 角点
   精确值）。两支：q ≤ cstab 时 p-单调（`(p−2)(2p + cstab² − q²)` 因子
   分解 + 9/4 切线 `(q−9/4)(q+16867/7500) ≥ 0`）；q ≥ cstab 时 AM-GM
   `≥ 1 − 9.0601/(2pq) ≥ 1 − 9.0601/12`。耦合地板到位即同时帽住触小
   投影的两步（(u,y1') 与 (y1',y2')——后者以 p := ‖y2'‖ ≥ 47/20 实例
   化）。
9. `pmOrthoOffArcDualCap225_p35`（:7394）— **引擎验证实例（9/4 点）**：
   帽 {arccos(1/3750) ×2, arccos(5083/35250)} ⟹ 三步 + β < 2π。精确
   有理三角簿记：`sin(arccos(1/3750)) ≥ 14062499/14062500`、
   `sin(arccos(5083/35250)) ≥ 34881/35250`、
   `cos(2·arccos(1/3750) + arccos(5083/35250)) ≤ −1341/10000`。
   **诚实注记**：第三帽比现窗供出的 pm16 带帽 arccos(289/5875)
   更紧（需 y2'-侧耦合地板 ≈ 2.556），**本件是引擎验证 + 对接需求
   定尺，不是现数据下的杀**。

## 3. 数学账（c* 双常数引擎进度 + 残支现状）
- **(b) 进度口径**：引擎壳（件 6/7）+ 9/4 点验证（件 9）+ 耦合地板
  适配器（件 8）齐；**c* 前沿未推进**——pm16 账的 c* ≈ 2.215 是
  「端步帽(‖u‖=2, ‖y1'‖=r) + 中步帽 1−4.53005/r²-型」在 r 扫描下的
  相切阈值；按件 8 的帽形状（耦合地板 9/4 ⟹ 端帽 arccos(1/3750) ≈
  89.985° ×2 + S3 带帽 87.18°）三步和 = 267.15° + β = 364.8° > 360°，
  **不杀**——即耦合地板 9/4 单独不够，须件 4 的跳弦上界（或 y2'-侧
  更强地板 ≈ 2.556 供件 9 的第三帽）。异帽引擎的边际收益在
  [c*, 47/20) 带，须等 pm12 (ii) 耦合函数的实形，诚实记账不阻断。
- **(a) 杀支口径**：跳弦 ≤ 399/100 + 跳弦对 π 界 ⟹ sub-47/20 残支死
  （件 4）。399/100 的来源：窗分数 `1 − C²/8 > cos th0` 解出
  C < 3.9963…，取 399/100 留裕量；耦合账若供出 ≤ 3.99 的任何上界
  （常数或函数值）即单调用。
- **(iii-c) 会师**：件 4 即 pm12 (ii) 回报后的最后一杀形态；pm12 (i)
  喂料 + 件 4 = 根闭。组合定尺（pm12 (i)/(ii) 各自本体）不变。

## 4. pm12 回报后的对接清单（本车道 ⟵ pm12）
1. **跳弦上界实形**：件 4 吃常数形 `dist u y2 ≤ C`（C ≤ 399/100 即
   够）。若 pm12 (ii) 供出的是半径-步长耦合**函数** `dist u y2 ≤
   f(‖u‖, ‖y2'‖, t2·‖ax‖)`，需一层 f ≤ 399/100 的读取件（在 f 的
   annulus 前提下），一行 linarith 级。
2. **跳弦对 π 界**：件 4 需 `azim 0 ax u y2' ≤ Real.pi`（hpiu）。
   pm12 (i) 方向喂料现形态（h1/h2/hp1-3/g1/g2/hq1-3）不含跳弦对
   π 界；若 (i) 的输出自带（同族数据），直传；若不带，两条备选：
   (α) 在喂料端补跳弦方位读取（与 hp2 同种来源）；(β) 换形消费
   commuted 对（azim y2' u ≤ π ⟺ azim u y2' ≥ π 分支单独讨论——
   需额外账，未建）。
3. **耦合地板路径（可选第二杀）**：若 pm12 (ii) 另供 ‖y1'‖ ≥ 9/4，
   件 8 帽住两端步；再配 y2'-侧地板 ≈ 2.556（供件 9 第三帽）即
   第二条杀路。pm12 供哪条走哪条，两路接口独立。
4. **组合定尺**：pm12 (i) 喂料 ⟹ 件 4 单调用（弧 2 数据自供形与
   pm15/16 CAPSTONE 同）⟹ `pmPlaneCrowding_p35` 收口 ⟹ TECOXBMv2
   升标准三（规则 2 消根）。

## 5. 纪律账
- 主仓 tracked 零改动（git status 实测：`lean/Kepler/Assembly.lean` 的
  M 为 **A2-W2 并行车道的在飞改动**（A2QITNPEAGlue import），本车道
  未触碰；唯一 untracked `lean/Kepler/A2QITNPEAGlue.lean` 未动）；
  构建锁未触；零 lake 子命令。
- 探针 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n19
  …/v4.32.2/bin/lean` 单进程串行：截断探针 4 轮（7,449 行：基座头
  7,022 + 块）+ 全文件 2 轮（终态 13,471 行 exit 0；axcheck 孪生
  13,481 行 exit 0）——全文件限额 ≤2 恰用满。
- 陈述冻结逐字：diff 纯插入单 hunk +445/−0、零既有行触碰；
  `pmOrthoOffSubQuadResidue_p35` 49 条假设面在件 4 中逐字重排为
  binder（名字与 pm16 源一致）；新件零 sorry；census 5→5 逐位对应。
- 环境坑实录（新 4 条 + 旧坑复验 2 条）：
  1. **`mul_le_mul` 参数序**：Mathlib 签名 = `(h1 : a ≤ b) (h2 : c ≤ d)
     (h3 : 0 ≤ c) (h4 : 0 ≤ b)`——第三参是**第二引理 LHS** 的非负性、
     第四参是**第一引理 RHS** 的非负性（三轮踩坑实录）。
  2. **闭常数积 ≠ 字面量**：`mul_le_mul` 结论 `2 * 2 ≤ X` 不被
     `(4:ℝ) ≤ X` 槽接受（unifier 不折 2*2 = 4）——包一层
     `have h := ...; linarith`（h6 的 `2 * (301/100)` 同坑）。
  3. **`-(289:ℝ) / 5875` 项树分裂复验**（pm15 坑）：陈述侧
     `-(289:ℝ)/5875` elaborates 为 `(-289)/5875`，rw 目标是
     `-(289/5875)`——arccos 常数件须逐字抄 `-(289 / 5875)` 项树。
  4. **`le_or_lt` 不在本 Mathlib 版**：用栈内 `lt_or_ge`
     （pmOrthoTriFarSplit 同款）。
  5. **refine 后置 (by norm_num) 撞未定型 metavar**：隐式 d 未定时
     `show` 钉常数（TriCapGen 的 hdlt 槽）。
  6. **have-陈述的 rw 不改类型**（正向坑）：`have hX : cos (π/3) 形 :=
     by rw [cos_pi_div_three]` 类型保持 cos(π/3)——hm1 修正是靠这个
     （第一版误写 `(1:ℝ)/2` 导致 arccos_cos rw 打不中）。

## 6. 工具调用自报
~31（系统口径预算 110 内，大幅预算内）；墙钟 ~70 分钟（2h 内）。
截断探针 4 轮（修错 3）+ 全文件 2 轮（限额内 2/2）+ kit/四连/快照。
