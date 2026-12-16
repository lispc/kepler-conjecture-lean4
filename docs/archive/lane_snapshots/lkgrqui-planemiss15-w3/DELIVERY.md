# lkgrqui-planemiss15-w3 DELIVERY（LA35 根 (iii-b) 面内伙伴特化 + (iii-a) 半径耦合窗挤压·条件形核心，13 件 ≈ 365 行）

日期：2026-10-30。车道：lkgrqui-planemiss15-w3。结论：**(iii-b) 整建制闭**
（6 件 standard-three）+ **(iii-a) 条件形核心落栈**（7 件 standard-three，
双弧数据 + Σ=2π 联立 ⟹ False；**显式假设中含 clamp 象限**，诚实口径见 §3）。
全部 13 件零 sorry、零 `open Classical`、零 native_decide、零 omega。
基座 `/tmp/LA35_row7v5_pm14.lean`（12,322 行 / 5 根）只读；工作副本
`/tmp/LA35_row7v5_pm15.lean` 终态 **12,687 行 / sorry 位 5 不变**
（6799 / 9098 / 10943 / 10958 / 10972 = 基座 6434 / 8733 / 10578 / 10593 /
10607 各 +365，逐位对应）。**全文件直译 2 轮**（终态 1 轮 exit 0 + axcheck
孪生 12,700 行 1 轮 exit 0，限额 ≤2 恰用满）；截断探针（6,317 行基座头 +
新块）4 轮（3 轮修错 + 1 轮绿，详 §5）。

## 1. 产物（本目录 + /tmp 终态）
- `/tmp/LA35_row7v5_pm15.lean` → 存档 `LA35_row7v5_pm15.lean`（12,687 行 /
  5 位）。
- `kit-row7-pm15.diff`（375 行 diff；头部规范化
  `--- a/LA35_row7v5_pm14.lean` / `+++ b/LA35_row7v5_pm15.lean`；**纯插入
  +365/−0 单 hunk** `@@ -6315,7 +6315,372 @@`，唯一插入块 = pm14 块尾
  axcheck-tail 注释行之后、`pmPlaneCrowding_p35` docstring 之前；不触任何
  既有行——与 pm12 合并零冲突）。
- 自验四连（/tmp/pm15verify 沙箱实测）：**apply exit 0 → cmp IDENTICAL →
  reverse exit 0 → reverse-cmp 基座 IDENTICAL**；census = 5 位（上列）。
- `axcheck-pm15.out`：**13 件新件全部 `[propext, choice, Quot.sound]` =
  标准三**（`choice` = pp 缩写 `Classical.choice`，前波口径注记同
  pm13/pm14）；5 根 sorryAx 不变。
- `final-axcheck.lean`（axcheck 孪生件 = 终态 + 13 条 #print axioms）、
  `probe-truncated.log`（终轮截断探针 exit 0）、`kit-draft-body.lean`
  （块本体草案）。

## 2. 新件清单（13 件 private `_p35`，行区间 = 终态文件）
**(iii-b) 面内伙伴特化（y2 在面 = t2 = 0 支；6 件）：**
1. `pmOrthoOffInPlaneCeilU_p35`（:6352）— **pm13 竖高天花板在 (u, y2) 对
   实例化**：y2 = y2'（t2 = 0）时 `t1²‖ax‖² ≤ cstab² − dist u y2²/4`
   （两弦 e1: dist u y1 ≤ cstab、e2: dist y1 y2 ≤ cstab 喂
   `pmOrthoOffHeightSqLe_p35`，伙伴对 (u, y2) 全在轴面）。
2. `pmOrthoOffInPlaneCeilW_p35`（:6370）— 对偶 (w, y2) 形：skip 弦
   dist y1 w ≤ cstab 为第二界弦。
3. `pmOrthoOffInPlaneCeilNum_p35`（:6388）— 数值形：加环距-2 弦
   `dist u y2 ≥ 2` ⟹ `t1²‖ax‖² ≤ cstab² − 1`。
4. `pmOrthoOffInPlaneProjFloor_p35`（:6408）— **半径耦合地板**：
   `‖y1'‖² ≥ 4 − cstab² + dist u y2²/4`——skip 弦越大、抬升点投影越大
   （(‖y1'‖, h1) 象限钳制读数，喂 (iii-a)）。
5. `pmOrthoOffInPlaneTwoNear_p35`（:6428）— 退化步-2 近窗：t2 = 0 时两点
   高度**差**平方平移塌缩为纯 t1²‖ax‖² 平移（组装的 t2 = 0 分派件）。
6. `pmOrthoOffInPlaneSmallProjNorm_p35`（:6446）— **clamp 失败象限读数**：
   `‖y1'‖ < 5/2` ⟹ `‖y1‖² < cstab² + 25/4 − dist u y2²/4`（数值 < 14.32，
   即窄环 `‖y1‖ < 3.79`）——小投影象限是实质更薄的构型（连续扫描的抓手）。

**(iii-a) 半径耦合窗挤压·条件形核心（7 件）：**
7. `pmOrthoOffCapFracAux_p35`（:6471）— 单侧分数帽：`2 ≤ p ∧ 5/2 ≤ q` ⟹
   `(p²+q²−cstab²)/(2pq) ≥ 11899/100000`（**11899/100000 = 该区域精确最小
   值，在 (p,q) = (2, 5/2) 取到**；代换 a = p−2、b = q−5/2 后分子多项式
   = `100000(a−b)² + 176202ab + 340505a + 452404b ≥ 0`，恒等式 ring 锁定）。
8. `pmOrthoOffCapFrac_p35`（:6509）— 对称形：两范数 ≥ 2 且其一 ≥ 5/2。
9. `pmOrthoOffStepCap_p35`（:6520）— 步帽：clean far window + 分数帽 ⟹
   `azim ≤ arccos(11899/100000)`（arccos_le_arccos 无范围前提直用）。
10. `pmOrthoCosThreeMul_p35`（:6530）— 三倍角私有件（sin-自由路线：双
    cos 2x 形联立出 sin²x = 1 − cos²x，linear_combination 收口）。
11. `pmOrthoOffArcThreeCap_p35`（:6544）— **三步窗引擎**：三步各 ≤
    φ := arccos(11899/100000) ⟹ S1+S2+S3+β < 2π。核心数值：
    `cos(3φ) = 4c³−3c ≤ −35023/100000 < −10601/80000 = cos β`
    （norm_num 精确有理验证），经 cos(2π−x) = cos x 搬到 [0,π] 用在栈
    `pmOrthoTriCosMono_p35` 反证收口；3φ ≈ 249.5° < 2π−β ≈ 262.4°。
12. `pmOrthoOffArcBigKill_p35`（:6593）— **单弧大位移杀**：pm14 六窗形输入
    （链等式 + 三 far 窗）+ clamp 范数 ⟹ `azim u w + β < 2π`。
13. `pmOrthoOffTwoArcSqueeze_p35`（:6627）— **条件形核心（CAPSTONE）**：
    k = 6、d = 3 双弧六边形 ⟹ False。体内对两弧各调一次
    `pmOrthoOffMidArcWindows_p35`（弧 2 显式重命名 u↦w, w↦u, y1↦z1,
    y2↦z2），far-arc split（`pmOrthoTriFarSplit_p35`）+ `azim_compl`
    Σ=2π（`pmOrthoTriAzimNe0_p35` 供 ≠ 0）：near 支 azim w u ≤ β ⟹
    弧-1 位移 ≥ 2π−β 对抗 kb1 的 < 2π−β；far 支 azim w u ≥ 2π−β 对抗
    kb2 的 < 2π−β——两支 linarith 双杀。

### 13 号件（核心）显式假设清单（= 方向喂料接口，49 条）
- 非零：ax ≠ 0；u, w ≠ 0；y1', y2', z1', z2' ≠ 0（7）。
- 正交：u, w, y1', y2', z1', z2' 各 ⊥ ax（6）。
- 抬升：y1 = y1'+t1•ax、y2 = y2'+t2•ax、z1 = z1'+s1•ax、z2 = z2'+s2•ax（4）。
- 对角端点环数据：`2 ≤ ‖u‖ ≤ 2*h0`、`2 ≤ ‖w‖ ≤ 2*h0`（4）。
- **clamp 象限（显式假设，非内 derives）**：`5/2 ≤ ‖y1'‖`、`5/2 ≤ ‖y2'‖`、
  `5/2 ≤ ‖z1'‖`、`5/2 ≤ ‖z2'‖`（4）。
- 环弦上界 ≤ cstab：六边 e1..e3（u–y1, y1–y2, y2–w）、f1..f3（w–z1,
  z1–z2, z2–u）+ 对角 `ed : dist u w ≤ cstab`（7）。
- 环弦下界 ≥ 2：r1..r6（六边）+ `hdg : 2 ≤ dist u w`（7）。
- 序前提（方向喂料输出）：弧 1 `h1 : azim u y1' ≤ azim u y2'`、
  `h2 : azim u y2' ≤ azim u w`；弧 2 `g1 : azim w z1' ≤ azim w z2'`、
  `g2 : azim w z2' ≤ azim w u`（4）。
- π 界：hp1..hp3（azim u y1' / y1' y2' / y2' w ≤ π）、hq1..hq3（azim
  w z1' / z1' z2' / z2' u ≤ π）（6）。
- 结论：**False**。pm12 (iv) 总装单调用形态：`(i) 喂料 → 本件一次`（弧 2
  数据由同一接口形态自供）。

## 3. 杀法结构与诚实账（剩余子块定尺）
- **数学警戒守恒**：pm14 的单弧自由实例（u=(2,0,0)、w=(1,√3,0)、
  y1=(0,0,2)、y2≈(−2.25,−0.87,0.5)）被核心的 clamp 假设排除
  （该实例 y1' = 0 < 5/2）——核心不与警戒冲突：单弧窗数据确实不可闭，
  杀消费了第二弧 + Σ=2π + clamp 象限。
- **诚实残支（唯一）**：**sub-5/2 投影象限**——四个抬升投影中某个
  `‖y'‖ < 5/2`（pm9 微方位角自由现象所在）不被本波杀死。喂料已备：
  (iii-b) 第 1/4/6 件（天花板 + 半径地板 + 窄环读数）+ pm12 (ii) 的
  k=5 式耦合账。定尺 ≈ 100–200 行（连续 h-扫描：h 大 ⟹ 投影方位角被
  双界弦窗锁进 u–w 扇段；h 小 ⟹ 投影近环、步窗近面内形 ≥ α−δ）。
- **(iii-c) 会师归 planemiss12 (iv)** 不变：核心输入 = capstone 输入形态
  逐字对齐（弧 2 由重命名自供），pm12 (i) 方向喂料一到即总装。

## 4. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）；构建锁存在未触（A2 持有者
  85775/85789/85776 未碰）；零 lake 子命令。
- 探针 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n19 …/v4.32.2/bin/lean`
  单进程串行：截断探针 4 轮（6,682 行）+ 全文件直译 2 轮（终态 12,687 行
  exit 0；axcheck 孪生 12,700 行 exit 0）——全文件限额 ≤2 恰用满 2。
- `pmPlaneCrowding_p35` 陈述冻结逐字（diff 纯插入单 hunk +365/−0、零
  陈述行触碰）；新件零 sorry；`sorry` 文本 grep 计数 22→23 的 +1 = 本块
  头注「zero `sorry`」字样，非代码位（census 5→5 逐位对应）。
- 环境坑实录（新，3 条）：
  1. `div_le_iff₀`/`le_div_iff₀` 的分母经 `0 < _` 假设**绑死**：分母为
     `2 * (p * q)` 时必须喂 `0 < 2 * (p * q)`，喂 `0 < p * q` 则 rw 静默
     不匹配（capFracAux 实录）。
  2. 数值负号语法分裂：`-(1:ℝ) / 2` elaborates 为 `(-1)/2`，而栈常数
     `pmOrthoTriCos23_p35` 的项树是 `-(1/2)`——arccos 常数件必须逐字抄
     栈的项树 `-(1 / 2:ℝ)`，否则 rw 留下 `arccos (-1/2) = arccos (-(1/2))`
     死角（threeCap 实录，两轮踩坑）。
  3. private 引理的**未使用隐式参**在调用点无法合成（`?m : V3` 报错）：
     CeilU 的 `w` 不出现在陈述里，须从 binder 删除（三处调用点实录）。

## 5. 工具调用自报
~35（系统口径预算 110 内，大幅预算内）；墙钟 ~50 分钟（2h 内）。
截断探针 4 轮 + 全文件 2 轮（限额内：全文件恰 2/2）。
