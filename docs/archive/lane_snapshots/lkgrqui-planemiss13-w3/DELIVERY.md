# lkgrqui-planemiss13-w3 DELIVERY（LA35 根 (a) 支：d = 2 off-plane 投影-竖高耦合账 + k=4 强制平面性收口）

日期：2026-10-28。车道：lkgrqui-planemiss13-w3。结论：**未闭根**（按分工：
方向喂料 / k=5 缝隙 / 组装归 planemiss12；(a) 支按 pm10/pm11 施工图交付整建制
**耦合账真证件 17 件 ≈ 370 行**，全部 standard-three、零 sorry、零 `open
Classical`、零 native_decide）。基座 `/tmp/LA35_row7v5_pm11.lean`（11,591 行 /
5 根）只读；工作副本 `/tmp/LA35_row7v5_pm13.lean` 终态 **11,961 行 / sorry 位
5 不变**（6073 / 8372 / 10217 / 10232 / 10246 = 基座 5703 / 8002 / 9847 /
9862 / 9876 各 +370，即 `pmPlaneCrowding_p35` hroot + 4 无关根逐位对应）。
**全文件直译 exit 0 零错**（lean v4.32.2，`/tmp/pm13full.log`）；axcheck 孪生件
（全文件 + 17 条 `#print axioms`）exit 0（`axcheck-pm13.out`）。

## 1. 产物（本目录 + /tmp 终态）
- `/tmp/LA35_row7v5_pm13.lean` → 存档 `LA35_row7v5_pm13.lean`（11,961 行 / 5 位）。
- `kit-row7-pm13.diff`（380 行 diff；头部规范化
  `--- a/LA35_row7v5_pm11.lean` / `+++ b/LA35_row7v5_pm13.lean`；**纯插入
  +370/−0**，唯一插入块 = pm11 块尾（`-- pm11 axcheck tail` 行后空行）与
  `pmPlaneCrowding_p35` docstring 之间；不触任何陈述行）。
- 自验四连（/tmp/pm13verify 沙箱实测）：**apply exit 0 → cmp IDENTICAL →
  reverse exit 0 → reverse-cmp 基座 IDENTICAL**；census = 5 位（上列）。
- `axcheck-pm13.out`：17 件新件 **全部 `[propext, choice, Quot.sound]` =
  标准三**；5 根 sorryAx 不变（`pmPlaneCrowding_p35` / 其余四根）。
- `final-axcheck.lean`（axcheck 孪生件）、`fullfile-pm13.log`、`probe-final.log`。

## 2. 新件清单（17 件 private `_p35`，行区间 = 终态文件）
**(a) 支投影-竖高耦合账（FAN-free 条件件，装配车道喂环簿记与轴）：**
1. `pmDotSelfAdd_p35`（:5613）— 单轴分裂的自点积展开 helper。
2. `pmOrthoPythNorm_p35`（:5623）— **Pythagoras·范数形**：`y = y' + t•ax`、
   `y' ⊥ ax` ⟹ `‖y‖² = ‖y'‖² + t²‖ax‖²`（竖高² 项 = t²‖ax‖²）。
3. `pmOrthoPythDist_p35`（:5637）— **Pythagoras·弦形（主恒等式）**：轴正交
   基点 u 的弦按投影弦 + 竖高² 分裂：`dist u y² = dist u y'² + t²‖ax‖²`。
4. `pmOrthoProjGenOrtho_p35`（:5656）— 一般投影 witness 正交性
   （`y•ax − c(ax•ax) = 0` ⟹ `(y − c•ax) ⊥ ax`；linear_combination 收口）。
5. `pmOrthoProjOrthoC_p35`（:5667）— **显式投影** `y − (y•ax/ax•ax)•ax` 正交
   （field_simp；ax•ax ≠ 0 由 norm_pos_iff + pow_ne_zero）。
6. `pmOrthoProjRepr_p35`（:5680）— 显式分解恒等式 `y = proj + 分量`。
7. `pmOrthoOffHeightSqLe_p35`（:5694）— **竖高天花板（耦合账主体）**：双弦
   ≤ cstab ⟹ `t²‖ax‖² ≤ cstab² − dist u w²/4`（投影中转三角不等式 +
   Cauchy `(a+b)² ≤ 2(a²+b²)`，pow_le_pow_left₀ / dist_triangle / nlinarith）。
8. `pmOrthoOffHeightSqLeOne_p35`（:5731）— 数值形：环对角 ≥ 2（isScsV39
   a-合取）⟹ `t²‖ax‖² ≤ cstab² − 1 ≈ 8.06`（竖高 < 2.84：离面环点只浅浅
   浮在镖面上方）。
9. `pmOrthoOffProjChordLe_p35`（:5747）— 投影弦承袭远界：≤ cstab
   （by_contra + `sq_lt_sq₀`）。
10. `pmOrthoOffProjChordSqGe_p35`（:5768）— 投影弦下窗：弦 ≥ 2 ⟹
    `4 ≤ dist u y'² + h²`（高度亏空 = 缠绕账须吸收之量）。
11. `pmOrthoOffProjNormSqGe_p35`（:5781）— 投影范数下窗（`4 − h² ≤ ‖y'‖²`）。
12. `pmOrthoOffProjNormLe_p35`（:5793）— `‖y'‖ ≤ ‖y‖`（投影不增范数）。
13. `pmOrthoOffDotGe_p35`（:5812）— **余弦窗·下**（退化方位接口）：
    `‖u‖² + ‖y'‖² − cstab² + h² ≤ 2 u•y'`（余弦定理界按竖高平移；装配经
    `pmAzimOrthoCos_p35` 换方位窗）。
14. `pmOrthoOffDotLe_p35`（:5830）— **余弦窗·上**：弦 ≥ 2 封顶
    `2 u•y' ≤ ‖u‖² + ‖y'‖² − 4 + h²`；与 13 成对——h² 项把窗口恰放宽「提
    升弦超出面内影子」的量，即 (a) 支喂给缠绕账的接口。

**(a) 支 k=4 子支收口（强制平面性 + 三点杀）：**
15. `pmOrthoOffK4Kill_p35`（:5853）— **THE k=4, d=2 KILL（抽象形）**：四环点
    `u → y → w → x₂`、五条弦 ∈ [2, cstab]（x₁-x₂ 为第二对角不上界）、对角
    u-w 在轴平面内且弦 ∈ [2, cstab] ⟹ False——y 在面内则 (u,y,w) 三点
    pairwise ∈ [2, cstab]（pm10 `pmOrthoTriCstabKill_p35` 直杀）；y 离面则
    **强制面内第四顶点 x₂** 给 (u,w,x₂) 三点杀。非共线前提全部在体内由
    ⊥ 数据经 `pmAxisOrthoNC_p35` 推出；x₂ ∈ 面由 17 供给。
16. `pmOrthoPeriodicShift_p35`（:5886）— 周期移位 helper `vv (m + k*n) = vv m`。
17. `pmOrthoK4Cases_p35`（:5898）— **k=4 剩类三分**（强制平面性接口）：
    4-周期环任意镖对 (vv j, vv j+1) ∈ 四个相邻剩类对之一（全 omega-free：
    `Nat.lt_or_ge` 二叉 + `Nat.le_antisymm`/`Nat.lt_one_iff`/`Nat.lt_succ_iff`，
    避开「目标裸数字 ≥ 2 omega 失灵」坑）。
    `pmOrthoOffFourthOrtho_p35`（:5942）— **离面第四顶点强制**：镖 j 两端点
    ⊥ 轴面而剩 1 点不 ⊥（`hy1`）⟹ 剩 3 点 ⊥ 轴面（镖对须避开剩 1 ⟹ 两个
    幸存支各含剩 3；两支 contradiction 经 `absurd`）。装配按周期性把
    u↦vv 0、x₁↦vv 1、w↦vv 2、x₂↦vv 3 重指标化。

## 3. 杀法结构（下一车道=planemiss12 组装须知）
k=4 的 d=2 支就此**条件闭合**：`pmOrthoOffFourthOrtho_p35`（镖平面数据:
hjP/hjp1P 来自镖端点 ⊥ 自身叉积轴）+ `pmOrthoOffK4Kill_p35` + 环对角
a-合取 → False。k∈{5,6} 离面支：耦合账七件（7–14）给出「竖高 ≤ 2.84 且
投影弦窗按 h² 平移」的双窗数据——纯方位账（pm9 发现的退化窗）在装配层须
与 (iii) 离面中间点共料合并后再走缠绕/计数（pm11 PLAN §3 的幸存缝隙
93.5°–97.6° 仍开放，属 (c)/组装地盘）。诚实口径：**pm11 报告的局部数值
自由实例（u=(2,0,0)、w=(1,±√3,0)、x₁=(0,0,2)）与k∈{5,6} 幸存窗口不因
本 kit 改变**；k=4 子支的死亡由「镖对避 x₁ ⟹ x₂∈面」这一强制平面性给出，
是本 kit 的新数学内容。

## 4. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）；构建锁未触；零 lake 子命令。
- 探针 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/v4.32.2/bin/lean`
  单进程串行：截断探针 5 轮（5,587+370 行，60–120 s/轮）+ 全文件直译
  **1 轮 exit 0**（11,961 行）+ axcheck 孪生 1 轮 exit 0。直译限额 ≤2 用 1 余 1。
- `pmPlaneCrowding_p35` 陈述冻结逐字（diff 纯插入、零陈述行触碰）；新件零
  sorry；未 open Classical；#print axioms 全名实打印（探针内 bare 名可解析，
  独立文件探针须 `_private.<file>.0.` 前缀——本环境实测 axcheck 孪生件同
  文件直打印 bare 名即可）。
- 环境坑实录（新）：`pow_le_pow_left` 已更名 `pow_le_pow_left₀ (ha : 0 ≤ a)
  (hab : a ≤ b) : ∀ n, …`；`le_or_lt` 更名后用 `lt_or_ge`（a < b ∨ a ≥ b，
  分支序与旧 le_or_lt 相反）；`neg_smul` 方向 = `(-a)•b = -(a•b)`（改写
  `-(c•ax)` 须 `← neg_smul`）；`dist_nonneg.le` 在多态实例上 .le 投影失败，
  用 `(by simp : (0:ℝ) ≤ dist _ _)` 实例化；`Nat.mod_add_div'` 形为
  `m % k + k * (m / k) = m`；rw 周期等式会全目标重写 j 造成循环，用
  `conv_lhs => rw [...]` 单侧改写；strict-平方用 `sq_lt_sq₀` iff 形。

## 5. 工具调用自报
~27（系统口径预算 90 内，大幅预算内；墙钟 ~50 分钟）。全文件直译 1/2 限额。
