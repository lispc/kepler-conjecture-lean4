# lkgrqui-planemiss16-w3 DELIVERY（LA35 根 sub-5/2 投影象限：连续 clamp 扫描 + 残支定尺，8 件 ≈ 339 行）

日期：2026-10-28。车道：lkgrqui-planemiss16-w3。结论：**sub-5/2 象限的
`[47/20, 5/2)` 带整建制闭**（clamp 5/2 → 47/20 连续扫描成功，减假设
CAPSTONE 落栈，8 件全 standard-three）+ **sub-47/20 残支诚实定尺两件**
（对角近楔钉 + 单小投影步和钉，pm12 (ii)/(iv) 的消费接口形态）。
全部 8 件零 sorry、零 `open Classical`、零 native_decide、零 omega。
基座 `/tmp/LA35_row7v5_pm15.lean`（12,687 行 / 5 根）只读；工作副本
`/tmp/LA35_row7v5_pm16.lean` 终态 **13,026 行 / sorry 位 5 不变**
（7138 / 9437 / 11282 / 11297 / 11311 = 基座 6799 / 9098 / 10943 /
10958 / 10972 各 +339，逐位对应；enclosing decl 核验 =
pmPlaneCrowding / EJRCFJD / SUM_AZIM_EQ_ANGLE_EQ4 / CARD_FF_EQ_CARD_SLICE_FF
/ CARD_SLICE_FF_LE_3）。**全文件直译 2 轮恰用满**（终态 pm16full 1 轮
exit 0 零修错 + axcheck 孪生 pm16ax 1 轮 exit 0；另有同内容 axcheck
复跑 1 次纯为日志落盘，无修错轮次，诚实计入调用账）；截断探针 3 轮
（第 1 轮 2 错：R2 调 DiagNearWedge 漏传新加的 hu2/hw2 + 连锁
linarith；第 2 轮 grep 复核；第 3 轮绿）。

## 1. 产物（本目录 + /tmp 终态）
- `/tmp/LA35_row7v5_pm16.lean` → 存档 `LA35_row7v5_pm16.lean`（13,026
  行 / 5 位）。
- `kit-row7-pm16.diff`（341 行 diff；头部规范化
  `--- a/LA35_row7v5_pm15.lean` / `+++ b/LA35_row7v5_pm16.lean`；
  **纯插入 +339/−0 单 hunk** `@@ -6680,7 +6680,346 @@`，唯一插入块 =
  pm15 块尾 axcheck-tail 注释之后、`pmPlaneCrowding_p35` docstring
  之前；不触任何既有行——与 pm12 合并零冲突）。
- 自验四连（/tmp/pm16verify 沙箱实测）：**apply exit 0 → cmp
  IDENTICAL → reverse exit 0 → reverse-cmp 基座 IDENTICAL**；census =
  5 位（上列）。
- `axcheck-pm16.out` / `final-axcheck.lean`（axcheck 孪生 = 终态 + 13
  条 #print axioms）：**8 件新件全部 `[propext, choice, Quot.sound]` =
  标准三**（`choice` = pp 缩写 `Classical.choice`，pm13/14/15 口径注记
  同）；5 根 sorryAx 不变。
- `probe-truncated.log`（终轮截断探针 exit 0）、`drafts/block-pm16.lean`
  （块本体草案）。

## 2. 新件清单（8 件 private `_p35`，行区间 = 终态文件）
**clamp 连续扫描引擎（47/20 带，4 件）：**
1. `pmOrthoOffCapFracSub25_p35`（:6719）— **47/20 带分数帽（单侧形）**：
   `2 ≤ p ∧ 47/20 ≤ q ⟹ (p²+q²−cstab²)/(2pq) ≥ 289/5875`。
   **289/5875 = 该区域精确最小值，在 (p,q) = (2,47/20) 取到**（pm15 的
   11899/100000 是 (2,5/2) 角点值，同一函数）；代换 a = p−2、
   b = q−47/20 后 doubled 分子 = `11750000(a−b)² + 22344000ab +
   44283400a + 52913000b ≥ 0`，ring 锁定。**关键算术**：三步引擎只需求
   分数 > cos((2π−β)/3) ≈ 0.0444，而 289/5875 ≈ 0.0492 仍清过——这是
   clamp 常数可从 5/2 压到 47/20 的全部原因。
2. `pmOrthoOffStepCapSub25_p35`（:6760）— 带步帽：范数带析取
   （各 ≥ 47/20，对角端侧容 2 ≤ norm——只端点吃 annulus 下界）
   `⟹ azim ≤ arccos(289/5875)`。
3. `pmOrthoOffArcThreeCapGen_p35`（:6781）— **三步窗引擎·泛型形**：常数
   c、d 升为假设（步 ≤ arccos c ×3 + arccos c ≤ 2π/3 + cos(3·arccos c)
   ≤ d < −10601/80000 ⟹ 三步 + β < 2π）；把 pm15 引擎
   `pmOrthoOffArcThreeCap_p35` 的三角骨架（hper 搬迁 + CosMono 反证）
   因子化，新带实例直接复用。
4. `pmOrthoOffSub25PhiCaps_p35`（:6813）— 47/20 带常数束：
   `arccos(289/5875) ≤ 2π/3 ∧ cos(3·arccos(289/5875)) ≤ −14709/100000`
   （三倍角经 pm15 的 `pmOrthoCosThreeMul_p35` + norm_num 精确有理验证；
   数值：3φ ≈ 261.55° < 2π−β ≈ 262.37°，余量 ≈ 0.82°，对比常数
   −0.147098 vs cos β = −0.132513，余量 0.0146——与 pm15 自身余量
   （35023 vs 13251 = 0.0177）同量级）。

**减假设 CAPSTONE（2 件）：**

5. `pmOrthoOffArcBigKillSub25_p35`（:6833）— 单弧大位移杀·47/20 带：
   pm14 六窗形输入 + 带钳制 ⟹ `azim u w + β < 2π`（体 = 三步帽经
   带析取定向 + 泛型引擎）。
6. `pmOrthoOffTwoArcSqueezeSub25_p35`（:6865）— **减假设 CAPSTONE**：
   `pmOrthoOffTwoArcSqueeze_p35` 四条 clamp 假设 5/2 → 47/20，**其余
   假设逐字同形**，结论 False。体逐字重放（两调 MidArcWindows +
   far-arc split + azim_compl Σ=2π 双杀）。**消费口径**：pm12 (iv)
   总装的喂料若供出 `47/20 ≤ ‖y'‖`（而非 5/2），本件即单调用。

**sub-47/20 残支诚实定尺（2 件）：**

7. `pmOrthoOffDiagNearWedge_p35`（:6929）— **对角近楔钉**：第二弧投影
   47/20 钳制 ⟹ `azim w u + β < 2π` **无条件**——far 楔支死于钳制弧的
   三步杀**单独**（零第一弧假设；体 = MidArcWindows（弧 2 重命名）+
   BigKillSub25 直装）。即任何幸存构型（特别地任何第一弧带 sub-47/20
   投影的构型）对角必在近楔 `azim w u ≤ β`，第一弧必扛全位移
   `≥ 2π−β`。
8. `pmOrthoOffSubQuadResidue_p35`（:6965）— **THE SUB-QUADRANT RESIDUE
   （定尺主件）**：CAPSTONE 构型中仅 y1' 不钳制（hlt : ‖y1'‖ < 47/20
   入档，证明体未消费——诚实注记；cy2/cz1/cz2 47/20 钳制在位）⟹
   `2π − β − arccos(289/5875) ≈ 175.19° ≤ azim u y1' + azim y1' y2'`：
   近楔钉强使第一弧扛全位移、第三步被带帽压住、链把余量全数摊到贴着
   小投影的两步上。**任何幸存 sub-47/20 构型必绕其小投影硬弯**——此
   即 pm12 (ii) 耦合账消费的喂料形态（对角近楔 + 175° 步和下界）。

## 3. 数学账（sub-5/2 象限现状 = 本车道定案）
- **可闭带 [47/20, 5/2)**：全闭（件 6，无条件、零 clamp 残留于带内）。
  引擎裕量核对：pm15 形（同常数 11899/100000）在 47/20 失效
  （cos 3φ ≈ −0.0921 > cos β 反向），换带常数后骨架不变。
- **真残支 sub-47/20（≈ < 2.35）**：**未闭，定为真自由**。数学警戒
  （诚实口径）：
  (a) r < 2 时端步 far 窗分数下穿 −1（‖u‖=2 处 r ≲ 1.03 起窗全失），
  pm9 微方位角自由现象恰好住在该处，窗法整体无可避开；
  (b) r ∈ [2, 47/20) 时窗仍非空，但带内**幸存缝隙实测非空**：hnear 支
  （azim w u ≤ β）中 S1 ≤ arccos((r²−5.0601)/(4r))（‖u‖=2 最坏）、
  S2+S3 ≤ 2·arccos(1−4.53005/r²)-型带内上界之和在 r ≈ 2.2 处仍可覆盖
  2π−β 位移（精确阈值 c* ≈ 2.215 需「端步/中步异帽」双常数引擎，
  本车道用统一帽 47/20 已 封 [2.35, 2.5)，异帽引擎再收 [2.215, 2.35)
  属边际收益，记账不阻断）；r ∈ [2, ~2.05] 段连步窗之和都不足死——
  且手检候选构型（r=2、S1≈97°、t1 高度被 chord 双界钉 ≤0.05、
  S2/S3 ∈ 窗内）全部窗口/链/far-split 相容，**无已供数据可杀**；
  u–y2 跳弦（环距 2）在 CAPSTONE 假设面中无上界（isScsV39 只给 ≥ 2），
  件 1/4/6 型 (iii-b) 特化件所依赖的 t2 = 0 由 pm13 k=4 结构供给、
  k=6 世界不备——**杀支必须等 pm12 (ii) 耦合账（第二跳弦/计数）**。
- **(iii-c) 会师**：件 7/8 输出形态（对角近楔 + 贴小投影双步 ≥ 175.2°）
  即 pm12 (ii) 消费接口；pm12 (i) 喂料到位后，或按件 6（若喂料可供
  47/20 钳制）或按件 8 + 耦合账收尾。

## 4. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）；构建锁未触（A2 持有者
  85775/85789/85776 未碰）；零 lake 子命令。
- 探针 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n19 …/v4.32.2/bin/lean`
  单进程串行：截断探针 3 轮 + 全文件 3 次调用（2 修错轮次：终态 +
  axcheck 孪生，恰用满 ≤2；+1 次同内容复跑纯为 axcheck 日志落盘，
  无修错——诚实口径：调用 3 次 / 轮次 2）。
- 陈述冻结逐字：diff 纯插入单 hunk +339/−0、零既有行触碰；
  `pmOrthoOffTwoArcSqueezeSub25_p35` 对 pm15 CAPSTONE 仅改四条 clamp
  常数与名字，其余假设/结论逐字同形；新件零 sorry；census 5→5 逐位
  对应。
- 环境坑实录（新，1 条 + 旧坑复验 2 条）：
  1. **have-签名加参后同文件调用点必修**：DiagNearWedge 补 hu2/hw2
     后，R2 内部调用点漏传，报 Application type mismatch
     （cz1 供到 2 ≤ ‖u‖ 槽）——连锁把后续 hfar-linarith 一起带崩；
     截断探针第 1 轮即抓出（探针廉价，攒块首轮必跑）。
  2. `div_le_iff₀`/`le_div_iff₀` 分母 `0 < 2 * (p * q)` 绑死复验
     （pm15 坑，CapFracSub25 直用其形一次过）。
  3. `-(1 / 2:ℝ)` 项树逐字抄栈复验（PhiCaps 的 h23 直用 pm15 形一次过）。

## 5. 工具调用自报
~24（系统口径预算 110 内，大幅预算内）；墙钟 ~55 分钟（2h 内）。
截断探针 3 轮 + 全文件调用 3 次（修错轮次 2/2 + 日志复跑 1）。
