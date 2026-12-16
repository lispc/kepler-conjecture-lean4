# DELIVERY — pm12-w3c2（pm12 收官：R-w3c-2 角落闭合，planemiss12 最后一个数学缺口）

日期：2026-10-28。基座 = `$S/pm12-stack3/pm12_stack3.lean`（38,631 行，编排者
整编 0 错；唯一 bare sorry = pm 根 `pmPlaneCrowding_p35` @:12187）。工作副本
/tmp/pm12w3c2；交付本目录：`kit-w3c2.diff`（对 pm12_stack3.lean 的 unified
diff，双头 `--- a/pm12_stack3.lean` / `+++ b/pm12_stack3.lean`，单 hunk
`@@ -11735,6 +11735,141 @@` 纯插入 +135/−0）、`pm12w3c2_patched.lean`
（38,766 行 = 基座 + 135 kit 行）、`axioms.log`（全文件 axcheck 孪生日志）、
`logfull-w3c2.log`（全文件直译日志）、`probe0/probe1/probe2.log`（截断探针
三轮：轮 0 两错留档、轮 1 = 轮 2 终态）、`cert_w3c2.py` / `cert_w3c2_output.txt`
（证书脚本与输出，可复跑）、本文件。主仓只读零改动（git status porcelain 空）；
零 lake；`.lake/` 未触；`/tmp/lfainteg`、`/tmp/pm12_oleans`、`/tmp/orch_*`、
`/tmp/lane_*`、`/tmp/sweep*`、`/tmp/pm12b2`、`/tmp/sf9*`、`/tmp/fan*` 未写。

## 0. 一句话结论

**R-w3c-2 的情形 B（witness `vv(a+3)` 离面）y1 面内支已闭**：新件
`pm12w3c2CornerY1_p35`（1 件，135 行纯插入，零 sorry / 零 native_decide /
零 open Classical，standard-three `[propext, choice, Quot.sound]`）。执行期
**再定尺大幅超越工单蓝图**：工单/b2 定尺的「y1 面内支 4 个 v4/v5 高度子情形
× 三弦窗装配 + 第二枝 `[2π−β₀, θ_w]` 镜像证书 ≈ 300–400 行 + 1 证书轮」被
**三角形单件双实例**整体取代——(i) 自由镖 `(w, x3)` 对面内环点的两读
（`pm12w4cDartHighHead_p35`）给出双钉 `π ≤ azim w u`、`π ≤ azim w y1`；
(ii) 三弦窗下**面内三角形 `(u, y1, w)` 单独矛盾**（对角 u–w 封顶 + 双边
封底封顶），v4/v5 的高度**一概不被读取**——四个高度子情形塌缩为零子情形、
零新数值；(iii) 方位分拆只是 `by_cases hon : azim u y1 ≤ π`，**两支都逐字
实例化既有无条件闭合件 `pm12w4cb2TriChordFull_p35`**：A 支（近窗）在三重
`(w, u, y1)`、B 支（过 π）在镜像三重 `(w, y1, u)`——b2 预言的「镜像证书
~200 行」被既有件的镜像实例化取代（W4a 先例第四次重演）。

## 1. 新件清单（1 件 private `_p35`；插入点 = `pm12w4cb2TriChordFull_p35`
末行 :11737 之后、W4a docstring :11738 之前，纯插入 +135/−0，不动根）

| # | 件名 | 行 | 内容 |
|---|---|---|---|
| 1 | `pm12w3c2CornerY1_p35` | ~90（kit 135 行含区块 docstring） | **R-w3c-2 情形 B y1 面内支闭合件**（§2）。前提 24 项：轴/非零/⊥×3、环带×3、弦窗×6（对角 `[2,cstab]` + 边 u–y1、y1–w 各 `[2,cstab]`）、抬升分解 `x3 = x3' + t•ax` + `x3' ⊥ ax` + `t > 0`、两条镖读 `hr1/hr2 : 0 ≤ (w × x3) ⬝ {u, y1}`。 |

前提面即槽侧装配面：⊥/环带/弦窗全部来自树内既有事实（hUax/hWax、hann、
边窗 `pm12EdgeGe2/LeCstab`、对角 hdist/hdiagUW）；`hr1/hr2` =
`pmCrossGeDart_p35`（镖指标 a+2，读点 u、y1 ∈ range）；抬升分解 = 
`pm12ProjWit_p35`（t ≥ 0）+ 离面假设（t ≠ 0）⟹ `t > 0`。

## 2. 闭法（逐支；证书先行，GO 后落 Lean）

面内集 {u, y1, w}（情形 B y1 面内），x3 严格离面（上半 + 非零 ⟹ t > 0）。

1. **双镖钉**：镖 `(w, x3)`（头部严格抬升）对面内环点 z 的读数 =
   `−t·((w × z) ⬝ ax) ≥ 0`（fan 半空间），经 `pm12w4cDartHighHead_p35` 强推
   `π ≤ azim w z`：z := u（`hdguw ≥ 2`）与 z := y1（`hdyw2 ≥ 2`）。
2. **近窗钉（补）**：`azim_compl`（四个方位 ≠ 0 由弦封底 + 
   `pmOrthoTriAzimNe0_p35`）把双钉翻成 `azim u w ≤ π`、`azim y1 w ≤ π`
   （hUwle/hYwle），配合弦窗 ⟹ `azim u w, azim y1 w ∈ [α₀, β₀]`。
3. **方位分拆 + 链式**：`by_cases hon : azim 0 ax u y1 ≤ π`。
   - **A 支**（近窗）：`pm12w3bChainLe_p35`（a := u, x := y1, y := w；
     三前提 = hon、hUwle、hYwle 全 ≤ π）给加性链
     `azim u w = azim u y1 + azim y1 w`；`hord` 钉
     `azim w u ≤ azim w y1` 由补角式 + `azim_nonneg` 纯 linarith：
     `2π − azim u w ≤ 2π − azim y1 w ⟺ azim u y1 ≥ 0` ✓。实例化
     `pm12w4cb2TriChordFull_p35 (u′,w′,v4′) := (w, u, y1)`：对角 dist w u
     封顶 ✓（对角窗）、双边 `u–y1 ≥ 2`（hdguy）、`y1–w ≥ 2`（hdyw2）、
     三钉 = hUwle、hon、hord ✓。
   - **B 支**（`azim u y1 > π`）：补角给 `azim y1 u = 2π − azim u y1 < π`
     （hYule）；链式换锚（a := y1, x := u, y := w；前提 hYule、hYwle、
     hUwle）给 `azim y1 w = azim y1 u + azim u w`；`hord` 钉
     `azim w y1 ≤ azim w u` 同法 linarith（⟺ `azim y1 u ≥ 0` ✓）。实例化
     `pm12w4cb2TriChordFull_p35 (u′,w′,v4′) := (w, y1, u)`：对角 dist w y1
     封顶 ✓（边窗）、双边 `y1–u ≥ 2`、`u–w ≥ 2`、三钉 = hYwle、hYule、
     hord ✓。

**余量账**（共享认证面 `[2α₀, β₀] × [α₀, θ−α₀]`，两支映射后同面）：
A 支映射 `(θ, cw) := (azim u w, azim u y1)` = (γ+δ, γ)；B 支映射
`(θ, cw) := (azim y1 w, azim y1 u)` = (δ, γ′)，γ′ = 2π − azim u y1；两支的
面内劈分（cos θ vs −1/10）端值 = b2 证书的 `V_A ≈ 9.2740`（裕 **2139/10000**）
与 `V_B ≈ 9.3665`（裕 **3064/10000**），真系统最小 11.7588 vs cstab² =
9.0601（裕 2.699）；单发不分拆 −0.00026 的拆分必要性沿 b2 如实继承。

## 3. 证书（cert_w3c2.py；GO 后落 Lean）

1. **C1 精确有理**：认证窗系统不可行性在 (γ, δ) 参数化下重推
   （Fraction 全精确）：`V_A = 228270459915497/24614001562500`、
   `V_B = 20489155767/2187500000`，均 > 90601/10000；端界 R_A、R_B 精确。
2. **C2 窗映射**：两支 (γ, δ) 网格 400×400 上「落入认证盒」零违例
   （A 支 `th := γ+δ ∈ [2α₀, β₀]`、`cw := γ ∈ [α₀, θ−α₀]`；B 支
   `th := δ`、`cw := γ′`、内隙 `δ − γ′ ≥ α₀` 即盒条件）。
3. **C3 全环数值面**：六点全配置（高度、fan 半空间全读、15 对封底、
   7 封顶、annulus 全范数）随机 20000 样本 + 坐标下降：不可行（最优残差
   0.269 > 0）；直接三角形子系统扫描（两支）：最小残差 0.0419 > 0；
   钉符号蕴涵（读 ≥ 0 + t > 0 ⟹ `azim ≥ π`）在 1501 个 fan 相容样本上
   零反例；机构单元校验（零锚正六边形 + 植入违例三类）全过。
   **诚实口径**：形式证明 = Lean 件本体（由已编译 standard-three 件复合
   而成，axcheck 即证明）；python 证书是余量仪表与约束抽取的健全性网，
   不是形式证明的组成部分。另如实记档：去对角封顶的松弛面**同样**数值
   不可行（fan 刚性极强，与 W3c 情形 A 的级联杀一致）——故控制实验改为
   「零锚 + 植入违例」的机构校验口径。

## 4. 合龙形与装配须知（给总装；本波未动树，纯插入）

* **槽消费位**：`pm12HrootTree_p35` 的 `hG6k6d2` 槽调用位 :8227（d=2 支，
  u = vv a6、w = vv (a6+2)，槽 witness 两选一 `vv (a6+1)` / `vv (a6+3)`）
  与 :8332（d=4 支，w = vv (a6+4)，witness `vv (a6+5)` = 反读指标下的
  「u 后继」）。情形 B = **witness = `vv (a+3)`（w 的后继）离面**。
* **情形 B 叶（本件）装配**：树内 `by_cases hx1P : vv (a+1) ⬝ ax = 0` 取
  正支后，`obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU
  (a+3)`，`t3 > 0` 由 `hx3P : x3 ⬝ ax ≠ 0` + `ht3 ≥ 0`；两条镖读 =
  `pmCrossGeDart_p35 hscs hper hinj hE hFF hfan (a+2) u hu_range` 与
  `… (a+2) y1 hy1_range`（u = vv a6、y1 = vv (a6+1) 均 ∈ range）；弦窗：
  对角 `hdist/hdiagUW`（rw [← hu6, ← hw6]）、边 `pm12EdgeGe2/LeCstab`
  （a6、a6+1 两跳），y1 ≠ 0 = `pm12Ne0_p35 hBB (a6+1)`，y1 ⊥ ax = hx1P。
  然后 `exact pm12w3c2CornerY1_p35 …`。
* **d=4 位**：同件在指标重标 j := q % 6（u′ := vv j、w′ := vv (j+2)、
  y1′ := vv (j+1)、x3′ := vv (j+3) = vv (a6+7) = vv (a6+1)）下消费该位
  `Or.inl`（`vv (p%6+1)`）离面支；轴 ax 不变（镖半空间读数与方位链
  对轴取法不敏感——本件前提全部逐字来自重标后的环事实）。
* **槽面余下的义务（诚实）**：情形 A 叶（witness `vv (a+1)` 离面；W3c §2
  有杀法草图：SlotKill / v5-镖链 / PairRefine 三层，**零代码**）与
  「双 witness 皆面内」支（此时槽前提不可用，需另一杀形）仍开；W3c §3
  的 y1-高支草图同样零代码。本波不动 `pm12HrootTree_p35`（陈述冻结逐字）。
* **与已闭波次的接位**：k6d3 支的三层 by_cases 树（R-A 大弧支 → W4a
  `pm12daG5DeepK6_p35`；双深支 → w5rbc `pm12w5rbcBothDeep_p35`；基座件 10
  `pm12w2bG5sub4720K6_p35`）收 `hG5sub4720` 槽，与本件的 `hG6k6d2` 槽互不
  相接（不同槽、不同消费位）；k6d2 支的树手术（情形 A 叶 + 双面内支 +
  本件）之后 `hG6k6d2` 方可全额退役，随后是编排者的 hFeed 缺陷槽撤换与
  总装到根。

## 5. 编译与验收账（EV32）

* **截断探针 2 轮**（= 基座 :1–11737 + kit + 命名空间内 2 条 `#print axioms`
  + `end Kepler.Text`，11,878 行）：轮 0 两错（`pm12w3bChainLe_p35` 的
  hx2 槽传了反向方位 ≠0（`azim w u ≠ 0` vs 需 `azim u w ≠ 0`；B 支同型）——
  非环境坑、纯参数次序；补 `huwne/hywne` 两件后）轮 1（= probe1.log）
  **EXIT=0 / 0 error**，新件 standard-three（probe.log 尾两行）。
* **全文件直译 1/2**：`logfull-w3c2.log` **EXIT=0 / 0 error**（38,766 行）。
* **全文件 axcheck 孪生 2/2**：`axioms.log`（axfull.lean = patched + 命名
  空间内 5 条 `#print`，38,772 行）EXIT=0 / **0 error**：新件
  `pm12w3c2CornerY1_p35` = **standard-three `[propext, choice, Quot.sound]`
  零 sorryAx**；消费件 `pm12w4cb2TriChordFull_p35` / `pm12w4cb2JointX_p35` /
  `pm12w4cTriChordSqueeze_p35` 同 standard-three；根 `pmPlaneCrowding_p35`
  仍 sorryAx（未动）。b2 车道的孪生尾部教训已执行（`#print` 放
  `end Kepler.Text` 之前）。
* sorry 计数 1→1：唯一 `declaration uses sorry` 警告 :12259 = 基座 :12124
  + 135 平移 ✓；根 sorry :12322 = :12187 + 135 ✓。
* sorryAx 集合与 b2 基线逐条相同（仅文件名 mangle 前缀不同，diff 空）。
* diff 自检：纯插入（`^-` 行 0）+ 三段构造校验（前缀 :1–11737 IDENT /
  kit 逐字 / 后缀 IDENT）+ 沙箱 `git apply --check` OK + apply 后
  `cmp` 与 `pm12w3c2_patched.lean` **IDENTICAL** ✓。
* 禁词扫描：kit 零 sorry / admit / native_decide / open Classical ✓；
  主仓 tracked 零改动（porcelain 空）✓。

## 6. 诚实边界（余留欠条，逐条）

1. **`hG6k6d2` 槽未全额退役**：本件闭的是槽 witness 双选之一的情形 B 叶
   （且 y1 面内）。情形 A 叶、双 witness 面内支、情形 B 的 y1-高支（W3c §3
   草图级）均未编译——按工单范围（情形 B y1 面内支）交付。
2. **「四子情形」的口径**：工单定尺的 4 个 v4/v5 高度子情形在本件中
   **不被读取**（塌缩为零子情形）——这是执行期的诚实再定尺，不是漏做；
   证书 C3 的全环扫描在 v4/v5 完全自由下确认不可行。
3. **「镜像证书」的口径**：b2 §4 预言第二枝需 ~200 行镜像证书 + 证书轮；
   执行发现镜像支恰是既有无条件件的镜像实例化（零新数值、零证书轮）——
   与 W4a（N0/N2/N3 被超越）、w5rbc（区间树被超越）、b2（√-形界被全有理化
   路线超越）同型的第四次超越。工单的「第一枝边窗省一半装配」估计仍保守：
   实际两支合计仅 ~90 行体。
4. **证书的数值面**：C3 的全环/三角形扫描是网格 + 局部搜索的启发式健全性
   网；最小残差 0.0419（三角形子系统）与 0.269（全环）不是形式常数。
   形式内容 = Lean 复合件本体。
5. **根未动**：`pmPlaneCrowding_p35` 陈述与 sorry 逐字未动；总装（k6d2 树
   手术 + hFeed 撤换 + 根闭）归编排者/后续总装波。

## 7. 预算自报（2×）

- 工具调用 ≈ **33**（读档 10、证书 5（写 1 + 跑 4 轮修锚点/采样 bug）、
  探针 3 轮编译、全文件 2 轮、写改 8、交付校验 5）——120 限内；未满 60，
  无中途简报节点（四子情形 + 镜像支的结论已随 §0/§2 提前定案）。
- 墙钟 ≈ **95 min**（预算 2.5h 内）。编译轮次：截断探针 2 + 全文件直译
  1 + axcheck 孪生 1 = 4 轮（全文件配额 2/2 恰用满）；证书轮 4
  （首版窗口映射/锚点/采样区间 bug 修正后全绿 GO）。
- 中途简报点未触发（< 60 调用）；证书结论提前录档于 §0/§2/§3。
