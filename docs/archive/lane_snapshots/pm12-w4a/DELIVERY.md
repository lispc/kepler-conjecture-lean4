# DELIVERY — pm12-w4a（pmPlaneCrowding 终局：深轴 R-A（单弧深 6 情形）闭）

日期：2026-10-28。仓 ~/repos/kepler-conjecture-lean4（**主仓零改动**，只读）。
工作副本 = /tmp/lane_pm12w4a/LA35.lean（base v3，37,071 行）＋本车道 kit **194 行纯插入**
（base :10783 之后、`pmPlaneCrowding` docstring :10784 之前）＝ **LA35.w4a.lean 37,265 行**。

## 0. 一句话结论

**R-A（单弧深：`{z1',z2'}` 或 `{y1',y2'}` 落 (0,2)、另一弧任意深）全灭**，且所用杀法
比 recon 设计**更省**：**双帧大弧夹杀**——把 recon 拟新建的 N0（δ' 新常数）/N2（两向
步窗）/N3（跳弦地板）整体**超越掉**（见 §2 重推记录：N2 的 δ' 近侧地板数值上不成立），
新常数面降到 **零**、最小裕度升到 **28.08°**（recon 预算的 6.12° 的 4.6 倍）。纯插入、
零 sorry、新件零新假设类目（喂料与 W2b 同一扇 R2 门，只是多用 hFeed 里同一大弧的
反向 5 项）。

## 1. 产物（本目录 + /tmp/lane_pm12w4a 终态）

- `kit-w4a.diff` — 纯插入 patch（头 `--- ~/repos/kepler-conjecture-lean4/lean/Kepler/Text/LocalAuto35.lean`
  / `+++ pm12w4a.patched.lean`，基线 = base v3 37,071 行）；/tmp 沙箱 `git apply --check` OK
  ＋ apply 后 `cmp` 对 LA35.w4a.lean **IDENTICAL**（注：git 解析自定义 label 需沙箱内
  存在同名 preimage 孪生，测试方法与结果见 §5）。
- `axioms.log` — 双孪生：净版（:1–10783+kit+end，EXIT=0，10 条 `#print axioms` 全
  standard-three 零 sorryAx）＋全文件版（3 新件仍 standard-three、根 `pmPlaneCrowding_p35`
  仍 sorryAx = 根 sorry 未动）。
- `probe1.log` / `logax` / `logfull` / `logbase` / `logaxfull` — 各编译轮原始日志
  （logbase = pristine base v3 诊断轮，logfull = 打件后全文件轮）。
- `margins-w4a.py` / `margins-w4a.txt` — 裕度数值记录（可复跑）。
- `/tmp/lane_pm12w4a/`：`LA35.w4a.lean`（终态）、`axcheck.lean`（净版孪生）、
  `axfull.lean`（全文件孪生）、`kit4a.lean`（kit 本体）。

## 2. 方案命门重推记录（N2/N3 hπ-独立性）——诚实口径，路线被超越

按工单要求执行前先重推 recon §4 的 N2。结论：**N2 的 δ' 近侧地板不成立**，但 R-A
不需要它——存在更优路线。逐条：

1. **recon 的 δ' = arccos(3969/5000) 两向步窗数值上假**。近侧推导链（dist(P,Q) ≥ 2、
   Δh² ≤ (2h0)²−4、dist2D² ≥ 8(1−cos)）在**非对称范数**处漏了系数：诚实最优（即便
   白送 pm8 半空间高度同号前提）时 max cos = (max(ρ1,ρ2)²+(2h0)²−4)/(2ρ1ρ2)，在
   (ρ1,ρ2) = (2, 2h0) 处 = **2719/3150 ≈ 0.8632 > 3969/5000 = 0.7938**，即真实下地板
   只有 arccos(2719/3150) ≈ **30.33°**（(2,2) 处才贴 37.458°）。若无半空间前提
   （Δh² ≤ 2[(2h0)²−4] ≈ 4.70 > 4）地板**完全消失**（同方位异高对 dist ≥ 2 可行）。
   recon 的四分支 6.12° 裕度建立在假地板上——硬凑无意义。
2. **但 recon 低估了前提面**：hFeed 槽（pm12HrootTree_p35 :7842–7866）除 W2b 件消费的
   10 项（g1 g2 gp1-3 = y 弧 u 帧；h1 h2 hq1-3 = z 弧 w 帧）外，还逐字携带**反向帧**
   10 项：t1a/t2a/tp1-3（y 弧 w 帧：`azim w y2' ≤ azim w y1' ≤ azim w u`＋3π界）与
   u1a/u2a/up1-3（z 弧 u 帧：`azim u z2' ≤ azim u z1' ≤ azim u w`＋3π界）。
3. **由此 R-A 塌缩成双帧 ArcBigKill**：把 W2b 的大弧机器（`pm12w2bMidArcFarK6_p35` +
   `pm12w2bArcBigKillK6_p35`，纯远窗、只吃帽不吃地板）对**同一条大弧读两帧**：
   - u 帧（z 大弧按 u→z2'→z1'→w 读，链＝u1a/u2a＋up2，三远窗吃 f3/f2/f1 帽、π 界 up1-3）
     ⟹ `azim u w ≤ 3φ`，即 `azim u w + β < 2π`；
   - w 帧（同弧 w→z1'→z2'→u 读，即 W2b kb2 原样）⟹ `azim w u + β < 2π`；
   - `azim_compl`（if_neg：`azim w u ≠ 0`，栈内 `pmOrthoTriAzimNe0_p35` 吃对径弦 ≥2）
     把两式接到同一条 `azim u w` 上；far-split（`pmOrthoTriFarSplit_p35`，吃 ed ≤ cstab）
     只剩 `azim u w ∈ [β, 2π−β]`；而栈内常数件 `pm12w2bPhiCapsK6_p35` 给
     cos(3φ) ≤ −1/2 < −10601/80000 = cos β ⟹ **3φ + β < 2π（28.0845°）**，区间空 ⟹ False。
   - **hπ-独立性问题的最终形态**：两向窗/π 分支完全不需要——所有 π 前提来自喂料，
     只经标准远窗消费（与 W2b 逐字同构）；唯一的 if-分裂是 `azim_compl` 一处
     （W2b squeeze 同款 if_neg，零 mod-2π 落位簿记）。
4. **裕度**：两个分支同一不等式 3φ+β < 2π，两侧裕度均为 **28.0845°**（234.30 vs
   262.39；125.70 vs 97.61）。
5. N3（跳弦地板）不需要：栈内 `pmOrthoStepGeA_p35`/`pmAzimOrthoGapGe_p35` 已是
   两向跳弦地板，本路线未消费；N0（δ' 常数件）无物可证——**新常数面 = 零**。

## 3. 新件清单（3 件全 private `_p35`，194 行纯插入；recon 六件制的 N0/N2/N3 被超越）

| # | 件名 | 陈述要点 |
|---|---|---|
| N1 | `pm12daNearWedgeK6_p35` | **近楔钉（前向帧 ≥2 形）**：弧 s→p→q→t（s,t 面内环带、p',q' ⊥ 且 ≥2）＋三连弦 ≤2h0＋前向 5 项喂料（序 2＋π 界 3）⟹ `azim s t + β < 2π`。体 = MidArcFar + ArcBigKill（W2b kb 原样抽出，y 侧零假设） |
| N4 | `pm12daArcSandwich_p35` | **THE 单弧双帧夹杀**：N1 前提＋反向 5 项（t 帧序/π 界）＋对径（ed ≤ cstab、hdg ≥ 2）⟹ False。体 = kbF（N1）+ capB/kbB（反向 MidArcFar+ArcBigKill）+ azim_compl if_neg + far-split + 2×linarith |
| N5 | `pm12daG5DeepK6_p35` | **槽形封顶**：前提 = W2b 件 10 面**逐字**，唯四钳位换 `hbig : (2 ≤ ‖z1'‖ ∧ 2 ≤ ‖z2'‖) ∨ (2 ≤ ‖y1'‖ ∧ 2 ≤ ‖y2'‖)`（另一弧可深），喂料扩到 20 项 hFeed 全形（多吃的 10 项 = 同弧反向帧）；结论 = hG5sub4720 五选一析取**逐字**。体 = exfalso + N4 按大弧二择一实例化（z 例 s:=w/t:=u，y 例 s:=u/t:=w，喂料位逐字对照） |

总装行（编排者，与 W2b §3 的 by_cases g2all 同门）：在 :8266 深轴残差支外再劈
`by_cases harc : (2:ℝ) ≤ ‖z1'‖ ∧ (2:ℝ) ≤ ‖z2'‖ ∨ (2:ℝ) ≤ ‖y1'‖ ∧ (2:ℝ) ≤ ‖y2'‖`，
大弧支喂 `pm12daG5DeepK6_p35`（前提逐字 = 该处 hFeed 20 项解构 + hann(u,w) + eA..eF
平移 + hduw66/hdg66 + pm12ProjWit 表示 + hNe + h⊥×4 + hU hW），双深支留 pm12-da-w2。
exact 实例化面与 W2b 件 10 的调用位逐字同构（仅 hbig 换四钳位、解构多取 10 名）。

## 4. 编译与验收账

- 探针：截断副本（:1–10783 + kit + `end Kepler.Text` = 10,979 行）**2 轮**（第 1 轮
  1 处 ed/hdg dist_comm 方向错，修后）**EXIT=0 / 0 error**。
- 全文件直译 1 轮：LA35.w4a.lean EXIT=1，**14 error——全部为基座自身漂移**（见 §5），
  与 pristine base v3 同轮编译的 14 error **逐条相同（仅 +194 行偏移，diff 为空）**；
  本 kit 引入 **0 error**。sorry census：tactic 级 1→1（:10899 → :11093，根未动）；
  新件零 sorry/admit/native_decide/`open Classical`（禁词扫描 clean）。
- 净版 axcheck 孪生：EXIT=0，10 件（3 新 + 7 栈内消费件）全
  `[propext, Classical.choice, Quot.sound]`。
- 全文件 axcheck 孪生：3 新件仍 standard-three；`pmPlaneCrowding_p35` 仍 sorryAx。
- diff：纯插入（`@@ -10781,6 +10781,200 @@` 单 hunk，前缀/后缀逐字不动，round-trip
  cmp IDENTICAL）；`pmPlaneCrowding_p35` 与全部既有件陈述逐字未动。
- 主仓 tracked 零改动；零 lake 子命令；未触 `.lake/`；未写 `/tmp/lfainteg/`。

## 5. 基座漂移警报（必须上报编排者——非本车道可修）

**base v3（/tmp/lane_pm12w4c 放置 11-01 16:22）在现行探针环境下不零错**：pristine
base 全文件 = 14 error，集中在 eq4-w3 段（`lfUniqueFirst_p35` 等 :14932/:15083/
:17085/:17457/:20372/:23928/:27475 邻域）。原因与时序证据：

- 主仓 commit **f79af016（落地#1/EV30，2026-11-01 16:59:31）** 给 `LocalFan` 定义加了
  2-正则合取支（α2）并 lake rebuild——`LocalAuto1.olean` 17:01、`LocalAuto35.olean`
  17:03，**晚于 base v3 放置（16:22）**；编排者的「0 错」编译只能发生在这之前。
- 现行 oleans 是**后 α2**（LocalFan 六参形态），而 base v3 内 eq4-w3 段还是**前 α2**
  写法：`obtain ⟨hF, x, hx, hFF, hdih⟩ := hfan`（五参）——主仓现行 LocalAuto35.lean
  同函数处已是 `⟨hF, x, hx, hFF, hdih, -⟩`（六参，:11589 邻域 diff 实证）。
- 连带效应：全文件孪生里 `SUM_AZIM_EQ_ANGLE_EQ4_p35` 等出现 sorryAx——同为该漂移的
  error-sorry 占位（净版孪生中不含这些件；W4a kit 不消费它们）。
- **本车道不动基座**（冻结义务）：修复须由编排者把 base v3 rebase 到 f79af016 之后的
  主仓 LocalAuto35.lean（34,027 行）＋pm12 kit。**kit-w4a.diff 是纯插入、与 rebase 无
  冲突**（插入点在 pmPlaneCrowding docstring 前，w4a 三件只依赖 W1/W2b/W3 件与栈内
  引理，不依赖 eq4-w3 段；净版探针 EXIT=0 即证）。

## 6. 诚实边界（余留欠条，逐条）

1. **R-B/C（双弧都深，9 原始情形）未动**：`hbig` 双支都不满足时 N5 不适用——那是
   pm12-da-w2（第二波）的范围，本波喂它一个更干净的局面（R-A 死后槽形只剩纯双深）。
2. **喂料义务（R2 门，与 W2b 同质）**：N5 消费大弧**两个方向**各 5 项（合计 10 项/
   大弧，从 hFeed 20 项解构）。反向 5 项（t1a/t2a/tp1-3、u1a/u2a/up1-3）是 hFeed
   槽既有形状，不由本车道偿还；喂料来源归 R2/喂料车道（W2b 义务面口径原样）。
3. **hR3axis（R3）**：`≠ 0` 仍显式；深点投影 ≠0 由槽形 hNe 前提带入（与 W2b 同口径）。
4. recon 工单的「N0–N5 六件」交付为「N1/N4/N5 三件」：N0 无物可证（零新常数）、
   N2 被证伪（§2.1）、N3 未消费（栈内已有两向跳弦地板）。**这是重推后的诚实裁定，
   不是欠账**；若编排者坚持 N2 形态，唯一诚实版本是 δ''=arccos(2719/3150)＋半空间
   前提（且仅覆盖含面内端点的对），但它在 R-A 里没有消费者。
5. 全文件验收以「漂移前后 error 集合逐条相同」口径交付（§4/§5）；净版探针
   （覆盖 W1/W2b/W2a/W3a/b/c 全部 kit 与全部本波依赖）EXIT=0 是本 kit 正确性的
   编译证据。

## 7. 工具调用自报（2×）

- 会话工具调用 ≈ **29**（读仓/快照 12、编译 6 轮、文件写改 6、校验/diff 5），
  预算 110 内；未满 55 故无中途简报节点。墙钟 ≈ 80 min，预算 120 min 内。
- 编译轮次：截断探针 2 + 全文件 1 + pristine 诊断 1 + 净版孪生 1 + 全文件孪生 1
  = 6 轮（全文件直译 1/2 按快照惯例，第 2 轮为 axcheck 孪生）。
