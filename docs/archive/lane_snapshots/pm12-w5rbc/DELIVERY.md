# DELIVERY — pm12-w5rbc（pmPlaneCrowding 终局：深轴 R-B/C 双弧深第二波闭）

日期：2026-10-28。仓 ~/repos/kepler-conjecture-lean4（**主仓零改动**，只读）。
工作副本 = /tmp/lane_pm12w5rbc/LA35.lean（**基线 = $S/pm12-integ-w0/pm12_fullstack.lean，
37,537 行**，编排者编译 0 错、唯一 sorry = 根 :11030）＋本车道 kit **140 行纯插入**
（:10977 之后、`pmPlaneCrowding` docstring 之前）＝ **LA35.w5rbc.lean 37,677 行**。

## 0. 一句话结论

**R-B/C（双弧都深：9 原始 / 7 σ-轨道）在 `hFeed` 槽形面上全灭**，且所用杀法比 recon
第二波设计**省一个量级**：**互补 π 界钉杀**——recon 拟新建的证书前置区间树（锚带/
死带/同锚跳弦对比，200–450 行、风险开放）整体被**超越**（W4a 先例的重演）：`hFeed`
槽逐字携带每对相邻投影的**互补 π 界**，两向 π 界经 `azim_compl` 把一条有向方位钉死到
`{0, π}`（同射线或对径线）——**三个 y 弧钉 + 链式律**把 `azim u w` 读成三个 `{0, π}` 项
之和，`azim u w < 2π` 只余 `{0, π}`，两支同过 W3a 射线距离反证器毙命（精确有理裕度：
同射 `13/25 < 2`（裕 `37/25`）、对径 `4 > 301/100`（裕 `99/100`））。**零新常数、零窗
口算术、零 mod-2π 落位簿记**；喂料面缩到 **8 项**（recon 假设要全 20 项）；新件 2 件
共 140 行；证书先行通过（§2）。

## 1. 产物（本目录 + /tmp/lane_pm12w5rbc 终态）

- `kit-w5rbc.diff` — 纯插入 patch（头 `--- ~/repos/kepler-conjecture-lean4/lean/Kepler/Text/LocalAuto35.lean`
  / `+++ pm12w5rbc.patched.lean`，基线 = pm12_fullstack 37,537 行；单 hunk
  `@@ -10975,6 +10975,146 @@`，140 行全 `+`）；/tmp 沙箱 `git apply --check` OK ＋
  apply 后 `cmp` 对 LA35.w5rbc.lean **IDENTICAL**。
- `axioms.log` — axcheck 全文件孪生（LA35.w5rbc.lean + 8 条 `#print axioms`）EXIT=0：
  2 新件 + 5 栈内消费件全部 **standard-three** `[propext, Classical.choice, Quot.sound]`
  零 sorryAx；根 `pmPlaneCrowding_p35` 仍 sorryAx（未动）。
- `probe1.log`（log1）— 截断探针（:1–10977 + kit + `end Kepler.Text`，11,119 行）
  **1 轮 EXIT=0 / 0 error**。
- `logfull` — **全文件直译 1 轮 EXIT=0 / 0 error**（37,677 行）。
- `logbase` — pristine 基线诊断轮（EXIT=0 / 0 error——**本轮基座无 W4a 期漂移**）。
- `cert_pin.py` / `cert_pin.txt` — 证书脚本与输出（§2，可复跑）；
  `cert_rbc.py` / `cert2.py` / `cert3.py` — 简化面（仅前向帧）可行性搜索情报（§5.2）。
- `/tmp/lane_pm12w5rbc/`：`LA35.w5rbc.lean`（终态）、`axfull.lean`（axcheck 孪生）、
  `probe.lean`（截断孪生）、`kit5rbc.lean`（kit 本体）。

## 2. 证书（任务 1，先行，通过）

**钉后系统在 R-B/C 全 7 σ-轨道上严格空**（`cert_pin.py`，可复跑）：

1. **C1 精确有理裕度（区间算术，轨道无关）**：钉杀把四投影全部钉到 u/w 两线
   （`azim u y1' ∈ {0,π}`、`azim y2' w ∈ {0,π}`、`azim w z1' ∈ {0,π}`、
   `azim z2' u ∈ {0,π}`），链式律力 `azim u w ∈ {0, π}`。对角带 `dist u w ∈ [2, cstab]`
   在两支下严格分离：
   - 同射支（D = 0）：`dist u w = |‖u‖ − ‖w‖| ≤ 63/25 − 2 = 13/25 ≈ 0.52 < 2`，
     裕度 **37/25 ≈ 1.48**；
   - 对径支（D = π）：`dist u w = ‖u‖ + ‖w‖ ≥ 4 > 301/100`，裕度 **99/100 ≈ 0.99**。
   两裕度均为分数精确值（Lean 内 `pm12w3aRayDistFalse_p35` 的 nlinarith 逐字覆盖）。
2. **C2 钉后构型空间扫描**：四投影钉在锚线（方位 ∈ {0, π, D, D⊕π}）+ 全弦面
   （15 对 ≥ 2、6 连弦 ≤ 2h0、对角 ∈ [2, cstab]）+ 环带 + 高度 ≥ 0：4 cross-pair +
   三元 + 四元轨道在 D = 0 与 D = π 全部无解（最近违距 ≤ 0.0002，见 `cert_pin.txt`）。
3. **轨道无关性**：钉代数只消费相邻对的 π 界与 y 弧序——不读任何投影范数，
   9 原始情形 / 7 σ-轨道共用同一矛盾；证书因此一张表覆盖全部。

**GO 裁定**：证书通过，进入闭证（§3）。

## 3. 闭法 + 新件清单（2 件全 private `_p35`，140 行纯插入）

| # | 件名 | 陈述要点 |
|---|---|---|
| N0 | `pm12w5rbcPin_p35` | **互补 π 界钉**：两 ⊥ 非零点的两向有向方位都 ≤ π ⟹ 有向方位 ∈ `{0, π}`。体 = `azim_compl` + 零分裂 + linarith（~22 行） |
| N1 | `pm12w5rbcBothDeep_p35` | **THE 双深槽闭合件**：W2b 件 10 消费形——四 ⊥ + hNe + hU/hW + u/w 环带 + ed/hdg——四环带钳位换成双深析取 `hdeep : (¬2≤‖y1'‖ ∨ ¬2≤‖y2'‖) ∧ (¬2≤‖z1'‖ ∨ ¬2≤‖z2'‖)`，喂料缩到 **8 项**（链序 g1 g2；钉对 gp1+tp3、gp2+tp2、gp3+tp1）。结论 = `hG5sub4720` 五选一析取**逐字**。体 = exfalso + 三钉 + `pmOrthoArcChain3_p35` 链 + 8 分支（`{0,π}`³ 求和 < 2π 只余 0/π，其余 linarith 毙）+ `pm12w3aRayDistFalse_p35` |

**逐支闭法**（8 分支全表）：`ha hb hc ∈ {0, π}³`，`D = ha + hb + hc`：
- (0,0,0) → D = 0 → RayDistFalse 同射支；
- 恰一个 π（3 支）→ D = π → RayDistFalse 对径支；
- 两个 π（3 支）→ D = 2π，与 `azim_lt_two_pi` linarith 矛盾；
- 三个 π → D = 3π > 2π，linarith（Real.pi_pos）矛盾。

**未消费面（诚实瘦身）**：lift 表示（t1/t2/s1/s2）、六连弦帽 e1..f3、跳弦地板、
中间点环带、高度 ≥ 0、喂料其余 12 项（h1 h2 u1a u2a t1a t2a 与 hq1-3/up1-3）一概
不欠——**z 弧镜像（hq1/up3、hq2/up2、hq3/up1 + 序 h1 h2/u1a u2a ⟹ azim w u ∈ {0,π}）
是冗余第二覆盖，本件不取**。`hdeep` 为槽形前提（总装 by_cases 条件）但体不消费
（`obtain ⟨-, -⟩ := hdeep` 显式消化，无 linter 噪声外影响）。

**总装行（编排者，与 W2b §3 / W4a §3 同门）**：在 k6d3 支（patched :8405 邻域）的
by_cases 树最外层再劈双深支：

```lean
by_cases harc : (2:ℝ) ≤ ‖z1'‖ ∧ (2:ℝ) ≤ ‖z2'‖ ∨ (2:ℝ) ≤ ‖y1'‖ ∧ (2:ℝ) ≤ ‖y2'‖
· -- 大弧支：W4a pm12daG5DeepK6_p35（hbig := harc）
· -- 双深支：hdeep := ⟨⟨…⟩, ⟨…⟩⟩（对每弧 by_cases 取 ¬2≤ 哪个投影）
  exact pm12w5rbcBothDeep_p35 hax0 (hvne a6) (hvne (a6+3)) hy1o hy2o hz1o hz2o
    hNe (by rw [← hu6]; exact hUax) (by rw [← hw6]; exact hWax)
    (hann a6).1 (hann a6).2 (hann (a6+3)).1 (hann (a6+3)).2 hduw66 hdg66
    hdeep (by rw [← hu6]; exact g1) (by rw [← hu6, ← hw6]; exact g2)
    (by rw [← hu6]; exact gp1) gp2 (by rw [← hw6]; exact gp3)
    (by rw [← hw6]; exact tp1) tp2 (by rw [← hu6]; exact tp3)
```

（W2b `g2all` → 件 10；`harc` → W4a N5；双深 → 本件——三层恰好铺满整个槽面，
`hG5sub4720` 槽在 k6d3 支**全额退役**。）

## 4. 编译与验收账

- 截断探针 1 轮：11,119 行 **EXIT=0 / 0 error**（新件一次通过，零返工）。
- 全文件直译 1 轮：LA35.w5rbc.lean 37,677 行 **EXIT=0 / 0 error**。
- pristine 基线诊断 1 轮：EXIT=0 / 0 error（基座零漂移，本波无 W4a §5 类问题）。
- sorry census：**1 → 1**（根 :11030 → :11170，+140 平移；`declaration uses sorry`
  唯一根；两 log 的 sorryAx `#print` 输出集合逐条相同）。
- axcheck 全文件孪生：EXIT=0；`pm12w5rbcPin_p35` / `pm12w5rbcBothDeep_p35` 与
  `pmOrthoArcChain3_p35` / `pmAxisOrthoNC_p35` / `pm12w3aRayDistFalse_p35` /
  `pm12w2bG5sub4720K6_p35` / `pm12daG5DeepK6_p35` 全部 standard-three；
  根 `pmPlaneCrowding_p35` 仍 sorryAx。
- diff：纯插入单 hunk（`@@ -10975,6 +10975,146 @@`），沙箱 `git apply --check` OK +
  round-trip `cmp` IDENTICAL；`pmPlaneCrowding_p35` / `pm12HrootTree_p35` / 全部既有
  件逐字未动。
- 禁词扫描 clean：新件零 sorry / admit / native_decide / `open Classical`。
- 主仓 tracked 零改动；零 lake 子命令；未触 `.lake/`；未写 `/tmp/lfainteg/`、
  `/tmp/pm12_oleans`。
- 新件区域仅余 2 条 linter warning（`hz1o`/`hz2o` 槽形载体未引用——与全栈 323 条
  warning 惯例一致，非 error）。

## 5. 诚实边界（余留欠条，逐条）

1. **喂料方向豁免照旧（R2 门）**：本件消费的 8 项全部是 `hFeed` 槽（
   `pm12HrootTree_p35` :7842–7866）逐字项。W3a 已证该 20 项槽自相矛盾（τ/στ 组
   写反）；本件不依赖该矛盾的全量（只用 8 项的钉代数），但**若未来喂料车道把 τ/στ
   组改向重供**，g1/g2/gp1-3（前向）与 tp1-3（反向 π 界）是否同真须由该车道裁定——
   本件的义务面与 W2b/W4a 同口径，不由本车道偿还。
2. **若喂料改为“仅前向”的最小面**：双深带的窗口型杀法（recon §5 原案）仍开。
   本波简化面情报（`cert2.py`/`cert3.py`，供未来车道起点）：**在“全弦面（15 对 ≥ 2 +
   6 连弦 ∈ [2, 2h0] + 对角带）+ 环带 + 高度 ≥ 0 + 仅前向 10 项”上**，数十万样本级
   搜索在**全部深型（含单深 R-A 与全环带 R-A'）都无解**——即 recon 的 R-B/C 窗口
   程序若重启，很可能连 R-A 都能被“跳弦地板 + 环带”简化面杀掉（recon 的“arcBigKill
   哑火”结论只在**无跳弦/无环带**的件 10 贫面上成立；关键新工具：**单盒窗口**
   `cos Δ ∈ [(ν²−1469/625)/(2νρ), (ν²+1469/625)/(2νρ)]` 由弦带两端 + 环带直接给出，
   深投影照样吃，步窗均匀包络 ≤ arccos(1031/6300) ≈ 80.58°、≥ arccos(2719/3150) ≈
   30.33°）。注意 W3a 的判词（槽 τ/στ 写反）意味着该最小面与真实构型的对应关系
   本身待喂料车道定夺。
3. **hG6k5 / hG6k6d2 / hR3axis / hFeed 槽本体**：`pm12HrootTree_p35` 的其余三槽
   逐字未动（冻结义务）；本件只是把 `hG5sub4720` 在 k6d3 支的最后一个未闭区兑现。
4. **根 sorry 未动**：census 1→1；总装（把三层 by_cases 树接进 `pm12K6Arc3_p35`
   消费位）归编排者/后续总装波。

## 6. 纪律账

- 工作副本 /tmp/lane_pm12w5rbc（自建）；交付本目录；主仓 tracked 零改动。
- 探针：`cd /tmp/lane_pm12w5rbc && script -q log nice -n 19 env LEAN_PATH=$(cat
  /tmp/leanpath.txt) lean -M 16000 … < /dev/null > /dev/null 2>&1`，单进程串行，
  读 `tr -d '\r'`。编译轮次：截断 1 + 全文件 1 + 基线诊断 1 + axcheck 孪生 1 = 4 轮
  （**全文件直译 1/2 配额**，第 2 轮按快照惯例为 axcheck 孪生）。
- 证书在写 Lean 之前完成并通过（no-go 门槛纪律）；证书脚本/输出随件交付可复跑。

## 7. 工具调用自报（2×）

- 会话工具调用 ≈ **30**（读仓/快照 9、数值证书 4 轮、探针编译 4 轮、写改 5、
  diff/校验/交付 8），预算 110 内；未满 55 故无中途简报节点。墙钟 ≈ 85 min，
  预算 120 min 内。
- 编译轮次 4（全文件直译 1/2；axcheck 孪生 1/2）；数值证书轮 4（cert_rbc →
  cert2 → cert3（含搜索器自检与约束诊断）→ cert_pin 终版）。
