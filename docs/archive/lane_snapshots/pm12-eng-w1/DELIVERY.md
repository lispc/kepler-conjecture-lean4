# DELIVERY — pm12-eng-w1（pmPlaneCrowding 进攻 Wave 1：工程主体）

日期：2026-10-28。仓：~/repos/kepler-conjecture-lean4（**主仓 tracked 零改动**，
git 干净）。工作副本 = HEAD 的 `lean/Kepler/Text/LocalAuto35.lean`（16,756 行）＋本车道
kit 869 行插入于 ：7467 之后（原 ：7468 docstring 之前）＝ **LA35.new.lean 17,627 行**。
插入点与编排者并行落仓插位点（:14768）无冲突，将来机械合并。

## 1. 产物（本目录 + /tmp/lane_pm12w1 终态）

- `LA35.new.lean` — 全文件终态（HEAD ＋ kit）。
- `probe.log` — **全文件直译 1 轮 EXIT=0 / 0 error**（`LEAN_PATH=$(cat /tmp/leanpath.txt)`
  `nice -n 19 lean -M 16000`，单进程串行）；`probe_trunc.log` — 截断探针最后一轮
  （7,467＋869 行）EXIT=0。
- `axioms.log` — axcheck 孪生（全文件＋13 条 `#print axioms`）EXIT=0，**13 件全部
  standard-three**：`[propext, Classical.choice, Quot.sound]`（`pm12Mod4Add4/Sub3/DiagGap`
  仅 `[propext]`/`[propext, Quot.sound]`）。零 sorryAx。
- `kit-pm12.diff` — 对 HEAD 副本的 patch；**回补 round-trip `cmp` IDENTICAL**。
- 终态探针：`/tmp/lane_pm12w1/LA35.new.lean`、`LA35.ax.lean`（axcheck 孪生）、`kit.lean`。

## 2. 新件清单（13 件：12 private `_p35` ＋ 1 public 总装件，全部零 sorry）

行区间 = LA35.new.lean（kit 块 :7468–8336）。

| # | 件名 | 行 | 签名（要点） |
|---|---|---|---|
| 1 | `pm12SpanDotCross_p35` | 7499 | `(hu : u - 0 = c•(a-0)+d•(b-0)) : (u:Fin3→ℝ) ⬝ᵥ crossProduct a b = 0`（G1a，dot_self_cross/dot_cross_self＋pmDotAddL/SmulL） |
| 2 | `pm12Annulus_p35` | 7514 | `(hBB)(i) : 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2*h0`（G1c，Set.sdiff＋Metric.ball/closedBall） |
| 3 | `pm12Ne0_p35` | 7526 | `(hBB)(i) : vv i ≠ 0` |
| 4 | `pm12ResDance_p35` | 7535 | `(hper : Periodic vv k)(m) : vv (m % k) = vv m`（G1b 残差舞蹈，纯等式链） |
| 5 | `pm12Mod4Add4_p35` | 7554 | `(x) : (x+4) % 4 = x % 4`（add_mod＋mod_self＋mod_mod_of_dvd） |
| 6 | `pm12Mod4Sub3_p35` | 7560 | `(h : y % 4 = (x % 4 + 3) % 4) : x % 4 = (y + 1) % 4`（mod-4 等式引擎，绕开 R5） |
| 7 | `pm12EdgeGe2_p35` | 7572 | `(hscs)(hBB)(hk0)(i) : 2 ≤ dist (vv i) (vv (i+1))`（G1c，16-合取于残差＋Periodic 迁移＋`i % k ≠ (i+1) % k` 舞蹈） |
| 8 | `pm12EdgeLeCstab_p35` | 7601 | `(hscs)(hBB)(hk4 : 4 ≤ s.k)(i) : dist (vv i) (vv (i+1)) ≤ cstab`（18-合取） |
| 9 | `pm12ChordGe2_p35` | 7610 | `(hscs)(hBB)(hi : i < s.k)(hj)(hne) : 2 ≤ dist (vv i) (vv j)`（残差对角地板） |
| 10 | `pm12DiagGap_p35` | 7621 | `(hk4)(hk6)(ha : a<k)(hb)(h0/h1/h2 对角三禁) : b = (a+2)%k ∨ (a+3)%k ∨ (a+4)%k`（G1b 环距三分，纯 Nat） |
| 11 | `pm12ProjWit_p35` | 7695 | `(hax0)(hdot : ∀ l, 0 ≤ vv l ⬝ ax)(i) : ∃ y' t, vv i = y' + t•ax ∧ y'⊥ax ∧ 0 ≤ t`（G1d，pmOrthoProjRepr/OrthoC＋t ≥ 0 由 hup） |
| 12 | `pm12K6Arc3_p35` | 7717 | **G4 装配**：双三步弧全数据（SubQuadKill 面＋τ/στ 反向读数＋4 条环距-2 跳弦地板）＋20 项喂料＋`hG5` 五选一 → False |
| 13 | `pm12HrootTree_p35` | 7832 | **G7 总装树（public）**：root 面（hscs/hdiag/hdist/hp/hq/hBB/hE/hFF/j/hu/hw）＋ hFeed/hR3axis/hG5sub4720/hG6k5/hG6k6d2 → False |

## 3. G1–G4 ＋ G7 逐件对照 RECON §3/§4

- **G1a（span→⊥ax）✅ 闭合**：件 1。`hu/hw` 直接给出 `u, w ⊥ ax`（ax := `crossProduct (vv j) (vv (j+1))`，
  `ax ≠ 0` 由 `pmNormalAxisNe_p35`＋fan_not_collinear 在树内导出）；t ≥ 0（hup 全局化）由
  `pmCrossGeDart_p35`（RECON 记的无条件路线 ✓）。
- **G1b（环重指标/弧提取）✅ 闭合**：件 4/5/6/10。`scsDiag` 三禁 ⟹ 前向环距 ∈ {2,3,4}；
  k=4/5/6 分派全部 omega-安全（ compound-% 由件 6 等式化绕开，见 §5）。
- **G1c（弦数据束）✅ 闭合**：件 2/3/7/8/9。连续边 ∈ [2, cstab]、残差对角 ≥ 2、annulus、
  `hdist`/`hdiagUW`（u–w 双向）。跳弦（环距 2）只有 ≥ 2（jump2），上界照 RECON 记为开放。
- **G1d（投影 witness）✅ 闭合**：件 11。⊥/repr/t ≥ 0 齐；**`y' ≠ 0` 不闭合（R3 如实定尺）**
  → 树显式假设 `hR3axis`（"无弧点在轴线上"的 kill 目标，W2/R3 义务）。
- **G2（方向喂料 (i)）⚠️ 接口定案、来源开放（R2 如实定尺）**：树显式假设 `hFeed`
  （对任意 ax＋四投影⊥ premises 断言 20 项）：h1/h2/hp1-3（u-框）＋ g1/g2/hq1-3（w-框）
  ＋ **τ1/τ2/τp1-3（u-弧的 w-框反向读数）＋ στ1/στ2/σp1-3（σ∘τ 框）**。τ/στ 是
  y2'/z2'-small 子象限击杀（SubQuadKill 的弧反转框）所需的新增喂料类目——pm17 §4.2
  预告「喂料端补跳弦对 π 界」的落实形态。FAN σ 路线/顶帽代数路线仍未定案（W2 第一题）。
- **G3（k=4 装配）✅ 全闭合（树内，零假设）**：`by_cases` 两翅 (`x₁ ⊥ ax` / `x₂ ⊥ ax`)
  各一次 `pmOrthoOffK4Kill_p35`（x2-槽取⊥翅、y-槽取另一翅——pm13 K4Kill 的双消费形态），
  **两翅都离面时反证**：镖端点 ⊥ ax（dot_self_cross/dot_cross_self）＋4-循环每个相邻对
  含一翅 ⟹ 矛盾。**零 j-算术**（4-剩余穷举只用于端点归位）。pm13 的
  K4Cases/OffFourthOrtho 最终未被需要。
- **G4（k=6-d=3 装配）✅ 闭合为条件件**：件 12 `pm12K6Arc3_p35`。五框派发：
  全 ≥47/20 → `pmOrthoOffTwoArcSqueezeSub25_p35` 单调用；y1'-small → `pmOrthoOffSubQuadKill_p35`
  直用；z1'-small → u↔w 全换名（σ）；y2'-small → τ 框；z2'-small → στ 框。
  **诚实缺口**：多重 small（≥2 投影同时 <47/20）不被任何单框覆盖——`hG5sub4720`
  的析取只声明五个已覆盖框，多重 small 情形是 W2 的追加义务（DELIVERY §4）。
- **G6（k=5 / k=6-d=2）⚠️ 半闭合**：二步弧中点在镖面内 ⟹ `pmOrthoTriCstabKill_p35`
  **当场击杀（树内闭合，两定向）**；中点离面 ⟹ 显式假设 `hG6k5`/`hG6k6d2`
  （把整份 k=5/k6d2 残差配置——j、hu/hw、半空间、离面中点 ∃ 证词——交给 W2，
  即「pmPlaneCrowding 的 k=5 / k6-d=2 特化」的诚实占位）。
- **G7（总装）✅ 骨架闭合**：件 13 `pm12HrootTree_p35`（public，如任务书要求）。
  `:7583 hroot` 的 `sorry` **原样未动**（逐字校验 diff；见 §6），census 不变
  （2→2：pm12-root ＋ EJRCFJD）。RECON R4 未触发（树在 hroot 之前的三分支之前
  自洽成立，不需要 leaf 数据）。

## 4. 显式假设面（W2 义务清单，按件 13 签名）

1. `hFeed ax y1' y2' z1' z2' ⊥₁⊥₂⊥₃⊥₄ : 20 项方位数据`（G2 (i)）——六 π 界＋
   u/w-框序前提＋τ/στ 反向读数。R2 两路线任一供出即撤。
2. `hR3axis ax y1' y2' z1' z2' ⊥s : 四投影 ≠ 0`（R3 退化支 kill，即
   "环点在轴线上"的排除件）。
3. `hG5sub4720 ax y1 y2 z1 z2 y1' y2' z1' z2' ⊥s hNe : 五选一析取`（G5 (ii)，pm17 §4
   接口：全 ≥47/20 ｜ y1' ⊕ z1' ⊕ y2' ⊕ z2'-small ＋ 跳弦 ≤399/100 ＋ 跳弦对 π 界）。
   **注意**：每 small 框显式夹住其余三投影；多重 small 未覆盖。
4. `hG6k5 j' hu' hw' 半空间 (∃ xm = vv (p%5+1) ∨ vv (q%5+1), xm 不⊥) : False`；
   `hG6k6d2` 同形（%6）。即 pm11 PLAN 的耦合步长-半径账（~80–120 行定尺不变）。

## 5. 环境坑账（本轮新增，接 pm11/13/16 账）

- **R5 细化**：`omega` 对 `% 字面量`（简单参数）可靠；对 **复合参数 `(%-表达式 + n) % k`
  完全失联**（不与外层 % 建链）——compound 情形必须等式化（件 5/6）或线性拆分后 omega。
- `Nat.mod_add_div'` 项序是 `i % k + i / k * k`（div 在前）；与手写 `k * (i / k)` 不匹配。
- `Set.mem_diff` 已更名 `Set.mem_sdiff`（且 `.mp` 投影不可用，需 `obtain`）。
- `Nat.mul_le_mul_left` 现签名 `(k : ℕ) (h : m ≤ n) : k * m ≤ k * n`（k 显式首位）。
- `dot_self_cross a b : a ⬝ᵥ crossProduct a b = 0`；`dot_cross_self x y : y ⬝ᵥ crossProduct x y = 0`
  （后者点乘元在交叉积第二位——写 ⊥-引理时注意方向）。
- `pmDotAddL_p35/pmDotSmulL_p35`（库内 private）继续可用；`dotProduct_add` 是右和。
- `WithLp.toLp` 舞蹈：`((WithLp.toLp 2 f : V3) : Fin 3 → ℝ) = f` 过 `rfl`（micro 实测）；
  但 `set ax := ...` 之后的 fvar-ax 对 defeq **不透明**——凡需定义展开的推导
  （dot_self_cross 类）必须先 `rw [haxdef]`。
- **大样式中 `@`-全显式应用是长声明过 5M-heartbeat whnf-timeout 的解法**（positional
  exact 对 60+ 参签名会 mvar-级联）；arg-count 对齐后 slot-goal 全部具体化。
- `rw [hk4v] at hdiag` 之后的 `Nat.mod_lt _ hk0` 需 `0 < 4` 型——先造
  `hk04 : 0 < 4 := by rw [← hk4v]; exact hk0`。
- python 侧教训（车道工具链）：`open('f','w').write(x)` 在 x 未定义时仍先截断文件——
  大文件拼接一律写临时文件再 mv。

## 6. 纪律账

- 主仓 tracked 零改动（仅读）；工作区 /tmp/lane_pm12w1（自建）；零 lake；构建锁未触。
- 探针：`LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean -M 16000` 单进程串行；
  发探针前 `ps aux | grep 'bin/lean '`（每轮让行）。轮次：micro 3＋截断 16＋全文件 1
  ＋axcheck 孪生 1＝21 轮（截断轮含 5 次 bisect 存根，均 ≤2 min）。
- **全文件直译 ≤2 轮：用 1，余 1**（第 2 轮为 axcheck 孪生，按快照惯例另计）。
- `pmPlaneCrowding_p35` 陈述冻结逐字：diff 为纯插入（round-trip `cmp` IDENTICAL）；
  **既有 :7583 `sorry` 行逐字未动**（上下文 md5 双向校验 ✓），:9910 同 ✓。
- 新件零 sorry；未 `open Classical`（文件既有 preamble 的 open 不在本 kit 内）、未
  native_decide；禁词扫描 clean。新件 12 private ＋ 总装件 1 public（任务书明示）。
- 下游：`pmPlaneCrowding_p35` 仍依赖 sorryAx（根未填，按 W1 方案）；本波交付的是
  **旁路总装件** `pm12HrootTree_p35`——W2 撤五个显式假设后，把根体换成
  `exact pm12HrootTree_p35 hscs hdiag hdist hp hq hBB hE hFF j hu hw hFeed hR3axis
  hG5sub4720 hG6k5 hG6k6d2`（或按 R4 把三分支 rcases 前移）即收口，TECOXBMv2 链
  自动升级，census 2→1。

## 7. 工具调用自报（2×）

- 会话工具调用 ≈ **90**（读快照/仓 22、探针编译 21、文件写改 25、校验交付 12、其余 10），
  预算 110 内。墙钟 ≈ 110 min，预算 120 min 内。
- 编译轮次见 §6；全文件直译 1/2（axcheck 孪生 1/2）。
