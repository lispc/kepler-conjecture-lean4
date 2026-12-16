# DELIVERY — pm12-w3a（pmPlaneCrowding 收口 Wave 3a：hFeed 槽）

日期：2026-10-28。基座 = base v2 `/tmp/lane_pm12w3a/LA35.lean`（35,122 行 =
现 HEAD ＋ pm12 W1 kit ＋ W2b kit ＋ W2a kit；唯一代码 sorry = :8950 根）。
**主仓 tracked 零改动**（全程只读）；零 lake；`/tmp/lfainteg/` 未触；
工作区 /tmp/lane_pm12w3a（自建）。

## 0. 一句话结论（先读）

**hFeed 槽不是「缺一条单调性引理」，而是槽内在矛盾：20 项方位合取在
非退化前提下自相冲突，任何配置都不满足。** 本波交付 3 件全闭件（零
sorry，standard-three），其中主件 `pm12w3aFeedContra_p35` 以 **hFeed 结论
合取的逐字类型** 为前提、在树分支上下文的全套数据下推出 False——即
k=6-d=3 分支的 hFeed＋hR3axis 联合消费可以**当场闭合**，无需任何深轴
分析、无需 `pm12K6Arc3_p35`/`hG5sub4720`。W2a §3.4 的「先证凸扇环极角
单调、再装配 20 项」提案被本波**如实推翻**：正向框单调（g1/g2）本身在
深轴区不可无条件下供（pm9 micro-azimuth 警戒成立），且即使全供也会撞上
τ/στ 反向项的对撞（见 §2）。冻结面逐字未动；:8950 根 sorry 原样平移至
:9262，census 不变。

## 1. 产物（本目录 + /tmp/lane_pm12w3a 终态）

- `kit-pm12w3a.diff` — 头 `--- …/lean/Kepler/Text/LocalAuto35.lean` /
  `+++ pm12w3a.patched.lean`；对 base v2（35,122 行）的 **纯插入单 hunk
  +312/−0**（`@@ -8832,6 +8832,318 @@`，插入点 = W2a kit 末行 :8834 后、
  `pmPlaneCrowding` docstring 前）；/tmp 自测：`git apply` 正向 →
  `cmp` LA35.w3a.lean IDENTICAL；`git apply -R` 反向 → `cmp` 基座 IDENTICAL。
- `LA35.patched.lean` — 终态全文件（**35,434 行**）；**全文件直译 1 轮
  EXIT=0 / 0 error**（`probe_full.log`）；sorry 行级清单与基座逐行相同
  （44 处全为注释位 ＋ 既有代码根，`have hroot : False := by sorry` 于
  :9262 = 基座 :8950 平移 +312，上下文逐字未动）。
- `axioms.log` — axcheck 孪生（全文件 + 3 条 `#print axioms`）EXIT=0：
  **三件全部 standard-three** `[propext, Classical.choice, Quot.sound]`，
  新件零 sorryAx。
- `probe_trunc.log` — 截断探针终轮（:1–4908 ＋ kit ＋ `end`，5,222 行）
  EXIT=0 / 0 error（kit 区仅 2 条无害 unused-variable 警告，见 §5）。
- `kit-block.lean` — 新块本体（312 行）。

冻结校验：diff 为纯插入单 hunk；插入点前后逐字节 cmp 双向 IDENTICAL
（前缀 1–8834、后缀 9147–末 == 基座 8835–末）；`pm12HrootTree_p35`、
W1/W2a/W2b 全部既有件、`pmPlaneCrowding_p35` 逐字未动。

## 2. 主发现：hFeed 槽的内在矛盾（数学审计）

记 `a := azim 0 ax u y1'`、`b := azim 0 ax u y2'`、`c := azim 0 ax u w`
（六点全部 ⊥ ax 时，azim 即平面极角的 CCW 差，取值 [0, 2π)）。

1. **序前提对撞**：g1 给 a ≤ b。t1a（τ 框序）说
   `azim w y2' ≤ azim w y1'`。用链式法则（`pmAzimNormalChain_p35`，合法性
   = g2）：`azim y2' w = c − b`、`azim y1' w = c − a`；再用
   `azim_compl`：`azim w y2' = 2π − (c − b)`、`azim w y1' = 2π − (c − a)`。
   代入 t1a ⟺ b ≤ a。与 g1 联立 ⟹ **a = b**（y1' 与 y2' 同向）。
2. **π 界对撞**：gp1 ∧ tp3（同一点对的两个互补方向 ≤ π）经
   `azim_compl` ⟹ **a ∈ {0, π}**；gp3 ∧ tp1（点对 (y2', w) 的两方向）
   ⟹ **azim y2' w = π**（y2' 与 w 反向）。
3. **合流**：π 支：b ≥ π（链式）＋ t1a ⟹ b ≤ π ⟹ b = π；链式（g2 合法）
   `c = b + (c − b) = π + π = 2π`，与 `azim_lt_two_pi` 直接矛盾。
4. **逃逸支**：a = 0 支与两个退化方位 c ∈ {0, π}（w 在 u 的闭射线上）
   由同一套补角代数 + `pm12w3aRayDistFalse_p35`（环带 2 ≤ ‖·‖ ≤ 2h0 +
   对径窗 2 ≤ dist u w ≤ cstab：同向 ⟹ dist = |‖u‖−‖w‖| ≤ 13/25 < 2；
   反向 ⟹ dist = ‖u‖+‖w‖ ≥ 4 > 3.01）全部封死。

**消费 9/20 项**：g1 g2 gp1 gp2 gp3 t1a tp1 tp2 tp3（gp2/tp2 用于封
同向逃逸）。z1'/z2' 相关 7 项不需要——矛盾已在 y-弧内完成。

**推论（诚实记录，不动冻结件）**：
- hFeed 作为 ∀-陈述**不可证**（退化元组 y1' = 0 直接违反 t1a），在
  hR3axis（四投影 ≠ 0）前提下**可驳**。
- `pm12K6Arc3_p35`（W1 G4 装配）与 `pmOrthoOffSubQuadKill_p35` 的
  τ/στ 两框按字面 premise 永远不可满足——G4 的五个派发框中
  y2'/z2'-small 两支是**空前提面**（这是 W1 接口设计缺陷，不是本波
  回归；件本身冻结未动）。
- 修复方向（W1-后续道）：τ/στ 框的喂料应换成本波
  `pm12w3aRevFrame_p35`（补角框读数：序反转为 `azim w u ≤ azim w y1' ≤
  azim w y2'` ＋ 三组精确补角恒等式），消费件需按新读数重推。

## 3. 新件清单（3 件 private `_p35`，零 sorry；行号 = kit-block.lean）

| # | 件名 | 行 | 陈述要点 |
|---|---|---|---|
| 1 | `pm12w3aRayDistFalse_p35` | 49 | 退化射线杀：⊥ 对 + 环带 + 对径窗 + `azim u w ∈ {0, π}` ⟹ False。闭法：`pmAzimOrthoCos_p35`（cos·(‖u‖‖w‖) = u⬝ᵥw）+ `pmDotNormDist_p35` ⟹ dist² = (‖u‖∓‖w‖)²；同向 |·| ≤ 13/25（(2h0−2) = 13/25 精确有理）平方 < 4；反向 ≥ 4 > cstab = 3.01。 |
| 2 | `pm12w3aFeedContra_p35` | 106 | **主件（槽反驳件）**：`feed : （hFeed 结论 20 项合取，逐字类型）` + hR3axis 形 ≠0×4 + ⊥×4(u,w,y1',y2') + 环带/对径窗 ⟹ False。闭法 = §2 的四步：三条链式腿（`pmAzimNormalChain_p35` ×3，合法性 g1/g2/g1.trans g2）+ 三条 `azim_compl` 分裂式 + `by_cases` 四支（a=0 支、a=π 支 × 逃逸 c=0/π），每支纯 linarith（± 一次 `pm12w3aRayDistFalse_p35`）。 |
| 3 | `pm12w3aRevFrame_p35` | 242 | **补角框单调律（W2a「凸扇环极角单调」的最强可闭形）**：正向有序弧 u→y1'→y2'→w（g1+g2）＋ 两内投影不塌缩到 w（`azim u y1' ≠ azim u w`、y2' 同）⟹ `azim w u ≤ azim w y1' ≤ azim w y2'` ＋ `azim y1' w = azim u w − azim u y1'`（y2' 孪生）＋ 三对精确补角恒等式（0 支/2π 支析取形）。这是修复后 τ/στ 框消费件的正确喂料形。 |

环境坑（接 W1 §5 / W2b §5 账）：
- `azim_compl` 的结论是 **if 分裂式**（`azim z w w2 w1 = if azim z w w1 w2 = 0
  then 0 else 2π − …`），不是无条件 2π 补角方程——凡用补角必须
  `by_cases` 该方位为零与否，`rw [if_pos/if_neg]` 后再 linarith。
- `Or.inl ⟨rfl, hC0⟩` 的 rfl 无法独立定型（目标 `azim 0 ax w u = 0`）——
  用已 `rw` 过的绑定假设（hcu）代替 rfl。
- 多处 linarith 需**显式补 `azim_nonneg`**（非负性不在假设里时 linarith
  不会自己找）。
- `set ax := … with haxdef` 之前的 hUax/hWax 在 set 后已在上下文中以
  ax 记号出现（分支内 `(by rw [← hu6]; exact hUax)` 惯例可用）。

## 4. 20 项前提槽逐项产地表

槽位置：`pm12HrootTree_p35` 签名 :7842–7866（基座行号；patched +312）。
消费点：树分支 :8268（`obtain` 解构 20 项）→ `pm12K6Arc3_p35`。

| # | 槽项 | 类 | 本波判定 |
|---|---|---|---|
| 1 | `azim u y1' ≤ azim u y2'`（g1） | 正向序 | **被消费于反驳**（对撞支之一）；无条件供出仍开放（深轴回卷，pm9 警戒） |
| 2 | `azim u y2' ≤ azim u w`（g2） | 正向序 | **被消费**（链式合法性）；同上 |
| 3 | `azim u y1' ≤ π`（gp1） | π 界 | **被消费**（钉 a ∈ {0,π}）；W2a T0/T2 有条件产地未打通（见 §6） |
| 4 | `azim y1' y2' ≤ π`（gp2） | π 界 | **被消费**（封 a=0 支同向逃逸） |
| 5 | `azim y2' w ≤ π`（gp3） | π 界 | **被消费**（与 tp1 对撞 ⟹ = π） |
| 6–10 | h1 h2 hq1 hq2 hq3（w 框 z-弧正向组） | 序+π | 未消费（矛盾在 y-弧内完成）；产地判定同 g1/g2/gp1-3 |
| 11 | `azim w y2' ≤ azim w y1'`（t1a） | τ 框序 | **被消费**——其真形是 g1 的补角否定（§2.1），恒假支 |
| 12 | `azim w y1' ≤ azim w u`（t2a） | τ 框序 | 未消费；由 g1+g2+补角代数其真形**可导**（RevFrame 支1） |
| 13 | `azim w y2' ≤ π`（tp1） | τ 框 π | **被消费**——与 gp3 互补对撞，恒假支 |
| 14 | `azim y2' y1' ≤ π`（tp2） | τ 框 π | **被消费**（封 π 支同向逃逸） |
| 15 | `azim y1' u ≤ π`（tp3） | τ 框 π | **被消费**（与 gp1 对撞 ⟹ a ∈ {0,π}） |
| 16–20 | u1a u2a up1 up2 up3（στ 框组） | 序+π | 未消费；判定同 τ 组（σ 镜像），修复喂料 = RevFrame 的 σ 换名实例 |

**结论**：20 项中 9 项即足以驳倒整槽；#11/#13（以及 σ 镜像的 #16/#18）
在真实配置下为假——W1 槽的 τ/στ 组是正向组的补角镜像抄写，方向写反。

## 5. 总装实例化行（k=6-d=3 分支；编排者职责，本波未动冻结树）

树分支（基座 :8261–8297 = patched :8573–8609）上下文已核验含全部所需名
（`hax0`/`hupU`/`hUax`/`hWax`/`hann`/`hdiagUW`/`hdist`/`hp`/`hq`/`hvne`/
`hBB`/`hFeed`/`hR3axis`，均为树体既有 have/签名项）。将分支尾部
`obtain … hFeed …` 之后的 `exact @pm12K6Arc3_p35 …` 整段替换为：

```lean
          -- feed 槽反驳闭合（替代 pm12K6Arc3_p35 调用；hG5sub4720 一并退役）：
          obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 1)
          obtain ⟨y2', t2, hy2r, hy2o, ht2⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 2)
          obtain ⟨z1', s1, hz1r, hz1o, hs1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 4)
          obtain ⟨z2', s2, hz2r, hz2o, hs2⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 5)
          have hNe := hR3axis ax y1' y2' z1' z2' hy1o hy2o hz1o hz2o
          have huann := pm12Annulus_p35 hBB (p % s.k)
          have hwann := pm12Annulus_p35 hBB (q % s.k)
          exact pm12w3aFeedContra_p35 hax0
            (by rw [← hp]; exact hvne _) (by rw [← hq]; exact hvne _)
            hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2 hUax hWax hy1o hy2o
            (by rw [← hp]; exact huann.1) (by rw [← hp]; exact huann.2)
            (by rw [← hq]; exact hwann.1) (by rw [← hq]; exact hwann.2)
            hdiagUW hdist
            (hFeed ax y1' y2' z1' z2' hy1o hy2o hz1o hz2o)
```

（此处 u/w 取树的 u/w 本形，故 ⊥/环带经 `← hp`/`← hq` 运回；`hNe` 即
`hR3axis` 槽在分支轴/四投影上的实例。此片段未编译——冻结树不改；名字
与类型已对照分支上下文逐一核验，若编排者 rebase 后行号/名变动需重对。）

**树层面剩余义务（总装后）**：`hFeed` 槽从树的签名中删除（其不可实例
化）；`hR3axis` 保留（本件的前提之一）；`hG5sub4720` 在此分支退役
（W2b 件对其它潜在消费点仍然有效）；`hG6k5`/`hG6k6d2` 不变
（W2a 蓝图道）。

## 6. 诚实边界（逐条）

1. **正向框单调未证**：W2a 提案的「FAN 下环极角沿环序单调」按原计划
   未交付——pm9 记录的深轴/小投影回卷现象使 g1/g2 型命题不可无条件下供；
   本波交付的是其**补角框对偶**（RevFrame，带两条非塌缩前提）。若后续
   要无条件下供正向序，需要邻镖半空间全消费或 HOL fully-surrounded 平面
   性传播（RECON R1 缓解 ③/④），属新不变量级工作。
2. **hFeed 槽不可实例化**：见 §0/§2。冻结树的五槽签名保持逐字——树的
   最终实例化必须走 §5 的分支级替换（或等价地把 hFeed 从签名删除），
   这是编排者的一次 statement 级动作。
3. **π 界的 T0/T2 产地未打通**（W2a §3.4 上半段）：本波未新增镖半空间
   ⟹ 叉号 ⟹ `pmAzimOrthoSideGt/Lt` 的桥件——由于整槽已被反驳，此欠条
   在 k=6-d=3 消费点**不再被任何消费者需要**；仅在其它道（如 hG6k5/
   hG6k6d2 蓝图的钉读数）需要有号叉积时按 W2a 原案另立。
4. **未消费槽项的产地判定**（#6–10、#12、#16–20）沿用 g 组/τ 组的
   对偶判定，未逐一构造独立证明——不需要（槽已反驳）。
5. kit 区 2 条无害 linter 警告（`hz10`/`hz20` 未引用——保留是为与分支
   ≠0×4 形状对称，便于总装对位）。
6. `pm12K6Arc3_p35`/`pmOrthoOffSubQuadKill_p35` 的 τ/στ 框前提面为空
   属 W1 既有事实，本波只作记录；两件本体逐字未动。

## 7. 纪律账

- 主仓 tracked 零改动（仅读）；工作区 /tmp/lane_pm12w3a；交付物入
  `$S/pm12-w3a/`；零 lake；`lean/.lake/`、`/tmp/lfainteg/` 未触。
- 探针：`cd /tmp/lane_pm12w3a && script -q <log> nice -n 19 env
  LEAN_PATH="$(cat /tmp/leanpath.txt)" lean -M 16000 … < /dev/null`，
  读 `tr -d '\r'`；发探针前 `ps aux | grep bin/lean` 让行（全程无并发）。
  轮次：**截断探针 2**（:1–4908 ＋ kit：rfl-定型修正 1 轮）＋
  **全文件直译 1/2**（EXIT=0）＋ **axcheck 孪生 1/2**（EXIT=0，
  standard-three ×3）。
- 禁词扫描：新块零 `sorry`/`admit`/`native_decide`，无新增 `open`
  （kit 内无 open）；sorry 行级清单与基座逐行相同（44 处，代码根仅
  :9262 一处 = 基座 :8950 平移）。
- diff 纯插入单 hunk；`git apply` 正/反 round-trip `cmp` 双向 IDENTICAL；
  插入点前后逐字节 cmp 校验（前缀/后缀）。

## 8. 预算自报（2×）

- 会话工具调用 ≈ **44**（读仓/快照/文件 17、探针编译 4、文件写改 8、
  校验交付 9、其余 6）——110 限内（2× 报法 ≈ 88）；未满 55，
  无中途简报节点（本节即节点）。
- 墙钟 ≈ **85 min**（预算 120 min 内）。
- 全文件直译 1/2、axcheck 孪生 1/2（快照口径另计）。
