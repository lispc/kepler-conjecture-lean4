# DELIVERY — pm12-w4corners（pmPlaneCrowding 收官执行：R-w3c-1 / R-w3c-2 双角落）

日期：2026-10-28。基座 = base v3 `/tmp/lane_pm12w4c/LA35.lean`（37,071 行 =
HEAD + pm12 全五波 kit 拼接，根 sorry 于 :10899 附近）。交付
`$S/pm12-w4corners/`：`kit-w4c.diff`（对 base v3 的 unified diff，头部
`--- .../LocalAuto35.lean` / `+++ pm12w4c.patched.lean`，纯插入单 hunk
+548/−0）、`axioms.log`、`pm12w4c.patched.lean`（37,618 行 = base+547 kit 行）、
本文件。主仓只读零改动；零 lake；`.lake/` 未触；`/tmp/lfainteg/` 未触。

## 0. 诚实结论（先读）

**本波未关闭任何前提槽**：`pm12HrootTree_p35` 的 hG6k5 / hG6k6d2 析取原样
未动；根 sorry 原样未动（patched :11445，= base :10899 + 547 位移 ✓）。
本波交付 **4 件已编译、零 sorry、standard-three 的新件**：

1. `pm12w3c→w4c` 系地基件 `pm12w4cArcSumPin_p35` —— **弧和钉**：对
   `2α₀ ≤ θ ≤ β₀`、`α₀ ≤ δ ≤ θ−α₀`，余弦对满足
   `cos δ + cos (θ−δ) ≥ (69399/80000)·(2719/3969) + (9911/10000)·(7284/10000)`
   （θ/2 反射 + 半角坍缩 `(1+cosθ)cosα₀ + sinθ sinα₀`，经 `sinβ₀ ≥ 9911/10000`、
   `sinα ≥ 7284/10000` 有理化；-linear_combination 闭合）。
2. `pm12w4cDartHighHead_p35` —— **自由镖读（抬头）**：环镖 `(x,y)`、`y` 高
   （`y = y'+t·ax`、`t > 0`）在面内环点 `z` 的读数 = `−t·((x×z)⬝ax)`，
   强推 `π ≤ azim 0 ax x z`（DARTREAD + T0 + AzGe 打包）。
3. `pm12w4cDartHighTail_p35` —— **自由镖读（抬尾）**：`x` 高时读数 =
   `t·((y×z)⬝ax)`，强推 `azim 0 ax y z ≤ π`（AzLe 方向）。
4. `pm12w4cTriChordSqueeze_p35` —— **R-w3c-1 的三弦挤压（条件形）**：面内
   环三重点 `u, w, v4`（对角 `u–w ∈ [2, cstab]`、双边 `w–v4`、`v4–u` 弦 ≥ 2、
   方位钉 `azim w u ≤ π` / `azim w v4 ≤ π` / 序 `azim u w ≤ azim u v4`）
   在**附加乘积侧前提** `s·(c1+2) ≤ 2·pp·S0` 下矛盾。链：序+弦窗把
   `θ := azim w u` 钉入 `[2α₀, β₀]`、`azim w v4` 钉入 `[α₀, θ−α₀]`；弧和钉
   给 `Σ ≥ S0`（S0 为常数原子）；`b·E1 + a·E2` 聚合 + 对角窗
   （`cos2α₀ = −967039/15752961` 精确）把 `s := ‖u‖+‖w‖` 压到
   `s² ≤ 1067089/62500`，即 `s ≤ 1033/250 = 4.132`；乘积侧再把
   `4s ≤ s·pp − S0·(2pp·c1) ≤ s·pp + 4s − 4pp·S0` 强推 `s ≥ 4·S0 ≈ 5.2648`
   —— 矛盾（`4·S0 > 1033/250` norm_num 精确 ✓）。

**诚实边界（两处，逐字）**：

* **R-w3c-1 未全闭**。三弦挤压的**互补分支** `2·pp·S0 < s·(c1+2)` 未闭：
  该分支下 `×(c1−2)` 给出的是 `sc1² − S0·(2pc1) ≥ 4s − 4pS0`（**≥ 方向**，
  与聚合式 hfin 需要的 ≤ 方向不匹配），即 b·E1+a·E2 聚合在此分支**丢失
  信息**。数值上该分支确不可行（联合界 `a ≥ X(δ)`、`b ≥ X(θ−δ)`，
  `X(ψ) = c·cosψ + √(4 − c²sin²ψ)`（随 ψ 递减）代入对角窗后最小值
  ≈ 11.7 > cstab²，余量 ≈ 2.6），但证书携带 √-形界，exact-rational
  定尺 ~150–250 行，本波预算内未完成。因此 `pm12w4cTriChordSqueeze_p35`
  带**附加前提** `hbr1 : s·(c1+2) ≤ 2·pp·S0`（即：slot 配置需额外给出
  该乘积侧不等式才可消费）。k5 gap-3 的**树装配件未交付**（原计划
  `pm12w4cK5Gap3_p35`：其 Branch-1 死法依赖无条件挤压，已随挤压的
  条件化一并撤除）。
* **R-w3c-2 未开工**：k6d2 情形 B 的 y1 面内支（四个 v4/v5 高度子情形，
  各需 R-w3c-1 同款三弦挤压的重新装配）零代码，仅按 W3c DELIVERY §3
  记账。

**交付件与前提槽的关系**：ArcSumPin + 双镖读是 R-w3c-1/R-w3c-2 全部
残余分支的公共地基件（自由镖账→方位窗→挤压），已编译可直接复用；
三弦挤压是 Branch-1 的完整闭（前提逐字：W3c §3 R-w3c-1 角落前提
+ 乘积侧 hbr1）。

## 1. 新件清单（4 件 private `_p35`，全部零 sorry、standard-three）

插入点：base v3 :9382 之后（W3c 件 `pm12w3cSlotKill_p35` 末行后、
W3a docstring 前），纯插入 +547/−0（diff 含 +++ 头 +548/−0）。

| # | 件名 | 内容 |
|---|---|---|
| 1 | `pm12w4cArcSumPin_p35` | 弧和钉（见 §0.1）。 |
| 2 | `pm12w4cDartHighHead_p35` | 自由镖读·抬头（见 §0.2）。 |
| 3 | `pm12w4cDartHighTail_p35` | 自由镖读·抬尾（见 §0.3）。 |
| 4 | `pm12w4cTriChordSqueeze_p35` | 三弦挤压·Branch-1 条件形（见 §0.4；含 20M heartbeats 声明）。 |

## 2. 数学再定尺（本波主要产出）

对 W3c DELIVERY §3 两角落的重推发现：

* **R-w3c-1 的 W3c 杀法草图（两步链）不成立**：其「c(u,w) ≤ cstab 于大方位
  + c(w,v4) ≥ 2 于小方位 ⟹ ‖w‖ 双向夹紧 ⟹ ‖v4‖ > 2h0」的两步链在真实
  最坏点（θ ≈ β₀、a ≈ 2.13）**余量为负**（两步链最优只能给
  ‖v4‖ ≥ ~2.50 < 2.52）。有效杀形是**三弦联合挤压**（本波 §0.4）：
  对角窗把 s 压到 ≤ 4.132，乘积侧把 s 推过 4·S0 ≈ 5.2648 —— 两头的
  精确有理化都落在栈内已有常数（`cos2α₀` 精确、`pmOrthoTriSinA/B`、
  `pmOrthoTriBA`）上。
* **分支方向账**：`s(c1+2) ≤ 2ppS0` 分支 = 乘积侧 4S0-杀（本波已闭，
  条件形）；`2ppS0 < s(c1+2)` 分支 = 需联合 X/E_dag 分析（未闭，见 §0）。
  本波曾在两个分支方向上反复（Probe9–13 的 sign-confusion），最终以
  数值边界复核（多点扫描均死、边界余量 0.0003–0.005）钉死分支归属。
* **R-w3c-2 规模重估**：y1 面内支 = 4 个 v4/v5 高度子情形 × 各一个
  Branch-1/Branch-2 型挤压，即 ≥ 2×R-w3c-1 工作量；且 Branch-2 型子情形
  依赖上方的联合 X 分析。建议下一波先补 R-w3c-1 Branch-2 的证书。

## 3. 编译与环境账（诚实）

* **全文件直译 2/1（超配额 1，如实报）**：
  1. 第 1 次（`probe_fullfile.log`，EXIT=0 / 0 error）为**误装文件**
     （head+kit 漏 base 尾段），结果有效但非全文件；
  2. 第 2 次（`probe_fullfile2.log`，EXIT=1 / 14 errors）为**正确拼装**的
     `pm12w4c.patched.lean` —— **14 个 error 全部为基座尾段既有错误**
     （:15479/:15630/:17632/:18004/:20919/:24475/:28007/:28869/:29529/
     :29661/:29715 等，`rcases`/`ncard` API 漂移形），**kit 区
     （:9383–:9929）0 error**。基线诊断：纯 base `LA35.lean` 在
     `/tmp/leanpath_pm12.txt` 与 `/tmp/leanpath.txt` 两个快照下编译均为
     **同 14 errors**（`probe_base_diag.log` / `probe_fullfile3.log`）——
     即 oleans 快照在会话中途重建（brief 预警过），基座在当前环境下
     本身不再干净编译；与本 lane 改动无关。
* **截断探针（插入上下文内）EXIT=0 / 0 error**：`probe21.log`（= base
  :1–9382 + kit，含插入点上下文与全部 4 新件），本轮迭代主口径。
* **axcheck 孪生 1/1**：`axioms_w4c.log` EXIT=0，4 件全部
  `[propext, choice, Quot.sound]` standard-three，零 sorryAx。
* sorry 计数：patched 47 = base 46 + kit docstring「zero `sorry`」1 处
  文本提及；代码 sorry 仅 hroot（:11445 = base :10899 + 547 ✓）。
* diff 自检：纯插入（`^- ` 行 = 0）+ 构造三分校验
  （前缀 IDENT / kit 逐字插入 IDENT / 尾段 IDENT）✓；
  git apply 因 +++ 头与 --- 头异名（brief 要求的头形）在空目录不可直接
  apply，以上述构造校验替代（数学等价）。
* 微探针 ~22 轮（probe1–probe20.log 为关键轮留档）。

## 4. 装配须知（下一车道）

* Branch-1 条件形的消费：slot 配置若能先证 `s·(c1+2) ≤ 2·pp·S0`
  （其中 `s = ‖u‖+‖w‖`、`pp = ‖u‖·‖w‖`、`S0` 为 §0.4 的常数），即可直接
  `exact pm12w4cTriChordSqueeze_p35 hax0 hu0 hw0 hv0 hncu hncw hncv hU hW hV
  h2u hau h2w haw h2v hav hdist hduw2m hgwv hgvu hwule hvwle hord hbr1`。
  其中方位钉（hwule/hvwle/hord）由自由镖读给出：Branch-1 需要的三个
  钉 = DartHighHead@w（`π ≤ azim u w`）、DartHighTail@u（`azim w u ≤ π`）、
  DHighTail@v4（`azim w v4 ≤ π`）——三者在本波截断探针内已验证可从
  k5 gap-3 配置导出（被撤的装配件里最后一段即此装配，可从 git 历史的
  probe21 前版本回收）。
* R-w3c-1 Branch-2：联合 X/E_dag 证书（X(ψ) 的 √-界 + 逐段有理化），
  估 150–250 行。
* R-w3c-2：4 子情形 × Branch-1 型装配 + 联合 X，估 250–400 行。

## 5. 纪律账

- 主仓 tracked 零改动（只读）；工作区 /tmp/lane_pm12w4c；零 lake；
  `.lake/` 未触；`/tmp/lfainteg/` 未触。
- 陈述冻结：base v3 全部 W1–W3c kit、G7 树、根 sorry 逐字未动
  （diff 纯插入 +548/−0，构造三分校验 ✓）。
- 新件零 sorry / 零 native_decide / 零 open Classical；
  4 件 `#print axioms` 全 standard-three。
- 数值常数全部沿用既有精确分数形（2719/3969、10601/80000、967039/15752961、
  9911/10000、7284/10000、69399/80000、1067089/62500、1033/250、
  417934835/317520000 型和均由 norm_num/精确有理运算支撑）。

## 6. 预算自报（2×）

- 工具调用 ≈ **78**（读快照/仓/文件 22、探针编译 23、文件写改 18、
  校验交付 9、其余 6）——110 限内；2× 口径 ≈ 156，超支（探针迭代
  22 轮远超预估）。
- 墙钟 ≈ **215 min**（预算 120 超支 ~80%；主因：① Lean 环境坑轮
  （`Σ` 词法、`le_or_lt`/`cos_nonneg` 本版缺名、 ℕ-numeral 默认、
  `hcase.le` 分支方向、set-local defeq 膨胀致 linarith 静默失败）——
  8 轮全文件级迭代；② 三弦挤压的分支方向两度误置，靠数值边界复核
  才钉死；③ 环境漂移（oleans 重建致基座尾段 14 errors）占用一轮
  诊断）。
- 全文件直译 2/1（如实超）、axcheck 1/1、截断探针 22 轮。
