# DELIVERY — pm12-w2b（pmPlaneCrowding Wave 2b：G5 唯一真数学前沿 hG5sub4720）

日期：2026-10-28。仓：~/repos/kepler-conjecture-lean4（**主仓零改动**，只读）。
工作副本 = 编排者 rebase 后的 34,626 行树（/tmp/lane_pm12w2b/LA35.lean）＋本车道 kit
409 行纯插入于 W1 kit 树末（:8338 之后、`pmPlaneCrowding` docstring 之前）＝
**LA35.w2b.lean 35,035 行**。diff 与 W1 插位点无冲突（W1 块 :7468–8338 逐字未动）。

## 0. 一句话结论

**hG5sub4720 在整根 `[2, ∞)^4` 带上闭合**（全四投影范数 ≥ 2 的 k=6-d=3 配置一律死，
不需要任何跳弦上界 399/100、不需要跳弦对 π 界）——依据是 `pmCountK6_p35` 的 k=6
计数合取把六条连续弦钳到 `2*h0 = 63/25`（远紧于 CAPSTONE 消费的 cstab = 301/100），
按 63/25 窗重建 pm16 双弧夹杀、钳位从 47/20 一路放松到环带地板 2。余留 = 深轴带
`(0, 2)`（投影几乎落在镖轴上），见 §4 诚实边界。

## 1. 产物（本目录 + /tmp/lane_pm12w2b 终态）

- `kit-pm12w2b.diff` — 纯插入 patch（头 `--- …/lean/Kepler/Text/LocalAuto35.lean` /
  `+++ pm12w2b.patched.lean`，基线 = 34,626 行 rebase 树）；/tmp 自测
  `git apply --check` OK ＋ round-trip `cmp` IDENTICAL。
- `probe1.log` — 截断探针终轮（:1–8338 + kit + `end`，8,7xx 行）EXIT=0 / 0 error。
- `probe_full.log` — **全文件直译 1 轮 EXIT=0 / 0 error**。
- `axioms.log` — axcheck 孪生（全文件 + 10 条 `#print axioms`）EXIT=0，
  **10 件全部 standard-three** `[propext, Classical.choice, Quot.sound]`，零 sorryAx。
- `LA35.w2b.lean` / `LA35.ax.lean` — 全文件终态 ＋ axcheck 孪生（/tmp 终态）。

冻结校验：diff 为纯插入（`8338a8339,8747`，409 行）；`pm12HrootTree_p35` 与 W1 kit
全部件逐字未动；根 sorry 槽 :8454 → :8863 平移未动（tactic 级 census 1→1）；
新件零 sorry / 零 `open Classical` / 零 native_decide / 零 admit。

## 2. 义务面刻画（任务 2）— hG5sub4720 的析取到底欠什么

W1 槽（LA35 :7873–7892）= 四 ⊥ + 四 ≠0 → 五选一析取：A（全 ≥47/20）｜B/C/D/E
（恰一 small，**析取支内夹**跳弦 ≤399/100 ＋ 跳弦对 π 界）。以 s = 四投影
(y1',y2',z1',z2') 落在 47/20 之下的个数为轴：

| 区域 | 组合数 | W1 状态 | 本波状态 |
|---|---|---|---|
| 0 small | 1 | 框 A（CAPSTONE） | **照死**（`[2,∞)^4` ⊃ 框 A 区，且不需要 399/100） |
| 恰 1 small，small ∈ [2, 47/20) | 4 | 框 B–E（欠 399/100 ＋ hpiu） | **照死**（同上带；欠条永不 invoiced） |
| 恰 1 small，small ∈ (0, 2) | 4 | 框 B–E（欠同上） | **开放**（深轴残差，§4） |
| 多重 small（同弧 {y1',y2'}/{z1',z2'}、跨弧 {y1',z1'}/{y1',z2'}/{y2',z1'}/{y2',z2'}、3 个、4 个） | 6+4+1 = **11** | **完全无框**（W1 §4 诚实缺口） | **`(0,2)` 外全部照死**；`(0,2)` 内开放 |

即：**多重 small 交集区的追加义务在“投影不全深轴”前提下全额闭合**——11 种组合
一概不需要逐框再分派（路线 a 的“两两查表”不必做）：63/25 窗把三步弧的总方位
位移钳到 `3 * arccos(1031/5000) ≈ 234.3°`，而 far-split 强制两支对角方位一支
`< 2π − β ≈ 262.4°`、一支 `≤ β ≈ 97.6°`——双弧同时 ≤234.3° 与之一 >262.4° 矛盾
（这一步吃 `azim_compl` 补角读数，pm16 CAPSTONE 尾部逐字同构）。

## 3. 闭法（路线 b/c 合流：pm15 分数帽法 × k=6 计数合取）＋ 新件清单

10 件全 private `_p35`（行号 = kit2b.lean / 插入后 LA35.w2b.lean :8339 起）：

| # | 件名 | 陈述要点 |
|---|---|---|
| 1 | `pm12w2bCapFracK6_p35` | `2 ≤ p → 2 ≤ q → 1031/5000 ≤ (p²+q²−(2h0)²)/(2pq)`。最小点 (2,2)；`(p−2)(q−2)` 展开 ring-locked：`5000(p²+q²) − 2062pq − 31752 = 5000(a−b)² + 7938ab + 15876a + 15876b` |
| 2 | `pm12w2bStepCapK6_p35` | 双端 ≥2 的投影对：clean far window ⟹ `azim ≤ arccos(1031/5000)`（≈78.1°） |
| 3 | `pm12w2bPhiCapsK6_p35` | `arccos(1031/5000) ≤ 2π/3 ∧ cos(3·arccos(1031/5000)) ≤ −1/2`（三倍角 ≈234.3°，对 −10601/80000 = cos β 余量极大；`pmOrthoCosThreeMul_p35` + norm_num） |
| 4 | `pm12w2bAzimWindowFarC_p35` | **任意帽 C 的 clean far window**（pm14 窗去 cstab 化；⊥ 对 + C ≥ 0 + dist ≤ C + azim ≤ π） |
| 5 | `pm12w2bProjChordLe_p35` | 投影弦继承（去帽化）：`dist u y' ≤ dist u y`（Pyth 恒等式 + sq 反证） |
| 6 | `pm12w2bMidArcFarK6_p35` | 三步弧 `u→y1'→y2'→w`：链等式 ＋ 三条 63/25 far 窗（近窗不打包——夹杀只吃帽） |
| 7 | `pm12w2bArcBigKillK6_p35` | 单弧大杀：四端范数 ≥2 ＋ 63/25 窗 ⟹ `azim u w + β < 2π`（复用 pm16 泛型引擎 `pmOrthoOffArcThreeCapGen_p35` 逐字） |
| 8 | `pm12w2bEdgeLe2h0_p35` | **k=6 连续弦 2h0 帽**（= W1 `pm12EdgeLeCstab_p35` 的计数合取版）：`pmCountK6_p35` 于残差读出，wrap 情形按除法比较二分（no-wrap：`(i+1)%k = i%k+1`；wrap：`i%k = k−1 ∧ (i+1)%k = 0`，`Periodic2 s.b` 运输） |
| 9 | `pm12w2bTwoArcSqueezeK6_p35` | **THE 多重交集区杀**：pm16 CAPSTONE 全前提面（e/f 弦帽换 63/25、四钳位换 `2 ≤`）→ False |
| 10 | `pm12w2bG5sub4720K6_p35` | **槽形闭合件**：结论 = hG5sub4720 析取**逐字**；前提 = 槽面（四 ⊥ + hNe）＋ k=6-d=3 配置面（63/25 弦帽、环带、表示、对角、20 项方位喂料中的 h1/h2/g1/g2/hp1-3/hq1-3）＋ 四投影 `2 ≤`。体 = `exfalso` + 件 9 |

**exact 实例化行**（后续波总装、拆 `hG5sub4720` 槽时逐字可用；树内 :8266 处
`hdisj` 的替代供给）：

```lean
-- 弦帽升级（树内 k=6 分支已有 hk6v : s.k = 6；替代 leA..leF 的 cstab 形）：
have eA : dist (vv a6) (vv (a6+1)) ≤ 2 * h0 := pm12w2bEdgeLe2h0_p35 hscs hBB hk6v a6
have eB : dist (vv (a6+1)) (vv (a6+2)) ≤ 2 * h0 := pm12w2bEdgeLe2h0_p35 hscs hBB hk6v (a6+1)
-- … eC (a6+2), eD (a6+3), eE (a6+4), eF (a6+5) 同型（f3 = eF 经 hx6 平移）。
-- 带 case：
by_cases g2all : (2:ℝ) ≤ ‖y1'‖ ∧ (2:ℝ) ≤ ‖y2'‖ ∧ (2:ℝ) ≤ ‖z1'‖ ∧ (2:ℝ) ≤ ‖z2'‖
· -- [2,∞)^4：槽析取直接成立（无需 hG5sub4720、无需 399/100、无需 hpiu）
  exact pm12w2bG5sub4720K6_p35 hax0 hu0 hw0 hy1o hy2o hz1o hz2o hNe hU hW
    hy1r hy2r hz1r hz2r (hann a6).1 (hann a6).2 (hann (a6+3)).1 (hann (a6+3)).2
    g2all.1 g2all.2.1 g2all.2.2.1 g2all.2.2.2 eA eB eC eD eE eF hdist hdiagUW
    g1 g2 gp1 gp2 gp3 h1 h2 hq1 hq2 hq3
· -- 深轴残差 (0,2)：§4
```

（其中方位十件 g1/g2/gp1-3/h1/h2/hq1-3 即树内 `hFeed` 解构出的同名件；π 界是窗
引理的 `[0,π]` 前提，hFeed 供给即可——本件**不**消费 τ/στ 反向读数与任何跳弦数据。）

## 4. 诚实边界（余留欠条，逐条）

1. **深轴带 `(0, 2)`**：某投影范数 < 2 时 63/25 分数帽退化（分数 → −∞，窗 → π），
   件 9 不再供出矛盾。这是 pm16 手检记录的“r ∈ [2, ~2.05] 幸存缝隙”的方位角对偶
   残差（pm9 micro-azimuth 现象区）。杀法候选（未做）：邻镖半空间全消费（RECON
   R1 缓解 ③）或 HOL fully-surrounded 平面性传播（④）。**量级**：需要新不变量，
   不是工程件。
2. **hFeed（R2，pm12-w2a 道）**：件 10 的 π 界前提（gp1-3/hq1-3 及序前提）来自
   方向喂料；本波未供喂料来源，与 W1 口径一致。
3. **hR3axis（R3，pm12-w2a 道）**：`≠ 0` 仍显式；`(0,2)` 深轴带是 R3 的邻域。
4. **框 B–E 的 399/100 跳弦帽与 hpiu**：在 `[2,∞)^4` 带内**不再被任何消费者需要**
   （件 10 的析取支由 False.elim 供给）；它们仅在未来若有人要杀 `(0,2)` 深轴带时
   才重新入账。
5. pm12K6Arc3 的五框派发体逐字未动；件 10 是**旁路供给**（总装时按 §3 的
   by_cases 把 hG5sub4720 槽在 `[2,∞)^4` 上兑现），hG6k5/hG6k6d2（w2a 道）不动。

## 5. 环境坑账（本轮新增）

- `pow_le_pow_left₀ (h1 : 0 ≤ a) (h2 : a ≤ b) n`——首参是**底数**的非负性；帽平方
  时传 `C ≥ 0` 会撞成 `C² ≤ ?²`（pm13 件里的 `(by simp : 0 ≤ dist …)` 惯例别改）。
- `Periodic2 f n : ∀ i j, f (i+n) j = f i j ∧ f i (j+n) = f i j`——是**加法形**，
  没有 mod 形；残差对 (i%k, (i+1)%k) 的 b-表读数必须按除法比较二分（wrap 情形
  `(i+1)%k = 0 ∧ i%k = k−1`，用 `(hbper (k−1) 0).2` 把 `f (k−1) (0+k)` 折回）。
- `rw [heq] at h2` 方向坑：`heq : i / k = (i+1)/k` 要把 h2 里的 `(i+1)/k` 换掉得用
  `rw [← heq]`。
- `Eq.trans` 不吃 `(h : a = b).trans (hle : b ≤ c)` 以外的组合——`a = b` ＋ `b ≤ c`
  直接 `.trans` 可以，但 goal 侧要先 `rw [← h]` 而非 `▸`（▸ 方向歧义费轮次）。
- omega 复合原子：`(i/s.k + 1) * s.k` 与 `i/s.k * s.k` 是两个无关非线性原子——必须
  先 `ring`-等式把前者展开（`hexp`）再 omega（W1 §5 的 R5 细化的又一实例）。
- `norm_num [h0]` 继续可靠：`(2:ℝ) * h0 = 63/25` 与 `0 ≤ 2 * h0` 都过。

## 6. 纪律账

- 主仓 tracked 零改动；工作区 /tmp/lane_pm12w2b（自建）；零 lake；未触 `/tmp/lfainteg/`。
- 探针：`LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean -M 16000` 单进程串行，
  发探针前查行。轮次：截断 3 ＋ 全文件 1 ＋ axcheck 孪生 1 = 5（全文件直译 1/2，
  第 2 轮按快照惯例为 axcheck 孪生）。
- 新件 10 全 private；`pmPlaneCrowding_p35`/`pm12HrootTree_p35`/W1 kit 陈述逐字
  未动（diff 纯插入 + round-trip cmp 双向校验）；禁词扫描 clean。
- 下游：census 2→2 不变（根 sorry 未填，总装归后续波）；TECOXBMv2 链不变。

## 7. 工具调用自报（2×）

- 会话工具调用 ≈ **40**（读仓/快照 16、探针编译 5、文件写改 9、校验交付 6、其余 4），
  预算 110 内；未满 55 故无中途简报节点。墙钟 ≈ 75 min，预算 120 min 内。
- 编译轮次见 §6；全文件直译 1/2（axcheck 孪生 1/2）。
