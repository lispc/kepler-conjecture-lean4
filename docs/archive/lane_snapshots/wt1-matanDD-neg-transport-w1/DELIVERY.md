# DELIVERY — lane `wt1-matanDD-neg-transport-w1`

**任务**：补齐 G3 最后缺口 —— 负支 `matanDD` 的**端点相干/区间传输**（发射主工车道的
DD 槽需要覆盖 204 整段负叶 + 255 跨零叶）。

**状态**：`COMPLETE`。纯新增单文件 `lean/Kepler/Text/TaylorSecond/MatanDDNegTransport.lean`
（595 行，1 hunk）；**22/22 声明 `#print axioms` = `[propext, Classical.choice, Quot.sound]`，
零 `sorryAx`**；RC=0 / error=0 / warning=0；主仓 tracked 零改动。

---

## 0. 结论速览（给编排者）

1. **主产品 = 单调路线**：先探针定号（PR-55 要求）证明 `matanDD = matan''
   在 (-1,∞) 上严格递减`（等价 `matan''' t = −∫₀¹ 6u⁶/(1+tu²)⁴ du < 0`），
   再由 `lkB_matanDD_slot_from_matan` 给出**生成器直接可用**的
   「精确有理 t 区间 + 端点 matan 括线 → 精确有理 DD 区间」。
   **负叶、跨零叶、正叶同一陈述覆盖**（无 `TI.hi < 0` 限制）。
2. **默认路线偏离说明（须记账）**：工单「优先方案」设想的是 *factor-interval 端点版*
   （不引入 DD 单调性）。实测该路线被下面两条硬件事实否决为主路线，
   改用单调路线（仍保留 factor-interval 版作为独立回证，见 §5）：
   - 跨零叶（255）**根本不可用**：`lkB_matanDD_ops_neg` 的 `inv` 槽要求 `2·TI < 0`
     与 `1+TI > 0` 同时严格定号，`TI.hi ≥ 0` 时直接不适用；而 `1/(2t)`、
     `1/(2t(1+t)²)` 在 0 附近发散（两项对消），任何有限 factor 括线在跨零槽上
     宽度按 `1/|t|` 爆炸。
   - 负叶（204）虽可用但宽度不可接受：实测 factor 版比端点版宽
     **2.1×–1.1e4×**（`scripts/probe_dd_neg.py` S6；如 `[-0.1,-0.01]`：
     宽 1055 vs 0.0932）。
   - 单调性是**真的**（不是猜的）：积分表示逐点给出 `d/dt matan'' < 0`
     对所有 `t > -1`，含负支与 `t=0`；探针 110 点严格递减 + 109 点
     `matan''' < 0`（S1）。
3. **`tI ∈ [tlo,thi] ⇒ ∃ 端点括线族 ⇒ matanDD tI ∈ [lo,hi]` 形态**已按工单给出：
   `lkB_matanDD_slot_from_matan`（matan 括线入口）/ `lkB_matanDD_slot_from_matanD`
   （matanD 括线入口）/ `lkB_matanDD_slot`（DD 括线入口，最通用）。
   产物与 `lkB_matanDD_ops_neg` **同接口不变式**（精确有理 t 区间进、精确有理 DD 区间出），
   兼容性见 §5。

---

## 1. 引理清单（22 条声明，全部 `#print axioms` 恰标准三）

文件：`lean/Kepler/Text/TaylorSecond/MatanDDNegTransport.lean`，namespace
`Kepler.Text.TaylorSecond`，import 仅 `MatanNegKit` + `Wt1MatanDDAnti`。

### §1 导数闭式（推广已落库正支 `matanDD_hasDerivAt_of_pos`）

| 声明 | 陈述 |
|---|---|
| `lkB_matanDD_hasDerivAt` | `-1 < t → t ≠ 0 → HasDerivAt matanDD (15(1/(1+t)−matan t)/(8t³) + 5/(4t²(1+t)²) + 1/(t(1+t)³)) t` |

### §2 分子定号（唯一的新解析件）

| 声明 | 陈述 |
|---|---|
| `lkB_matan_le_rat_neg` | `-1 < t → t < 0 → matan t < (15+40t+33t²)/(15(1+t)³)` |

证明路线：`u=√(−t)`、`s=u²=−t`，用**已落库** `nb12w_artanh_le_sub7`
（`artanh u ≤ u+u³/3+u⁵/5+u⁷/(7(1−u²))`，Wt1TowerKit:216）除 `u` 得
`matan t ≤ 1+s/3+s²/5+s³/(7(1−s))`，再与目标比较；差值有**全正系数恒等式**（sympy 证，S4a）
```
(15−40s+33s²)/(15(1−s)³) − (1+s/3+s²/5+s³/(7(1−s))) = s³(16/35 + 2s/105 + 2s²/35)/(1−s)³ > 0
```
（无需 Bonnet/单调性；避免了 negkit factor 路线。）

### §3 负支严格单调

| 声明 | 陈述 |
|---|---|
| `lkB_matanDD_deriv_neg_of_neg` | `-1 < t → t < 0 → deriv matanDD t < 0`（合式 `N(t)/(8t³(1+t)³)`，`N>0`、分母<0） |
| `lkB_matanDD_strictAntiOn_neg` | `StrictAntiOn matanDD (Set.Ioo (-1) 0)` |

### §4 可去奇点的极限（跨零粘合的关键）

| 声明 | 陈述 |
|---|---|
| `lkB_matanDD_tendsto_zero` | `Tendsto matanDD (𝓝[≠] 0) (𝓝 (2/5))` |
| `lkB_matanDD_continuousAt_zero` | `ContinuousAt matanDD 0`（价值 `matanDD 0 = 2/5`，已落库 `matanDD_zero`） |

证明路线：用**已落库** both-branch 三次括线 `nb12w_matan_bracket3`
（`|matan t − (1−t/3+t²/5)| ≤ (4/21)|t|³`，`|t| ≤ 1/4`，Wt1TowerKit:417）把余项压到
`|(3/(4t²))δ| ≤ |t|/7 → 0`；被「修复」的项是无极点有理函数（sympy 证，S4b）：
```
−(3/(4t²))(1/(1+t) − (1−t/3+t²/5)) − 1/(2t(1+t)²) = (2/5 + t/20 + 3t²/20)/(1+t)²,  值 = 2/5 at t=0
```

### §5 全支反单调（DD 槽的充分条件）

| 声明 | 陈述 |
|---|---|
| `lkB_matanDD_zero_le_of_neg` | `-1 < x → x < 0 → matanDD 0 ≤ matanDD x` |
| `lkB_matanDD_le_zero_of_pos` | `0 < y → matanDD y ≤ matanDD 0` |
| `lkB_matanDD_antitoneOn` | **`AntitoneOn matanDD (Set.Ioi (-1))`** |

粘合依据：`matanDD y ≤ 2/5 ≤ matanDD x`（`y>0>x`）+ 两侧 `StrictAntiOn`
+ 左/右极限（§4）。**注意：`(-1,0)` 内单调方向为「越小越大」**（DD 在 `-1+` 侧 → +∞），
端点括线必须**反序配对**。

### §6 传输/生成器接口（终产品）

| 声明 | 陈述 | 用途 |
|---|---|---|
| `lkB_matanDD_transport` | `-1 < lo → lo ≤ t → t ≤ hi → Dl.mem (matanDD lo) → Dh.mem (matanDD hi) → (mk Dh.lo Dl.hi).mem (matanDD t)` | 实数端点万能运输 |
| `lkB_matanDD_slot` | 同上，`TI : QInterval`（ℚ）、端点 DD 括线进 → `∀ t ∈ TI` | 最通用槽形（任意端点 DD 括线） |
| `def lkBDDpt` + `lkBDDpt_mem` | `V.mem (matan tI) → tI ≠ 0 → (lkBDDpt V tI).mem (matanDD tI)` | matan 点到 DD 点括线（同端点配对） |
| `def lkBDDpt_of_matanD` + `lkBDDpt_of_matanD_mem` | `MD.mem (matanD tI) → tI ≠ 0 → ...` | matanD 点到 DD 点括线（矩形算术） |
| `lkB_matanDD_slot_from_matan` | `-1<TI.lo → TI.lo≤TI.hi → TI.lo≠0 → TI.hi≠0 → Vl.mem(matan TI.lo) → Vh.mem(matan TI.hi) → ∀ t∈TI, (mk (lkBDDpt Vh TI.hi).lo (lkBDDpt Vl TI.lo).hi).mem (matanDD t)` | **发射主工车道直接用**（负叶/跨零/正叶） |
| `lkB_matanDD_slot_from_matanD` | 同上，端点 `matanD` 括线进 | matanD 入口变体 |
| `lkBDD_zero_mem` | `(const (2/5)).mem (matanDD 0)` | 零端点精确值 |
| `lkB_matanDD_slot_zero_hi` | 槽 `[TI.lo, 0]`：`(mk (2/5) (lkBDDpt Vl TI.lo).hi)` | 跨零叶在 0 处劈开的左半 |
| `lkB_matanDD_slot_zero_lo` | 槽 `[0, TI.hi]`：`(mk (lkBDDpt Vh TI.hi).lo (2/5))` | 右半 |
| `def lkBddOpsNeg` + `lkB_matanDD_ops_neg_slot` | 落库 `lkB_matanDD_ops_neg`（经 `lkB_matan_neg_slot`）的槽形包装 | **不依赖 DD 单调性**的独立回证（负槽） |

---

## 2. 验收：`#print axioms` 原文（`logs/ddneg8.log`）

命令（车道协议：PPID 自检 + lean 进程槽 ≤2 起 + `nice -n 19` + memlim 12 GB + 主池单文件直编；
**未用 lake build**）：
```
bash scripts/compile_one.sh Kepler/Text/TaylorSecond/MatanDDNegTransport.lean ddneg8
```
输出（全 22 条逐字）：
```
'Kepler.Text.TaylorSecond.lkB_matanDD_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matan_le_rat_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_deriv_neg_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_strictAntiOn_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_continuousAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_zero_le_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_le_zero_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBDDpt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBDDpt_of_matanD_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_from_matan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_from_matanD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBDD_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_zero_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_zero_lo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_ops_neg_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBDDpt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBDDpt_of_matanD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBddOpsNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
```
`grep -c sorryAx logs/ddneg8.log` = **0**。`error` = 0，`warning` = 0，RC=0；
峰值详见日志末 `/usr/bin/time -l`（5.82 GB peak RSS，4.79 s wall）。

**消费方证据**（`ProbeSlotFull.lean`，同一编译单元；`logs/probeslot7.log`）：RC=0、
29/29 条 `#print axioms` 恰标准三（19 模块 + 10 条探针定理）、零 `sorryAx`；
探针含**跨零槽** `[-1/10,1/10]` 与负槽 `[-1/2,-1/10]` 的真实实例化 + 区间非空
（由运输本身在端点处取得 `le_trans h.1 h.2`，无需大有理计算 = LeafChain「空区间=驱动 bug」检查）。

---

## 3. 自检表（全精确，PR-55）

### 3.1 `scripts/probe_dd_neg.py`（25 checks / **0 failures**；`logs/probe_dd_neg.log`）

| 组 | 内容 | 结果 |
|---|---|---|
| S1a | DD 在 110 采样点（(-1,0) 密采 + 跨 0 + 正支）严格递减 | 0 违例 |
| S1b | `matan''' = −∫₀¹ 6u⁶/(1+tu²)⁴du < 0` 109 点 | 0 违例（**先于形式化定号**） |
| S1c | `DD(−1e−6)=0.400000857 > DD(0)=0.4 > DD(1e−6)=0.399999143` | OK |
| S2a | 导数合式 `N/(8t³(1+t)³)` ≡ 数值 d/dt DD（49 负样本，200 dps） | 最大误差 < 1e−25 相对 |
| S2b | 分子 `N>0` on (-1,0)（400 点，最小 8.51e−7 @ t=−0.004988） | OK |
| S3 | 引理 N：`matan t < 有理界`（500 点，最小间隙 2.95e−8 @ t=−0.003993） | OK |
| S3b | `nb12w_artanh_le_sub7` 上界 200 点 | OK |
| S4a–d | 4 条 sympy 恒等式（引理 N 差值 / F(t) 消极点 / F(0)=2/5 / 导数合式） | 全部 `simplify == 0` |
| S5 | 9 个槽（负/跨零/正）端点相干括线含 19 内点；含 `[-0.001,0.001]` | 全部包含 |
| S5b | **错配配对**（混用两端）产出错框 → 同端点配对要求被实证 | OK |
| S6 | factor 版（`lkB_matanDD_ops_neg` 槽）**: 健全但宽 2.1×/74.8×/1.13e4×** | OK |

### 3.2 `scripts/probe_slots.py`（12 checks / **0 failures**；`logs/probe_slots.log`）

Lean `#eval` 打印 6 个端点有理数（num/den），Python 用**完全相同的定义**精确重算：

| 检查 | 结果 |
|---|---|
| V1 Lean == Python（D1.lo=0.501053683986, D1.hi=1.91190481598, D2.lo=0.325236127509, D2.hi=0.501887196758, FB.lo=−71.1038845876, FB.hi=34.464287066） | **6/6 bit-exact** |
| V2 负槽 `[-1/2,-1/10]` 21 采样（含端点）包含，最小余量 7.46e−5，宽 1.41085 | OK |
| V2 跨零槽 `[-1/10,1/10]` 21 采样（含 0），最小余量 7.59e−4，宽 0.176651 | OK |
| V3 区间非空（精确 Fraction）+ fallback 宽 105.568 vs 端点 1.41085（74.83×） | OK |

---

## 4. 生成器消费方式（发射主工车道）

接口不变式和 `lkB_matanDD_ops_neg` 一致：**输入精确有理 t 区间 + 端点 matan/matanD 括线，
输出精确有理 DD 区间**（`QInterval`，端点全 ℚ）。

```
-- 负叶 / 跨零叶 / 正叶统一调用（唯一前置：-1 < TI.lo）：
lkB_matanDD_slot_from_matan TI Vl Vh  h(-1<TI.lo) h(TI.lo≤TI.hi) h(TI.lo≠0) h(TI.hi≠0) hVl hVh
  : ∀ t, TI.lo ≤ t → t ≤ TI.hi → (mk (lkBDDpt Vh TI.hi).lo (lkBDDpt Vl TI.lo).hi).mem (matanDD t)
```
* **同端点配对**：`Vl ↔ TI.lo`（供上边），`Vh ↔ TI.hi`（供下边）；混配 = 空区间（S5b 实证）。
* `Vl/Vh` 由落库 `lkB_matan_neg_pt`（负端）与 `lk_matan_direct` / `lk_matan_wplus` /
  `lk_matan_u`（LeafKit，正端）给——**跨零叶两端各用各支**，正是 negkit
  `lkB_matan_transport` 的既有跨零用法。
* 端点恰为 0 的叶：用 `lkBDD_zero_mem`（精确 `2/5`）+ `lkB_matanDD_slot`（任取端点 DD 括线），
  或直接用 `lkB_matanDD_slot_zero_hi/lo`（0 处劈开的两个半槽）。
* `matanD` 数据在手时用 `lkB_matanDD_slot_from_matanD`（`matanDD = −(3/(2t))matanD − 1/(2t(1+t)²)`
  的纯矩形算术）。
* **注意方向**：DD 在 `(-1,∞)` 单调**递减**，区间恒为 `[hi 端下界, lo 端上界]`；
  `TI` 必须满足 `-1 < TI.lo`（`matan` 定义域），且端点不得为 0（否则走上面 0 的配方）。

---

## 5. 与 `lkB_matanDD_ops_neg` 的兼容性说明

| 维度 | `lkB_matanDD_ops_neg`（negkit `1aae10ca`） | 本件 `lkB_matanDD_slot_from_matan` |
|---|---|---|
| 输入 | 精确有理 `TI` + 槽级 `matan` 括线 `VI` | 精确有理 `TI` + **端点** `matan` 括线 `Vl,Vh` |
| 输出 | 精确有理 DD 区间（factor 积：`[3/(4 lo²),3/(4 hi²)]`、`(2TI)⁻¹`、`(1+TI)⁻¹` 全角积） | 精确有理 DD 区间（端点值 `lkBDDpt`,反序） |
| 覆盖 | 仅 `TI.hi < 0`（两倒数槽必须定号） | `-1 < TI.lo`，**含跨零** |
| 信任 | 不依赖 DD 单调性 | 依赖 `matanDD` 全支单调（本文件 §1–§5 证） |
| 紧度（审计槽） | 宽 2.1×–1.1e4× | 基准 |
| 关系 | **独立回证/回退**：`lkB_matanDD_ops_neg_slot` 保留同输入接口（端点括线 → 槽 `VI` → factor 区间），负槽可双证互检（D1 vs D5）；两者结论区间无包含关系（factor 版更宽但不必包含端点版 — 两者都含真值即可） | |

**同端点配对不变式**两版一致：`VI := mk Vh.lo Vl.hi`（negkit 侧经 `lkB_matan_neg_slot`），
本件侧 `(lkBDDpt Vl TI.lo).hi` / `(lkBDDpt Vh TI.hi).lo`。

---

## 6. 交付物 / 复现

* `patch.diff` —— 纯新增 1 文件 1 hunk（`@@ -0,0 +1,595 @@`），双侧 `a/lean/... b/lean/...`。
  三相检查：① `git apply --check`（主仓根）**PASS**；② 独立 scratch 树 `git apply` 后
  `wc -l` = **595** 且与车道源 `cmp` **byte-identical**（排除 negkit `PATCH_BAD` 空文件事故）；
  ③ 主仓 `git status --porcelain` **空**（tracked 零改动）。
* `scripts/`：`compile_one.sh`（槽协议 + memlim + time；`compile_probe.sh` 为 LEAN_PATH
  实验用，PR-36/9 记录：首含 Kepler/ 的 entry 独占解析 ⇒ 探针改用 `make_probe_full.sh`
  拼接同编译单元）、`probe_dd_neg.py`（S1–S6）、`probe_slots.py`（V1–V3）、`make_probe_full.sh`。
* `logs/`：`ddneg8.log`（终验）、`probeslot7.log`（消费方证据）、`probe_dd_neg.log`、`probe_slots.log`，
  以及各轮迭代（ddneg1–7）留痕。
* Lean 源副本：`MatanDDNegTransport.lean`（= patch 内容）。
* `evidence/`：`ProbeSlot.lean`（消费方探针源，lane 用）+ `ProbeSlotFull.lean`
  （由 `scripts/make_probe_full.sh` 与模块拼接成的单编译单元，`logs/probeslot7.log` 即它）。

## 7. 已知限制 / 未做

* **未做**：`matanDD''`（= `matan⁗`）或 DD 在 0 处的**导数** `-6/7`——本件只需要 DD 的
  *值*极限（跨零槽用），不需要 0 处可导；`HasDerivAt matanDD (-6/7) 0` 需 `matan` 四阶
  展开，未做。
* `-1` 邻域：DD 在 `-1⁺` 侧 → +∞（积分表示），故贴近 `-1` 的槽端点括线本身很大
  （`[-0.99,-0.5]` 宽 5.05e3）——这是**数学真相**不是缺陷；若发射车道需要更紧，
  只能把叶细分到远离 -1，或对 DD 做专门分段（未在工单内）。
* 探针只覆盖 9 槽 + 2 个真实实例化；生成器全量 459 叶的覆盖是发射车道的责任。
* 本车道未触碰 `docs/`、AGENTS.md、主仓 tracked 文件；账本更新（pq §1/§8）留给编排者。
