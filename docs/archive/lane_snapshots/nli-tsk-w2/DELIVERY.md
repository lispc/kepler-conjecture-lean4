# DELIVERY — lane `nli-tsk-w2`（T1 零导数模板 → 剩余 5 条锥内 `nliTsk*`）

- 主仓：`~/repos/kepler-conjecture-lean4`。车道起点 HEAD **`5ed1bb16`**；
  收工时 HEAD 前移两笔（`03f0a970`、`09647f25`，**均 docs/scripts，零 `.lean` 改动**：
  `git diff --stat 5ed1bb16..HEAD -- '*.lean'` = 空），故本车道全部机器证据对新 HEAD 仍有效。
  `patch.diff` 生成于 `5ed1bb16`，在 `09647f25` 上 `git apply --check` **PASS**。
  工作树全程 `git status --porcelain` 空，tracked 零改动。
- 产物：`~/c17_backup/lane_snapshots/nli-tsk-w2/`（`patch.diff` / `DELIVERY.md` /
  `Evidence.md` / `logs/`）。
- 验收语言：`#print axioms`。工具链 `leanprover/lean4:v4.32.2`。

---

## 0. 一句话结论

**0/5 闭；止损交付。** 五条陈述经数值复核**全部为真**（不是被反证那类），但 T1 的
「零导数函数值区间证书」模板对它们**结构性不适用**：这五条是 **y-空间 `gamma4fgcy · lmfun`**
的银行，不是 T1/GXSA 的 x-空间 `solEuler/ldih` 环代数核（§1）。闭掉任一条需要的是
**x-空间导数包络 kit**（仓库自己已判定 600–1,200 行/条）或 **全六轴变号的 cell/Bernstein
证书**（2 条：3,840–9,600 行/条），均超出本车道 ~450 行 / 3 轮结构性止损线。

本轮唯一落地的机器检查新内容：**`hminus ≤ 1.23176` 的上夹**（`NliBanks17`，5 定理，全标准三）。
它是 `nliTskRIBCYXUsym` 的**必要条件**——没有它，该银行的陈述甚至不被已有包络蕴含（§4）。

---

## 1. 工单勘误：T1 模板为什么套不上（机器证据）

工单写「把 T1 的零导数模板套到剩余 5 条」。事实：

| 事实 | 证据 |
|---|---|
| T1（`nliTskGXSA`）的核是 x-空间 `1/12 − AΣsolEuler + BΣldih`，全 `ring` 可展开 | `PackingAuto21.lean:268-283`；`NliBanks10.lean:225`（`gxsaMain`）；`NliBanks15/16` 的六轴 `ring` 因式分解 |
| 五条目标的核是 `gamma4fgcy y1..y6 lmfun`：`volY − vol4f`，含 `Real.sqrt`/`atn2`/`lmfun` | `PackingAuto21.lean:308`（XLLIPLS）/`:316`（WKGUESBsym）/`:326`（sharpv2）/`:334`（IYOUOBFsym）/`:343`（RIBCYXUsym）；`PackingAuto20.lean:123`（`gamma4fgcy`）|
| 角点走动所需的 `Δ(xᵢ)−Δ(c) = ±(xᵢ−c)·Sᵢ` 型 `ring` 恒等式**不可能**对这些核写出（超越函数） | 上面两行；`NliBanks15.lean:53-152` 的 6 个 `walk` 仅对 `deltaX` 成立 |
| 唯一的 y→x 桥 `p21k_gamma4fgcy_div_sqrtdelta` 是 `private` 且吃**未证**的 `p21k_euler_anchor` | `PackingAuto21.lean:10992`（`private theorem`）、`:10949`（`def p21k_euler_anchor : Prop :=`，全文无证明）；`EulerAtn2Kit.lean:21-27` 记录同一缺口 |
| 仓库自己的工单也把这类核归到 x-空间导数 kit，而不是 T1 模板 | `docs/workorders/2026-11-06/w3-xspace-deriv-kit.md` §0 |

即：**工单里的「照抄 T1 结构」在陈述层就落不了地**。这不是实现难度问题，是核的代数形状不同。
（本轮把这一点按 AGENTS §7 记录为勘误，并以机器证据为准。）

---

## 2. 五条逐条判决（数值 + 结构）

数值口径：float64 参考实现逐字镜像 `SphereKit`/`IneqClosureDefs`/`PackingAuto20`
（含 Lean junk 语义：`sqrt x = 0 (x<0)`、`a/0 = 0`），先过四个定义锚（与精确值差 ≤1.3e−16），再与仓库 60 位 mpmath 侦察（`nli-sign-scout2`，IVB dps60）逐条交叉验证。脚本与原始输出见
`Evidence.md` §5 / `logs/numerics.log`。`hminus = 1.2317544220903045…`，`2hminus = 2.463508844…`。

| # | 目标 | 盒 | 结论的核 | 盒内最小值 | argmin | 余量 | 判决 |
|---|---|---|---|---|---|---:|---|
| 1 | `nliTskXLLIPLS` | `[2hplus,√8]×[2,2.01]²×[2hplus,2.8]×[2,2.01]²` | `0 < γ4` | **+1.583848e−2** | `(√8,2,2,2.8,2,2)` | 大 | 真 |
| 2 | `nliTskRIBCYXUsym` | `[2.001,2hminus]×[2,2hminus]⁵` | `0 < γ4 ∨ 8 个排序支` | **+8.233756e−5** | `(2.001,2,2,2,2,2)` | 1e−4 级（且靠 `hminus` 第 6 位） | 真（**但见 §4**） |
| 3 | `nliTskWKGUESBsym` | `[2hplus,√8]×[2.01,2hminus]×[2,2hminus]×[2hplus,√8]×[2,2hminus]²` | `0 < γ4 ∨ 4 个排序支` | **+8.533918e−3** | `(√8,2.01,2,√8,2,2)` | 中 | 真 |
| 4 | `nliTskIYOUOBFsym` | `[2hplus,√8]×[2.001,2hminus]×[2,2hminus]⁴` | `0 ≤ γ4 ∨ 3 个排序支` | **+1.312512e−4** | `(√8,2.001,2,2,2,2)` | 1e−4 级 | 真 |
| 5 | `nliTskIYOUOBFsharpv2` | `[2hplus,√8]×[2,2.001]²×[2,2hminus]×[2,2.001]²` | `0 ≤ γ4` | **0（精确）** | `(√8,2,2,2,2,2)` = `gamma4_at_sqrt8` | 0（非严格） | 真 |

定义锚校验（全部命中）：`γ4(2⁶)=0`（`gamma4_at_regular`）、`γ4(√8,2⁵)=0`（`gamma4_at_sqrt8`）、
`γ4(2hplus,2⁵)=2.412783872e−6`（`Gamma4ValCornerKit` 证 `[2.23e−6,2.62e−6]`）、
`γ4(2h0,2⁵)=−5.558935e−3`（`Gamma4ValCorner0` 证 `[−5.559154e−3,−5.558775e−3]`）。

**六偏导符号结构**（本车道独立复算，与仓库快照 `nli-sign-scout2/SIGNS2.tsv` 行 6/7/8/9/24
的 IVB dps60 认证符号**逐条一致**）：

| 目标 | ∂/∂y1 | ∂/∂y2 | ∂/∂y3 | ∂/∂y4 | ∂/∂y5 | ∂/∂y6 |
|---|---|---|---|---|---|---|
| XLLIPLS | **变号** [−2.60e−1,+4.87e−2] | 恒正 ≥1.859e−1 | 恒正 | **变号** [−2.53e−1,+4.87e−2] | 恒正 | 恒正 |
| WKGUESBsym | **变号** [−5.92e−1,+3.18e−1] | 恒正 ≥9.256e−2 | 恒正 | **变号** [−5.92e−1,+3.18e−1] | 恒正 | 恒正 |
| sharpv2 | **变号** [−2.08e−2,+5.62e−2] | 恒正 ≥1.311e−1 | 恒正 | **变号** [−1.14e−1,+2.05e−1] | 恒正 | 恒正 |
| IYOUOBFsym | **变号** [−7.01e−2,+2.75e−1] | 变号 | 变号 | 变号 [−1.14e−1,+4.63e−1] | 变号 | 变号 |
| RIBCYXUsym | **变号** [−8.85e−2,+3.88e−1] | 变号 | 变号 | 变号 | 变号 | 变号 |

由此得到**可用的归约骨架**（3 条）：y2,y3,y5,y6 四槽恒正 ⇒ 先把它们降到各自下界，
问题降为 **(y1,y4) 二维**；二维盒的极小恰在角点：

- XLLIPLS 二维：`min = +1.583848e−2` at `(√8, 2.8)`；
- WKGUESBsym 二维：`min = +8.533918e−3` at `(√8, √8)`（y2 固定 2.01）；
- sharpv2 二维：`min = 0` at `(√8, 2)` ⇒ 正是已证的 `gamma4_at_sqrt8`。

这与 PA21 自带的 `bank_TSKAJXYIYOUOBFsharpv2_of_reduce`
（`Gamma4SharpRoute.lean:76`，残槽 = `hmono` + `h2d`）完全吻合；另两条没有现成 `_of_reduce`，
但残槽形状相同。

---

## 3. 为什么一条都闭不掉（两道定量墙）

### 墙 A — 二维/六维核的 Lean 证明（3 条：XLLIPLS / WKGUESBsym / sharpv2）

要把上面的归约变成 Lean 定理，必须付两块：

1. **四个宽盒单调性** `∂γ4/∂y_i > 0`（i∈{2,3,5,6}，`y1∈[2hplus,√8]`、`y4∈[2,2hminus]` 自由）。
   现有 `Gamma4Feed.g4d_mono_y2..y6`（`Gamma4Feed.lean:17-261`）只在 **`[2,2.001]⁶`**；
   其底层是 `Gamma4Env`/`Gamma4EnvAtoms` 的**窄盒**原子包络（`x∈[4,4.004001]`），
   宽盒版本已被仓库判定不可用：
   - `Gamma4Wide`/`Gamma4WideD` 的**均匀宽盒** `[4,7.0267]⁶` 包络宽度 500–5,000×，
     `D2` 区间跨零；文件头明写 **WBL-1**「宽 D 包络无法恢复 `gamma4fgcy` 导数链所需的符号」
     （`Gamma4Wide.lean:28-35`、`Gamma4WideD.lean:26-34`）。
   - 「one-wide-slot」`B_k = [4,7.0267]⁵×[4,8]` 族的包络**不在树里**（`Gamma4Wide.lean:24-27`
     明列为剩余工作）；本车道需要的是 **two-wide-slot**（x1 与 x4 同时宽）的更细族。
   - 历史审计：`docs/priority-queue.md:220`「banks-close 3 条全 GAP（角点值已证，
     余 **x-空间导数包络 600–1,200 行**）」；`gamma4-w5` 的定量负结果
     （分片宽下限 3.57–3.61e−3；Lipschitz 需 N≥72/轴）。
2. **二维盒的证书**：XLLIPLS/WKGUESBsym 的二维极小在角点但**盒内导数变号**，
   只能做 cell/Bernstein；仓库 scout 给的量级是 **240–600 行/条**
   （`nli-sign-scout2/SIGNS2.tsv` 的 `est` 列，4 cells）。

两项相加 ≫ 450 行，且第 1 项是已知的结构性墙（不是本轮能翻的）。

### 墙 B — 全六轴变号（2 条：IYOUOBFsym / RIBCYXUsym）

六轴全部认证变号 ⇒ 无单调归约，必须 **64 cells** 的 cell 枚举证书：
scout 估 **3,840–9,600 行/条**（`SIGNS2.tsv`）。该量级直接超出本机/本车道上限。

### 结论

五条都不是「假陈述」型 BLOCKED（盒内最小值全为正，sharpv2 恰为 0 且该 0 已证），
而是**证明技术墙**型 GAP：缺的是 x-空间三/四宽槽原子包络与 2D/6D 变号证书。
按工单硬规则 6，带精确 gap 的止损交付。

---

## 4. 新资产：`hminus ≤ 1.23176`（`NliBanks17`）——为什么它是必要条件

`nliTskRIBCYXUsym` 的盒上界是 `y1 ≤ 2·hminus`。该银行**只在 `2·hminus` 落在负谷左侧时成立**：

- 沿 `t ↦ γ4(t,2,2,2,2,2)` 的零交叉在 **`t* = 2.4646137…`**（数值，见 `logs/numerics.log`）；
  `2·hminus = 2.4635088…`，余量 `t* − 2·hminus = 1.105e−3`，盒角值 `+9.804e−5`。
- 若只用手头既有包络 `1.23175 ≤ hminus < 1.3`（`NliBanks7.hminus_ge_123175` +
  `mi_hminus_prop`），`2·hminus` 可以大到 2.6；此时点 `(2.58,2,2,2,2,2)` 在盒内、
  **所有排序支全假**、且 `γ4 = −2.372770e−3 < 0` ⇒ 银行**假**。
  也就是说：**旧包络不足以蕴含该陈述**，任何证明都必须先把 `hminus` 用到 `marchalQuartic
  hminus = lmfun hminus` 这条等式上，把它往上夹。

本轮补上的正是这条（用等式 + 有理证书，不引入任何证书数据）：

- `Kepler.NliBanks17.nb17_hminus_le_123176 : hminus ≤ 1.23176`
  ⇒ `nb17_hminus_bounds : hminus ∈ [1.23175, 1.23176]`
  ⇒ `nb17_two_hminus_bounds : 2·hminus ∈ [2.4635, 2.46352]`
  ⇒ `nb17_two_hminus_lt_two_h0 : 2·hminus < 2·h0 = 2.52`（盒内无 `lmfun` 折点，省一路 kink 分裂）。
- 证明形状：`marchalQuartic h > lmfun h` 在 `[1.23176, 1.26]`（清分母后的四次证书，
  `h = 1.23176 + t`，`t∈[0,0.02824]`，清后差 `1.9146e−6 + 0.3434t + … > 0`）与
  `[1.26,1.3)`（`9h²−17h+3<0` 的端点凸性 + `lmfun=0`）；与 `hminus` 的等号矛盾。
- 5 件全部 `[propext, Classical.choice, Quot.sound]`（见 `Evidence.md` §2）。

**注意**：这条夹紧是**必要不充分**——它把银行从「不可蕴含」救到「可蕴含」，但 §3 墙 B
仍然挡在证明面前。价值在于：没有它，`RIBCYXUsym` 的车道连「起点正确」都谈不上。

---

## 5. 下一步工作单（精确到语句）

优先级按「最少的墙」排：

1. **`nliTskIYOUOBFsharpv2`**（墙 A，最小缺口）：
   - 目标 1（4 槽单调性）：`∀ y1 y4, 2hplus ≤ y1 → y1 ≤ √8 → 2 ≤ y4 → y4 ≤ 2hminus →
     ∀ y2 y3 y5 y6 ∈ [2,2.001], y_i ≤ y_i' ⇒
     gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2' y3' y4 y5' y6' lmfun`
     —— 即 `Gamma4SharpRoute.lean:77-84` 的 `hmono`。需要 **two-wide-slot** 原子包络
     （x1∈[7.0267,8], x4∈[4,6.065]），估 600–1,000 行。
   - 目标 2（`h2d`，`Gamma4SharpRoute.lean:85`）：`∀ y1 y4 (同上), 0 ≤ γ4(y1,2,2,y4,2,2)`。
     极小 = 0 在 `(√8,2)`（已证角点值）；数值上 `y4=2` 边 ≥ +2.4e−6（最薄在 `(2hplus,2)`），内部 ≥ +2e−2。
     这是 2D 非负证书：角点值已证，但两个方向的导数都变号，需要为该二维盒新建区间包络 + cell 划分；估 200–400 行（不含 §3 墙 A 的共用包络）。
   - 装配：`bank_TSKAJXYIYOUOBFsharpv2_of_reduce hmono h2d`（现成，`Gamma4SharpRoute.lean:86`）。
2. **`nliTskXLLIPLS`** / **`nliTskWKGUESBsym`**：同形（4 槽恒正 + 2D），
   但二维角点不是已证恒等式，需各自的**二维值证书**（`g4v_corner_value_bounds` 可用，
   但 `(√8,2,2,2.8,2,2)` / `(√8,2.01,2,√8,2,2)` 的 `solY/dihY` 区间数据要新建）。
3. **`nliTskIYOUOBFsym`** / **`nliTskRIBCYXUsym`**：全六轴变号，需 64-cell 变号证书
   （3,840–9,600 行/条），建议单开长车道；`RIBCYXUsym` 另须先并入本轮的 `NliBanks17`
   （`2hminus ≤ 2.46352`）。
4. 若编排者决定走 y→x 桥（`p21k_gamma4fgcy_div_sqrtdelta`）：必须先闭
   `p21k_euler_anchor`（6-元 Euler 立体角，~4.5k 行 HOL 链），不建议作为近期路径。

---

## 6. 交付清单与验收

| 项 | 值 |
|---|---|
| `patch.diff` | 新增 `lean/Kepler/NliBanks17.lean`（202 行）；`git apply --check` **PASS** |
| 新文件编译 | `nice -n 19 lake env lean Kepler/NliBanks17.lean` → **RC=0**，0 error（`logs/nb17_inrepo_compile.log`） |
| `#print axioms`（5 件） | 全部 `[propext, Classical.choice, Quot.sound]` |
| Assembly 岛协议 | `lean -o /tmp/nli-tsk-w2/out/Kepler/Assembly.olean Kepler/Assembly.lean` → **RC=0**，日志 0 个 `error`，olean 12,753,176 B |
| `:= sorry` 计数 | **62**（未变；本轮闭 0 条） |
| 根面 | `#print axioms Kepler.the_kepler_conjecture_e2e` = **625 行**（与基线 R 一致；本轮零扰动） |
| 五条目标现状 | `#print axioms` 仍含 `sorryAx`（未闭）——原始输出见 `Evidence.md` §1 |
| 主仓 | `git status --porcelain` 空；tracked 零改动 |

**一句话给编排者**：五条没有一条能被 T1 模板碰到（核是 y-空间 `gamma4fgcy`）；本轮把
`RIBCYXUsym` 的算术前提（`hminus` 上夹）机器检查地补齐了，并按仓库 scout 的定量数据把
剩下三条（sharpv2/XLLIPLS/WKGUESB）压到「4 槽单调性 + 2D 证书」的精确形状。
