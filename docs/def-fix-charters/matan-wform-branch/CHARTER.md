# DEF-FIX 章程 · tag-8 `dMatan` 值通道 `t > 1` w-form 支

立案：2026-11-29。用户明批「w-form DEF-FIX：好」。
触发：`wt0-cells7-r1-w1` 收线 PARTIAL——cell2/4/5/6/7 的失败叶 DP matan 实参
`4·a1·Δ/Δ4²` 达 **2.0–2.7**，shipped `dP3` 只在 `t ∈ [0,1]` 有效（点态误差
**0.1–1.5**；cell5 pass0 m3：t=2.541，P3 下界 −0.897 vs 真值 0.634）；三轴各分裂
一次仍 −1.59e−2 ⇒ **细分无解**。这是当前表示的缺口，不是数学假命题。

## 1. 对象与锚

| Lean 目标 | 原版锚 |
|---|---|
| `Wt0Jet.dMatan`（tag-8 值通道） | HOL `sphere.hl:728-731` 的 `matan t = atan(√t)/√t`（t>0），定义域 `(-1,∞)` |
| 现有正支 | `dP3 t = [1 − t/3 + t²/5 − t³/7, 1 − t/3 + t²/5]`，`t ∈ [0,1]` |
| 现有负支 | order-9 artanh（`wt0-matan-neg-w1`，`t ∈ (-1,0]`） |
| **新 w-form** | `atan(q) = π/4 + atan((q−1)/(q+1))`，`q = √t > 1`；`matan t = (π/4 + atan(u))/q`，`u=(q−1)/(q+1) ∈ (0,1)` |

`π/4` 用 `dP3 1` 的现有有理括号；`atan(u)` 用 `dP3 u`（`u∈[0,1]`）；`q` 用有理
sqrt 括号 `ql² ≤ t ≤ qh²`（`0 < ql ≤ qh`）。不需要 `Nat.sqrt` 内核归约。

## 2. 裁定

批准在 tag-8 **值通道**加 `t > 1` 的 w-form 支（正支 `dP3` 只在 `t≤1` 用；跨 1 盒
用两支 hull）：

- `t.lo > 1`：w-form 括号（`dP3(π/4)` + `dP3(u)`）除以 `[ql,qh]`；
- `t.lo ≤ 1 < t.hi`：hull（`dP3` 端点与 w-form 端点）；
- `t ≤ 1`：**byte-identical** 现有路径（cell0/1/3 证书不重发射）；
- 一阶/二阶通道**优先保持现有 `dB13 = [-1/3,0]` / `dB2 = [0,2/5]`**（`matanD`/
  `matanDD` 在 `t ∈ [0,∞)` 上的界；由 lane 用 landed 单调性/导数引理复核）；
  若 `t>1` 处需要更紧/不同界，按 DEF-FIX 记录，不得把只在 `t≤1` 成立的常数
  外推到 `t>1`；
- sqrt 数据：证书必须携带/字面量化 `ql² ≤ t ≤ qh²`；若需新字段/新 tag，取最小
  形式并保持 cell0/1/3 证书不变（结构默认值或新 op；在 `CHARTER_NOTES.md` 记录）。

## 3. 闸门（按序）

1. w-form 值括号 + 一阶/二阶复核：标准三、零 `sorryAx`；
2. **决定性**：cell2 的首个失败叶、cell5 pass0 m3（`t=2.541`）在新 `checkNLI2`
   下 `true`；
3. 5 个 cell（2/4/5/6/7）的 roots 标准三、零 `sorryAx`；`nliCell3QZECFICwt0_cells7`
   去 5 个 cell root 假设（R1/cover 已由 `wt0-cells7-r1-w1` 交付）；
4. cell0/1/3 抽样复核仍 `true`；`Audit` 全标准三、零 `sorryAx`；D1 实测
   （模型目标 **526/520 = 1.012×**；>1.2× 需给理由）；D5 增量入账。

## 4. 禁止

- 改 `matan` 数学定义/任何定理陈述；新增 `axiom`/`sorry`/`admit`/`native_decide`；
  `maxRecDepth` 提限；`lake build`；主仓 tracked 改动。
- 用未证单调性假设覆盖 `t>1`；用 `Nat.sqrt` 内核归约。

## 5. 顺序

Phase 0 精确模型/设计（零 Lean；sqrt 数据布局、跨 1 hull、一阶/二阶复核）→
Phase 1 w-form 值支 + soundness → Phase 2 首个失败叶 kernel → Phase 3 5 cell
重发射 + bank 无假设 → Phase 4 Audit/成本/D1/D5。

## 6. 预期

- 5 个 cell 的模型失败叶：cell2/4/5/6/7 = **3/2/1/1/24**；cell7 最优轴细分
  77→160；全 cover **526/520 = 1.012×**（3× band 内）。
- wt0 债收口路径：cell0（已无条件）+ 7 cells（cell1/3 已 kernel 真件；2/4/5/6/7
  由本 DEF-FIX）+ R1/cover（已交付）⇒ bank `nliCell3QZECFICwt0` 无假设。

## 7. 实施记录（2026-11-30，`wt0-wform-w1`，**DONE**）

- **实现**：`dWp`/`dWOK`/`dVPt t ql qh`/`dMatan … ql qh`；sqrt 数据走 **tag-8
  payload `p1=ql,p2=qh`**（2^−256 外舍入；`MatanTab`/`replaceMatan`；`pkey`/
  `SqrtTab` 一字未动）。`ql=qh=dZero` 时与 DEF-FIX 前**逐位同数据** ⇒ cell0/1/3
  证书源文本 byte-identical。一阶/二阶 `dB13`/`dB2` 未改（landed `matanD`/
  `matanDD` 符号引理对 `t>0` 全域成立）。
- **决定性**：cell2 pass0（shipped −1.360e−2）24.4 s、cell5 pass0 m3
  （`t=2.540644856`，shipped −1.678e−2）16.1 s，新 `checkNLI2` 均 true。
- **5 cell**：cell2/4/5/6/7 = **60/64/84/40/160 pass**（+59/63/83/39/159 glue），
  5 roots 标准三；`nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 无假设、标准三；
  AuditW **1,247 行/0 sorryAx**；cell0/1/3 全量重建（Audit80 162/162、
  AuditCell13 380）。
- **ERRATA（§6 的 526/1.012×）**：漏算修复叶——实际 cell2/4/5/6 各 +3/+2/+1/+1、
  cell7 77→160 ⇒ **D1 = 613/520 = 1.179×（PARITY）**。若把 `0<t≤1` 也用 w-minus
  可到 **523/520 = 1.006×**（本 DEF-FIX 未授权 `0<t≤1` 的 w-minus；后续另批）。
- **D5**：**11,341 s vs 8-cell HOL 1,959.22 s = 5.79×**（OVER-BAND vs 3×，优于
  wt0 已批 11.8×；17.5 s/pass vs cell0 16.4，+6.7%）；手写 DEF-FIX ~317 行。
- **落库**：wt0 bank 资产级已闭；**2026-11-30 已落库 `dfa7d044`**（57 模块 →
  `Kepler/Text/TaylorSecond/Wt0W/`；`Nli.lean:140` 真证；编排者 gate 标准三；
  根面 589 不变；SORRIED 47→46）。
