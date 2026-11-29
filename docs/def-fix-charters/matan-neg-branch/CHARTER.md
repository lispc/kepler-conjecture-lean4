# DEF-FIX 章程 · NLI `dMatan` 负支/跨零支（wt0 cell0 pass 79）

立案：2026-11-29。立案人：编排者（用户明批「负支 matan DEF-FIX/新定义：好」）。
触发：`wt0-pass79-fix-w1` 收线 **BLOCKED**——P79 顶角 6 个 matan 的 child 真值为负
（node 67 `−8.191444713e−4`、node 205 `−4.539610125e−2`），当前 tag 8 `dMatan` 的
`dMatanOK` 只实现正支（`dP3` 直接级数 + `0 < A.v.lo`），任何含角点的闭子盒都拒；
命题本身为真（角点 `f263 = 1.671170015e−2 > 0`）。

## 1. 对象与锚

| Lean 目标 | 原版锚 |
|---|---|
| `Wt0Jet.dMatan`（tag 8 数据步） | HOL `sphere.hl:728-731` 的 `matan` 分段定义：`t>0` 用 `arctan(√t)/√t`，`t<0` 用 `log((1+√-t)/(1-√-t))/(2√-t)`（artanh），`t=0` 为 1 |
| 负支点括号 | 已落库 `Kepler.Text.TaylorSecond.MatanNegKit.lkB_matan_neg_pt`（K2，order-5 artanh + sqrt 括号） |
| 跨零/端点 hull | `MatanNegKit` §4（branch-agnostic strict-antitone transport）+ `DCMatanMono` 的 `dMatanMono` 四臂（positive/negative/zero/cross） |

## 2. 缺陷（机器核实）

- `wt0-cheap-432-w1` 的 tag 8 `dMatan` 只实现正支：`dP3` + `dGM` + `dMatanOK` 的
  `0 < A.v.lo` / `0 < (dVB A).lo`；对负 child 值没有数据步。
- `wt0-cell-80-w1`：79/80 pass 通过；pass 79 的 shipped `P79cert` kernel
  `checkNLI2 = false`（`Probe79Orig`），顶角 1/16 盒 `false`（`C16`），低角对照
  `true`（`L16`）⇒ 表示缺口，不是数学假命题。
- 当前表示下，任何 P79 闭覆盖必有一块含顶角 ⇒ `dVB.lo < 0` ⇒ 正支 gate 必拒；
  细分无解（`wt0-pass79-fix-w1`）。

## 3. 裁定

批准在 NLI tag 8 数据步上**增加负支/跨零支**（优先扩展 `dMatan`，保持 cert 格式与
79 个正支 pass 的证书逐字节不变；若扩展会破坏正支，则新增 tag 9，旧 tag 8 不动）：

- 值通道：`t = A.v`；`t.hi ≤ 0` 用 artanh 括号；`t.lo < 0 < t.hi` 用两端点 + `matan 0 = 1`
  的 hull；`t.lo ≥ 0` 保持现有正支；
- 一阶/二阶通道：用 `matanD`/`matanDD` 的负支 interval ops（`MatanNegKit` §5）与
  跨零 hull；不得假设 `matanDD` 在负支上的单调性（kit §5 的 factor-interval 路线）；
- 数据 gate：`-1 < t.lo`、`t.hi < 1`（或 `≤1`，按原版域）与 sqrt 括号 `ql² ≤ -t.lo ≤ qh²`、
  `0 < ql ≤ qh < 1`；
- 正支路径与 `dMatanOK` 的现有语义对 `t.lo > 0` **逐字节不变**。

## 4. 禁止与闸门

- 禁止：改 `matan` 数学定义、改 `f263`/任何定理陈述、改 79 个正支 pass 的证书、
  新增 `axiom/sorry/admit/native_decide`、`lake build`、主仓 tracked 改动。
- 闸门（按序）：
  1. 负支点括号 + 一阶/二阶 ops：标准三、零 `sorryAx`；
  2. **决定性**：`C16check_true : checkNLI2 pre0 C16cert' = true`（与现有 false 盒同盒，
     新 SqrtTab）；失败即停并报具体 gate；
  3. `P79check_true`；`cell0_root`/`cell0_hcell0` 去 `h79`；bank 去 `h79`（R1/R2/R3 保留）；
  4. 79 个正支 pass 抽样复核仍 true；`#print axioms` 标准三；D5 增量入账。
- 回滚：负支 patch 与 cell 重发射各自独立 commit；若第 2 闸失败，只保留诊断，不动 cell。

## 5. 顺序

Phase 0 精确模型/设计（零 Lean）→ Phase 1 负支括号 + ops → Phase 2 `C16check_true`
→ Phase 3 P79/cell0/bank。
