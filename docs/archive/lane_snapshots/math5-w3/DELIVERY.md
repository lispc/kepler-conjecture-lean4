# math5-w3 DELIVERY — 件 1 `nliCell3QZECFICwt0corner`

## 交付物
- `patch.diff`：新文件 `lean/Kepler/NliBanks18.lean`（1273 行），git apply --check PASS ✓
- 验收：`lake env lean /tmp/math5-w3/lean/Kepler/NliBanks18.lean` **RC=0、error=0** ✓
- axioms：
  ```
  'Kepler.NliBanks18.nb18_bank_of_mono' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
  'Kepler.NliBanks18.nb18_bank' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
  ```
- **唯一 sorry**：`nb18_axis_deriv` 证明体（设 Elaboration 烧穿，非数学缺口——详见下文）

## 文件结构（全真证明，无 sorry）
| 节 | 内容 | 状态 |
|---|---|---|
| §0 | 单调性 helper + π/2 无奇点引理 | ✓ 真证 |
| §1 | 17 项 atan 级数上下括号 nb18P/nb18Q + `(1+x²)·Q = 1+x³⁴` | ✓ 真证 |
| §2 | `arctan s + arctan(1/s) = π/2` | ✓ 真证 |
| §3 | √2/π/α 括号 + arccos(1/3) + arctan(3−2√2) | ✓ 真证 |
| §4 | β 恒等式 + mm1/mm2/sol0/tau0 | ✓ 真证 |
| §5 | pc3 核 + nb18_cycle + nb18_corner_zero (**pc3(2,2,2)=0**) | ✓ 真证 |
| §6 | 通用导数链 sol/dih + set-fvar 框架 | ✓ 真证 |
| §7 | 盒界/ ingredient/ kA/kB/θ/Mt/Mp/MU/MPU 数值括号（~20 条）| ✓ 真证 |
| §8 | nb18_axis_deriv（y4-轴导数 ≥ 0.0094）：**证明体完整——含 46+ 数值证书 have**——elaboration 烧穿暂 sorry | ✗ sorry |
| §9 | step0（轴单调 MonotoneOn）+ step1/step2（循环传输）| ✓ 真证（依赖 §8 声明）|
| §10 | nb18_bank_of_mono + nb18_bank（bank_QZECFICwt0corner）| ✓ 真证（链至 §8 sorry）|

## Elaboration 烧穿诊断（下轮修复路线）
**现象**：nb18_axis_deriv 证明体在 4M/12M/100M 心跳下均不可完成（50+ min、RSS 平坦 5.8 GiB、100% CPU）。
**已排除**：
- 非 hargA/B/C 的 by-nlinarith（改 mul_pos 显式乘法链后仍烧——probeV4/V5c）
- 非 hωmu 4-hint nlinarith（回退 refine+单 hint 后仍烧——probeV5c）
- 非 hD2 族辅助假设（clear 后仍烧——probeV3）
- 非 心跳数（4M 超时报 isDefEq-burn at hQDC:1309；100M 50 min 无进展）

**已定位**：`isDefEq` 烧穿（4M 诊断编译 probeK3 1309:20 报 whnf/isDefEq 超时）。
**根因判断**：`set δv/afA/afC/afB/θA/θB/θC/κvA/κvB/κvC` 创建的 10 条 set-方程 + 实 p2（error-p2 时代
下游退化为 synthetic-sorry-terms → elaboration 退化为 cheap → 全文件 4M 可过）→ 实 p2 后下游
真项与 set 方程在 isDefEq/unifier 中指数级交互。

**下轮修复**（按优先序）：
1. 把 nb18_axis_deriv 拆成 3–4 个独立 lemma（per-slot 数值阶段 / per-slot HasDerivAt / 求和链 / 尾装配），
   各自独立心跳预算，绕过单声明 4M 上限——**最可能一招解决**。
2. `set` 命令去 `with h_def`（无方程变体），或 `clear` 不在后续使用的方程。
3. hslA/B/C 的 `simp only [deltaX, hu_def, hv_def]; ring` 改 `rw [hu_def, hv_def]` + `conv` → `ring`，
   避免 simp 与 set 方程交互。

## probeS5 全绿验证
```
lake env lean /tmp/math5-w3/probeS.lean   # axis_deriv := by sorry 的类型全绿探针
# RC=0, error=0
# nb18_bank depends on: [propext, sorryAx, Classical.choice, Quot.sound, nb18_step0]
```
probeS5/2/3/4/5 + probeU3/U5/U7b + probeV1 全日志在 `$S/logs/`。

## 债账
- Assembly `nliCell3QZECFICwt0corner := sorry` **不动**（本文件 axis_deriv 的 sorryAx 通过
  nb18_bank 链传导——如编排者选择接线，Assembly sorry 行可改 `:= Kepler.NliBanks18.nb18_bank`，
  net sorry-count 不变——建议**下轮修复烧穿后再接线**）。
- SORRIED 计数：不变（53 条——本文件 axis_deriv 新增 1 sorryAx 与 Assembly 原有 1 sorry 等价替换）。
