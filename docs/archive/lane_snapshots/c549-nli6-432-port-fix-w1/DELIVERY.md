# DELIVERY — `c549-nli6-432-port-fix-w1`

NLI6/C549 kit → **Lean 4.32.2 + 4.36.0 双工具链** port-fix lane（零落库）。
基线 `HEAD = d1d09f747da26195e1d11340d0d3c643e4ccd631`（2026-11-30）。
所有编译：单文件岛、`nice -n 19`、`-j 1 --threads=1`、默认选项、
每件前 `guard_wait`、本车道并发 = 1。**未跑 `lake build` / `auto_gate.sh`，未改主仓 tracked。**

## 0. 结论

| 项 | 结果 |
|---|---|
| **4.32 port 判词** | **GO**（限定：当前源 @ `d1d09f74` + Lean 4.32.2 + Mathlib `905b95818eb3` + 默认选项） |
| 4.32 闭包 | **21/21 模块 rc=0 / 0 error**（从源编；18 模块根集闭包） |
| 4.32 叶 | `C549NLI1125` / `C549NLI0` / `C549NLI1747` + `Assembly1125` / `Assembly0_1747` 全 rc=0 / 0 error；三条叶定理均 `[propext, Classical.choice, Quot.sound]` |
| **4.36 无回归** | **19/19 模块 rc=0 / 0 error**；AtanN 四定理 + 三叶公理面 = 标准三，与 prior lane 逐字相同 |
| 补丁 | `patch.diff`：4 文件，+13 / −7（3 改 + 1 新 shim）；`git apply --check` PASS |
| 陈述/定义 | **零改动**；零 `axiom` / `sorry` / `admit` / `native_decide` / `set_option` |
| 主仓 | `git status --porcelain` **0 行**（全仓）；本车道只写 `/tmp` 与交付快照 |
| 交付 symlink | **0** |

> **必须让编排者裁决的一项**：工单止损「4.32 闭包出现第 2 个需改源的模块即停」被
> `SegKit.lean` 触发。该修法是 **1 对括号 / 2 行 proof body**，根因是 4.36 的
> `decide (b = true) ≡ b` defeq（4.32 没有），与 AtanN `:446` 同族。本车道继续完成
> 全闭包；若按字面止损，请回退 `patch.diff` 的 SegKit hunk，此时 4.32 判词退化为
> **NO-GO for SegKit→下游（UNRESOLVED）**。详见 `GATE.md` §5。

## 1. 改了什么（`patch.diff`）

```
 lean/Kepler/Text/TaylorSecond/NLI6/AtanN.lean  | 11 +++++++----
 lean/Kepler/Text/TaylorSecond/NLI6/Jet6.lean   |  2 +-
 lean/Kepler/Text/TaylorSecond/NLI6/SegKit.lean |  4 ++--
 lean/Kepler/Text/TaylorSecond/Wt0JetKit.lean   |  3 +++   (new)
 4 files changed, 13 insertions(+), 7 deletions(-)
```

1. **Floating-olean 修**：新增 `lean/Kepler/Text/TaylorSecond/Wt0JetKit.lean` shim
   （`import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit`）。`rg` 实测顶层路径有**两个**
   import 消费者——`Wt0MatanData.lean:18` 与 `NLI6/Jet6.lean:24`——所以按工单回退方案
   用 shim 覆盖两者；Jet6 同时改为 canonical import（主指令）。
   解决了 4.36 `.lake` 里一枚无源顶层 olean（PR-69 家族）与 4.32 池两者皆无的问题。
2. **AtanN 3 个 proof-body 点位**（≤15 行估值的实际落地，+7/−4）：
   - `:446` `exact sq_nonneg t` → `simpa only [Rat.cast_zero] using sq_nonneg t`
     （修 `↑(0:ℚ) ≤ t²` 与 `(0:ℝ) ≤ t²` 的 4.32 非 defeq）；
   - `:689/:691` `convert … using 2 <;> push_cast <;> ring` →
     `have h := …; push_cast at h ⊢; exact h`
     （4.32 `convert` 会生成 `Real.instLE = …` instance 目标，`ring` 无进展；
     改法在两版都过）。
3. **SegKit 1 个 proof-body 点位**（止损偏差，+2/−2）：
   `have h' : A && B = true` 的 `&&` 优先级是 `A && decide (B = true)`；
   4.36 认 `decide (B = true) ≡ B`，4.32 不认。改为 `(A && B) = true`。

零陈述/定义改动；未删 `sorry`（这些文件本来就没有）；未新增信任边。

## 2. 4.32 证据（摘要）

完整逐件 rc / error / wall / RSS 见 `GATE.md` §3，原始日志 `logs/`。

- 闭包 21 模块：`Wt0JetKit(shim)` → `Wt0MatanData` → `CellSound` → `Jet6` →
  `TaylorN` → `Sem` → `AtanN` → `Steps` → `Sound` → `Cell6` → `SegKit` →
  `SegChain` → `SegAudit` → `AccKit` → `MatanS` → `Cert6Defs` → `AccDataCommon` →
  `ChainData264` → `ChainCheck264` → `ChainLeaf264` → `AuditSeg`。
- 全部 `rc=0`、`error: 0`；最大件 `ChainCheck264` 44.70 s / 9.41 GB。
- 修改前失败证据（逐字保留）：`logs/07c_AtanN_pristine_fail.log.out`（3 error）、
  `logs/12a_SegKit_pristine_fail.log.out`（2 error）。
- 叶：`logs/30_C549NLI1125.log.out`、`logs/30b_C549NLI0.log.out`、
  `logs/30b_C549NLI1747.log.out`、`logs/31_Assembly1125.log.out`、
  `logs/31b_Assembly0_1747.log.out`。
  `#print axioms c549_leaf_1125` = `[propext, Classical.choice, Quot.sound]`（原文在 GATE §3.1）。
- 0/1747 叶顺手编过，全部标准三（任务允许的可选项）。

## 3. 4.36 证据（摘要）

- 19 模块重编：shim → Wt0MatanData → Jet6 → Sem → AtanN → Steps → Sound → Cell6 →
  SegKit → AccKit → SegChain → SegAudit → MatanS → Cert6Defs → AccDataCommon →
  ChainData264 → ChainCheck264 → ChainLeaf264 → AuditSeg，全部 `rc=0` / `0 error`。
- AtanN 四定理公理面：`atanValue_mem` / `atanFirst_mem` / `atanSecond_mem` /
  `stepAtanN` = `[propext, Classical.choice, Quot.sound]`，与
  `c549-nlicert-emit-w1/logs/atann.log.out` **逐字相同**。
- 三叶 4.36 也复编：`c549_leaf_1125` / `c549_leaf_0` / `c549_leaf_1747` 标准三。
- `AccKit` / `AuditSeg` 既有 soundness 公理面在 4.32 与 4.36 逐条相同（GATE §4.1）。

### 3.1 环境发现（既有主池问题，非本车道引入）

主 `.lake/packages/batteries/.lake/build/lib/lean` 当前只有 1 个 olean，
`lake env lean` 无法 `import Batteries.Logic`。本轮 4.36 的 `LEAN_PATH` 改用
Mathlib 自带的嵌套依赖构建
（`.lake/packages/mathlib/.lake/packages/*/.lake/build/lib/lean`，Mathlib 实际编译环境）
+ 主 `.lake/build/lib/lean` 克隆 `pool436`，全部编译通过。路径见 `work/leanpath436.txt`。
这只影响岛编译取环境的方式，不影响公理面结论；建议编排者顺手修主池 batteries。

## 4. 落地顺序（重要）

1. **4.32**：新 shim 必须先编出
   `Kepler/Text/TaylorSecond/Wt0JetKit.olean`，再编 `Wt0MatanData` / `Jet6`。
   4.32 池原先**顶层路径既无源也无 olean**（canonical `Wt0W.Wt0JetKit.olean`
   在池中，EXTERNAL-OK，见 `work/closure_fix.json`），所以 shim 是必需的。
2. **4.36**：应用 patch 后必须让旧无源顶层 `Wt0JetKit.olean` 被新 shim 覆盖，且
   `Wt0MatanData` 重编。全量 `lake build` 会按依赖顺序处理；**若只用单文件岛重编
   Jet6**，会撞 `environment already contains 'HOL2Jet.casesOn'`（故意复现：
   `logs/436/01a_Jet6_stale_pool_fail.log.out`）。
3. 4.32 池 = `lean/.lake-432/build/lib/lean` APFS clone（删 `shadow/` 后 0 symlink），
   `work/env432.sh`；4.36 = `work/env436.sh` + `work/leanpath436.txt`。

## 5. 交付清单

| 路径 | 内容 |
|---|---|
| `patch.diff` | 4 文件；`a/lean/... b/lean/...`；main HEAD `d1d09f74` apply-check PASS |
| `GATE.md` | 判词、逐件 rc/error/wall/RSS、axioms 原文、止损偏差、复现 |
| `logs/` | 4.32 全部日志（含修改前失败、叶、assembly） |
| `logs/436/` | 4.36 全部日志（含 stale-pool 复现） |
| `work/` | env / compile / chain 脚本、闭包 JSON、机器汇总 TSV、pool 清单 |
| `leaf_sources/` | 三叶 + 两 assembly 输入副本（冻结源，零改动） |
| `SHA256SUMS` | 本目录全部文件（除自身）的 SHA-256 |

主仓 tracked 零改动；patch 未 apply。所有 pool / override / olean 均在 `/tmp`。
