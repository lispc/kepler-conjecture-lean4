# Lane `nli6-import-slim-w1` — DELIVERY

**日期**：2026-12-01
**工具链**：Lean 4.32.2（`.lake-432` 池，复制式 island，0 symlink）
**信任**：全程零新增 `axiom`/`sorry`/`admit`/`native_decide`；axioms 四探针全标准三；
主仓 tracked 零改动（本车道只写 `/tmp` 与本快照）。
**patch**：`patch.diff` = 5 文件 import-only（零陈述/零证明体改动；`git apply --check` PASS）。

## 一句话结论

**工单前提被机器证据推翻并已勘误**：`Wt0JetKit.lean:16` 的战术伞不是 NLI6 叶链地板的元凶
（伞还有另外 3 个链内入口 + 41 件共享模块的裸 `import Mathlib` 才是地板主体；只摘伞 = 省 0 模块）。
**LP 链才是真受益面**：`LPFarkas` 一件 slim 把 LP 叶闭包砍掉 7,116 模块（8,672→1,557），
实测 `LPFarkasCM` 编译 9.08→1.20 s、LP 叶 RSS −1.36 GB。本 patch 把 5 件伞全部摘成最小
import 集且零破坏（含 4 件第 1 轮即过），是 NLI 链 41 件裸 Mathlib 战役的先导件与成本样板。

## 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 5 文件 import-only：`Wt0JetKit`（伞→6 tactic 件 + 3 lemma 宿主件）、`DCKit`（伞→6 tactic 件）、`Nli/Core/Monotone`（→5）、`Nli/Core/Sqrt2`（→2）、`LP/LPFarkas`（→4 tactic 件 + `BigOperators.Field`） |
| `Evidence.md` | 全部实测数字、闭包盘点、破坏面复验、axioms、池组装流水 |
| `logs/summary.tsv` | 46 次编译全台账（tag/rc/wall/RSS/errors） |
| `logs/*.time` `*.out` | 逐件 `/usr/bin/time -l` 与编译输出（含 guard 行） |
| `analysis/` | Phase 0 脚本与三份报告（闭包矩阵、伞增量、裸 Mathlib 41 件清单+路径） |

## 核心数字（实测，同池配对 A/B）

- NLI6/T11 链：地板 3.22/3.21 → 3.17/3.26 s（±噪声）；`C549NLI80` 9.16 → 9.39 s；
  `T11Pilot.Leaf0` 17.36 → 18.74 s —— **墙钟零变化，如 Phase 0 预判**。
- LP 链：`LPFarkasCM` 9.08 → **1.20 s**；LP 叶 RSS 3.91 → **2.55 GB**；墙钟 95.50 → 95.32 s
  （decide 主导叶不受益，小叶受益待另测）。
- slim 组装探针（tactic 集 + 37 条 `#check`）：**0.95 s** —— 证明"伞→具体件"路径的
  地板量级在 ~1 s 级，41 件战役做完后 NLI 链地板 3.75 → ~1.2–2.0 s 的工单目标仍成立，
  但路径是摘 41 件裸 `import Mathlib`，不是摘 Wt0JetKit 伞。
- 破坏面：wt0w 抽样 7 件（含 3 件 ~6.5 min 的 Cell*Passes）+ `Wt0Instance` 池内复编全 rc=0；
  `NliCell3Gate`（HEAD 形态）标准三。

## 陈述/信任不变证据

- patch 只动 `^import` 行（见 diff hunk，全部为 import 增删）。
- `#print axioms`：`c549Check` [propext]、`C549NLI80.leaf_pos` 标准三、
  `T11Pilot.Leaf0.leafCheck` [propext]、`LP T62586200165t0007.row_check` 标准三、
  `core_farkasCheck` [propext]、`Kepler.Assembly.nliCell3QZECFICwt0` 标准三。
- 全程零 sorryAx / native_decide / 新 axiom。

## 勘误与移交（详见 Evidence.md §6）

1. pq 2026-12-01 发车词条「实锤元凶 = Wt0JetKit.lean:16」应更正为
   「元凶 = 41 件共享模块裸 `import Mathlib`（NLI 链）+ `LPFarkas` 伞（LP 链）；
   Wt0JetKit 伞是 4 入口之一」。建议入 pq §8 ERRATA。
2. `Taylor3.lean` 的 2 条 Mathlib import + `TaylorSecond.Basic` 的 Analysis.Calculus 族
   为陈述级消费，不可摘（已验证消费点：`taylor_mean_remainder_lagrange`、`Set.uIcc`、
   `ContDiffOn`）。
3. 后续工单建议：① 41 件裸 Mathlib 战役（方法同本车道，目标闭包 8,801→2,857）；
   ② 小 LP 叶墙钟收益抽样（p50 叶）；③ `Nli.Core.SignCert` 随战役同治。
4. 主仓 working tree 在本车道在飞期间曾出现他车道（t11-fastwin-fleet-w1 等）对
   `Nli.lean`/`T11Pilot/{AlignKit,Common}.lean` 的改动，收线时已由其车道落库/清理
   （收线时 HEAD = `dd012b19`，tree clean）；本车道 src 快照取自 `dd5ef679` 干净点，
   5 个 patch 目标文件在主仓全程零改动（`git diff` 空），`git apply --check`
   在 `dd5ef679` 与 `dd012b19` 双双 PASS。
