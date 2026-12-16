# DELIVERY — ox3q1h-w1：`real_model_ox3q1h_merge` 真证

> 车道：ox3q1h-w1（基线 HEAD `0eb579b8`，主仓 tracked 零改动）。
> 任务：真证 `lean/Kepler/Text/PackingAuto25.lean:10378`（SORRIED 预期 72→71）。
> 用户裁决：2026-11-12 裁决 ① 放行（当填充料）。侦察：`text-closure-w1`
> 闭包矩阵 #16，唯一 strict GO（一层 22/22 绿）。

## 0. 结果

| 项 | 状态 |
|---|---|
| 岛编（单文件 `lake env lean`，fake root 协议） | **RC=0，error 0**（logs/compile6.log；基线对照 logs/baseline.log 亦 RC=0/error 0） |
| `#print axioms Kepler.Text.real_model_ox3q1h_merge` | **`[propext, Classical.choice, Quot.sound]`**（logs/probe1.log） |
| `#print axioms Kepler.Text.pkrmQuarter`（编排者复测项） | **`[propext, Classical.choice, Quot.sound]`**（同日志；修补前经目标污染带 sorryAx） |
| sorry 警告面 | 基线 1 条（:10378，即本件）→ 修补 0 条（警告谱 163→162 恰 −1，余类型不变） |
| sorry token 计数（文件文本） | 21 → 20（恰 −1） |
| patch.diff | 837 行（+802/−5）；`git apply --check` **OK**；added 行禁词（axiom/admit/native_decide/sorry）**0** |
| 私件泄漏 | `Kepler.Text.ox3q1h_merge_combine`（private）外部 `#check` = Unknown identifier ✓ |
| 删除面 | 恰好 = `  sorry` ×1 + 旧 docstring 行 ×1 + 过期注释行 ×2，零声明删除、零 import 变动 |

## 1. 方法（HOL 对照）

HOL 源 `OXLZLEZ3.hl:6099-6238`。HOL 证明的合并步 `Merge_ineq.ox3q1h_merge`
（`merge_ineq.hl:536`）把 46 record × 5 支的 `ineqdata3q1h` 银行经
`partial_merge` 二分树合并成一条粗界不等式；Lean 侧无此合并定理，本件
**直接消费 `hox : ox3q1hP25` 的 230 合取**：

1. 骨架：`n = 4`（hsize+hcard）→ `periodic_sum`（`real_periodic_data` +
   `LEAF_RANK_PERIODIC`）把 `∑ Icc 0 3` 移到 `∑ Icc i (i+3)` 并展成 4 项；
   `GG_MCELL_BETA`（i 位）+ `GG_MCELL_QUARTER`（i+1/2/3 位）把 gg 值塌缩成
   `gamma4fgcyP25` 形；`c_4_azim_mcell_dih_y` ×4 + `real_model_sum_azim` 得
   四胞 dihY 和 `= 2π`（`f(i+4)=f i` 经 `periodic`）；`gamma4fgcyP25` 与 PA20
   `gamma4fgcy` 同体（`rfl` 换写）。
2. case 树：按 HOL 分支树（caseno=(spine,c1) 象限 × 各变量逐次二分中点）
   `by_cases` 共 53 叶，覆盖校验（生成器数值抽样）：**46/46 record 盒全用、
   0 漏洞**（atomic 区间中点网格，4 caseno 域）。
3. 每叶：该 record 的 5 枚 conjunct（`obtain` 自 hox，46×5 解包）喂
   私件装配器 `ox3q1h_merge_combine`：beta + 三 quarter 与 templateB 常数
   conjunct 求和——常数 conjunct 的交叉变量取合并值 `y12 = (a12+b12)/2` 等，
   与四枚单纯形不等式求和的交叉内容**逐字相等**（ineqdata3q1h.hl:228-232
   注释的合并规则），dih 和代 `2π` 后 `linarith` 收 `0 < β/2+bb+γ2+γ3+γ4`。

## 2. 产物

- `patch.diff` — 相对 HEAD `0eb579b8`（`git apply --check` OK）。
- `work/PackingAuto25.patched.lean` — 成品全文；`work/PackingAuto25.olean`（30.5 MB）。
- `generate.py` — 生成器（record 解析 → 盒构建 → 覆盖校验 → 树/叶代码发射）。
- `assemble.py` — 装配（helper + 骨架 + 解包 + 树 + 注释更新）。
- `logs/` — baseline/compile1–6、probe1、leanpath_base。
- `Evidence.md` — 逐项证据索引。

## 3. 备注

- 体量：+802 行，显著超 EST 170–240。根因：HOL 侧由 ML 自动化完成的
  `partial_merge` 二分树在 Lean 侧展开为 53 叶显式 case 分析（机械生成，
  每叶 5 行核心 + 树节点）。生成器数值校验保证覆盖完备，非手写堆积。
- 心跳：曾撞 5M 上限（全上下文 `by linarith`）；全部界证明改
  `linarith only [小手实据]` 后回落，**成品未抬 maxHeartbeats**（compile6
  在文件全局 5M 下 RC=0）。
- 落库预期：SORRIED 72→71（Text 16→15）；`pkrmQuarter` 已随目标转清，
  编排者复测通过（见 probe1.log）。

## A. 附注（交付时）

- 交付期间主仓 HEAD 由 `0eb579b8` 前进至 `e1c6d72e`（编排者落库 DAG 切面/K3 kit
  及 pq 账本）；`git diff 0eb579b8..e1c6d72e -- lean/Kepler/Text/PackingAuto25.lean`
  为空，patch 对两个 HEAD 均 `git apply --check` OK。
- 复现 leak 探针：`LEAN_PATH="shadowlib:$(cat logs/leanpath_base.txt)" lean leak.lean`
  （shadowlib = `.lake/build/lib/lean` 全克隆 + 成品 olean 换入；repo .lake 未动）。
