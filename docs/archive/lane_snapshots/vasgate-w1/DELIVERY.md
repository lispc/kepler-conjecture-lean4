# DELIVERY — vasgate-w1（VASYYAU 闸族 W1：LA22 解析小件簇）

车道：`vasgate-w1` ｜ 日期：2026-11-13 ｜ 工作区 `/tmp/vasgate-w1/` ｜
改动文件：**仅** `lean/Kepler/Text/LocalAuto22.lean` ｜ patch：`patch.diff`，**+182 / −7**（1 file）

> 交付时主仓 HEAD = `5822bfb1`（docs），LA22 内容仍 = `10fd3fef`（sha256 `174deddb…`）；
> `git apply --check -p1 patch.diff` 在该状态 RC=0，worktree 干净。

## 0. 判词

**GO 3/3**：三件目标全部真证，`#print axioms` 均 = `[propext, Classical.choice, Quot.sound]`，
零 `sorryAx`、零新 `axiom`/`sorry`/`admit`/`native_decide`；岛编 **RC=0 / error 0**；
既有已证件（`INTERIOR_ANGLE1_POS` / `xrr_simple_lower/upper_bound_p22` / `xrr_increasing_p22`）零回归。

| 件 | HOL | 交付 | axioms |
|---|---|---|---|
| `arclength_xrr_p22`（:788） | `Ocbicby.arclength_xrr` | 真证 + 新增私有桥 `la22_atn2_arccos` | 标准三 |
| `xrr_decreasing_p22`（:1507） | `Ocbicby.xrr_decreasing` | 真证（转发文件内已证的 `la22aux_xrr_decreasing`） | 标准三 |
| `INTERIOR_ANGLE1_AZIM_p22`（:1889） | `Ocbicby.INTERIOR_ANGLE1_AZIM` | 真证（`DETER_RHO_NODE` + `PRE_IVS_RHO_NODE1_DETE`） | 标准三 |

## 1. Patch 结构与删除面

- 3 个 hunk：`@@ -679,13 +679,156 @@`（arclength + 私有桥）、`@@ -1371,8 +1514,8 @@`（xrr_decreasing）、
  `@@ -1756,7 +1899,39 @@`（INTERIOR_ANGLE1_AZIM）。
- **删除面 = 恰好 3 条 `sorry` 体**（三件目标）；另 2 行 `:= by` 改为 `:= term`（xrr 转发、
  arclength 体保留 `:= by`），3 行 stale 文档注释（arclength 的 NEEDS 注）替换为新注释。
- `rg -c sorry`：75 → 72（恰 −3）；`^  sorry$`：61 → 58。零其他声明/陈述改动。
- 禁项扫描（新增行）：无 `axiom` / `sorry` / `admit` / `native_decide`。

## 2. 三件路线（要点）

1. **`xrr_decreasing_p22`**：文件内 `La22XrrSimpleKit` 的 `la22aux_xrr_decreasing`（:1301）
   与目标**陈述逐字相同**（含 `h2' : y2 ≤ 2*h0` 与前提顺序），且已证（`field_simp/ring/positivity`）。
   交付体 = 显式传参转发；探针实测该私有件 = 标准三（非装债）。
2. **`INTERIOR_ANGLE1_AZIM_p22`**：`subst` 不必要——`simp only [hf, interiorAngle1, hrn, hivs]`
   完成 `f` 改写 + `interiorAngle1` 展开。`rhoNode1`/`ivsRhoNode1` 两条事实走
   `LOCAL_FAN_AZIM_POS_p22`:1721-1738 同款路线（`BBsV39` 的第四合取 `s.k ≤ 3 ∨ ConvexLocalFan`
   在 `hk : 3 < s.k` 下给出 `ConvexLocalFan`；`localFanEquiv_p35` → `localFan_p2` →
   `DETER_RHO_NODE`/`PRE_IVS_RHO_NODE1_DETE`）。声明零改动。
3. **`arclength_xrr_p22`**：私有桥 `la22_atn2_arccos` 是 `p38_atn2_arccos`
   （`LocalAuto38:827`）/`p22w5_atn2_arccos`（`PackingAuto22:15434`）的**逐字私有复证**
   （两者都 private 且不在 LA22 闭包），四分支 atn2 全处理。随后
   `√(upsX(y1²,y2²,y6²))² + (y1²+y2²−y6²)² = 4y1²y2²`（`ring`）把桥的
   `√(s²+t²)` 塌缩成 `2*y1*y2`，再用
   `1 − xrr/8 = (y1²+y2²−y6²)/(2y1y2)`（`unfold xrr; field_simp; ring`）收口。
   **注意**：不需要 `ups_x_triangle_ineq`，只用到 `0 < upsX`、`0 < y1`、`0 < y2`（`hy6` 由
   `have _ := hy6` 引用以消 linter；`positivity` 只用 y1/y2）。

## 3. 验证（原始输出见 Evidence.md / logs/）

- `logs/compile5_rebase_clean.log`：**RC=0，error 0**（rebased 最终文件直编；77.8 s / 6.78 GB）。
- `logs/compile4_rebase_probe.log`：同文件 + 临时 probe 块，RC=0 / error 0，探针原文：
  ```
  'Kepler.Text.arclength_xrr_p22' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.xrr_decreasing_p22' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.INTERIOR_ANGLE1_AZIM_p22' depends on axioms: [propext, choice, Quot.sound]
  '_private._stdin.0.Kepler.Text.la22aux_xrr_decreasing' depends on axioms: [propext, choice, Quot.sound]
  '_private._stdin.0.Kepler.Text.la22_atn2_arccos' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.INTERIOR_ANGLE1_POS' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.xrr_simple_lower_bound_p22' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.xrr_simple_upper_bound_p22' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.xrr_increasing_p22' depends on axioms: [propext, choice, Quot.sound]
  ```
  （`choice` = `Classical.choice`；无 `sorryAx`。）probe 块已从交付文件剥离，只在 `b/LocalAuto22.rebase_probe.lean` 保留。
- `git apply --check -p1 patch.diff`：**RC=0**（对 index=HEAD 与当前 worktree 各一次）。
- `git apply --stat`：`1 file changed, 182 insertions(+), 7 deletions(-)`。

## 4. 重基说明（按编排者 20:35 第 3 条）

- 开工基线：HEAD `b53cfc86`，LA22 = `ffc849da`，sha256 `19beee7d…`；三件 sorry 在 :677/:1364/:1746。
- 施工期间 `t5body-w1` 落库 `10fd3fef`（LA22 +396 行：`import LocalAuto15/7`、`empty5T1_*` 私有 kit；
  `empty_5T1_p22` 本体仍 `sorry`）。HEAD 现 `f6382bec`（docs）。
- 处理：以 `git show HEAD:lean/Kepler/Text/LocalAuto22.lean`（sha256 `174deddb…`，5237 行）为新基线，
  用 anchor 字符串重放三处改动（`apply_edits.py`），**未触碰** import 行、`EGHNAVX1_ALT_p22`/
  `vv_split_azim_generic_p22`、`empty5T1_*`/`empty_5T1_p22` 段。
- patch 以新基线生成；**落地时直接 `git apply -p1 patch.diff`**（当前 HEAD+worktree 已验证 PASS）。
- 交付文件全文副本：`b/LocalAuto22.rebase.lean`（= 新基线 + 本波改动）。

## 5. 环境与并发

- 每轮 `source ~/c17_backup/orch_guard.sh && GUARD_LEAN_MAX=2 GUARD_MEM_MAX_GB=20 && guard_wait`；
  全程同一时刻 ≤1 个本车道 lean，未杀任何进程；禁 `lake build`/`auto_gate`/地图仪器。
- 主仓 tracked 零改动、零 commit/push。当前 worktree 的 `M LocalAuto19.lean` 是他车道（penthex）改动。
- `.lake/…/LocalAuto22.olean`（20:44）来自 t5body-w1 的构建；本车道岛编按 `_stdin` 模块编译、不写 olean。

## 6. 给编排者

1. 落库本 patch（单文件 +182/−7），然后亲跑
   `#print axioms Kepler.Text.{arclength_xrr_p22,xrr_decreasing_p22,INTERIOR_ANGLE1_AZIM_p22}` 与根面。
2. 本波净贡献：VASYYAU 2b-ii 解析尾的 **arclength_xrr + xrr 单调性**两件就位；
   NEHXMWH/WKZZEEH 的 azim 展开件内容就位（DAG 仍锁，见 RECON §4）。
3. 战役图更新与下一波推荐见 `RECON.md`。
