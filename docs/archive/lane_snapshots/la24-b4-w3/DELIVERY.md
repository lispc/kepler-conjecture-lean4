# DELIVERY — la24-b4-w3 (LA24 Section B4: SET_EQ/EQ_DIAG_STAB 七件)

日期 2026-10-28。基线 `/tmp/LA24_stack4.lean`（2071 行 / 39 sorry）→
`drafts/LocalAuto24_base.lean` → 成品 `drafts/LocalAuto24_b4.lean`（2649 行 / **33 sorry**）。
kit：`kit-la24-B4.diff`。

## ① 七件状态表

| # | 件（基线行号） | 状态 | 路线 |
|---|---|---|---|
| 1 | `EQ_DIAG_STAB_5I1_02` (:1226) | ✅ 真闭（标准三） | `la24b4_mm_shift` 循环平移 MM 搬运 + `YRTAFYH_concl` + `STAB_SYM` |
| 2 | `EQ_DIAG_STAB_5I2_02` (:1234) | ✅ 真闭（标准三） | 同上于 `scs_5I2`（a-对角 `sqrt 8 ≤ cstab`） |
| 3 | `SET_EQ_DIAG_STAB_5I1_02` (:1240) | ✅ 真闭（标准三） | i<5 五单点 case split，各由件 1 承载（替代 HOL `FZIOTEF_UNION`） |
| 4 | `SET_EQ_DIAG_STAB_5I2_02` (:1247) | ✅ 真闭（标准三） | 同上 |
| 5 | `SET_EQ_DIAG_STAB_5I1` (:1310) | ✅ 真闭（标准三） | `SET_STAB_5I1` + `DIAG_EQ_ADD5` + `EXPAND_STAB_DIAG_5I1` 集合等式链 → 件 3 |
| 6 | `SET_EQ_DIAG_STAB_5I2` (:1318) | ✅ 真闭（标准三） | 同上 |
| 7 | `SET_EQ_DIAG_STAB_5M1` (:1504→:2085) | ❌ 留 sorry（精确残差见 ③） | 需 opp 路线或标记边感知搬运 |

成品文件直译：`lean drafts/LocalAuto24_b4.lean` **exit 0**（全文件，0 error；
含第二遍带 `#print axioms` 的副本亦 exit 0）。sorry 位 **39 → 33**（闭合 6）。

## ② `#print axioms` 逐件实测（成品文件内，namespace 外全名）

```
'Kepler.Text.EQ_DIAG_STAB_5I1_02'   depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.EQ_DIAG_STAB_5I2_02'   depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5I1_02' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5I2_02' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5I1'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5I2'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5M1'  depends on axioms: [propext, sorryAx, choice, Quot.sound]
```
六件 = **标准三，零 sorryAx**；5M1 残留其自身 sorry。证据文件：
`probes/audit_out.txt`（成品副本 + 七条 `#print axioms`，exit 0）。

## ③ 剩余与下一车道输入

**5M1 (1,3)/(1,4) 对角类单点箭头是真残差。** 已核实：
- HOL `OTMTOTJ.hl:1395` 实际对 (1,3)/(1,4) 走 **opp 路线**：
  `PROP_OPP_DIAG_5M1_03/02`（`stab 5M1 1 3 = prop_equ (opp (stab 5M1 0 3)) 2` 等）
  + `YXIONXL2`/`YXIONXL3` + `OPP_IS_SCS`（见 `lean/scripts/local/OTMTOTJ.hl:1395-1500`）。
- Lean 侧 `YXIONXL2_concl`/`YXIONXL3_concl`（LocalAuto1:1387/1685）均 `sorry`；
  `WKEIDFT_concl`（LocalAuto1:2286，baseline :146 的 re-export 源）亦 `sorry` ——
  baseline 注释「PROVED twin」不实，本车道先行否决了该路线。
- w2 式平移搬运对 5M1 失效的精确原因：`scs_5M1` a/b 表在**标记邻类 (0,1)**
  上取 `2*h0`/`cstab`（默认 `2`/`2*h0`），任何 t≢0 的平移都破坏
  `∀ j, a j (j+1) = 2`、`a (x+t)(y+t) = a x y`、`b (x+t)(y+t) ≤ b x y` 三前提
  （`la24-otmtotj-w2` 的判断成立，且本车道确认对 (1,3)→(0,2)、(1,4)→(0,3)、
  以及经 `STAB_SYM` 改道的 (3,1)→(0,3) 全部无解）。

下一车道可选输入：
1. **证 `YXIONXL2/3_concl` 或引 LocalAuto33**（`YXIONXL2_p33`/`OPP_IS_SCS_p33`
   孪生在 LA33，未 import、未验 axiom）+ 复刻 `PROP_OPP_DIAG_5M1_02/03`
   表恒等式（AUEAHEH.hl 文体，25-cell 表检查，难度可控）。
2. 或做 **5M1 专用标记边搬运 kit**：处理 (0,1) 类 cstab/2*h0 标记的
   BBindex/BBs 迁移（本车道 `la24b4_min_eq` 的 BBindex 保持技术可复用）。
3. 5M1 master 的骨架（SET_STAB/DIAG_EQ_ADD5/EXPAND_STAB_DIAG_5M1 链）已就位，
   一旦三件单点箭头 `EQ_DIAG_STAB_5M1_02/03/24`（或 opp 等价物）到位即可照
   5I1 master 文体收口。

## ④ kit 与闸门

- **kit 路径**：`~/c17_backup/lane_snapshots/la24-b4-w3/kit-la24-B4.diff`
  规范化 `--- a/lean/Kepler/Text/LocalAuto24.lean` / `+++ b/…`；
  593 insertions / 16 deletions，**仅 2 个 hunk**：
  (a) :1222 后插入 `la24b4*` 私有 kit（独立私有节，`section…end` 包裹，
  全部 `private theorem`，不触碰任何既有区）；
  (b) :1310 起六件 sorry 体替换（陈述逐字冻结，仅换证明与 DISCHARGES 注）。
  OTMTOTJ1-4 / BERAK / B5-root / MM_5Ix_IMP_MM_5M2 / XWITCCN_CASE_* /
  SF-80 builder 区零改动。
- **apply-check**：/tmp 临时 git 仓（基线为 HEAD 文本）`git apply --check` **PASS**；
  apply 后 `cmp` 与 `drafts/LocalAuto24_b4.lean` **逐字节一致**（roundtrip PASS）。
- **闸门命令**：
  `cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean SET_EQ_DIAG_STAB_5I1`
  （其余五件同理换名）。**与 kit-B3root 无交叠**：本 kit 全部新名 `la24b4*`
  （基线内 grep=0 撞名）、证明显式依赖仅基线已有 primitive
  （SET_STAB_5Ix、DIAG_EQ_ADD5、EXPAND_STAB_DIAG_5Ix、YRTAFYH_concl、
  SCS_5Ix_IS_SCS/BASIC、STAB_MOD/STAB_SYM/DIAG_MOD），可独立 apply，
  亦可与 B3root 任意先后（同文件双 patch 时按行 rebase 即可，内容互不依赖）。
- **commit 草案**：
  ```
  kepler: LA24 B4 — close EQ_DIAG_STAB/SET_EQ_DIAG_STAB 5I1/5I2 (6/7)

  - add private la24b4* cyclic-shift MM-transport kit (w2 b4_kit_part1 port,
    residuals closed: bbindex psi-image, hmem, taustar congr, BBindexMin
    invariance lemma la24b4_min_eq)
  - EQ_DIAG_STAB_5I1_02/5I2_02: shift-transport + YRTAFYH_concl + STAB_SYM
    (replaces sorried WKEIDFT_concl route)
  - SET_EQ_DIAG_STAB_5Ix_02: 5-singleton case split
  - SET_EQ_DIAG_STAB_5I1/5I2: SET_STAB + DIAG_EQ_ADD5 + EXPAND_STAB_DIAG chain
  - SET_EQ_DIAG_STAB_5M1: stays sorry — (1,3)/(1,4) classes need the
    opp route (YXIONXL2/3 sorried in LocalAuto1) or a marked-edge-aware
    transport; residual documented in lane DELIVERY ③
  - sorry 39 -> 33; six items #print axioms = propext/choice/Quot.sound
  ```

## ⑤ 纪律

- 收工主仓 `git status --short` 原文：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  （tracked 零改动；唯一 untracked = A2 glue，未动。无 lake 调用、
  未触 lean/.lake/、无 worktree/symlink；探针全部
  `LEAN_PATH=$(cat /tmp/leanpath.txt) … lean <file>` 串行。）
- 工具调用：本次会话累计 **38 次调用**（含本文件写入）；墙钟 **≈ 1 小时 50 分**
  （均在 ≤100 次 / ≤2h 上限内）。token：见编排者计量。
- 诚实口径：六件「已证」均以成品文件内 `#print axioms` 实测为准（标准三）；
  5M1 如实留 sorry；`WKEIDFT_concl_p24`（baseline :146）依赖
  LocalAuto1:2286 `sorry` 一事为本次新发现，建议后续 lane 修正该注释。

## 附：关键产物路径

- 成品栈：`drafts/LocalAuto24_b4.lean`（2649 行）
- 基线副本：`drafts/LocalAuto24_base.lean`
- 施工/验证探针：`probes/p1_b4.lean`（kit+六件 clone 版，独立 exit 0）、
  `probes/full_out.txt`（全文件 exit 0）、`probes/audit_out.txt`（axioms 审计）、
  `probes/m1.lean`（rw[DIAG_EQ_ADD5] 在 ∃ 绑定下不匹配 → `simp only [fun i j => DIAG_EQ_ADD5 i j]` 的最小复现）
- PLAN：`PLAN.md`
