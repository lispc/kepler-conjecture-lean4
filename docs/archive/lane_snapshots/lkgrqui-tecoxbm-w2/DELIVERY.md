# DELIVERY — lkgrqui-tecoxbm-w2（TECOXBMv2_p35 六步 ladder，2026-10-28）

基线 = 四 kit 叠加态。**两套基线均验**（编排者 2026-10-28 更新：叠加序改
C1 → kit-c3a-full → ③b → C2）：

- 新序 `/tmp/LA35_stack4full.lean`（3,614 ln，8 sorry；复刻 /tmp/tcxfullchk 干净
  复现 BASEFULL_OK）：**交付 diff 的正基线**。`git apply --check` PASS →
  应用后 `cmp` 编译件 ROUNDTRIP_OK（逐字一致）→ 全文件直译 **exit 0**，
  sorry 警告 **8 → 10**（TECOXBMv2 自根保持 + 新增 step04/05 两具名残根）。
- 旧序 `/tmp/LA35_stack4.lean`（3,184 ln，9 sorry；复刻 /tmp/tcx，BASE_OK）：
  `git apply --check` PASS → 应用后全文件直译 **exit 0**，sorry 9 → 11。
- 本车道区段（vvOrbit_p35 止 :1126，TECOXBMv2 :1128-1141）两基线逐字一致。

## ① 逐步状态表（HOL 锚 = lean/scripts/local/QKNVMLB.hl）

| step | 陈述 | HOL 段 | exit | axiom 面（实测 probes/la35_stack4full_axioms.log；`choice`=Classical.choice） | 残根 |
|---|---|---|---|---|---|
| `TECOXBMv2_step01_p35` | `s.k = 4 ∨ 5 ∨ 6` | 3743-3772 | 0（草案 v2 + 两基线全文件） | `[propext, choice, Quot.sound]` | 无 |
| `TECOXBMv2_step02_p35` | `2 ≤ dist u w` | 3775-3838（每 case SUBGOAL 同形×3） | 0 | 同上 | 无 |
| `TECOXBMv2_step03_p35` | `{u,w} ⊆ V_SY_p4 (cycRow_p23 vv s.k)` | 3774-3812 / 3874-3880 / 3954-3960 | 0 | 同上 | 无（走 LA23 真证 `IS_SCS_IN_V_SY_{4,5,6}_p23`） |
| `TECOXBMv2_step04_p35` | k=4 每 dart wedge 覆盖（**假设式冻结残根**：hIN/hVEF = LA23 `IN_IS_SCS_CASE_4_p23`/`V_E_FF_IS_SCS_CASES_4_p23` 结论逐字） | 3838-3900 | 0（带 sorry） | `[propext, sorryAx, choice, Quot.sound]` | 自身。阻断 = `TECOXBM1_p11`/`TECOXBM2_p11`（LA11:1515/1529，sorry 且 LA1+LA2 冲突不可达）+ LA23 双 feeder（sorry） |
| `TECOXBMv2_step05_p35` | k=5∨6 同构（feeder 蕴含式） | 3874-3960 / 3954-4024 | 0（带 sorry） | 同上 | 自身（同上四件） |
| `TECOXBMv2_step06_p35` | 总装三 case 折回（消费 step01 + h4/h56） | 4024 前收口 | 0 | `[propext, choice, Quot.sound]` | 无 |
| `TECOXBMv2_p35` 本体 | **陈述逐字冻结未动**；body 保持 `sorry`，DISCHARGES 更新（残根改名 + 六行闭合模板） | 3730-4024 | 0（带 sorry） | `[propext, sorryAx, choice, Quot.sound]` | 经 step04+step05（根集改名） |

停步依据（纪律 5）：wedge 覆盖（TECOXBM1 内容 = NONPARALLEL_BALL_ANNULUS +
DETERMINE_WEDGE_IN_FAN + row-separation 巨链）全库无任何层真证（LA11 两件
sorry；LA8/LA23/LA4 无 TECOXBM 名下定理）；按其移植非本车道规模且属
「为过关新造数学」禁区，故 step04/05 以具名假设式残根交付。

## ② 根集账（assumption-form 口径；实测 log 同上）

- `#print axioms TECOXBMv2_p35` = `[propext, sorryAx, choice, Quot.sound]`。
  **目标标准三未达**（诚实口径）：本体 sorry 保持，残根由「TECOXBMv2_p35
  一根」改名为「`TECOXBMv2_step04_p35` + `TECOXBMv2_step05_p35` 两根」；
  两根闭合后 TECOXBMv2_p35 即标准三（闭合模板已写入其 DISCHARGES 注：
  `refine TECOXBMv2_step06_p35 … ?_ ?_` + step04/step05 套用）。
- `QKNVMLB1_p35`：直接根集**现状不变** = `{TECOXBMv2_p35, F_PRIME_EQ_F_vv_p35,
  EJRCFJD_p35}`（LE4F 消费位 QKNVMLB1_LE4F_p35 内 grep 实测恰此三件；V/E_PRIME
  对已闭）。目标 `{F_PRIME_EQ_F_vv_p35, EJRCFJD_p35}` 的达成条件照旧 = 闭
  TECOXBMv2_p35，即下一车道闭 step04+step05 两根（step01/02/03/06 已备）。
- `QKNVMLB3_LE4_p35`：本体仍整身 sorry（:3714），无直接消费位变化；其
  DISCHARGES 点名的未来进料 `TECOXBMv2` 的账目同上细化（六步中四步已真证）。
  `#print axioms` 仍 `[propext, sorryAx, choice, Quot.sound]`（自根）。

## ③ 剩余 / 下一车道输入

- **闭 `TECOXBMv2_step04_p35` / `step05_p35`** 需四件落地（全部已在库具名）：
  1. `Tecoxbm.TECOXBM` 的 LA1 层真证移植（TECOXBM.hl:1456/1682/1726；现有
     LA11 形为 Fin k 矩阵 + sorry，且 LA11 不可达——移植时绕开 LA2 依赖）；
  2. LA23 `IN_IS_SCS_CASE_{4,5,6}_p23` 填体（B_SY1 body 成员）；
  3. LA23 `V_E_FF_IS_SCS_CASES_{4,5,6}_p23` 填体（V/E/F 图像识别；残根已把
     两者结论冻结为假设式，落地后逐字喂入即可）；
  4. （TECOXBM 前提内的 `¬({u,w} ∈ E)` 在文件内已有真证 `DIAG_NOT_IN_EDGES_p35`，
     `2 ≤ dist`/`⊆ V_SY` 由 step02/03 供给——无需新做）。
- step04/05 的假设式 hIN/hVEF 类型 = LA23 六件的结论逐字（含 Fin 4/5/6 窗口
  变体），可直接作为 qknv2b 后续或新 lane 的验收清单。
- `QKNVMLB1_p35` 侧不受本次改动影响（LE4F 壳与三根原样）；桥接波两根
  （F_PRIME / EJRCFJD）仍由 fprime-bridge 车道负责。

## ④ kit 路径 + 闸命令 + commit message 草案

- kit：`~/c17_backup/lane_snapshots/lkgrqui-tecoxbm-w2/kit-tecoxbm-incremental.diff`
  （对叠加态；2 hunks：步进节插入 + TECOXBMv2 DISCHARGES 注更新；181 ln）。
  两基线 `git apply --check` 均 PASS；新基线应用后 `cmp` 编译件逐字一致。
- 闸命令：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean TECOXBMv2_p35`
  （车道未跑闸——纪律 6；非 lake 验收 = probes/ 三份 log）。
- `#print axioms` 合入后复核名单：`TECOXBMv2_step01_p35` / `step02_p35` /
  `step03_p35` / `step06_p35`（应标准三）；`TECOXBMv2_p35` / `step04_p35` /
  `step05_p35`（应恰含 sorryAx，各一根）。
- commit message 草案：
  `LA35: TECOXBMv2 six-step ladder (lkgrqui-tecoxbm-w2): close step01 (k∈{4,5,6}) / step02 (2≤dist) / step03 (window membership via LA23 IS_SCS_IN_V_SY) / step06 (assembly), standard three; freeze assumption-form residuals step04/step05 (wedge coverage; TECOXBM1/2_p11 sorry+unreachable, LA23 JKQEWGV feeders sorry); TECOXBMv2_p35 root renamed to the two residuals; stacking baselines 8→10 / 9→11 sorry, both full-file exit 0`

## ⑤ 纪律披露

- 主仓 tracked 零改动：`git status --short` 原文 = `?? lean/Kepler/A2QITNPEAGlue.lean`
  （唯一允许行；结束时刻复核）。施工全部在 /tmp 副本（/tmp/tcx、/tmp/tcxfull、
  /tmp/tcxfullchk）与快照 drafts/。
- 零 `lake` 子命令；未触 `lean/.lake/`、构建锁 /tmp/kepler_build_lock.dir、
  driver/watch 进程；无 worktree/symlink。探针 6 枚全部
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/lean4-v4.32.2/bin/lean <file>`
  单进程串行（命令原文 probes/COMMANDS.txt）。
- 陈述冻结：`TECOXBMv2_p35` 声明与叠加态逐字同形（body/DISCHARGES 注除外，
  DISCHARGES 更新按 mid 车道先例）；六步均为新增 `*_p35` 名（无全局命名冲突，
  草案与叠加态以 import 共存验证）。草案 v1 无残留（v2 为最终）；残根 step04/05
  的 sorry 各带 DISCHARGES 具名阻断。零 admit/native_decide；`#print axioms`
  置于 namespace 外（全名）；未 `open Classical`（草案头 `open Kepler.Geom Set`，
  案内证明未用 case split）；不可动区（F_PRIME/EJRCFJD/EQ4-CARD_FF/QKNVMLB2）
  零触碰（diff hunks 仅 :1127 插入与 :1282 注两处）。
- token 量级：见编排者计量。
