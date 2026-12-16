# DELIVERY — fanbase-f0a-w1（F0-a 首发车道）

基线：任务书 HEAD `6b0a6768`；开工实测 `26dbdad7`（编排者已前进；本车道全程
零 tracked 改动，对两端 HEAD 的 kit 均为纯 new-file）。

## ① 七件状态表

模块 `Kepler/Text/FanBaseKit.lean`（namespace `Kepler.Text`，667 行，直调 exit 0
零警告；`lean -o` 阴影树 olean 产件成功）：

| 件名 | HOL 锚（YXIONXL2.hl） | `_p13` 孪生（LocalAuto13.lean） | exit | axiom 面 |
|---|---|---|---|---|
| `EE_EXPAND_BB_VV_fb` | :714-748 | :1555 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `AZIM_EQ_PI_POINT_SYM_0_fb` | :1350 | :1503 | 0 | 同上 |
| `SUM_AZIM_SYM_0_fb` | :1361（:1371 verbatim 重复） | :1510 | 0 | 同上 |
| `AZIM_NEG_FIRST_PI_fb` | :1883 | :1518 | 0 | 同上 |
| `AZIM_COMPL_NEG_fb` | :1932 | :1526 | 0 | 同上 |
| `REMOVE_NEG_AZIM1_SYM_0_fb` | :1961 | :1533 | 0 | 同上 |
| `AZIM_NEG_fb` | :2014 | :1540 | 0 | 同上 |

七件 `#print axioms` 全文 = `probes/p1_consume.log`（含 `#check` 冻结签名）。
七件零 sorryAx —— **目标标准三全达成，无残留具名债**。辅助机械件全部 private
（mod/周期、collinear 取反传输、镜像标架 kit、AzimSpec 组装器 ×5、vvInjMod/vvSuccNe），
不外泄名字面。

## ② 对下游的接口承诺（签名冻结清单）

签名以 `probes/p1_consume.log` 的 `#check` 输出为准（逐字冻结）：

- `EE_EXPAND_BB_VV_fb (s : ScsV39) (vv : ℕ → V3) (k : ℕ) (V : Set V3)
  (E : Set (Set V3)) (FF : Set (V3 × V3)) (i : ℕ) : s.k = k → vv '' univ = V →
  (fun i => {vv i, vv (i+1)}) '' univ = E → (fun i => (vv i, vv (i+1))) '' univ = FF →
  isScsV39 s → ¬k ≤ 3 → BBsV39 s vv → ee (vv i) E = {vv (i+1), vv (i+k-1)}`
- azim-neg 六件：假设槽 = LA13 孪生逐字（两条 ¬Collinear ℝ {0, ·, ·}（+ SUM 的
  azim ≤ π；FIRST_PI 的 0 < azim））。

下游取用方式：F0-b/F1/F2/F3/S 车道与 LA33 各 +1 行
`import Kepler.Text.FanBaseKit`（LA33 在 S 链完工时 import；本模块不 import 任何
LA13+/LA33 侧模块，无环）。
- **F0-b**（fan 运输两件）：可立即叠加，无需本模块内容（独立），共享本模块的
  collinear 传输 kit 思路即可。
- **F1**（FAN-free 机械五件）：根输入 = `EE_EXPAND_BB_VV_fb`（HOL 内
  IVS/SYM_AZIM/FF_ITER/CONVEX 的共享根）；F1 需自证的二元 azimCycle 微件不受影响。
- **F3 / S 链**：azim-neg 六件即 la33 移交清单第 1 步与 CONVEX_LOCAL_FAN 的
  显式输入；`AZIM_NEG_fb` 与 Assembly private `azimMirror` 同形（下游若在
  Assembly 编译锥内可继续用 private 版，二者 axiom 面一致）。
- 需要提公的候选（后续车道共识后由编排者决定，本车道不动）：`periodicModFb`/
  `vvInjModFb`/`modPredFb`（F1/F2 大概率复用）与 `azimSpecNegFb` 系（F3 的
  LOCAL_FAN_DUAL 需要 opp 运输时复用）。

## ③ 剩余

- 本车道七件**无剩余**（零 sorry、axiom 面标准三）。
- 族内剩余（后续车道，非本车道债）：F0-b 两件、F1 五件、F2 七件、F3 巨证层
  （LOCAL_FAN_DUAL/CONVEX_LOCAL_FAN，LA3 HYP_p3 三处假设形刻画若不先补则为深水区）、
  S 链 ScsV39 孪生 11 件（SCS_OPP_REFL 新小件起）——按 scout §4 DAG 依赖可并行/叠加。
- 编排注记：新模块入主仓后首次闸编译需先闸 FanBaseKit（olean 编排负担，
  fprime-bridge DESIGN §2-(B) 同款记录）；rule 5 跳过由本 DELIVERY ①探针日志补偿。

## ④ kit 路径 + 闸命令 + commit message 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-f0a-w1/kit-f0a-fanbase.diff`
  （new-file hunk：`lean/Kepler/Text/FanBaseKit.lean`；主仓根 `git apply --check` **PASS** 实测）。
- 闸命令（编排者入仓后）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean EE_EXPAND_BB_VV_fb
  ```
  注意：新文件零删除行会使闸跳过 rule 5 的 axiom 探测——**以
  `probes/p1_consume.log`（七件 `#print axioms` = 标准三）为 axiom 证据附件**。
- commit message 草案：
  ```
  Kepler.Text.FanBaseKit: F0-a fan-base root + azim-neg six (ScsV39 world)

  New low-level bridge module (lane fanbase-f0a-w1). Ports the YXIONXL2.hl
  fan-base total root EE_EXPAND_BB_VV (:714-748) and the six azim-neg
  identities (:1350/:1361/:1883/:1932/:1961/:2014) onto the LA1 ScsV39
  record (LA13's _p13 twins live on the non-defeq ScsV39P13 and are
  unreachable by the LA33/LA32/LA1 consumers). EE_EXPAND is proved by the
  direct periodicity + mod-k injectivity route (VV_INJ content) instead of
  the HOL local_fan sigma-orbit; the azim-neg six follow the Assembly 2c.6
  azimSpecNeg/azimMirror route (private there, re-ported here). All seven
  pieces: #print axioms = [propext, Classical.choice, Quot.sound].
  Discharges: none yet (F0-a root lane); enables F0-b/F1/F2/F3/S lanes and
  step 1 of the la33 handover list.
  ```

## ⑤ 纪律披露

- 主仓 `git status --short` 原文（会话末实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  唯一允许 untracked，未删；tracked 零改动。无 worktree/symlink 入仓；本车道
  产物全部在快照 `drafts/`（源文件）与 `kit-f0a-fanbase.diff`。
- 零 lake 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`、
  driver 85775/85789、watch 85776。lean 进程全程串行、`nice -n 19`。
- 探针命令原文见 `probes/PROBE_COMMANDS.txt`；日志：`probes/compile_final.log`
  （exit 0 零警告）、`probes/p1_consume.log`（七件 #check + #print axioms）、
  `probes/p0_spec_destruct.lean`（AzimSpec 解构路线探针）。
- 诚实口径：EE_EXPAND 证体走纯组合路线（VV_INJ + 周期性），不经 HOL 的
  local_fan σ-轨道四件套（陈述逐槽同 `_p13` 孪生，数学内容同源，差异已在
  PLAN.md 逐件标注）；azim-neg 的 AZIM_NEG 系 Assembly §2c.6 private 已证件的
  同证移植（不可 import，故重录）。七件无一残留 sorry；无新数学。
- token：见编排者计量。
