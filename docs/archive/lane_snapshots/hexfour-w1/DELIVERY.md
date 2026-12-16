# DELIVERY — hexfour-w1（6T1 改走 HOL 四项和，Text 残余清零）

日期 2026-11-14。基线：主仓 `13394692`（含 `aa4416a0` / `252a9777` hE）。worktree `/tmp/hexfour-w1`。
快照：`~/c17_backup/lane_snapshots/hexfour-w1/`（`patch.diff` / `RECON.md` / `b/` / `logs/`）。

## 0. 结论（一句话）

`ht4nn` 路线（被 `ht4nn-probe-w1` 内核证假）已换掉：新增 **HOL 四项和** hex tower
`terminal_hex_taum_four_p19`，据此收口 `empty_6T1_p22` 与 `OCBICBY_6T1_p22`，
并在 14/14 产品标准三成立后完成总装配 `OCBICBY_p22`。
**Close 的两条 `sorry` 全部真证归零**（`LocalAuto22Close.lean` 现零 `sorry`、零 `error`）。

## 1. 净行数

| 文件 | 变动 | 内容 |
|---|---|---|
| `lean/Kepler/Text/LocalAuto19Four.lean` | **+804（新文件）** | 泛化 `r755_noS45S56_p19`（~205）+ 125 条 r755 干净条目 `r755_db_p19`（~139）+ 三层四项链 `hex234_step_p19` / `hex126_step_p19` / `hex135_step_p19`（~380）+ 顶件 `terminal_hex_taum_four_p19`（~45）+ 头注 |
| `lean/Kepler/Text/LocalAuto22Close.lean` | **+462 / −4** | `import Kepler.Text.LocalAuto19Four`（+1）/ `hex_tower_hnum_four_p22`（+128）/ `empty6T1_hex_bridge_four_p22`（+300，几何体逐行复制自 LA22:4670-4963）/ `empty_6T1_p22` 补体（+8−2）/ `OCBICBY_6T1_p22`（+13）/ `OCBICBY_p22` 总装配（+7−2） |
| **合计** | **+1266 / −4** | 删除面 = **恰 2 条 `sorry`** + 2 行 `:= by`→`:=`（陈述一字未动）+ 1 行旧 docstring（改为新 docstring） |

`patch.diff` 头为 `a/lean/... b/lean/...`；主仓 `git apply --check` **PASS**；
worktree `git status` 除这两个文件外零改动（LA19/LA22 **未触碰**）。

## 2. 路线（与 HOL `mk_25`/`mk_5`/`terminal_hex_taum` 逐层同构）

核心判词：第四耳 `taum y234 y2 y3 y4 2 2` **不能白加**（`taum` 可为负，
`X > 0.712 ⟹ X + taum234 > 0.712` 不成立；db 的 `f1/f2` 槽也救不了）。唯一合法通道是
`terminal_hex_234_reduction_p19`（它把耳加进和式，并在 `taum234 < 0 ≤ δ234` 时走
`taud_minimizer_terminal_hex_cases_p19` + `taud_mu_clauses_p19` 的最小点路线）。

```
terminal_hex_taum_four_p19          135-reduction  f1 := τ126 + τ(y1..y6) + τ234
  hex135_step_p19 (i = 0..4)        126-reduction  f1 := τ(y1..y6) + τ234 + D135_i, f2 := 0
    hex126_step_p19 (j = 0..4)      234-reduction  f1 := τ(y1..y6) + D135_i + D126_j, f2 := 0
      hex234_step_p19 (m = 0..4)    r755 干净条目 (m, j, i)
```

- `f1/f2` 通用性（Phase 0 逐行核）：234-reduction 与 126-reduction 在 `(f1, f2)` 上**完全通用**；
  135-reduction 在 `f1` 上通用、`f2` 硬编码 0（本路线不需要它的 f2）。⇒ **GO**。
- 逃逸析取保持 `terminal_hex_taum_p19` 的原形状：`(δ135<0 ∨ δ126<0) ∨ (δ234<0 ∨ eulerA<0)`。
- r755 库只有 **35 条升序索引条目**（`7550003505 a b c`, a≤b≤c）；其余 90 条经
  `r755_body_ikj_p19` / `r755_body_jik_p19` 换位得到（与 HOL `r755_ikj`/`r755_jik` 同构），
  旗标（s45/s56）在每个多重集的升序代表元上一次消掉。`r755_noS45S56_1_p19` 只覆盖 `(1,1,1)`，
  故新增泛化版 `r755_noS45S56_p19 {i}`（六帧级联原样重放、索引参数化）。

## 3. Phase 2 桥的关键判词

`empty6T1_hex_bridge_p22`（LA22:4670）的两个数值输入 `hnum` / `ht4nn` **只出现在最后
`hres` 的 `linarith`**，桥体全是 azim/delta/cyclic 几何机器。故四项和版 = 同一几何体 +
单一四项和输入：

- 第四耳映射（逐字对表）：`y1:=‖vv0‖, y2:=‖vv2‖, y3:=‖vv4‖, y4:=dist(vv2,vv4),
  y5:=dist(vv0,vv4), y6:=dist(vv0,vv2), y234:=‖vv3‖, y126:=‖vv1‖, y135:=‖vv5‖`；
  tower 的 `taum y234 y2 y3 y4 2 2` = `taum ‖vv3‖‖vv2‖‖vv4‖ (dist vv2 vv4) 2 2`
  —— 经 `taum_sym2.1`（1↔2 换位、y4↔y5）+ `hedge 3`/`hedge 2`（邻边 = 2）化为
  `ht3_4` 的 `tau3 (vv2)(vv3)(vv4)` 原子形。`hex_tower_hnum_four_p22` 里一行完成。
- 三个 `δ` 逃逸：`hD1/hD2/hD3`（`DELTA_Y_POS_4POINTS`）原样复用；`eulerA` 逃逸：`hE`，
  但 **不需要**无条件 hE（ER 已证其假）——`empty_6T1_p22` 用 `by_contra` 拿到
  `taustar < 0`，再由 `hE_6T1`（`252a9777`，LocalAuto19Euler:81）在该支给出 hE，
  正是 HOL 的 `PROOF_BY_CONTR_TAC` 形状。
- 复制桥体时唯一需要的替换：LA22 的 `la22periodic_mod` 是 `private`，
  Close 侧改用同语句的本地 `ocb_periodic_mod`（Close:16）。

## 4. 验收（`#print axioms`，逐条实测）

| 目标 | axioms |
|---|---|
| `terminal_hex_taum_four_p19` | `[propext, Classical.choice, Quot.sound]` |
| `hex135_step_p19` / `hex126_step_p19` / `hex234_step_p19` | 同上 |
| `r755_db_p19` / `r755_noS45S56_p19` | 同上 |
| `terminal_hex_taum_p19`（**回归**） | 同上 |
| `hex_tower_hnum_four_p22` | 同上 |
| `empty6T1_hex_bridge_four_p22` | 同上 |
| `empty_6T1_p22` | 同上 |
| `OCBICBY_6T1_p22` | 同上 |
| `OCBICBY_p22`（**14/14 总装配**） | 同上 |
| 回归 `empty_5T1_p22` / `OCBICBY_5T1_p22` / `OCBICBY_4T2_p22` / `OCBICBY_4T3_p22'` / `OCBICBY_4T1_p22` / `OCBICBY_3T6'_p22` / `OCBICBY_3T7_p22` | 同上 |

直编：`LocalAuto19Four.lean` rc=0 / err=0；`LocalAuto22Close.lean` rc=0 / err=0
（5 条 warning 全为既有的 `push_neg` 弃用 / unusedVariables / unusedSimpArgs，非本车道新增语义）。

## 5. 与工单的偏差（需编排者知悉）

1. **Phase 1 落在新文件 `LocalAuto19Four.lean`，未改 `LocalAuto19.lean`。**
   理由：(a) 零回归风险（LA19 一字未动，225 KB 重编省掉 20–40 min 单进程编译）；
   (b) 本仓已有同型先例 `LocalAuto19Euler.lean`（he6t1-w1 也是"新文件 import LA19"）；
   (c) 验收口径按 AGENTS.md §4 模块级：新模块直编 rc=0/err0 + 探针标准三 + 原定理
   `terminal_hex_taum_p19` 回归标准三 —— 三项全绿。
2. **表体比估算大**：125 条 db 条目 + 泛化 `noS45S56` 使 Phase 1 达 804 行（原估 400–600）。
   规模来自 234-reduction 的 5 个 d234 槽不可省（每个 (j,i) 组合都要整列），非结构性返工；
   无单项 >450 行的止损触发（最大单项 = 125 条表 ~139 行）。
3. **Phase 3 已执行**（工单只允许"14/14 产品标准三"时做）：`OCBICBY_p22` 探针 = 标准三，
   删除面恰 1 条 `sorry`。未跑 `LocalAuto16.JEJTVGB_case_breakdown_p16` 的 root 面
   （不属本车道、且禁跑 root）。

## 6. 残余

- **Text 章级 sorry**：`OCBICBY_p22` 已清；`LFLACKU_p23` 与本车道无关（不在 Close/LA19/LA22）。
  本车道触及范围内 Text 侧 `sorry` = 0（Close 与 LocalAuto19Four 均零）。
- `ht4nn` 三条条件件（`empty_6T1_p22_of_ht4nn` / `_only` / `OCBICBY_6T1_p22_of_ht4nn*`）
  **保留未删未用**（工单要求）；它们仍 vacuous，但已不再被 6T1 收口路径引用。
- `LocalAuto19.sol0Bounds_p19`（LA19:333，2 条 `sorry`）仍是既存债（`mu_y_ft_combine2_p19`
  唯一消费者，本路线不经过）——不在本单范围，未动。
- 未做：`lake build` / `auto_gate` / 地图 / root 探针（禁项）。
