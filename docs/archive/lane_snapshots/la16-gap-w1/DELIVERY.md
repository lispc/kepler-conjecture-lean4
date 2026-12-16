# DELIVERY — LA16 真缺口车道 `la16-gap-w1`

- 基线：`431ee3f3`（开工时 HEAD；`git diff 48144ea3..431ee3f3 -- lean/Kepler/Text/LocalAuto16.lean` 为空，11 条 own-sorry）。施工期间其他车道把 HEAD 推进到 `7c59149c`；收工时复核 `git diff 48144ea3..HEAD -- lean/Kepler/Text/LocalAuto16.lean` 仍为空，行号与文件内容基线不变。主仓 `git status --porcelain` 收工为空（tracked 文件零改动）。
- 工作副本：`/tmp/la16-gap-w1/work/`（只复制了 `lean/Kepler/Text/LocalAuto16.lean` 与 lake 配置，`.lake` 为只读符号链接；无 `lake build`、无 `auto_gate.sh`、无官方地图仪器）。
- 编译纪律：仅 `nice -n 19 lake env lean`，串行/至多 2 并发。
- 产物：
  - `patch.diff`：相对 `431ee3f3`，只含 `lean/Kepler/Text/LocalAuto16.lean`（`1 file changed, 503 insertions(+), 45 deletions(-)`）。`git apply --check` 在当前 HEAD 通过。
  - `logs/`：整文件编译、逐件 axiom、陈述切片 `cmp`、孪生体 axiom 证据、探针源码。
  - 本文件。

## 1. 结果：5/5 全部关闭（B 类 2 + C 类 3）

| # | 声明 | 类 | 新文件行号 | 新增/删除行 | 依赖新增 | `#print axioms` | 结果 |
|---|---|---|---|---|---|---|---|
| 1 | `taum_dih_y_p16` | B（LA38 孪生） | 1102（helpers 1015–1100） | +89 / −6 | 0（全在 LA16 面内） | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| 2 | `ear_acute_p16` | B（LA33 孪生） | 601（helpers 557–599） | +73 / −6 | 0 | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| 3 | `K_SUC_2_MOD_F_SUB_ID_p16` | C（本地算术） | 1315 | +88 / −5 | 0 | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| 4 | `quad_nonexist_849_p16` | C（registry 投影） | 799 | +30 / −4（另共享 kit +157） | 0（kit 本地移植） | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| 5 | `quad_diag_362_p16` | C（registry 投影） | 834 | +37 / −4（共享同一 kit） | 0 | `[propext, Classical.choice, Quot.sound]` | **PASS** |

- 共享 `DELTA_Y_POS_4POINTS` 私有 kit：新文件 637–793 行（`p16_coe_sub/smul/zero`、`p16_cos_law`、`p16_deltaX_gram_aux`、`p16_det_gram_eq`、`p16_det_gram_nn`、`p16_deltaY_pos_4`、wrapper `DELTA_Y_POS_4POINTS_p16`），+157 行；两件 quad 各计一次使用，不重复计入上表。
- 全部 5 件都**没有**新增 `axiom`/`sorry`/`admit`/`native_decide`（`patch.diff` 的新增行中没有 `sorry` 语句，只有一条顶层注释含 `sorry` 字样）；陈述逐字冻结，见 `logs/statement_cmp.log`（5/5 SAME）。

## 2. 逐件说明

### 2.1 `taum_dih_y_p16`（B 类，X/5 第 1 件）

- 孪生体：LA38 私有 `p38_taum_dih_y`（LA38:769），配套 `p38_const1_eq`（754）、`p38_dihY222222`（706）。陈述逐字相同。
- 搬法：三个 helper 以 `dihY222222_p16` / `const1_eq_p16` / `taum_dih_y_aux_p16` 为名逐字搬 proof body（`p38_`→`p16_` 仅改名与注释），目标 `taum_dih_y_p16` 用 `taum_dih_y_aux_p16` 收口。没有 import LA38，没有触碰 nonlinear registry 本体。
- 依赖面：`SphereKit.{dihY,dihXf,deltaX,deltaX4,atn2,solY,lnazim,const1,taum,ly}`、`LocalAuto1.{rho,sol0}`、`PackingAuto2.{h0,sol0}` 均在 LA16 现有 import 闭包内（经 LA1/SphereKit），无新 import。
- 验证：`logs/axioms_taum_dih_y_p16.log` 标准三；`logs/statement_cmp.log` 陈述 SAME。

### 2.2 `ear_acute_p16`（B 类，X/5 第 2 件）

- 孪生体：LA33 `ear_acute_p33`（LA33:2002），标准三；helper `atn2_neg_of_y_neg_p33`、`upsX_factor_p33`、`ups_triangle_p33`。
- 搬法：三个 helper 改名为 `*_p16` 逐字搬入；证明体照搬，唯一适配是 LA16 的假设已是 `0 < upsX (y1 * y1) ...`（LA33 写作 `y1 ^ 2`，定义相等），故直接传 `hups`，去掉 `simpa only [pow_two]`。registry 实例 `2485876245a` 来自假设 `h : main_nonlinear_terminal_v11`，未 import LA33。
- 验证：`logs/axioms_ear_acute_p16.log` 标准三；陈述 SAME。新增 2 条 `push_neg` deprecation warning（与 LA33 原文一致，非错误）。

### 2.3 `K_SUC_2_MOD_F_SUB_ID_p16`（C 类，X/5 第 3 件）

- 陈述数值已核验（侦察：k=2..39、i<200 无假例；本车道又用 `omega` 分支覆盖证明，非 `native_decide`）。
- 证明结构：`set q := i % k`；用 `Nat.mod_add_mod` 把 `(i+2)%k` 降到 `(q+2)%k`，用 `Nat.add_mod` 把 `(i+k-1)%k` 降到 `(q+k-1)%k`；再对 `q` 分四支：`q=0`、`1≤q≤k−3`、`q=k−2`、`q=k−1`；每支用 `Nat.mod_eq_of_lt` 展开两个 `% k` 后 `omega`/`norm_num` 收口。
- 验证：`logs/axioms_K_SUC_2_MOD_F_SUB_ID_p16.log` 标准三；陈述 SAME。

### 2.4 `quad_nonexist_849_p16`（C 类，X/5 第 4 件）

- **对工单映射的修正**：工单 §5.4 把 registry 前目标成 `(d21,d23,d24,d34,d14,d13)` 并把 `DELTA_Y_POS_4POINTS` 用在 `(v2,v1,v3,v4)`；但 `LocalAuto1.mainEstimate_8495326405` 的实际参数盒（`y3,y6 ∈ [3.01,6]`，`y1,y2,y4 = 2`，`y5 = 2*h0`）与 HOL `BKOSSGE.hl:69` 的调用 `[dist(v3,v4); dist(v2,v3); dist(v1,v3); dist(v1,v2); dist(v1,v4); dist(v2,v4)]` 一致，即顺序是 `(d34,d23,d13,d12,d14,d24)`；HOL 对 `DELTA_Y_POS_4POINTS [v3;v4;v2;v1]` 取值。按工单原顺序，`hpos` 的第 6 槽会是 `d12` 而 `hneg` 第 6 槽是 `d13`，`linarith` 无法闭合。**本件按实际定义 + HOL 源施工**：`hreg 2 2 d13 2 (2*h0) d24`，`hpos := DELTA_Y_POS_4POINTS_p16 v3 v4 v2 v1`，`simpa [h12,h23,h34,h14,dist_comm]` 对齐后 `linarith`。
- 验证：`logs/axioms_quad_nonexist_849_p16.log` 标准三；陈述 SAME。

### 2.5 `quad_diag_362_p16`（C 类，X/5 第 5 件）

- 与 2.4 同一映射修正：registry `mainEstimate_2171548893` 的实际槽位是 `(d34,d23,d13,d12,d14,d24)`，HOL 同样调用 `[dist(v3,v4); ...]` + `DELTA_Y_POS_4POINTS [v3;v4;v2;v1]`。
- 证明：`by_contra` + `not_or` 得 `3.62 < d13`、`3.62 < d24`；registry 12 前提逐条给出（两条长对角上界用 `dist_triangle` 得 `≤ 5.01 ≤ 6`）；与 `DELTA_Y_POS_4POINTS_p16` 的非负性 `linarith` 矛盾。
- 验证：`logs/axioms_quad_diag_362_p16.log` 标准三；陈述 SAME。

## 3. 孪生体 axioms 证据（搬 proof body 前已实测）

探针 `logs/AxiomTwin.lean`（import LA33+LA38）与 `logs/AxiomTwin3/4.lean`（对 LA38 私有名做 `Lean.collectAxioms`）：

```
Kepler.Text.ear_acute_p33            [propext, Classical.choice, Quot.sound]
Kepler.Text.DELTA_Y_POS_4POINTS      [propext, Classical.choice, Quot.sound]
_private...p38_taum_dih_y            [propext, Classical.choice, Quot.sound]
_private...p38_const1_eq             [propext, Classical.choice, Quot.sound]
_private...p38_dihY222222            [propext, Classical.choice, Quot.sound]
```
摘要见 `logs/twin_axioms.log`；原始输出 `logs/twin_axioms_private.log`。

## 4. own-sorry before/after

| 口径 | before（431ee3f3） | after | 说明 |
|---|---|---|---|
| `^\s+sorry\s*$` | **11** | **6** | 关闭 5 件，恰好剩 D4 + E1 + F1 |
| 裸 `grep sorry` | **13** | **8** | 11→6 的代码行；两条顶层注释提到 `sorry` 保留（79、94 行） |

剩余 6 条声明（`logs/sorry_warnings_after.txt` 与整文件编译 warning 逐行对应）：

- `real_continuous_dih_y_wrt4_p16`（1113）
- `real_continuous_dih_y_wrt5_p16`（1122）
- `real_continuous_dih_y_wrt6_p16`（1131）
- `real_continuous_taum_p16`（1141）
- `SCS_GENERIC_SYM_0_p16`（1222）
- `CQAOQLR_p16`（1405）

## 5. 整文件编译与验证

- `logs/baseline_compile.log`：工作副本基线 RC=0，11 条 `declaration uses 'sorry'`。
- `logs/full_compile.log`：修改后 RC=0，**6** 条 `declaration uses 'sorry'`（= 剩余声明数 6）。另有无害 warning：2 条 `push_neg` deprecation（LA33 移植体原文）+ 1 条 `sub_dotProduct` unused simp arg（LA38 移植体原文）。
- `logs/per_item_lines.log`：逐件新增行数。
- `logs/statement_cmp.log`：5/5 声明切片 `SAME`（脚本 `check_stmts.py`，仅比较到 `:=` 之前的类型）。
- `logs/patch_check.txt`：`git apply --check` 通过。
- `logs/head_check.txt`：基线/收工 HEAD 审计与主仓 clean 证据。

## 6. 一段话结论

LA16 的 5 件真缺口（B 类 2 + C 类 3）全部关闭：`taum_dih_y` 与 `ear_acute` 分别从 LA38/LA33 的已证孪生体逐字搬 proof body；`K_SUC_2_MOD_F_SUB_ID` 用 `i % k` 四分支的模算术本地证明；两件 quad 用 LA38 本地移植的 `DELTA_Y_POS_4POINTS` kit（+157 行私有块）对 `(v3,v4,v2,v1)` 做 Cayley–Menger 投影并 `linarith` 收口。5 件 `#print axioms` 全部为标准三，未消费 LA22 的任何 still-sorry `derived_form_*`，未新增 taint，陈述逐字未改；LA16 own-sorry 11→6，剩余恰好是 D 类连续性 4 件 + E `SCS_GENERIC_SYM_0` + F `CQAOQLR`。工作过程中发现并修正了工单对两件 quad 的 registry 槽位映射（实际/HOL 顺序为 `(d34,d23,d13,d12,d14,d24)`，`DELTA_Y_POS_4POINTS [v3;v4;v2;v1]`）。

## 7. 下一波建议（剩余 6 件）

1. **D 类连续性 4 件（优先）**：`wrt4/5/6` + `real_continuous_taum`。建议走 **Route B（clean）**：本地造 atn2 在“第一参数 > 0”处的 `ContinuousAt` kit（约 90–130 行；Mathlib 无 `Real.atan2`），再逐 slot 组合；这样不引入 LA22 三个 still-sorry `derived_form_dih_x_wrt_x*` 的 `sorryAx`。`taum_dih_y` 已闭，`real_continuous_taum` 只剩 wrt 套件 + `deltaY`/`upsX` 轮换对称（`unfold+ring`）。若时间压力大，Route A 可快速减 own-sorry 但会把 `sorryAx` 带进 LA16 的依赖图，不建议作为默认。
2. **E `SCS_GENERIC_SYM_0`**：可做，预估 150–250 行；核心是对立索引对 `{w i, w(i+1)} = -{v j, v(j+1)}`、`affGe/affLt` 在 `{0}` 基上的取负引理，以及 `-(A) ∩ -(B) = -(A ∩ B)`。先做索引/aff 侦察再开写。
3. **F `CQAOQLR`**：仍被 `TFITSKC_p27` / `TFITSKC_concl` 的 still-sorry 堵死；在 TFITSKC 波落地 + `SCS_GENERIC_SYM_0` 关闭前不要派。落地后是约 150–250 行的总装（含 TFITSKC 的 taint 风险）。

## 8. 日志清单（`~/c17_backup/lane_snapshots/la16-gap-w1/logs/`）

- `baseline_compile.log`、`full_compile.log`、`full_compile_w15.log`
- `axioms_ear_acute_p16.log`、`axioms_quad_nonexist_849_p16.log`、`axioms_quad_diag_362_p16.log`、`axioms_taum_dih_y_p16.log`、`axioms_K_SUC_2_MOD_F_SUB_ID_p16.log`、`axioms_DELTA_Y_POS_4POINTS_p16.log`
- `twin_axioms.log`、`twin_axioms_private.log`
- `statement_cmp.log`、`per_item_lines.log`、`own_sorry_{before,after}_{regex,bare}.txt`、`sorry_warnings_after.txt`
- `head_check.txt`、`patch_check.txt`
- 探针源码：`Probe1.lean`（B+C 三件）、`Probe2.lean`（quad 装配，用 LA38 已证件）、`Probe3.lean`（本地移植 kit + 两件 quad）、`kit_extract.lean`、`AxiomTwin*.lean`
- 源块摘录：`p38_taum_block.lean.txt`、`p33_ear_block.lean.txt`、`port_kit_{1..4}.txt`
- 脚本：`/tmp/la16-gap-w1/check_stmts.py`（陈述切片 cmp）
