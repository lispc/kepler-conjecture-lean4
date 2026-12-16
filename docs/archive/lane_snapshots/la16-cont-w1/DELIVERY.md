# DELIVERY — LA16 D 类连续性车道 `la16-cont-w1`

- 基线：`b6063c90`（任务指定）；交付时主仓 HEAD 前进到 `1cc67114`（其他车道提交，期间经 `6fd126d8`）。`git diff b6063c90..1cc67114 -- lean/Kepler/Text/LocalAuto16.lean` 为空，行号/内容基线不变。
- 工作副本：`/tmp/la16-cont-w1/work/`（只复制 `lakefile.toml` / `lake-manifest.json` / `lean-toolchain` + `Kepler/Text/LocalAuto16.lean`，`.lake` 为只读符号链接）。
- 编译纪律：仅 `nice -n 19 lake env lean Kepler/Text/LocalAuto16.lean`（单文件，串行，无并发）；无 `lake build`、无 `scripts/auto_gate.sh`、无地图仪器。
- 主仓 tracked 文件零改动（`git status --porcelain` 收工为空；主仓 LA16 与 `b6063c90` 逐字节相同）。
- 产物：`patch.diff`（相对 `b6063c90`，只含 LA16，`1 file changed, 234 insertions(+), 20 deletions(-)`；在 HEAD `1cc67114` 上 `git apply --check` 通过，且应用到 `b6063c90` 原始文件后与工作副本逐字节相同）、`logs/`、本文件。

## 1. 结果：4/4 全部关闭（D 类连续性）

| # | 声明 | 新文件行号 | 行数 | `#print axioms` | 结果 |
|---|---|---|---|---|---|
| 1 | `real_continuous_dih_y_wrt4_p16` | 1282–1289 | 8 | `[propext, Classical.choice, Quot.sound]` | **PASS** |
| 2 | `real_continuous_dih_y_wrt5_p16` | 1293–1300 | 8 | 同上 | **PASS** |
| 3 | `real_continuous_dih_y_wrt6_p16` | 1304–1311 | 8 | 同上 | **PASS** |
| 4 | `real_continuous_taum_p16` | 1318–1344 | 27 | 同上 | **PASS** |

- 共享 `atn2` 连续性 kit：新文件 1109–1275（**167 行**；其中纯 `atn2` 核心 `atn2_eq_arctan_div_p16` + `continuousAt_atn2_comp_p16` 为 1123–1158，**36 行**）。kit 的 11 个私有声明 + 4 件公开定理全部 `[propext, choice, Quot.sound]`（`logs/axioms_w16_all.log` 与逐件 `logs/axioms_*.log`）。
- 4 件陈述逐字冻结：`logs/statement_cmp.log` 4/4 `SAME`。
- 新增行中无 `sorry` / `axiom` / `admit` / `native_decide`；无新 import；未消费 LA22 任何 `derived_form_dih_x_wrt_x{4,5,6}_p22`（Route B clean）。

## 2. 做法（Route B clean）

### 2.1 本地 `atn2` 连续性 kit（167 行）

Mathlib 无 `Real.atan2`。关键观察：`SphereKit.atn2` 在 `0 < x` 的右半平面上三支都与 `Real.arctan (y / x)` 一致。

- `atn2_eq_arctan_div_p16`：`0 < x → atn2 x y = arctan (y/x)`。分三支：`|y| < x` 直接 `rfl`；`0 < y` 用 `Real.arctan_inv_of_pos`；`y < 0` 用 `Real.arctan_inv_of_neg`（`y = 0` 与 `¬ |y| < x` 矛盾）。
- `continuousAt_atn2_comp_p16`：`f`、`g` 在 `q0` 连续且 `0 < f q0` 时 `q ↦ atn2 (f q) (g q)` 连续。由 `f q0 > 0` 得邻域上 `f > 0`，在该邻域把 `atn2` 换成 `arctan (g/f)`，再用 `ContinuousAt.congr` + `Real.continuous_arctan` + `ContinuousAt.div`。
- `continuousAt_dihXf_wrt{4,5,6}_p16`：`dihXf = π/2 + atn2 (sqrt (4 x1 deltaX)) (-(deltaX4))`；`sqrt` 连续（`Real.continuous_sqrt`），`deltaX` / `deltaX4` 是多项式（`unfold; fun_prop`）；`0 < sqrt (4 x1 deltaX)` 由 `h1 : 0 < x1` 与 `hd : 0 < deltaX` 经 `Real.sqrt_pos.mpr` + `positivity`。
- `continuousAt_dihY_wrt{4,5,6}_p16`：`dihY y1..y6 = dihXf (y1²) ... (y6²)`；用 `ContinuousAt.comp` 与 `q ↦ q*q` 复合，`hd : 0 < deltaY` 经 `simpa only [deltaY]` 转成 `0 < deltaX (y1²) ... (y6²)`。
- `deltaY_rot231564_p16` / `deltaY_rot312645_p16`：`taum` 第二、三项的槽位旋转在 `deltaY` 下不变（`unfold deltaY deltaX; ring`；即 `deltaX` 的 Cayley–Menger 对称性，已数值核验）。
- `upsX_swap12_p16`：`upsX a b c = upsX b a c`（`unfold upsX; ring`）。

**为什么 `hu1/hu2` 在连续性里用不到**：连续性只需 `atn2` 第一参数在基点为正，即 `4 * y1² * deltaY > 0`，由 `hy1` 与 `hdy` 给出；`upsX` 只在 Ocbicby 的导数 kit（`derived_form_dih_x_wrt_x*`）里用于可微性。四件公开定理保留原 `hu*` 假设（陈述未改），证明里以 `have _ := hu1` 显式引用以避免 unused-variable warning。

### 2.2 `real_continuous_taum_p16`

`taum_dih_y_p16`（上一波已闭，标准三）把 `taum y1 y2 y3 q y5 y6` 展开成三项 `rho * dihY`：

- 第 1 项槽位 4 → `wrt4`（`hy1`, `hdy`, `hu1`, `hu3`）；
- 第 2 项参数旋转为 `(y2,y3,y1,y5,y6,q)`，槽位 6 → `wrt6`（`hy2`, `deltaY_rot231564`, `hu2`, swap12 `hu1`）；
- 第 3 项旋转为 `(y3,y1,y2,y6,q,y5)`，槽位 5 → `wrt5`（`hy3`, `deltaY_rot312645`, swap12 `hu3`, swap12 `hu2`）。

三项乘常数相加再减常数保持连续，最后用 `ContinuousAt.congr` + `filter_upwards` 把展开式换回 `taum`。

## 3. own-sorry before/after（两个口径）

| 口径 | before（`b6063c90`） | after | 说明 |
|---|---|---|---|
| `^\s+sorry\s*$` | **6** | **2** | 关闭 D 类 4 件 |
| 裸 `grep sorry` | **8** | **4** | 2 条语句 + 2 条既有顶层注释（79、94 行；本波未新增含 `sorry` 的注释） |

剩余 2 条（`logs/sorry_warnings_after.txt` 与整文件编译 warning 逐行对应）：

- `SCS_GENERIC_SYM_0_p16`（声明行 1418，`sorry` 行 1421）
- `CQAOQLR_p16`（声明行 1601，`sorry` 行 1602）

## 4. 验证

- `logs/baseline_compile.log`：工作副本基线 RC=0，6 条 `declaration uses 'sorry'`。
- `logs/full_compile.log`：修改后 RC=0，**2** 条 `declaration uses 'sorry'`（= 剩余声明数），0 error；3 条既有无害 warning（2 条 `push_neg` deprecation + 1 条 `sub_dotProduct` unused simp arg，均非本波引入）。
- `logs/statement_cmp.log`：4/4 陈述 `SAME`（脚本 `/tmp/la16-cont-w1/check_stmts.py`，只比较到 `:=` 之前的类型，归一化空白）。
- `logs/axioms_*.log`：4 件公开定理 + 11 个 kit 私有声明全部标准三。
- `logs/patch_check.txt`：`git apply --check` 在 HEAD `1cc67114` 通过；应用到 `b6063c90` 原始文件后 `APPLY_IDENTICAL`。
- `logs/head_check.txt`：`b6063c90..1cc67114` 的 LA16 无 diff；主仓 tracked 零改动。

## 5. 一段话结论

LA16 的 D 类连续性 4 件（`real_continuous_dih_y_wrt4/5/6_p16` + `real_continuous_taum_p16`）全部真证关闭，走 Route B clean：在 LA16 内本地造了 167 行的 `atn2` 连续性 kit（核心 36 行：`atn2` 在 `x > 0` 上等于 `arctan (y/x)`，再用 `ContinuousAt.congr` 复合），逐槽证明 `dihXf` / `dihY` 连续性，最后用上一波已闭的 `taum_dih_y_p16` 把 `taum` 展开成三项 `rho * dihY` 并做 `deltaY` 旋转 + `upsX` 交换收口。4 件与全部 15 个新私有声明的 `#print axioms` 均为标准三，未消费 LA22 任何仍-sorry 的 `derived_form_dih_x_wrt_x*`，未新增 import，陈述逐字未改；LA16 own-sorry 6→2（裸 grep 8→4），剩余恰好是 E `SCS_GENERIC_SYM_0` 与 F `CQAOQLR`。

## 6. E/F 下一波建议

1. **E `SCS_GENERIC_SYM_0_p16`**（1421，剩余 1 条，预估 150–250 行）：核心是对立索引对 `{w i, w(i+1)} = -{v j, v(j+1)}`、`affGe`/`affLt` 在 `{0}` 基上的取负引理、以及 `-(A) ∩ -(B) = -(A ∩ B)`。先做索引/aff 侦察再开写；不依赖本波。
2. **F `CQAOQLR_p16`**（1602）：仍被 `TFITSKC_p27` / `TFITSKC_concl` 的 still-sorry 堵死；在 TFITSKC 波落地 + E 关闭前不要派。落地后是约 150–250 行总装（含 TFITSKC 的 taint 风险），派工时必须先 `#print axioms TFITSKC*` 确认标准三。
3. **D 类下游**：`real_continuous_taum_p16` 现在可被 BKOSSGE 总装消费；`taum_dih_y_p16` + 本波 4 件均标准三，可安全进入 `BKOSSGE_p16` 的依赖面。

## 7. 日志清单（`~/c17_backup/lane_snapshots/la16-cont-w1/logs/`）

- `baseline_compile.log`、`full_compile.log`
- `axioms_w16_all.log`
- 逐件：`axioms_real_continuous_dih_y_wrt{4,5,6}_p16.log`、`axioms_real_continuous_taum_p16.log`、`axioms_{atn2_eq_arctan_div,continuousAt_atn2_comp,continuousAt_dihXf_wrt4,continuousAt_dihXf_wrt5,continuousAt_dihXf_wrt6,continuousAt_dihY_wrt4,continuousAt_dihY_wrt5,continuousAt_dihY_wrt6,deltaY_rot231564,deltaY_rot312645,upsX_swap12}_p16.log`
- `statement_cmp.log`、`per_item_lines.log`、`own_sorry_{before,after}_{regex,bare}.txt`、`sorry_warnings_after.txt`
- `patch_check.txt`、`head_check.txt`
- `Probe_atn2_kit.lean`（kit 探针源码，与最终块同构）
