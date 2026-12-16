# la14-xivphks-w14 交付

## 一句话结论

LA16 两件 `XIVPHKS_p16`（HOL `XIVPHKS`，Lemma 7.143）与 `XIVPHKS_SHIFT_p16`（HOL `XIVPHKS_SHIFT`）**本体已闭**：陈述逐字未动，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`，LA16 own-sorry 13 → 11；`XIV_DEFORMATION_p14` 的侦察见 §4（w13 清单两项已过时：`NONCOLLINEAR_OPEN` / AZIM 连续性均在树上可用；真正缺口只剩 DIHV 复合连续性一小件 + 一个 LA16↔LA14 的 import 结构决策）。

## 闭件表

| 件名 | 文件 | HOL 锚 | `#print axioms` |
|---|---|---|---|
| `XIVPHKS_p16` | `lean/Kepler/Text/LocalAuto16.lean` | `Xivphks.XIVPHKS`，`local/XIVPHKS.hl:29`（Lemma 7.143） | `[propext, choice, Quot.sound]` |
| `XIVPHKS_SHIFT_p16` | `lean/Kepler/Text/LocalAuto16.lean` | `Xivphks.XIVPHKS_SHIFT`，`local/XIVPHKS.hl:278` | `[propext, choice, Quot.sound]` |

两件均未新增/搬移 sorry；未消费任何仍 sorry 的件（依赖面：`FSQKWKK_p16`（w13 闭）、`AZIM_DIHV_SAME_STRONG`（LA7:588）、`AZIM_SPEC_DEGENERATE`（LA5:6216）、`azim_self`/`azim_nonneg`/`azim_lt_two_pi`（Geom/Azim）、`sum3/4/5_azim_fan`（TopologyFan）、`DIHV_SYM`/`DIHV_SYM_2`、`collinear3_of_eq`，全部 axioms 标准三）。

## §1 归纳本体结构（两件同构，共 +484/−8 行）

Lean 证明按 HOL `INDUCT_TAC` 结构逐段移植，约 237（XIV）+ 235（SHIFT）行：

1. **消去冻结的重写假设**：`subst W` / `subst a` / `subst d`（`hW`/`ha`/`hd` 均为 `fun ... = var` 形，替换后 `a`/`d`/`W` 定义性展开），`dsimp only at h1..h5` 归一 lambda-redex；`let F := fun i => wedgeGe 0 (w i) (w (i+1)) (w (i-1))`。
2. **索引与非共线 kit**：`hrn : r + 1 = n`；`hnc : p,q ≤ r+1 → p≠q → ¬Collinear3 0 (w p) (w q)`（由 `hpair` + `omega`）；`hne0 : p ≤ r → w p ≠ 0`（若 `w p = 0` 则 `Collinear3 0 (w p) (w (p+1))` 用 `collinear3_of_eq` 反证）。SHIFT 侧改为 `hnc` 取 `hpair2`（1..r+2），两界均显式 `omega`。
3. **主归纳** `main : ∀ k j, j+k≤r → w j ∈ F (j+k) ∧ (1≤j → w (j+k) ∈ F j)`（SHIFT 为 `1≤j → j+k≤r+1 → 两项均带 1≤j`）：
   - `k=0`：`AZIM_SPEC_DEGENERATE` 第二分量 + `azim_nonneg`；
   - `k=0→1`（`ASM_CASES k=0`）：`wedgeGe` 直接展开，一侧 `le_refl`（`simp` 归 `(j+1)-1 = j`），另一侧 `azim_self`；SHIFT 同（`FST_LST_IN_WEDGE_GE` 的两项在这种展开下就是 `azim_nonneg`/`le_refl`，故未另搬该件）；
   - 主步 `k≥1`：
     - **方向二（后点进前楔，HOL 的后半 DAT）**：`ih j` 的 `w j ∈ F(j+k)` 给出 `a(j+k,j+k+1,j) ≤ a(j+k,j+k+1,j+k-1)`；`h2` 给后者 ≤ π；`FSQKWKK_p16` 两次（HOL 的 `MESON_TAC[FSQKWKK]`）得 `a(j,j+k,j+k+1) ≤ π`；`AZIM_DIHV_SAME_STRONG` 转 `d` 后 `h3` 给 `< e`；`a(j,j+1,j-1) ≤ π`（`h2`）与 `w(j+k) ∈ F j` 给 `a(j,j+1,j+k) ≤ π`；`k=1` 支 `azim_self`，`k≥2` 支 `AZIM_DIHV_SAME_STRONG` + `h4`；`sum3_azim_fan`（`hlt` 由两个 `< e` 与 `2e < 2π`）把 `a(j,j+1,j+k+1)` 拆和，再与 `2e < a(j,j+1,j-1)`（`h1`）夹出目标不等式；
     - **方向一（前点进后楔）**：`ih (j+1)`（算术换 `(j+1)+k = j+k+1` 用 `omega` 后 `rw`）给出 `w(j+1) ∈ F(j+k+1)` 与 `w(j+k+1) ∈ F(j+1)`；`sum4_azim_fan` 两次（HOL 的 `sum4`）分别拆 `a(j+1,j+2,j)` 与 `a(j+k+1,j+k+2,j+k)`；`h2` 与 `FSQKWKK_p16` 得 `a(j+k+1,j,j+1) ≤ π`，`AZIM_DIHV_SAME_STRONG` + `h3`（p=j+k+1,q=j）给 `< e`；`a(j+k+1,j+1,j+k)` 的 `< e` 走 `k=1` 的 `azim_self` 或 `AZIM_DIHV_SAME_STRONG`+`h5`（p=j+k,q=j+1）+`DIHV_SYM_2`；`sum3_azim_fan` 拆 `a(j+k+1,j,j+k)`，`h1` 给 `2e < a(j+k+1,j+k+2,j+k)`，`sum5_azim_fan` 收口，再用 `azim_nonneg` 得目标。
4. **收尾**：两个 `∀ k j` 合取由 `main` 的两个投影直接给出。

## §2 kit 删除面核对

- `kit.diff`（对 `lean/Kepler/Text/LocalAuto16.lean`）：**+484 / −8**。
  - 删除面精确为：`XIVPHKS_p16` 的过时 NEEDS docstring 4 行 + 其 `sorry` 1 行；`XIVPHKS_SHIFT_p16` 的过时 NEEDS docstring 2 行 + 其 `sorry` 1 行。**无其他删除、无陈述改动**。
  - 新增：两件归纳本体 + 2 段替换后的 docstring（行数不变）+ 文末 `w14 axiom audit` 5 行。
- 陈述冻结：`sed` 抽取两件签名的逐字 diff 为空（见 `logs/final.log` 前的检查输出，Evidence §3）。
- own-sorry 集合：基线 13 件 = `{XIVPHKS_p16, XIVPHKS_SHIFT_p16} ∪ 其余 11`；交付后恰为其余 11，**无新增、无搬移**（脚本比对，Evidence §4）。
- `patch --dry-run -p0` 对开工工作树与本波收工 HEAD `f507e34e` 的工作树均通过（LA16 自 c4316a88 起未变，收工复核与 w13 快照逐字相同）。

## §2.5 未闭剩余清单

- **本车道目标：无**（`XIVPHKS_p16` / `XIVPHKS_SHIFT_p16` 全绿，`#print axioms` 标准三）。
- LA16 其余 own-sorry 11 件（非本车道范围，均保留原 `sorry` 与 NEEDS）：
  `ear_acute_p16`、`quad_nonexist_849_p16`、`quad_diag_362_p16`、`taum_dih_y_p16`、
  `real_continuous_dih_y_wrt4/5/6_p16`、`real_continuous_taum_p16`、
  `SCS_GENERIC_SYM_0_p16`、`K_SUC_2_MOD_F_SUB_ID_p16`、`CQAOQLR_p16`
  （多数卡 nonlinear registry / `taum` 真定义 / Xwitccn 对称 kit，见各条 NEEDS）。
- `XIV_DEFORMATION_p14` 的剩余见 §4：唯一证明缺口是 DIHV 复合连续性（~30 行），
  外加 T1 的 LA16↔LA14 import 结构决策；其余 w13 所列先决经核实已在树上可用。

## §3 预算自报

约 55 次工具调用、约 50 分钟（含 2 次全文件编译重跑与 1 次 PROBE），远低于 ~120 调用 / 3h 预算。2-strike 记录：首版测试文件 3 处编译修正（`rw` 自动闭合导致的 "No goals"×2、`subst d` 后 lambda-redex 需 `dsimp only at h1..h5`）；SHIFT 首版仅一处 `hnc` 实参个数（4→5）修正。未做 `lake build` / auto_gate / 官方仪器。

## §4 `XIV_DEFORMATION_p14` 侦察（只给工单，未动 LA14）

LA14:4320 `XIV_DEFORMATION_p14` 仍为 `sorry`（LA14 own-sorry 6 未动）。w13 列的两项先决**需要更新**：

1. **`XIVPHKS_SHIFT_p16`：已闭，但 LA14 不能直接 `import Kepler.Text.LocalAuto16`。**
   实测 import 闭包：`LocalAuto16 → LocalAuto27 → LocalAuto14`（LA27:118），故 LA14 → LA16 成环。三条路线：
   - **推荐**：把 XIVPHKS 段（sine kit + `FSQKWKK_p16` + 两归纳）抽到新共享模块（如 `Kepler/Text/XIVPHKSKit.lean`，只 import `LocalAuto5` + `LocalAuto7` + `TopologyFan` + Geom/Mathlib），LA14 与 LA16 都 import 它；LA16 原处删体留别名或改 import。陈述可逐字保留（本波证明的依赖面已核实仅此三文件）。
   - 若禁止新文件：LA14 内私有一份副本（~235 行重复，违背去重约定，不建议）。
   - 注意 LA14 闭包已含 `TopologyFan`（经 LA5），**不含 `LocalAuto7`**（`AZIM_DIHV_SAME_STRONG` 所在），共享模块必须带 LA7。

2. **`NONCOLLINEAR_OPEN`：不是缺口。** HOL 的 `NONCOLLINEAR_OPEN = Local_lemmas1.CONTINUOUS_PRESERVE_COLLINEAR`；Lean 公开件 `Kepler.Text.CONTINUOUS_PRESERVE_COLLINEAR`（LA6:3656）陈述逐字匹配、axioms 标准三，LA14 已 import `LocalAuto6`，可直接消费（HOL ZLZTHIC:2287 用法：`v0 := 0`，`f := f (w i)`，`g := f (w j)`，`r := 0`）。

3. **`REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE`：不是缺口（w13 遗漏了 HOL 也用到它，ZLZTHIC:2419）。** LA14 自身私有件 `w5cA3_continuousAt_azim`（LA14:2969，已证）即所需，额外前提 `azim ≠ 0` 由 `h6 : 0 < azim …` 提供。

4. **`REAL_CONTINUOUS_ATREAL_DIHV_COMPOSE`（Xbjrphc；ZLZTHIC:2331）：唯一真缺口，约 20–40 行。** LA14 无 dihV 复合连续性；最省路线是把 LA9 的私有 `fw5_continuousAt_dihV`（LA9:634，arccos 闭式 + 分母非零，已验证同一证明形态）在 LA9 内公开化（LA14 import LA9），或在 LA14 内私有一份同构证明（LA24 `w1continuousAt_dihV_map`/SgtrnafKernel 是同一私有件的双胞胎）。

5. **其余簿记已备**：`SKOLEM_EPSILON_p14`（LA14:4283，axioms 标准三）、私有 `w8_skolem_min`（LA14:3630）覆盖 HOL 的有限 skolem；最终 `d'3 = min {d, d', d2, dc}` 只需一个 4 元 `min_pos`/`le_min` 小件（~10 行）。`Deformation`（LA1:129）已给 `ContinuousAt (f v) r` 与 `f v 0 = v`，正是两条复合连续性所需的连续输入。

**工单**（按序）：
- T1 [结构决策]：XIVPHKS 共享模块抽取（推荐）/ LA14 本地副本；两件陈述逐字冻结。
- T2 [~30 行]：`dihV` 复合连续性公开化（LA9）或 LA14 私有版。
- T3 [~10 行]：4 元 epsilon 取 min。
- T4 [~150–250 行]：装配 `XIV_DEFORMATION_p14`：`dc`（T-NONCOLLINEAR + SKOLEM）→ dih 一致性 epsilon（T2 + SKOLEM）→ azim 下界 `c`（`h6` + `w5cA3_continuousAt_azim` + c/2）→ azim≤π（`h5` 逐点 skolem）→ min `d3` → 以 `W := fun i => wedgeGe 0 (f (w i) t) (f (w (i+1)) t) (f (w (i-1)) t)`、`k=r, j=1` 实例化 SHIFT（HOL ZLZTHIC:2509-2518，结论即两个 wedge 成员关系）。
- 预估 T2–T4 ≈ 200–300 行；无新数学先决。

## §5 风险

- **Kit base**：以开工 HEAD `43820313` 的工作树为基（与 w13 快照逐字相同）；收工 HEAD `f507e34e`（他 lane 落库推进），LA16 自 c4316a88 后未动，`patch --dry-run -p0` 复核对当前树通过；若 LA16 被并行走廊重写，需按新 base 重做 apply-check。
- **证明路线与 HOL 的差异**：`FSQKWKK_p16` 的 `MESON_TAC` 两步环置换在 Lean 中展开为显式两次 `FSQKWKK_p16` 调用；`AZIM_REFL` 用 `azim_self`；`Localization.wedge_ge` 用 `wedgeGe` + `subst`；`FST_LST_IN_WEDGE_GE`（LA6 的 `_p2` 版）在 SHIFT 的 k=0 支不需要另搬（`wedgeGe` 展开即得）。数学内容与 HOL 归纳逐步对应。
- **LA16 依赖面**：未新增 import（本波只动证明体），无环风险。
- **覆盖注释**：LA16 文末 "Coverage note" 里把 `FSQKWKK/XIVPHKS/XIVPHKS_SHIFT` 仍列为 sorried，该注释在 w13 后已过时且本波未改（删除面最小化）；若下游按注释审核，请以 own-sorry 实际计数（11）为准。
- **XIV_DEFORMATION 的环**：T1 是本车道之外的结构决策；若直接给 LA14 加 `import Kepler.Text.LocalAuto16` 会立即成环（LA27:118），务必先在共享模块落位。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-xivphks-w14/Work.lean`（施工全文）
- `~/c17_backup/lane_snapshots/la14-xivphks-w14/kit.diff`（+484 / −8）
- `~/c17_backup/lane_snapshots/la14-xivphks-w14/Evidence.md`
- `~/c17_backup/lane_snapshots/la14-xivphks-w14/logs/`（`baseline.log`、`c1/c2/c3.log`、`final.log`、`TestXIV.lean`、`TestShift.lean`、`Probe*.lean`、`Check.lean`）
