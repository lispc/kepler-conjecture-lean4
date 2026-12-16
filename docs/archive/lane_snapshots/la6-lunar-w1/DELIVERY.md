# DELIVERY — lane `la6-lunar-w1` — LA6 最后两条全闭（own-sorry 2 → 0）

日期：2026-11-05　基线：HEAD `ad7e9dba`
施工副本：`/tmp/la6-lunar-w1/Work.lean`（= `LocalAuto6.lean` 基线拷贝 + 本波证明）
产物：本目录 `patch.diff`（+373 / −48，单文件 `lean/Kepler/Text/LocalAuto6.lean`）、
`RECON.md`、`logs/`。

## 0. 一句话结论

**LA6（`lean/Kepler/Text/LocalAuto6.lean`）own-sorry 归零。**
`LUNAR_DEFORM_INJ`（HOL `local_lemmas1.hl:679`）与尾部总装
`ALL_TO_THE_NONPARALLEL_PART`（HOL `:6378`）均真证；
2/2 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`；
整文件 standalone `lake env lean` **RC=0 / 0 error / 0 条 `declaration uses 'sorry'`**；
陈述逐字节未改；零新增 import；无 `axiom`/`admit`/`native_decide`/新 `sorry`。

## 1. 逐件状态

| 件（HOL `local_lemmas1.hl`） | 状态 | Work.lean 行 | 证明行数 | axioms |
|---|---|---|---|---|
| `LUNAR_DEFORM_INJ`（:679） | **CLOSED** | 1065 | 104（+ 4 个私助手 96 行） | 标准三 |
| `ALL_TO_THE_NONPARALLEL_PART`（:6378） | **CLOSED** | 7018 | 124（+ `w6l_tow5` 17 行） | 标准三 |
| `LUNAR_DEFORM_PRESERVE_NORM`（:43，被上件消费） | 前移 | 931（原 6560） | 35（块字节相同） | 标准三 |

- `logs/axioms.log`：4 行（两件 + `LUNAR_DEFORM_PRESERVE_NORM` + `LUNAR_DEFORM_ORIGIN`
  回归）全部 `[propext, Classical.choice, Quot.sound]`；`grep sorryAx = 0`。
- `logs/workcheck.log`：RC=0 / 0 error / 0 条 `declaration uses 'sorry'` / 7141 行。
- `logs/own_sorry_count.log`：base 2 处（`933` `LUNAR_DEFORM_INJ`、
  `6814` `ALL_TO_THE_NONPARALLEL_PART`），work 0 处。

## 2. 证明路线

### `LUNAR_DEFORM_INJ`（104 行 + 96 行助手）

与 HOL 同构，3 处更短替代：

1. `x = 0` 分支：`LUNAR_DEFORM_PRESERVE_NORM` 两边保范 ⇒ `y = 0`。
2. 展开 `lunarDeform`（`rw [lunarDeform]`），用私助手 `w6l_lc_eq_of_eq`
   （由 `on3_linearIndependent` + `Fintype.linearIndependent_iff` 得正交标架系数唯一性）
   得三条坐标等式，替代 HOL 的 `ORTHONORMAL_IMP_INDEPENDENT_EXPLICIT`。
3. 第三坐标 + 保范 ⇒ `cos (arcV 0 e3 x) = cos (arcV 0 e3 y)` ⇒
   `arcV 0 e3 x = arcV 0 e3 y`（`COS_ARCV_EQ_ARCV`）。
4. `sin (arcV 0 e3 x) = 0` 分支：`SIN_ARCV_EQ_0_EQ_LAP` +
   `w1_arcv_zero_or_pi_collinear` 得 `x = a • e3`；**不走 HOL 的符号比较**，
   改用 `w6l_deform_smul_e3`（`lunarDeform` 固定 `e3` 轴上的点）：
   `x = deform x = deform y = y`。
   核心桥 `w6l_norm_mul_cos : ‖x‖ cos (arcV 0 v x) = v ⬝ᵥ x`（`v` 单位、`x ≠ 0`）。
5. `sin ≠ 0` 分支：两条坐标等式 + 保范 + `sin` 可消 ⇒
   `cos θx = cos θy`、`sin θx = sin θy`（`θ = (1-t)*azim 0 e3 e1 ·`）；
   用私助手 `w6l_ang_eq_of_sin_cos` 在 `[0,2π)`（`AZIM_RANGE` + `0 < 1-t ≤ 1`）
   上得 `θx = θy`，再 `0 < 1-t` 消去得 `azim` 相等；
   最后 `AZIM_AND_ARCV_EQ_IMP_PARA`（`ORTHONORMAL_NOT_COLLINEAR` 供非共线假设）
   得 `x = s • y`（`s ≥ 0`），保范得 `s = 1`，即 `x = y`。

### `ALL_TO_THE_NONPARALLEL_PART`（124 行 + 17 行助手）

5 个子目标各自证成 `∃ e > 0, ∀ t, -e < t ∧ t < e → P t`，再用私助手 `w6l_tow5`
（`TOW_REAL_EXISTS_COMBINED` 的 5 元版）合并：

1. **subset**：`⋃₀ ((f_t '' ·) '' E) = f_t '' ⋃₀ E ⊆ f_t '' V`，用 `hfan.1`。
2. **Graph**：`CONTINUOUS_ATREAL_INJ_PRESERVED`（`V` 有限；`ff v 0 = v` 与 `fan2`
   给 `0` 处互异；`deformation` 给 `0` 处连续）给统一 `d`；
   每条边 `x` 用 `ncard = 2`（`Set.ncard_eq_two`）写成 `{p,q}`，
   像为 `{f p, f q}` 且 `f p ≠ f q`（单射），故 `ncard = 2`，
   再经 `Set.ncard_eq_toFinset_card` 回到 `Graph` 的 `toFinset.card = 2` 口径。
3. **fan1**：`hVfin.image` + `V ≠ ∅ ⇒ f_t '' V ≠ ∅`。
4. **fan2**：`CONTINUOUS_ATREAL_DISTINCT_FINITE`（`ff v 0 = v`、`0 ∉ V`）。
5. **fan6**：`E.Finite` 由 `⋃₀ E ⊆ V` 有限 + `E ⊆ 𝒫(⋃₀ E)` 得；
   每条边 `{p,q}` 的 `¬Collinear3 0 p q` 喂给 `CONTINUOUS_PRESERVE_COLLINEAR`，
   得逐边 ε；`EACH_ELM_PRESERVED_IMP_ALLL` 合并成整个 `fan6`。

## 3. LA6 own-sorry before / after（两个口径）

| 口径 | before（`ad7e9dba`） | after（本波 Work） |
|---|---|---|
| **文本口径**：`grep -nE '^\s+sorry\s*$'` | **2**（`933`、`6814`） | **0** |
| **公理口径**：`#print axioms` / 编译 warning | 2 条 `declaration uses 'sorry'`；两声明含 `sorryAx` | 0 条 warning；两声明均标准三、无 `sorryAx` |

- `logs/own_sorry_count.log`：文本口径。
- `logs/workcheck.log`：0 条 `declaration uses 'sorry'`。
- `logs/axioms.log`：公理口径（4 条 `#print axioms`）。

## 4. 陈述 / 删除面核对

- `logs/statement_cmp.log`：`LUNAR_DEFORM_INJ`、`ALL_TO_THE_NONPARALLEL_PART`、
  `LUNAR_DEFORM_PRESERVE_NORM` 三条**类型逐字节 IDENTICAL**（`:= by` 已剥离）。
- `logs/preserve_norm_move_cmp.log`：`LUNAR_DEFORM_PRESERVE_NORM` 整块
  **逐字节 IDENTICAL**（仅前移位置：6560 → 929；这是本波唯一结构改动）。
- `patch.diff` 删除面 48 行，构成：
  - 2 条 `sorry`（两件，已真证）；
  - 2 条待证件声明的 `:=` 行（新侧为 `:= by`）；
  - 2 条 docstring 的 “— giant.” 尾注；
  - 头部 3 行文档（“stated verbatim with `sorry`” 的旧状态描述）；
  - `LUNAR_DEFORM_PRESERVE_NORM` 整块 38 行（**前移**，新侧逐字节重现，净值 0）。
- `grep '^+' patch.diff | grep '^+import'` = 0；新增 `sorry/axiom/admit/native_decide` = 0。
- 未改任何其它模块。

## 5. patch 验证

- `git apply --check` 于主仓 HEAD `ad7e9dba`：**PASS**（`logs/git_apply_check.log`）。
- 隔离目录 base + `patch -p1` 后与 `Work.lean` `cmp`：**IDENTICAL**
  （`logs/patch_apply.log`）。
- `git apply --stat`：1 file changed, **+373 / −48**。

## 6. 主仓状态

- 本车道施工全在 `/tmp/la6-lunar-w1/`；未写主仓 tracked 文件
  （`git status --porcelain` 干净）。
- `patch.diff` 只含 `lean/Kepler/Text/LocalAuto6.lean`。

## 7. 剩余阻塞 / LA6 归零交班

- **LA6 剩余阻塞：无。** `LocalAuto6.lean` own-sorry = 0（文本与公理两个口径）。
- 交班说明（若编排者宣布 LA6 归零）：
  1. 落库：`git apply` 本目录 `patch.diff`，建议单笔 commit，
     message 建议 `LA6 归零 (2->0): LUNAR_DEFORM_INJ + ALL_TO_THE_NONPARALLEL_PART 尾部总装`。
  2. 注意 `LUNAR_DEFORM_PRESERVE_NORM` 的**前移**（6560 → 929）是本波唯一结构改动；
     块内容逐字节未变，`LocalConcl.lean` 按名字引用不受影响
     （其注释里的旧行号 `LA6:1745` 已 stale，非本波引入）。
  3. 闸：编排者按惯例 `cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto6.lean <THM>`
     （本车道未跑闸）。
  4. 下游影响：`LocalConcl.lean` 已引用两件名字（`ALL_TO_THE_NONPARALLEL_PART`
     与 `LUNAR_DEFORM_INJ`），签名未变，无需改下游。
  5. 头部 docstring 的旧状态句（“stated verbatim with `sorry`”）已同步改成
     “proved; this file has no unfinished declarations.”。
