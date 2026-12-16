# DELIVERY — 只读侦察车道 `la16-36-scout-w1`

- 基线：`48144ea3`（`git status` 干净；主仓零改动）。复核时 HEAD 已前进到 `46d915dc`，但 `git diff 48144ea3..HEAD -- LocalAuto16.lean LocalAuto36.lean` 为空，行号仍以 `48144ea3` 为准；`logs/head.txt` 有两处记录。
- 产物：`inventory.tsv`（22 行 × 14 列）、`workorder.md`（逐件配方）、`DELIVERY.md`（本文件）、`logs/`
- 行号口径：基线 `48144ea3` 的 `grep -n`；LA16 = `lean/Kepler/Text/LocalAuto16.lean`，LA36 = `lean/Kepler/Text/LocalAuto36.lean`

## 一段话结论

22 条 own-sorry 中，**9 条（LA36 的 8 个 `XWITCCN_CASE_*` + `XWITCCN_TYPE`）已经被上游 `XwitccnKernel` 的通用定理完全覆盖**，其 `CASE_4` 的完整 route 与 aPro entry-7 的 isScs 桥已用 `/tmp` probe 实测可编译，`CASE_5/6/CASE_3` 等是同一模式的直接实例（未逐一 probe），全部可在一行到三十行内关闭且零新 taint；**2 条（`taum_dih_y`、`ear_acute`）在 LA38/LA33 已有陈述逐字相同、axiom 标准三的真证孪生**，搬 proof body 即可；**3 条是本地小装配**（`K_SUC_2_MOD_F_SUB_ID`、`quad_nonexist_849`、`quad_diag_362`），其中两个 quad 件唯一前置是把已证的 `DELTA_Y_POS_4POINTS` 弄进 LA16 的 import 面；**4 条连续性件**有快慢两路（吃 LA22 三个 still-sorry derived-form 的 taint 路线，或本地造 ~90–130 行 atn2 连续性 kit 的 clean 路线）；**`SCS_GENERIC_SYM_0` 是可做的 150–250 行本地对称件**；**`CQAOQLR` 被 TFITSKC 的 still-sorry 堵死**；**`CARD_SLICE_EQ` / `HDPLYGY_CASE_3` 是死叶 GIANT**（kernel 化后无消费者，LocalConcl:8058 亦归 2-1 GIANT）。LA36 的 11 件本来就被主锥排除（LocalConcl:8054），闭它们是卫生收益；LA16 的 taum/ear_acute/quad 才是真正可兑现的内容。

## 分类计数（22 条）

| 类别 | 件数 | 件名 |
|---|---|---|
| A. kernel 搬运（LA36） | 9 | `XWITCCN_CASE_3/4/5/6`、`CASE_5_sqrt8`、`CASE_5_pro_cs`、`CASE_4_3`、`CASE_4_sqrt8`、`XWITCCN_TYPE` |
| B. 已证孪生搬 body | 2 | `taum_dih_y_p16`（LA38）、`ear_acute_p16`（LA33） |
| C. 本地小装配 | 3 | `K_SUC_2_MOD_F_SUB_ID_p16`、`quad_nonexist_849_p16`、`quad_diag_362_p16` |
| D. 连续性套件 | 4 | `real_continuous_dih_y_wrt4/5/6_p16`、`real_continuous_taum_p16` |
| E. 对称/几何需侦察 | 1 | `SCS_GENERIC_SYM_0_p16` |
| F. 被上游 sorry 堵死 | 1 | `CQAOQLR_p16`（TFITSKC） |
| G. 死叶 GIANT | 2 | `CARD_SLICE_EQ`、`HDPLYGY_CASE_3` |

按文件：LA16 = B 2（taum、ear_acute）＋ C 3（K_SUC、quad_nonexist、quad_diag）＋ D 4 ＋ E 1 ＋ F 1 ＝ 11；LA36 = A 9 ＋ G 2（CARD_SLICE_EQ、HDPLYGY_CASE_3）＝ 11。具体以 `inventory.tsv` 为准。

## 推荐 w1 的 2–4 件

**w1 = `XWITCCN_TYPE` + `XWITCCN_CASE_4` + `XWITCCN_CASE_5` + `XWITCCN_CASE_6`**（4 件，LA36）。

理由：
- 全部是 “apply kernel 通用定理 + `s_init_scs_xw6` membership + `subst hs; rfl`” 的近一行证明；CASE_4 route 已 probe 编译通过。
- 不依赖任何 still-sorry；kernel 三件 `#print axioms` 实测 `[propext, Classical.choice, Quot.sound]`。
- 一次可把 LA36 own-sorry 11 → 7，且给 w2 的 aPro 件留下已验模板。

若编排者更看重 LA16 真缺口，则 w1 备选为 **`taum_dih_y_p16` + `K_SUC_2_MOD_F_SUB_ID_p16` + `ear_acute_p16` + `quad_nonexist_849_p16`**（4 件；quad 件需先决定 `DELTA_Y_POS_4POINTS` 的进面方式）。

## 波次

- **w1（LA36，4 件）**：`XWITCCN_TYPE`、`CASE_4`、`CASE_5`、`CASE_6`。
- **w2（LA36，5 声明 / 4 包）**：`CASE_3`、`CASE_5_sqrt8`、`CASE_4_3`、`{CASE_5_pro_cs + CASE_4_sqrt8}`（aPro 桥用 `change` + `init7/8a/b_xw6`）。
- **w3（LA16，4 件）**：`taum_dih_y_p16`、`K_SUC_2_MOD_F_SUB_ID_p16`、`ear_acute_p16`、`quad_nonexist_849_p16`。
- **w4（依赖序）**：`quad_diag_362_p16`、`wrt4/5/6`（先做 atn2 kit vs LA22 taint 决策）、`real_continuous_taum_p16`、`SCS_GENERIC_SYM_0_p16`。
- **延后**：`CQAOQLR_p16`（TFITSKC）、`CARD_SLICE_EQ` / `HDPLYGY_CASE_3`（GIANT/死叶，先真值核验）。

## 关键风险

1. **LA22 taint**：三个 `derived_form_dih_x_wrt_x4/5/6_p22` 仍 `sorry`。Route A 可快速消 own-sorry，但 `#print axioms` 会带 `sorryAx`；要 clean 必须走 Route B 的 atn2 kit。侦察已确认 Mathlib **没有** `Real.atan2` / `Real.continuousAt_atan2`，kit 需自建（~90–130 行）。
2. **`DELTA_Y_POS_4POINTS` 不在 LA16 面内**：LA38 已证且标准三；推荐搬 ~120–150 行 helper（或 import LA38，acyclic 但会把 LA38 的 36 个 sorry 拉进依赖图）。两个 quad 件都依赖它。
3. **`simp [aPro]` 陷阱**：实测 no progress；必须用 `change` 展开成字面 lambda 再 `rw [init7a_xw6]`。w2 的 entry-8 件按 entry-7 probe 对称操作。
4. **死叶 GIANT 无消费者**：`CARD_SLICE_EQ`/`HDPLYGY_CASE_3` 在 kernel 化后不影响 `XWITCCN`；不要派浅件波。`CARD_SLICE_EQ` 还有 `Nat.card` 无限集截断的陈述风险。
5. **`CQAOQLR` 硬阻**：`TFITSKC_p27`/`TFITSKC_concl` 均 sorry，没有已证孪生；在 TFITSKC 波落地前无法真正洁净关闭。
6. **LA36 11 件在主锥被排除**（LocalConcl:8054）：闭它们是卫生/去重，不是 capstone 必需；优先级应按 “LA16 真缺口 > LA36 廉价清扫” 排序。

## 侦察证据（可复核）

- `/tmp/la36_probe2.lean`：CASE_4 的 kernel route 编译通过；`s_init_scs_xw6` + `simp [sInitListV39]` 的 membership 路径验证。
- `/tmp/la36_probe4.lean`：aPro entry-7 的 `change` + `init7a_xw6/init7b_xw6` + `SCS_5I3_IS_SCS_xw6` 全通过。
- `/tmp/axiom_probe.lean`：`ear_acute_p33`、`DELTA_Y_POS_4POINTS`、`XWITCCN_CASE_3/4_IS_SCS_xw6`、`XWITCCN_xw6`、`s_init_scs_xw6` 全部 `[propext, Classical.choice, Quot.sound]`。
- Python：`K_SUC_2_MOD_F_SUB_ID` 在 `k=2..39, i<200` 无假例。
- 三个 probe 文件已复制到 `logs/`。

## 产物路径

- `~/c17_backup/lane_snapshots/la16-36-scout-w1/inventory.tsv`
- `~/c17_backup/lane_snapshots/la16-36-scout-w1/workorder.md`
- `~/c17_backup/lane_snapshots/la16-36-scout-w1/DELIVERY.md`
- `~/c17_backup/lane_snapshots/la16-36-scout-w1/logs/`
