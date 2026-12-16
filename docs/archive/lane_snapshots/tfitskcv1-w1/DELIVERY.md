# DELIVERY — lane `tfitskcv1-w1`（第二轮：真证交付）

- 日期: 2026-11-12
- 车道: `tfitskcv1-w1`（工作区 `/tmp/tfitskcv1-w1/`；主仓 tracked 零改动）
- 交付 HEAD: `ffc74162`（patch = 相对此 HEAD 的单文件 `lean/Kepler/Text/LocalAuto27.lean` diff，a/ b/ 同路径）
- 目标: `TFITSKCv1_p27`（基线 `LocalAuto27.lean:330` 的 `sorry`；HOL `reference/flyspeck/text_formalization/local/TFITSKC.hl:127` concl / `:144-631` proof；`TFITSKC_p27` 的门，JCYFMRP_V2/V3 的 activity boundary）
- 背景: 本车道**第一轮**在旧基线 `daf98dd8` 判 **BLOCKED**（CUXVZOZ_p21/CJBDXXN_p21 挂 `general_482` 的 sorryAx + LA28 kit 不可 import），判词已被编排者消费、两处阻塞均解除（dagcut `04ab3cac` 解环 + JCYFMRP 基线 `55512ac9` +import LA21/LA28 等；`general_482_deformation_p21` 真证 `0a1ff76d`）。本轮为同一车道第二轮。

## 0. 结论（一句话）

**`TFITSKCv1_p27` 真证完成**：HOL TFITSKC.hl:144-631 全部分支在 Lean 关闭；**axioms = [propext, Classical.choice, Quot.sound]**（WIP 探针直出，logs/probe_tfitskcv1.log）；声明 + docstring **逐字节未动**（仅整体挪位到 JCYFMRP kit 之后以消费 `jcyfmrp_flat_residues_coplanar`）；零新 sorry / axiom / native_decide；落库后锥内 69→68。

| 验收点 | 结果 |
|---|---|
| WIP 整文件岛编 | RC=0 / **0 error** / 7.76 s（logs/compile_5.log）；sorry-decls **3→2**（剩 `:332 TFITSKC_p27`、`:1793 LKGRQUI_p27`，皆在案非本件） |
| 目标探针 | `'TFITSKCv1_p27' depends on axioms: [propext, choice, Quot.sound]`（零 sorryAx；对照 TFITSKC_p27 仍带 sorryAx，未动） |
| 双检（pit 14） | 两探针日志 error 计数均 0 |
| 一层上游探针（28 件） | **全绿 = [propext, Classical.choice, Quot.sound]**，零红零缺（logs/probe_axioms.log） |
| patch.diff | 472 行（+439/−19），`git apply --check` **PASS**（HEAD `ffc74162`） |
| 陈述 | 与 HEAD 逐字节同（diff 证），零 SF/DEF-FIX 面 |
| 主仓 | `git status` 仅编排者自己的 Interval pilot 改动；本 lane 零落手 |

## 1. 分支编舞（相对 HOL 的忠实度与改经）

HOL 原证是 prove_by_refinement 的 goal-stack 编舞，依赖假设栈序号的元素序列静态不可复读；本轮按**数学内容**重构分支树，每个叶用与 HOL 相同或更直接的上游引理关闭：

| 分支 | HOL 段 | Lean 关闭方式 |
|---|---|---|
| `dist = 2` | :161-163 左支 | `exact`（假设即结论） |
| `2 < dist` 主支；`a i (i+1) = 2`；`J (i+1) · = ∅` | :176-181 | `DIST_EQ_2_IMP_A_EQ_2_p27` + `J_EMPY_CASES_A_EQ_2_V1_p27` |
| `azim(w1) = π` × CIZMRRH **generic** | :186-321 | `NUXCOEAv2_p28 (l:=i+1, j:=i)` ⇒ `a(i+1)(i+2) = dist` + `ha12` ⇒ 结论；`tfitskcv1_geo` 供 hnc/haff（= HOL :200-264 的 PROPERTIES×3 + STRAIGHT_AFF_GE + FAN_NOT_IN ×2 + AFF_GE_TO_AFF_GT 套件） |
| `azim(w1) = π` × **circular** | （JKQEWGV2 杀） | `JKQEWGV2_p23` ⇒ False |
| `azim(w1) = π` × **lunar** | （HOL 走 norm 分裂 + w2 机器） | `HKIRPEP_ALT_p37` + `jcyfmrp_flat_residues_coplanar` + `FEKTYIY_p27` ⇒ False（= JCYFMRP_p27 的 lunar 模式；数学同内容、分支更少） |
| `azim(w1) < π` × `‖v(i+2)‖ = 2` | :283-327 | `SYNQIWN_p22`（hears 取 option-1，`norm=2` 由全局 norm 分裂供给）⇒ `CUXVZOZ_p21` hcase-左 |
| `azim(w1) < π` × `‖v(i+2)‖ > 2` × `azim(w2) < π` | :550-564（CJBDXXN 镜像支） | `CUXVZOZ_p21` hcase-右（`tfitskcv1_cuxvzoz` 吸收两次实例的公共义务 hd/ha/hb/h2/hdc） |
| 同上 × `azim(w2) = π` × generic × `a(i+2)(i+3) = dist` | :431-546 | `NUXCOEAv2_p28 (l:=i+2, j:=i+3)`；haj 取 BBs 等号支（hsym+dist_comm），hbj 由 haj+`hab23` 推出（= HOL ε14/ε8 子目标的同内容）⇒ `a(i+2)(i+1) = dist` + `ha12`(hsym) ⇒ 结论 |
| 同上 × `a(i+2)(i+3) < dist`（slack） | :527-546（IMJXPHR 位） | `IMJXPHRv2_p28 (l:=i+2)`（其签名无 haj/hbj；hnorm 由 `‖w2‖>2`）⇒ 同上收口 |
| `azim(w2) = π` × circular / lunar | — | 同 w1 两杀法 |

四处改经（均有数学依据，记档备查）：
1. **norm 分裂提到全局**（HOL 埋在 `=π@w1`·generic 支内）：本结构下 `‖w2‖=2` 支喂 `SYNQIWN` hears，且 `=π@w1`·generic 改由 `P1+ha12` 收口与 norm 无关，提前分裂无副作用。
2. **lunar 统一走 FEKTYIY 共面杀**：`HKIRPEP_ALT_p37` 给"非 apex 全 flat"，flat-residue 共面化与 apex 身份无关，一种杀法覆盖所有 lunar 子支（HOL 的 `ODXLSTCv2`/w2 机器被取代）。
3. `CJBDXXN_p21` 未直接使用（其 `<π@w2` 镜像支由 `CUXVZOZ_p21` hcase-右吸收）；`ODXLSTCv2_p28` 亦未使用。
4. `IMJXPHRv2_p28` 是 slack 支能关闭的关键（NUXCOEA 系免 haj/hbj 的姊妹引理，对应 VASYYAU.hl 的 pin 二分模式）。

## 2. 一层上游红/绿/缺清单（logs/probe_axioms.log，28 件全绿）

- **收官三件（第一轮的两个缺口，本轮全绿）**: `general_482_deformation_p21` / `CUXVZOZ_p21` / `CJBDXXN_p21` = 标准三。
- **LA28 kit（第一轮不可 import，本轮经 LA27+import LA28 全在闭包）**: `MMS_IMP_BBS_p28` / `MMS_IMP_BBPRIME_p28` / `WL_IN_V_p28` / `WL_IN_BALL_ANNULUS_p28` / `NUXCOEAv2_p28` / `ODXLSTCv2_p28` / `CHANGE_A/B_SCS_MOD_p28` / `CHANGE_W_IN_BBS_MOD_IS_SCS_p28` = 标准三。
- **其它闭包件**: `EQ_W_L_IN_BBS_p34`、`SYNQIWN_p22`、`JKQEWGV2_p23`、`CIZMRRH`、`AFF_GE_TO_AFF_GT2_GE1`、`FAN_IMP_NOT_IN_AFF_GE`、`IN_V_IMP_AZIM_LESS_PI`、`PROPERTIES_GENERIC_LOCAL_FAN_p9`、`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（LA7 件第一轮曾 sorry，现库内为已证版）= 标准三。
- **LA27 本地件**: `SCS_DIAG_A_LE_DIST_p27` / `DIST_EQ_2_IMP_A_EQ_2_p27` / `SCS_DIAG_2_p27` / `J_EMPY_CASES_A_EQ_2_V1_p27` / `SCS_A_2_p27` / `DIST_EDGE_LE_CSTAB_CASE_LE3_p27` = 标准三。
- **缺**: 无。**红（sorryAx）**: 无（28/28 绿；`.lake` 池内旧 olean 的 `TFITSKCv1_p27` 自身读数系补丁前版本，落库重建后翻转，见 Evidence §4）。

## 3. patch 与删除面

- `patch.diff`：单文件 `lean/Kepler/Text/LocalAuto27.lean`（+439/−19），`git apply --check` PASS。
- 删除面 = 旧 :329-345 的 `TFITSKCv1_p27` 整块（docstring + 定理 + `sorry` + 3 行 NEEDS 注记）——整块平移至 kit 之后（:997 前）再真证，**声明/docstring 逐字节未变**；`TFITSKC_p27` 未动（其 NEEDS 注记仍称"NEEDS TFITSKCv1"，落库后下一条车道可据此关闭）。
- 新增 = 4 个 private kit 件（`tfitskcv1_ne_of_diag` / `tfitskcv1_geo` / `tfitskcv1_lunar_false` / `tfitskcv1_cuxvzoz`，各带 HOL 行号锚 docstring）+ 证明体 + 新 DISCHARGES 注记。

## 4. 工程读数

- 全程 `nice -n 19 lake env lean <单文件>`，并发 1；编排者定向重建期间（pressure=2、13-14 个 lean 在跑）**未起编**，降 1 且清零后才动手。
- 编译-修错 5 轮（logs/compile_1..5.log）：结构 2 轮 + 索引/方向 2 轮 + 绿；**施工勘误#2 实锤 1 次**（term 位 `(by tac;` 续行，已按单行/纯 tactic 块改写）。
- 池事故（编排者已处置并通知）：本 lane 编译遇 "object file does not exist" 系 transient，退避重试即可——实測如此（compile_1 → 重试即通）。
- 体量：净新增 ≈ 420 行（kit 200 + 证明 220），在 K2 估计 500-650 之下。

## 5. 交付清单（`~/c17_backup/lane_snapshots/tfitskcv1-w1/`）

`patch.diff` / `DELIVERY.md` / `Evidence.md` / `logs/`（compile_1..5、probe_tfitskcv1、probe_axioms、patch_check、最终 WIP 源）/ `probes/`（ProbeTFITSKCv1.lean、ProbeAxioms.lean）/ `work/`（HEAD 基线源）。
