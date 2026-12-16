# DELIVERY — la27-tfitskc-w1（2026-11-05）

车道：`la27-tfitskc-w1`。任务：LA27 Section A 的 `TFITSKCv1_p27` + `TFITSKC_p27`
（HOL `scripts/local/TFITSKC.hl`；后者是 LA16 `CQAOQLR_p16` 的唯一未证上游）。
基线：`b3714b64`。只碰 `lean/Kepler/Text/LocalAuto27.lean`（主仓 tracked 零改动，
`git status --porcelain` 空）。实测注：车道开跑时仓库 HEAD 已是 `f64b3987`（b3714b64
的后一笔对表 commit），但 `git diff b3714b64..HEAD -- lean/Kepler/Text/LocalAuto27.lean`
为空、三方 md5 同为 `ce8a81b360cb79a9f631fcacc5936250`，故 patch 基线与 HEAD 对该文件
无歧义。

## 0. 一句话结论

`TFITSKCv1_p27` **BLOCKED**：HOL 正本（TFITSKC.hl:144-631）在
`2 < dist (v (i+1)) (v (i+2))` 分支的决定性收官是两个 check-completeness 引理
`Cuxvzoz.CUXVZOZ`（:331）与 `Cuxvzoz.CJBDXXN`（:550），其 Lean 孪生
`CUXVZOZ_p21`/`CJBDXXN_p21`（LA21:1203/1227）仍坐在 `sorry` 巨人
`general_482_deformation_p21`（LA21:1178，HOL `CUXVZOZ.hl:3649`，640 行 482-cell
终端链）上；另有一件未证输入 `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（LA7:954）。
`TFITSKC_p27` 已按 HOL `TFITSKC` 路线**真体落地**（`TFITSKCv1` + `scs_basic`），
但只是**搬债式**：axiom 面 = `[propext, sorryAx, choice, Quot.sound]`（sorryAx 只经
`TFITSKCv1_p27` 一根），**非标准三**。因此 **LA16 `CQAOQLR_p16` 未解锁**。

## 1. 逐件状态

| # | 件 | HOL 锚 | 基线（声明/`sorry` 行） | 变更后（声明/`sorry` 行） | 陈述行数 | `#print axioms` 实测 | 状态 |
|---|---|---|---|---|---|---|---|
| 1 | `TFITSKCv1_p27` | `TFITSKC.hl:127`（concl）、`:144`（证明） | 311 / 323 | 332 / **344（仍在）** | 12 | `[propext, sorryAx, choice, Quot.sound]` | **BLOCKED**（§4） |
| 2 | `TFITSKC_p27` | `TFITSKC.hl:636`（concl）、`:649`（证明） | 331 / 341 | **370 / 无**（全件 370-392：陈述 10 行 + 体 13 行） | 10 | `[propext, sorryAx, choice, Quot.sound]` | **结构闭合（搬债）**：证明体真写，sorryAx 纯继承 #1 |
| — | `SCS_DIAG_A_LE_DIST_p27` | `TFITSKC.hl:94` | 267 / — | 288 / — | 4 | `[propext, choice, Quot.sound]` | 未动（标准三） |
| — | `DIST_EQ_2_IMP_A_EQ_2_p27` | `TFITSKC.hl:102` | 276 / — | 297 / — | 2 | `[propext, choice, Quot.sound]` | 未动（标准三） |
| — | `SCS_DIAG_2_p27` | `TFITSKC.hl:115` | 285 / — | 306 / — | 1 | `[propext, choice, Quot.sound]` | 未动（标准三） |

陈述面零改动：五件 Section A 陈述切片与基线**逐字节相同**（`logs/stmt_cmp.log`
+ `logs/slices/*.base.txt|work.txt`，`cmp` 全 PASS）。

## 2. `#print axioms` 实测（LA16 解锁判据）

来源 `logs/axioms_work.log`（工作副本 + 探针，RC=0）：

```
'Kepler.Text.SCS_DIAG_A_LE_DIST_p27' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.DIST_EQ_2_IMP_A_EQ_2_p27' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SCS_DIAG_2_p27' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.TFITSKCv1_p27' depends on axioms: [propext, sorryAx, choice, Quot.sound]
'Kepler.Text.TFITSKC_p27' depends on axioms: [propext, sorryAx, choice, Quot.sound]
'Kepler.Text.J_EMPY_CASES_A_EQ_2_V1_p27' depends on axioms: [propext, choice, Quot.sound]
```

**判据结论：`TFITSKC*` 两件仍带 `sorryAx` → CQAOQLR 侧不解锁。** 注意
`TFITSKC_p27` 的 axiom 集与 `TFITSKCv1_p27` **完全相同**（实测）——它没有引入任何
新根，只是把独立义务收敛成单一根。

## 3. LA27 own-sorry before/after（两个口径）

| 口径 | 基线 | 变更后 | 差 |
|---|---|---|---|
| A. 文件内 tactic `sorry` 出现次数 | **4**（行 323 / 341 / 503 / 569） | **3**（行 344 / 552 / 618） | **−1** |
| B. `#print axioms` 含 `sorryAx` 的本文件声明数 | **4**（TFITSKCv1 / TFITSKC / JCYFMRP / JLXFDMJ） | **4**（同四件） | **±0** |

- 口径 A 的 −1 全部来自 `TFITSKC_p27`（真证明体替换 `sorry`）；`TFITSKCv1_p27` 的
  `sorry` **原样保留**，503/569 两处 Other sections **零接触**。
- 附：整文件 1182 → 1231 行；standalone `lake env lean` 基线 RC=0（4 个 sorry
  warning）、变更后 RC=0（3 个 sorry warning）。见 `logs/compile_base.log` /
  `logs/compile_work.log`。

## 4. `TFITSKCv1_p27` 的 BLOCKED 证据链

### 4.1 HOL 正本的收官点（机器锚点，`logs/hol_anchors.log`）

`TFITSKC.hl` 的证明是 487 行线性 refinement。目标 `dist (v (i+1)) (v (i+2)) = 2`
只有两条路：

1. **直边**：`DIST_EDGE_IN_BB_LE_2` 给 `2 ≤ dist`；`BBs` 给
   `dist ≤ s.b (i+1) (i+2) ≤ 2*h0`。剩下 `(2, 2*h0]` 段必须排除。
2. **排除 `2 < dist`**：
   - `TFITSKC.hl:331` `MP_TAC Cuxvzoz.CUXVZOZ` → `THAYTHEL_TAC 0[s;FF;k;SUC i;v]`，
     结论 `dist (v (SUC i)) (v (SUC i+1)) = &2` **就是目标**（该支直接由它收官）；
   - `TFITSKC.hl:550` `MP_TAC Cuxvzoz.CJBDXXN` → `THAYTHES_TAC 0[s;FF;k;SUC(SUC i);v]`，
     结论 `dist (v (SUC(SUC i))) (v (SUC(SUC i)+k-1)) = &2`，经
     `ONCE_REWRITE_TAC[DIST_SYM]` + mod-k 折回 **就是目标**（:558-559 的动作）。

`CUXVZOZ`/`CJBDXXN` 即 HOL `CUXVZOZ.hl:4289/4319`，两者都是
`general_482_deformation`（`CUXVZOZ.hl:3649`，640 行）的一行实例
（Lean LA21:1219/1243 同构）。→ 缺这台 engine 就无法收官。

### 4.2 Lean 侧依赖审计（`logs/deps_audit.log`，逐件 `#print axioms`）

**标准三（28 件，全部实测 `[propext, Classical.choice, Quot.sound]`）**：

`MMS_IMP_BBS_p28`、`MMS_IMP_BBPRIME_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、
`CVLF_LF_F`、`DIST_EDGE_IN_BB_LE_2_p26`、`BB_RHO_NODE_IVS_p26`、
`IN_V_IMP_AZIM_LESS_PI`、`PROPERTIES_GENERIC_LOCAL_FAN_p9`、
`J_EMPY_CASES_A_EQ_2_V1_p27`、`DIST_EQ_2_IMP_A_EQ_2_p27`、
`SCS_DIAG_A_LE_DIST_p27`、`SCS_DIAG_2_p27`、`EQ_W_L_IN_BBS_p34`、
`JKQEWGV2_p23`、`CIZMRRH`、`NUXCOEAv2_p28`、`ODXLSTCv2_p28`、
`BB_F_SUC_PRE_p26`、`CHANGE_A_SCS_MOD_p28`、`CHANGE_B_SCS_MOD_p28`、
`CHANGE_W_IN_BBS_MOD_IS_SCS_p28`、`SYNQIWN_p22`、`WL_IN_V_p28`、
`WL_IN_BALL_ANNULUS_p28`、`WL_IN_E_p26`、`BB_VV_FUN_EQ_p26`、
`FAN_IMP_NOT_IN_AFF_GE`、`AFF_GE_TO_AFF_GT2_GE1`。

**缺口（仅 2 族，实测 `sorryAx`）**：

| 缺口 | HOL 锚 | Lean | axiom 面 | 说明 |
|---|---|---|---|---|
| A | `CUXVZOZ.hl:3649` `general_482_deformation` | `LocalAuto21.general_482_deformation_p21`（:1178 声明 / :1198 `sorry`） | `[propext, sorryAx, …]` | 640 行 482-cell 终端链；`CUXVZOZ_p21`(:1203)/`CJBDXXN_p21`(:1227) 只是它的一行实例 |
| B | `polar_fan.hl:188` `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` | `LocalAuto7:954`（:959 `sorry`） | `[propext, sorryAx, …]` | TFITSKC.hl:248 与 :512 两处消费；纯仿射几何陈述，可能可独立先闭 |

同链其它件（`deformation_BBs_p21`、`deformation_BBs_ALT_p21`、
`a/b/azim_assumption_reduction_p21`、`WNWSHJT_ALT_p21`、
`MMs_minimize_tau_fun_p21`、`tau3_azim_p21`、`vv_split_azim_alt_p21`、
`interior_angle1_azim_scs_p21`、`deform_planar_p21`、`dih_obtuse_mono_p21`）
实测**全部** `sorryAx`（`logs/deps_audit.log` 下半段）——缺口不是单点，是整台终端机。

### 4.3 为什么绕不开（不是选路线的问题）

- `NUXCOEAv2_p28`（标准三）能给 `s.a l (l+1) = dist (w l) (w (l+1))`，但它要求
  **`azim 0 (w l) (w (l+1)) (w (l+k-1)) = π`**（直锥）。`TFITSKC.hl:269/:527` 正是
  直锥支；非直锥支（`azim < π`）没有对应工具。
- `ODXLSTCv2_p28`（标准三，`False` 形）要求 `hlt : ∀ i, ¬(i % k = l % k) →
  s.a l i < dist (w l) (w i)` —— **含相邻边**。本场景（l = i+1）相邻边被两头夹死：
  `SCS_A_2_p27` 给 `2 ≤ s.a i (i+1)`，`BBs` 给 `s.a i (i+1) ≤ dist (v i) (v (i+1)) = 2`，
  故 `s.a (i+1) i = 2 = dist`（`DIST_EQ_2_IMP_A_EQ_2_p27` 亦同向），拿不到严格 `<`，
  `hlt` 必然失败，所以也盖不住。
- 剩下的唯一出口就是 check-completeness 本身：它把「非紧边 + 2h0 上界 + diag 严格
  + `4h0 < b` + J 空 + lunar-free」这套前提转成「该边必须紧 = 2」。这正是
  `general_482_deformation` 的内容（482 个 cell 的非线性估计 + 形变）。
- 结论：`TFITSKCv1_p27` 的 Lean 证明**不可能**在本仓现有标准三素材上完成；
  必须先把缺口 A（或等价的 CUXVZOZ/CJBDXXN 直接体）与缺口 B 补齐。

### 4.4 缺口定尺（给后续车道）

- 最小可执行切分：先闭 **缺口 B**（`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`，单条仿射
  引理；`affGe/affLt/azim` 全套已在 `Kepler.Geom.Aff`/`Azim` + LA3/LA5/LA7 就位）。
- 再攻 **缺口 A**：`general_482_deformation_p21`（640 行）。它的上游在 Lean 侧还
  挂着 10+ 件 `sorryAx`（见 4.2 表），因此这是「CUXVZOZ 终端链」整波工程，不是单件。
- 缺口补齐后，本文件 `TFITSKCv1_p27` 的体可按 TFITSKC.hl 的 4 支结构机械移植
  （直锥支用 `NUXCOEAv2_p28`，非直锥支用 `CUXVZOZ_p21`/`CJBDXXN_p21`，其余
  28 件标准三已就位）；`TFITSKC_p27` 已在本波落地，届时自动升级为标准三。

## 5. `CQAOQLR_p16` 判决：**未解锁**

- 直接判据（任务书口径）：`TFITSKCv1_p27` / `TFITSKC_p27` 的 `#print axioms` 仍含
  `sorryAx`（§2 实测）→ **未解锁**，因此不给 LA16 侧探针证明（按"若能"条款）。
- **唯一性复核**：`CQAOQLR_p16` 的其余上游在库内实测全为标准三 ——
  `MM_SCS_OPP_fb`、`OPP_IS_SCS_p33`、`SCS_GENERIC_SYM_0_p16`、`BASIC_OPP_p16`、
  `DIAG_OPP_p16`、`UNADORNED_OPP_p16`（`logs/deps_audit.log` 末段）。所以
  TFITSKC 一族**确实是唯一未证上游**，判定成立。
- 但即使缺口补齐，`CQAOQLR_p16` 本体仍是 `sorry`（`LocalAuto16:1806`，HOL
  `CQAOQLR.hl:247-335`），届时需要一次装配（本波按"只碰 LA27"不触碰 LA16）。

## 6. 产物（`~/c17_backup/lane_snapshots/la27-tfitskc-w1/`）

| 文件 | 内容 |
|---|---|
| `patch.diff` | 相对 `b3714b64`，只含 `lean/Kepler/Text/LocalAuto27.lean`；1 文件 4 hunks **+57/−8**；`git apply --check` PASS（`logs/probe_prefix_check.log`）。内容 = 头注记档 1 条 + FILE MAP 1 处 + `TFITSKCv1_p27` DISCHARGES 重写（点名两个缺口与 28 件标准三审计）+ `TFITSKC_p27` 真证明体 + docstring 状态行。**陈述零改动** |
| `DELIVERY.md` | 本文 |
| `logs/compile_base.log` | 基线整文件 standalone 编译（RC=0，4 sorry warnings） |
| `logs/compile_work.log` | 变更后整文件 standalone 编译（RC=0，3 sorry warnings） |
| `logs/compile_from_patch.log` | **patch 自检**：把 `patch.diff` 应用到基线副本（字节等于工作副本）后重新整文件编译，RC=0 |
| `logs/axioms_work.log` | Section A 逐件 `#print axioms`（本波判据） |
| `logs/axioms_from_patch.log` | patch 自检件的 `TFITSKCv1_p27`/`TFITSKC_p27` axiom 面（与 §2 一致） |
| `logs/deps_audit.log` | TFITSKC.hl 全部输入 → Lean 孪生 axiom 面审计（24 标准三 / 2 缺口 / 终端链 12 件 sorryAx）+ CQAOQLR 其余上游复核 |
| `logs/stmt_cmp.log`、`logs/slices/` | 五件 Section A 陈述切片 base/work 与 `cmp`（逐字节相同） |
| `logs/lines_and_sorry.log` | 基线/变更后的声明行号、`sorry` 行号、行数 |
| `logs/hol_anchors.log` | TFITSKC.hl / CUXVZOZ.hl 机器锚点（含 :331/:550 两处决定性调用） |
| `logs/probe_prefix_check.log` | 探针副本前缀一致性 + `git apply --check`/`--stat` |

## 7. 复现命令

```bash
cd lean
nice -n 19 lake env lean /tmp/la27-tfitskc-w1/LocalAuto27.lean     # RC=0, 3 sorry warnings
nice -n 19 lake env lean /tmp/la27-tfitskc-w1/probe_work_ax.lean   # RC=0, axiom 面见 §2
nice -n 19 lake env lean /tmp/la27-tfitskc-w1/probe_deps.lean      # RC=0, §4.2 审计
cd .. && git apply --check ~/c17_backup/lane_snapshots/la27-tfitskc-w1/patch.diff
```

## 8. 诚实边界

- **`TFITSKC_p27` 是搬债式，不是标准三**：证明体 23 行、零新 sorry、陈述逐字未动，
  但 axiom 面经 `TFITSKCv1_p27` 继承 `sorryAx`。按 AGENTS §2 的字面口径这**不算
  "真证"**；本波如实记两口径（§3），供编排者裁决是否入库。若编排者只接受标准三，
  本 patch 应整件弃用（本波无其它改动）。
- **`TFITSKCv1_p27` 一行未动**：`sorry` 保留原位，只把笼统的 DISCHARGES 注释换成
  可执行的缺口点名（两个缺口 + 28 件标准三清单），便于下一波直接接续。
- 503 / 569 两处 Other sections **零接触**；未跑 `lake build` / `auto_gate.sh` /
  地图仪器；全部编译为独立 `nice -n 19 lake env lean`，串行（本波实际并发 1）。
- 未新增任何 `axiom`/`sorry`/`admit`/`native_decide`；未改任何定义或陈述。
