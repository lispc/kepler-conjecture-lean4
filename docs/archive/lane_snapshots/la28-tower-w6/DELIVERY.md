# DELIVERY — 车道 `la28-tower-w6`（LA28 AZIM 四支真分析波 + 续波 2 件）

## 0. 一句话结论

W6 主目标 **AZIM TW 四支全闭**（`V1` / `SUB` / `SUC` / `V1_AT_ALL`），
并顺收**续波 2 件**（`V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28` / `_SYM`）：
**own-sorry 39 → 33（共闭 6 件）**，6/6 + 5 私助件 `#print axioms` **恰标准三**；
kit `+1350 / −6`（删除面恰 6 条裸 `sorry`，零搬移、零新增公开声明），
`git apply --check` **PASS @ `5dca86f3`**，`patch -p1` 复验与 `Work.lean` **逐字节相同**；
主仓收工 `git status --porcelain` **空**。
W5 定位的三件新私助件 (a)(b)(c) 全部落地（本波核心增量）。

## 1. 基线

| 项 | 值 |
|---|---|
| 开工 HEAD | `2e63f4bb`（W5 落库后）；收工 HEAD `5dca86f3`（他道并发推进） |
| 文件 | `lean/Kepler/Text/LocalAuto28.lean`，3649 行，39 条裸 `sorry` |
| 收工态 | `Work.lean` 4992 行，33 条裸 `sorry` |
| 工作区 | `/tmp/la28-tower-w6/`（`base.lean` = 开工 HEAD 副本；`Work.lean` = 收工态） |
| HEAD 复验 | `git show HEAD:...LocalAuto28.lean` 与 `base.lean` **逐字节相同**（`cmp` 空） |

## 2. 闭件表（6 件）

| # | 件（Lean） | HOL 锚 | 机制 | 公理面 |
|---|---|---|---|---|
| 1 | `DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28` | NUXCOEA.hl:4565 | (a) π 引理 + (c) 锥系数连续性 + hdall/min ε + t=0 恒等支 | 标准三 |
| 2 | `DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28` | NUXCOEA.hl:4905 | (b2) 轴移+正缩放（第四参数）+ 双向边唯一性 | 标准三 |
| 3 | `DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28` | NUXCOEA.hl:5264 | (b1)（第三参数）+ 锥分解（两次 (b1) 消去比例，无需除法） | 标准三 |
| 4 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28` | NUXCOEA.hl:5726 | **组装**：`min` 四件 ε（V1/SUB/SUC/NOT-TW），按 `v` 的残基分支调度 | 标准三 |
| 5 | `V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28` | NUXCOEA.hl:5404 | 逐点边集不变（W5 `hmem1` 骨架；`d(t) ∉ V` 由 `hni` + `u ≠ v2` 就地反证） | 标准三 |
| 6 | `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28` | NUXCOEA.hl:5513 | 同 #5 的入边对称版 | 标准三 |

## 3. 三件新私助件（W5 §5 的堵塞点，本波全部落地）

| 件 | 名称 | 内容 | 位置 |
|---|---|---|---|
| (a) | `w5cD6_azim_pi_of_pos_combo_p28` | `x = r•u + s•v`（r,s>0，`0,u,v` 非共线）⇒ `azim 0 x u v = π`；路线 = `azim_eq_of_spec` + θ=π，`h1/h2 = (·⬝ᵥx)/‖x‖²`，`zOf`/`rep_of_zOf` 把 `v=(x-r•u)/s` 的垂直分量写成 `-(r/s)` 倍（`exp((ψ+π)i) = -exp(ψi)`） | 私助件区（v5apply 前） |
| (b) | `w5cD6_azim_shift_smul_fst_p28` / `_snd_p28` | `azim 0 w (c•z + h•w) z' = azim 0 w z z'`（c>0；第四参数同理）；= `collinear3` 退化分支等价 + `AzimSpec` 的 `h1 ↦ c·h1+h` / `r1 ↦ c·r1` 迁移 | 同上 |
| (c) | `w5cD6_cone_coeff_pos_p28` | `A_t + B_t·r₀ > 0` 在 `t=0` 邻域（连续性；`A_0=0, B_0=1`），`A_t/B_t = w5cD6_cA/cB` | 同上 |

配套私助件（同批）：`w5cD6_dt_split_p28`（`d(t) = A_t•v1 + B_t•v2` 的显式分解，
`cross3` Lagrange + `deforDatum`）、`w5cD6_indep_of_not_collinear3_p28`、
`w5cD6_ne_of_not_collinear3_p28`、`w5cD6_epsilon_eq_of_unique_p28`、
`w5cD6_collinear3_zero_of_eq_smul_p28`、`w5cD6_dot_smul_right_p28`、
`w5cD6_collinear3_shift_p28`、`w5cD6_cB_pos`、
`w5cD6_mod_add_ne_p28`、`w5cD6_rho_succ_p28`、`w5cD6_pred_p28`、`w5cD6_smul_coeff_eq_p28`。
全部 `private`、`w5cD6_` 前缀，共 20 条新增 `private theorem/def`（kit 统计）。

### 3.1 关键数学与工程决策

1. **V1 的正性只能走连续性**（r₀ 无下界）：`A_t + B_t r₀` 在 `t=0` 取值恰 `r₀`，
   用 `ContinuousAt.eventually` + `Metric.eventually_nhds_iff_ball` 取邻域，与 r₀ 大小无关。
2. **SUC 不需要除法代数**：`d = α•v1 + β•ep`、`v2 = r₀•v1 + s₀•ep`，
   对两者各用一次 (b1)（`z := v1`）即得 `azim 0 ep d z' = azim 0 ep v2 z'`；
   同时 `α > 0` 经 `w5cD6_smul_coeff_eq_p28` 给出 `d ≠ ep`（唯一性所需）。
3. **V1_AT_ALL 是纯组装**：`min` 取四件 ε，再按 `v = w j` 的残基
   (`j%k = l%k` / `(l+1)%k` / `(l+k-1)%k` / 其余) 分派到 V1/SUB/SUC/NOT-TW 四件，
   零新增几何。
4. **EQ_IN_FF_NOT 两支**：W5 的 `hmem1` 骨架可直接复用；`d(t) ∉ V` 不再需要
   全局 `hdall` —— 在 `w i = v2` 分支里 `u = d(t)` 与假设 `u ≠ v2` 立刻给出
   `d(t) ≠ v2`，再对 `j` 的残基二分（`hni` / `v2`）即得矛盾。
5. **`t = 0` 恒等支**：`notInVAuxTC` 在 `t=0` 为假命题，V1/AT_ALL/EQ_IN_FF_NOT
   均保留 `deforId` 恒等分支（W5 注记 2 的纪律）。

## 4. 公理面原文（`logs/axioms_w6.log`）

```
'...w5cD6_azim_pi_of_pos_combo_p28' depends on axioms: [propext, choice, Quot.sound]
'...w5cD6_azim_shift_smul_fst_p28' depends on axioms: [propext, choice, Quot.sound]
'...w5cD6_azim_shift_smul_snd_p28' depends on axioms: [propext, choice, Quot.sound]
'...w5cD6_cone_coeff_pos_p28' depends on axioms: [propext, choice, Quot.sound]
'...w5cD6_dt_split_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28' depends on axioms: [propext, choice, Quot.sound]
```

11/11 恰标准三（零 `sorryAx`）。

## 5. own-sorry 与剩余面

- `LocalAuto28.lean`：39 → **33**（删除面恰 6 条 `  sorry`；新增证明体零 `sorry`）。
- **AZIM TW 族 5/5 全闭**（W5 的 NOT + 本波 V1/SUB/SUC/AT_ALL）。
- 剩余 33 条（`logs/own_sorry_after_w6.tsv`）：
  - **AZIM 非 TW 族 5 条**：`V1`/`SUB`/`SUC`/`NOT`/`V1_AT_ALL`（`_MK_p28`，HOL 1527/1859/2201/2560/2664）；
  - **EQ_IN_FF 12 条**：非 TW 6（含 1 支 MIS-PORT `SUB_MK`）+ TW `SUB`/`SUB_SYM`/`SUC`/`SUC_SYM`（4）
    + TW 2 支 MIS-PORT(`SUB_MK` / `SUC_MK_SYM`，已冻结) — 见 tsv；
  - **下游 10 条**：`INTERIOR_ANGLE1×2` / `LUNAR` / `CONVEX` / `CARD`/`DSV` / `INTERIOR_ANGLE_SAME` / `TAUSTAR`；
  - **注册表 4 条**：`NUXCOEA` / `NUXCOEAv2` / `IMJXPHRv2` / `ODXLSTCv2`。
- 2 支 KNOWN MIS-PORT 继续冻结未碰。

## 6. kit 与 apply-check

| 项 | 值 |
|---|---|
| `kit-w6.diff` | 单文件 `lean/Kepler/Text/LocalAuto28.lean`；**+1350 / −6**（删除面 = **6 条 `  sorry`**） |
| 净行数 | base 3649 → Work 4992（净 +1343） |
| 陈述冻结 | 6/6 支签名段 base vs Work 逐字 `SIGNATURE_IDENTICAL`（`ALL_FROZEN`） |
| `git apply --check` | **PASS @ `5dca86f3`**（`logs/applycheck.log`，RC=0） |
| 应用复验 | 干净 HEAD 副本 `patch -p1` 后与 `Work.lean` **逐字节相同**（`cmp` 空） |
| 新增 `sorry` | `grep '^+' kit-w6.diff \| grep -c sorry` = **0** |
| 新增声明 | 20 条，全部 `private`（18 条 `private theorem` + 2 条 `private noncomputable def`） |
| sha256 | `kit-w6.diff` = `329af5853cb07f2139d9793dd1b40efded4b7575e9758d21c4b364c2a97a365a`<br>`Work.lean` = `561684071ed399c3e95c81fb8a3274ba400b635e4c6b70949118387f2e890bb0`<br>`AxiomsProbe.lean` = `c35d13ef556b080573f9b6e1ef9bca95354e013abb5ac720866eb1757ea106bd` |
| import 面 | **零变更** |
| 主仓 status | 收工 `git status --porcelain` **空**（`logs/git_status.log` 0 行） |

## 7. 预算

| 项 | 用量 |
|---|---|
| 墙钟 | ≈ 2 h 40 min（预算 3 h） |
| 工具调用 | ≈ 114 / 120 |
| standalone `lean` | 24 轮（含 scratch 6 轮 + Work 20 轮），并发 1，全程 `nice -n 19` |
| 禁用项 | 零 `lake build`、零 `auto_gate`、零官方地图 |

## 8. 风险与注记

1. **`(c)` 的 ε 依赖连续性**：若上游 `upsX` 的连续性引理变动，只需重编 `Work.lean`；kit 只改 LA28。
2. **SUC 的 `d ≠ ep` 用 `α > 0`（(c)）**，V1 的 `d ≠ v2` 用 `deforEval_p28` + `t ≠ 0`；
   SUB 的 `d ≠ v1` 用 `deforEval` + `t < x5`（故 SUB 的 ε 取 `min e0 x5`）。
3. **AT_ALL 的 ε = min(ε_V1, ε_SUB, ε_SUC, ε_NOT-TW)**：四支 ε 分别来自各自定理，
   若下游要更紧的 ε，可改回逐支调用。
4. **EQ_IN_FF_NOT 两支不含 `t=0` 的 `deforEval` 依赖**：`d(t) ∉ V` 完全由
   `hni` + `u ≠ v2` 就地反证；`t=0` 分支用 `hvid0`/`hFF0`（`deforId`）。
5. **`v5apply_p28`/`deFFmem_p28`/`upsX_pos_p28` 等为 private 且证明体不能搬出文件**：
   本波新增私助件全部落在同一文件内（`w5cD6_` 前缀）。

## 9. 波 7 工单（按可机械化性）

1. **AZIM 非 TW 族（5 条）**：与 TW 同构，仅 `hl1 : w (l + k - 1) = v1`（而非 `w (l+1)`）。
   本波的 (a)(b)(c) 与 `w5cD6_dt_split_p28` **可直接复用**（与 `hl1` 无关）；
   需替换的是边唯一性（前驱/后继互换）与 `notInV_aux_p28`（非 TW ε 族，文件中已证）。
   预计 1-2 轮/支。
2. **EQ_IN_FF TW `SUB`/`SUB_SYM`/`SUC`/`SUC_SYM`（4 条）**：`SUB`/`SUB_SYM` 的 `het/hte`
   用 `hni` 与 `hpred/hsucc` 同款；`SUC_MK_SYM` 是 KNOWN MIS-PORT，勿碰。
3. **下游 10 条**：`INTERIOR_ANGLE1` 两支可由本波 AZIM 结果 + `azim` 框架直接转写；
   `LUNAR`/`CONVEX`/`CARD`/`DSV`/`INTERIOR_ANGLE_SAME`/`TAUSTAR` 依赖 AZIM 全覆盖后再动。
4. **注册表 4 条**最后做（需全部前置件）。
