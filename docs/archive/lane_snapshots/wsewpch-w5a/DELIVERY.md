# DELIVERY — wsewpch-w5a（WSEWPCH generic 支 SOL kit）

- 基线: `e21a568e`（BASE_COMMIT.txt）。工作区: `/tmp/wsewpch-w5a/repo`（主仓绝对未动）。
- 改动面: **仅 `lean/Kepler/Text/LocalAuto9.lean`**（+119/−3，删除行恰为 3 条 `  sorry`）；
  `lean/Kepler/Text/LocalAuto2.lean` **零改动**（NKEZBFC 阻塞，见 §5）。
- 终验: `lake build Kepler.Text.LocalAuto9 Kepler.Text.LocalAuto2`（build 锁内、自然退出）
  → `Build completed successfully (8710 jobs)`，EXIT=0，0 error。
- MD5 见 MD5SUMS（LA9 = 411561a66948f7a8d311548e5356b322；LA2 = 4829311f55370156645e34a93b80654b，
  与 HEAD 基线逐字节一致）。

## 1. 逐件闭合清单

| 件 | 名称 | 位置（改后行号） | axioms 原文 | HOL 对照 |
|---|---|---|---|---|
| 3 | `IN_V_IMP_AZIM_LESS_PI`（**新增定理**） | LA9:808 | `[propext, Classical.choice, Quot.sound]` | `Local_lemmas.hl:6247-6265` 逐字：`convex_local_fan (V,E,FF) /\ v IN V ==> (!w. w IN V ==> azim (vec 0) v (rho_node1 FF v) w <= pi)`。证明走 HOL 同款路线（PRIOR_TO_LESS_THAN_PI_LEMMA 的内容 = `DETERMINE_WEDGE_IN_FAN`(local_lemmas.hl:6173) 换形 + `LOFA_DETERMINE_AZIM_IN_FA`(:6199) + 凸性 ≤π，wedge_ge 展开） |
| 1 | `SOL_LOFA_EQ_SUM_INANGLE_p9`（原 sorry） | LA9:836 | `[propext, Classical.choice, Quot.sound]` | `NKEZBFC.hl:75-106` 逐字。HOL 路线 WRGCVDR + SUM_EQ_GENERAL + CONVEX_LOFA_IMP_INANGLE_EQ_AZIM；Lean 同数学：`WRGCVDR_BIJ`(LA2:1258, BijOn Prod.fst FF→V) + 私件 `p9_setSum_reindex` + 点位恒等式 |
| 2 | `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9`（原 sorry） | LA9:883 | `[propext, Classical.choice, Quot.sound]` | `NKEZBFC.hl:214-247` 逐字。注：`interior_angle1`(localization.hl:119) 定义即 `azim 0 v (rho_node1 FF v) (ivs_rho_node1 FF v)`，命题为定义性展开——HOL 证明绕道 EE-kit 是脚本所致，Lean 证 `rfl` 即可，无语义分歧 |
| — | `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9`（bonus，原 sorry，件1 依赖） | LA9:829 | `[propext, Classical.choice, Quot.sound]` | `NKEZBFC.hl:39-74` 逐字。经私件 `p9_inangle_eq_azimInFan`（LA5 EE-kit: `LOFA_IMP_EE_TWO_ELMS`+`AZIM_CYCLE_TWO_POINT_SET`+`RHO_NODE_INVERSE_POINT`+`LOFA_DETERMINE_AZIM_IN_FA`） |
| 4 | `NKEZBFC` | LA2:1606 **未动** | `depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`（原状未闭合） | 阻塞，见 §5 |

新增行清单（LA9）：
- :105 `import Kepler.Text.LocalAuto5`（**import 变更申报**，见 §4）
- :743 `private theorem p9_setSum_congr`（HOL SUM_EQ 的 setSum 对照；PackingAuto2 的同型私件不可见）
- :751 `private theorem p9_setSum_reindex`（SUM_EQ_GENERAL 形；PackingAuto22 `setSumBijOn_p22` 镜像）
- :775 `private theorem p9_inangle_eq_azimInFan`（件1/件2 之间的点位恒等式，全自证）
- :808 `theorem IN_V_IMP_AZIM_LESS_PI`（新定理，docstring 注明 HOL Local_lemmas.hl:6247）
- 其余新增行 = 上述声明 docstring 与三处被替换 sorry 的证明体。

## 2. sorry 计数

| 文件 | 前 | 后 | 说明 |
|---|---|---|---|
| LocalAuto9.lean | 36（grep `sorry` 行） | 33 | −3 = 件1/件2/bonus 三桩；`declaration uses 'sorry'` 警告 36→32（:89 一处为纯注释提及） |
| LocalAuto2.lean | 32 | 32 | 零改动 |

## 3. 新增/删除行数

- 新增 +119（含 import 1 行、private 3 件、新定理 1 件、证明体）；删除 −3（恰为 3 条 `  sorry` 行）。
- 陈述冻结自检：git diff 删除集 = {`  sorry`}×3；全部既有陈述行逐字未动；新增定理 IN_V_IMP_AZIM_LESS_PI 无既有陈述，与 HOL 逐字对应。
- 新增行禁词自检：`git diff | grep '^+' | grep -E 'sorry\|admit\|native_decide'` = 空。
- 无 git 操作。

## 4. import 变更申报（需编排者知情/裁决）

LA9:105 新增 `import Kepler.Text.LocalAuto5`。理由：LA9 原闭包不含 LA5，而本波四件
全部需要 LA5 已证 EE-kit（LOCAL_FAN_RHO_NODE_PROS2:1044 / EXISTS_INVERSE_OF_V:3120 /
LOFA_IMP_EE_TWO_ELMS:3391 / LOFA_CARD_EE_V_1:3436 / AZIM_CYCLE_TWO_POINT_SET:3447 /
RHO_NODE_INVERSE_POINT:3442 / LOCAL_FAN_FINITE_V:8019 / DETERMINE_WEDGE_IN_FAN:8074 /
LOCAL_FAN_IMP_IN_V2:8084 / LOFA_DETERMINE_AZIM_IN_FA:8091）与 LA2 的 WRGCVDR_BIJ:1258
（LA2 原在闭包内）。已核：LA5 闭包（54 模块）不含 LA4/LA9 ⇒ 无环；LA9∩LA5、LA9∩LA3
顶层声明名零碰撞；locked `lake build` 8710 jobs 全绿实证。闸门侧影响：LA9 的构建闭包
新增 LA5+LA3 链（e21a568e 处均为已证模块）。若验收策略禁止 lane 引入 import，退路 =
LA9 内私拷上述 ~6 件 kit（约 +250 行孪生），不推荐。

## 5. NKEZBFC 阻塞报告（件4，如实报告：未闭合）

HOL 正本 `localization.hl:1502-1511`：
```
let NKEZBFC = ... `!V E FF. convex_local_fan(V,E,FF) /\ generic V E ==> &0 <= sol_local E FF`
  [ MP_TAC Nkezbfc_local.NKEZBFC_PREP; ANTS_TAC; BY(REWRITE_TAC[EJRCFJD_ALT2]); BY(ASM_MESON_TAC[]) ]
```
即 NKEZBFC = `NKEZBFC_PREP` 应用于 `EJRCFJD_ALT2`（切片引理 EJRCFJD 的结论形）。两条上游：
- `NKEZBFC_PREP`（HOL Nkezbfc.hl:1718，900 行 `CARD V − 3` 良基归纳）→ Lean `NKEZBFC_PREP_p9`
  于 LA9:1071，sorry（文件内 docstring 自注 Giant）；
- `EJRCFJD_ALT2`（HOL localization.hl:1367，即 local_lemmas1.hl:5967 EJRCFJD 的结论）→
  Lean `EJRCFJD_ALT2` 于 LA2:1589，sorry；EJRCFJD 正本 LA6:1135 亦 sorry（GIANT）。
且结构上 LA2 无法引入现成件：LA5 import LA2、LA9 import LA2 ⇒ LA2 反向 import 即环；
LA2 闭包内（Polytope/Fan/TopologyFan/PackingAuto2/3/5/20）无任何 sol_local 非负性内容。
数学内容 = 凸 local fan 内角和 ≥ (|V|−2)π，Flyspeck 唯一证明即上述切片归纳（非初等），
故按硬规则（新增行禁 sorry）**不填、不改、原状报告**，其 axiom 探针原文：
`'Kepler.Text.NKEZBFC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`。
解锁路径：闭合 NKEZBFC_PREP_p9（独立 GIANT 波，HOL Nkezbfc.hl:1718-2616）后，LA9 侧一行
`NKEZBFC_PREP_p9 EJRCFJD...` 装配即可转真（与 HOL 同构）。

## 6. SF 提案

无。四件陈述（含未闭合的 NKEZBFC）与 HOL 逐字同义，未发现移植错误或桩语义弱化。

## 7. 给 W5b（BGMIFTE, LA7:662）的接口说明

- **可见性**：LA7 现不 import LA9；本波 kit 全部为 LA9 公开件，W5b 若需消费，给 LA7 加
  `import Kepler.Text.LocalAuto9` 即可——已核 LA9 闭包不含 LA7，无环（反向不成立，勿在 LA9 侧加 LA7）。
- **可白拿的件**：`IN_V_IMP_AZIM_LESS_PI`（凸 local fan 上 azim 0 v (ρv) w ≤ π，generic 支
  平角/扇形论证的本地配料）；`CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_p9` +
  `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9` + `SOL_LOFA_EQ_SUM_INANGLE_p9`（interior_angle1 ≡
  azim_in_fan ≡ azim-at-ivs 三点字典 + sol_local↔Σ_V interior_angle 重指数——这正是 W6c
  WSEWPCH 装配/FAN_PERIMETER 需要的换算层，经 `WRGCVDR_BIJ` 完成）。
- **不可依赖**：`NKEZBFC`/`NKEZBFC_PREP_p9`/`EJRCFJD_ALT2`(LA2:1589)/`NKEZBFC_PREP` 链仍为
  sorry；generic 支的 sol_local 非负性在 W6 收官前不可用作已证前提。
- **复用私件注意**：`p9_setSum_reindex`/`p9_setSum_congr` 为 private，跨文件消费请在消费侧
  自带同型（或等编排者拍板将 PackingAuto22 `setSumBijOn_p22` 提为公开）。

## 8. 环境与过程记录

- 全程 `/tmp/wsewpch-w5a/repo` 私有克隆（cp -c -R + git reset --hard），主仓只读未动。
- 迭代用 `lake env lean Kepler/Text/LocalAuto9.lean`（3 轮：+3 err → 修 2 处 → 0 err）；
  终验 locked `lake build`（锁脚本排队协议遵守，未清锁）自然退出 EXIT=0。
- 探针 `lean/ProbeLane.lean`（untracked，不交付）axioms 原文见 §1/§5。
