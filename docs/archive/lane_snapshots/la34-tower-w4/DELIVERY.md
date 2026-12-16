# DELIVERY — 车道 `la34-tower-w4`（LA34 塔波 4：EDGE Route D + azim 薄层）

- 日期：2026-11-04 · 工作区：`/tmp/la34-tower-w4/` · 产物：`~/c17_backup/lane_snapshots/la34-tower-w4/`
- 基线：开工 HEAD `a59b9df4`，收工 HEAD `f05bc1e7`（他车道落库；`git show HEAD:lean/Kepler/Text/LocalAuto34.lean`
  与本车道 base `cmp` 静默，内容自 `e8fe3825`（W3）未变）。apply-check 在收工 HEAD 复跑 PASS。
- 纪律：零 `lake build` / 零 `auto_gate` / 零官方地图；全程 standalone `nice -n 19 lean`，自有并发 1；
  主仓本车道零 tracked 改动。

## 0. 一句话结论

W4 主目标 **EDGE 闭**（Route D 三层全部落地：锥系数证书 `1<α+β`、`‖v2−v3‖² ≤ t²K`、收尾恒等式与严格比较），
前置一亮后 **BLL_COM 顺收**（唯一硬前置即 EDGE），own-sorry **42 → 40**；两件 `#print axioms` 恰标准三。
azim 薄层的 **ivs 恒等三件已闭**（`rhoNode1 FF (w l)=w(l+1)` / `ivsRhoNode1` 与 `epPair`
`=w(l+k−1)`，`w5cC4_*` 私助件，公理面亦恰标准三）；azim 基座 1–2 件**未取**——它需要的
`aff_gt2_subset_aff_ge`/`properties_of_collinear4_points_fan` 在 Planarity，不在 LA34 的 3 行 import 闭包内，
按「不拉文件面」冻结留给 W5（工单见 §5，路线已按 HOL 原文钉死）。`kit-w4.diff` apply-check PASS @`f05bc1e7`，
+592/−2（删除面 = 恰 2 条 `sorry`），干净 base 上 apply 后与 `Work.lean` 逐字节一致。

## 1. EDGE（`DEFORMATION_V3_DEFOR_EDGE_p34`）：闭

证明形态 = W3 Route D 蓝图的完整落地；表示层全部改走 **V3 层 dot 桥接 kit**（不再对 `V3 = WithLp` 做
`ofLp` 匹配），`hd2` 按 W3 建议拆成独立私助件降心跳。

| 层 | 状态 | 本轮落地 |
|---|---|---|
| ① 锥系数证书 `1 < α+β` | **绿** | `haff` → `affGt_zero_pair_char_p34` 取 `v2 = α•v1 + β•W`（α,β>0）；点积展开得恒等式 `αD1+βD2 = αP+βQ−(2−α−β)X`（`e1,e2,hXeq`）；反设 `α+β≤1`，由 `P,Q ≤ (2h0)²`、`X ≥ 4`、`D1 ≥ 4`、`D2 > 4` 经 `w5cC4_cone_cert_p34`（Scratch 全绿证书）矛盾 |
| ② 平方距离界 `‖v2−v3‖² ≤ t²K` | **绿** | Lagrange 恒等式 `cross3 v1 (cross3 v1 v2) = (v1·v2)•v1 − x1•v2`（`w5cC4_cross3_lagrange_p34`）+ `v1⊥C`；`v2−v3 = (t/2x1)•v1 − ((1−r)/x1)•C`（`w5cC4_norm_and_dot_p34`）；`‖C‖² = x1·U0/4`；`(1−r)²U0 ≤ (U0−U)²/U0`（`w5cC4_sqrt_ratio_p34`）；`U0−U = 4Mt+t²`；`K = 1/(4x1) + (4|M|+1)²/(4x1U0)` |
| ③ 收尾恒等式 + 严格比较 | **绿** | `‖v3‖² = x2−t`（`EYYPQDW_NORMV3_p17`）→ `u·v2 = (t+‖u‖²)/2`（`w5cC4_u_dot_v2_p34`）；`u·v1 = t/2`（②的附带结论）；`β(‖v3−W‖²−‖v2−W‖²) = t(1−α−β)+‖u‖²`；由 `‖u‖² ≤ t²K` 与 `t < (α+β−1)/(2K)` 得负号，再 `norm_lt_of_sq_lt_p34` + `dist_eq_norm` 收口 |

**表示层修法（W3 建议的落实）**：新增 7 条 V3 层 dot 桥（`w5cC4_dot_add/sub/smul/comm_*_p34`）+ 范数件
（`normsq_smul/add_orth/normsq_double_cross`）+ `cross3` 桥，主证明里只出现 `⬝ᵥ` 与 V3 项，`ofLp` 只在
桥接件内部出现一次；`hd2` 拆成 `w5cC4_norm_and_dot_p34` / `w5cC4_u_dot_v2_p34` / `w5cC4_cone_cert_p34` /
`w5cC4_sqrt_ratio_p34` 四件，EDGE 单件在 Scratch（1M 心跳）即绿，装配后整文件 48 s（base 文件级 5M 不动）。

## 2. BLL_COM（`DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34`）：闭

HOL 三支，全部落地：

| 支 | 条件 | 闭法 |
|---|---|---|
| A | `l % k = (i+1) % k` | `w5cC4_suc_k_sub_p34` 得 `i ≡ l+k−1`，把 `ha_lt`（在 `l+k−1`）折回 `i`（`w` 与 `s.a` 的双周期折叠）；调 EDGE 得 `< dist v2 (w i)`，再 `BBs` 的 b-上界取 `≤` |
| B | `(l+1) % k = i % k` | 同一折叠得 `w i = v1`；`EYYPQDW_NORM_V3_V1_p17` 给 `‖v3−v1‖² = x6`，故 `dist v3 (w i) = dist v2 (w i)`（`Real.sqrt_sq` + `norm_sub_rev`）；`BBs` 的 b-上界收口 |
| C | 其余（`scsDiag k l i`） | 直接调已闭的 `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34`（`<` 升 `≤`） |

skolem 形 `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34` 沿用 base 中由 A 形的证明，未改，本轮复验公理面
（见 §4）。**未做** `_TWO_CASES` 支（见 §5）。

## 3. azim 薄层（W3 未取项）：ivs 恒等三件闭，基座未取

W3 交接指出 azim 基座的前置 = ivs 恒等薄层（HOL `CARD_V_EQ_SCS_K1`/`CVLF_LF_F`/
`ITER_CARD_MINUS1_EQ_IVS_RN1`/`VV_SUC_EQ_RHO_NODE_PRIME`）。本轮**不走** `kcs_clf2`/`localFan_p2` 桥
（LA34 的 3 行 import 闭包含不了 LocalAuto2/5），改用 LA34 自己的词汇表直接证：

- `w5cC4_rhoNode1_range_p34`：`rhoNode1 FF (w l) = w (l+1)`；
- `w5cC4_ivsRhoNode1_range_p34`：`ivsRhoNode1 FF (w l) = w (l+k−1)`；
- `w5cC4_epPair_range_p34`：`epPair_p34 FF (w l) = w (l+k−1)`（`epPair` 与 `ivsRhoNode1` 同义）。

证法：`ff_edge_index_p34` 把 `(a,b) ∈ FF` 拆成 `∃ i, w i = a ∧ w (i+1) = b`；再用 `w_inj_p34`
（MMs 的 residue 单射）把 `w i = w l`（或 `w (i+1) = w l`）折成 residue 等式，`res_succ_congr_p34`/
`res_succ_shift_p34` 给出 `i ≡ l`（或 `i ≡ l+k−1`），最后 `modFold_p34` 折回目标顶点；
`epsilon_eq_of_p34` 从「唯一见证 + 存在见证」得 epsilon 等式。三件均 `#print axioms` 恰标准三。

**azim 基座（8 件 V1/V1_V1/AT_*）未取**：读完 HOL `IMJXPHR.hl:2535` 的实际证法后确认其最后一跳是
`Planarity.aff_gt2_subset_aff_ge`（配 `properties_of_collinear4_points_fan` 去掉两个非共线前提）——
该 lemma 及其依赖（`aff_gt_1_2`, `affsign_extract3`, `azim_eq_0_or_pi_of_coplanar`, `mem_affineSpan_of_combo`, …）
全部只在 `Kepler/Text/Planarity.lean`，不在 LA34 import 闭包；port 面远大于本波「薄层」，按纪律不拉文件面、
不 2-strike 硬试。W5 工单已把它钉成下一步（§5.1）。

## 4. 闭件表 / 公理面

| # | 件 | 状态 | 公理面 |
|---:|---|---|---|
| 1 | `DEFORMATION_V3_DEFOR_EDGE_p34` | **闭** | 恰标准三 |
| 2 | `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34` | **闭** | 恰标准三 |
| 3 | `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34`（base 已有证明，复验） | 闭 | 恰标准三 |
| 4 | `w5cC4_rhoNode1_range_p34`（private，ivs 薄层） | **闭** | 恰标准三 |
| 5 | `w5cC4_ivsRhoNode1_range_p34`（private） | **闭** | 恰标准三 |
| 6 | `w5cC4_epPair_range_p34`（private） | **闭** | 恰标准三 |

公理面原文（`logs/ax_all.log`）：

```
'Kepler.Text.DEFORMATION_V3_DEFOR_EDGE_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.WorkProbe.0.Kepler.Text.w5cC4_rhoNode1_range_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.WorkProbe.0.Kepler.Text.w5cC4_ivsRhoNode1_range_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.WorkProbe.0.Kepler.Text.w5cC4_epPair_range_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. W5 工单（建议）

1. **azim 基座（最高价值）**：两条路二选一：
   (a) 在 lane merge 点把 `Kepler.Text.Planarity` 加进 import（若 merge 面允许，最省）；
   (b) 在 LA34 里 port 迷你 kit：`aff_gt2_subset_aff_ge` + `properties_of_collinear4_points_fan`
       （连带 `aff_gt_1_2`/`affsign_extract3`/`azim_eq_0_or_pi_of_coplanar`/`mem_affineSpan_of_combo`，
       约 300–500 行）。
   拿到后按 HOL `IMJXPHR.hl:2535` 逐句装配：`DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ` 取 e（避开 w-range）→
   `V3_DEFOR_IN_AFF_GT` 取 e'（`v3(t) ∈ affGt{0}{v1,W}`）→ `e1 = min e e'/2` → `V3_DEFOR_EQ_IN_FF_SYM` +
   `V3_DEFOR_RHO_NODE` → 本轮三条 ivs 恒等把 `rho/ep` 折成 `v1`/`W` → `aff_gt2_subset_aff_ge` 给 LHS=π，
   RHS 由 `haz`（`w(l+1)=v1`, `w(l+k−1)=W`）给 π。8 件基座是同一骨架的 `_V1`/`AT_*` 变体。
2. **`_TWO_CASES` 的 EDGE/BLL（次高价值，纯标签换位）**：`DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34`
   （`hlk : w (l+k−1) = v1`，`hmod : (l+1)%k = i%k`）可复用本轮 Route D 全文：
   - 锥表示方向 `v1 := w(l+k−1)`、另一邻居 `U := w(l+1)`（`haff` 的集合换序）；
   - `D1 = ‖v2−v1‖² ≥ 4` 用 `s.a l (l+k−1) ≥ 2`；`D2 = ‖v2−U‖² > 4` 用 `ha_lt`（`hmod` 折成 `w i = U`）；
   - 收尾恒等式自动落在 β 方向 `U`（即 `w i`），与目标一致。
   预计只需把本轮 EDGE 证明的 `hl1`→`hlk`、`w(l+1)`↔`w(l+k−1)` 角色互换（约 250 行，1–2 轮编译）。
   BLL_TWO_CASES 同理（A 支调 TWO_CASES EDGE）。
3. 其余 azim 大件（`DEFORMATION_INTERIOR_ANGLE1_*`、`DEFORMATION_LUNAR_AFFINE_HULL_*`、
   `TAUSTAR_V3_DEFOR`、`IMJXPHR`）在基座闭合后按 scout 表推进。

## 6. 验收清单（全部实测）

| 项 | 结果 |
|---|---|
| `git apply --check kit-w4.diff` @ 收工 HEAD `f05bc1e7` | **PASS** |
| 干净 base apply 后 vs `Work.lean` | **逐字节一致**（`cmp` 静默） |
| 陈述冻结 | 公开 `theorem`/`def` 行逐行同；仅新增 22 条 `private theorem w5cC4_*` |
| import 面 | 3 行不变（LocalAuto1 / LocalAuto17 / Mathlib） |
| 新增公开声明 | **0** |
| diff 规模 | +592 / −2（删除面恰 2 条 `sorry`；新增行 0 sorry） |
| `Work.lean` 编译 | RC=0，0 error（`logs/w3.log`；48 s） |
| `WorkProbe.lean` | RC=0，6 条 #print axioms 全标准三（`logs/ax_all.log`） |
| own-sorry | base **42** → `Work.lean` **40** |
| sha256 `kit-w4.diff` | `bb67058edb73fa2ed314c89fecb5226a5bcc0e2cd311e4a373c03e8e5dad38b3` |
| sha256 `Work.lean` | `dd8c75025db89d5bcda06f68e8025968b1d0d4bf978431e2cdc7f19a0d061fa1` |
| sha256 `base.lean` | `37ac3f81f5e0a8c4de9df1a953872c2624a8963a5a95e45bf74fb1d706129aa2`（= W3 sha） |
| 主仓 tracked（本车道） | **零改动**；`git status --porcelain` 仅他车道文件（`M AzimBridge.lean` / `M LocalAuto37.lean`）；LocalAuto34 零 diff |
| HEAD 漂移 | `a59b9df4` → `f05bc1e7`；`git show HEAD:…LocalAuto34.lean` 与 base `cmp` 静默 |

## 7. 预算自报

- 工具调用 ~88 / 上限 120；墙钟 ~35 min / 上限 3 h。
- standalone lean ~16 次（Scratch 7 轮 + Work 3 轮 + probe 3 轮 + 其余）；全部 `nice -n 19`，自有并发 1。
- 零 `lake build`、零 `auto_gate`、零官方地图；主仓 `.lake` 未写（只用既有 olean 读）。

## 8. 风险 / 诚实边界

1. **azim 基座未取**：ivs 薄层已闭，但基座的最后一跳依赖 Planarity 的 `aff_gt2_subset_aff_ge`
   （不在 3 行 import 闭包），本波未 port；W5 工单给出两条可行路线与 HOL 逐句骨架。
2. **`_TWO_CASES` 未做**：EDGE/BLL 的 twin 仍在 40 中；§5.2 给出纯标签换位配方，但未实测。
3. EDGE/BLL 证明依赖同文件既有 private 件（`upsX_pos_nc_p34`、`norm_lt_of_sq_lt_p34`、`w_inj_p34`、
   `ff_edge_index_p34`、`epsilon_eq_of_p34`），均在插入点之前，文件内自洽；kit 的 apply-check 已在
   收工 HEAD 复跑。
4. 公理面为 standalone `#print axioms`（内核口径），非 `lake build`；本车道不对 e2e/K_REACH/ORPHANS 做承诺。
