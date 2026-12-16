# la28-w8 — LA28 续波：EQ_IN_FF TW 三支 + 下游八支（CARD/DSV/IAS×2/TAUSTAR×2/LUNAR×2）

lane: `la28-w8`
base HEAD: `8a217767`（开工 `git rev-parse HEAD`；收工 `0baa7bc9`，`LocalAuto28.lean` 无人改动）
目标文件: `lean/Kepler/Text/LocalAuto28.lean`（施工副本 `/tmp/la28-w8/Work.lean`，6967 行）

## 一句话结论

闭 **11 件**：EQ_IN_FF TW 三支（`SUB` / `SUB_SYM` / `SUC`）、`CARD`、`DSV`、`INTERIOR_ANGLE_SAME` 两支、`TAUSTAR` 两支、`DEFORMATION_LUNAR_AFFINE_HULL` 两支；own-sorry **19 → 8**，11/11 公理面恰 `[propext, Classical.choice, Quot.sound]`；kit `+747 / −11`（删除面恰 11 条裸 `sorry`，无搬移、无 statement 改动）；`git apply --check -p1` @ `0baa7bc9` RC=0，patch 重放与 `Work.lean` 逐字节一致。**W7 的“第三条 mis-port”怀疑被证伪**：`V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28` 已真证明。剩余 8 条中 6 条被上游仍-sorry 的 giant 阻塞（CONVEX×2 ← MHAEYJN/ZLZTHIC；registry×4 ← IMJXPHR/ODXLSTC），2 条为冻结 mis-port。

## 闭件表（11 件，均 `..._p28`）

| # | 件名 | 证明一句 | axioms |
|---|---|---|---|
| 1 | `V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES` | 被看点是固定点 `w(l+k−1)`（≠v2、≠w(l+1)）；入星直套 W7 `w5cD6_eqInFF_in_p28` | 标准三 |
| 2 | `V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES` | 入边唯一：`(d,v1)∈deFF` 由边 `(v2,v1)` 给出；任意 `(a,v1)∈deFF` 经 `deFFmem`+`W_IN_BB_FUN_EQ` 归到 `i≡l`，而 `w(i+1)=v2` 支被 `hni`（`d≠v1`）排除；`epsilon_eq_of_unique` | 标准三 |
| 3 | `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES` | `v1=w(l+1)` 不动；出星保持，套 `w5cD6_eqInFF_out_p28`（需 `v1≠w(l+k−1)`，由 `k>3` 的模算术） | 标准三 |
| 4 | `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK` | 两侧边集基数都等于 `k`：私有 `w5cD6_card_ff_p28`（周期+`W_IN_BB_FUN_EQ` 得 `Fin k` 双射）+ `Nat.card_image_of_injOn` | 标准三 |
| 5 | `DSV_V3_DEFOR_EQ_MK` | 只有 `w l` 动；`hJ`+`Periodic2 s.J`+对称性排除受影的两条 `J`-边 `(l,l+1)`/`(l−1,l)`；`setSum` 逐项同值 | 标准三 |
| 6 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK` | `VV_SUC_EQ_RHO_NODE_PRIME_p35` 把两侧 `rhoNode1` 迭代折成 `w(i+l%k)` / 形变后同点，再套已闭 `..._AT_ALL_MK` | 标准三 |
| 7 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES` | 同上，套 TW 版 `..._AT_ALL_MK_TWO_CASES` | 标准三 |
| 8 | `TAUSTAR_V3_DEFOR_MK` | IAS + CARD + DSV + `SUM_AZIM_EQ_ANGLE_LE4_p35`（原/形变两次）+ 动点保范数（私有 `deforEval_p28`）逐项对齐 `tauFun` | 标准三 |
| 9 | `TAUSTAR_V3_DEFOR_MK_TWO_CASES` | 同 8（TW 的 `v1=w(l+1)`，HYPER 直接调用） | 标准三 |
| 10 | `DEFORMATION_LUNAR_AFFINE_HULL_MK` | `d∈affGt{0}{v1,w(l+1)}`（已闭 `V3_DEFOR_IN_AFF_GT_V1_MK`）；LA5 月球平面引理给 `rhoNode1/ivsRhoNode1 FF v2 ∈ aff{v2,v,w1}`，识别为 `w(l+1)`/`v1`；`affGt⊆span` + `Submodule.span_le` | 标准三 |
| 11 | `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES` | 同 10，TW 下邻居是 `v1=w(l+1)` 与 `w(l+k−1)` | 标准三 |

公理面原文见 `Evidence.md` §4（11 行全为 `[propext, Classical.choice, Quot.sound]`）。

## own-sorry base → work（逐条点名）

`grep -c '^\s*sorry\s*$'`：base **19** → work **8**（减少 11，恰为 11 个闭件）。

已闭（点名）：`V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28`、`V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28`、`V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28`、`CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28`、`DSV_V3_DEFOR_EQ_MK_p28`、`INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28`、`INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28`、`TAUSTAR_V3_DEFOR_MK_p28`、`TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28`、`DEFORMATION_LUNAR_AFFINE_HULL_MK_p28`、`DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28`。

剩余 8 条（逐条点名）：

1. `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` — **KNOWN MIS-PORT，冻结未碰**
2. `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28` — **KNOWN MIS-PORT，冻结未碰**
3. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28` — 阻塞（见 §4）
4. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` — 阻塞（见 §4）
5. `NUXCOEA_p28` — 阻塞（registry）
6. `NUXCOEAv2_p28` — 阻塞（registry）
7. `IMJXPHRv2_p28` — 阻塞（registry）
8. `ODXLSTCv2_p28` — 阻塞（registry）

## kit 删除面逐行核对

`git diff --stat`：`1 file changed, 747 insertions(+), 11 deletions(-)`。删除面**恰好 11 行**，逐行均为 `-  sorry`：

```
$ grep -c '^-  sorry$' kit.diff
11
```

- 无 statement/hyp 行改动；11 个闭件的签名逐字保留。
- 无注释删除：施工早期曾误删 `/-! ## Section 3: the TWO_CASES family ... -/`，收工前已恢复；最终 diff 中无该行删除。
- 其余改动均为新增：3 行 import（`LocalAuto35`/`LocalAuto37`/`Mathlib` 段）+ 8 条私有助件 + 11 段证明。

## 剩余面与 mis-port 复核结论

1. **冻结的两条 KNOWN MIS-PORT 维持原判**：
   - `V3_DEFOR_EQ_IN_FF_SUB_MK_p28`：statement 用**入边** `epPair` 在 `v1=w(l+k−1)`；该点不动，其入边唯一来自 `w(l+k−2)`，故真值应为 `w(l+k−2)`，而 statement 断言 `deform v1 = v1`。已闭的 `..._SUB_MK_SYM` 又给出入星保持，故 `t≠0` 时 `deform v1 = v1` 与被冻结式冲突。
   - `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES`：HOL 用**出边**（`rhoNode1`）在 `w(l+k−1)`，port 用 `epPair_p28`（入边），入边真值是 `w(l+k−2)`；逐字不可证。
2. **W7 的“第三条 mis-port”怀疑被证伪**：`V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28` 的 statement 是**入星保持**于固定点 `w(l+k−1)`（不是出星），且该点 `≠v2`、`≠w(l+1)`；本轮已真证明（闭件 #1，标准三）。因此不存在第三条 mis-port。附带地，`V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28`（TW 的 SUB）也是真命题：其 `epPair` 在 `v1`，而入边恰是移动边 `(v2,v1)`，真值是 `d`，与 HOL 一致。
3. **CONVEX×2 阻塞**：要证形变后三件组 `ConvexLocalFan`。文件内唯一可用的一般性结论是 `MHAEYJN_concl` / `ZLZTHIC_concl` 体系，但 `LocalAuto1.MHAEYJN_concl`（LA1:2232）、`LocalAuto37.MHAEYJN_p37`（LA37:4177）、`LocalAuto14.ZLZTHIC_p14`（LA14:4537）均仍是 `sorry`；`LocalAuto34.IMJXPHR_p34`/`LocalAuto31` 的 discharged 孪生也是 shim→sorried。纪律禁止消费仍-sorry 件，故本轮不动。
4. **registry×4 阻塞**：HOL `NUXCOEA` 证明调 `IMJXPHR` 并按 `‖w l‖=2` 分情况；Lean 侧 `IMJXPHRv2_p28` 本身是待证 statement，`LocalConcl.ODXLSTCv2_discharged` 只是 `IMJXPHRv2_p28` 的 shim（LA28 自身），没有可用的真证明。`NUXCOEAv2`/`IMJXPHRv2`/`ODXLSTCv2` 同源。均留作 LA29–33/IMJXPHR 巨件的下游。

## 预算自报

- 调用 ~118 次；墙钟 ~2h45m（22:47–23:32）；自有并发 ≤3（多数单进程 `nice -n 19 lake env lean`）。
- 仅 standalone lean：`nice -n 19 lake env lean /tmp/la28-w8/Work.lean`；另用 `--root=/tmp/la28-w8 -o` 产 olean 供公理探针。未跑 `lake build`、未跑 `auto_gate.sh`、未用官方地图仪器。
- 单次全文件编译 ~16–25s（`maxHeartbeats 5000000` 未改）；无新 sorry、无 sorry 搬移。

## 风险 / 请评审确认

1. **新增 3 行 import**（`Kepler.Text.LocalAuto35`、`Kepler.Text.LocalAuto37`）是本轮唯一的依赖图改动（非删除面）。复用理由：`SUM_AZIM_EQ_ANGLE_LE4_p35`、`VV_SUC_EQ_RHO_NODE_PRIME_p35`（IAS/TAUSTAR）与 `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（LUNAR 平面性）均为已证且公理面标准三的上游件；自证等价内容会引入数千行。若评审要求零 import 增量，需要把这三条定理的证明内联/重证。
2. **8 条新私有助件**（kit 增量，不参与公理面）：`w5cD6_setSum_congr_p28`、`w5cD6_v5apply_gen_p28`、`w5cD6_card_ff_p28`、`w5cD6_hedge_p28`、`w5cD6_ffSubDart_p28`、`w5cD6_clf2_p28`（LA1→LA2 桥，逐字自 LA37 私有 kit）、`w5cD6_rho_succ8_p28`、`w5cD6_pred8_p28`（后两条是为绕开声明顺序而复制的前置私助件）。
3. **主仓飞行**：开工 `8a217767` → 收工 `0baa7bc9`；期间他道 `lake build` 曾短暂移除 `LocalAuto34.olean`，已重试恢复；收工 `git apply --check -p1` RC=0。
4. **依赖面**：11 件只消费已闭件 + LA35/LA37/LA34 的已证定理（`HYPER_MM_COLLINEAR_p34`、`EYYPQDW_NORM_V3_V1_p17` 等），未触碰 LA34/LA37 任何 sorried twin；未消费 LA1 的 `MHAEYJN_concl`/`ZLZTHIC_concl`。
