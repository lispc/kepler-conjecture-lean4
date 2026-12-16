# Lane FCHKUGT-W4 交付报告 — FUEIMOV_3 原位真证

日期：2026-10-23　基线：`bef9abae`（ bef9abae75923a3fe6c58191ba4ede1a792ab3d7，树净）
施工文件：`Kepler/Text/PackingAuto18.lean`（唯一 tracked 改动文件）

## 1. 结果一句话

`FUEIMOV_3`（PA18 :5605 桩，HOL leaf_cell.hl:2977-3337）**原位真证完成**：
ke=3 引子（FUEIMOV_K + CC_KE_34）→ CC_CELL_CONVEX_HULL_INJ 极点集相等 →
MXI kit 剥层（MCELL_EXTREME_DIFF_V 两例试差 ⇒ mxi 相等；MCELL_V_INTER_EXTREME
两侧交 ⇒ setOfList ul = setOfList vl ⇒ 三点集相等）→ CC_CELL_EXTREME_CARD +
CARD4_ALL_DISTINCT 供三点两两不等 → 茎对二择（PAIR_EQ_EXPAND 仿 FUEIMOV_4 的
hpair 内联展开）→ 同序支逐坐标拼 ul = vl；交换支经 CELL3_NONDEG 双正
chiMsb + chi_msb_swap_01 反号排除。**零 sorry、零新增前提、零辅助引理**
（全部一次性内联，无新增 twin）。

## 2. 验收实测

- 构建（闸门同款，锁内串行）：
  `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.PackingAuto18`
  → **EXIT=0**，`Build completed successfully (8707 jobs)`，0 error（双格式 grep 均 0）。
  日志存本目录 `BUILD_LOG.txt`。
- 公理审计（构建后 olean 探针 `lake env lean /tmp/axprobe.lean`，输出存 `AXIOMS.txt`）：
  `'Kepler.Text.FUEIMOV_3' depends on axioms: [propext, Classical.choice, Quot.sound]`
  **= 标准三，无 sorryAx**。
- diff 统计（`diff /tmp 备份 vs 新文件`，非 git）：
  **+111 / −2**；被删 2 行 = `-- NEEDS (GIANT): leaf_cell.hl:3000-3114.`（纯注释行）
  + `  sorry`（bare 桩行）——均为白名单可删行；陈述行逐字冻结未动；
  新增 111 行 grep `sorry|admit|native_decide` = **0 命中**。
- 文件级 bare sorry 计数：**16 → 15**（符合预期；env-lean 15 条
  `declaration uses sorry` 警告逐一比对，无一是 FUEIMOV_3）。
- 施工前备份：`/tmp/origPackingAuto18.lean`（pristine bef9abae 版）。
- 隔离迭代：证明先在 /tmp/iter_fueimov3.lean（整文件副本）上零错误验证，
  再原位应用；应用后 `diff` 与已验证副本**逐字节一致**，之后未再改动——
  终验构建即最终态。

## 3. 三分类清单

| 类别 | 数量 | 明细 |
|---|---|---|
| 机械已填 | 1 | `FUEIMOV_3`（真证，见 §1） |
| 卡桥→显式 Prop 前提槽 | 0 | 本波范围只此一枚，且未卡桥，无需降级槽 |
| 疑似假陈述→SF 通道 | 0 | FUEIMOV_3 陈述与 HOL :3000-3114 同义无弱编码，未发现移植失真 |

## 4. 剩余 15 枚 bare sorry 地图（供下一波/W5，行号 = 本快照文件）

1589 `arc_derivative` / 1597 `arc_derivative2` / 1604 `arc_length2_increasing` /
1611 `arc_length1_increasing` / 1618 `YSSKQOY`（arclength 数值族）；
2095 `WEDGE_GE_ALMOST_DISJOINT`；2253 `PERMUTE_BARV3`；3183 `MCELL_EDGE_FIRST`
（BG lane 施工区）；4032 `AFFINE_DEPENDENT_EXPLICIT_4`；**7432 `FCHKUGT`（W5 本体）**；
7634 `IN_CONV0_IMP_AZIM_PI_ALT` / 7643 `AZIM_SPLIT_POINT` / 7651
`CLOSED_WEDGE_LT_PI` / 7657 `CLOSED_WEDGE_EQ_PI` / 7663 `CLOSED_WEDGE`
（闭楔族）。

## 5. 给 W5 的接口注记（FCHKUGT 本体四分支装配）

1. **消费面**：FCHKUGT（:7432）现可引 `FUEIMOV_3`（ke=3 支）与 `FUEIMOV_4`
   （ke=4 支 d）——两枚都已是标准三真证。按 waves 处方 W5：hA 集合相等改写
   （`affGt {u0,u1} {u2} = affGt {u0,u1} {u2'}` 由 ccA0 定义展开直接得）→
   CFFONNL 二择 → k=3 双支 → k=4 反证双支 → CC_CELL_NOT_COPLANAR_EXTREME
   （pp := u2 走 getD-3 方程支）→ X_IN_AFF_GT_X + AFF_GT_SUBSET_AFFINE_HULL 收口。
2. **FUEIMOV_3 的前提形状**（W5 在 k=3 支要拼出它）：
   `(hs)(hp)(hl1 : leaf V ul)(hl2 : leaf V vl)(h3 : ccKe V ul = 3)
    (hst : {ccUh V ul |.getD 0 0, .getD 1 0} = {ccUh V vl |.getD 0 0, .getD 1 0})
    (heq : ccCell V ul = ccCell V vl) → ul = vl`。
   注意 hst 是 **ccUh-getD 集形**；若 W5 手上是 `stem ul = stem vl` 形，先用
   `STEM_OF_LEAF`（:5371）+ `EL_CC_UH` 双向搬运。
3. **FUEIMOV_4 的结论形状**：`ccUh V vl = [getD 1, getD 0, getD 3, getD 2]`
   （交换序），前提 `stem ul = stem vl ∧ ccKe V ul = 4 ∧ ul ≠ vl`。
   LIST_OF_CC_UH 对位记账时注意其结论是 **getD 四元组**，与 FUEIMOV_4 的
   显式列表可直接 `rw` 对齐（W3 链尾补 `e1, e0, e2` 的坑已在其体内处理）。
4. **可白嫖的证明片段**（FUEIMOV_3 体内已验）：ke 对侧消去
   `FUEIMOV_K hs hp hl2 hl1 heq.symm + omega`（FUEIMOV_K 可换位实例化，
   heq 用 `.symm`）；mxi 剥层三连（hset4 → hmdiff → hmxi → hsl → htri）
   对 k=4 支若需 mxi 恒等可复用同构；pair 二择内联展开（hpair）在
   FUEIMOV_3/FUEIMOV_4 各有一份，且本文件 :5623 起有公开形
   `pa18c_pair_eq_cases`（private 但同文件 :7432 的 FCHKUGT 可直接引）。
5. **雷区沿用**：`exact hne h` 装配位用 `.elim`；rw 自动 rfl 收尾后别补 rfl；
   `Real.sqrt_lt'` 收显式 `hy`；`Set.mem_inter_iff` 点记法非法
   （用 `Set.mem_inter` 双前提蕴含形）；`ccUh V ul` 与
   `Classical.choose (cc_uh_exists …)` 不可 kabstract 互替，先 ascription。
6. **数行**：FCHKUGT 桩在 :7432（本快照），其 NEEDS 注记 =
   leaf_cell.hl:3432-3528（W5 处方 SCOUT §1.3 七步骨架）。
