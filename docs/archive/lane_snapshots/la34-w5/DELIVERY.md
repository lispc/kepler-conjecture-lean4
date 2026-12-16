# DELIVERY — 车道 `la34-w5`（LA34：azim 基座 2 件 + `_TWO_CASES` 距离链 6 件 + RHO_FUN）

- 日期：2026-11-04 · 工作区：`/tmp/la34-w5/` · 产物：`~/c17_backup/lane_snapshots/la34-w5/`
- 基线：开工 HEAD `b8e64e18`；交付时 HEAD `9700cf51`（他车道推进）。
- `git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 与 base `cmp` 静默（内容自 W4 落库未变）。

## 0. 一句话结论

**9 件闭**（8 公开 + 6 新 private 助件中的 0 公开声明）：azim 基座 **V1 + V1_V1**（HOL
`IMJXPHR.hl:2535/2633`）按 W4 工单 §5.1 的 HOL 骨架落地；`_TWO_CASES` 距离链
**EDGE / A / A_SUC / B_SUC / 2 / BLL_COM 六件全绿**（W4 工单 §5.2 的标签换位配方实测成立）；
另顺收 `RHO_FUN_DEFORMATION_V3_DEFOR`（`rhoFun` 严格单调 + 变形范数恒等）。
**own-sorry 40 → 31**，9 件 `#print axioms` 全恰 `[propext, Classical.choice, Quot.sound]`
（即未消费任何仍 sorry 的件）。**import 面零改动**：W4 工单担心的
`Planarity.aff_gt2_subset_aff_ge` / `properties_of_collinear4_points_fan` 其实**已在 LA34
的传递闭包里**（见 §3），路线 (a)/(b) 都不必要。`kit.diff` apply-check PASS @`9700cf51`，
干净 base 上 apply 后与 `Work.lean` **逐字节一致**。

## 1. 闭件表

| # | 件 | 证明一句 | axioms |
|---:|---|---|---|
| 1 | `DEFORMATION_AZIM_V3_DEFOR_V1_p34` | `NOT_IN_V_COM_EQ` 取 e → `V3_DEFOR_IN_AFF_GT` 取 e′ → e1=min(e,e′)/2 → `SYM`+`RHO_NODE` 折恒等 → W4 三条 ivs 恒等把 rho/ep 折成 `w(l+1)/w(l+k-1)` → `aff_gt2_subset_aff_ge` 给 π | 恰标准三 |
| 2 | `DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34` | 同上，全用 `_V1` 工具箱（`NOT_IN_V_COM_EQ_V1` / `IN_AFF_GT_V1` / `SYM_V1` / `RHO_NODE_V1`），区间 `-e<t<e` | 恰标准三 |
| 3 | `DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34` | Route D 全文的标签换位（`v1:=w(l+k-1)`、另一邻居 `U:=w(l+1)`；`D1` 用 `s.a l (l+k-1)≥2`，`D2` 用 `ha_lt` 经 `hmod` 折成 `w i=U`） | 恰标准三 |
| 4 | `DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34` | `∃e` + `EXISTS_SMALL_LE_CONST`（连续性把 `s.a l j < dist v2 (w j)` 保持到小 t） | 恰标准三 |
| 5 | `DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES_p34` | 同 4（`hbound` 换 `(l+1)` 分量）；删除 base 里「NEEDS: HYPER_MM_COLLINEAR 仍 sorried」的过时注释 | 恰标准三 |
| 6 | `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES_p34` | `dist v2 (w i) ≤ 4h0 < s.b l i`（三角不等式 + ballAnnulus）→ `EXISTS_SMALL_LT_CONST` | 恰标准三 |
| 7 | `DEFORMATION_DIST_LE_2_TWO_CASES_p34` | 由 `hmod` 折 residue 得 `i≠l`，`s.a (i%k) (l%k) ≥ 2` 折叠回 `s.a l i` → `EXISTS_SMALL_LE_CONST`（2 < dist） | 恰标准三 |
| 8 | `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34` | 三支：`(l+1)%k=i%k`→#3 + b-上界；`(l+k-1)%k=i%k`→`EYYPQDW_NORM_V3_V1` 得 `dist v3 v1=dist v2 v1`；其余→`scsDiag` + #6 | 恰标准三 |
| 9 | `RHO_FUN_DEFORMATION_V3_DEFOR_p34` | `EYYPQDW_NORMV3` 给 `‖v3(t)‖²=x2-t` → `‖v3‖=√(x2-t)<√x2=‖v2‖` → `rhoFun` 严格增（系数 `(1/(2h0-2))(1/π)sol0>0`） | 恰标准三 |

新增 private 助件（6 条，零新增公开声明）：
`w5cC5_affGt_pair_swap_p34`（`affGt` 对目标二元集换序）、`w5cC5_collinear3_zero_swap`、
`w5cC5_disjoint_zero_pair_p34`（`¬Collinear3 0 a b → Disjoint {0} {a,b}`）、
`w5cC5_hyper_mm_collinear_tc_p34`（`HYPER_MM_COLLINEAR` 的 `_TWO_CASES` 孪生：邻居边取
`{w l, w(l+k-1)}`，走 `w(l+k)=w l` 的周期见证）、`w5cC5_sol0_pos`（`sol0=3·arccos(1/3)−π>0`）、
`w5cC5_rhoFun_lt`（`rhoFun` 严格增）。六件公理面亦恰标准三。

## 2. own-sorry base → work 逐条点名

base **40**（`grep -c '^  sorry$'`）→ work **31**（同法；`declaration uses sorry` 警告数亦 31）。
被闭的 9 条（逐条点名，均在 base 的 40 内）：

1. `DEFORMATION_AZIM_V3_DEFOR_V1_p34`（base L3644）
2. `DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34`（base L3666）
3. `DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34`（base L4489）
4. `DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34`（base L4373）
5. `DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES_p34`（base L4391，另删 5 行过时注释）
6. `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES_p34`（base L4459）
7. `DEFORMATION_DIST_LE_2_TWO_CASES_p34`（base L4474）
8. `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34`（base L4507）
9. `RHO_FUN_DEFORMATION_V3_DEFOR_p34`（base L4302）

其余 31 条 sorry **一字未动**（无搬移、无新增）。

## 3. import / 迷你 kit 的决策与无环论证

**决策：都不做 —— import 面零改动。**

W4 的判断「Planarity 不在 LA34 的 3 行 import 闭包」只对**直接** import 行成立；**传递**闭包
里早就有它。实测链（源级 BFS，100 个 module）：

```
LocalAuto34 → LocalAuto17 → LocalAuto1 → SphereKit → PackingAuto5 → PackingAuto2
  → Polytope → ConformingDefs → PlanarityComponent → PlanarityAngle → PlanarityNotCut → Planarity
```

无环论证：(i) `Kepler.Text.Planarity` 自身闭包只有 21 个 module，不含 `LocalAuto34`/`LocalConcl`；
(ii) 方向是 `Planarity` 在上游，LA34 在下游，仓库既有 olean 全量可编译即证 DAG 成立；
(iii) 实证：只 `import Kepler.Text.LocalAuto1 + LocalAuto17` 的探针直接
`#check @Kepler.Text.aff_gt2_subset_aff_ge` / `#check @Kepler.Text.properties_of_collinear4_points_fan`
成功，且 `#print axioms` 两者都恰标准三（`logs/probe0` 见 Evidence §3）。

故 W4 工单的 (a) 加 import、(b) port 迷你 kit（300–500 行）**都未采用**：省下整块文件面与移植量。
另：两件 azim 的最后一跳形态确为
`aff_gt2_subset_aff_ge hdis hncu hncv hmem`（`hmem` 来自 `V3_DEFOR_IN_AFF_GT`，
`hncu/hncv` 来自 `properties_of_collinear4_points_fan`），与 HOL `IMJXPHR.hl:2535` 末尾逐句对齐。

对 `_TWO_CASES` 距离链，唯一“新 kit”是 1 条 `w5cC5_hyper_mm_collinear_tc_p34`
（base 的 `HYPER_MM_COLLINEAR_p34` 把邻居硬写成 `w(l+1)`，换位后需 `w(l+k-1)` 版本；
30 行，走 `w(l+k-1)` 的 range 见证 + `w(l+k)=w l`）；未拉任何新文件面。

## 4. kit 删除面逐行核对

`grep '^-' kit.diff | grep -v '^---'` 全量（14 行，无其他删除）：

```
9 × "-  sorry"                       ← 恰 9 条被闭件的 sorry 行
1 × "-  -- NEEDS: the `MMs`-collinearity kit (HYPER_MM_COLLINEAR, still sorried):"
1 × "-  -- the profile is continuous and strict at `t = 0`, but the strictness"
1 × "-  -- `s.a l j < dist v2 (w j)` only feeds `v3DeforV1` machinery after"
1 × "-  -- `¬Collinear {0, v1, v2}` is available, which this per-index lemma's"
1 × "-  -- hypotheses do not (yet) provide."
```

后 5 行是 `A_SUC_TWO_CASES` 上方那段**已被证伪**的过时注释（`HYPER_MM_COLLINEAR_p34` 在本
base 里已是证明态，故 “still sorried” 与 “hypotheses do not provide” 都不再成立），按纪律
「被闭件的 sorry 行与过时注释」允许删除。

**statement 冻结**：全部 `theorem` 行、`def` 行、`import` 行、`set_option` 行零改动
（删除面之外无差异）；新增仅 6 条 `private theorem w5cC5_*` + 9 段证明体。
diff 规模 **+628 / −14**（`kit.diff` 728 行；`Work.lean` 5833 = base 5219 + 614 净增）。

## 5. 预算自报

- 工具调用 ~82 / 上限 120；墙钟 ~2 h / 上限 3 h（含 packaging）。
- standalone `lake env lean` 共 **15** 次：Work 9 轮（含 1 轮因 SIGPIPE 截断日志而无效，
  已改用全量重定向）、WorkProbe 2 轮、Scratch 4 轮（RHO_FUN 由 4 轮 Scratch 先验后一次装配）。
- 全部 `nice -n 19`，自有并发 1；零 `lake build`、零 `auto_gate`、零官方地图仪器；
  主仓 tracked/untracked **零改动**。

## 6. 风险 / 诚实边界

1. **azim 的 8 个 `AT_*` 件仍 sorry**（`AT_V1(_V1)`、`AT_W(_V1)`、`AT_V_ANY(_V1)`、
   `AT_ALL(_V1)`）。它们的 HOL 证明（`IMJXPHR.hl:3291` 等）用
   `Polar_fan.AZIM_SAME_WITHIN_AFF_GE_ALT` + `Local_lemmas.IVS_RHO_NODE1_DETE`；前者的 Lean
   版在 `Kepler/Text/LocalAuto7.lean:884`，**不在 LA34 闭包**，且连带
   `p7w_affGe_pair_extract`/`azim_compl`/`azim_eq_azim_iff_alt` 一族，属「拉文件面」决策，
   本波按纪律未做。W6 若允许 `import Kepler.Text.LocalAuto7`（无环：LA34 ∉ 其闭包，待验），
   这 8 件是最高价值入口；否则需 port 该族（远大于本波规模）。
2. 公理面为 standalone `#print axioms`（内核口径），非 `lake build`；本车道不对
   e2e/K_REACH/ORPHANS 做承诺。
3. `RHO_FUN_DEFORMATION` 用了 `UPS_X_POS_SEG_p34`（已证）与 `EYYPQDW_NORMV3_p17`
   （LocalAuto17 已证）；`sol0>0` 是本地新证的 `arccos` 单调性小件，未复用 LocalAuto19
   （不在闭包）。
4. 单件验证口径：`Work.lean` 整文件 RC=0、0 error、31 条 sorry 警告；`WorkProbe.lean`
   （= Work + `#print axioms`）RC=0、15 条公理面全标准三。
