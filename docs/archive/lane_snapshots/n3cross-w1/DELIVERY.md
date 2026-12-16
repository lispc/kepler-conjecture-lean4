# DELIVERY — n3cross-w1：`coplanar_cross_reduction_p18` 真证

- 车道：n3cross-w1（2026-11-13 晚）
- 目标：`Kepler.Text.coplanar_cross_reduction_p18`（LA18 原 784-790；**施工后移至
  w4sg 工具包之后、现 LA18:1152-1279**——陈述逐字未动，仅声明位置后移，理由见
  「声明位置」节）
- 结果：**真证完成，全部硬闸通过**。IUNBUIG_p18 的第二条腿（腿一 vv_split 已落
  `ffc849da`，由 LA38 车道负责；腿三 N2 = deform_planar_p21 不动）。

## 1. HOL 出处与证明路线

- HOL：`coplanar_cross_reduction`（`reference/flyspeck/text_formalization/local/IUNBUIG.hl:477-660`；
  Lean 侧工作副本 `lean/scripts/local/IUNBUIG.hl:477-660`）。
- HOL 结构（486-660 行）：
  1. 共面假设经 `AZIM_COND_FOR_COPLANAR` 改写成方位角二分
     `azim 0 (v i) (v (i+1)) (v (i+2)) = 0 ∨ π`（494-496）；
  2. **azim = 0 分支**（552-571）：`EGHNAVX_SCS` 第 4 结（q=2, j=2）给
     `v(i+2) ∈ aff_gt {0, v i} {v (i+1)}`，`COLL_AFF_GT_2_1` 写成
     `t1 % v i + t2 % v(i+1)`（t1, t2 > 0），叉乘展开后归结为
     `t2 * ((v(i+1) cross v i) dot (v(i+1) cross v i)) > 0`（564-571）。
  3. **azim = π 分支**（572-659）：单调性（EGHNAVX 结 3）+ π 上界（结 2）得
     `azim 0 (v i) (v (i+1)) (v (i+k-1)) = π`；结 5（q=2）给所有
     `v (i+d) (2 ≤ d < k) ∈ aff_gt {0, v i} {v (i+k-1)}`；d=1 由
     `AFFINE_HULL_3_GENERATED`（polar_fan.hl:46：`s ⊆ hull{u,v,w} ∧ ~collinear s
     ⇒ hull{u,v,w} = hull s`）+ 共面假设把 `v (i+1)` 拉进
     `hull {0, v i, v (i+k-1)}`；于是 `V ⊆ hull {0, v i, v (i+k-1)}`，与
     `FEKTYIY`（`~coplanar {0} ∪ V`）矛盾。
- Lean 施工：**没有**重建 AFFINE_HULL_3_GENERATED——兄弟件
  `coplanar_aff_gt_simple_p18`（LA18:1281+，k4cprep-w2 已真证）的 π 分支与本件
  逐行同构，直接复用其 FEKTYIY 矛盾块（w4sg_periodic_shift /
  w4sg_azim_pi_mem / w4sg_affGt_pair_mem3 / w4sg_mem_affineSpan3）；azim=0 分支
  用 `affGt_pair_iff`（Geom/Aff.lean:82，即 COLL_AFF_GT_2_1 形状）+
  三个 5 行私有 cross3 小件（n3cr_cross3_add_left / smul_left / self）做点积
  计算。共面→span（`w4sg_coplanar_mem_span_p18`）与二分
  （`w4sg_azim_plane_p18`，LA18 自注的 AZIM_COND_FOR_COPLANAR consumption
  shape）把 HOL 第 1 步原样落地。
- HOL 行段对应：494-552 ↔ 本证 `obtain ⟨μ,ν,hμν⟩` + `rcases
  w4sg_azim_plane_p18 …`；552-571 ↔ case azim=0 的 `E4 2 2` + `affGt_pair_iff`
  + cross/dot 计算；572-582 ↔ `hge`/`hreq`（E3/E2）；583-659 ↔ FEKTYIY 矛盾块。
- `EGHNAVX_SCS_p18`（LA18:751，k4cprep-w2 已真证）直接以 `hgen : scsGeneric v`
  消费，无需兄弟件的 `hcol` 假设；`¬Collinear3 0 (v i) (v (i+k-1))`
  由 `PROPERTIES_GENERIC_LOCAL_FAN_p9`（LA9:1832）+ `hneIK`（azim 自角=0 ≠ π）
  推出——这是与兄弟件的唯一实质差异（兄弟用 hcol，本件用 generic 路线）。

## 2. 声明位置（diff 说明）

原块（docstring + 陈述 + sorry + DISCHARGES 注，共 10 行）删除，同字节陈述
（连 docstring 原句）在 w4sg 私有工具包之后重建，前置 3 个私有 cross3 小件。
原因：w4sg_*（w4sg_azim_plane / bbs_fan / affGt_pair_mem3 / azim_pi_mem /
periodic_shift / coplanar_mem_span 等）全部声明在原位（784）**之后**，
Lean 禁止前向引用；w4sg_azim_plane_p18 自身即被原位区消费证明，无法整体上移。
陈述逐字未改（SF 通道未动）。删除面 = 旧块（含唯一 `sorry` 行）+ FILE MAP
8 行注释（同步刷新，见 §5）。`git apply --stat`：156 insertions(+), 18
deletions(−)。

## 3. 闸验（全部实测，原始输出在 orch/）

| 步骤 | 结果 |
|---|---|
| 直编工作区 LA18 | RC=0，0 error（logs/compile5.log；13.5 s，全池热） |
| in-file sorry 告警 | 3 个 = deform_pent_exists / azim5_reduction / IUNBUIG（4→3） |
| olean 装池（备份旧 olean → orch/bak/） | compile rc=0（orch/compile_olean.log） |
| 探针 `#print axioms Kepler.Text.coplanar_cross_reduction_p18` | `[propext, Classical.choice, Quot.sound]`——恰标准三，零 sorryAx（orch/probe.log） |
| 同探针 `#print axioms IUNBUIG_p18` | `[propext, sorryAx, Classical.choice, Quot.sound]`（本体仍 sorry，预期） |
| 根面探针 `#print axioms Kepler.the_kepler_conjecture_e2e` | md5 = `246e952cde4498a802ca0aabe6842d79`，逐字节同（orch/rootprobe.md5） |
| 主仓 tracked 面 | `git status` 干净（探针临时文件已删） |
| patch.diff | `git apply --check` OK（主仓根） |

注：闸脚本 `orch_gate.sh`（快照根）含 PPID=1 自杀守卫 + guard_wait。

## 4. 修法要点（给后续工单）

- `Coplanar` 读法：本文件内 `Coplanar`（`open Kepler.Geom` 下）= Geom 存在形
  （`∃ a b c, s ⊆ affineSpan {a,b,c}`），与 Mathlib `Coplanar ℝ` 无关；消费方
  `IUNBUIG_p18` 将来引用时形状匹配。
- **V3 的 `x ⬝ᵥ y` 是 `Matrix.dotProduct` 经 `WithLp.ofLp` 强制的**（不是
  `inner` 记法）：`rw` 匹配对 ofLp/smul 的语法位置敏感。修法：先 `show` 到
  Pi 层（`c1 • (X : Fin 3 → ℝ)`，与 `(c1 • X).ofLp` defeq），再
  `rw [dotProduct_smul, smul_eq_mul]`。三个 n3cr_cross3_* 小件即此问题的
  封装，后续车道可直接复制。
- `cross3 ≠ 0 ↔ ¬Collinear3 0 · ·` 走 `COLLINEAR_CROSS_0`（LA5:462）+ 集合
  交换（`{0,a,b} = {0,b,a}` by ext+tauto）。
- 剩余 LA18 in-file 3  sorry：deform_pent_exists_p18（LA18:644 区）、
  azim5_reduction_p18（1740 区）、IUNBUIG_p18（1831 区）。IUNBUIG 现只差
  N1（vv_split_azim_generic）与 N2（deform_planar_p21）两腿 + 主估计链。

## 5. 其他

- FILE MAP（LA18 头部）同步刷新：Section B sorry giants 清单更新为
  deform_pent_exists / azim5_reduction / IUNBUIG 三件，并登记 2026-11-13
  三个车道（k4cprep-w2 / k4c5m2-w1 / n3cross-w1）的已真证件。原清单含
  23c16896 已证三件的陈旧条目，一并修正（纯注释）。
- 删除面 grep `^-.*sorry` 命中 2 行：真实 `sorry` 行 + FILE MAP 注释行
  ``azim_dih_y_p18`, `azim5_reduction_p18`, `IUNBUIG_p18` (sorry``——后者
  是注释重排，非删债。

## 6. ERRATA / STOPPED

无。任务完成，无阻断、无止损、无未决项。
