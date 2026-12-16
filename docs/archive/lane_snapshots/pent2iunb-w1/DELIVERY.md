# DELIVERY — pent2iunb-w1（LA18 双件：deform_pent_exists_p18 + azim5_reduction_p18 真证）

- 车道：pent2iunb-w1（2026-11-13 夜）
- 基线 HEAD：`6765e656`（开工时）；交付时 HEAD `d0639252`（他人两笔均不动 LA18，
  `git apply --check` PASS 于最新 HEAD）
- 状态：**双件真证、闸面全绿**（直编 RC=0 / 0 error / in-file sorry 3→1）；
  IUNBUIG_p18 未闭（路线全测绘，唯一硬卡点 he1a 已破解，见 §5 交接）

## 0. 与工单字面的一处冲突及处置（请编排者复核）

工单写「LA18 内部现 3 债：本双件 + 1 件在案（不动）」，第三债 = `azim5_reduction_p18`。
但 IUNBUIG_p18 的 DISCHARGES 注记（文件自载）明确列 azim5_reduction_p18 为其输入，
且 HOL `IUNBUIG.hl:1702` 直接 `INTRO_TAC azim5_reduction` —— **不证 azim5 则 IUNBUIG
的任何证法都带 sorryAx**，与本车道探针纪律（每闭件恰 `[propext, Classical.choice,
Quot.sound]`）正面冲突。处置：**探针规则优先**，azim5 一并真证，删除面恰 =
被真证的声明（2 sorry + 7 行注释，见 patch）。若编排者本意不同，可整体拒收本 patch。

## 1. 交付件与机器证据

| 件 | 位置 | 探针（logs/probe_final.log 原文） |
|---|---|---|
| `deform_pent_exists_p18` | LA18（原 644 区） | `[propext, Classical.choice, Quot.sound]` ✓ |
| `azim5_reduction_p18` | LA18（原 1740 区） | `[propext, Classical.choice, Quot.sound]` ✓ |
| `IUNBUIG_p18` | 不动 | `[propext, sorryAx, Classical.choice, Quot.sound]`（原状） |

- 直编：`lean -R <wt> -o … LocalAuto18.olean`（单 lean，guard 通过）**RC=0 / error 0 /
  in-file sorry 恰 1**（logs/compile_final.log:81 = IUNBUIG）。
- patch：`LA18 +541/−9`；`git apply --check` @d0639252 PASS；删除面 grep `^-` =
  2 个 `sorry` 行 + 7 行 FILE MAP/DISCHARGES 注释，零声明删除。
- 根面：主池 `.lake` 全程零触碰（探针走 /tmp 侧 -R 根），根面 md5 与基线必同
  （编排者装池后自验 `246e952c…` 口径）。
- 两个私有小件（pent2iunb_triple/dot_comm，cross-triple 循环恒等式 + 点积交换，
  各 2 行）插在 deform_pent 之前。

## 2. deform_pent_exists_p18（HOL IUNBUIG.hl:269-333，65 行 → Lean ~110 行）

按 HOL 的共面性二分（HOL 用 `(?f. a ==> P f) <=> (a ==> ?f. P f)` 把前提推进存在量词，
Lean 侧直接 `rcases Classical.em`）：
- **非共面支**：`deform_684_pent_exists_p21`（LA21:1199，真证）。需自证的新事实只有
  `0 < v₁ ⬝ᵥ cross3 v₂ v₀`：HOL 走 JBDNJJB+re_eqvl（IUNBUIG.hl:305-310）；
  Lean 侧改走 `SIN_AZIM_MUTUAL_CROSS`（LA7，sin↔cross 点积符号五联 iff，在 LA18 锥内）
  + `sin_azim_pos_p21` + `AZIM_COND_FOR_COPLANAR`：azim=0 或 π 都会共面，与
  `¬Coplanar {0,v₀,v₁,v₂}`（case 假设）矛盾 ⟹ 0 < azim < π ⟹ sin > 0 ⟹ 点积 > 0。
  点积的 cross-triple 换位（`(cross3 u v)⬝ᵥ w = u ⬝ᵥ cross3 v w`）= 新私件
  `pent2iunb_triple`（Mathlib `triple_product_permutation` 直译）。
- **共面支**：`deform_planar_exists_p21`（LA21:2339，债已清）取 g₀₁ = g₀₂ = 0。
  缺的第 7 条 `dist (f v₂ t) (f v₁ t) = dist v₂ v₁` 由在案的
  `planar_deform_dist_p18`（k4c5m2-w1 真证）补；`v₀ ≠ 0` 由
  `¬Coplanar {0,v₀,v₂,v₃}` + `coplanar_triple` 得；`v₁ ≠ v₂` 由 `¬Collinear3` +
  `collinear_pair` 得。g₀₁ t = 0 的消解用 `simp`。

## 3. azim5_reduction_p18（HOL IUNBUIG.hl:1106-1450，345 行 → Lean ~430 行）

按 HOL 结构落地，全部输入已证在树：
- **三件加法律**（C1-C3）= `vv_split_azim_generic_p22`（LA22:2685，真证）×5 次实例化
  + `periodic_mod_p18` 处理 v5..v8 = v0..v3。
- **generic 非共线** `hcol` = `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（LA14:4277）+
  `hgen`（defeq `Generic`）；形变保非共线 = `CONTINUOUS_PRESERVE_COLLINEAR`（LA6:6928）
  + Deformation 点态连续 + `epsilon_quad_p21` 四对合并。
- **azim 窗口**（azim013<π 等）= C2/ha04 + `azim_nonneg` linarith；
  `~coplanar{0,v0,v1,v3}` = `AZIM_COND_FOR_COPLANAR`（LA6:6481）。
- **WNWSHJT_ALT ×2**（LA21:4011）给 `0 < azim 0 (f v0 t) (v1) (v3) < π − azim034` 两窗口
  （HOL :1270-1297 的 WNWSHJT_ALT[v3,v0,v1] / [v0,v1,v3]）。
- **`e2` bound**（azim 0 (f4 t) (f0 t) (v3) ≤ π，HOL :1313-1365 的 ASM_CASES 两支）=
  共面子支用 he1b 共面迁移 + dichotomy + `FSQKWKK_p16`（XivphksKit:346）；
  非共面子支用 `WNWSHJT_p14`（LA14:3547）+ `deformation_restrict/subset_p21/14`。
  Lean 侧合并为 `hbound` 一个 have，C6 直接复用（免 HOL 的 case-split 重复）。
- **azim 不变性 3 式**（C6，HOL :1312-1331）= `azim_dih_y_p18`（在案）双侧 +
  he1b 六距离改写 + `FSQKWKK_p16` 给 ≤π 前提。距离改写事实
  （e_n4/e_n0/e_40/e_30）单独成 have，避免 rw 链错位。
- **形变 azim 方程**（C4，HOL :1367-1413）：第一式两个 `azim_dominated_split_p21`
  （LA21:2538；hd1 由 C6-等式 + he1a + C2 linarith 得，与 HOL 的「15 假设 REAL_ARITH」
  同内容）；第二、三式 `sum3_azim_fan`（TopologyFan:1137）+
  WNWSHJT_ALT 窗口给 < 2π。窗口合并 epsilon_quad+pair（e1'/e1x/e3/eW/eB/eC）。
- **π 界**（C5，HOL :1414-1447）：i mod 5 五案。0/1 案 ha04/ha10 矛盾；2 案全固定
  x≤x；**3 案**（azim 0 v3 (f4 t) v2 ≤ π）经 C4-一式 + C6-一式 + he1a + C1 linarith
  （= HOL 该案的实质内容；曾误判为「假」，实为 he1a 把 f0-运动钳住）；
  4 案直接用 hbound。

雷区实录（本轮实烧）：`Deformation` 是 3 重 ∧（`hdef.1/.2.1/.2.2`，无 `.3`）；
`AZIM_COND_FOR_COPLANAR.mp/.mpr` 方向（disj ↔ Coplanar）；集合置换改写 Collinear3
目标前先 `rw [Collinear3]` 或 `show` 到 `Collinear ℝ {…}`；`simpa [fix] using hcol`
对 OfLp 强制不生效，改 `rwa [← fix] at h`；omega 系的 `Nat.add_mod` 可直接 rw；
私 def/窗口名冲突（vv_split 方程 e1/e2 vs he1b 窗口 e1/e2）注意提前消歧。

## 4. ERRATA / 勘误入档建议

1. k4c5m2-w1 BLOCKED 清单第 4 行「`azim5_reduction_p18` …不在本车道范围」已过时：
   vv_split_azim_generic_p22 今已真证（LA22:2685），azim5 全部外部输入齐备。
2. §7.1 候选（施工雷区）：Deformation 投影号；`AZIM_COND_FOR_COPLANAR` 的 mp/mpr
   方向；`SIN_AZIM_MUTUAL_CROSS`（LA7）是 JBDNJJB+re_eqvl 路线的现成替代。
3. LA18 FILE MAP 已同步（3→1，登记本车道）。

## 5. IUNBUIG_p18 交接（路线已全测绘，约 60% 输入可直接实例化）

HOL IUNBUIG.hl:1496-1885 的 Lean 逐步状态（全部机器核实存在）：
BBprime2/BBs 运输（`unadorned_MMs_p27` + BBs 结构）→ periodic/generic/convexLF 拆包
→ `INTERIOR_ANGLE1_AZIM_p22`（LA22:1897）把 hia0/hia1 翻成 azim<π →
`LOCAL_FAN_AZIM_POS_p22`（LA22:1859）→ `~coplanar{0,v0,v1,v4}` 等两则
（AZIM_COND + 矛盾）→ `L13_LEMMA_p18`（在案）→ deform_pent_exists_p18（**本车道已证**，
g23 := -|t|，e := 1）→ 反设 2 < dist v0 v1 → `a5/b5_assumption_reduction_p18`（在案）→
**azim5_reduction_p18（本车道已证）** → `deformation_BBs_ALT_p21`（LA21:3108）→
`MMs_minimize_tau_fun_p21`（LA21:4778）→ `LEMMA_6843920790_p22`（LA22:4964）→
epsilon_hex 选 t < 0 → tau3_azim/tau3_taum_nonplanar_p21（LA21:4913/4816）收口。
**唯一硬卡点（本轮已破解，写法待施工）**：喂给 azim5 的 he1a
（`∃d, ∀t, |t|<d → azim 0 (v3) (f (v0) t) (v1) ≤ azim 0 (v3) (v0) (v1)`）——
HOL 在 IUNBUIG.hl:1710-1729 用 WNWSHJT+FSQKWKK×2 构造；Lean 侧正解 =
`azim_dih_y_p18` 双侧 + **`dih_y_mono_p22`（LA22:4394，slot-4 单调增）** +
he1b 的 `dist (f v0 t) (v1) = dist v0 v1 - |t| ≤ dist v0 v1`：y4 槽恰好是
dist(f0t,v1) ≤ dist(v0,v1)，其余五槽经 he1b 恒等。副条件：hy1（annulus 下界）、
hy4（dist>0，需 e' < dist v0 v1 级窗口或 |t| 小）、hd/hd'（deltaY 正性，来自
~coplanar + `coplanar_delta_y_zero_p18` 的逆否 + DELTA_Y_POS_4POINTS 族）。
余下为流程性装配，估 400-600 行。

## 6. 产物清单

- `patch.diff`（LA18 +541/−9，apply-check @d0639252 PASS）
- `b/LocalAuto18.final.lean`（交付文件）、`b/wip1_deform_pent.lean`/`b/wip2_azim5.lean`（里程碑）
- `logs/compile_final.log`（RC=0/0 err/sorry@2363）、`logs/probe_final.log`（三探针原文）、
  `logs/probe_src.lean`（探针源）
- 工作区 `/tmp/pent2iunb-w1/wt`（含 olean）；主仓 tracked 零改动；未 commit/未装池。
