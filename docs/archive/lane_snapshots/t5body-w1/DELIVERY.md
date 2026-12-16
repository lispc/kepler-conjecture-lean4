# t5body-w1 DELIVERY — `empty_5T1_p22` 本体（LA22 5T1 几何主体）

2026-11-13 晚，车道 t5body-w1。基线 HEAD `1d4cf907`（工单发车点）。

## 1. 结论（一句话）

HOL `empty_5T1`（OCBICBY.hl:3476-3942，~470 行）的**全部几何主体**已在
LA22 内真证（三个新增 private 引理，探针均恰标准三），`empty_5T1_p22` 的
剩余缺口被压缩到**唯一一处**：pent 塔数值不等式（`terminal_pent_taum2_p22`
的结论实例）——其依赖的 LA22/LA19 pent 塔件**今晚全部带 sorryAx**
（penthex-w1/w2/w3 车道在飞），按工单硬前置判 **BLOCKED**，未消费任何带债件、
未新增任何 sorry（LA22 sorry 行数 75 → 75，主仓 tracked 零改动）。

## 2. 硬前置 probe 结果（债面，30 秒内完成的那批）

探针 `/tmp/t5body-w1/probe_debt.lean`（import LA19/LA22/LA7/LA38，
logs/probe_debt.out）：

- **干净（标准三，已消费）**：`scs_5T1_props_p22` / `scs_5T1_generic_p22` /
  `vv_split_azim_generic_p22`(ffc849da) / `EGHNAVX1_ALT_p22` / `dih_y_mono_p22` /
  `azim_in_fan_azim_p22` / `delta_y_pos_xrr_p22` / `periodic_sum_shift_p22` /
  `vv_inj_lemma_p22` / `tau3_taum_40` / `tau_fun_azim` / `dsv_unadorned` /
  `taustar_taum` / `AZIM_DIHV_SAME_STRONG`(LA7:592) /
  `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`(LA14) / `taum_sym2` / `azim_nonneg`。
- **脏（sorryAx，未消费）**：LA22 的 `LEMMA_7175074394_p22` /
  `angle_sum_5T1_p22` / `terminal_pent_taum2_p22`；LA19 pent 塔全族
  `OWZLKVY4_p19` / `taud_minimizer_terminal_pent_cases_p19` /
  `terminal_pent_taum126_012_p19` / `terminal_pent_tau126_2_p19` /
  `terminal_pent_tau126_2h0_p19` / `terminal_pent_tau126_delta20_p19` /
  `terminal_pent_taum_p19`（塔本体）。

⇒ 5T1 收尾用 **pent 系**（HOL 收在 `terminal_pent_taum2`，pent_hex.hl:2223 塔）。
HOL 5T1 的实际依赖链：
`terminal_pent_taum2` = `angle_sum_5T1`(registry 6789182745 + 4887115291 +
`LEMMA_7175074394`×2) + `Pent_hex.terminal_pent_taum`（塔：minimizer cases +
OWZLKVY4×2 + 4 子引理 + registry 5546286427/3665919985/7903347843/7997589055/
2565248885/2320951108/5429238960/2314572187/7796879304）+ `taum_sym2`。
注册表 109 ID 全在 `mainNonlinearTerminalV11Ids_t11`（LocalAuto1），**无一能直接
给出 0.616 八字形不等式**（全部按 z1-case 的 `taud`/`yOfX` 形态）⇒ 塔不可绕，
与 SCOUT 的「B=塔级清偿战役」判断一致。

## 3. 施工产出（里程碑落盘制）

SEG1+SEG2+SEG3-几何（即全件除数值收尾外）一次成型，6 轮直编迭代至 RC=0：

| 件 | 行数 | 对应 HOL | 探针 |
|---|---|---|---|
| `empty5T1_setSum5`（private） | ~10 | :3648-3652 setSum 显式化 | 标准三 |
| `empty5T1_vpwshto_p22`（private） | ~75 | :3568-3603 VPWSHTO_PRIME 选 j | 标准三 |
| `empty5T1_pent_bridge_p22`（private） | ~330 | :3481-3734 全部几何 + tau3→taum | 标准三 |

- `empty5T1_pent_bridge_p22` 陈述：给定 `j < 5` 与两短对角
  `dist(vv j, vv(j+2)) ≤ 1+√5`、`dist(vv j, vv(j+3)) ≤ 1+√5`，以及
  **pent 塔数值不等式** `hnum`（即 `terminal_pent_taum2_p22` 的结论在
  y1=‖vv j‖, y2=‖vv(j+2)‖, y3=‖vv(j+3)‖, y4=dist(vv(j+2),vv(j+3)),
  y5=dist(vv j,vv(j+3)), y6=dist(vv j,vv(j+2)), y126=‖vv(j+1)‖, y135=‖vv(j+4)‖
  处的实例，bridge 内部已完成全部 `taum_sym2` 腿位匹配），证
  `0 ≤ taustarV39 scs5T1 vv`。
- 主体内部链：by_contra → `scs_5T1_generic_p22` → `vv_inj_lemma_p22` →
  taustarV39 展开（`if_neg 5≤3` + `dsv_unadorned` + `tau_fun_azim` +
  `empty5T1_setSum5` + `periodic_sum_shift_p22`，求和式平移 j 窗）→
  `Finset.sum_range_succ`×5 展开 → `vv_split_azim_generic_p22`×4
  （(j,3,4),(j,2,3),(j+2,3,4),(j+3,2,4)，与 HOL :3619/:3631/:3635 完全对应）→
  fan azim ≤ π（`azim_in_fan_azim_p22` + convex 分量 + `azim_nonneg` +
  分裂等式）→ 非共线（`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` + 移位单射，
  omega 收 mod-5）→ 9× `AZIM_DIHV_SAME_STRONG` azim→dihV →
  `simp only [cA…, rho_rho_fun, 周期归一式]` + `unfold tau3` + `ring`（恒等式
  Σfan = Σtau3 + 3(π+sol0)）→ 3× `tau3_taum_40`（边=2/对角 ≤1+√5<3.237<4，
  `nlinarith` 收 √5<2.237）→ `linarith`。

## 4. 证据

- 直编：`lake env lean LocalAuto22.lean` RC=0、**0 error**（logs/compile6.out，
  峰值 RSS ~6.1 GB）。整个文件 63 个 sorry 警告 = 基线 75 个 sorry 行内全部存量
  （行数核对：改前 75 = 改后 75，零新增零删除）。
- 探针（logs/probe_seg123.out，探针文件 = 本文件 + 末尾 4 行 #print axioms）：
  三件新引理均恰 `[propext, Classical.choice, Quot.sound]`；
  `empty_5T1_p22` 仍 `[propext, sorryAx, Classical.choice, Quot.sound]`
  （其既有 sorry，未触碰）。
- `git apply --check patch.diff` PASS（419 行，纯 +：2 条 import 及注释 +
  1 空行 + 三引理块；删除面为空 ⇒ 零删除 diff）。
- +import SCC：LA15 闭包 = LA4+Statement、LA7 闭包 = LA1/4/5/9/35/37 系，
  均不可达 LA22；且 RC=0 本身即无环证据（import 环必报错）。

## 5. BLOCKED（数值收尾 = 塔，如实记）

`empty_5T1_p22` 收口还差（按依赖序）：

1. `LEMMA_7175074394_p22`（LA22，sorry）：registry 2485876245a + 7175074394 +
   解析胶（HOL `Merge_ineq.lindih_lt`、`Pack1.bp_bdt`、
   `c110186: atn(√0.110186)<0.3205`）——**lindih_lt/bp_bdt 树内无干净孪生**
   （LA11 有 lindihpi 族，不同件），需小专项。
2. `angle_sum_5T1_p22`（LA22，sorry）：registry 6789182745 + 4887115291 +
   LEMMA×2 + `delta_y_sym_cases2`（emptykit_delta 系已备）。
3. LA19 pent 塔全族（见 §2 脏清单；penthex-w3 在飞，其工单第③-⑦步覆盖
   塔基支柱，塔本体子引理在其后）。
4. `terminal_pent_taum2_p22`（LA22，sorry）：= angle_sum + LA19
   `terminal_pent_taum_p19`×2（经 `taum_sym2` 换位，emptykit_taum13 系已备）。
5. `empty_5T1_p22` 本件：vpwshto 选 j + 盒子事实（cstab ≤ dist、
   1+√5 ≤ 3.237、`hsub` dih 不等式 ← registry 2125338128（干净，
   `glue_C2125338128M` 已落 T11Glue）+ `dih_y_mono_p22`（干净）+
   `delta_y_pos_xrr_p22`）+ `terminal_pent_taum2_p22` + 本车间的
   `empty5T1_pent_bridge_p22`。收口代码骨架：

```lean
theorem empty_5T1_p22 (h : main_nonlinear_terminal_v11) (vv : ℕ → V3)
    (hB : BBsV39 scs5T1 vv) : 0 ≤ taustarV39 scs5T1 vv := by
  obtain ⟨j, hj, hd2, hd3⟩ := empty5T1_vpwshto_p22 vv hB
  refine empty5T1_pent_bridge_p22 h vv hB j hj hd2 hd3 ?_
  -- 此处 = terminal_pent_taum2_p22 在 (‖vv(j+1)‖, ‖vv j‖, ‖vv(j+2)‖,
  --   dist(vv j,vv(j+2)), 2, 2 / ‖vv j‖,‖vv(j+2)‖,‖vv(j+3)‖,
  --   dist(vv(j+2),vv(j+3)), dist(vv j,vv(j+3)), dist(vv j,vv(j+2)) /
  --   ‖vv(j+4)‖,‖vv j‖,‖vv(j+3)‖,dist(vv j,vv(j+3)),2,2) 的实例
  -- （anticedents：delta_y_pos×2 / hsub / 8 盒；腿位由 bridge 的 ht3_x 系锁定）
  ...
```

塔落地后预计收口 diff ≈ 60–100 行（不含塔本身）。

## 6. 机械雷区备忘（本车道实烧）

1. `csAdj_ge2_p22` 真实形状带尾参 `(h : ¬(i%k = j%k))`，且 `i≠j ∧ i,j<5`
   用 `fun hm => hij (by omega)` 一步收（omega 懂模 5）。
2. tau_fun_azim 的 k-2 项是 `((k:ℝ) - 2)`（实减），不是 `((k-2:ℕ):ℝ)`。
3. 求和式 `∑ i ∈ range (n+1), f i` 链式 `Finset.sum_range_succ` 后，
   `simp only [add_zero, Finset.sum_range_zero, zero_add]` 一步清壳
   （会顺带 beta + 清 `j+0`）。
4. **多索引归一 rw 链用 `simp only […]` 一把过**：单步 `rw [show vv ((j+2)+3) =
   vv j …]` 在长链里出现「目标里明明有模式却报找不到」（疑似 rw 列表与
   show-by 内层 rw 的错误归因错乱）；`simp only` 把 cA 转换 + 周期归一式作为
   规则集同形态重写，一次成功。
5. `periodic_sum_shift_p22` 的 Periodic 是对**被求和函数**而非 vv：本地
   `hfper` 由 `hper5` 三次改写 + `(i+5)+c = (i+c)+5` 的 rfl-show 构成。
6. `tau3_taum_40` 的 `2 ≤ dist` 槽用 `hedge i |>.ge`（Eq.ge），别直接喂等式。
7. 声明序：`periodic_sum_shift_p22` 在原文件 3311 行——新块整体置于其后
   （3333 行处），否则 unknown identifier。
8. `push_neg` 已弃用（警告无碍）；`Nat.modEq_iff_dvd'` 在本 Mathlib 形态
   易踩 unification 坑——mod 相等等不等式直接用 `omega`（它内建模约束）。
9. `‖vv 4 - vv 0‖ = 2` 这类边条件：dist 版 + `show (4:ℕ)+1 = 0+5 from rfl`
   + `hper5 0` 改写即可，`exact` 靠 defeq（dist = ‖a-b‖）过关。

## 7. 产物清单

- `patch.diff`（419 行，纯新增，`git apply --check` PASS）
- `b/LocalAuto22.lean.start`（起点副本）、`b/LocalAuto22.lean.seg123-green`（收口绿副本）
- `logs/`（compile1–6、probe_debt、probe_seg123）
- 工作区 `/tmp/t5body-w1/`（LocalAuto22.lean 成品、probe_full.lean 等）

## 8. 状态标注

**STOPPED（非完成）**：几何主体 100% 落地且零债；目标件
`#print axioms Kepler.Text.empty_5T1_p22` 今晚无法达恰标准三（BLOCKED on
§5 的 pent 塔，penthex 车道在飞）。未违反任何硬规则：零新 sorry、零债消费、
零陈述改动、主仓零改动。
