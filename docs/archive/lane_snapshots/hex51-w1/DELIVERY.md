# DELIVERY — hex51-w1（OCBICBY 6T1 支几何主体 + 5T1 支止损判词）

车道：`hex51-w1`（lean 车道）。基线 HEAD：**`4897642d`**（2026-11-14 04:25；
LA22 末笔 `cdc2da6e`）。工单：Text 7 #2 剩余支 = `OCBICBY_p22` 的
`scsArrowV39 {scs6T1} ∅` + `scsArrowV39 {scs5T1} ∅` 两支。

## 0. 判词

**PARTIAL（诚实止损，quad4t3-w1 先例）**：

- **6T1 支：几何主体 100% 落地**——新增 private 桥 `empty6T1_hex_bridge_p22`
  （+332 行纯新增，LA22 单文件），探针恰标准三。剩余 = hex 数值塔
  （`terminal_hex_taum`）+ 第四耳非负 `ht4nn` + 塔结论 5 析取的 side-case 清理，
  全部落在 LA19 塔战役（OWZLKVY4 假桩族）与在案数值债上，逐条边界见 §4.1。
- **5T1 支：BLOCKED（情报勘误）**——工单「随 vv_split+5M2 链全绿应无卡点」
  **已 stale**：几何主体 t5body-w1 早已落地，但数值收口必经 pent 塔
  （`terminal_pent_taum2_p22` ← LA19 `terminal_pent_taum_p19` 塔族），塔基
  `OWZLKVY4_p19` 仍被 tau_x kit 假桩（`taumX_p19`/`tauResidualX_p19` 0 常量锚）
  卡死（SF 级，与 hex 塔同一根因）。本车道未消费任何带债件、未新增任何
  sorry（LA22 sorry-decl 59 = 基线 59，逐行核对见 §3）。

## 1. 本波改动

`lean/Kepler/Text/LocalAuto22.lean`，单点插入（t5body-w1 块尾 `:4296` 之后、
`LEMMA_7175074394_p22` 之前），**+332/−0**：

| 声明 | 行（交付文件） | 内容 |
|---|---|---|
| `empty6T1_setSum6` | 4301 | `{i | i < 6}` setSum → `Finset.range 6`（`empty5T1_setSum5` 孪生） |
| **`empty6T1_hex_bridge_p22`** | 4331 | HOL `empty_6T1` 几何主体（OCBICBY.hl:2860-3077） |

桥接口（对应 HOL `:3078` 的塔实例）：

```lean
(hnum : 0.712 < taum ‖vv 1‖ ‖vv 0‖ ‖vv 2‖ (dist (vv 0) (vv 2)) 2 2
        + taum ‖vv 0‖ ‖vv 2‖ ‖vv 4‖ (dist (vv 2) (vv 4)) (dist (vv 0) (vv 4))
            (dist (vv 0) (vv 2))
        + taum ‖vv 5‖ ‖vv 0‖ ‖vv 4‖ (dist (vv 0) (vv 4)) 2 2)   -- 塔主析取，y 槽 = (‖vv0‖,‖vv2‖,‖vv4‖,d24,d04,d02,‖vv3‖,‖vv1‖,‖vv5‖)
(ht4nn : 0 ≤ taum ‖vv 2‖ ‖vv 3‖ ‖vv 4‖ (dist (vv 3) (vv 4))
        (dist (vv 2) (vv 4)) (dist (vv 2) (vv 3)))               -- 第四耳非负（原始 dist 形）
```

路线（HOL 行段 → Lean 步骤）：

1. scs kit + `by_contra`（`:2880-2916` 预解）：`scs_6T1_props_p22`（边=2 /
   对角 ≥ cstab）、`vv_inj_lemma_p22`、`scs_6T1_generic_p22`、`ConvexLocalFan`
   （k=6>3 右支）、周期重写 `vv 6=0 / 7=1 / 8=2 / 9=3 / 10=4`。
2. 对角注册表 `6459846571`（`:2916-2930`）：`dist (vv i) (vv (i+2)) < 3.915`，
   deltaY<0 副析取用 `DELTA_Y_POS_4POINTS` 排除（4 点位形 + 边=2 重写）。
3. 非共线 12 组（`:3025-3043`）：`hvvne`（周期+单射，omega 收 mod-6）+
   `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`。
4. fan azim ≤ π（`:2932-2940`, `:3017-3024`）：`azim_in_fan_azim_p22` ×6 +
   6 条 `vv_split_azim_generic_p22`（偶顶点 0/2/4 各 (i,4,5)+(i,2,4) 两条嵌套）
   + `azim_nonneg` linarith 出 12 个分量 ≤ π（HOL 的 9 conjunct + 3 直项）。
5. azim→dihV 12 条（`:3030-3043`）：`AZIM_DIHV_SAME_STRONG`。
6. taustar 展开（`:2990-3010`）：`tau_fun_azim` + `dsv_unadorned` +
   `empty6T1_setSum6`（无 j 窗平移——6T1 直接在 0 号位工作，比 5T1 少一条
   `periodic_sum_shift`）。
7. **恒等式**（`:3047-3051` 桥）：`taustarV39 scs6T1 vv =
   tau3(vv0,vv1,vv2) + tau3(vv0,vv2,vv4) + tau3(vv0,vv4,vv5) +
   tau3(vv2,vv3,vv4) - dTame 6`——`Finset.sum_range_succ`×6 展开 +
   6 split 重写 + `simp only [Nat.reduceAdd, 周期, 12×cA, rho_rho_fun]` 归一 +
   `unfold tau3; ring`（12 个 dihV 原子与 4 个 tau3 的 rho 系数逐一相合，
   HOL `REAL_ARITH` 的 ts=rs 步）。
8. tau3→taum ×4（`:3055-3061`）：`tau3_taum_40` + 边/对角界；腿位匹配
   `ht3_1`/`ht3_3` 走 `taum_sym2`（.1 单步 / .2.then.1 双步，与 5T1 同款），
   `ht3_2`/`ht3_4` 直配。
9. 收口：`rw [key6, ht3_1..4]; linarith [hnum, ht4nn, hd6]`（hnum 主析取
   0.712<t1+t2+t3，加 ht4nn ≥0，减 dTame 6 = 0.712）——对应 HOL case-1
   的 `REAL_ARITH` 步（见 §4.1 关于 HOL alien 非负约定的说明）。

## 2. 验证（原始输出见 logs/）

- 直编 `lake env lean /tmp/hex51-w1/LocalAuto22.lean`（主仓 .lake 池）：
  **RC=0，error 0**（logs/compile2.out；59 个 sorry-decl 全为存量，插区
  4296-4627 行**零 sorry**——awk 逐行核对）。
- 拼接探针（副本尾 `open Kepler.Text` + 2 行 `#print axioms`，**主文件尾零
  `#print`**）：**RC=0**，原文（logs/probe1.out:300-301）：
  ```
  '_private._stdin.0.Kepler.Text.empty6T1_setSum6' depends on axioms: [propext, Classical.choice, Quot.sound]
  '_private._stdin.0.Kepler.Text.empty6T1_hex_bridge_p22' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- `git apply --check -p1` **PASS**（基线 `4897642d`）；`patch -p1` round-trip
  逐字节同（rt/ 复核）；stat **+332/−0**（零删除 diff，NOTES-LANE 豁免）。
- 雷区 1/5 注释深度：插区 `/-` 2 / `-/` 2，归深 0，注释体内零字面 `-/`。
- 主仓 tracked 零改动（装仓 diff 后立即 `git checkout` 还原，`git status`
  干净）；不 commit/push。

## 3. 净账

LA22 sorry-decl 计数 **59 = 59**（本波纯新增 2 声明即证，零增零删）；
锥内/根面不动（本波非锥内资产）。新声明 2 件，探针双标准三。

## 4. BLOCKED 清单（精确边界）

### 4.1 6T1 支剩余（收口 = HOL OCBICBY.hl:3078-3122，~50 行 + 塔）

依赖序（每一环都有文件:行证据，HEAD `4897642d` 实测）：

1. **`terminal_hex_taum`（HOL Pent_hex.hl:3180）树内无声明**。重导出 =
   234/126/135 归约塔：`terminal_hex_135_reduction_p19`（LA19:2168）✓ 已证、
   `terminal_hex_126_reduction_p19`（LA19:2127）✓ 已证，但基座
   **`terminal_hex_234_reduction_p19`（LA19:2096）仍 sorry**，其 HOL 本体
   （pent_hex.hl:2981-3079）直接消费：`taud_minimizer_terminal_hex_cases_p19`
   （LA19:1711，sorry）、**`OWZLKVY4_p19`（LA19:447，sorry）**、
   `taud_mu_clauses`（penthex-w1 已落✓）、`taud_ge_flat_term`（✓）、
   `edge2_flatD_x1_delta_lemma3`/`delta_mono`/`delta_2_nn`（penthex-w1/w2 判 ✓）。
   ⇒ 塔不可在 LA22 侧绕过；ocbicby-w3「用 5 条 registry 重导出」判词实现为
   135-reduction 的 5 条 h0c..h4c 子句，而这些子句的 flatTerm/muY 形又必须
   由 126/234 级联 + get_ineq5 注册表叶子（r755_jik/r755_ikj 表，~125 叶）
   生成——全部挂在 234 基座上。
2. **`OWZLKVY4_p19` 根因（与 pent 塔同根）**：tau_x kit 假桩——
   `taumX_p19`/`tauResidualX_p19` 是 EXTERNAL-ANCHOR 0 常量锚，使
   `tau_x_tau_residual_x_general_p19` 陈述为假（pq 续1056/1054 判词）⇒
   **SF 级**（kit 移植或重述），AGENTS §2 不许绕。
3. **第四耳非负 `ht4nn`**：`0 ≤ taum ‖vv2‖‖vv3‖‖vv4‖ 2 d24 2`
   （箱 [2,2.52]³×[3.01,3.915]×2×2）。**HOL 来源 = REAL_ARITH 的 alien 原子
   非负约定**（HOL Light `realarith.ml:460-466`：aliens 全部以 ≥0 假设入
   线性证明器）——该约定在 Lean 无对应物，须显式证明。OWZLKVY0 形注册表
   `6762190381` 只覆盖 200 ≤ deltaY 支；deltaY < 200 支 = OWZLKVY 数值族
   （LA38 `OWZLKVY0/1/2/3` 全 sorry，「DISCHARGES: external anchor + LP」）。
   建议：随 OWZLKVY 专项一并清偿（本车道预算内无法合规完成）。
4. **塔结论 side 析取清理**（装配步，各 10-20 行）：case 2-4 =
   `deltaY(y135/y126/y234 槽) < 0` 与非共线严格正值性矛盾（HOL
   `Tame_lemmas.delta_y_pos`——树内无公开严格孪生，需
   `PROPERTIES_GENERIC_LOCAL_FAN_ALT` + `upsX`-系或 DB 直证， lane 可另派）；
   case 5 = `yOfX eulerAX ... < 0` 与 **`DIH_IMP_EULER_A_POS_p22`（LA22:213，
   sorry）** + **`EAR_SOL_NN_p22`（LA22:2579，sorry）** +
   `DIHV_EQ_DIH_Y_4PT`（LA38:1455 ✓）矛盾，两 sorry 各需 EULER_TRIANGLE/
   `euler_p_eulerA_x_p22`（LA22:195，sorry）/ATN2/注册表 7439076204×3 /
   4821120729 的子专项（HOL OCBICBY.hl:113-190, :2719-2761）。
5. `JKQEWGV1_concl`（LA1:2535）✓ 已证（jkqewgv1-w2）——6T1 的 sol_local <
   pi 只在 case 5 用，桥内不需要 ✓（本车道已核实并绕开该依赖）。

**empty_6T1_p22 未来装配骨架**（塔与数值件齐备后 ~60-80 行）：

```lean
theorem empty_6T1_p22 (h : main_nonlinear_terminal_v11) (vv : ℕ → V3)
    (hB : BBsV39 scs6T1 vv) : 0 ≤ taustarV39 scs6T1 vv := by
  -- ① terminal_hex_taum 在 (‖vv0‖,‖vv2‖,‖vv4‖,d24,d04,d02,‖vv3‖,‖vv1‖,‖vv5‖)
  --    实例化，9 槽箱由 ballAnnulus/hdiag2/hdiag_le 直给；
  -- ② rcases 5 析取（主 ∨ δ135<0 ∨ δ126<0 ∨ δ234<0 ∨ eulerA<0，形见 §4.1.4）；
  -- ③ 主支：exact empty6T1_hex_bridge_p22 h vv hB hmain ht4nn
  -- ④ δ 三支：delta_y_pos 严格孪生（非共线 ⇒ 0 < deltaY）+ linarith；
  -- ⑤ eulerA 支：DIH_IMP_EULER_A_POS_p22（dihV 和 < 2π 来自 fan ≤π+split）
  --    + EAR_SOL_NN_p22×3 + DIHV_EQ_DIH_Y_4PT。
```

`OCBICBY_6T1_p22` 随后照 `OCBICBY_4T2_p22`（:5874）同款：
`rw [scs_arrow_sing_empty_p22]; ext vv; simp only [...]; intro hv;
obtain ⟨⟨⟨hbb, _, hneg⟩, _⟩, _, _, _, _, _⟩ := hv;
exact (not_le.mpr hneg) (empty_6T1_p22 h _ hbb)`。

### 4.2 5T1 支剩余（勘误：工单「应已无卡点」不成立）

链与证据（HEAD 实测）：

- `empty5T1_vpwshto_p22` / `empty5T1_pent_bridge_p22`（LA22:3927/:4000）✓
  （t5body-w1，桥在树内可直接消费）；
- **`LEMMA_7175074394_p22`（LA22:4330，sorry）**：registry 2485876245a +
  7175074394 + 解析胶——`Merge_ineq.lindih_lt`（merge_ineq.hl:2660，atn2 分支
  + tan 单调，~35 HOL 行）与 `Pack1.bp_bdt` 树内无干净孪生（LA11 是 lindihpi
  族，不同件）+ `c110186 : atn(√0.110186) < 0.3205` 数值尾。小专项（估 80-150
  行），本车道预算不足未动；
- **`angle_sum_5T1_p22`（LA22:4338，sorry）**：registry 6789182745 +
  4887115291 + LEMMA×2 + `delta_y_sym_cases2`（emptykit_delta 系已备）——
  LEMMA 落地后 ~40-60 行可收；
- **`terminal_pent_taum2_p22`（LA22:4363，sorry）** ← `angle_sum` +
  LA19 `terminal_pent_taum_p19`（:1700，sorry）×2（经 `taum_sym2`）；
- **LA19 pent 塔族（全部 sorry）**：`OWZLKVY4_p19`（:447，**假桩卡死，SF 级**）、
  `derived_form_F_p19`（:1690）、`terminal_pent_taum_p19`（:1700）；
  `taud_minimizer_terminal_pent_cases_p19`（:1018）✓ penthex-w4 已落，
  但塔顶仍须 OWZLKVY4×2。
- 收口胶（t5body DELIVERY §5 骨架，塔齐后 ~60-100 行）。

⇒ 5T1 与 6T1 的终杀**同一根因 = OWZLKVY4/tau_x kit 假桩**（SF 通道）。
建议编排者：SF 立项 tau_x kit 重述（一次解锁 hex+pent 两座塔，pq 续1056
已判「并案」），随后 hex51-w2 类车道按 §4.1 骨架 + LEMMA/angle_sum 小专项
即可双支全收。

## 5. 机械雷区备忘（本车道实烧）

1. **`h0` 遮蔽全局常数**：`by_contra h0` 之后写 `2 * h0`（想用 h0=1.26 常数）
   会把假设当因子——6T1 桥改用 `ht0` 命名。
2. **`rw [dist_comm]` 方向**：目标 `dist a b = _` 要用 `rw [← dist_comm]`
   才能变成 `dist b a`；`at` 子句里同理（本车道两处置反）。
3. **闭合数值索引归一**：`vv (2+4)`/`vv (5+1)` 类（split 的 raw 输出）须
   先 `Nat.reduceAdd`（或 `show (2:ℕ)+4 = 6 from rfl`）再喂周期重写；
   `Nat.reduceSub` 归 `(6-1)`。一条 `simp only [Nat.reduceAdd, hv6, ..., cA*]`
   可一次到位。
4. **`hdj2ge i : 2 ≤ dist (vv i) (vv (i+2))` 的 `(i+2)` 是未归约形**：
   传给 tau3_taum_40 前用显式型 have（`have hd24ge : 2 ≤ dist (vv 2) (vv 4) :=
   hdj2ge 2`）让 defeq 在 have 处吸收，应用点零摩擦。
5. **`(0:ℝ) + 1` 与 `0+1` 的 rfl-show 在 `rw [...] at hfan` 里可靠**；
   `hfanle` 的 `i + (6-1)` 用 `show i + (6-1) = i + 5 from rfl` 归一。
6. 6T1 与 5T1 的结构差异（照 HOL 别照 quad/5T1）：无 VPWSHTO 选顶、无
   sum-shift、恒等式含**第四个 tau3**（塔只盖前三个）——第四耳非负是独立
   数值输入（HOL 由 alien 约定免费提供，见 §4.1.3）。

## 6. 产物清单

- `patch.diff`（+332/−0，`git apply --check` PASS，round-trip 逐字节同）
- `b/LocalAuto22.lean.start`（起点副本 = HEAD 逐字节）
- `LocalAuto22.lean`（成品）、`probe.lean`（探针副本 = 成品 + 2 行 #print）
- `logs/`（compile1.out 首轮报错档、compile2.out RC=0 error 0 终档、
  probe1.out 探针原文）
- 工作区 `/tmp/hex51-w1/`
