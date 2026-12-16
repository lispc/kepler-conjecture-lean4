# penthex-w2 DELIVERY（2026-11-13 晚）

> 编排者 20:10 ORCHESTRATOR_NOTE 已读：本交付与其收束指令逐条对齐
> （① w1 四件采信落库 0c7da7de、② 独有价值 = 135_x_eval 已交付、
> ③ BLOCKED 判定与 w1 §3 独立吻合、④ 与 w3 重叠由闸口去重）。

车道：penthex-w2（fresh 接管 penthex-w1，中断潮第 19 例的继任）。
工作区：`/tmp/penthex-w2/`；快照：`~/c17_backup/lane_snapshots/penthex-w2/`。

## 0. 接管勘误（重要，先于一切）

- 编排者给出的 w1 遗产清单为「两件成品」，且 19:48 落盘的 w1 快照
  `b/LocalAuto19.lean`（94068 B）是**坏状态**（10 处 error，件①②④全红）。
- **实机侦察（雷区 22 ps 预检 + mtime 双查）**：w1 是**假失败**——其进程在被
  判定死亡后仍继续干活，19:52:18 写出最终态（94123 B，RC=0），19:53 跑出
  干净探针。真正的 w1 遗产是 **4 件**（① `flat_term2_126_x_eval_p19`、
  ② `delta_126_x_2h0_le_d_p19`、④ `lemma_5546286427_p19`、
  ⑤ `taud_mu_clauses_p19`），不是 2 件。
- w1 最终态的两处修法与 w2 独立诊断逐字吻合（双 show rw 删一、`rfl`→
  `le_refl _`、`rw [← h0_num]` 方向、删 `simp only []`、hperm 内联
  `unfold deltaX; ring` 绕开未定义的 `deltaX_perm_p19`——后者在 Section F
  才被定义，前向引用不可见）。
- 本车道已对 w1 最终态**重跑完整验收**（不信转述）：直编 RC=0 / 0 error
  （日志 `logs/accept1-compile.log`，与 w1 的 compile_RC0.log 路径归一后
  **逐字节相同**）；岛协议装池后全塔探针 4 件恰标准三
  （`logs/accept3-probe.log`）。
- **接管期间编排者已自行把 w1 四件落库**（commit `0c7da7de`，见 pq 续1054；
  当前 HEAD `51e8c738`）。落库内容与 w2 验收态逐字节一致（diff 仅③一处）。
  因此 w2 的 patch-1 不再交付（已从快照删除，避免闸口混淆）；本车道增量
  交付 = patch-2.diff。

## 1. 交付件（patch-2.diff，基于 HEAD `51e8c738`）

`git apply --check` 通过。文件 `lean/Kepler/Text/LocalAuto19.lean`，
+29/−2，两件：

### 1.1 `flat_term2_135_x_eval_p19`（工单③，HOL pent_hex.hl:1493）

- 探针原始输出（logs/probe4b.log）：
  `'Kepler.Text.flat_term2_135_x_eval_p19' depends on axioms: [propext, Classical.choice, Quot.sound]`
- 修法：与已净 126 版同构镜像——`edge2_flatD_x1_delta_lemma3_p19` 改投
  `(d, z, y1, y3, y5, 2, 2)`（HOL 原证同款实例化），ineq 盒子六连喂，
  单次 `rw [show (2:ℝ)*2 = 4]`，`simp only [yOfX, flatTerm2_135x_p19]` +
  `rw [hb, Real.sqrt_mul_self]`。12 行。

### 1.2 `delta_135_x_2h0_le_d_p19`（**超工单邻件**，HOL pent_hex.hl:1546）

工单未列；它是已落库 ② 的 135 镜像（sorry 在 HEAD 仍在，1233 行）。
`unfold deltaX; ring` 可证任意**固定**置换，故②的 hperm 模板直接复用：
置换取 `deltaX_vert12` 形（a b c d e f → b a c e d f，按
`delta135x_p19 (s2 s4 s6 …) = deltaX x1 s2 x3 s4 x5 x6` 的槽位即得）。
若与 w3 任务面重叠，闸口去重可整件弃用，不影响 1.1。
- 探针原始输出：
  `'Kepler.Text.delta_135_x_2h0_le_d_p19' depends on axioms: [propext, Classical.choice, Quot.sound]`

- 编译：岛协议 `lake env lean --root=/tmp/penthex-w2/src -o /tmp/penthex-w2/pool/…`
  RC=0 / 0 error（logs/compile4_full.log）；olean 已回灌主仓池。

## 2. ⑥ `OWZLKVY4_p19` / `taud_minimizer_terminal_hex_cases_p19` —— BLOCKED

判 **BLOCKED**，根因与 pq 续1054 的收敛（tau_x kit 假桩 + 导数对）独立吻合：

- **可付部分**：case 80 ≤ Δ 只缺 `yOfX taudX_t11 = taudP19` 恒等式
  （纯定义 + `sqrt_mul_self`，可付）+ registry `2314572187`
  （已在锚 `"2314572187"` ∈ mainNonlinearTerminalV11Ids_t11）。
- **卡点**：case Δ < 80 必须走 HOL pent_hex.hl:136
  `tau_x_tau_residual_x_general`（y 级：`taum = flat(y1) + √Δ·residual`），
  其证明依赖 Merge_ineq 的 dih 分支分解
  `dih_x_dih_x_div_sqrtdelta_posbranch/negbranch`（merge_ineq.hl:920，本地
  reference/ 无源码可考古）。全树检索：**该 kit 无任何真定理**——LA1 只有
  定义（`dihXDivSqrtdeltaPosbranch_t11` :1005 等），PA21 只有一条非负性
  `mi_dihXDivSqrtdeltaPosbranch_nn`；LA19 自己的
  `tau_x_tau_residual_x_general_p19`（:443）陈述钉在常值 0 锚
  `taumX_p19`/`tauResidualX_p19` 上（EXTERNAL-ANCHOR，锚在 kit 落地前为假
  陈述，不可付）。Mathlib atan2 缩放引理面未核（非卡点关键路径）。
- `taud_minimizer_terminal_hex_cases_p19` 另需 `taud_minimizer_cases_p19`
  （:830 sorry）——其 HOL 原证走 Section B 导数组
  （`deriv_form_taud_D2_p19` :624 sorry、`SECOND_DERIVATIVE_TEST_p19` :748
  sorry，即续1054 的「导数对」）。两件都卡在 kit 层，非单件攻略可解。
- ⑦ `terminal_hex_234_reduction_p19` 连坐（消费⑥两件 + 5×r755 槽位实例；
  其 HOL 原证 :2981-3079 为真解析证明）。⑥不通则⑦不通。

## 3. 验收证据索引（快照 logs/）

- `accept1-compile.log` —— w1 最终态直编 RC=0（与 w1 compile_RC0 逐字节同）
- `accept3-probe.log` —— w1 四件恰标准三（本车道亲跑）
- `compile4_full.log` —— patch-2 全文件直编 RC=0 / 0 error
- `probe4b.log` —— ③ + delta_135 恰标准三
- `compile_RC0.log` / `probe_clean.log` / `timeline.log` —— w1 原始记录（存档）

## 4. 纪律自审

- 主仓 tracked 零改动（仅 .lake olean 回灌，属岛协议装池）；所有产物在
  `~/c17_backup/lane_snapshots/penthex-w2/`。
- 全程单 lean 编译，起编前过 orch_guard；未跑 lake build / 地图仪器 / auto_gate。
- 零新增 sorry/axiom/native_decide；删除的 sorry 面 = 被真证声明（2 件）。
- 未改任何既有陈述。
