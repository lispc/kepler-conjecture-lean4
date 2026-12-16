# DELIVERY — lane scsgeneric-w5b2（W5b 六债之 #2：`SYNQIWN_p22` 真证闭合）

基线 HEAD **f1e2844b**；主仓 tracked 零改动（工作树仅并行车道 w5b1 的
`M lean/Kepler/Text/LocalAuto23.lean`，与本 kit 正交）、零本车道 untracked
（cwd 固定 `/tmp/sgw5b2/`）；无 lake 子命令；编译仅 standalone
（`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q <log> lean <file>`，
LA22 整文件实测 ~1–2 min wall）。

## 0. 一句话结论

**目标已全真证**：冻结陈述 `SYNQIWN_p22`（LA22:1587，HOL OCBICBY.hl:2506）的
`sorry` 已删除，替换为 `:= by` + ~150 行真证；陈述签名 12 行逐字未动
（STATEMENT_IDENTICAL 机检）。LA22 整文件 standalone **RC=0、0 error、
own-sorry 78 → 77（恰 −1）**，警告谱面与基线多重集逐条一致（唯一 diff = sorry 行 −1，
零新增警告类）。落 15 件 `w5sg2_*` 真证私件（axioms 全标准三或更少，零 sorryAx）；
kit = LA22 单文件 **+436/−1**，`git apply --check` PASS @f1e2844b（主仓实测）、
scratch 应用往返 **cmp BYTE_IDENTICAL**。目标公理面
`[propext, sorryAx, Classical.choice, Quot.sound]`——**sorryAx 仅来自冻结前件类型
`main_nonlinear_terminal_v11 := sorry`（LocalAuto1:980 上游 opaque 债），
非本车道新增；闭合前的 stub 同面**。本车道证明项（15 新件 + 目标体）零自带 sorry。

## 1. kit（`kit-sgw5b2.diff`，只触 `lean/Kepler/Text/LocalAuto22.lean`，+436/−1）

- 头形 `diff --git a/lean/Kepler/Text/LocalAuto22.lean b/...` 仓相对双头；
  `git apply --check` **PASS @f1e2844b**（主仓实测；另对 scratch 副本二次 PASS）。
- 唯一删除行 = 目标体 `  sorry`；插入 16 段 `w5sg2_*` private 块
  （15 件定理 + 1 段块头注）于目标 docstring 之前（Lean 线性：scs_lb_2_p22 之后、
  `SYNQIWN_p22` 之前）。
- **零 import 变更**（LA22 现有闭包 LocalAuto1 + SphereKit + Geom.Aff/Azim + Mathlib；
  全部落点均在该闭包或就地重制）。
- 应用往返：scratch git 仓 apply 后 `cmp` Work.lean = **BYTE_IDENTICAL**。
- 无 `Kit-draft-w5b2.lean`（kit 只含整文件 RC=0 内容，全部修完）。

## 2. 路线改道说明（HOL 路线不可用 → azim_master 直算）

HOL 原证明（OCBICBY.hl:2506–2697）四条腿在本闭包内**全部不可消费**：
1. `Terminal.get_main_nonlinear "1117202051"/"4559601669"/"4559601669b"`：
   Lean 侧 `main_nonlinear_terminal_v11 := sorry`（LocalAuto1:980，bare opaque Prop）——
   **证书无 Lean 对应物，纯假设参数**；
2. `Qknvmlb.IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3`：仅 LA35（闭包外）→ 就地重制
   （其核 `NONPARALLEL_BALL_ANNULUS` 的 aux 在 LA4，亦闭包外 → 一并重制）；
3. `Polar_fan.AZIM_DIHV_SAME_STRONG`（LA7）/ `Merge_ineq.DIHV_EQ_DIH_Y` /
   `delta_x4_imp_obtuse`（同文件 sorried stub）——整条 azim↔dihV↔dih_y 链闭包外；
4. `delta_x4_decreasing`：OCBICBY.hl:2486 自带 —— 数学内容（deltaX4 对 x4 斜率
   = −2·x1 < 0，即 y4-槽单调递减）**作为引理吸收进 `w5sg2_delta4_cases` 的箱算术**。

替代路线（全部落点在闭包内）：**`azim_master` 坐标直算**（Kepler/Geom/Azim.lean:1000）。
`azim 0 (v i) (v (i+1)) (v (i+k−1))` 由 AzimSpec 给出正交基坐标表示；取
`exists_on3_eq_smul` 的右手标架（e3 = v i 方向），从坐标读出

  (v(i+1) ⬝ v(i+k−1)) − ((v(i+1) ⬝ e3)(v(i+k−1) ⬝ e3)) = r1·r2·cos(azim)，r1,r2 > 0，

而该投影点积 = deltaX4(六个平方长)/(4‖v i‖²)（恒等式 `w5sg2_cos_law` + `ring` 机检，
与 HOL delta_x4 = 4·x1·(投影点积) 同一恒等式）。因此 cos(azim) < 0 ⟺
deltaX4 < 0，再由 0 ≤ azim < 2π 得 azim ∈ (π/2, 3π/2) ⊃ 目标。

**deltaX4 < 0 的六路析取**：与 HOL 完全相同的箱算术。deltaX4 对 x4 槽仿射、
斜率 −2·x1 < 0（x1 = ‖v i‖² ≥ 4），故真对角距 d ≥ cstab = 3.01 只需代入
x4 := cstab² = 9.0601（HOL `delta_x4_decreasing` 同款 absorbed）。六个 case
（与 hears 六析取一一对应，即三个证书的槽排列）逐一在箱
x1 ≥ 4、x2..x6 ≤ (2·h0)² = 2.52² = 6.3504（ballAnnulus 闭球上界 = 2·h0 = 2.52，
`w5sg2_norm_bounds`；he1/he2 给 dist 上界）内做仿射顶点分解（`ring` 恒等式 +
`mul_nonneg`/`nlinarith` 符号件），最紧的 case-1 顶点余量 −0.153（cert 同款）。
数值与 HOL 证书逐字对应：cstab = 3.01（Lean 侧 `cstab := 3.01`，LA1:200——
这正是证书 y4-箱 `(#3.01,y4,#3.01)` 的单点值）、h0 = 1.26（PackingAuto2:463）。

## 3. HOL 步骤 × 树内落点表（OCBICBY.hl:2506–2697 全覆盖）

| HOL 步骤 | 树内落点 | 状态 |
|---|---|---|
| `vv_inj_lemma` + `PERIODIC_PROPERTY`（`v (i%k) = v i`） | `w5sg2_periodic_mod`（= LA22 既有 `la22periodic_mod` 的自含副本，private 不可跨块引用）+ `hBB.2.1` | ✓ 本波真证 |
| `IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3` ×2（QKNVMLB.hl:3447） | `w5sg2_not_collinear`（LA35:863 体逐字移植）→ `w5sg2_nonparallel_annulus`（LA4 `nonparallel_ball_annulus_aux` 逐字，cstab=3.01）→ `w5sg2_norm_bounds`（LA4 twin）+ `w5sg2_suc_mod_not_eq`（LA35:852 twin）；周期回迁用 `la22periodic_mod` 等价副本 | ✓ 本波真证（闭包外件就地重制） |
| `AZIM_DIHV_SAME_STRONG`（Polar_fan） | **改道规避**：不经 dihV，直接 `azim_master`（Azim.lean:1000，闭包内）+ `exists_on3_eq_smul`（Azim.lean:273） | ✓ 改道（净件） |
| `DIHV_EQ_DIH_Y`（Merge_ineq） | **改道规避**：投影点积坐标直算 `hB3/hC3/hAB/hAC/hBC/hP`（`inner_eq_dot` + `dotProduct_add/smul_dotProduct` 等 Mathlib 名） | ✓ 改道（净件） |
| `delta4_y_imp_obtuse` / `delta_x4_imp_obtuse`（atn2 sign kit） | **改道规避**：cos(azim) < 0 + `azim_master` 的 0 ≤ azim < 2π 直接给 azim ∈ (π/2, 3π/2)（`Real.cos_nonneg_of_neg_pi_div_two_le_of_le` + `Real.cos_periodic`） | ✓ 改道（净件） |
| `delta_x4_decreasing`（OCBICBY.hl:2486：x4 槽斜率 −2x1） | absorbed 进 `w5sg2_delta4_cases`（真 x4 ≥ cstab² 时只需证 x4 := cstab² 情形；`w5sg2_delta4_s1/s3/s5` 的仿射分解恒等式含该项） | ✓ absorbed（真证） |
| 证书 `1117202051`（对边 =2 对）/ `4559601669`（y2y3 =2）/ `4559601669b`（y1y6 面 =2） | `w5sg2_delta4_s1`/`_s3`(+σ-sym `w5sg2_delta4_sym3`)/`_s5`(+τ-sym `w5sg2_delta4_sym2`) + 总装 `w5sg2_delta4_cases`（六析取顺序 = hears 六析取顺序） | ✓ 本波真证（证书箱逐字数值：2.52 / 3.01 / 9.0601 / 6.3504） |
| `scs_lb_2` 两处（2 ≤ dist(vi,vu), 2 ≤ dist(vi,v(k−1))） | **不需要**（本波箱算术仅用上界与 ‖v i‖ ≥ 2；HOL 侧它们只服务证书 y-箱下界） | ✓ 规避 |
| `Tame_lemmas.delta_y_pos`（0 ≤ delta_y 腿） | **不需要**（azim_master 路线无 Cayley–Menger 非负腿） | ✓ 规避 |
| 边界：非退化 r1/r2 > 0 | `hnc1`/`hnc2`（= 上面 not_collinear 件）喂 `azim_master` 的 `(¬Collinear3 → 0 < r)` 槽 | ✓ |

覆盖率：HOL 体 2506–2697 每一 `INTRO_TAC/MRESA/ENOUGH_TO_SHOW/SUBGOAL` 步均入表；
无「缺」项——要么有净落点、要么落本波新件、要么改道规避（理由见 §2）。

## 4. 新件清单（16 段，全部 private `w5sg2_*`、零 sorry/admit/native_decide）

| 件 | 陈述要点 | HOL 对应 / 落点 |
|---|---|---|
| `w5sg2_periodic_mod` | `Periodic f n → f (m % n) = f m` | LA22 既有 `la22periodic_mod` 自含副本（private 作用域） |
| `w5sg2_norm_bounds` | `v ∈ ballAnnulus → 2 ≤ ‖v‖ ≤ 2*h0` | LA4 `ballAnnulus_norm_bounds`（dih2k.hl twin） |
| `w5sg2_suc_mod_not_eq` | `1 < k → i % k ≠ (i+1) % k` | LA35:852 `SUC_MOD_NOT_EQ_p35` twin（QKNVMLB.hl:3431） |
| `w5sg2_nonparallel_annulus` | 环带两点 + 2 ≤ ‖v−w‖ ≤ cstab → ¬Collinear3 0 v w | LA4 `nonparallel_ball_annulus_aux`（dih2k.hl:635 核） |
| `w5sg2_not_collinear` | isScs+BBs+3<k → ¬Collinear {0, vv (i%k), vv ((i+1)%k)} | LA35:863 `IS_SCS_NOT_COLLINEAR_BBs_CASE_LE_PRIME_3_p35`（QKNVMLB.hl:3447） |
| `w5sg2_delta4_sym2` | τ-sym：δ(x1,x2,x3,x4,x5,x6) = δ(x1,x3,x2,x4,x6,x5) | OCBICBY.hl:2597 三等式之一（REAL_ARITH 同款） |
| `w5sg2_delta4_sym3` | σ-sym：δ = δ(x1,x5,x6,x4,x2,x3) | 同上 |
| `w5sg2_delta4_s1` | 箱形 1（x2=x5=4；证书 "1117202051" 槽形） | Terminal.get_main_nonlinear "1117202051" 箱 |
| `w5sg2_delta4_s3` | 箱形 3（x2=x3=4；"4559601669" 槽形） | "4559601669" 箱 |
| `w5sg2_delta4_s5` | 箱形 5（x2=x6=4；"4559601669b" 槽形） | "4559601669b" 箱 |
| `w5sg2_delta4_cases` | hears 六析取 → deltaX4(six) < 0（x1 ≥ 4、x4 ≥ 9.0601、x2..x6 ≤ 6.3504） | 三证书总装（OCBICBY.hl:2597–2662） |
| `w5sg2_ofLp_sub` | `(a−b).ofLp = a.ofLp − b.ofLp`（rfl） | w3 车道 `w3sg_ofLp_sub` twin |
| `w5sg2_dot_self` | `a.ofLp ⬝ᵥ a.ofLp = ‖a‖ * ‖a‖` | w3 车道 `w3sg_dot_self` twin |
| `w5sg2_cos_law` | 余弦定理桥：`u.ofLp ⬝ᵥ v.ofLp = (‖u‖²+‖v‖²−‖u−v‖²)/2` | w3 车道 `w3sg_cos_law` twin（HOL `w3sg` 无对应；服务 DIST_L_ZERO 语义步） |
| 主件 `SYNQIWN_p22` | 六路析取 + 两小边 ≤ 2h0 + cstab ≤ 对角距 → π/2 < azim 0 (v i) (v (i+1)) (v (i+k−1)) | OCBICBY.hl:2506 concl 逐字 |

axioms 面实测（整文件上下文，`logs/work2.txt` 原文见 Evidence §2）：
15 新件全部 `[propext, Classical.choice, Quot.sound]` 或更少
（`w5sg2_periodic_mod` = `[propext]`、`w5sg2_suc_mod_not_eq` = `[propext, Quot.sound]`）
——**零 sorryAx**。

## 5. 搬债审计（以 `docs/e2e-reachability-map.tsv` 为准）

| 项 | 结果 |
|---|---|
| `grep SYNQIWN docs/e2e-reachability-map.tsv` | **0 行**（非直源；与 w5a 六债表记录一致） |
| e2e 直源数 | **123 不变**（本 kit 零新 sorried 进锥、零出锥；目标自身非地图行） |
| 本波证明项消费的 sorried 件 | **零**（15 新件 axioms 实测无 sorryAx；主证明体消费的 azim_master / exists_on3_eq_smul / inner_eq_dot / collinear3_iff_smul / azim_eq 系列 / Mathlib 全为闭包内净件） |
| 目标公理面 | `[propext, sorryAx, Classical.choice, Quot.sound]`：sorryAx **仅**来自冻结前件类型 `main_nonlinear_terminal_v11 := sorry`（LocalAuto1:980；LA1:980 上游 opaque 债，非本车道新增；闭合前 stub 同面） |
| `SYNQIWN_p22` 消费点普查（全树 grep） | **零 Lean 消费点**：全树仅 LocalConcl.lean 三处注释（HOLD (c) 记录：LA22 twin 是 k-泛化不同陈述）与 LocalAuto1:1994 注释；LA26 装配（RRCWNSJ.hl:844 `MRESA SYNQIWN`）按 w5a §4.3 表在 W5d 装配波接入——闭合后其消费自动标准三化，无需改动 |
| 上游注意 | LA22 是 LA23 的上游（w5b1 车道同波在 LA23 工作）：本 kit 仅触 LA22 且只增 private 件 + 闭目标体，对 LA23 零陈述面影响 |

## 6. 缺口

无。目标已全真证。

## 7. 预算自报

- 工具调用 **~75 / 100**（含 1 次中期简报）；wall **~2.5h / 2.5h**。
- 编译账：LA22 基线整文件 ×1（RC=0、78 own-sorry、0 error，`logs/base_time.txt`）；
  探针 Prep.lean 迭代 ×13（prep1：abs 记号缺闭括号 + la22periodic_mod private 不可见 +
  SphereKit.deltaX4 前缀误用；prep3-5：ofLp 升出顺序（`WithLp.ofLp_add/ofLp_smul` 先于
  add_dotProduct）+ azim 原子被 hco 重写污染（改 `conv_lhs`）+ 嵌套范数的 hax 重写污染
  （改 `hAv` 广播引理 + `rw [← hax] at h1` 惯用）；prep8-10：`pow_le_pow_of_le_left`/
  `le_or_lt`/`mul_le_mul` 签名漂移（改 nlinarith/`not_lt.mp`）+ `Real.cos_nonneg_of_mem_Icc`
  单参形（改 `cos_nonneg_of_neg_pi_div_two_le_of_le`）+ dist_eq_norm 方向）；AxWork ×1、
  整文件 Work ×3（work1：body 误去缩进；work2 = AxWork.lean（含 #print 块）RC=0 全谱；
  work3 = 干净 Work.lean RC=0 谱面复核）。
- 纪律：主仓 tracked 零改动、零本车道 untracked（`git status` 仅并行车道 w5b1 的
  LA23 修改）；无 lake；未触 `lean/.lake/` 写路径、`/tmp/lfainteg`、`/tmp/pm12_oleans`、
  `/tmp/orch_*`、`/tmp/lane_*`、其它车道目录；探针单进程串行、nice -n 19、
  script pty 日志（读时 `tr -d '\r'`）；leanpath.txt 只读；kit 只含整文件 RC=0 内容；
  冻结陈述逐字（diff 唯一删除行 = `  sorry`）。
