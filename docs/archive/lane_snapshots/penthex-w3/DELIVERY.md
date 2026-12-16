# penthex-w3 交付（2026-11-13 晚，fresh 第二次接管）—— rebase 后增量 = 2 件微积分件

> 本文件为第二版（20:55）。第一版所记 8 件中，6 件与已落库版本**逐字节收敛**（见下
> 「与在飞车道的收敛说明」）；对当前 HEAD 的真实增量 = **2 件**：
> `SECOND_DERIVATIVE_TEST_p19` + `deriv_form_taud_D2_p19`（④ 号断点的两笔导数债，本车道清偿）。
> 收工遵编排者 20:20 NOTE：停止证明工作，本文件后即无增量动作。

## 任务面核对（对照编排者 20:20 NOTE + git 实况）

- w1 四件（126/lemma_5546286427/mu_clauses/126 镜像）已由编排者落库 `0c7da7de`（闸全绿）；
- w2 两件（135 镜像对）已落库 `73970943`（闸全绿）；
- **本车道被派验收的 w1 快照 b/ 是带 10 个 error 的旧 WIP**（工单所称「两件成品」实为 4 件、
  且 0 件可编译：双剂 rw、rfl 充 ≤、rw 忘 at、rw 方向反、前向引用 deltaX_perm_p19）。
  本车道逐一修复并验证至恰标准三——事后 diff 证明这些修复与 w1 最终交付/已落库版本
  **逐字节相同**（见 logs/patch-1/2/3 与 patch-4 的收敛）。
- 据此，patch-1/2/3（相对旧 HEAD ed62b86a）**作废**，唯一有效交付 = `patch-4.diff`
  （相对当前 HEAD，287 行，`git apply --check` PASS，删除面恰 2 sorry）。

## patch-4.diff（唯一交付补丁）

两件真证（`lean/Kepler/Text/LocalAuto19.lean`，+~270/−4）：

1. `SECOND_DERIVATIVE_TEST_p19`（HOL pent_hex.hl:620，通用二阶导检验，~55 行）
   - 陈述：z ∈ 开集 s，f'、f'' 在 s 上逐点导，f'' 在 z 连续，f 在 s 上于 z 取最小
     ⇒ f' z = 0 ∧ 0 ≤ f'' z。
   - 证法：前半 Fermat（`IsLocalMin.hasDerivAt_eq_zero`，`Filter.Eventually.of_mem` 接局部最小）；
     后半反证：f'' z < 0 → 由连续取球 U 使 f'' < 0，取 r = min u v / 2，
     MVT（`exists_deriv_eq_slope`）两次：对 f' 于 [z,c] 得 f' c < 0，再对 f 于 [z,z+r]
     得 f(z+r) < f z，与最小性矛盾。纯 Mathlib。
2. `deriv_form_taud_D2_p19`（HOL pent_hex.hl:424，taud 的二阶导，~135 行）
   - 陈述：derivedForm (0<deltaY ∧ 0<y1 ∧ 0≤y2 ∧ 0≤y3)
     (λ q, taudD1numX(q²…)/√(delta_y q…)) (taudD2numX(y1²…)/√(delta_y y1…)^3) y1 univ。
   - 证法：分子三项（−0.07Δ / (1/2)μ·Δ1·2·√(q²) / sol0/(2h0−2)·√Δ）组件求导
     （复用 `deltaY_hasDerivAt_p19`、deltaX1(q²) 的线性化、`Real.hasDerivAt_sqrt` 链、
     muY 展开），乘法/数乘/加法规则组装，`HasDerivAt.div` 商法则，
     收尾 `div_eq_div_iff` × t³ → `field_simp` → `ring`。
   - 数值验证过恒等式（Python 有限差分 ~1e-5），纯战术攻坚，非数学问题。
   - 攻坚记录（后续车道可抄，详见第一版 DELIVERY 与 compile3 轮次）：
     congr_deriv 的裸 by 块会让 g' 元变量被 simp 自反实例化（必须 ascribe 整型）；
     div 的函数形是 Pi.div，用 `congr_of_eventuallyEq`+`Eventually.of_forall` 桥；
     comp 证出的导数其 d x 是 comp-redex（simp only 加 Function.comp_apply）；
     `set` 不重写旧 ne 假设（另立 `have ht0 : t ≠ 0 := hsΔne` 走 defeq）；
     `2*h0−2` 先归一 0.52，否则 field_simp 留复合逆元 (−1+h0)⁻¹。

## 探针终态（logs/probe3.log，对 patch-4 字节同样的文件）

两件新证 + 已落库 6 件全部恰 = [propext, Classical.choice, Quot.sound]。
仍带 sorryAx（存量，未动）：terminal_hex_{234,126,135}_reduction_p19 / OWZLKVY4_p19 /
taud_minimizer_terminal_hex_cases_p19。

## 断点状态更新（重要，修正编排者 20:20 NOTE 第 3 条）

- ④ `taud_minimizer_terminal_hex_cases` 的「两导数 sorry」债主 = SECOND_DERIVATIVE_TEST +
  deriv_form_taud_D2，**本车道已双双证净**。该件剩余依赖：OWZLKVY4（仍 BLOCKED，见下）+
  `taud_x_taud`（树内无）+ DB 6877738680/9692636487（LocalAuto1:1685/1679，可直接取）。
  另 `taud_minimizer_cases_p19` 本体（~150 行装配）kit 已齐（taud_minimizer/D1_ALT/D2/D3/
  SECOND_DERIVATIVE_TEST/delta_y_continuous 全净），建议下代车道直接做。
- ② `OWZLKVY4_p19` 仍 BLOCKED：HOL pent_hex.hl:216-287 两分支都卡在未移植 tau_x 套件
  （`Terminal.taum_taum_x`、`tau_x_tau_residual_x_general`←`rhazim_x_div_sqrtdelta_posbranch`、
  `EAR_DELTA_X4`，树内均无）。本树 `taum` 是 solY/lnazim 真定义，无捷径。
- ⑦ `terminal_hex_234_reduction` 未动工（依赖 taud_minimizer_terminal_hex_cases）。

## 与在飞车道的收敛说明（勘误记录）

本车道开工时工单给定 w1 快照 b/ 为验收对象；该快照是 w1 假失败抢救出的**旧 WIP**
（SORRY-adjacent 状态：四件新证代码在、但 10 处 elaboration 错误使整文件不可编译）。
本车道逐一修复（全部最小改动、照 w1 原思路），事后与落库版本 diff = 空。
教训（与 §7.1-22 一致）：**快照 ≠ 终态**，验收前必先独立直编；w1 最终交付（假失败存活）
才是与落库一致的版本。

## 纪律自查

- 主仓 tracked：本车道只 transient 覆盖 `lean/Kepler/Text/LocalAuto19.lean` 用于装池，
  每次 `git checkout` 还原。工作目录现状 ` M lean/Kepler/Text/LocalAuto22.lean`
  系 **t5body-w1 车道所为**（+396 行，带其注记），非本车道触碰，未还原、留编排者定夺。
- 装池：`.lake/build/lib/lean/Kepler/Text/LocalAuto19.olean` 已更新为本交付字节
  （旧池备份 /tmp/LocalAuto19.olean.bak3）。
- 三批 patch（1/2/3）保留备查但**作废**；patch-4 为唯一交付。
- 1 lean 并发、orch_guard 每次编译前 source、直编禁 lake build：全程遵守。

## 验收口径（供编排者复跑）

```
git apply --check patch-4.diff                                  # PASS（已对 39f8cae4 HEAD 验证）
cd lean && lake env lean /tmp/penthex-w3/b/LocalAuto19.lean     # RC=0 / 0 error（compile3.log，patch-4 字节相同）
lake env lean /tmp/penthex-w3/Probe19.lean                      # 8 件恰标准三（probe3.log）
```
