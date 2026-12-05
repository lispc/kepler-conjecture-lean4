import Kepler.Nli.KcArithKit

/-!
  Kepler/Nli/Kc/QuadIneqBridge — M-07 `KcQuadIneqBridge`（车道
  semantic-close-chain-w1 阶段 2，2026-12-05）。

  ## 对象（HOL 规格）

  HOL `formal_lp/hypermap/ineqs/lp_ineqs_quads-compiled.hl:63-230` 的
  `ineq119_tauVEF`/`ineq120_tauVEF`：把 `Lp_details.quad_3862621143_revised`
  （`text_formalization/local/lp_details.hl:1732`）与
  `Lp_details.quad_4240815464_a`（:1431）+ 机器 ineq `3287695934`
  （y4' 界）转成逐 4-dart 的 tauVEF 不等式（Kc `ineq_table` 的
  `q4`/`q3` 原子，`KCBLRQC.vhl:21-29` 行模板消费）。`quad_nonlinear_v10`
  = 26 条机器 ineq 合取（lp_details.hl:30-63 的 quad_idv 清单）。

  ## 本模块交付（全部内核真证，零 sorry）

  * `KcQ3PerDart`/`KcQ4PerDart`：逐 4-dart 原子（HOL ineq120/ineq119 结论
    逐字形的 Lean 陈述；= G5 LP 模型行族 `ineq120`/`ineq119` 在 4-dart 上的
    语义（LPRecipeG5Bridge `semOf`），Kc/LP 共用同一数学）。
  * `kcQ3_mean`/`kcQ4_mean`：逐 dart → 节点均值（kit 行模板假设形
    `hQ3`/`hQ4`）的桥（`mean_combo_of_forall` + `quadDarts_ncard_eq`）。
  * `nliKcblrqcR0_0_4_of_q3PerDart`/`nliKcblrqcR0_0_5_of_q3PerDart`：
    冻结结论形的接线定理——q3/q4 供给一旦落地，对应 split 债一行闭合。

  ## 剩余原子（不在本模块伪造；详见 DELIVERY 对账）

  `KcQ3PerDart` ⟸ `quad_4240815464_a` 实例化（26 条 v10 原子 = `nliLp_*`
  open 债：6184614449/6078657299/8384429938/9893763499/5429228381/
  3508342905/2327525027/1611600345x/2608321088x + JNTEFVP 1/8425800388/
  3253650737/6723997360/1968758929/6404645741/2513405547/8293089898）
  + dart4 几何字典（`dart4_tauVEF_eq_tauq` 等，lp_ineqs_proofs-compiled.hl:2573+）
  + `3287695934`（y4' 界，`nliLp_3287695934` open）+ `ineq_tau4_tauVEF`
  （0.206 支，Lean 已有 `_std` 形 Part02.lean:4567）+ `delta_y_not_neg`。
  `KcQ4PerDart` 同构（`quad_3862621143_revised` + delta_y_sym 支）。
  26 条 v10 原子含 LP117 最重件 8293089898（2.8M 叶）——q3/q4 的无条件
  闭合 gate 在 LP 证书农场，不在本桥。

  信任：零 `axiom`/`sorry`/`admit`/`native_decide`。
-/

set_option autoImplicit false

namespace Kepler.Nli.KcQuadBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Nli.KcArithKit

noncomputable section

/-- **逐 4-dart q3 原子**（HOL `ineq120_tauVEF` 结论形：
`tauVEF (face d) + 0.7573·azim d − 1.433 ≥ 0`，量化域 = 节点 d 的
四边形面 dart 集；即 kit 行模板 `q3` 键的逐 dart 形）。 -/
def KcQ3PerDart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : Prop :=
  ∀ y ∈ quadDarts (kcH V hfan) d,
    0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      + 0.7573 * azimDart V (ESTD V) y - 1.433

/-- **逐 4-dart q4 原子**（HOL `ineq119_tauVEF` 结论形：
`tauVEF (face d) − 0.453·azim d + 0.777 ≥ 0`）。 -/
def KcQ4PerDart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (d : V3 × V3) : Prop :=
  ∀ y ∈ quadDarts (kcH V hfan) d,
    0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      - 0.453 * azimDart V (ESTD V) y + 0.777

/-- **q3 均值桥**：逐 dart 原子 ⟹ kit 行模板假设形
`1.433 ≤ kcTau4 + 0.7573·kcAzim4`（HOL `a_sum_mul` 折算：
q > 0 时 dart 集非空，均值保号）。 -/
theorem kcQ3_mean (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) {p q r : ℕ}
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hq : 0 < q)
    (h : KcQ3PerDart V hfan d) :
    (1.433 : ℝ) ≤ kcTau4 V hfan d + 0.7573 * kcAzim4 V hfan d := by
  have hfin : (quadDarts (kcH V hfan) d).Finite := quadDarts_finite _ d
  have hcard : (quadDarts (kcH V hfan) d).ncard = q :=
    quadDarts_ncard_eq V hfan hc hd p q r htype
  have hn : (quadDarts (kcH V hfan) d).ncard ≠ 0 := by
    rw [hcard]; omega
  have hcomb := mean_combo_of_forall V hfan (quadDarts (kcH V hfan) d)
    0.7573 (-1.433) hfin hn (fun y hy => by have hy' := h y hy; linarith)
  unfold kcTau4 kcAzim4
  linarith

/-- **q4 均值桥**：逐 dart 原子 ⟹ `−0.777 ≤ kcTau4 − 0.453·kcAzim4`。 -/
theorem kcQ4_mean (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) {p q r : ℕ}
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hq : 0 < q)
    (h : KcQ4PerDart V hfan d) :
    (-0.777 : ℝ) ≤ kcTau4 V hfan d - 0.453 * kcAzim4 V hfan d := by
  have hfin : (quadDarts (kcH V hfan) d).Finite := quadDarts_finite _ d
  have hcard : (quadDarts (kcH V hfan) d).ncard = q :=
    quadDarts_ncard_eq V hfan hc hd p q r htype
  have hn : (quadDarts (kcH V hfan) d).ncard ≠ 0 := by
    rw [hcard]; omega
  have hcomb := mean_combo_of_forall V hfan (quadDarts (kcH V hfan) d)
    (-0.453) 0.777 hfin hn (fun y hy => by have hy' := h y hy; linarith)
  unfold kcTau4 kcAzim4
  linarith

/-- **接线（冻结结论形）**：行 `(0,4,0)`——q3 逐 dart 原子一旦供给，
`nliKcblrqcR0_0_4`（NliKcblrqcSplit.lean:73，陈述冻结）即由本定理一行闭合。 -/
theorem nliKcblrqcR0_0_4_of_q3PerDart (hmain : lp_main_estimate)
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 4, 0))
    (hq3 : KcQ3PerDart V hfan d) :
    bTame 0 4 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_0_4 hmain V hfan hc d hd htype
    (kcQ3_mean V hfan hc hd htype (by norm_num) hq3)

/-- **接线（冻结结论形）**：行 `(0,5,0)`——同上。 -/
theorem nliKcblrqcR0_0_5_of_q3PerDart (hmain : lp_main_estimate)
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 5, 0))
    (hq3 : KcQ3PerDart V hfan d) :
    bTame 0 5 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_0_5 hmain V hfan hc d hd htype
    (kcQ3_mean V hfan hc hd htype (by norm_num) hq3)

end

end Kepler.Nli.KcQuadBridge
