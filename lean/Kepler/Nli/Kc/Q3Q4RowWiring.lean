import Kepler.Nli.KcArithKit
import Kepler.Nli.Kc.BatchAPBridge
import Kepler.Nli.Kc.Tame9aSupply
import Kepler.Nli.Kc.QuadIneqBridge
import Kepler.Nli.Kc.Q3Q4PerDart
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Root573

/-!
  Kepler/Nli/Kc/Q3Q4RowWiring — lane `kc-q3q4-bridge-w1` 阶段 K2（2026-12-10）。

  `NliKcblrqcSplit.lean` 的 13 条 r=0 行（13 B 组 Q3/P1/Q4 行）的
  `_of_*` 接线：**冻结陈述逐字不动**，在 split 文件之外给出
  「供给 ⟹ 冻结结论」的条件定理。每条的供给 = `KcQ3PerDart`/`KcQ4PerDart`
  （K1 的逐 4-dart 原子）+ 已落库的 node 原子：

  * `p1`（LP #88 `3296257235`，`C3296257235.lpp1_proved`）经
    `BatchAPBridge.kcAtomP1`；
  * `p2`（LP #87 `8519146937`，`C8519146937.lpp2_proved`）经
    `BatchAPBridge.kcAtomP2`；
  * `azimp_lo`（LP #90 `5735387903`，`C5735387903.lp573_proved`）经本模块
    `kcAtomAzPlo`（`kcAzimTriLo_of_lp573` + 三角 dart 均值）；
  * `p3`（LP #86 `4667071578`）在本阶段仍作显式前提 `hP3`
    （证书消费版见 K3 `Q3Q4RowWiring2.lean`）。

  行模板全部来自 `KcArithKit`（`kcRowR0_*`，HOL `KCBLRQC.vhl:741-878`
  的精确有理线性组合）。13 条行：`(0,4,0) (0,5,0) (1,2,0) (1,4,0)
  (2,1,0) (2,3,0) (3,1,0) (3,2,0) (3,3,0) (4,1,0) (4,2,0) (5,1,0)
  (6,1,0)`。

  信任：零 `axiom`/`sorry`/`admit`/`native_decide`；本模块不引用
  `nliLp_4667071578`（其 `sorry` 证明不进入项）。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Kc.Q3Q4RowWiring

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Nli.KcQuadBridge
open Kepler.Nli.Kc.BatchAPBridge (kcAtomP1 kcAtomP2)

noncomputable section

/-! ## §1 逐 dart 桥与盒（`KcArithKit` 行模板的 node 原子原料） -/

/-- 逐 dart tau 桥：三角 dart 上 `tauVEF_p2 (face y) = taum (y1..y6)`。
（同 `BatchAPBridge.dart_tau_eq_taum`，本模块自持副本以保持 import 面最小。） -/
private theorem dart_tau_eq_taum (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) {y : V3 × V3}
    (hy : y ∈ dartsK 3 (kcH V hfan)) :
    tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      = taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
          (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hy
  have h1 := dart3_tauFan_eq_taum hfan hfs hsub hy hnn
  have h2 : tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
      = Kepler.Text.LP.GeoCore.Point.lptauFan V (ESTD V) ((kcH V hfan).face y) := by
    unfold Kepler.Text.LP.GeoCore.Point.lptauFan
    rw [abs_of_nonneg hnn]
  rw [h2]
  exact h1

/-- 逐 dart azim 桥：三角 dart 上 `azimDart y = dihY (yFan y)`。 -/
private theorem dart_azim_eq_dihY (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) (hy3 : y ∈ dartsK 3 (kcH V hfan)) :
    azimDart V (ESTD V) y
      = dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
          (y5Fan V (ESTD V) y) (y6Fan y) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have haz := azimDart_eq_dihY_clean hfan hfs hy1
  rw [haz, y4p_eq_y4 hfan hy3]

/-- 三角 dart 的 `[2, 2.52]^6` y-box。 -/
private theorem ybox6 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ (2.52 : ℝ)) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ (2.52 : ℝ)) := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hE : ESTD V = ESTD V := rfl
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan hE hy1, hh0]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan hE hy1, hh0]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 hE hy1, hh0]⟩⟩

/-- 把 kit 的 `2`-字面 y-box 抬成 StmtBridge 的 `2.0` 形。 -/
private theorem up02 {y : ℝ} (h : (2 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ)) :
    (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) := ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ## §2 两个 node 原子（p1/p2 已在 `BatchAPBridge`；本模块补 `azimp_lo`） -/

/-- `azimp_lo` node 原子：`0.852 ≤ kcAzim3`（LP #90 `5735387903` 的三角 dart
下界经均值提升；`p > 0` 保证三角 dart 集非空）。 -/
theorem kcAtomAzPlo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hp : 0 < p) :
    (0.852 : ℝ) ≤ kcAzim3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hns : (triDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN3]; omega
  rw [kcAzim3]
  refine mean_ge_of_forall (triDarts_finite (kcH V hfan) d) hns ?_
  intro y hy
  have hyd : y ∈ dartOfFan V (ESTD V) :=
    Set.mem_union_right _ (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1))
  exact le_of_lt (Kepler.Nli.Kc.kcAzimTriLo_of_lp573
    Kepler.Text.TaylorSecond.NLI6.C5735387903.lp573_proved V hfan y hc hyd hy.2)

/-! ## §3 13 条 r=0 行的接线（冻结陈述形） -/

/-- 冻结行 `(0,4,0)`（`nliKcblrqcR0_0_4`）：`Q3` 逐 dart 供给 ⟹
`bTame 0 4 ≤ Σ τ`。 -/
theorem nliKcblrqcR0_0_4_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 4, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 0 4 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_0_4 hmain V hfan hc d hd htype
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)

/-- 冻结行 `(0,5,0)`（`nliKcblrqcR0_0_5`）。 -/
theorem nliKcblrqcR0_0_5_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 5, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 0 5 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_0_5 hmain V hfan hc d hd htype
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)

/-- 冻结行 `(1,4,0)`（`nliKcblrqcR0_1_4`）：p1 + Q3 + azimp_lo。 -/
theorem nliKcblrqcR0_1_4_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 4, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 1 4 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_1_4 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 1 4 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 1 4 0 htype (by norm_num))

/-- 冻结行 `(2,3,0)`（`nliKcblrqcR0_2_3`）：p1 + Q3 + azimp_lo。 -/
theorem nliKcblrqcR0_2_3_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 3, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 2 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_2_3 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 2 3 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 2 3 0 htype (by norm_num))

/-- 冻结行 `(3,2,0)`（`nliKcblrqcR0_3_2`）：p1 + Q3。 -/
theorem nliKcblrqcR0_3_2_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 2, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 3 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_3_2 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 3 2 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)

/-- 冻结行 `(3,3,0)`（`nliKcblrqcR0_3_3`）：p1 + Q3 + azimp_lo。 -/
theorem nliKcblrqcR0_3_3_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 3, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 3 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_3_3 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 3 3 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 3 3 0 htype (by norm_num))

/-- 冻结行 `(4,1,0)`（`nliKcblrqcR0_4_1`）：p1 + Q3。 -/
theorem nliKcblrqcR0_4_1_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 1, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 4 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_4_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 4 1 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)

/-- 冻结行 `(4,2,0)`（`nliKcblrqcR0_4_2`）：p1 + Q3 + azimp_lo。 -/
theorem nliKcblrqcR0_4_2_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 2, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 4 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_4_2 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 4 2 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 4 2 0 htype (by norm_num))

/-- 冻结行 `(5,1,0)`（`nliKcblrqcR0_5_1`）：p1 + Q3。 -/
theorem nliKcblrqcR0_5_1_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (5, 1, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 5 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_5_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 5 1 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)

/-- 冻结行 `(6,1,0)`（`nliKcblrqcR0_6_1`）：p1 + Q3 + azimp_lo。 -/
theorem nliKcblrqcR0_6_1_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (6, 1, 0))
    (hQ3 : KcQ3PerDart V hfan d) :
    bTame 6 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_6_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 6 1 0 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 6 1 0 htype (by norm_num))

/-- 冻结行 `(3,1,0)`（`nliKcblrqcR0_3_1`）：p2 + Q4（p3 版见 K3）。 -/
theorem nliKcblrqcR0_3_1_of_q4 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 1, 0))
    (hQ4 : KcQ4PerDart V hfan d) :
    bTame 3 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_3_1 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 3 1 0 htype (by norm_num))
    (kcQ4_mean V hfan hc hd htype (by norm_num) hQ4)

/-- 冻结行 `(1,2,0)`（`nliKcblrqcR0_1_2`）：p2 + p3（前提）+ Q4。 -/
theorem nliKcblrqcR0_1_2_of_q4 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 2, 0))
    (hP3 : (-0.724 : ℝ) ≤ kcTau3 V hfan d - 0.507 * kcAzim3 V hfan d)
    (hQ4 : KcQ4PerDart V hfan d) :
    bTame 1 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_1_2 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 1 2 0 htype (by norm_num))
    hP3
    (kcQ4_mean V hfan hc hd htype (by norm_num) hQ4)

/-- 冻结行 `(2,1,0)`（`nliKcblrqcR0_2_1`）：p2 + p3（前提）+ Q4 + azimp_lo。 -/
theorem nliKcblrqcR0_2_1_of_q4 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 1, 0))
    (hP3 : (-0.724 : ℝ) ≤ kcTau3 V hfan d - 0.507 * kcAzim3 V hfan d)
    (hQ4 : KcQ4PerDart V hfan d) :
    bTame 2 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_2_1 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 2 1 0 htype (by norm_num))
    hP3
    (kcQ4_mean V hfan hc hd htype (by norm_num) hQ4)
    (kcAtomAzPlo V hfan hc d hd 2 1 0 htype (by norm_num))

#print axioms kcAtomAzPlo
#print axioms nliKcblrqcR0_0_4_of_q3
#print axioms nliKcblrqcR0_0_5_of_q3
#print axioms nliKcblrqcR0_1_4_of_q3
#print axioms nliKcblrqcR0_2_3_of_q3
#print axioms nliKcblrqcR0_3_2_of_q3
#print axioms nliKcblrqcR0_3_3_of_q3
#print axioms nliKcblrqcR0_4_1_of_q3
#print axioms nliKcblrqcR0_4_2_of_q3
#print axioms nliKcblrqcR0_5_1_of_q3
#print axioms nliKcblrqcR0_6_1_of_q3
#print axioms nliKcblrqcR0_3_1_of_q4
#print axioms nliKcblrqcR0_1_2_of_q4
#print axioms nliKcblrqcR0_2_1_of_q4

end

end Kepler.Nli.Kc.Q3Q4RowWiring
