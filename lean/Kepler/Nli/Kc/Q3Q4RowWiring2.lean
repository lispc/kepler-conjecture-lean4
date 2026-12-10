import Kepler.Nli.KcArithKit
import Kepler.Nli.Kc.BatchAPBridge
import Kepler.Nli.Kc.Tame9aSupply
import Kepler.Nli.Kc.QuadIneqBridge
import Kepler.Nli.Kc.Q3Q4PerDart
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Root573

/-!
  Kepler/Nli/Kc/Q3Q4RowWiring2 — lane `kc-q3q4-bridge-w1` 阶段 K3（2026-12-10）。

  * 3 条 Q4 行（`R0_3_1` / `R0_1_2` / `R0_2_1`）的冻结结论接线：
    - `_of_q4`：`KcQ4PerDart` 供给（K1 的逐 4-dart 原子）⟹ 冻结行；
    - `_of_certs`：`R0_1_2`/`R0_2_1` 额外消费 p3 证书前提
      `hp3 : CertifiedIneqHolds "4667071578"`（LP #86，`lpIneqStatement_086`）。
      本模块**不导入** `nliLp_4667071578`（其证明仍 `sorry`）；p3 只作为显式
      假设传入并经 `kcAtomP3_of_certified` 变成 node 原子，故 `sorryAx` 不进入项；
    - `_of_htauq`（`R0_3_1`）：直接按 Q4 桥（`kcQ4PerDart_of_htauq`，htauq +
      hsplit 前提，D1 债）消费，不把 kcQ4PerDart 作不透明供给。
  * 3 条 r>0 False 行（`(3,1,2)`/`(3,2,1)`/`(4,1,1)`）的冻结结论接线：
    `Tame9a` 无条件供给（`Tame9aSupply.kcTau5_lo`/`kcTausumHi_std`，
    `TameLpPerimeter:27` 已标准三）+ p1 + Q3 + azimp_lo。

  冻结陈述一律照 `NliKcblrqcSplit.lean` 逐字（含 `hypermapOfFanTl` 拼写），
  本模块不改 split 文件。信任：零 `axiom`/`sorry`/`admit`/`native_decide`。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Kc.Q3Q4RowWiring2

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Nli.KcQuadBridge
open Kepler.Nli.Kc.BatchAPBridge (kcAtomP1 kcAtomP2)

noncomputable section

/-! ## §1 逐 dart 桥、盒与 azimp_lo（K3 自持副本，保持与 K2 模块独立） -/

/-- 逐 dart tau 桥：三角 dart 上 `tauVEF_p2 (face y) = taum (y1..y6)`。 -/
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

/-- `azimp_lo` node 原子：`0.852 ≤ kcAzim3`（LP #90 `5735387903`）。 -/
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

/-- **p3 node 原子（证书前提版）**：`hp3 : CertifiedIneqHolds "4667071578"`
（LP #86 `lpIneqStatement_086`）⟹ `−0.724 ≤ kcTau3 − 0.507·kcAzim3`
（同 `BatchAPBridge.kcAtomP2` 的均值装配；只消费前提，不引用任何 sorry 证明）。 -/
theorem kcAtomP3_of_certified (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V)) (p q r : ℕ)
    (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hp : 0 < p)
    (hp3 : Kepler.Assembly.CertifiedIneqHolds "4667071578") :
    (-0.724 : ℝ) ≤ kcTau3 V hfan d - 0.507 * kcAzim3 V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  have hN3 := triDarts_ncard_eq V hfan hc hd p q r htype
  have hfins := triDarts_finite (kcH V hfan) d
  have hns : (triDarts (kcH V hfan) d).ncard ≠ 0 := by rw [hN3]; omega
  have hconv1 : ((-507 : ℝ) / 1000) = -0.507 := by norm_num
  have hconv2 : ((181 : ℝ) / 250) = 0.724 := by norm_num
  have hst : Kepler.Assembly.lpIneqStatement_086 := hp3
  have hper : ∀ y ∈ triDarts (kcH V hfan) d,
      0 ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y)
        + ((-507 : ℝ) / 1000) * azimDart V (ESTD V) y + ((181 : ℝ) / 250) := by
    intro y hy
    have hyk : y ∈ dartsK 3 (kcH V hfan) :=
      ⟨node_mem_darts (kcH V hfan) hHd hy.1, hy.2⟩
    have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem hyk.1
    have htau := dart_tau_eq_taum hmain V hfan hc hyk
    have haz := dart_azim_eq_dihY V hfan hc hyd1 hyk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6 hmain V hfan hc hyd1
    have hlp := hst (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
      (y5Fan V (ESTD V) y) (y6Fan y)
      (up02 b1) (up02 b2) (up02 b3) (up02 b4) (up02 b5) (up02 b6)
    rw [htau, haz]
    linarith
  have hcombo := mean_combo_of_forall V hfan (triDarts (kcH V hfan) d)
    ((-507 : ℝ) / 1000) ((181 : ℝ) / 250) hfins hns hper
  rw [hconv1, hconv2] at hcombo
  unfold kcTau3 kcAzim3
  linarith

/-! ## §2 3 条 Q4 行（冻结陈述形） -/

/-- 冻结行 `(3,1,0)`（`nliKcblrqcR0_3_1`）：p2 + Q4 供给。 -/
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

/-- 冻结行 `(3,1,0)`（Q4 桥版）：几何字典（htauq + htauq_f + hsplit）⟹ 冻结行。
`hlpfan`/`hlpineq` 是 D1 端口 `ineq119TauVEF` 的 LP 前提。 -/
theorem nliKcblrqcR0_3_1_of_htauq (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 1, 0))
    (hlpfan : LpFan V (ESTD V)) (hlpineq : Kepler.Assembly.LpIneqs)
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y y)
    (htauq_f : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y
        (fFanPairExt 0 V (ESTD V) y))
    (hsplit : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4AzimSplit V (ESTD V) y) :
    bTame 3 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  nliKcblrqcR0_3_1_of_q4 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4.kcQ4PerDart_of_htauq V hfan hlpfan hlpineq hmain hc hd
      htauq htauq_f hsplit)

/-- 冻结行 `(1,2,0)`（`nliKcblrqcR0_1_2`）：p2 + p3 证书前提 + Q4 供给。 -/
theorem nliKcblrqcR0_1_2_of_certs (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 2, 0))
    (hp3 : Kepler.Assembly.CertifiedIneqHolds "4667071578")
    (hQ4 : KcQ4PerDart V hfan d) :
    bTame 1 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_1_2 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 1 2 0 htype (by norm_num))
    (kcAtomP3_of_certified hmain V hfan hc d hd 1 2 0 htype (by norm_num) hp3)
    (kcQ4_mean V hfan hc hd htype (by norm_num) hQ4)

/-- 冻结行 `(2,1,0)`（`nliKcblrqcR0_2_1`）：p2 + p3 证书前提 + Q4 + azimp_lo。 -/
theorem nliKcblrqcR0_2_1_of_certs (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 1, 0))
    (hp3 : Kepler.Assembly.CertifiedIneqHolds "4667071578")
    (hQ4 : KcQ4PerDart V hfan d) :
    bTame 2 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  kcRowR0_2_1 hmain V hfan hc d hd htype
    (kcAtomP2 hmain V hfan hc d hd 2 1 0 htype (by norm_num))
    (kcAtomP3_of_certified hmain V hfan hc d hd 2 1 0 htype (by norm_num) hp3)
    (kcQ4_mean V hfan hc hd htype (by norm_num) hQ4)
    (kcAtomAzPlo V hfan hc d hd 2 1 0 htype (by norm_num))

/-- 冻结行 `(1,2,0)`（Q4 桥 + p3 证书前提版）：几何字典（htauq + htauq_f +
hsplit）与 `hp3` 都在前提里显式传入，结论 = 冻结行。 -/
theorem nliKcblrqcR0_1_2_of_htauq_certs (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 2, 0))
    (hlpfan : LpFan V (ESTD V)) (hlpineq : Kepler.Assembly.LpIneqs)
    (hp3 : Kepler.Assembly.CertifiedIneqHolds "4667071578")
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y y)
    (htauq_f : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y
        (fFanPairExt 0 V (ESTD V) y))
    (hsplit : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4AzimSplit V (ESTD V) y) :
    bTame 1 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  nliKcblrqcR0_1_2_of_certs hmain V hfan hc d hd htype hp3
    (Kepler.Nli.Kc.Q3Q4.kcQ4PerDart_of_htauq V hfan hlpfan hlpineq hmain hc hd
      htauq htauq_f hsplit)

/-- 冻结行 `(2,1,0)`（Q4 桥 + p3 证书前提版）。 -/
theorem nliKcblrqcR0_2_1_of_htauq_certs (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 1, 0))
    (hlpfan : LpFan V (ESTD V)) (hlpineq : Kepler.Assembly.LpIneqs)
    (hp3 : Kepler.Assembly.CertifiedIneqHolds "4667071578")
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y y)
    (htauq_f : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4TauEqTauqAt V (ESTD V) hfan y
        (fFanPairExt 0 V (ESTD V) y))
    (hsplit : ∀ y ∈ quadDarts (kcH V hfan) d,
      Kepler.Nli.Kc.Q3Q4.Dart4AzimSplit V (ESTD V) y) :
    bTame 2 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) :=
  nliKcblrqcR0_2_1_of_certs hmain V hfan hc d hd htype hp3
    (Kepler.Nli.Kc.Q3Q4.kcQ4PerDart_of_htauq V hfan hlpfan hlpineq hmain hc hd
      htauq htauq_f hsplit)

/-! ## §3 3 条 r>0 False 行（冻结陈述形，Tame9a 无条件接线） -/

/-- 冻结行 `(3,1,2)`（`nliKcblrqcFalse_3_1_2`）⟹ `False`：p1 + Q3 + azimp_lo
+ `Tame9a`（`kcTau5_lo`/`kcTausumHi_std`）。 -/
theorem nliKcblrqcFalse_3_1_2_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 1, 2))
    (hQ3 : KcQ3PerDart V hfan d) : False :=
  kcRowFalse_3_1_2 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 3 1 2 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 3 1 2 htype (by norm_num))
    (kcTau5_lo V hfan hc hmain d hd 3 1 2 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

/-- 冻结行 `(3,2,1)`（`nliKcblrqcFalse_3_2_1`）⟹ `False`：同 `(3,1,2)`。 -/
theorem nliKcblrqcFalse_3_2_1_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 2, 1))
    (hQ3 : KcQ3PerDart V hfan d) : False :=
  kcRowFalse_3_2_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 3 2 1 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcAtomAzPlo V hfan hc d hd 3 2 1 htype (by norm_num))
    (kcTau5_lo V hfan hc hmain d hd 3 2 1 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

/-- 冻结行 `(4,1,1)`（`nliKcblrqcFalse_4_1_1`）⟹ `False`：p1 + Q3 +
`Tame9a`（无 azimp_lo）。 -/
theorem nliKcblrqcFalse_4_1_1_of_q3 (hmain : lp_main_estimate) (V : Set V3)
    (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) (d : V3 × V3)
    (hd : d ∈ dartOfFan V (ESTD V))
    (htype : typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 1, 1))
    (hQ3 : KcQ3PerDart V hfan d) : False :=
  kcRowFalse_4_1_1 hmain V hfan hc d hd htype
    (kcAtomP1 hmain V hfan hc d hd 4 1 1 htype (by norm_num))
    (kcQ3_mean V hfan hc hd htype (by norm_num) hQ3)
    (kcTau5_lo V hfan hc hmain d hd 4 1 1 htype (by norm_num))
    (kcTausumHi_std V hfan hc hmain d hd)

#print axioms kcAtomAzPlo
#print axioms kcAtomP3_of_certified
#print axioms nliKcblrqcR0_3_1_of_q4
#print axioms nliKcblrqcR0_3_1_of_htauq
#print axioms nliKcblrqcR0_1_2_of_certs
#print axioms nliKcblrqcR0_2_1_of_certs
#print axioms nliKcblrqcR0_1_2_of_htauq_certs
#print axioms nliKcblrqcR0_2_1_of_htauq_certs
#print axioms nliKcblrqcFalse_3_1_2_of_q3
#print axioms nliKcblrqcFalse_3_2_1_of_q3
#print axioms nliKcblrqcFalse_4_1_1_of_q3

end

end Kepler.Nli.Kc.Q3Q4RowWiring2
