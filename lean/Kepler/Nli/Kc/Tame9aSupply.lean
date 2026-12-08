import Kepler.Text.TameLpPerimeter
import Kepler.Nli.KcArithKit

/-! `Tame9a` 无条件供给层（`kc-tame9a-supply-w1`）：封装标准三 `fully_surrounded_perimeter_bound'`
+ `CRTTXAT` + `JGTDEBU4`，为 `KcArithKit` 6 条 `False_*` 行消去 `h9a`/`LpTau` 条件门。 -/

set_option autoImplicit false
namespace Kepler.Nli.KcArithKit
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-- 无条件 `Tame9a (kcH V hfan)`（复用标准三 `fully_surrounded_perimeter_bound'`，不经 `Part01:895`）。 -/
theorem kcTame9a (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) :
    Tame9a (kcH V hfan) :=
  CRTTXAT (fun V' hfan' hc' => JGTDEBU4 V' hc' hfan') V hc hfan
    (fully_surrounded_perimeter_bound' V (ESTD V) hfan
      (contravening_lp_fan_of_fan V hfan hc).2.1)

/-- 无条件 `taur_lo`：`0.4819 ≤ kcTau5`（`r > 0`，消去 `kcTau5_lo_of_tame9a` 的 `h9a` 参数）。 -/
theorem kcTau5_lo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V))
    (p q r : ℕ) (htype : typeOfNode (kcH V hfan) d = (p, q, r)) (hr : 0 < r) :
    (0.4819 : ℝ) ≤ kcTau5 V hfan d :=
  kcTau5_lo_of_tame9a V hfan hc hmain (kcTame9a V hfan hc) d hd p q r htype hr

/-- 无条件 `tausum_hi`：`Σ face-meeting τ ≤ 1.541`（消去 `kcTausumHi` 的 `LpTau`/`h9a` 参数）。 -/
theorem kcTausumHi_std (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) (hd : d ∈ dartOfFan V (ESTD V)) :
    setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541 :=
  kcTausumHi V hfan hc (lpTau_of_tame9a V hfan hc hmain (kcTame9a V hfan hc)) d hd
end Kepler.Nli.KcArithKit
