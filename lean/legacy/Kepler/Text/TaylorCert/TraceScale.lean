/-
Kepler.Text.TaylorCert.TraceScale — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**91-node 6D synthetic trace, emitted by `scripts/gen_scale.py` (untrusted).**
Node 0..5 are the six coordinates on `[0,1]`; node 6 is the constant `1`;
nodes 7..90 add `1` each step, so node `k` has exact hull `[k-6,k]`.
`traceCheck` is a single kernel `decide` over 91 local rational rules;
this module is the per-leaf cost probe for the checker.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; the only option changed is
`maxRecDepth` (kernel evaluation depth for the 91-node `decide`; an elaboration
limit, not a trust change — the default 1000 is too small, 2000 suffices).
-/
import Kepler.Text.TaylorCert.TraceSound

namespace Kepler.Text.TaylorCert
namespace TraceScale

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false
-- Kernel evaluation depth for the 91-node `decide` (elaboration limit, not a trust change).
set_option maxRecDepth 8000

def qz : QR := ⟨0, 0⟩

def q0 : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def q3 : QR := ⟨3, 0⟩
def q4 : QR := ⟨4, 0⟩
def q5 : QR := ⟨5, 0⟩
def q6 : QR := ⟨6, 0⟩
def q7 : QR := ⟨7, 0⟩
def q8 : QR := ⟨8, 0⟩
def q9 : QR := ⟨9, 0⟩
def q10 : QR := ⟨10, 0⟩
def q11 : QR := ⟨11, 0⟩
def q12 : QR := ⟨12, 0⟩
def q13 : QR := ⟨13, 0⟩
def q14 : QR := ⟨14, 0⟩
def q15 : QR := ⟨15, 0⟩
def q16 : QR := ⟨16, 0⟩
def q17 : QR := ⟨17, 0⟩
def q18 : QR := ⟨18, 0⟩
def q19 : QR := ⟨19, 0⟩
def q20 : QR := ⟨20, 0⟩
def q21 : QR := ⟨21, 0⟩
def q22 : QR := ⟨22, 0⟩
def q23 : QR := ⟨23, 0⟩
def q24 : QR := ⟨24, 0⟩
def q25 : QR := ⟨25, 0⟩
def q26 : QR := ⟨26, 0⟩
def q27 : QR := ⟨27, 0⟩
def q28 : QR := ⟨28, 0⟩
def q29 : QR := ⟨29, 0⟩
def q30 : QR := ⟨30, 0⟩
def q31 : QR := ⟨31, 0⟩
def q32 : QR := ⟨32, 0⟩
def q33 : QR := ⟨33, 0⟩
def q34 : QR := ⟨34, 0⟩
def q35 : QR := ⟨35, 0⟩
def q36 : QR := ⟨36, 0⟩
def q37 : QR := ⟨37, 0⟩
def q38 : QR := ⟨38, 0⟩
def q39 : QR := ⟨39, 0⟩
def q40 : QR := ⟨40, 0⟩
def q41 : QR := ⟨41, 0⟩
def q42 : QR := ⟨42, 0⟩
def q43 : QR := ⟨43, 0⟩
def q44 : QR := ⟨44, 0⟩
def q45 : QR := ⟨45, 0⟩
def q46 : QR := ⟨46, 0⟩
def q47 : QR := ⟨47, 0⟩
def q48 : QR := ⟨48, 0⟩
def q49 : QR := ⟨49, 0⟩
def q50 : QR := ⟨50, 0⟩
def q51 : QR := ⟨51, 0⟩
def q52 : QR := ⟨52, 0⟩
def q53 : QR := ⟨53, 0⟩
def q54 : QR := ⟨54, 0⟩
def q55 : QR := ⟨55, 0⟩
def q56 : QR := ⟨56, 0⟩
def q57 : QR := ⟨57, 0⟩
def q58 : QR := ⟨58, 0⟩
def q59 : QR := ⟨59, 0⟩
def q60 : QR := ⟨60, 0⟩
def q61 : QR := ⟨61, 0⟩
def q62 : QR := ⟨62, 0⟩
def q63 : QR := ⟨63, 0⟩
def q64 : QR := ⟨64, 0⟩
def q65 : QR := ⟨65, 0⟩
def q66 : QR := ⟨66, 0⟩
def q67 : QR := ⟨67, 0⟩
def q68 : QR := ⟨68, 0⟩
def q69 : QR := ⟨69, 0⟩
def q70 : QR := ⟨70, 0⟩
def q71 : QR := ⟨71, 0⟩
def q72 : QR := ⟨72, 0⟩
def q73 : QR := ⟨73, 0⟩
def q74 : QR := ⟨74, 0⟩
def q75 : QR := ⟨75, 0⟩
def q76 : QR := ⟨76, 0⟩
def q77 : QR := ⟨77, 0⟩
def q78 : QR := ⟨78, 0⟩
def q79 : QR := ⟨79, 0⟩
def q80 : QR := ⟨80, 0⟩
def q81 : QR := ⟨81, 0⟩
def q82 : QR := ⟨82, 0⟩
def q83 : QR := ⟨83, 0⟩
def q84 : QR := ⟨84, 0⟩
def q85 : QR := ⟨85, 0⟩
def q86 : QR := ⟨86, 0⟩
def q87 : QR := ⟨87, 0⟩
def q88 : QR := ⟨88, 0⟩
def q89 : QR := ⟨89, 0⟩
def q90 : QR := ⟨90, 0⟩

theorem qz_toQ : qz.toQ = 0 := by norm_num [qz, QR.toQ]
theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q84_toQ : q84.toQ = 84 := by norm_num [q84, QR.toQ]
theorem q90_toQ : q90.toQ = 90 := by norm_num [q90, QR.toQ]

/-- The 6D unit box `[0,1]^6`. -/
def box6 : Box 6 := ⟨fun _ => qz, fun _ => q1⟩

/-- 91 nodes: 6 coordinates, one constant, 84 additions. -/
def trace91 : Trace 6 where
  nodes := [
    ⟨.coord 0, [], ⟨qz, q1⟩⟩,
    ⟨.coord 1, [], ⟨qz, q1⟩⟩,
    ⟨.coord 2, [], ⟨qz, q1⟩⟩,
    ⟨.coord 3, [], ⟨qz, q1⟩⟩,
    ⟨.coord 4, [], ⟨qz, q1⟩⟩,
    ⟨.coord 5, [], ⟨qz, q1⟩⟩,
    ⟨.const q1, [], ⟨q1, q1⟩⟩,
    ⟨.add, [6, 6], ⟨q1, q7⟩⟩,
    ⟨.add, [7, 6], ⟨q2, q8⟩⟩,
    ⟨.add, [8, 6], ⟨q3, q9⟩⟩,
    ⟨.add, [9, 6], ⟨q4, q10⟩⟩,
    ⟨.add, [10, 6], ⟨q5, q11⟩⟩,
    ⟨.add, [11, 6], ⟨q6, q12⟩⟩,
    ⟨.add, [12, 6], ⟨q7, q13⟩⟩,
    ⟨.add, [13, 6], ⟨q8, q14⟩⟩,
    ⟨.add, [14, 6], ⟨q9, q15⟩⟩,
    ⟨.add, [15, 6], ⟨q10, q16⟩⟩,
    ⟨.add, [16, 6], ⟨q11, q17⟩⟩,
    ⟨.add, [17, 6], ⟨q12, q18⟩⟩,
    ⟨.add, [18, 6], ⟨q13, q19⟩⟩,
    ⟨.add, [19, 6], ⟨q14, q20⟩⟩,
    ⟨.add, [20, 6], ⟨q15, q21⟩⟩,
    ⟨.add, [21, 6], ⟨q16, q22⟩⟩,
    ⟨.add, [22, 6], ⟨q17, q23⟩⟩,
    ⟨.add, [23, 6], ⟨q18, q24⟩⟩,
    ⟨.add, [24, 6], ⟨q19, q25⟩⟩,
    ⟨.add, [25, 6], ⟨q20, q26⟩⟩,
    ⟨.add, [26, 6], ⟨q21, q27⟩⟩,
    ⟨.add, [27, 6], ⟨q22, q28⟩⟩,
    ⟨.add, [28, 6], ⟨q23, q29⟩⟩,
    ⟨.add, [29, 6], ⟨q24, q30⟩⟩,
    ⟨.add, [30, 6], ⟨q25, q31⟩⟩,
    ⟨.add, [31, 6], ⟨q26, q32⟩⟩,
    ⟨.add, [32, 6], ⟨q27, q33⟩⟩,
    ⟨.add, [33, 6], ⟨q28, q34⟩⟩,
    ⟨.add, [34, 6], ⟨q29, q35⟩⟩,
    ⟨.add, [35, 6], ⟨q30, q36⟩⟩,
    ⟨.add, [36, 6], ⟨q31, q37⟩⟩,
    ⟨.add, [37, 6], ⟨q32, q38⟩⟩,
    ⟨.add, [38, 6], ⟨q33, q39⟩⟩,
    ⟨.add, [39, 6], ⟨q34, q40⟩⟩,
    ⟨.add, [40, 6], ⟨q35, q41⟩⟩,
    ⟨.add, [41, 6], ⟨q36, q42⟩⟩,
    ⟨.add, [42, 6], ⟨q37, q43⟩⟩,
    ⟨.add, [43, 6], ⟨q38, q44⟩⟩,
    ⟨.add, [44, 6], ⟨q39, q45⟩⟩,
    ⟨.add, [45, 6], ⟨q40, q46⟩⟩,
    ⟨.add, [46, 6], ⟨q41, q47⟩⟩,
    ⟨.add, [47, 6], ⟨q42, q48⟩⟩,
    ⟨.add, [48, 6], ⟨q43, q49⟩⟩,
    ⟨.add, [49, 6], ⟨q44, q50⟩⟩,
    ⟨.add, [50, 6], ⟨q45, q51⟩⟩,
    ⟨.add, [51, 6], ⟨q46, q52⟩⟩,
    ⟨.add, [52, 6], ⟨q47, q53⟩⟩,
    ⟨.add, [53, 6], ⟨q48, q54⟩⟩,
    ⟨.add, [54, 6], ⟨q49, q55⟩⟩,
    ⟨.add, [55, 6], ⟨q50, q56⟩⟩,
    ⟨.add, [56, 6], ⟨q51, q57⟩⟩,
    ⟨.add, [57, 6], ⟨q52, q58⟩⟩,
    ⟨.add, [58, 6], ⟨q53, q59⟩⟩,
    ⟨.add, [59, 6], ⟨q54, q60⟩⟩,
    ⟨.add, [60, 6], ⟨q55, q61⟩⟩,
    ⟨.add, [61, 6], ⟨q56, q62⟩⟩,
    ⟨.add, [62, 6], ⟨q57, q63⟩⟩,
    ⟨.add, [63, 6], ⟨q58, q64⟩⟩,
    ⟨.add, [64, 6], ⟨q59, q65⟩⟩,
    ⟨.add, [65, 6], ⟨q60, q66⟩⟩,
    ⟨.add, [66, 6], ⟨q61, q67⟩⟩,
    ⟨.add, [67, 6], ⟨q62, q68⟩⟩,
    ⟨.add, [68, 6], ⟨q63, q69⟩⟩,
    ⟨.add, [69, 6], ⟨q64, q70⟩⟩,
    ⟨.add, [70, 6], ⟨q65, q71⟩⟩,
    ⟨.add, [71, 6], ⟨q66, q72⟩⟩,
    ⟨.add, [72, 6], ⟨q67, q73⟩⟩,
    ⟨.add, [73, 6], ⟨q68, q74⟩⟩,
    ⟨.add, [74, 6], ⟨q69, q75⟩⟩,
    ⟨.add, [75, 6], ⟨q70, q76⟩⟩,
    ⟨.add, [76, 6], ⟨q71, q77⟩⟩,
    ⟨.add, [77, 6], ⟨q72, q78⟩⟩,
    ⟨.add, [78, 6], ⟨q73, q79⟩⟩,
    ⟨.add, [79, 6], ⟨q74, q80⟩⟩,
    ⟨.add, [80, 6], ⟨q75, q81⟩⟩,
    ⟨.add, [81, 6], ⟨q76, q82⟩⟩,
    ⟨.add, [82, 6], ⟨q77, q83⟩⟩,
    ⟨.add, [83, 6], ⟨q78, q84⟩⟩,
    ⟨.add, [84, 6], ⟨q79, q85⟩⟩,
    ⟨.add, [85, 6], ⟨q80, q86⟩⟩,
    ⟨.add, [86, 6], ⟨q81, q87⟩⟩,
    ⟨.add, [87, 6], ⟨q82, q88⟩⟩,
    ⟨.add, [88, 6], ⟨q83, q89⟩⟩,
    ⟨.add, [89, 6], ⟨q84, q90⟩⟩,
  ]
  root := 90

theorem trace91_check : traceCheck box6 trace91 = true := by decide

theorem trace91_rootOut : trace91.rootOut = ⟨q84, q90⟩ := by decide

/-- Semantic payload of the checked 91-node trace at the root. -/
theorem trace91_sound :
    ∀ x ∈ box6.toSet,
      ((84 : ℚ) : ℝ) ≤ SemAt trace91 trace91.root x ∧
        SemAt trace91 trace91.root x ≤ ((90 : ℚ) : ℝ) := by
  intro x hx
  have h := traceCheck_sound trace91_check x hx
  rw [trace91_rootOut] at h
  simpa [QI.toQI, QInterval.mem, q84_toQ, q90_toQ] using h

#print axioms trace91_sound

end TraceScale
end Kepler.Text.TaylorCert
