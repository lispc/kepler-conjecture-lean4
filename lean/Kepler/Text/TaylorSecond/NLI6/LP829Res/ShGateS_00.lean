/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.ShGateS_00 — lane `lp-v10-residual-w1` (2026-12-09).
Packed K2 shard (1 certified leaves, 1 subtree(s)).
Generated whole-file by `emit_wave_gate.py`. Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.AlignGate

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res.ShGateS_00

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.LP829Res

set_option autoImplicit false
set_option maxHeartbeats 16000000

private theorem l0 : ∀ x, (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5).mem x → 0 < resGateTargetS x :=
  leafGateS ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(941 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(67 : Int), 199⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)

def tree_0 : PosTreeN 5 (fun x => 0 < resGateTargetS x) :=
  (PosTreeN.leaf (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5) l0)
theorem covers_0 : tree_0.coversB = true := by decide +kernel
theorem sub_0_pos : ∀ x, (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5).mem x → 0 < resGateTargetS x :=
  fun _ hx => PosTreeN.covers_point tree_0 covers_0 hx
#print axioms sub_0_pos

end Kepler.Text.TaylorSecond.NLI6.LP829Res.ShGateS_00
