/-
Kepler.Text.TaylorSecond.NLI6.C549G5.Close — lane `c549-g5-assembly-w1`
(2026-12-01).  Generated whole-file by `work/gen_g5.py`; do not patch by
hand.

C549 G5 terminal assembly: the 1,983 G4 fleet leaf positives
(`C549G5.Shard*.shard_leaves`) through the 16-shard cover tree
(`CoverTree1983.Root.root_covers_full`) give the full-box positivity
`hleaf549 : ∀ x, xBoxMem x → 0 < F549 x` on the `C549StmtBridge` statement
face (whose `F549`/`dihAtn` are verbatim copies of the `C549Align` ones;
the agreement is `rfl`, and `xBoxMem` is the same box as `Root.boxR.mem`
up to `QR.toQ` endpoint arithmetic).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.CoverTree1983.Root
import Kepler.Text.TaylorSecond.NLI6.C549StmtBridge
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0000
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0001
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0010
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0011
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0100
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0101
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0110
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard0111
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1000
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1001
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1010
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1011
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1100
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1101
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1110
import Kepler.Text.TaylorSecond.NLI6.C549G5.Shard1111

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C549G5
namespace Close

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6.CoverTree1983

set_option autoImplicit false

/-- The statement-face and align-face `F549` agree (`C549StmtBridge`
carries verbatim copies; the files are independent, so the `rfl` is
recorded here). -/
theorem F549_agree : C549StmtBridge.F549 = C549Align.F549 := rfl

/-- `q4 = 4` on the real face. -/
theorem q4_toReal : (((CoverTree1983.q4 : QR).toQ : ℚ) : ℝ) = (4 : ℝ) := by
  norm_num [CoverTree1983.q4, QR.toQ]

/-- `qH = 6.3504 = 3969/625` on the real face. -/
theorem qH_toReal : (((CoverTree1983.qH : QR).toQ : ℚ) : ℝ) = (6.3504 : ℝ) := by
  norm_num [CoverTree1983.qH, QR.toQ]

/-- The cover-tree root box `Root.boxR` is the statement `xBoxMem` box
(`[4, 6.3504]^6`), endpoint arithmetic on the `QR` literals. -/
theorem xBoxMem_boxR_mem (x : Fin 6 → ℝ) (hx : C549StmtBridge.xBoxMem x) :
    Root.boxR.mem x := by
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  fin_cases i <;>
    simp only [Root.boxR, mkBox, Box6.mem, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      Fin.isValue, q4, qH, QR.toQ] at * <;>
    norm_num at hhi ⊢ <;> exact ⟨hlo, hhi⟩

/-- **C549 G5 full-box leaf positivity**: the `hleaf` input of
`C549StmtBridge.c549_bank_bridge` / `c549_bank_bridge_089`. -/
theorem hleaf549 : ∀ x, C549StmtBridge.xBoxMem x → 0 < C549StmtBridge.F549 x := by
  intro x hx
  have hx' : Root.boxR.mem x := xBoxMem_boxR_mem x hx
  have hp : 0 < C549Align.F549cert x :=
    Root.root_covers_full
      (P := fun x => 0 < C549Align.F549cert x)
      C549G5.Shard0000.shard_leaves
      C549G5.Shard0001.shard_leaves
      C549G5.Shard0010.shard_leaves
      C549G5.Shard0011.shard_leaves
      C549G5.Shard0100.shard_leaves
      C549G5.Shard0101.shard_leaves
      C549G5.Shard0110.shard_leaves
      C549G5.Shard0111.shard_leaves
      C549G5.Shard1000.shard_leaves
      C549G5.Shard1001.shard_leaves
      C549G5.Shard1010.shard_leaves
      C549G5.Shard1011.shard_leaves
      C549G5.Shard1100.shard_leaves
      C549G5.Shard1101.shard_leaves
      C549G5.Shard1110.shard_leaves
      C549G5.Shard1111.shard_leaves
      x hx'
  rw [F549_agree, ← C549Align.F549cert_eq_F549]
  exact hp

#print axioms q4_toReal
#print axioms qH_toReal
#print axioms F549_agree
#print axioms xBoxMem_boxR_mem
#print axioms hleaf549

end Close
end C549G5
end NLI6
end Kepler.Text.TaylorSecond
