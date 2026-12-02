/-
C549 leaf `C549NLI0` — shared-DAG pilot, **packed path** (lane
`c549-taylorcert-pilot-w1`, 2026-12-02).

Same leaf data as `C549Pilot.Leaf0`.  Cost of the packed route to the *same*
positivity statement: one `pCheck` decision at scale `2^-96`
(`C549Shared.c549PackedValidA` via `PackedCheck.pCheck_nliCheck`), plus the
exact data-fold decision (the semantic root is only available from the exact
fold), plus the `tmCheckA` data check on the packed root.
-/
import Kepler.Text.TaylorCert.C549SharedPacked
import Kepler.Text.TaylorCert.C549Pilot.Leaf0

namespace Kepler.Text.TaylorCert
namespace C549Pilot
namespace Leaf0Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dCst dOne QR.toQ)
open Kepler.Text.TaylorCert.C549Shared
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.C549Pilot.Leaf0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Packed upward widths of the leaf. -/
def c549WP : Fin 6 → PInt := fun i => packQRup (c549Wq i)

theorem c549_hvocab : ∀ nd ∈ c549Cert.nodes, s1TagOK nd = true ∨ nd.op = 7 := by
  decide +kernel

theorem c549W_le : ∀ i, (c549Wq i).toQ ≤ (c549WP i).toQ := fun i => packQRup_le _

theorem c549W_nonneg : ∀ i, 0 ≤ (c549Wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [c549Wq, QR.toQ]

theorem c549_pre_all : ∀ nd ∈ c549Cert.nodes, c549Pre nd = true := by
  decide +kernel

/-- The packed fold of the leaf DAG (`pCheck`'s recomputation). -/
noncomputable def pFold : Option (List (PJet 6)) :=
  pFoldWith c549Lit7P c549WP c549Cert [] c549Cert.nodes

/-- **The packed work in one kernel decision**: the packed check passes and the
packed root data passes `tmCheckA`. -/
theorem c549PackedFacts :
    (pCheck c549Lit7P c549WP c549Cert &&
      (match pFold with
       | some (rp :: _) => tmCheckA ⟨nliBox c549Cert, nliData c549Cert rp.toJet⟩
       | _ => false)) = true := by
  decide +kernel

/-- The exact data fold (needed for the semantic root). -/
noncomputable def dataFold : Option (List (Jet 6)) :=
  Fold (evalStep c549Cert) c549Cert.nodes []

theorem c549DataFoldSome : dataFold.isSome = true := by
  unfold dataFold
  decide +kernel

/-- **The same landed statement through the packed checker.** -/
theorem leaf_pos :
    ∀ x ∈ ctxC.D, 0 < (sRoot c549Cert ctxC (nliStep c549Cert ctxC)).f x := by
  have hb := c549PackedFacts
  rw [Bool.and_eq_true_iff] at hb
  obtain ⟨hcheck, htma⟩ := hb
  unfold pFold at htma
  cases hp : pFoldWith c549Lit7P c549WP c549Cert [] c549Cert.nodes with
  | none => simp only [hp] at htma; exact absurd htma (by decide)
  | some l =>
    cases l with
    | nil => simp only [hp] at htma; exact absurd htma (by decide)
    | cons rp restP =>
      have htma' : tmCheckA ⟨nliBox c549Cert, nliData c549Cert rp.toJet⟩ = true := by
        simpa only [hp] using htma
      have hdf := c549DataFoldSome
      unfold dataFold at hdf
      obtain ⟨root, rest, hfold⟩ := c549FoldHead (cert := c549Cert) (by decide) hdf
      exact c549PackedLeafPos c549Cert ctxC (by rfl) c549_hvocab c549W_le
        c549W_nonneg c549_pre_all hcheck hp hfold htma'

#print axioms c549PackedFacts
#print axioms c549DataFoldSome
#print axioms leaf_pos

end Leaf0Packed
end C549Pilot
end Kepler.Text.TaylorCert
