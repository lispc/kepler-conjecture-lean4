/-
Bridge audit — lane `t11-222-land-w1` (2026-12-06): `#print axioms` of every
public theorem of the new bridge modules.
-/
import Kepler.Text.TaylorCert.PackedToNLI6LeafKit

namespace Kepler.Text.TaylorCert.Packed.ToNLI6Audit

open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755

#print axioms coversJet_dAdd
#print axioms coversJet_dSub
#print axioms coversJet_dMul
#print axioms coversJet_dInv
#print axioms coversJet_dSqrt
#print axioms coversJet_trans
#print axioms evalStep_covers_of_rule
#print axioms evalStep_fold_of_pFuseNodesSym
#print axioms dSlackOk_of_covers
#print axioms checkNLI_of_packedCheck
#print axioms covers_atanValueWide
#print axioms coversJet_dAtanWide
#print axioms atanPtLoQR_mono
#print axioms atanPtHiQR_mono
#print axioms atanWideBQR_covers_mono
#print axioms lit7P755_hLit
#print axioms lit7P755_hwf
#print axioms lit7E755_cov
#print axioms checkNLI6_of_packed755
#print axioms coversJet_dAtanWide
#print axioms covers_dVB
#print axioms covers_dPB
#print axioms dInfl_covers_mono

end Kepler.Text.TaylorCert.Packed.ToNLI6Audit
