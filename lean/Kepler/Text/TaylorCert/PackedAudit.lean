import Kepler.Text.TaylorCert.PackedCheck
import Kepler.Text.TaylorCert.PackedBench
import Kepler.Text.TaylorCert.PackedBenchC549
import Kepler.Text.TaylorCert.PackedNeg
import Kepler.Text.TaylorCert.PackedAcceptC549
import Kepler.Text.TaylorCert.PackedAcceptOx

namespace Kepler.Text.TaylorCert
namespace PackedAudit

open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.PackedNeg
open Kepler.Text.TaylorCert.PackedBench
open Kepler.Text.TaylorCert.PackedBenchC549
open Kepler.Text.TaylorCert.PackedAcceptC549
open Kepler.Text.TaylorCert.PackedAcceptOx

#print axioms covers_roundQI_p
#print axioms PInt.toQ_mulUp
#print axioms PInt.toQ_halfUp
#print axioms PQI.covers_add
#print axioms PQI.covers_neg
#print axioms PQI.covers_sub
#print axioms PQI.covers_mul
#print axioms min4_mono
#print axioms max4_mono
#print axioms coversJet_of_pCovers
#print axioms pjWfB_sound
#print axioms coversJet_packJet
#print axioms pSum2_le
#print axioms pPSum_le
#print axioms pErr_le
#print axioms pInfl_le
#print axioms covers_pVB
#print axioms covers_pPB
#print axioms dVB_valid

/-! New in `taylor-cert-packed-sound-w1` -/

#print axioms wfI_mul
#print axioms wfI_packQI
#print axioms dSum2_toQ_mono
#print axioms dErr_toQ_mono
#print axioms dInfl_toQ_mono
#print axioms pSum2_dom
#print axioms pPSum_dom
#print axioms pErr_dom
#print axioms pInfl_dom
#print axioms covers_pVB_dom
#print axioms covers_pPB_dom
#print axioms wfP_pAddJet
#print axioms wfP_pSubJet
#print axioms wfP_pMulJet
#print axioms coversJet_pAddJet
#print axioms coversJet_pSubJet
#print axioms coversJet_pMulJet
#print axioms pRuleWith_sound
#print axioms pKidsOK_s1KidsOK
#print axioms pCheckNodes_soundWith
#print axioms pCheck_nliCheck
#print axioms c549Lit7_guard
#print axioms c549PackedCheck
#print axioms c549PackedValid
#print axioms c549PackedValid_exists
#print axioms ox0Packed
#print axioms ox0Valid
#print axioms ox1Valid
#print axioms ox2Valid
#print axioms ox3Valid
#print axioms ox4Valid
#print axioms ox5Valid
#print axioms ox6Valid
#print axioms ox7Valid

/-! Checks and negatives -/

#print axioms oxP0
#print axioms oxP1
#print axioms oxP2
#print axioms oxP3
#print axioms oxP4
#print axioms oxP5
#print axioms oxP6
#print axioms oxP7
#print axioms c549PAll
#print axioms neg_round_dir
#print axioms neg_scale
#print axioms neg_inv_zero_guard
#print axioms neg_sqrt_neg
#print axioms neg_tag7
#print axioms neg_index

end PackedAudit
end Kepler.Text.TaylorCert
