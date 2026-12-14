/-
Kepler.Nli.Engines.LpCompact.LegacyOxBridge — Thin Legacy Compatibility Bridge
(lane `kepler2-taylor-extinct-w1-w4-w6-w1`, Option A conflict-free boundary).

Holds ONLY the legacy `OxIsland.Fuse` / `TaylorCert` / `NLI6.Box6` / `Wt0Jet.QR.toQ`
compatibility symbols (`qrToQ`, `tBox`, `evalOxFun`, `evalOxFunI`, `idxGetG_*`, `qPi2..qGchi1`,
`c_pRuleSymK2`, `pFuseNodesSymK2SL`, `semTraceOx`) needed by out-of-scope DO-NOT-TOUCH files
owned by concurrent lanes (`W5b-Tail`, `R5-PartB2`):
  - `Tier1Diet/W64b5b/{MatanSeries,MatanSound,LpDihWeak,W6Close}.lean`
  - `LpCompact/**`, `RestCompact/CloseW0*,CloseW1A*,CloseW3*`, `Tier1Diet/T11TaumClose.lean`

All of `OxCompact/{BoxBase,PJet96Sound,CoreSound,ShapeBank,Y4Mono}`,
`OxCompact/Masters/{Bern2DSound,PJet2Sound,WingConcavSound}`, `OxV4Bridge`,
`TskCell3/TskGxsa`, and `RestCompact/CornerGuardSound` are 100% 0-`TaylorSecond` / 0-`TaylorCert`.

After `W5b-Tail` and `R5-PartB2` land, deleting this single file + replacing `tBox`/`qrToQ`
with `CBox6.mem`/`qrVal` in those ~24 callers retires ALL remaining `OxIsland.{Bridge,Simulate,Fuse}`
and `TaylorCert` files in one ~20-minute cleanup pass.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.OxCompact.CoreSound
import Kepler.OxIsland.Fuse
import Kepler.Text.TaylorCert.PackedFuseSymK2
import Kepler.Text.TaylorCert.QitnpeaTermSoundX
import Kepler.Text.TaylorCert.OxAtanBridge
import Kepler.Text.TaylorSecond.NLI6.Cover6

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dHalf dZeroI dCst QR.toQ toQ_le toQ_lt
  toQ_add toQ_sub toQ_mul toQ_neg toQ_dZero toQ_dHalf toQ_max)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le sStepOf_exists_of_evalStep)
open Kepler.Text.TaylorCert.QitnpeaTermX (sStepOf_exists_of_evalStepX)
open Kepler.Text.QitnpeaAlign (slackN_margin pos_of_slackN_margin)
open Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

abbrev qrToQ (q : OxI.QR) : ℚ := (tQR q).toQ

/-- Translate a `Core.CBox6` into a landed `NLI6.Box6`. -/
def tBox (b : CBox6) : Box6 :=
  ⟨fun i => tQR (b.lo i), fun i => tQR (b.hi i)⟩

theorem c_packQRup (q : OxI.QR) : tPInt (OxI.packQRup q) = packQRup (tQR q) := by
  simp [OxI.packQRup, packQRup]

/-! ## 2. `SymK2` simulation (`Core.SymK2` ↔ landed `PackedFuseSymK2`) -/

@[simp] theorem c_pMulS (I J : OxI.PQI) :
    tPQI (SymK2.pMulS I J) = PQI.mulS (tPQI I) (tPQI J) := by
  simp only [SymK2.pMulS, PQI.mulS, tPQI_lo, tPQI_hi, tPInt_n]
  repeat' split <;> simp [c_pFloor, c_pCeil]

@[simp] theorem c_pqiZeroB (I : OxI.PQI) :
    SymK2.pqiZeroB I = pqiZeroB (tPQI I) := rfl

@[simp] theorem c_pjConstB {n : Nat} (X : OxI.PJet n) :
    SymK2.pjConstB X = pjConstB (tPJet X) := by
  simp [SymK2.pjConstB, pjConstB]

@[simp] theorem c_pMulJetK {n : Nat} (A B : OxI.PJet n) :
    tPJet (SymK2.pMulJetK A B) = pMulJetK (tPJet A) (tPJet B) := by
  simp [SymK2.pMulJetK, pMulJetK]

@[simp] theorem c_pMulJetS {n : Nat} (w : Fin n → OxI.PInt) (A B : OxI.PJet n) :
    tPJet (SymK2.pMulJetS w A B) = pMulJetS (tWP w) (tPJet A) (tPJet B) := by
  simp [SymK2.pMulJetS, pMulJetS]

@[simp] theorem c_pInvJetS {n : Nat} (w : Fin n → OxI.PInt) (A : OxI.PJet n) :
    tPJet (SymK2.pInvJetS w A) = pInvJetS (tWP w) (tPJet A) := by
  simp [SymK2.pInvJetS, pInvJetS]

@[simp] theorem c_pSqrtJetS {n : Nat} (w : Fin n → OxI.PInt) (V1 V2 : OxI.QI) (A : OxI.PJet n) :
    tPJet (SymK2.pSqrtJetS w V1 V2 A) = pSqrtJetS (tWP w) (tQI V1) (tQI V2) (tPJet A) := by
  simp [SymK2.pSqrtJetS, pSqrtJetS]

@[simp] theorem c_pAtanNativeJetTS {n : Nat} (w : Fin n → OxI.PInt) (A : OxI.PJet n) :
    tPJet (SymK2.pAtanNativeJetTS w A) = pAtanNativeJetTS (tWP w) (tPJet A) := by
  simp [SymK2.pAtanNativeJetTS, pAtanNativeJetTS]

@[simp] theorem c_pHalfPiLoP : tPInt SymK2.pHalfPiLoP = pHalfPiLoP := rfl
@[simp] theorem c_pHalfPiHiP : tPInt SymK2.pHalfPiHiP = pHalfPiHiP := rfl

@[simp] theorem c_pRecipNegLo (q : OxI.PInt) :
    tPInt (SymK2.pRecipNegLo q) = pRecipNegLo (tPInt q) := by
  simp [SymK2.pRecipNegLo, pRecipNegLo, OxI.pS, pS]

@[simp] theorem c_pRecipNegHi (q : OxI.PInt) :
    tPInt (SymK2.pRecipNegHi q) = pRecipNegHi (tPInt q) := by
  simp [SymK2.pRecipNegHi, pRecipNegHi, OxI.pS, pS]

@[simp] theorem c_pRecipPosLo (q : OxI.PInt) :
    tPInt (SymK2.pRecipPosLo q) = pRecipPosLo (tPInt q) := by
  simp [SymK2.pRecipPosLo, pRecipPosLo, OxI.pS, pS]

@[simp] theorem c_pRecipPosHi (q : OxI.PInt) :
    tPInt (SymK2.pRecipPosHi q) = pRecipPosHi (tPInt q) := by
  simp [SymK2.pRecipPosHi, pRecipPosHi, OxI.pS, pS]

@[simp] theorem c_pAtanLoB4 (q : OxI.PInt) :
    tPInt (SymK2.pAtanLoB4 q) = pAtanLoB4 (tPInt q) := by
  simp [SymK2.pAtanLoB4, pAtanLoB4]

@[simp] theorem c_pAtanHiB4 (q : OxI.PInt) :
    tPInt (SymK2.pAtanHiB4 q) = pAtanHiB4 (tPInt q) := by
  simp [SymK2.pAtanHiB4, pAtanHiB4]

@[simp] theorem c_pAtanLoPt (q : OxI.PInt) :
    tPInt (SymK2.pAtanLoPt q) = pAtanLoPt (tPInt q) := by
  simp [SymK2.pAtanLoPt, pAtanLoPt]

@[simp] theorem c_pAtanHiPt (q : OxI.PInt) :
    tPInt (SymK2.pAtanHiPt q) = pAtanHiPt (tPInt q) := by
  simp [SymK2.pAtanHiPt, pAtanHiPt]

@[simp] theorem c_pAtanValuePX (V : OxI.PQI) :
    tPQI (SymK2.pAtanValuePX V) = pAtanValuePX (tPQI V) := by
  simp [SymK2.pAtanValuePX, pAtanValuePX]

@[simp] theorem c_pAtanNativeJetSX {n : Nat} (w : Fin n → OxI.PInt) (A : OxI.PJet n) :
    tPJet (SymK2.pAtanNativeJetSX w A) = pAtanNativeJetSX (tWP w) (tPJet A) := by
  have hg : ∀ i, tPQI ((SymK2.pAtanNativeJetTS w A).g i) = (pAtanNativeJetTS (tWP w) (tPJet A)).g i := by
    intro i; rw [← tPJet_g, c_pAtanNativeJetTS]
  have he : ∀ i j, tPQI ((SymK2.pAtanNativeJetTS w A).e i j) = (pAtanNativeJetTS (tWP w) (tPJet A)).e i j := by
    intro i j; rw [← tPJet_e, c_pAtanNativeJetTS]
  simp [SymK2.pAtanNativeJetSX, pAtanNativeJetSX, hg, he]

@[simp] theorem c_pAtanClassOK (V : OxI.PQI) :
    SymK2.pAtanClassOK V = pAtanClassOK (tPQI V) := by
  simp [SymK2.pAtanClassOK, pAtanClassOK]

theorem c_pRuleSymK2 {n : Nat}
    (litI : OxI.NNode n → Option (OxI.PJet n))
    (litL : NNode n → Option (PJet n))
    (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → OxI.PInt) (cert : OxI.NLICert n) (pre : List (OxI.PJet n)) (nd : OxI.NNode n)
    (h12 : nd.op ≠ 12) :
    (SymK2.pRuleSymK2 litI w cert pre nd).map tPJet =
      pRuleSymK2 litL (tWP w) (tNLICert cert) (pre.map tPJet) (tNNode nd) := by
  unfold SymK2.pRuleSymK2 pRuleSymK2
  by_cases h11 : nd.op = 11
  · simp only [tNNode_op, tNNode_a, if_pos h11, ← c_idxGetG_pjet]
    cases OxI.idxGetG pre nd.a with
    | none => rfl
    | some A =>
      simp only [Option.map_some, c_pAtanClassOK]
      by_cases hc : pAtanClassOK (tPQI A.v) = true <;> simp [hc]
  · simp only [tNNode_op, if_neg h11]
    by_cases h4 : nd.op = 4
    · simp only [if_pos h4, tNNode_a, tNNode_b, ← c_idxGetG_pjet]
      cases OxI.idxGetG pre nd.a with
      | none => rfl
      | some A =>
        cases OxI.idxGetG pre nd.b with
        | none => rfl
        | some B =>
          simp only [Option.map_some, c_pjConstB]
          by_cases hcB : pjConstB (tPJet B) = true
          · simp [hcB]
          · by_cases hcA : pjConstB (tPJet A) = true <;> simp [hcB, hcA]
    · simp only [if_neg h4]
      by_cases h5 : nd.op = 5
      · simp only [if_pos h5, tNNode_a, ← c_idxGetG_pjet]
        cases OxI.idxGetG pre nd.a with
        | none => rfl
        | some A =>
          have hAv : tQI A.toJet.v = (tPJet A).toJet.v := by simp [OxI.PJet.toJet, PJet.toJet]
          simp only [Option.map_some, c_dInvOK, hAv, c_pVB, c_PQI_toQI]
          by_cases hc : (Wt0Jet.dInvOK (tPJet A).toJet.v && Wt0Jet.dInvOK (pVB (tWP w) (tPJet A)).toQI) = true
          · simp [hc]
          · simp [hc]
      · simp only [if_neg h5]
        by_cases h6 : nd.op = 6
        · simp only [if_pos h6, tNNode_a, tNNode_p0, tNNode_p1, tNNode_p2, tNNode_p3, ← c_idxGetG_pjet]
          cases OxI.idxGetG pre nd.a with
          | none => rfl
          | some A =>
            have hAv : tQI A.toJet.v = (tPJet A).toJet.v := by simp [OxI.PJet.toJet, PJet.toJet]
            simp only [Option.map_some, c_dSqrtOK, c_pScaleTwoOK, c_pScaleTwoPOK,
              hAv, c_pVB, c_PQI_toQI, tQI_mk]
            by_cases hc1 : (Wt0Jet.dSqrtOK (tPJet A).toJet.v ⟨tQR nd.p0, tQR nd.p1⟩ &&
                Wt0Jet.dSqrtOK (pVB (tWP w) (tPJet A)).toQI ⟨tQR nd.p2, tQR nd.p3⟩) = true
            · rw [if_pos hc1, if_pos hc1]
              by_cases hc2 : (pScaleTwoOK ⟨tQR nd.p0, tQR nd.p1⟩ &&
                  pScaleTwoOK ⟨tQR nd.p2, tQR nd.p3⟩ &&
                  pScaleTwoPOK (pVB (tWP w) (tPJet A))) = true
              · rw [if_pos hc2, if_pos hc2]; simp
              · rw [if_neg hc2, if_neg hc2]; rfl
            · rw [if_neg hc1, if_neg hc1]; rfl
        · simp only [if_neg h6, if_neg h12]
          exact c_pRuleXWith litI litL hlit w cert pre nd

/-- Landed mirror of `SymK2.pFuseNodesSymK2S` (using landed `Packed.pRuleSymK2`). -/
noncomputable def pFuseNodesSymK2SL {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymK2 lit7 wp cert pre nd with
        | some R => pFuseNodesSymK2SL lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- Landed mirror of `SymK2.pCheckFuseSymK2S`. -/
noncomputable def pCheckFuseSymK2SL {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymK2SL lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

theorem c_pFuseNodesSymK2S {n : Nat}
    (litI : OxI.NNode n → Option (OxI.PJet n))
    (litL : NNode n → Option (PJet n))
    (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → OxI.PInt) (cert : OxI.NLICert n) :
    ∀ (nodes : List (OxI.NNode n)) (pre : List (OxI.PJet n)),
      (∀ nd ∈ nodes, nd.op ≠ 12) →
      (SymK2.pFuseNodesSymK2S litI w cert nodes pre).map (List.map tPJet) =
        pFuseNodesSymK2SL litL (tWP w) (tNLICert cert) (nodes.map tNNode) (pre.map tPJet)
  | [], _, _ => rfl
  | nd :: rest, pre, h12 => by
      simp only [SymK2.pFuseNodesSymK2S, pFuseNodesSymK2SL, List.map_cons, List.length_map,
        ← c_pKidsOK]
      by_cases hk : OxI.pKidsOK pre.length nd = true
      · simp only [hk, ite_true]
        have hrule := c_pRuleSymK2 litI litL hlit w cert pre nd (h12 nd (by simp))
        cases hR : SymK2.pRuleSymK2 litI w cert pre nd with
        | none =>
          rw [hR] at hrule; simp only [Option.map_none] at hrule
          rw [← hrule]; rfl
        | some R =>
          rw [hR] at hrule; simp only [Option.map_some] at hrule
          rw [← hrule]
          simpa only [List.map_cons] using
            c_pFuseNodesSymK2S litI litL hlit w cert rest (R :: pre)
              (fun m hm => h12 m (List.mem_cons_of_mem nd hm))
      · simp only [hk, Bool.false_eq_true, ite_false, Option.map_none]

theorem c_pCheckFuseSymK2S {n : Nat}
    (litI : OxI.NNode n → Option (OxI.PJet n))
    (litL : NNode n → Option (PJet n))
    (hlit : ∀ nd, (litI nd).map tPJet = litL (tNNode nd))
    (w : Fin n → OxI.PInt) (cert : OxI.NLICert n)
    (h12 : ∀ nd ∈ cert.nodes, nd.op ≠ 12) :
    SymK2.pCheckFuseSymK2S litI w cert =
      pCheckFuseSymK2SL litL (tWP w) (tNLICert cert) := by
  unfold SymK2.pCheckFuseSymK2S pCheckFuseSymK2SL
  have h := c_pFuseNodesSymK2S litI litL hlit w cert cert.nodes [] h12
  simp only [tNLICert_nodes, List.map_nil] at h ⊢
  cases hrun : SymK2.pFuseNodesSymK2S litI w cert cert.nodes [] with
  | none =>
    rw [hrun] at h; simp only [Option.map_none] at h; rw [← h]
  | some l =>
    rw [hrun] at h; simp only [Option.map_some] at h; rw [← h]
    cases l with
    | nil => rfl
    | cons root rest => simp only [List.map_cons, c_pSlackOk]

/-! ## 3. Six pre-packed Ox constants: landed mirrors & formal membership proofs -/

def qPi2 : QI := ⟨⟨157079632679489661923, 99999999999999999999⟩, ⟨314159265358979323847, 199999999999999999999⟩⟩
def qPi4 : QI := ⟨⟨157079632679489661923, 199999999999999999999⟩, ⟨314159265358979323847, 399999999999999999999⟩⟩
def q8Mm1 : QI := ⟨⟨2024161663, 249999999⟩, ⟨5060404461, 624999999⟩⟩
def q4Mm1Pi : QI := ⟨⟨12886213371, 9999999999⟩, ⟨2577242829, 1999999999⟩⟩
def qGchi0 : QI := ⟨⟨126748738239, 129999999999⟩, ⟨126748756869, 129999999999⟩⟩
def qGchi1 : QI := ⟨⟨80896879, 649999999⟩, ⟨632007, 5078124⟩⟩

def pCst6L (v : PQI) : PJet 6 := ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

def oxLit7PL (nd : NNode 6) : Option (PJet 6) :=
  match nd.a with
  | 0 => some (pCst6L (tPQI pPi2))
  | 1 => some (pCst6L (tPQI pPi4))
  | 2 => some (pCst6L (tPQI p8Mm1))
  | 3 => some (pCst6L (tPQI p4Mm1Pi))
  | 4 => some (pCst6L (tPQI pGchi0))
  | 5 => some (pCst6L (tPQI pGchi1))
  | _ => none

def oxLit7E (nd : NNode 6) : Option (Jet 6) :=
  match nd.a with
  | 0 => some (dCst (n := 6) qPi2)
  | 1 => some (dCst (n := 6) qPi4)
  | 2 => some (dCst (n := 6) q8Mm1)
  | 3 => some (dCst (n := 6) q4Mm1Pi)
  | 4 => some (dCst (n := 6) qGchi0)
  | 5 => some (dCst (n := 6) qGchi1)
  | _ => none

theorem c_oxLit7P (nd : OxI.NNode 6) :
    (oxLit7P nd).map tPJet = oxLit7PL (tNNode nd) := by
  unfold oxLit7P oxLit7PL
  simp only [tNNode_a]
  match nd.a with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

private theorem mem_widen {q : QI} {lo hi : QR} {v : ℝ}
    (hlo_v : (lo.toQ : ℝ) ≤ v) (hv_hi : v ≤ (hi.toQ : ℝ))
    (hlo : q.lo.le lo = true) (hhi : hi.le q.hi = true) : q.toQI.mem v := by
  simp only [QInterval.mem, QI.toQI]
  exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp hlo) hlo_v,
         le_trans hv_hi (by exact_mod_cast (toQ_le _ _).mp hhi)⟩

private theorem pi_bounds_legacy :
    ((157079632679489661923 / 50000000000000000000 : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ ((314159265358979323847 / 100000000000000000000 : ℚ) : ℝ) := by
  have hm := piMem
  simp only [QInterval.mem, QI.toQI] at hm
  have h1 : piV.lo.toQ = (157079632679489661923 : ℚ) / 50000000000000000000 := by
    norm_num [piV, QR.toQ]
  have h2 : piV.hi.toQ = (314159265358979323847 : ℚ) / 100000000000000000000 := by
    norm_num [piV, QR.toQ]
  rw [h1, h2] at hm
  exact hm

private theorem sol0_bounds_legacy :
    ((551285596 / 1000000000 : ℚ) : ℝ) ≤ sol0 ∧
    sol0 ≤ ((551285600 / 1000000000 : ℚ) : ℝ) := by
  have hm := sol0Mem
  simp only [QInterval.mem, QI.toQI] at hm
  have h1 : sol0V.lo.toQ = (551285596 : ℚ) / 1000000000 := by norm_num [sol0V, QR.toQ]
  have h2 : sol0V.hi.toQ = (551285600 : ℚ) / 1000000000 := by norm_num [sol0V, QR.toQ]
  rw [h1, h2] at hm
  exact hm

private theorem sqrt8_bounds_legacy :
    (1414213562373 / 500000000000 : ℝ) ≤ Real.sqrt 8 ∧
    Real.sqrt 8 ≤ (2828427124747 / 1000000000000 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem sqrt2_bounds_legacy :
    (1414213562373 / 1000000000000 : ℝ) ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ (707106781187 / 500000000000 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem mm1_bounds_legacy :
    (2024161663 / 2000000000 : ℝ) ≤ mm1 ∧
    mm1 ≤ (5060404461 / 5000000000 : ℝ) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  obtain ⟨hs1, hs2⟩ := sol0_bounds_legacy
  obtain ⟨h81, h82⟩ := sqrt8_bounds_legacy
  push_cast at hp1 hp2 hs1 hs2
  have ht1 : (770329307 / 500000000 : ℝ) ≤ tau0 := by unfold tau0; linarith
  have ht2 : tau0 ≤ (308131739 / 200000000 : ℝ) := by unfold tau0; linarith
  have htpos : (0 : ℝ) < tau0 := by linarith
  unfold mm1
  constructor
  · rw [le_div_iff₀ htpos]; nlinarith
  · rw [div_le_iff₀ htpos]; nlinarith

private theorem mm2_bounds_legacy :
    (127072521 / 5000000000 : ℝ) ≤ mm2 ∧
    mm2 ≤ (254145093 / 10000000000 : ℝ) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  obtain ⟨hs1, hs2⟩ := sol0_bounds_legacy
  obtain ⟨h21, h22⟩ := sqrt2_bounds_legacy
  push_cast at hp1 hp2 hs1 hs2
  have ht1 : (770329307 / 500000000 : ℝ) ≤ tau0 := by unfold tau0; linarith
  have ht2 : tau0 ≤ (308131739 / 200000000 : ℝ) := by unfold tau0; linarith
  have h6tpos : (0 : ℝ) < 6 * tau0 := by linarith
  unfold mm2
  constructor
  · rw [le_div_iff₀ h6tpos]; nlinarith
  · rw [div_le_iff₀ h6tpos]; nlinarith

theorem mem_qPi2 : qPi2.toQI.mem (Real.pi / 2) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  push_cast at hp1 hp2
  refine mem_widen (lo := ⟨157079632679489661923, 99999999999999999999⟩)
    (hi := ⟨314159265358979323847, 199999999999999999999⟩) ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨157079632679489661923, 99999999999999999999⟩ : QR).toQ =
        (157079632679489661923 : ℚ) / 100000000000000000000 by norm_num [QR.toQ]]
    push_cast; linarith
  · rw [show (⟨314159265358979323847, 199999999999999999999⟩ : QR).toQ =
        (314159265358979323847 : ℚ) / 200000000000000000000 by norm_num [QR.toQ]]
    push_cast; linarith

theorem mem_qPi4 : qPi4.toQI.mem (Real.pi / 4) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  push_cast at hp1 hp2
  refine mem_widen (lo := ⟨157079632679489661923, 199999999999999999999⟩)
    (hi := ⟨314159265358979323847, 399999999999999999999⟩) ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨157079632679489661923, 199999999999999999999⟩ : QR).toQ =
        (157079632679489661923 : ℚ) / 200000000000000000000 by norm_num [QR.toQ]]
    push_cast; linarith
  · rw [show (⟨314159265358979323847, 399999999999999999999⟩ : QR).toQ =
        (314159265358979323847 : ℚ) / 400000000000000000000 by norm_num [QR.toQ]]
    push_cast; linarith

theorem mem_q8Mm1 : q8Mm1.toQI.mem (8 * mm1) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_legacy
  refine mem_widen (lo := ⟨2024161663, 249999999⟩) (hi := ⟨5060404461, 624999999⟩)
    ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨2024161663, 249999999⟩ : QR).toQ = (2024161663 : ℚ) / 250000000 by norm_num [QR.toQ]]
    push_cast; linarith
  · rw [show (⟨5060404461, 624999999⟩ : QR).toQ = (5060404461 : ℚ) / 625000000 by norm_num [QR.toQ]]
    push_cast; linarith

theorem mem_q4Mm1Pi : q4Mm1Pi.toQI.mem (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_legacy
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  refine mem_widen (lo := ⟨12886213371, 9999999999⟩) (hi := ⟨2577242829, 1999999999⟩)
    ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨12886213371, 9999999999⟩ : QR).toQ = (12886213371 : ℚ) / 10000000000 by norm_num [QR.toQ]]
    push_cast; rw [le_div_iff₀ hpi]; nlinarith
  · rw [show (⟨2577242829, 1999999999⟩ : QR).toQ = (2577242829 : ℚ) / 2000000000 by norm_num [QR.toQ]]
    push_cast; rw [div_le_iff₀ hpi]; nlinarith

theorem mem_qGchi0 : qGchi0.toQI.mem gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_legacy
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_legacy
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have h4a : (12886213371 / 10000000000 : ℝ) ≤ 4 * mm1 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ (2577242829 / 2000000000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  refine mem_widen (lo := ⟨126748738239, 129999999999⟩) (hi := ⟨126748756869, 129999999999⟩)
    ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨126748738239, 129999999999⟩ : QR).toQ = (126748738239 : ℚ) / 130000000000 by norm_num [QR.toQ]]
    push_cast; unfold gchi0R; linarith
  · rw [show (⟨126748756869, 129999999999⟩ : QR).toQ = (126748756869 : ℚ) / 130000000000 by norm_num [QR.toQ]]
    push_cast; unfold gchi0R; linarith

theorem mem_qGchi1 : qGchi1.toQI.mem gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_legacy
  obtain ⟨hp1, hp2⟩ := pi_bounds_legacy
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  refine mem_widen (lo := ⟨80896879, 649999999⟩) (hi := ⟨632007, 5078124⟩)
    ?_ ?_ (by decide +kernel) (by decide +kernel)
  · rw [show (⟨80896879, 649999999⟩ : QR).toQ = (80896879 : ℚ) / 650000000 by norm_num [QR.toQ]]
    push_cast; unfold gchi1R; linarith
  · rw [show (⟨632007, 5078124⟩ : QR).toQ = (632007 : ℚ) / 5078125 by norm_num [QR.toQ]]
    push_cast; unfold gchi1R; linarith

private theorem covers_pCst6L (v : PQI) (q : QI)
    (hv : Kepler.Text.TaylorCert.covers v.toQI (Wt0Jet.roundQI q) = true) :
    coversJet (pCst6L v).toJet (NLI6.dCst (n := 6) q) = true := by
  have h0 : Kepler.Text.TaylorCert.covers (PQI.mk ⟨0⟩ ⟨0⟩).toQI dZeroI = true := by
    decide +kernel
  unfold coversJet
  simp only [pCst6L, PJet.toJet, NLI6.dCst, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hv, fun i _ => h0⟩, fun i _ j _ => ?_⟩
  split <;> exact h0

private theorem wfP_pCst6L (v : PQI) (hv : v.lo.n ≤ v.hi.n) : wfP (pCst6L v) := by
  have hq : v.lo.toQ ≤ v.hi.toQ := by
    simp only [PInt.toQ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv) (le_of_lt pS_pos)
  exact ⟨hq, fun _ => le_refl _, fun _ _ => le_refl _⟩

theorem oxLit7_guard (nd : NNode 6) (Rp : PJet 6) (h : oxLit7PL nd = some Rp) :
    ∃ Re : Jet 6, oxLit7E nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold oxLit7PL at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi2, by simp [oxLit7E, ha], covers_pCst6L (tPQI pPi2) qPi2 (by decide +kernel)⟩
  | 1 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qPi4, by simp [oxLit7E, ha], covers_pCst6L (tPQI pPi4) qPi4 (by decide +kernel)⟩
  | 2 => simp [ha] at h; subst h; exact ⟨NLI6.dCst q8Mm1, by simp [oxLit7E, ha], covers_pCst6L (tPQI p8Mm1) q8Mm1 (by decide +kernel)⟩
  | 3 => simp [ha] at h; subst h; exact ⟨NLI6.dCst q4Mm1Pi, by simp [oxLit7E, ha], covers_pCst6L (tPQI p4Mm1Pi) q4Mm1Pi (by decide +kernel)⟩
  | 4 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qGchi0, by simp [oxLit7E, ha], covers_pCst6L (tPQI pGchi0) qGchi0 (by decide +kernel)⟩
  | 5 => simp [ha] at h; subst h; exact ⟨NLI6.dCst qGchi1, by simp [oxLit7E, ha], covers_pCst6L (tPQI pGchi1) qGchi1 (by decide +kernel)⟩
  | _ + 6 => simp [ha] at h

theorem oxLit7_wf (nd : NNode 6) (Rp : PJet 6) (h : oxLit7PL nd = some Rp) : wfP Rp := by
  unfold oxLit7PL at h
  match ha : nd.a with
  | 0 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI pPi2) (by decide)
  | 1 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI pPi4) (by decide)
  | 2 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI p8Mm1) (by decide)
  | 3 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI p4Mm1Pi) (by decide)
  | 4 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI pGchi0) (by decide)
  | 5 => simp [ha] at h; subst h; exact wfP_pCst6L (tPQI pGchi1) (by decide)
  | _ + 6 => simp [ha] at h

/-! ## 4. Static-wf `pCheckFuseSymK2S` soundness & semantic trace -/

theorem pRuleSymK2_sound11 (cert : NLICert 6) (wp : Fin 6 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet 6)) (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode 6) {Rp : PJet 6}
    (hR : pRuleSymK2 oxLit7PL wp cert preP nd = some Rp)
    (hvocab : nd.op ≤ 7 ∨ nd.op = 11) :
    ∃ Re : Jet 6,
      nliRuleWithX oxLit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11; subst h11
    unfold pRuleSymK2 at hR
    simp only [↓reduceIte] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : pAtanClassOK A.v = true
      · rw [if_pos hOK] at hR
        injection hR with hRp; subst hRp
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [NLI6.idxGetG_map, hA]; rfl
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [NLI6.evalStep, hA']
        have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 6).op = 7 := by simp
        have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode 6) = true := by
          simp [s1TagOKX]
        exact ⟨NLI6.dAtanWide cert.wq A.toJet,
          by simp only [nliRuleWithX, if_neg h7, if_pos hok, hval],
          coversJet_pAtanNativeJetSX cert.wq wp A hW hw hwfA,
          wfP_pAtanNativeJetSX cert.wq wp A hW hw hwfA⟩
      · rw [if_neg hOK] at hR; cases hR
  · have hle7 : nd.op ≤ 7 := hvocab.resolve_right h11
    have hwfFalse : pWfNeed nd = false := by
      unfold pWfNeed
      match h : nd.op with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      | n + 8 => omega
    have hvocX : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
      by_cases h7 : nd.op = 7
      · exact Or.inr (Or.inl h7)
      · left
        unfold s1TagOK
        match h : nd.op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
        | n + 7 => omega
    have hvocX2 : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
      rcases hvocX with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨Re, hRe2, hcov, hwf⟩ :=
      pRuleSymK2_sound oxLit7PL oxLit7E oxLit7_guard oxLit7_wf cert wp hW hw preP hpre nd hR
        (fun h => by rw [hwfFalse] at h; cases h) hvocX2
    have h12 : nd.op ≠ 12 := by omega
    rw [nliRuleWithX2_eq_X oxLit7E cert (preP.map PJet.toJet) nd hvocX h12] at hRe2
    exact ⟨Re, hRe2, hcov, hwf⟩

theorem pFuseNodesSymK2SL_sound (cert : NLICert 6) (wp : Fin 6 → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode 6)) (preP out : List (PJet 6)),
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymK2SL oxLit7PL wp cert nodes preP = some out →
      ∃ zs : List (PJet 6),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX oxLit7E cert (preP.map PJet.toJet) (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSymK2SL, Option.some.injEq] at hout; subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSymK2SL] at hout
      split at hout
      · rename_i hkids
        split at hout
        · rename_i R hR
          have hvocNd : nd.op ≤ 7 ∨ nd.op = 11 := hvocab nd (by simp)
          have hvocX : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
            rcases hvocNd with h | h
            · by_cases h7 : nd.op = 7
              · exact Or.inr (Or.inl h7)
              · left; unfold s1TagOK; match hop : nd.op with | 0|1|2|3|4|5|6 => rfl | n+7 => omega
            · exact Or.inr (Or.inr h)
          obtain ⟨Re, hRe, hcov, hwfR⟩ :=
            pRuleSymK2_sound11 cert wp hW hw preP hpre nd hR hvocNd
          have hnode : nliCheckNodeWithX oxLit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
            unfold nliCheckNodeWithX
            rw [Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · simpa only [List.length_map] using pKidsOK_s1KidsOKX nd preP.length hvocX hkids
            · rw [hRe]; exact hcov
          obtain ⟨zs, hout', hwf, htrace⟩ :=
            pFuseNodesSymK2SL_sound cert wp hW hw rest (R :: preP) out
              (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
              (fun A hA => by rcases List.mem_cons.mp hA with rfl | hA; exact hwfR; exact hpre A hA)
              hout
          refine ⟨R :: zs, ?_, hwf, ?_⟩
          · rw [hout']; simp [List.reverse_cons, List.append_assoc]
          · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, hnode, Bool.true_and]
            exact htrace
        · cases hout
      · cases hout

theorem pFuseNodesSymK2SL_length (cert : NLICert 6) (wp : Fin 6 → PInt) :
    ∀ (nodes : List (NNode 6)) (preP out : List (PJet 6)),
      pFuseNodesSymK2SL oxLit7PL wp cert nodes preP = some out →
      out.length = nodes.length + preP.length
  | [], preP, out, h => by simp only [pFuseNodesSymK2SL, Option.some.injEq] at h; subst h; simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSymK2SL] at h
      split at h
      · split at h
        · rename_i R hR
          have ih := pFuseNodesSymK2SL_length cert wp rest (R :: preP) out h
          simp only [List.length_cons] at ih ⊢; omega
        · cases h
      · cases h

/-- Real-function mirror of `oxSStep` for tags `{0..7, 11}`. -/
noncomputable def evalOxFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (nd.p0.toQ : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => 8 * mm1)
         | 3 => some (fun _ => 4 * mm1 / Real.pi)
         | 4 => some (fun _ => gchi0R)
         | 5 => some (fun _ => gchi1R)
         | _ => none
  | 11 => match idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- `OxI.NNode`-indexed fold (identical to `NLI6.Fold` on `OxI.NNode`). -/
noncomputable def evalOxFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalOxFun prev (tNNode nd)

theorem fold_evalOxFun_map (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)) :
    Fold evalOxFun (nodes.map tNNode) acc = FoldI evalOxFunI nodes acc := by
  induction nodes generalizing acc with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, Fold, FoldI, evalOxFunI]
    cases evalOxFun acc (tNNode nd) with
    | none => rfl
    | some v => exact ih (v :: acc)

/-- Semantic step for `oxLit7E`: tag-7 maps `0..5` to the 6 proved Ox constants. -/
noncomputable def oxSStep {cert : NLICert 6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (Real.pi / 2) qPi2 mem_qPi2)
    | 1 => some (litSJet ctx (Real.pi / 4) qPi4 mem_qPi4)
    | 2 => some (litSJet ctx (8 * mm1) q8Mm1 mem_q8Mm1)
    | 3 => some (litSJet ctx (4 * mm1 / Real.pi) q4Mm1Pi mem_q4Mm1Pi)
    | 4 => some (litSJet ctx gchi0R qGchi0 mem_qGchi0)
    | 5 => some (litSJet ctx gchi1R qGchi1 mem_qGchi1)
    | _ => none
  else stdStep cert ctx prev nd

private theorem oxSStep_lit {cert : NLICert 6} (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 6} {R Z : Jet 6}
    (h7 : nd.op = 7) (hlit : oxLit7E nd = some R) (hcov : coversJet Z R = true) :
    ∃ S : SJet ctx.D ctx.c ctx.wQ,
      oxSStep ctx preS nd = some S ∧
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have hstep : ∀ (v : ℝ) (q : QI) (hm : q.toQI.mem v),
      coversJet Z (dCst (n := 6) q) = true →
      Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ (litSJet ctx v q hm).f Z := by
    intro v q hm hc
    have h1 := Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl (litSJet ctx v q hm)
    exact Kepler.Text.TaylorCert.S1Trace.S1Encl.mono h1 hc
  unfold oxLit7E at hlit
  match ha : nd.a with
  | 0 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (Real.pi / 2) qPi2 mem_qPi2, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | 1 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (Real.pi / 4) qPi4 mem_qPi4, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | 2 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (8 * mm1) q8Mm1 mem_q8Mm1, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | 3 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx (4 * mm1 / Real.pi) q4Mm1Pi mem_q4Mm1Pi, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | 4 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx gchi0R qGchi0 mem_qGchi0, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | 5 => simp [ha] at hlit; subst hlit; exact ⟨litSJet ctx gchi1R qGchi1 mem_qGchi1, by simp [oxSStep, h7, ha], hstep _ _ _ hcov⟩
  | _ + 6 => simp [ha] at hlit

private theorem oxSStep_f {cert : NLICert 6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 6 → ℝ) → ℝ))
    (nd : NNode 6) (hprev : prev.map (·.f) = prevF)
    (hvoc : nd.op ≤ 7 ∨ nd.op = 11) (S : SJet ctx.D ctx.c ctx.wQ)
    (hS : oxSStep ctx prev nd = some S) :
    evalOxFun prevF nd = some S.f := by
  by_cases h7 : nd.op = 7
  · rw [oxSStep, if_pos h7] at hS
    rw [evalOxFun]
    simp only [h7]
    match ha : nd.a with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [ha] at hS; subst hS; rfl
    | _ + 6 => simp [ha] at hS
  · rw [oxSStep, if_neg h7] at hS
    have hS' : sStepOf ctx prev nd = some S := by rw [sStepOf, if_neg h7]; exact hS
    obtain ⟨sf, hsf, hSf⟩ := sStepOf_f cert ctx prev prevF nd hprev S hS'
    rw [hSf]
    have hle6_or_11 : nd.op ≤ 6 ∨ nd.op = 11 := by omega
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at hle6_or_11 hsf ⊢
    rcases hle6_or_11 with h6 | h11
    · match op with
      | 0 => simp [evalOxFun, fStepS, nodeShape, QR.toQ] at hsf ⊢; exact hsf
      | 1 => exact hsf
      | 2 => exact hsf
      | 3 => exact hsf
      | 4 => exact hsf
      | 5 => exact hsf
      | 6 => exact hsf
      | _ + 7 => omega
    · subst h11; exact hsf

theorem semTraceOx (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (hints : List (Jet 6))
      (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)),
      hints.length = nodes.length →
      preS.map (·.f) = prevF →
      (∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11) →
      nliCheckTraceWithX oxLit7E cert (preS.map (·.X)) (nodes.zip hints) = true →
      ∃ (out : List (SJet ctx.D ctx.c ctx.wQ)) (outF : List ((Fin 6 → ℝ) → ℝ)),
        out.length = preS.length + nodes.length ∧
        out.map (·.X) = hints.reverse ++ preS.map (·.X) ∧
        out.map (·.f) = outF ∧
        Fold evalOxFun nodes prevF = some outF
  | [], [], preS, prevF, _, hprev, _, _ =>
      ⟨preS, prevF, by simp, by simp, hprev, rfl⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | nd :: ns, Z :: zs, preS, prevF, hlen, hprev, hvoc, htr => by
      simp only [List.zip_cons_cons, nliCheckTraceWithX, Bool.and_eq_true] at htr
      obtain ⟨hnode, htail⟩ := htr
      simp only [nliCheckNodeWithX, Bool.and_eq_true] at hnode
      obtain ⟨_hkids, hnode⟩ := hnode
      cases hR : nliRuleWithX oxLit7E cert (preS.map (·.X)) nd with
      | none => rw [hR] at hnode; cases hnode
      | some R =>
        rw [hR] at hnode
        have hvocNd : nd.op ≤ 7 ∨ nd.op = 11 := hvoc nd (by simp)
        obtain ⟨S', hS', hS1Z⟩ : ∃ S' : SJet ctx.D ctx.c ctx.wQ,
            oxSStep ctx preS nd = some S' ∧
            Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ S'.f Z := by
          by_cases h7 : nd.op = 7
          · have hlit : oxLit7E nd = some R := by simpa only [nliRuleWithX, if_pos h7] using hR
            exact oxSStep_lit ctx h7 hlit hnode
          · have hok : s1TagOKX nd = true := by
              by_cases h : s1TagOKX nd = true
              · exact h
              · rw [nliRuleWithX, if_neg h7, if_neg h] at hR; cases hR
            have hE : evalStep cert (preS.map (·.X)) nd = some R := by
              simpa only [nliRuleWithX, if_neg h7, if_pos hok] using hR
            have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
              rcases hvocNd with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inr h)
            obtain ⟨S', hS', hS'X⟩ := sStepOf_exists_of_evalStepX cert ctx hop h7 hE
            have hSox : oxSStep ctx preS nd = some S' := by
              rw [oxSStep, if_neg h7]; rwa [sStepOf, if_neg h7] at hS'
            refine ⟨S', hSox, ?_⟩
            have h1 := hS'X ▸ Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl S'
            exact Kepler.Text.TaylorCert.S1Trace.S1Encl.mono h1 hnode
        have hfev : evalOxFun prevF nd = some S'.f := oxSStep_f ctx preS prevF nd hprev hvocNd S' hS'
        let S : SJet ctx.D ctx.c ctx.wQ := ⟨S'.f, hS1Z.toJetN ctx.hc, Z, hS1Z.jetEqN ctx.hc⟩
        obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfold⟩ :=
          semTraceOx cert ctx ns zs (S :: preS) (S'.f :: prevF)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (by simp only [List.map_cons, hprev]; rfl)
            (fun m hm => hvoc m (List.mem_cons_of_mem nd hm))
            (by simpa only [List.map_cons] using htail)
        refine ⟨out, outF, ?_, ?_, hmapF, ?_⟩
        · rw [hlenOut]; simp only [List.length_cons]; omega
        · rw [hmapX, List.map_cons, List.reverse_cons]; simp only [List.append_assoc, List.singleton_append]; rfl
        · simp only [Fold, hfev]; exact hfold

/-- Landed static-wf SymK2 terminal positivity theorem. -/
theorem pCheckFuseSymK2SL_pos {cert : NLICert 6} {ctx : NLCtx cert}
    {wp : Fin 6 → PInt} {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : Fold evalOxFun cert.nodes [] = some (ff :: fs))
    (hcheck : pCheckFuseSymK2SL oxLit7PL wp cert = true) :
    ∀ x ∈ ctx.D, 0 < ff x := by
  unfold pCheckFuseSymK2SL at hcheck
  generalize hwalk : pFuseNodesSymK2SL oxLit7PL wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymK2SL_sound cert wp hW hw cert.nodes [] (root :: rest) hvocab
          (fun _ h => by simp at h) hwalk
      have hlen : (root :: rest).length = cert.nodes.length := by
        simpa using pFuseNodesSymK2SL_length cert wp cert.nodes [] (root :: rest) hwalk
      have hlenZs : (zs.map PJet.toJet).length = cert.nodes.length := by
        have h1 : (root :: rest).length = zs.length := by rw [hout]; simp
        simp [← h1, hlen]
      have hslack : dSlackOk cert.wq root.toJet = true :=
        pSlackOk_sound cert.wq wp root hW hw (hwf root (by simp)) hcheck
      obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldEv⟩ :=
        semTraceOx cert ctx cert.nodes (zs.map PJet.toJet) [] [] hlenZs rfl hvocab htrace
      cases out with
      | nil =>
        simp only [List.length_nil, Nat.zero_add] at hlenOut
        simp only [List.length_cons] at hlen; omega
      | cons Sroot restS =>
        have hSrootX : Sroot.X = root.toJet := by
          have h := hmapX
          simp only [List.map_cons, List.map_nil, List.append_nil] at h
          have hz : zs.reverse = root :: rest := by simpa using hout.symm
          rw [← List.map_reverse, hz, List.map_cons] at h
          exact (List.cons.inj h).1
        have hS1 : Kepler.Text.TaylorCert.S1Trace.S1Encl ctx.D ctx.c ctx.wQ Sroot.f root.toJet := by
          rw [← hSrootX]; exact Kepler.Text.TaylorCert.QitnpeaTerm.SJet.s1encl Sroot
        let J : HOL2JetN ctx.D ctx.c ctx.wQ Sroot.f := hS1.toJetN ctx.hc
        have hsl : (0 : ℝ) < slackN J :=
          slack_of_checkN (J := J) (X := root.toJet) (w := cert.wq)
            (hS1.jetEqN ctx.hc) (fun i => ctx.hW i) hslack
        have hposall := pos_of_slackN_margin J ctx.hconv ctx.hw (0 : ℝ) hsl
        have hff : Sroot.f = ff := by
          rw [hfoldF, Option.some.injEq] at hfoldEv
          rw [← hfoldEv, List.map_cons] at hmapF
          exact (List.cons.inj hmapF).1
        intro x hx
        rw [← hff]; exact hposall x hx

/-- **Zero-Mathlib `Core` terminal positivity**: passing `Core.SymK2.pCheckFuseSymK2S`
+ `FoldI evalOxFunI cert.nodes [] = some (ff :: fs)` proves `0 < ff x` for all `x ∈ ctx.D`. -/
theorem pCheckFuseSymK2S_pos {cert : OxI.NLICert 6} {ctx : NLCtx (tNLICert cert)}
    {wp : Fin 6 → OxI.PInt} {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hW : ∀ i, ((tNLICert cert).wq i).toQ ≤ (tWP wp i).toQ)
    (hw : ∀ i, 0 ≤ ((tNLICert cert).wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFunI cert.nodes [] = some (ff :: fs))
    (hcheck : SymK2.pCheckFuseSymK2S oxLit7P wp cert = true) :
    ∀ x ∈ ctx.D, 0 < ff x := by
  have h12 : ∀ nd ∈ cert.nodes, nd.op ≠ 12 := fun nd hnd => by
    rcases hvocab nd hnd with h | h <;> omega
  have hchkL : pCheckFuseSymK2SL oxLit7PL (tWP wp) (tNLICert cert) = true := by
    rwa [← c_pCheckFuseSymK2S oxLit7P oxLit7PL c_oxLit7P wp cert h12]
  have hvocL : ∀ nd ∈ (tNLICert cert).nodes, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro nd hnd
    obtain ⟨nd0, hnd0, rfl⟩ := List.mem_map.mp hnd
    exact hvocab nd0 hnd0
  have hfoldL : Fold evalOxFun (tNLICert cert).nodes [] = some (ff :: fs) := by
    rw [tNLICert_nodes, fold_evalOxFun_map]; exact hfoldF
  exact pCheckFuseSymK2SL_pos hW hw hvocL hfoldL hchkL

/-! ## 5. Midpoint / radius & box-validity lemmas on `Core` types -/

theorem qrMid_toQ (a b : OxI.QR) : qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 := by
  unfold qrMid qrToQ
  split
  · rename_i h
    have hd : a.d = b.d := beq_iff_eq.mp h
    simp only [tQR_mk, QR.toQ, tQR_n, tQR_d, hd]
    have hne : ((b.d : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  · rw [c_QR_mul, c_QR_add, c_dHalf, toQ_mul, toQ_add, toQ_dHalf]; ring

theorem qrRad_toQ (a b : OxI.QR) : qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 := by
  unfold qrRad qrToQ
  split
  · rename_i h
    have hd : a.d = b.d := beq_iff_eq.mp h
    simp only [tQR_mk, QR.toQ, tQR_n, tQR_d, hd]
    have hne : ((b.d : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  · rw [c_QR_mul, c_QR_sub, c_dHalf, toQ_mul, toQ_sub, toQ_dHalf]; ring

theorem boxSubB_mem {bSub bSup : CBox6} (h : boxSubB bSub bSup = true)
    {x : Fin 6 → ℝ} (hx : (tBox bSub).mem x) : (tBox bSup).mem x := by
  intro i
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, c_QR_le] at hi
  exact ⟨le_trans (by exact_mod_cast (toQ_le _ _).mp hi.1) (hx i).1,
         le_trans (hx i).2 (by exact_mod_cast (toQ_le _ _).mp hi.2)⟩

noncomputable def mkCompactCtx (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) : NLCtx (tNLICert (mkOxCert cfg lf)) := by
  have hle : ∀ i : Fin 6, qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) := fun i =>
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  refine Kepler.Text.TaylorCert.NliKit.mkCtx (tNLICert (mkOxCert cfg lf)) ?_ ?_ ?_ ?_
  · intro i; simp only [tNLICert_lo, tNLICert_cq, mkOxCert]; rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]; have := hle i; exact_mod_cast (show qrToQ (lf.lo i) ≤ (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 by linarith)
  · intro i; simp only [tNLICert_hi, tNLICert_cq, mkOxCert]; rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]; have := hle i; exact_mod_cast (show (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 ≤ qrToQ (lf.hi i) by linarith)
  · intro i; simp only [tNLICert_lo, tNLICert_cq, tNLICert_wq, mkOxCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith
  · intro i; simp only [tNLICert_hi, tNLICert_cq, tNLICert_wq, mkOxCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith

theorem compact_wq_nonneg (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) (i : Fin 6) :
    0 ≤ ((tNLICert (mkOxCert cfg lf)).wq i).toQ := by
  have hle : qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) :=
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  simp only [tNLICert_wq, mkOxCert]
  rw [show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl, qrRad_toQ]
  linarith

theorem compact_wp_le (cfg : OxDebtCfg) (lf : CompactLeaf) (i : Fin 6) :
    ((tNLICert (mkOxCert cfg lf)).wq i).toQ ≤ (tWP (wpOfLeaf lf) i).toQ := by
  simp only [tNLICert_wq, mkOxCert, tWP, wpOfLeaf, c_packQRup]
  exact packQRup_le _

/-! ## Legacy `NLI6.idxGetG` helpers (for untouched `LpCompact` / `RestCompact` callers) -/

private theorem nthOptG_append_left {β : Type} :
    ∀ (more acc : List β) (k : Nat), nthOptG (more ++ acc) (more.length + k) = nthOptG acc k
  | [], _, _ => by simp
  | _ :: ms, acc, k => by
      simp only [List.cons_append, List.length_cons, Nat.succ_add, nthOptG]
      exact nthOptG_append_left ms acc k

theorem idxGetG_append {β : Type} (more acc : List β) (a : Nat) (ha : a < acc.length) :
    idxGetG (more ++ acc) a = idxGetG acc a := by
  unfold idxGetG
  have heq : (more ++ acc).length - 1 - a = more.length + (acc.length - 1 - a) := by
    simp only [List.length_append]; omega
  rw [heq]
  exact nthOptG_append_left more acc (acc.length - 1 - a)

theorem idxGetG_cons_old {β : Type} (x : β) (acc : List β) (a : Nat) (ha : a < acc.length) :
    idxGetG (x :: acc) a = idxGetG acc a :=
  idxGetG_append [x] acc a ha

theorem idxGetG_cons_top {β : Type} (x : β) (acc : List β) :
    idxGetG (x :: acc) acc.length = some x := by
  unfold idxGetG
  have heq : (x :: acc).length - 1 - acc.length = 0 := by simp
  rw [heq]; rfl

end Kepler.Nli.Engines.OxCompact
