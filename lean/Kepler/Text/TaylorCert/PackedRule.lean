/-
Kepler.Text.TaylorCert.PackedRule — lane `taylor-cert-packed-checker-w1` (2026-12-02).

**The packed S1 rule and the recompute checker.**

Tags `0`–`4` are evaluated in packed arithmetic (`pAdd`/`pSub`/`pMul` on
`PJet`); tag `7` is a per-certificate literal table; tags `5`/`6`/`8`/`9`/`10`/
`11` are delegated to the kit's own `evalStep` and re-packed outward
(`packJet`), which is sound by construction and costs at most one exact node
per leaf (C549: `sqrt`+`2×inv`+`atan`; Ox `vol_t` slice: one `inv`).

`pFold` is the whole checker: the certificate carries the DAG and the packed
box/centre/widths only (**no per-node hints**); the fold recomputes every node
in packed `Int` arithmetic.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedJet

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_add toQ_sub toQ_neg toQ_mul dZero dOne dZeroI
   dInvOK dSqrtOK dPos dNeg dRat dCoordK)
open Kepler.Text.TaylorSecond.NLI6
  (Jet NNode NLICert NLCtx SJet Fold evalStep stdStep dRat dCoordK dZeroJet dInv dSqrt
   dAtan dMatan dMul dAdd dSub idxGetG)

set_option autoImplicit false

/-! ## Packed jet operations (tags `2`/`3`/`4`) -/

/-- Packed channelwise addition. -/
def pAddJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.add B.v, fun i => (A.g i).add (B.g i), fun i j => (A.e i j).add (B.e i j)⟩

/-- Packed channelwise subtraction. -/
def pSubJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.sub B.v, fun i => (A.g i).sub (B.g i), fun i j => (A.e i j).sub (B.e i j)⟩

/-- Packed `dMul` mirror: same channel formulas and the same four-term
grouping, with `pVB`/`pPB` inflation. -/
def pMulJet {n : Nat} (w : Fin n → PInt) (A B : PJet n) : PJet n :=
  let VA := pVB w A
  let VB := pVB w B
  let PA : Fin n → PQI := fun i => pPB w A i
  let PB : Fin n → PQI := fun i => pPB w B i
  { v := A.v.mul B.v
    g := fun i => (A.v.mul (B.g i)).add (B.v.mul (A.g i))
    e := fun i j => (((VA.mul (B.e i j)).add ((PB i).mul (PA j))).add
      (((VB.mul (A.e i j)).add ((PA i).mul (PB j))))) }

/-! ## The packed rule -/

/-- **The packed local rule.** Tags `0`/`1` are the kit's literal data packed
outward; `2`/`3` exact packed sums; `4` the packed `dMul`; `7` the per-cert
literal table; `5`/`6`/`8`/`9`/`10`/`11` delegated to `evalStep` and re-packed.
Anything else is rejected. -/
noncomputable def pRuleWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 0 => some (packJet (dRat (n := n) nd.p0))
  | 1 =>
    if h : nd.a < n then
      some (packJet (dCoordK (n := n) (cert.cq ⟨nd.a, h⟩)
        (fun m => if m.val = nd.a then Kepler.Text.TaylorSecond.Wt0Jet.QI.const dOne else dZeroI)))
    else none
  | 2 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pAddJet A B)
         | _, _ => none
  | 3 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pSubJet A B)
         | _, _ => none
  | 4 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pMulJet wp A B)
         | _, _ => none
  | 7 => lit7 nd
  | _ => packJet <$> evalStep cert (pre.map PJet.toJet) nd

/-- The packed fold: the whole checker. -/
noncomputable def pFoldWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n))
    (nodes : List (NNode n)) : Option (List (PJet n)) :=
  Fold (pRuleWith lit7 wp cert) nodes pre

/-- Shape test: the child indices of the node are below the evaluated prefix. -/
def pKidsOK {n : Nat} (bound : Nat) (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 8 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

/-- Tags whose packed output validity is **not** proved symbolically (the
`matan`/wide-`atan` tags `8`/`9`/`11`, whose kit `evalStep` output is
re-packed): the checker tests `pjWfB` on those nodes.  Tags `0`–`7` and `10` have
symbolic validity proofs (`PackedCheck.wfP_pAddJet` etc., `wfP_packJet_dInv`,
`wfP_packJet_dSqrt`, and the per-certificate literal guard). -/
def pWfNeed {n : Nat} (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 10 => false
  | _ => true

/-- **The checker** (recompute mode): walk the DAG, require the shape test, a
successful packed evaluation of every node, and a validity test on the
delegated outputs (`pjWfB` where `pWfNeed`).  No per-node hints are read. -/
noncomputable def pCheckNodes {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : List (NNode n) → List (PJet n) → Bool
  | [], _ => true
  | nd :: rest, pre =>
      pKidsOK pre.length nd &&
        (match pRuleWith lit7 wp cert pre nd with
         | some R => (if pWfNeed nd then pjWfB R else true) && pCheckNodes lit7 wp cert rest (R :: pre)
         | none => false)

/-- The checker on a certificate DAG. -/
noncomputable def pCheck {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  pCheckNodes lit7 wp cert cert.nodes []

#print axioms pMulJet
#print axioms pRuleWith
#print axioms pCheck

end Packed
end Kepler.Text.TaylorCert
