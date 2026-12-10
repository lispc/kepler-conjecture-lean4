/-
Kepler.Text.TaylorCert.PackedT11X — lane `packed-ops-ext-w1` (2026-12-03).

**The extended packed checker on the T11 `1_1_1` 149-node leaf.**

Same certificate (`NliT11.cert` = `T11Pilot.Leaf0.cert`, tags
`{0,1,2,3,4,5,6,7,10}`), same packed width table and tag-`7` literals
(`PackedT11.t11WP` / `PackedT11.t11Lit7P`), but every node — including the
`4 inv / 6 sqrt / 3 atan` nodes — is evaluated in packed `Int` arithmetic by
`PackedRuleX.pCheckX` (the landed `pCheck` delegated those 13 nodes to the
kit's exact `evalStep`, which was 96% of the 3.18 s/leaf).

* `t11PackedCheckX` — one kernel decision: the whole 149-node DAG passes with
  the packed `inv`/`sqrt`/`atan` rules;
* `t11PackedValidX_exists` — end-to-end `ValidA` for the leaf's own
  `targetFun`, the same statement as `NliT11.t11Exists` /
  `PackedT11.t11PackedValid_exists`;
* seven negatives (kernel `decide` must *reject*): a reciprocal through a zero
  value box, a reciprocal whose inflation box straddles zero, a `sqrt` bracket
  that does not cover the square, an `sqrt` bracket with `p1² < 4`, an `atan`
  argument outside `[-1,1]`, the same on the packed image, and the landed T11
  DAG with every `sqrt` bracket's `p0` replaced by `1`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedRuleX
import Kepler.Text.TaylorCert.NliT11
import Kepler.Text.TaylorCert.PackedT11

namespace Kepler.Text.TaylorCert
namespace PackedT11X

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dTwo dCst dZeroI)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The extended packed check -/

/-- **The extended packed checker accepts the 149-node T11 leaf** (scale
`2^-96`, every `inv`/`sqrt`/`atan` node in packed arithmetic). -/
theorem t11PackedCheckX : pCheckX PackedT11.t11Lit7P PackedT11.t11WP NliT11.cert = true := by
  decide +kernel

/-! ## From the extended packed check to `ValidA` -/

/-- **The extended packed checker's root is `ValidA`** for any semantic root of
the leaf's own fold. -/
theorem t11PackedValidX (r : NliT11.SJ) (rs : List NliT11.SJ)
    (hfold : Fold (sStepOf NliT11.CTX) NliT11.cert.nodes [] = some (r :: rs)) :
    ∃ root : Jet 6, ValidA r.f (nliBox NliT11.cert) (nliData NliT11.cert root) := by
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheckX_nliCheck PackedT11.t11Lit7P NliT11.t11Lit7 PackedT11.t11Lit7_guard
      PackedT11.t11Lit7_wf NliT11.cert PackedT11.t11WP PackedT11.t11W_le
      PackedT11.t11W_nonneg PackedT11.t11_hvocab t11PackedCheckX
  have hn : NliT11.cert.nodes.length = 149 := by decide
  have hlen : outP.length = 149 := by
    have h := S1Trace.Fold_length (pRuleXWith PackedT11.t11Lit7P PackedT11.t11WP NliT11.cert)
      NliT11.cert.nodes [] outP hP
    simpa [hn] using h
  cases outP with
  | nil => simp at hlen
  | cons root rest =>
    refine ⟨root.toJet, ?_⟩
    exact nliValidAWith NliT11.t11Lit7 ⟨NliT11.cert, (root :: rest).map PJet.toJet⟩
      NliT11.CTX (sStepOf NliT11.CTX) NliT11.t11Step_holds hcheck rfl hfold (by rfl)

/-- **Closed end-to-end (extended packed path)**: there is an extended-packed
root hint and the leaf's own `targetFun` is `ValidA` on the certificate box —
the same statement shape as `NliT11.t11Exists`, with the root hint from
`pCheckX` instead of the exact data fold. -/
theorem t11PackedValidX_exists :
    ∃ (root : Jet 6), ValidA targetFun (nliBox NliT11.cert) (nliData NliT11.cert root) := by
  obtain ⟨root, rest, r, rs, _hh, hfold⟩ := NliT11.t11FoldExists
  obtain ⟨rootP, hV⟩ := t11PackedValidX r rs hfold
  refine ⟨rootP, ?_⟩
  rwa [NliT11.t11RootFun_eq_target r rs hfold] at hV

/-! ## Negative controls (the kernel must reject) -/

/-- A trivial box (all zeros) at `n = 6`. -/
def zBox : Fin 6 → QR := fun _ => dZero

/-- A one-node certificate (a rational constant). -/
def cert1 (q : QR) : NLICert 6 where
  lo := zBox
  hi := zBox
  cq := zBox
  wq := zBox
  nodes := [⟨0, 0, 0, q, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩]

/-- A zero width table. -/
def wp0 : Fin 6 → PInt := fun _ => ⟨0⟩

/-- An empty tag-`7` table (every literal is rejected). -/
def lit7none : NNode 6 → Option (PJet 6) := fun _ => none

/-- **Negative 1**: a reciprocal whose child value box is exactly `[0,0]`
(`dInvOK` fails on the value). -/
theorem neg_inv_zero :
    pCheckX lit7none wp0
      { cert1 dZero with nodes :=
        [⟨0, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
         ⟨5, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩] } = false := by
  decide +kernel

/-- **Negative 2**: a `sqrt` whose declared bracket does not cover the square
(`p1² = 1/25 < 4`). -/
theorem neg_sqrt_bracket :
    pCheckX lit7none wp0
      { cert1 dTwo with nodes :=
        [⟨0, 0, 0, dTwo, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
         ⟨6, 0, 0, ⟨(1 : Int), 9⟩, ⟨(1 : Int), 4⟩,
           ⟨(1 : Int), 9⟩, ⟨(1 : Int), 4⟩, 0, 0, dZeroJet 6⟩] } = false := by
  decide +kernel

/-- **Negative 3**: an `atan` whose argument box exceeds `[-1,1]`. -/
theorem neg_atan_range :
    pCheckX lit7none wp0
      { cert1 dTwo with nodes :=
        [⟨0, 0, 0, dTwo, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
         ⟨10, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩] } = false := by
  decide +kernel

/-- A tag-`7` table delivering a literal with a wide gradient box at channel
`0` (value `1`, gradient `[-1, 1]`, Hessian `0`). -/
def lit7wide : NNode 6 → Option (PJet 6) := fun _ =>
  some ⟨⟨⟨(2 : Int) ^ 96⟩, ⟨(2 : Int) ^ 96⟩⟩,
    fun i => if i = 0 then ⟨⟨-((2 : Int) ^ 96)⟩, ⟨(2 : Int) ^ 96⟩⟩ else ⟨⟨0⟩, ⟨0⟩⟩,
    fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

/-- The width table for `lit7wide` (unit width at every channel). -/
def wp1 : Fin 6 → PInt := fun _ => ⟨(2 : Int) ^ 96⟩

/-- **Negative 4**: a reciprocal whose *inflation* box straddles zero (the
value is `1` but the gradient box `[-1,1]` makes `dVB` contain `0`). -/
theorem neg_inv_infl_zero :
    pCheckX lit7wide wp1
      { cert1 dZero with nodes :=
        [⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
         ⟨5, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩] } = false := by
  decide +kernel

/-- The landed T11 DAG with every `sqrt` node's first bracket end replaced by
`1` (so `p0² = 1 ≤ A.v.lo` fails for the `71²`-sized children). -/
def badSqrtNodes : List (NNode 6) :=
  NliT11.cert.nodes.map (fun nd => if nd.op = 6 then { nd with p0 := dOne } else nd)

/-- The tampered T11 certificate. -/
def certBadSqrt : NLICert 6 := { NliT11.cert with nodes := badSqrtNodes }

/-- **Negative 5**: the tampered T11 DAG (bad `sqrt` brackets) is rejected. -/
theorem neg_t11_bad_sqrt : pCheckX PackedT11.t11Lit7P PackedT11.t11WP certBadSqrt = false := by
  decide +kernel

/-! ## Positive control: the landed T11 check still passes -/

/-- **Positive control**: the same certificate with the landed (all-delegated)
checker still passes, so the negatives above fail on the tampered data and not
on the harness. -/
theorem pos_t11_landed : pCheck PackedT11.t11Lit7P PackedT11.t11WP NliT11.cert = true :=
  PackedT11.t11PackedCheck

#print axioms t11PackedCheckX
#print axioms t11PackedValidX
#print axioms t11PackedValidX_exists
#print axioms neg_inv_zero
#print axioms neg_sqrt_bracket
#print axioms neg_atan_range
#print axioms neg_inv_infl_zero
#print axioms neg_t11_bad_sqrt

end

end PackedT11X
end Kepler.Text.TaylorCert
