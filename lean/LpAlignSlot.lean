/-
  LpAlignSlot — shared row-slot grammar for the LP family/precision row
  templates (lane `lp-align-share-w1`, 2026-12-02).

  The 226 `FamX` families' literal `.dat` rows (`LpLitP{p}`) are functions of
  the graph `g` and the instance index `i`.  Every term variable occurring in
  the whole table is one of a small number of shapes:

    * `q (dr g i)` / `q (dk g k i)` / `q (next/prev/opp …)`  (dart-valued),
    * `q (el g i)` / `q ((dart).1)` / `q ((dart).2)`         (node-valued),
    * `q (faceOf (dk g k i))` / `q i`                        (nat-valued),

  and every row is a concatenation of singleton terms and of whole-list blocks
  (`nodeDarts (el g i)`, `pk g i`, `g.elements`) with a fixed coefficient.

  This module fixes that grammar (`DForm`, `NForm`, `VK`, `VSlot*`, `BRow*`)
  and its evaluation, so that the 226 x 5 = **1,130 shared template rows**
  (`LpAlignFamP{p}`) are *data* lists of slots, not code, and the identity
  with the semantic `litRowP{p}` rows is checked definitionally (one `rfl`
  per family per precision, generated).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions only.
-/
import Kepler.LP.Legacy.LpSemFamX

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open GraphData

/-! ## §1 Datum expressions (graph lookups at the instance index) -/

/-- Dart-valued datum expression; every `.dat` row variable's dart argument
    is an expression of this grammar evaluated at the row's instance index. -/
inductive DForm where
  | dr
  | dk (k : Nat)
  | next (e : DForm)
  | prev (e : DForm)
  | opp (e : DForm)
  deriving DecidableEq, Repr

namespace DForm

/-- Evaluate a dart datum at index `i`. -/
def eval (g : GraphData) (i : Nat) : DForm → Nat × Nat
  | .dr => Kepler.Text.LP.G5.dr g i
  | .dk k => Kepler.Text.LP.G5.dk g k i
  | .next e => g.nextDart (eval g i e)
  | .prev e => g.prevDart (eval g i e)
  | .opp e => oppDart (eval g i e)

end DForm

/-- Nat-valued datum expression (nodes, faces, raw index). -/
inductive NForm where
  | el
  | face (k : Nat)
  | raw
  | fst (e : DForm)
  | snd (e : DForm)
  deriving DecidableEq, Repr

namespace NForm

/-- Evaluate a nat datum at index `i`. -/
def eval (g : GraphData) (i : Nat) : NForm → Nat
  | .el => Kepler.Text.LP.G5.el g i
  | .face k => g.faceOf (Kepler.Text.LP.G5.dk g k i)
  | .raw => i
  | .fst e => (e.eval g i).1
  | .snd e => (e.eval g i).2

end NForm

/-! ## §2 Variable kinds and slots -/

/-- The 20 variable kinds of `LpVarX` (14 landed + 6 `.dat`-only). -/
inductive VK where
  | azim | rhazim | rho | tau | ln | yn | ye | sol
  | y1 | y2 | y3 | y4 | y5 | y6
  | azim2 | azim3 | rhazim2 | rhazim3 | y8 | y9
  deriving DecidableEq, Repr

namespace VK

/-- Landed `LpVar` constructor applied to a dart. -/
def mkD : VK → Nat × Nat → LpVar
  | .azim, d => .azim d
  | .rhazim, d => .rhazim d
  | .ye, d => .ye d
  | .y1, d => .y1 d
  | .y2, d => .y2 d
  | .y3, d => .y3 d
  | .y4, d => .y4 d
  | .y5, d => .y5 d
  | .y6, d => .y6 d
  | _, _ => .azim (0, 0)

/-- Landed `LpVar` constructor applied to a nat. -/
def mkN : VK → Nat → LpVar
  | .rho, x => .rho x
  | .tau, x => .tau x
  | .ln, x => .ln x
  | .yn, x => .yn x
  | .sol, x => .sol x
  | _, _ => .rho 0

/-- Extended `LpVarX` constructor applied to a dart. -/
def mkXD : VK → Nat × Nat → LpVarX
  | .azim2, d => .azim2 d
  | .azim3, d => .azim3 d
  | .rhazim2, d => .rhazim2 d
  | .rhazim3, d => .rhazim3 d
  | .y8, d => .y8 d
  | .y9, d => .y9 d
  | _, _ => .azim2 (0, 0)

/-- `LpVarX` from a landed kind applied to a nat (the `main` row's `ln`). -/
def mkXN : VK → Nat → LpVarX
  | .ln, x => .inl (.ln x)
  | q, x => .inl (q.mkN x)

end VK

/-- A slot of the landed `LpVar` space (the 79 `Fam` families). -/
inductive VSlotF where
  | d (q : VK) (e : DForm)
  | n (q : VK) (e : NForm)
  deriving DecidableEq, Repr

namespace VSlotF

/-- Evaluate a landed-family slot. -/
def eval (g : GraphData) (i : Nat) : VSlotF → LpVar
  | .d q e => q.mkD (e.eval g i)
  | .n q e => q.mkN (e.eval g i)

end VSlotF

/-- A slot of the extended `LpVarX` space. -/
inductive VSlot where
  | inlD (q : VK) (e : DForm)
  | inlN (q : VK) (e : NForm)
  | xD (q : VK) (e : DForm)
  deriving DecidableEq, Repr

namespace VSlot

/-- Evaluate an extended-family slot. -/
def eval (g : GraphData) (i : Nat) : VSlot → LpVarX
  | .inlD q e => .inl (q.mkD (e.eval g i))
  | .inlN q e => .inl (q.mkN (e.eval g i))
  | .xD q e => q.mkXD (e.eval g i)

end VSlot

/-! ## §3 Row blocks (singleton terms and whole-list blocks) -/

/-- Whole-list block sources: `nodeDarts (el g i)` and the face cycle `pk g i`. -/
inductive DSrc where
  | nodeDarts
  | pk
  deriving DecidableEq, Repr

namespace DSrc

/-- Evaluate a dart-list source. -/
def eval (g : GraphData) (i : Nat) : DSrc → List (Nat × Nat)
  | .nodeDarts => g.nodeDarts (Kepler.Text.LP.G5.el g i)
  | .pk => Kepler.Text.LP.G5.pk g i

end DSrc

/-- A row block over the landed `LpVar` space. -/
inductive BRowF where
  | one (s : VSlotF) (c : Int)
  | mapDarts (q : VK) (src : DSrc) (c : Int)
  | mapNodes (q : VK) (c : Int)
  deriving DecidableEq, Repr

namespace BRowF

/-- Evaluate one block to a list of landed terms. -/
def terms (g : GraphData) (i : Nat) : BRowF → List (LpVar × Int)
  | .one s c => [(s.eval g i, c)]
  | .mapDarts q src c => (src.eval g i).map (fun d => (q.mkD d, c))
  | .mapNodes q c => (g.elements).map (fun x => (q.mkN x, c))

end BRowF

/-- Concatenate the blocks of a landed row (`[b]` case keeps the exact list). -/
def termsOfF (g : GraphData) (i : Nat) : List BRowF → List (LpVar × Int)
  | [] => []
  | [b] => b.terms g i
  | b :: bs => b.terms g i ++ termsOfF g i bs

/-- A row block over the extended `LpVarX` space. -/
inductive BRowX where
  | one (s : VSlot) (c : Int)
  | mapNodes (q : VK) (c : Int)
  | liftF (bs : List BRowF) (rhs : Int)
  deriving DecidableEq, Repr

namespace BRowX

/-- Evaluate one block to a list of extended terms. -/
def terms (g : GraphData) (i : Nat) : BRowX → List (LpVarX × Int)
  | .one s c => [(s.eval g i, c)]
  | .mapNodes q c => (g.elements).map (fun x => (q.mkXN x, c))
  | .liftF bs _ => (termsOfF g i bs).map (fun t => (LpVarX.inl t.1, t.2))

end BRowX

/-- Concatenate the blocks of an extended row (`[b]` case keeps the exact list). -/
def termsOfX (g : GraphData) (i : Nat) : List BRowX → List (LpVarX × Int)
  | [] => []
  | [b] => b.terms g i
  | b :: bs => b.terms g i ++ termsOfX g i bs

end Kepler.Text.LP.G5
