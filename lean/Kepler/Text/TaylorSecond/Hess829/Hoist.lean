/-
Kepler.Text.TaylorSecond.Hess829.Hoist — lane `829-hessian-dag-w1` (2026-12-03).

Loop-invariant hoisting (arm B1 of the sharing A/B): the baseline checker's
per-phase functions re-evaluate the same `hEval` calls many times
(`rhoQ`/`drhoQ`/`drho2Q` once per Hessian entry, `gExpr` once per use,
`deltaT` in both `guardLayer` and `dihBoxAll`, the point-box tables in both
`dihPointAll` and `vEncl`, `rhoQ` at the centre in both `g2All` and `vEncl`).
The hoisted variants take those evaluations as arguments; each is computed
once per box.

Every hoisted function is **definitionally** equal (zeta/beta) to the
baseline one when fed the baseline evaluations, so value equality is `rfl`
and soundness transports through `checkLeaf_sound` unchanged.  Grid, boxes,
guard/reject semantics and certificate data are untouched.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.Checker

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Hoisted guard layer (Δ evaluation supplied) -/

/-- Guard layer with the `Δ` enclosure supplied. -/
def guardLayerH (D : Option QI) (bx : QBox) (brs : List QI) : Option QI :=
  match D with
  | none => none
  | some D0 =>
    if !dPos D0.lo then none else
    match hEval bx (.poly (uaT 0)) brs with
    | none => none
    | some U0 =>
      if !dPos U0.lo then none else
      match hEval bx (.poly (ubT 0)) brs with
      | none => none
      | some V0 =>
        if !dPos V0.lo then none else
        match hEval bx (.poly (uaT 1)) brs with
        | none => none
        | some U1 =>
          if !dPos U1.lo then none else
          match hEval bx (.poly (ubT 1)) brs with
          | none => none
          | some V1 =>
            if !dPos V1.lo then none else
            match hEval bx (.poly (uaT 2)) brs with
            | none => none
            | some U2 =>
              if !dPos U2.lo then none else
              match hEval bx (.poly (ubT 2)) brs with
              | none => none
              | some V2 =>
                if !dPos V2.lo then none else some D0

theorem guardLayerH_eq (bx : QBox) (brs : List QI) :
    guardLayerH (hEval bx (.poly deltaT) brs) bx brs = guardLayer bx brs := rfl

/-! ## Hoisted dih enclosures (Δ and d4 evaluations supplied) -/

/-- Box dih enclosures with the atom evaluations supplied. -/
def dihBoxAllH (D d0 d1 d2 : Option QI) (bx : QBox) (brs : List QI) :
    Option (Fin 3 → QI) :=
  match D with
  | none => none
  | some Dv =>
    match d0 with
    | none => none
    | some d0v =>
      match d1 with
      | none => none
      | some d1v =>
        match d2 with
        | none => none
        | some d2v =>
          match dihEncl ⟨bx.lo 0, bx.hi 0⟩ Dv d0v brs with
          | none => none
          | some h0 =>
            match dihEncl ⟨bx.lo 1, bx.hi 1⟩ Dv d1v brs with
            | none => none
            | some h1 =>
              match dihEncl ⟨bx.lo 2, bx.hi 2⟩ Dv d2v brs with
              | none => none
              | some h2 => some ![h0, h1, h2]

theorem dihBoxAllH_eq (bx : QBox) (brs : List QI) :
    dihBoxAllH (hEval bx (.poly deltaT) brs) (hEval bx (.poly (d4T 0)) brs)
      (hEval bx (.poly (d4T 1)) brs) (hEval bx (.poly (d4T 2)) brs) bx brs
      = dihBoxAll bx brs := rfl

/-- Point dih enclosures with the atom evaluations supplied. -/
def dihPointAllH (D d0 d1 d2 : Option QI) (bx : QBox) (brs : List QI) :
    Option (Fin 3 → QI) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  match D with
  | none => none
  | some Dv =>
    match d0 with
    | none => none
    | some d0v =>
      match d1 with
      | none => none
      | some d1v =>
        match d2 with
        | none => none
        | some d2v =>
          match dihEncl ⟨pt.lo 0, pt.hi 0⟩ Dv d0v brs with
          | none => none
          | some h0 =>
            match dihEncl ⟨pt.lo 1, pt.hi 1⟩ Dv d1v brs with
            | none => none
            | some h1 =>
              match dihEncl ⟨pt.lo 2, pt.hi 2⟩ Dv d2v brs with
              | none => none
              | some h2 => some ![h0, h1, h2]

theorem dihPointAllH_eq (bx : QBox) (brs : List QI) :
    dihPointAllH (hEval ⟨bx.c, bx.c⟩ (.poly deltaT) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 0)) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 1)) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 2)) brs) bx brs
      = dihPointAll bx brs := rfl

/-! ## Hoisted Hessian assembly (rho family + g evaluations supplied) -/

/-- `h2Term` with the rho-family and `gExpr` evaluations supplied. -/
def h2TermH (bx : QBox) (i : Fin 3) (j k : Fin 6) (dihv : QI) (brs : List QI)
    (R DR D2 : Option QI) (gF : Fin 6 → Option QI) : Option QI :=
  match R with
  | none => none
  | some Rv =>
    match hEval bx (hExpr i j k) brs with
    | none => none
    | some H =>
      if j = ax i then
        match DR with
        | none => none
        | some DRv =>
          match gF k with
          | none => none
          | some GK =>
            if k = ax i then
              match gF j with
              | none => none
              | some GJ =>
                match D2 with
                | none => none
                | some D2v =>
                  some (qadd (qadd (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GK)))
                    (qneg (qmul DRv GJ))) (qneg (qmul D2v dihv)))
            else some (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GK)))
    else if k = ax i then
      match DR with
      | none => none
      | some DRv =>
        match gF j with
        | none => none
        | some GJ => some (qadd (qneg (qmul Rv H)) (qneg (qmul DRv GJ)))
    else some (qneg (qmul Rv H))

theorem h2TermH_eq (bx : QBox) (i : Fin 3) (j k : Fin 6) (dihv : QI) (brs : List QI) :
    h2TermH bx i j k dihv brs (hEval bx (rhoQ i) brs) (hEval bx (drhoQ i) brs)
      (hEval bx (drho2Q i) brs) (fun m => hEval bx (gExpr i m) brs)
      = h2Term bx i j k dihv brs := rfl

/-- `h2Encl` with the shared evaluations supplied. -/
def h2EnclH (bx : QBox) (j k : Fin 6) (dihv : Fin 3 → QI) (brs : List QI)
    (R DR D2 : Fin 3 → Option QI) (gF : Fin 3 → Fin 6 → Option QI) : Option QI :=
  match h2TermH bx 0 j k (dihv 0) brs (R 0) (DR 0) (D2 0) (gF 0) with
  | none => none
  | some T0 =>
    match h2TermH bx 1 j k (dihv 1) brs (R 1) (DR 1) (D2 1) (gF 1) with
    | none => none
    | some T1 =>
      match h2TermH bx 2 j k (dihv 2) brs (R 2) (DR 2) (D2 2) (gF 2) with
      | none => none
      | some T2 => some (qadd (qadd T0 T1) T2)

/-- All 21 lower-triangle Hessian enclosures, with the rho family and the
box `gExpr` evaluations computed once. -/
def h2AllH (bx : QBox) (dhv : Fin 3 → QI) (brs : List QI) :
    Option (Fin 6 → Fin 6 → QI) :=
  let R : Fin 3 → Option QI := fun i => hEval bx (rhoQ i) brs
  let DR : Fin 3 → Option QI := fun i => hEval bx (drhoQ i) brs
  let D2 : Fin 3 → Option QI := fun i => hEval bx (drho2Q i) brs
  let gF : Fin 3 → Fin 6 → Option QI := fun i m => hEval bx (gExpr i m) brs
  match h2EnclH bx 0 0 dhv brs R DR D2 gF with
  | none => none
  | some e00 =>
    match h2EnclH bx 1 0 dhv brs R DR D2 gF with
    | none => none
    | some e10 =>
      match h2EnclH bx 1 1 dhv brs R DR D2 gF with
      | none => none
      | some e11 =>
        match h2EnclH bx 2 0 dhv brs R DR D2 gF with
        | none => none
        | some e20 =>
          match h2EnclH bx 2 1 dhv brs R DR D2 gF with
          | none => none
          | some e21 =>
            match h2EnclH bx 2 2 dhv brs R DR D2 gF with
            | none => none
            | some e22 =>
              match h2EnclH bx 3 0 dhv brs R DR D2 gF with
              | none => none
              | some e30 =>
                match h2EnclH bx 3 1 dhv brs R DR D2 gF with
                | none => none
                | some e31 =>
                  match h2EnclH bx 3 2 dhv brs R DR D2 gF with
                  | none => none
                  | some e32 =>
                    match h2EnclH bx 3 3 dhv brs R DR D2 gF with
                    | none => none
                    | some e33 =>
                      match h2EnclH bx 4 0 dhv brs R DR D2 gF with
                      | none => none
                      | some e40 =>
                        match h2EnclH bx 4 1 dhv brs R DR D2 gF with
                        | none => none
                        | some e41 =>
                          match h2EnclH bx 4 2 dhv brs R DR D2 gF with
                          | none => none
                          | some e42 =>
                            match h2EnclH bx 4 3 dhv brs R DR D2 gF with
                            | none => none
                            | some e43 =>
                              match h2EnclH bx 4 4 dhv brs R DR D2 gF with
                              | none => none
                              | some e44 =>
                                match h2EnclH bx 5 0 dhv brs R DR D2 gF with
                                | none => none
                                | some e50 =>
                                  match h2EnclH bx 5 1 dhv brs R DR D2 gF with
                                  | none => none
                                  | some e51 =>
                                    match h2EnclH bx 5 2 dhv brs R DR D2 gF with
                                    | none => none
                                    | some e52 =>
                                      match h2EnclH bx 5 3 dhv brs R DR D2 gF with
                                      | none => none
                                      | some e53 =>
                                        match h2EnclH bx 5 4 dhv brs R DR D2 gF with
                                        | none => none
                                        | some e54 =>
                                          match h2EnclH bx 5 5 dhv brs R DR D2 gF with
                                          | none => none
                                          | some e55 =>
                                            some (h2Get e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44 e50 e51 e52 e53 e54 e55)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem h2AllH_eq (bx : QBox) (dhv : Fin 3 → QI) (brs : List QI) :
    h2AllH bx dhv brs = h2All bx dhv brs := rfl

/-! ## Hoisted gradient assembly -/

/-- `g2Term` with the rho evaluations supplied. -/
def g2TermH (pt : QBox) (i : Fin 3) (j : Fin 6) (dihv : QI) (brs : List QI)
    (R DR G : Option QI) : Option QI :=
  match R with
  | none => none
  | some Rv =>
    match G with
    | none => none
    | some Gv =>
      if j = ax i then
        match DR with
        | none => none
        | some DRv => some (qadd (qmul Rv Gv) (qmul DRv dihv))
      else some (qmul Rv Gv)

theorem g2TermH_eq (pt : QBox) (i : Fin 3) (j : Fin 6) (dihv : QI) (brs : List QI) :
    g2TermH pt i j dihv brs (hEval pt (rhoQ i) brs) (hEval pt (drhoQ i) brs)
      (hEval pt (gExpr i j) brs)
      = g2Term pt i j dihv brs := rfl

/-- `g2Encl` with shared evaluations supplied. -/
def g2EnclH (pt : QBox) (j : Fin 6) (dihv : Fin 3 → QI) (brs : List QI)
    (R DR : Fin 3 → Option QI) (gF : Fin 3 → Fin 6 → Option QI) : Option QI :=
  match g2TermH pt 0 j (dihv 0) brs (R 0) (DR 0) (gF 0 j) with
  | none => none
  | some T0 =>
    match g2TermH pt 1 j (dihv 1) brs (R 1) (DR 1) (gF 1 j) with
    | none => none
    | some T1 =>
      match g2TermH pt 2 j (dihv 2) brs (R 2) (DR 2) (gF 2 j) with
      | none => none
      | some T2 => some (qneg (qadd (qadd T0 T1) T2))

/-- Point gradient enclosures with the rho evaluations computed once. -/
def g2AllH (pt : QBox) (dhv : Fin 3 → QI) (brs : List QI)
    (R DR : Fin 3 → Option QI) : Option (Fin 6 → QI) :=
  let gF : Fin 3 → Fin 6 → Option QI := fun i m => hEval pt (gExpr i m) brs
  match g2EnclH pt 0 dhv brs R DR gF with
  | none => none
  | some g0 =>
    match g2EnclH pt 1 dhv brs R DR gF with
    | none => none
    | some g1 =>
      match g2EnclH pt 2 dhv brs R DR gF with
      | none => none
      | some g2 =>
        match g2EnclH pt 3 dhv brs R DR gF with
        | none => none
        | some g3 =>
          match g2EnclH pt 4 dhv brs R DR gF with
          | none => none
          | some g4 =>
            match g2EnclH pt 5 dhv brs R DR gF with
            | none => none
            | some g5 => some ![g0, g1, g2, g3, g4, g5]

theorem g2AllH_eq (pt : QBox) (dhv : Fin 3 → QI) (brs : List QI) :
    g2AllH pt dhv brs (fun i => hEval pt (rhoQ i) brs)
      (fun i => hEval pt (drhoQ i) brs) = g2All pt dhv brs := rfl

/-! ## Hoisted value channel -/

/-- `vEncl` with the point atom and rho evaluations supplied. -/
def vEnclH (bx : QBox) (brs : List QI) (Dc d0 d1 d2 : Option QI)
    (R : Fin 3 → Option QI) : Option QI :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  match Dc with
  | none => none
  | some Dcv =>
    match d0 with
    | none => none
    | some d40 =>
      match d1 with
      | none => none
      | some d41 =>
        match d2 with
        | none => none
        | some d42 =>
          match dihEncl ⟨pt.lo 0, pt.hi 0⟩ Dcv d40 brs with
          | none => none
          | some dh0 =>
            match dihEncl ⟨pt.lo 1, pt.hi 1⟩ Dcv d41 brs with
            | none => none
            | some dh1 =>
              match dihEncl ⟨pt.lo 2, pt.hi 2⟩ Dcv d42 brs with
              | none => none
              | some dh2 =>
                match R 0 with
                | none => none
                | some R0 =>
                  match R 1 with
                  | none => none
                  | some R1 =>
                    match R 2 with
                    | none => none
                    | some R2 =>
                      some (qsub (qsub (qsub vConstQI (qmul R0 dh0))
                        (qmul R1 dh1)) (qmul R2 dh2))

theorem vEnclH_eq (bx : QBox) (brs : List QI) :
    vEnclH bx brs (hEval ⟨bx.c, bx.c⟩ (.poly deltaT) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 0)) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 1)) brs)
      (hEval ⟨bx.c, bx.c⟩ (.poly (d4T 2)) brs)
      (fun i => hEval ⟨bx.c, bx.c⟩ (rhoQ i) brs)
      = vEncl bx brs := rfl

/-! ## The hoisted leaf checker -/

/-- The full leaf checker with shared evaluations (arm B1). -/
def checkLeafH (bx : QBox) (brs : List QI) :
    Option (QI × (Fin 6 → QI) × (Fin 6 → Fin 6 → QI) × QR) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  let D := hEval bx (.poly deltaT) brs
  let Dc := hEval pt (.poly deltaT) brs
  let d40 := hEval pt (.poly (d4T 0)) brs
  let d41 := hEval pt (.poly (d4T 1)) brs
  let d42 := hEval pt (.poly (d4T 2)) brs
  let Rp : Fin 3 → Option QI := fun i => hEval pt (rhoQ i) brs
  let DRp : Fin 3 → Option QI := fun i => hEval pt (drhoQ i) brs
  match guardLayerH D bx brs with
  | none => none
  | some _ =>
    match dihBoxAllH D (hEval bx (.poly (d4T 0)) brs) (hEval bx (.poly (d4T 1)) brs)
        (hEval bx (.poly (d4T 2)) brs) bx brs with
    | none => none
    | some dhvB =>
      match h2AllH bx dhvB brs with
      | none => none
      | some H2 =>
        match dihPointAllH Dc d40 d41 d42 bx brs with
        | none => none
        | some dhvC =>
          match g2AllH pt dhvC brs Rp DRp with
          | none => none
          | some g2 =>
            match vEnclH bx brs Dc d40 d41 d42 Rp with
            | none => none
            | some v =>
              if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
              else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 3200000 in
/-- **Value equality with the baseline checker** (per-layer transport). -/
theorem checkLeafH_eq (bx : QBox) (brs : List QI) :
    checkLeafH bx brs = checkLeaf bx brs := by
  unfold checkLeafH checkLeaf
  simp only [guardLayerH_eq, dihBoxAllH_eq, h2AllH_eq, dihPointAllH_eq,
    g2AllH_eq, vEnclH_eq]
  rfl

/-- **Soundness of the hoisted checker** (transported, statement unchanged). -/
theorem checkLeafH_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI)
    (v : QI) (g2 : Fin 6 → QI) (H2 : Fin 6 → Fin 6 → QI) (ub : QR)
    (h : checkLeafH bx brs = some (v, g2, H2, ub)) :
    ∀ x ∈ bx.set, f2F x < 0 :=
  checkLeaf_sound bx hpos hne brs v g2 H2 ub (checkLeafH_eq bx brs ▸ h)

#print axioms checkLeafH_eq
#print axioms checkLeafH_sound

end Hess829
end Kepler.Text.TaylorSecond
