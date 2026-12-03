/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_173 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaRad2Fleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## L2768 -/

def L2768Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2768Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2768Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2768Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2768Cert : NLICert6 := mkRad2Cert L2768Lo L2768Hi L2768Cq L2768Wq

def L2768W : Fin 6 → PInt := rad2W L2768Cert

theorem L2768W_le : ∀ i, (L2768Cert.wq i).toQ ≤ (L2768W i).toQ := rad2W_le _

theorem L2768W_nonneg : ∀ i, 0 ≤ (L2768Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2768Wq i).toQ := by fin_cases i <;> norm_num [L2768Wq, QR.toQ]
  exact h

theorem L2768Shape : L2768Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2768Hlo : ∀ i, ((L2768Lo i).toQ : ℝ) ≤ ((L2768Cq i).toQ : ℝ) := by
  intro i
  have h : (L2768Lo i).toQ ≤ (L2768Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2768Hhi : ∀ i, ((L2768Cq i).toQ : ℝ) ≤ ((L2768Hi i).toQ : ℝ) := by
  intro i
  have h : (L2768Cq i).toQ ≤ (L2768Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2768Hwlo : ∀ i, ((L2768Cq i).toQ : ℝ) - ((L2768Lo i).toQ : ℝ) ≤ ((L2768Wq i).toQ : ℝ) := by
  intro i
  have h : (L2768Cq i).toQ - (L2768Lo i).toQ ≤ (L2768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2768Hwhi : ∀ i, ((L2768Hi i).toQ : ℝ) - ((L2768Cq i).toQ : ℝ) ≤ ((L2768Wq i).toQ : ℝ) := by
  intro i
  have h : (L2768Hi i).toQ - (L2768Cq i).toQ ≤ (L2768Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2768Ctx : NLCtx L2768Cert :=
  mkCtx L2768Cert L2768Hlo L2768Hhi L2768Hwlo L2768Hwhi

/-- **The packed terminal accepts `L2768`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2768Term : pCheckTerm L2768W L2768Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2768TermPos : ∀ x ∈ L2768Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2768Ctx) L2768W_le L2768W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2768Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2768Shape pshapes_len)
    L2768Shape hpos hfoldPS L2768Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2768Bank {x : Fin 6 → ℝ} (hx : x ∈ L2768Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2768TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2769 -/

def L2769Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2769Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2769Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2769Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2769Cert : NLICert6 := mkRad2Cert L2769Lo L2769Hi L2769Cq L2769Wq

def L2769W : Fin 6 → PInt := rad2W L2769Cert

theorem L2769W_le : ∀ i, (L2769Cert.wq i).toQ ≤ (L2769W i).toQ := rad2W_le _

theorem L2769W_nonneg : ∀ i, 0 ≤ (L2769Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2769Wq i).toQ := by fin_cases i <;> norm_num [L2769Wq, QR.toQ]
  exact h

theorem L2769Shape : L2769Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2769Hlo : ∀ i, ((L2769Lo i).toQ : ℝ) ≤ ((L2769Cq i).toQ : ℝ) := by
  intro i
  have h : (L2769Lo i).toQ ≤ (L2769Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2769Hhi : ∀ i, ((L2769Cq i).toQ : ℝ) ≤ ((L2769Hi i).toQ : ℝ) := by
  intro i
  have h : (L2769Cq i).toQ ≤ (L2769Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2769Hwlo : ∀ i, ((L2769Cq i).toQ : ℝ) - ((L2769Lo i).toQ : ℝ) ≤ ((L2769Wq i).toQ : ℝ) := by
  intro i
  have h : (L2769Cq i).toQ - (L2769Lo i).toQ ≤ (L2769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2769Hwhi : ∀ i, ((L2769Hi i).toQ : ℝ) - ((L2769Cq i).toQ : ℝ) ≤ ((L2769Wq i).toQ : ℝ) := by
  intro i
  have h : (L2769Hi i).toQ - (L2769Cq i).toQ ≤ (L2769Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2769Ctx : NLCtx L2769Cert :=
  mkCtx L2769Cert L2769Hlo L2769Hhi L2769Hwlo L2769Hwhi

/-- **The packed terminal accepts `L2769`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2769Term : pCheckTerm L2769W L2769Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2769TermPos : ∀ x ∈ L2769Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2769Ctx) L2769W_le L2769W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2769Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2769Shape pshapes_len)
    L2769Shape hpos hfoldPS L2769Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2769Bank {x : Fin 6 → ℝ} (hx : x ∈ L2769Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2769TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2770 -/

def L2770Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2770Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2770Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2770Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2770Cert : NLICert6 := mkRad2Cert L2770Lo L2770Hi L2770Cq L2770Wq

def L2770W : Fin 6 → PInt := rad2W L2770Cert

theorem L2770W_le : ∀ i, (L2770Cert.wq i).toQ ≤ (L2770W i).toQ := rad2W_le _

theorem L2770W_nonneg : ∀ i, 0 ≤ (L2770Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2770Wq i).toQ := by fin_cases i <;> norm_num [L2770Wq, QR.toQ]
  exact h

theorem L2770Shape : L2770Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2770Hlo : ∀ i, ((L2770Lo i).toQ : ℝ) ≤ ((L2770Cq i).toQ : ℝ) := by
  intro i
  have h : (L2770Lo i).toQ ≤ (L2770Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2770Hhi : ∀ i, ((L2770Cq i).toQ : ℝ) ≤ ((L2770Hi i).toQ : ℝ) := by
  intro i
  have h : (L2770Cq i).toQ ≤ (L2770Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2770Hwlo : ∀ i, ((L2770Cq i).toQ : ℝ) - ((L2770Lo i).toQ : ℝ) ≤ ((L2770Wq i).toQ : ℝ) := by
  intro i
  have h : (L2770Cq i).toQ - (L2770Lo i).toQ ≤ (L2770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2770Hwhi : ∀ i, ((L2770Hi i).toQ : ℝ) - ((L2770Cq i).toQ : ℝ) ≤ ((L2770Wq i).toQ : ℝ) := by
  intro i
  have h : (L2770Hi i).toQ - (L2770Cq i).toQ ≤ (L2770Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2770Ctx : NLCtx L2770Cert :=
  mkCtx L2770Cert L2770Hlo L2770Hhi L2770Hwlo L2770Hwhi

/-- **The packed terminal accepts `L2770`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2770Term : pCheckTerm L2770W L2770Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2770TermPos : ∀ x ∈ L2770Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2770Ctx) L2770W_le L2770W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2770Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2770Shape pshapes_len)
    L2770Shape hpos hfoldPS L2770Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2770Bank {x : Fin 6 → ℝ} (hx : x ∈ L2770Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2770TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2771 -/

def L2771Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2771Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2771Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2771Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2771Cert : NLICert6 := mkRad2Cert L2771Lo L2771Hi L2771Cq L2771Wq

def L2771W : Fin 6 → PInt := rad2W L2771Cert

theorem L2771W_le : ∀ i, (L2771Cert.wq i).toQ ≤ (L2771W i).toQ := rad2W_le _

theorem L2771W_nonneg : ∀ i, 0 ≤ (L2771Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2771Wq i).toQ := by fin_cases i <;> norm_num [L2771Wq, QR.toQ]
  exact h

theorem L2771Shape : L2771Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2771Hlo : ∀ i, ((L2771Lo i).toQ : ℝ) ≤ ((L2771Cq i).toQ : ℝ) := by
  intro i
  have h : (L2771Lo i).toQ ≤ (L2771Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2771Hhi : ∀ i, ((L2771Cq i).toQ : ℝ) ≤ ((L2771Hi i).toQ : ℝ) := by
  intro i
  have h : (L2771Cq i).toQ ≤ (L2771Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2771Hwlo : ∀ i, ((L2771Cq i).toQ : ℝ) - ((L2771Lo i).toQ : ℝ) ≤ ((L2771Wq i).toQ : ℝ) := by
  intro i
  have h : (L2771Cq i).toQ - (L2771Lo i).toQ ≤ (L2771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2771Hwhi : ∀ i, ((L2771Hi i).toQ : ℝ) - ((L2771Cq i).toQ : ℝ) ≤ ((L2771Wq i).toQ : ℝ) := by
  intro i
  have h : (L2771Hi i).toQ - (L2771Cq i).toQ ≤ (L2771Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2771Ctx : NLCtx L2771Cert :=
  mkCtx L2771Cert L2771Hlo L2771Hhi L2771Hwlo L2771Hwhi

/-- **The packed terminal accepts `L2771`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2771Term : pCheckTerm L2771W L2771Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2771TermPos : ∀ x ∈ L2771Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2771Ctx) L2771W_le L2771W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2771Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2771Shape pshapes_len)
    L2771Shape hpos hfoldPS L2771Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2771Bank {x : Fin 6 → ℝ} (hx : x ∈ L2771Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2771TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2772 -/

def L2772Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2772Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2772Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2772Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2772Cert : NLICert6 := mkRad2Cert L2772Lo L2772Hi L2772Cq L2772Wq

def L2772W : Fin 6 → PInt := rad2W L2772Cert

theorem L2772W_le : ∀ i, (L2772Cert.wq i).toQ ≤ (L2772W i).toQ := rad2W_le _

theorem L2772W_nonneg : ∀ i, 0 ≤ (L2772Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2772Wq i).toQ := by fin_cases i <;> norm_num [L2772Wq, QR.toQ]
  exact h

theorem L2772Shape : L2772Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2772Hlo : ∀ i, ((L2772Lo i).toQ : ℝ) ≤ ((L2772Cq i).toQ : ℝ) := by
  intro i
  have h : (L2772Lo i).toQ ≤ (L2772Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2772Hhi : ∀ i, ((L2772Cq i).toQ : ℝ) ≤ ((L2772Hi i).toQ : ℝ) := by
  intro i
  have h : (L2772Cq i).toQ ≤ (L2772Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2772Hwlo : ∀ i, ((L2772Cq i).toQ : ℝ) - ((L2772Lo i).toQ : ℝ) ≤ ((L2772Wq i).toQ : ℝ) := by
  intro i
  have h : (L2772Cq i).toQ - (L2772Lo i).toQ ≤ (L2772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2772Hwhi : ∀ i, ((L2772Hi i).toQ : ℝ) - ((L2772Cq i).toQ : ℝ) ≤ ((L2772Wq i).toQ : ℝ) := by
  intro i
  have h : (L2772Hi i).toQ - (L2772Cq i).toQ ≤ (L2772Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2772Ctx : NLCtx L2772Cert :=
  mkCtx L2772Cert L2772Hlo L2772Hhi L2772Hwlo L2772Hwhi

/-- **The packed terminal accepts `L2772`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2772Term : pCheckTerm L2772W L2772Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2772TermPos : ∀ x ∈ L2772Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2772Ctx) L2772W_le L2772W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2772Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2772Shape pshapes_len)
    L2772Shape hpos hfoldPS L2772Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2772Bank {x : Fin 6 → ℝ} (hx : x ∈ L2772Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2772TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2773 -/

def L2773Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2773Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2773Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2773Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2773Cert : NLICert6 := mkRad2Cert L2773Lo L2773Hi L2773Cq L2773Wq

def L2773W : Fin 6 → PInt := rad2W L2773Cert

theorem L2773W_le : ∀ i, (L2773Cert.wq i).toQ ≤ (L2773W i).toQ := rad2W_le _

theorem L2773W_nonneg : ∀ i, 0 ≤ (L2773Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2773Wq i).toQ := by fin_cases i <;> norm_num [L2773Wq, QR.toQ]
  exact h

theorem L2773Shape : L2773Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2773Hlo : ∀ i, ((L2773Lo i).toQ : ℝ) ≤ ((L2773Cq i).toQ : ℝ) := by
  intro i
  have h : (L2773Lo i).toQ ≤ (L2773Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2773Hhi : ∀ i, ((L2773Cq i).toQ : ℝ) ≤ ((L2773Hi i).toQ : ℝ) := by
  intro i
  have h : (L2773Cq i).toQ ≤ (L2773Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2773Hwlo : ∀ i, ((L2773Cq i).toQ : ℝ) - ((L2773Lo i).toQ : ℝ) ≤ ((L2773Wq i).toQ : ℝ) := by
  intro i
  have h : (L2773Cq i).toQ - (L2773Lo i).toQ ≤ (L2773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2773Hwhi : ∀ i, ((L2773Hi i).toQ : ℝ) - ((L2773Cq i).toQ : ℝ) ≤ ((L2773Wq i).toQ : ℝ) := by
  intro i
  have h : (L2773Hi i).toQ - (L2773Cq i).toQ ≤ (L2773Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2773Ctx : NLCtx L2773Cert :=
  mkCtx L2773Cert L2773Hlo L2773Hhi L2773Hwlo L2773Hwhi

/-- **The packed terminal accepts `L2773`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2773Term : pCheckTerm L2773W L2773Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2773TermPos : ∀ x ∈ L2773Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2773Ctx) L2773W_le L2773W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2773Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2773Shape pshapes_len)
    L2773Shape hpos hfoldPS L2773Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2773Bank {x : Fin 6 → ℝ} (hx : x ∈ L2773Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2773TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2774 -/

def L2774Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2774Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2774Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2774Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2774Cert : NLICert6 := mkRad2Cert L2774Lo L2774Hi L2774Cq L2774Wq

def L2774W : Fin 6 → PInt := rad2W L2774Cert

theorem L2774W_le : ∀ i, (L2774Cert.wq i).toQ ≤ (L2774W i).toQ := rad2W_le _

theorem L2774W_nonneg : ∀ i, 0 ≤ (L2774Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2774Wq i).toQ := by fin_cases i <;> norm_num [L2774Wq, QR.toQ]
  exact h

theorem L2774Shape : L2774Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2774Hlo : ∀ i, ((L2774Lo i).toQ : ℝ) ≤ ((L2774Cq i).toQ : ℝ) := by
  intro i
  have h : (L2774Lo i).toQ ≤ (L2774Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2774Hhi : ∀ i, ((L2774Cq i).toQ : ℝ) ≤ ((L2774Hi i).toQ : ℝ) := by
  intro i
  have h : (L2774Cq i).toQ ≤ (L2774Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2774Hwlo : ∀ i, ((L2774Cq i).toQ : ℝ) - ((L2774Lo i).toQ : ℝ) ≤ ((L2774Wq i).toQ : ℝ) := by
  intro i
  have h : (L2774Cq i).toQ - (L2774Lo i).toQ ≤ (L2774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2774Hwhi : ∀ i, ((L2774Hi i).toQ : ℝ) - ((L2774Cq i).toQ : ℝ) ≤ ((L2774Wq i).toQ : ℝ) := by
  intro i
  have h : (L2774Hi i).toQ - (L2774Cq i).toQ ≤ (L2774Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2774Ctx : NLCtx L2774Cert :=
  mkCtx L2774Cert L2774Hlo L2774Hhi L2774Hwlo L2774Hwhi

/-- **The packed terminal accepts `L2774`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2774Term : pCheckTerm L2774W L2774Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2774TermPos : ∀ x ∈ L2774Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2774Ctx) L2774W_le L2774W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2774Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2774Shape pshapes_len)
    L2774Shape hpos hfoldPS L2774Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2774Bank {x : Fin 6 → ℝ} (hx : x ∈ L2774Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2774TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2775 -/

def L2775Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2775Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2775Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2775Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2775Cert : NLICert6 := mkRad2Cert L2775Lo L2775Hi L2775Cq L2775Wq

def L2775W : Fin 6 → PInt := rad2W L2775Cert

theorem L2775W_le : ∀ i, (L2775Cert.wq i).toQ ≤ (L2775W i).toQ := rad2W_le _

theorem L2775W_nonneg : ∀ i, 0 ≤ (L2775Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2775Wq i).toQ := by fin_cases i <;> norm_num [L2775Wq, QR.toQ]
  exact h

theorem L2775Shape : L2775Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2775Hlo : ∀ i, ((L2775Lo i).toQ : ℝ) ≤ ((L2775Cq i).toQ : ℝ) := by
  intro i
  have h : (L2775Lo i).toQ ≤ (L2775Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2775Hhi : ∀ i, ((L2775Cq i).toQ : ℝ) ≤ ((L2775Hi i).toQ : ℝ) := by
  intro i
  have h : (L2775Cq i).toQ ≤ (L2775Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2775Hwlo : ∀ i, ((L2775Cq i).toQ : ℝ) - ((L2775Lo i).toQ : ℝ) ≤ ((L2775Wq i).toQ : ℝ) := by
  intro i
  have h : (L2775Cq i).toQ - (L2775Lo i).toQ ≤ (L2775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2775Hwhi : ∀ i, ((L2775Hi i).toQ : ℝ) - ((L2775Cq i).toQ : ℝ) ≤ ((L2775Wq i).toQ : ℝ) := by
  intro i
  have h : (L2775Hi i).toQ - (L2775Cq i).toQ ≤ (L2775Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2775Ctx : NLCtx L2775Cert :=
  mkCtx L2775Cert L2775Hlo L2775Hhi L2775Hwlo L2775Hwhi

/-- **The packed terminal accepts `L2775`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2775Term : pCheckTerm L2775W L2775Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2775TermPos : ∀ x ∈ L2775Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2775Ctx) L2775W_le L2775W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2775Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2775Shape pshapes_len)
    L2775Shape hpos hfoldPS L2775Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2775Bank {x : Fin 6 → ℝ} (hx : x ∈ L2775Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2775TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2776 -/

def L2776Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2776Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2776Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2776Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2776Cert : NLICert6 := mkRad2Cert L2776Lo L2776Hi L2776Cq L2776Wq

def L2776W : Fin 6 → PInt := rad2W L2776Cert

theorem L2776W_le : ∀ i, (L2776Cert.wq i).toQ ≤ (L2776W i).toQ := rad2W_le _

theorem L2776W_nonneg : ∀ i, 0 ≤ (L2776Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2776Wq i).toQ := by fin_cases i <;> norm_num [L2776Wq, QR.toQ]
  exact h

theorem L2776Shape : L2776Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2776Hlo : ∀ i, ((L2776Lo i).toQ : ℝ) ≤ ((L2776Cq i).toQ : ℝ) := by
  intro i
  have h : (L2776Lo i).toQ ≤ (L2776Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2776Hhi : ∀ i, ((L2776Cq i).toQ : ℝ) ≤ ((L2776Hi i).toQ : ℝ) := by
  intro i
  have h : (L2776Cq i).toQ ≤ (L2776Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2776Hwlo : ∀ i, ((L2776Cq i).toQ : ℝ) - ((L2776Lo i).toQ : ℝ) ≤ ((L2776Wq i).toQ : ℝ) := by
  intro i
  have h : (L2776Cq i).toQ - (L2776Lo i).toQ ≤ (L2776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2776Hwhi : ∀ i, ((L2776Hi i).toQ : ℝ) - ((L2776Cq i).toQ : ℝ) ≤ ((L2776Wq i).toQ : ℝ) := by
  intro i
  have h : (L2776Hi i).toQ - (L2776Cq i).toQ ≤ (L2776Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2776Ctx : NLCtx L2776Cert :=
  mkCtx L2776Cert L2776Hlo L2776Hhi L2776Hwlo L2776Hwhi

/-- **The packed terminal accepts `L2776`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2776Term : pCheckTerm L2776W L2776Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2776TermPos : ∀ x ∈ L2776Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2776Ctx) L2776W_le L2776W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2776Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2776Shape pshapes_len)
    L2776Shape hpos hfoldPS L2776Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2776Bank {x : Fin 6 → ℝ} (hx : x ∈ L2776Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2776TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2777 -/

def L2777Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2777Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2777Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2777Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2777Cert : NLICert6 := mkRad2Cert L2777Lo L2777Hi L2777Cq L2777Wq

def L2777W : Fin 6 → PInt := rad2W L2777Cert

theorem L2777W_le : ∀ i, (L2777Cert.wq i).toQ ≤ (L2777W i).toQ := rad2W_le _

theorem L2777W_nonneg : ∀ i, 0 ≤ (L2777Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2777Wq i).toQ := by fin_cases i <;> norm_num [L2777Wq, QR.toQ]
  exact h

theorem L2777Shape : L2777Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2777Hlo : ∀ i, ((L2777Lo i).toQ : ℝ) ≤ ((L2777Cq i).toQ : ℝ) := by
  intro i
  have h : (L2777Lo i).toQ ≤ (L2777Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2777Hhi : ∀ i, ((L2777Cq i).toQ : ℝ) ≤ ((L2777Hi i).toQ : ℝ) := by
  intro i
  have h : (L2777Cq i).toQ ≤ (L2777Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2777Hwlo : ∀ i, ((L2777Cq i).toQ : ℝ) - ((L2777Lo i).toQ : ℝ) ≤ ((L2777Wq i).toQ : ℝ) := by
  intro i
  have h : (L2777Cq i).toQ - (L2777Lo i).toQ ≤ (L2777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2777Hwhi : ∀ i, ((L2777Hi i).toQ : ℝ) - ((L2777Cq i).toQ : ℝ) ≤ ((L2777Wq i).toQ : ℝ) := by
  intro i
  have h : (L2777Hi i).toQ - (L2777Cq i).toQ ≤ (L2777Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2777Ctx : NLCtx L2777Cert :=
  mkCtx L2777Cert L2777Hlo L2777Hhi L2777Hwlo L2777Hwhi

/-- **The packed terminal accepts `L2777`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2777Term : pCheckTerm L2777W L2777Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2777TermPos : ∀ x ∈ L2777Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2777Ctx) L2777W_le L2777W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2777Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2777Shape pshapes_len)
    L2777Shape hpos hfoldPS L2777Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2777Bank {x : Fin 6 → ℝ} (hx : x ∈ L2777Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2777TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2778 -/

def L2778Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2778Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2778Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2778Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2778Cert : NLICert6 := mkRad2Cert L2778Lo L2778Hi L2778Cq L2778Wq

def L2778W : Fin 6 → PInt := rad2W L2778Cert

theorem L2778W_le : ∀ i, (L2778Cert.wq i).toQ ≤ (L2778W i).toQ := rad2W_le _

theorem L2778W_nonneg : ∀ i, 0 ≤ (L2778Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2778Wq i).toQ := by fin_cases i <;> norm_num [L2778Wq, QR.toQ]
  exact h

theorem L2778Shape : L2778Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2778Hlo : ∀ i, ((L2778Lo i).toQ : ℝ) ≤ ((L2778Cq i).toQ : ℝ) := by
  intro i
  have h : (L2778Lo i).toQ ≤ (L2778Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2778Hhi : ∀ i, ((L2778Cq i).toQ : ℝ) ≤ ((L2778Hi i).toQ : ℝ) := by
  intro i
  have h : (L2778Cq i).toQ ≤ (L2778Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2778Hwlo : ∀ i, ((L2778Cq i).toQ : ℝ) - ((L2778Lo i).toQ : ℝ) ≤ ((L2778Wq i).toQ : ℝ) := by
  intro i
  have h : (L2778Cq i).toQ - (L2778Lo i).toQ ≤ (L2778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2778Hwhi : ∀ i, ((L2778Hi i).toQ : ℝ) - ((L2778Cq i).toQ : ℝ) ≤ ((L2778Wq i).toQ : ℝ) := by
  intro i
  have h : (L2778Hi i).toQ - (L2778Cq i).toQ ≤ (L2778Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2778Ctx : NLCtx L2778Cert :=
  mkCtx L2778Cert L2778Hlo L2778Hhi L2778Hwlo L2778Hwhi

/-- **The packed terminal accepts `L2778`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2778Term : pCheckTerm L2778W L2778Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2778TermPos : ∀ x ∈ L2778Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2778Ctx) L2778W_le L2778W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2778Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2778Shape pshapes_len)
    L2778Shape hpos hfoldPS L2778Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2778Bank {x : Fin 6 → ℝ} (hx : x ∈ L2778Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2778TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2779 -/

def L2779Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2779Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2779Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2779Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2779Cert : NLICert6 := mkRad2Cert L2779Lo L2779Hi L2779Cq L2779Wq

def L2779W : Fin 6 → PInt := rad2W L2779Cert

theorem L2779W_le : ∀ i, (L2779Cert.wq i).toQ ≤ (L2779W i).toQ := rad2W_le _

theorem L2779W_nonneg : ∀ i, 0 ≤ (L2779Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2779Wq i).toQ := by fin_cases i <;> norm_num [L2779Wq, QR.toQ]
  exact h

theorem L2779Shape : L2779Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2779Hlo : ∀ i, ((L2779Lo i).toQ : ℝ) ≤ ((L2779Cq i).toQ : ℝ) := by
  intro i
  have h : (L2779Lo i).toQ ≤ (L2779Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2779Hhi : ∀ i, ((L2779Cq i).toQ : ℝ) ≤ ((L2779Hi i).toQ : ℝ) := by
  intro i
  have h : (L2779Cq i).toQ ≤ (L2779Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2779Hwlo : ∀ i, ((L2779Cq i).toQ : ℝ) - ((L2779Lo i).toQ : ℝ) ≤ ((L2779Wq i).toQ : ℝ) := by
  intro i
  have h : (L2779Cq i).toQ - (L2779Lo i).toQ ≤ (L2779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2779Hwhi : ∀ i, ((L2779Hi i).toQ : ℝ) - ((L2779Cq i).toQ : ℝ) ≤ ((L2779Wq i).toQ : ℝ) := by
  intro i
  have h : (L2779Hi i).toQ - (L2779Cq i).toQ ≤ (L2779Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2779Ctx : NLCtx L2779Cert :=
  mkCtx L2779Cert L2779Hlo L2779Hhi L2779Hwlo L2779Hwhi

/-- **The packed terminal accepts `L2779`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2779Term : pCheckTerm L2779W L2779Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2779TermPos : ∀ x ∈ L2779Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2779Ctx) L2779W_le L2779W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2779Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2779Shape pshapes_len)
    L2779Shape hpos hfoldPS L2779Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2779Bank {x : Fin 6 → ℝ} (hx : x ∈ L2779Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2779TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2780 -/

def L2780Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2780Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2780Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2780Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2780Cert : NLICert6 := mkRad2Cert L2780Lo L2780Hi L2780Cq L2780Wq

def L2780W : Fin 6 → PInt := rad2W L2780Cert

theorem L2780W_le : ∀ i, (L2780Cert.wq i).toQ ≤ (L2780W i).toQ := rad2W_le _

theorem L2780W_nonneg : ∀ i, 0 ≤ (L2780Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2780Wq i).toQ := by fin_cases i <;> norm_num [L2780Wq, QR.toQ]
  exact h

theorem L2780Shape : L2780Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2780Hlo : ∀ i, ((L2780Lo i).toQ : ℝ) ≤ ((L2780Cq i).toQ : ℝ) := by
  intro i
  have h : (L2780Lo i).toQ ≤ (L2780Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2780Hhi : ∀ i, ((L2780Cq i).toQ : ℝ) ≤ ((L2780Hi i).toQ : ℝ) := by
  intro i
  have h : (L2780Cq i).toQ ≤ (L2780Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2780Hwlo : ∀ i, ((L2780Cq i).toQ : ℝ) - ((L2780Lo i).toQ : ℝ) ≤ ((L2780Wq i).toQ : ℝ) := by
  intro i
  have h : (L2780Cq i).toQ - (L2780Lo i).toQ ≤ (L2780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2780Hwhi : ∀ i, ((L2780Hi i).toQ : ℝ) - ((L2780Cq i).toQ : ℝ) ≤ ((L2780Wq i).toQ : ℝ) := by
  intro i
  have h : (L2780Hi i).toQ - (L2780Cq i).toQ ≤ (L2780Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2780Ctx : NLCtx L2780Cert :=
  mkCtx L2780Cert L2780Hlo L2780Hhi L2780Hwlo L2780Hwhi

/-- **The packed terminal accepts `L2780`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2780Term : pCheckTerm L2780W L2780Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2780TermPos : ∀ x ∈ L2780Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2780Ctx) L2780W_le L2780W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2780Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2780Shape pshapes_len)
    L2780Shape hpos hfoldPS L2780Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2780Bank {x : Fin 6 → ℝ} (hx : x ∈ L2780Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2780TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2781 -/

def L2781Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2781Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2781Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2781Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2781Cert : NLICert6 := mkRad2Cert L2781Lo L2781Hi L2781Cq L2781Wq

def L2781W : Fin 6 → PInt := rad2W L2781Cert

theorem L2781W_le : ∀ i, (L2781Cert.wq i).toQ ≤ (L2781W i).toQ := rad2W_le _

theorem L2781W_nonneg : ∀ i, 0 ≤ (L2781Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2781Wq i).toQ := by fin_cases i <;> norm_num [L2781Wq, QR.toQ]
  exact h

theorem L2781Shape : L2781Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2781Hlo : ∀ i, ((L2781Lo i).toQ : ℝ) ≤ ((L2781Cq i).toQ : ℝ) := by
  intro i
  have h : (L2781Lo i).toQ ≤ (L2781Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2781Hhi : ∀ i, ((L2781Cq i).toQ : ℝ) ≤ ((L2781Hi i).toQ : ℝ) := by
  intro i
  have h : (L2781Cq i).toQ ≤ (L2781Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2781Hwlo : ∀ i, ((L2781Cq i).toQ : ℝ) - ((L2781Lo i).toQ : ℝ) ≤ ((L2781Wq i).toQ : ℝ) := by
  intro i
  have h : (L2781Cq i).toQ - (L2781Lo i).toQ ≤ (L2781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2781Hwhi : ∀ i, ((L2781Hi i).toQ : ℝ) - ((L2781Cq i).toQ : ℝ) ≤ ((L2781Wq i).toQ : ℝ) := by
  intro i
  have h : (L2781Hi i).toQ - (L2781Cq i).toQ ≤ (L2781Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2781Ctx : NLCtx L2781Cert :=
  mkCtx L2781Cert L2781Hlo L2781Hhi L2781Hwlo L2781Hwhi

/-- **The packed terminal accepts `L2781`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2781Term : pCheckTerm L2781W L2781Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2781TermPos : ∀ x ∈ L2781Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2781Ctx) L2781W_le L2781W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2781Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2781Shape pshapes_len)
    L2781Shape hpos hfoldPS L2781Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2781Bank {x : Fin 6 → ℝ} (hx : x ∈ L2781Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2781TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2782 -/

def L2782Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2782Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2782Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2782Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2782Cert : NLICert6 := mkRad2Cert L2782Lo L2782Hi L2782Cq L2782Wq

def L2782W : Fin 6 → PInt := rad2W L2782Cert

theorem L2782W_le : ∀ i, (L2782Cert.wq i).toQ ≤ (L2782W i).toQ := rad2W_le _

theorem L2782W_nonneg : ∀ i, 0 ≤ (L2782Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2782Wq i).toQ := by fin_cases i <;> norm_num [L2782Wq, QR.toQ]
  exact h

theorem L2782Shape : L2782Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2782Hlo : ∀ i, ((L2782Lo i).toQ : ℝ) ≤ ((L2782Cq i).toQ : ℝ) := by
  intro i
  have h : (L2782Lo i).toQ ≤ (L2782Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2782Hhi : ∀ i, ((L2782Cq i).toQ : ℝ) ≤ ((L2782Hi i).toQ : ℝ) := by
  intro i
  have h : (L2782Cq i).toQ ≤ (L2782Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2782Hwlo : ∀ i, ((L2782Cq i).toQ : ℝ) - ((L2782Lo i).toQ : ℝ) ≤ ((L2782Wq i).toQ : ℝ) := by
  intro i
  have h : (L2782Cq i).toQ - (L2782Lo i).toQ ≤ (L2782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2782Hwhi : ∀ i, ((L2782Hi i).toQ : ℝ) - ((L2782Cq i).toQ : ℝ) ≤ ((L2782Wq i).toQ : ℝ) := by
  intro i
  have h : (L2782Hi i).toQ - (L2782Cq i).toQ ≤ (L2782Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2782Ctx : NLCtx L2782Cert :=
  mkCtx L2782Cert L2782Hlo L2782Hhi L2782Hwlo L2782Hwhi

/-- **The packed terminal accepts `L2782`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2782Term : pCheckTerm L2782W L2782Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2782TermPos : ∀ x ∈ L2782Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2782Ctx) L2782W_le L2782W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2782Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2782Shape pshapes_len)
    L2782Shape hpos hfoldPS L2782Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2782Bank {x : Fin 6 → ℝ} (hx : x ∈ L2782Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2782TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2783 -/

def L2783Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2783Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2783Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2783Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2783Cert : NLICert6 := mkRad2Cert L2783Lo L2783Hi L2783Cq L2783Wq

def L2783W : Fin 6 → PInt := rad2W L2783Cert

theorem L2783W_le : ∀ i, (L2783Cert.wq i).toQ ≤ (L2783W i).toQ := rad2W_le _

theorem L2783W_nonneg : ∀ i, 0 ≤ (L2783Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2783Wq i).toQ := by fin_cases i <;> norm_num [L2783Wq, QR.toQ]
  exact h

theorem L2783Shape : L2783Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2783Hlo : ∀ i, ((L2783Lo i).toQ : ℝ) ≤ ((L2783Cq i).toQ : ℝ) := by
  intro i
  have h : (L2783Lo i).toQ ≤ (L2783Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2783Hhi : ∀ i, ((L2783Cq i).toQ : ℝ) ≤ ((L2783Hi i).toQ : ℝ) := by
  intro i
  have h : (L2783Cq i).toQ ≤ (L2783Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2783Hwlo : ∀ i, ((L2783Cq i).toQ : ℝ) - ((L2783Lo i).toQ : ℝ) ≤ ((L2783Wq i).toQ : ℝ) := by
  intro i
  have h : (L2783Cq i).toQ - (L2783Lo i).toQ ≤ (L2783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2783Hwhi : ∀ i, ((L2783Hi i).toQ : ℝ) - ((L2783Cq i).toQ : ℝ) ≤ ((L2783Wq i).toQ : ℝ) := by
  intro i
  have h : (L2783Hi i).toQ - (L2783Cq i).toQ ≤ (L2783Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2783Ctx : NLCtx L2783Cert :=
  mkCtx L2783Cert L2783Hlo L2783Hhi L2783Hwlo L2783Hwhi

/-- **The packed terminal accepts `L2783`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2783Term : pCheckTerm L2783W L2783Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2783TermPos : ∀ x ∈ L2783Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2783Ctx) L2783W_le L2783W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2783Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2783Shape pshapes_len)
    L2783Shape hpos hfoldPS L2783Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2783Bank {x : Fin 6 → ℝ} (hx : x ∈ L2783Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2783TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
