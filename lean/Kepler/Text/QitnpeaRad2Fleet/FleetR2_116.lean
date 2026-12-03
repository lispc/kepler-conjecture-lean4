/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_116 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1856 -/

def L1856Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1856Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1856Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1856Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1856Cert : NLICert6 := mkRad2Cert L1856Lo L1856Hi L1856Cq L1856Wq

def L1856W : Fin 6 → PInt := rad2W L1856Cert

theorem L1856W_le : ∀ i, (L1856Cert.wq i).toQ ≤ (L1856W i).toQ := rad2W_le _

theorem L1856W_nonneg : ∀ i, 0 ≤ (L1856Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1856Wq i).toQ := by fin_cases i <;> norm_num [L1856Wq, QR.toQ]
  exact h

theorem L1856Shape : L1856Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1856Hlo : ∀ i, ((L1856Lo i).toQ : ℝ) ≤ ((L1856Cq i).toQ : ℝ) := by
  intro i
  have h : (L1856Lo i).toQ ≤ (L1856Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1856Hhi : ∀ i, ((L1856Cq i).toQ : ℝ) ≤ ((L1856Hi i).toQ : ℝ) := by
  intro i
  have h : (L1856Cq i).toQ ≤ (L1856Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1856Hwlo : ∀ i, ((L1856Cq i).toQ : ℝ) - ((L1856Lo i).toQ : ℝ) ≤ ((L1856Wq i).toQ : ℝ) := by
  intro i
  have h : (L1856Cq i).toQ - (L1856Lo i).toQ ≤ (L1856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1856Hwhi : ∀ i, ((L1856Hi i).toQ : ℝ) - ((L1856Cq i).toQ : ℝ) ≤ ((L1856Wq i).toQ : ℝ) := by
  intro i
  have h : (L1856Hi i).toQ - (L1856Cq i).toQ ≤ (L1856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1856Ctx : NLCtx L1856Cert :=
  mkCtx L1856Cert L1856Hlo L1856Hhi L1856Hwlo L1856Hwhi

/-- **The packed terminal accepts `L1856`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1856Term : pCheckTerm L1856W L1856Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1856TermPos : ∀ x ∈ L1856Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1856Ctx) L1856W_le L1856W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1856Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1856Shape pshapes_len)
    L1856Shape hpos hfoldPS L1856Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1856Bank {x : Fin 6 → ℝ} (hx : x ∈ L1856Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1856TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1857 -/

def L1857Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1857Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1857Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1857Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1857Cert : NLICert6 := mkRad2Cert L1857Lo L1857Hi L1857Cq L1857Wq

def L1857W : Fin 6 → PInt := rad2W L1857Cert

theorem L1857W_le : ∀ i, (L1857Cert.wq i).toQ ≤ (L1857W i).toQ := rad2W_le _

theorem L1857W_nonneg : ∀ i, 0 ≤ (L1857Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1857Wq i).toQ := by fin_cases i <;> norm_num [L1857Wq, QR.toQ]
  exact h

theorem L1857Shape : L1857Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1857Hlo : ∀ i, ((L1857Lo i).toQ : ℝ) ≤ ((L1857Cq i).toQ : ℝ) := by
  intro i
  have h : (L1857Lo i).toQ ≤ (L1857Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1857Hhi : ∀ i, ((L1857Cq i).toQ : ℝ) ≤ ((L1857Hi i).toQ : ℝ) := by
  intro i
  have h : (L1857Cq i).toQ ≤ (L1857Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1857Hwlo : ∀ i, ((L1857Cq i).toQ : ℝ) - ((L1857Lo i).toQ : ℝ) ≤ ((L1857Wq i).toQ : ℝ) := by
  intro i
  have h : (L1857Cq i).toQ - (L1857Lo i).toQ ≤ (L1857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1857Hwhi : ∀ i, ((L1857Hi i).toQ : ℝ) - ((L1857Cq i).toQ : ℝ) ≤ ((L1857Wq i).toQ : ℝ) := by
  intro i
  have h : (L1857Hi i).toQ - (L1857Cq i).toQ ≤ (L1857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1857Ctx : NLCtx L1857Cert :=
  mkCtx L1857Cert L1857Hlo L1857Hhi L1857Hwlo L1857Hwhi

/-- **The packed terminal accepts `L1857`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1857Term : pCheckTerm L1857W L1857Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1857TermPos : ∀ x ∈ L1857Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1857Ctx) L1857W_le L1857W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1857Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1857Shape pshapes_len)
    L1857Shape hpos hfoldPS L1857Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1857Bank {x : Fin 6 → ℝ} (hx : x ∈ L1857Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1857TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1858 -/

def L1858Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1858Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1858Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1858Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1858Cert : NLICert6 := mkRad2Cert L1858Lo L1858Hi L1858Cq L1858Wq

def L1858W : Fin 6 → PInt := rad2W L1858Cert

theorem L1858W_le : ∀ i, (L1858Cert.wq i).toQ ≤ (L1858W i).toQ := rad2W_le _

theorem L1858W_nonneg : ∀ i, 0 ≤ (L1858Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1858Wq i).toQ := by fin_cases i <;> norm_num [L1858Wq, QR.toQ]
  exact h

theorem L1858Shape : L1858Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1858Hlo : ∀ i, ((L1858Lo i).toQ : ℝ) ≤ ((L1858Cq i).toQ : ℝ) := by
  intro i
  have h : (L1858Lo i).toQ ≤ (L1858Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1858Hhi : ∀ i, ((L1858Cq i).toQ : ℝ) ≤ ((L1858Hi i).toQ : ℝ) := by
  intro i
  have h : (L1858Cq i).toQ ≤ (L1858Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1858Hwlo : ∀ i, ((L1858Cq i).toQ : ℝ) - ((L1858Lo i).toQ : ℝ) ≤ ((L1858Wq i).toQ : ℝ) := by
  intro i
  have h : (L1858Cq i).toQ - (L1858Lo i).toQ ≤ (L1858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1858Hwhi : ∀ i, ((L1858Hi i).toQ : ℝ) - ((L1858Cq i).toQ : ℝ) ≤ ((L1858Wq i).toQ : ℝ) := by
  intro i
  have h : (L1858Hi i).toQ - (L1858Cq i).toQ ≤ (L1858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1858Ctx : NLCtx L1858Cert :=
  mkCtx L1858Cert L1858Hlo L1858Hhi L1858Hwlo L1858Hwhi

/-- **The packed terminal accepts `L1858`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1858Term : pCheckTerm L1858W L1858Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1858TermPos : ∀ x ∈ L1858Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1858Ctx) L1858W_le L1858W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1858Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1858Shape pshapes_len)
    L1858Shape hpos hfoldPS L1858Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1858Bank {x : Fin 6 → ℝ} (hx : x ∈ L1858Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1858TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1859 -/

def L1859Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1859Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1859Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1859Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1859Cert : NLICert6 := mkRad2Cert L1859Lo L1859Hi L1859Cq L1859Wq

def L1859W : Fin 6 → PInt := rad2W L1859Cert

theorem L1859W_le : ∀ i, (L1859Cert.wq i).toQ ≤ (L1859W i).toQ := rad2W_le _

theorem L1859W_nonneg : ∀ i, 0 ≤ (L1859Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1859Wq i).toQ := by fin_cases i <;> norm_num [L1859Wq, QR.toQ]
  exact h

theorem L1859Shape : L1859Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1859Hlo : ∀ i, ((L1859Lo i).toQ : ℝ) ≤ ((L1859Cq i).toQ : ℝ) := by
  intro i
  have h : (L1859Lo i).toQ ≤ (L1859Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1859Hhi : ∀ i, ((L1859Cq i).toQ : ℝ) ≤ ((L1859Hi i).toQ : ℝ) := by
  intro i
  have h : (L1859Cq i).toQ ≤ (L1859Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1859Hwlo : ∀ i, ((L1859Cq i).toQ : ℝ) - ((L1859Lo i).toQ : ℝ) ≤ ((L1859Wq i).toQ : ℝ) := by
  intro i
  have h : (L1859Cq i).toQ - (L1859Lo i).toQ ≤ (L1859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1859Hwhi : ∀ i, ((L1859Hi i).toQ : ℝ) - ((L1859Cq i).toQ : ℝ) ≤ ((L1859Wq i).toQ : ℝ) := by
  intro i
  have h : (L1859Hi i).toQ - (L1859Cq i).toQ ≤ (L1859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1859Ctx : NLCtx L1859Cert :=
  mkCtx L1859Cert L1859Hlo L1859Hhi L1859Hwlo L1859Hwhi

/-- **The packed terminal accepts `L1859`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1859Term : pCheckTerm L1859W L1859Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1859TermPos : ∀ x ∈ L1859Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1859Ctx) L1859W_le L1859W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1859Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1859Shape pshapes_len)
    L1859Shape hpos hfoldPS L1859Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1859Bank {x : Fin 6 → ℝ} (hx : x ∈ L1859Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1859TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1860 -/

def L1860Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1860Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1860Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1860Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1860Cert : NLICert6 := mkRad2Cert L1860Lo L1860Hi L1860Cq L1860Wq

def L1860W : Fin 6 → PInt := rad2W L1860Cert

theorem L1860W_le : ∀ i, (L1860Cert.wq i).toQ ≤ (L1860W i).toQ := rad2W_le _

theorem L1860W_nonneg : ∀ i, 0 ≤ (L1860Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1860Wq i).toQ := by fin_cases i <;> norm_num [L1860Wq, QR.toQ]
  exact h

theorem L1860Shape : L1860Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1860Hlo : ∀ i, ((L1860Lo i).toQ : ℝ) ≤ ((L1860Cq i).toQ : ℝ) := by
  intro i
  have h : (L1860Lo i).toQ ≤ (L1860Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1860Hhi : ∀ i, ((L1860Cq i).toQ : ℝ) ≤ ((L1860Hi i).toQ : ℝ) := by
  intro i
  have h : (L1860Cq i).toQ ≤ (L1860Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1860Hwlo : ∀ i, ((L1860Cq i).toQ : ℝ) - ((L1860Lo i).toQ : ℝ) ≤ ((L1860Wq i).toQ : ℝ) := by
  intro i
  have h : (L1860Cq i).toQ - (L1860Lo i).toQ ≤ (L1860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1860Hwhi : ∀ i, ((L1860Hi i).toQ : ℝ) - ((L1860Cq i).toQ : ℝ) ≤ ((L1860Wq i).toQ : ℝ) := by
  intro i
  have h : (L1860Hi i).toQ - (L1860Cq i).toQ ≤ (L1860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1860Ctx : NLCtx L1860Cert :=
  mkCtx L1860Cert L1860Hlo L1860Hhi L1860Hwlo L1860Hwhi

/-- **The packed terminal accepts `L1860`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1860Term : pCheckTerm L1860W L1860Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1860TermPos : ∀ x ∈ L1860Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1860Ctx) L1860W_le L1860W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1860Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1860Shape pshapes_len)
    L1860Shape hpos hfoldPS L1860Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1860Bank {x : Fin 6 → ℝ} (hx : x ∈ L1860Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1860TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1861 -/

def L1861Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1861Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1861Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1861Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1861Cert : NLICert6 := mkRad2Cert L1861Lo L1861Hi L1861Cq L1861Wq

def L1861W : Fin 6 → PInt := rad2W L1861Cert

theorem L1861W_le : ∀ i, (L1861Cert.wq i).toQ ≤ (L1861W i).toQ := rad2W_le _

theorem L1861W_nonneg : ∀ i, 0 ≤ (L1861Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1861Wq i).toQ := by fin_cases i <;> norm_num [L1861Wq, QR.toQ]
  exact h

theorem L1861Shape : L1861Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1861Hlo : ∀ i, ((L1861Lo i).toQ : ℝ) ≤ ((L1861Cq i).toQ : ℝ) := by
  intro i
  have h : (L1861Lo i).toQ ≤ (L1861Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1861Hhi : ∀ i, ((L1861Cq i).toQ : ℝ) ≤ ((L1861Hi i).toQ : ℝ) := by
  intro i
  have h : (L1861Cq i).toQ ≤ (L1861Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1861Hwlo : ∀ i, ((L1861Cq i).toQ : ℝ) - ((L1861Lo i).toQ : ℝ) ≤ ((L1861Wq i).toQ : ℝ) := by
  intro i
  have h : (L1861Cq i).toQ - (L1861Lo i).toQ ≤ (L1861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1861Hwhi : ∀ i, ((L1861Hi i).toQ : ℝ) - ((L1861Cq i).toQ : ℝ) ≤ ((L1861Wq i).toQ : ℝ) := by
  intro i
  have h : (L1861Hi i).toQ - (L1861Cq i).toQ ≤ (L1861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1861Ctx : NLCtx L1861Cert :=
  mkCtx L1861Cert L1861Hlo L1861Hhi L1861Hwlo L1861Hwhi

/-- **The packed terminal accepts `L1861`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1861Term : pCheckTerm L1861W L1861Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1861TermPos : ∀ x ∈ L1861Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1861Ctx) L1861W_le L1861W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1861Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1861Shape pshapes_len)
    L1861Shape hpos hfoldPS L1861Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1861Bank {x : Fin 6 → ℝ} (hx : x ∈ L1861Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1861TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1862 -/

def L1862Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1862Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1862Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1862Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1862Cert : NLICert6 := mkRad2Cert L1862Lo L1862Hi L1862Cq L1862Wq

def L1862W : Fin 6 → PInt := rad2W L1862Cert

theorem L1862W_le : ∀ i, (L1862Cert.wq i).toQ ≤ (L1862W i).toQ := rad2W_le _

theorem L1862W_nonneg : ∀ i, 0 ≤ (L1862Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1862Wq i).toQ := by fin_cases i <;> norm_num [L1862Wq, QR.toQ]
  exact h

theorem L1862Shape : L1862Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1862Hlo : ∀ i, ((L1862Lo i).toQ : ℝ) ≤ ((L1862Cq i).toQ : ℝ) := by
  intro i
  have h : (L1862Lo i).toQ ≤ (L1862Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1862Hhi : ∀ i, ((L1862Cq i).toQ : ℝ) ≤ ((L1862Hi i).toQ : ℝ) := by
  intro i
  have h : (L1862Cq i).toQ ≤ (L1862Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1862Hwlo : ∀ i, ((L1862Cq i).toQ : ℝ) - ((L1862Lo i).toQ : ℝ) ≤ ((L1862Wq i).toQ : ℝ) := by
  intro i
  have h : (L1862Cq i).toQ - (L1862Lo i).toQ ≤ (L1862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1862Hwhi : ∀ i, ((L1862Hi i).toQ : ℝ) - ((L1862Cq i).toQ : ℝ) ≤ ((L1862Wq i).toQ : ℝ) := by
  intro i
  have h : (L1862Hi i).toQ - (L1862Cq i).toQ ≤ (L1862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1862Ctx : NLCtx L1862Cert :=
  mkCtx L1862Cert L1862Hlo L1862Hhi L1862Hwlo L1862Hwhi

/-- **The packed terminal accepts `L1862`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1862Term : pCheckTerm L1862W L1862Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1862TermPos : ∀ x ∈ L1862Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1862Ctx) L1862W_le L1862W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1862Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1862Shape pshapes_len)
    L1862Shape hpos hfoldPS L1862Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1862Bank {x : Fin 6 → ℝ} (hx : x ∈ L1862Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1862TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1863 -/

def L1863Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1863Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1863Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1863Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1863Cert : NLICert6 := mkRad2Cert L1863Lo L1863Hi L1863Cq L1863Wq

def L1863W : Fin 6 → PInt := rad2W L1863Cert

theorem L1863W_le : ∀ i, (L1863Cert.wq i).toQ ≤ (L1863W i).toQ := rad2W_le _

theorem L1863W_nonneg : ∀ i, 0 ≤ (L1863Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1863Wq i).toQ := by fin_cases i <;> norm_num [L1863Wq, QR.toQ]
  exact h

theorem L1863Shape : L1863Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1863Hlo : ∀ i, ((L1863Lo i).toQ : ℝ) ≤ ((L1863Cq i).toQ : ℝ) := by
  intro i
  have h : (L1863Lo i).toQ ≤ (L1863Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1863Hhi : ∀ i, ((L1863Cq i).toQ : ℝ) ≤ ((L1863Hi i).toQ : ℝ) := by
  intro i
  have h : (L1863Cq i).toQ ≤ (L1863Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1863Hwlo : ∀ i, ((L1863Cq i).toQ : ℝ) - ((L1863Lo i).toQ : ℝ) ≤ ((L1863Wq i).toQ : ℝ) := by
  intro i
  have h : (L1863Cq i).toQ - (L1863Lo i).toQ ≤ (L1863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1863Hwhi : ∀ i, ((L1863Hi i).toQ : ℝ) - ((L1863Cq i).toQ : ℝ) ≤ ((L1863Wq i).toQ : ℝ) := by
  intro i
  have h : (L1863Hi i).toQ - (L1863Cq i).toQ ≤ (L1863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1863Ctx : NLCtx L1863Cert :=
  mkCtx L1863Cert L1863Hlo L1863Hhi L1863Hwlo L1863Hwhi

/-- **The packed terminal accepts `L1863`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1863Term : pCheckTerm L1863W L1863Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1863TermPos : ∀ x ∈ L1863Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1863Ctx) L1863W_le L1863W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1863Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1863Shape pshapes_len)
    L1863Shape hpos hfoldPS L1863Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1863Bank {x : Fin 6 → ℝ} (hx : x ∈ L1863Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1863TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1864 -/

def L1864Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1864Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1864Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1864Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1864Cert : NLICert6 := mkRad2Cert L1864Lo L1864Hi L1864Cq L1864Wq

def L1864W : Fin 6 → PInt := rad2W L1864Cert

theorem L1864W_le : ∀ i, (L1864Cert.wq i).toQ ≤ (L1864W i).toQ := rad2W_le _

theorem L1864W_nonneg : ∀ i, 0 ≤ (L1864Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1864Wq i).toQ := by fin_cases i <;> norm_num [L1864Wq, QR.toQ]
  exact h

theorem L1864Shape : L1864Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1864Hlo : ∀ i, ((L1864Lo i).toQ : ℝ) ≤ ((L1864Cq i).toQ : ℝ) := by
  intro i
  have h : (L1864Lo i).toQ ≤ (L1864Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1864Hhi : ∀ i, ((L1864Cq i).toQ : ℝ) ≤ ((L1864Hi i).toQ : ℝ) := by
  intro i
  have h : (L1864Cq i).toQ ≤ (L1864Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1864Hwlo : ∀ i, ((L1864Cq i).toQ : ℝ) - ((L1864Lo i).toQ : ℝ) ≤ ((L1864Wq i).toQ : ℝ) := by
  intro i
  have h : (L1864Cq i).toQ - (L1864Lo i).toQ ≤ (L1864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1864Hwhi : ∀ i, ((L1864Hi i).toQ : ℝ) - ((L1864Cq i).toQ : ℝ) ≤ ((L1864Wq i).toQ : ℝ) := by
  intro i
  have h : (L1864Hi i).toQ - (L1864Cq i).toQ ≤ (L1864Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1864Ctx : NLCtx L1864Cert :=
  mkCtx L1864Cert L1864Hlo L1864Hhi L1864Hwlo L1864Hwhi

/-- **The packed terminal accepts `L1864`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1864Term : pCheckTerm L1864W L1864Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1864TermPos : ∀ x ∈ L1864Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1864Ctx) L1864W_le L1864W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1864Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1864Shape pshapes_len)
    L1864Shape hpos hfoldPS L1864Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1864Bank {x : Fin 6 → ℝ} (hx : x ∈ L1864Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1864TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1865 -/

def L1865Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1865Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1865Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1865Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1865Cert : NLICert6 := mkRad2Cert L1865Lo L1865Hi L1865Cq L1865Wq

def L1865W : Fin 6 → PInt := rad2W L1865Cert

theorem L1865W_le : ∀ i, (L1865Cert.wq i).toQ ≤ (L1865W i).toQ := rad2W_le _

theorem L1865W_nonneg : ∀ i, 0 ≤ (L1865Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1865Wq i).toQ := by fin_cases i <;> norm_num [L1865Wq, QR.toQ]
  exact h

theorem L1865Shape : L1865Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1865Hlo : ∀ i, ((L1865Lo i).toQ : ℝ) ≤ ((L1865Cq i).toQ : ℝ) := by
  intro i
  have h : (L1865Lo i).toQ ≤ (L1865Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1865Hhi : ∀ i, ((L1865Cq i).toQ : ℝ) ≤ ((L1865Hi i).toQ : ℝ) := by
  intro i
  have h : (L1865Cq i).toQ ≤ (L1865Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1865Hwlo : ∀ i, ((L1865Cq i).toQ : ℝ) - ((L1865Lo i).toQ : ℝ) ≤ ((L1865Wq i).toQ : ℝ) := by
  intro i
  have h : (L1865Cq i).toQ - (L1865Lo i).toQ ≤ (L1865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1865Hwhi : ∀ i, ((L1865Hi i).toQ : ℝ) - ((L1865Cq i).toQ : ℝ) ≤ ((L1865Wq i).toQ : ℝ) := by
  intro i
  have h : (L1865Hi i).toQ - (L1865Cq i).toQ ≤ (L1865Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1865Ctx : NLCtx L1865Cert :=
  mkCtx L1865Cert L1865Hlo L1865Hhi L1865Hwlo L1865Hwhi

/-- **The packed terminal accepts `L1865`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1865Term : pCheckTerm L1865W L1865Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1865TermPos : ∀ x ∈ L1865Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1865Ctx) L1865W_le L1865W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1865Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1865Shape pshapes_len)
    L1865Shape hpos hfoldPS L1865Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1865Bank {x : Fin 6 → ℝ} (hx : x ∈ L1865Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1865TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1866 -/

def L1866Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1866Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1866Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1866Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1866Cert : NLICert6 := mkRad2Cert L1866Lo L1866Hi L1866Cq L1866Wq

def L1866W : Fin 6 → PInt := rad2W L1866Cert

theorem L1866W_le : ∀ i, (L1866Cert.wq i).toQ ≤ (L1866W i).toQ := rad2W_le _

theorem L1866W_nonneg : ∀ i, 0 ≤ (L1866Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1866Wq i).toQ := by fin_cases i <;> norm_num [L1866Wq, QR.toQ]
  exact h

theorem L1866Shape : L1866Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1866Hlo : ∀ i, ((L1866Lo i).toQ : ℝ) ≤ ((L1866Cq i).toQ : ℝ) := by
  intro i
  have h : (L1866Lo i).toQ ≤ (L1866Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1866Hhi : ∀ i, ((L1866Cq i).toQ : ℝ) ≤ ((L1866Hi i).toQ : ℝ) := by
  intro i
  have h : (L1866Cq i).toQ ≤ (L1866Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1866Hwlo : ∀ i, ((L1866Cq i).toQ : ℝ) - ((L1866Lo i).toQ : ℝ) ≤ ((L1866Wq i).toQ : ℝ) := by
  intro i
  have h : (L1866Cq i).toQ - (L1866Lo i).toQ ≤ (L1866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1866Hwhi : ∀ i, ((L1866Hi i).toQ : ℝ) - ((L1866Cq i).toQ : ℝ) ≤ ((L1866Wq i).toQ : ℝ) := by
  intro i
  have h : (L1866Hi i).toQ - (L1866Cq i).toQ ≤ (L1866Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1866Ctx : NLCtx L1866Cert :=
  mkCtx L1866Cert L1866Hlo L1866Hhi L1866Hwlo L1866Hwhi

/-- **The packed terminal accepts `L1866`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1866Term : pCheckTerm L1866W L1866Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1866TermPos : ∀ x ∈ L1866Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1866Ctx) L1866W_le L1866W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1866Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1866Shape pshapes_len)
    L1866Shape hpos hfoldPS L1866Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1866Bank {x : Fin 6 → ℝ} (hx : x ∈ L1866Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1866TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1867 -/

def L1867Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1867Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1867Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1867Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1867Cert : NLICert6 := mkRad2Cert L1867Lo L1867Hi L1867Cq L1867Wq

def L1867W : Fin 6 → PInt := rad2W L1867Cert

theorem L1867W_le : ∀ i, (L1867Cert.wq i).toQ ≤ (L1867W i).toQ := rad2W_le _

theorem L1867W_nonneg : ∀ i, 0 ≤ (L1867Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1867Wq i).toQ := by fin_cases i <;> norm_num [L1867Wq, QR.toQ]
  exact h

theorem L1867Shape : L1867Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1867Hlo : ∀ i, ((L1867Lo i).toQ : ℝ) ≤ ((L1867Cq i).toQ : ℝ) := by
  intro i
  have h : (L1867Lo i).toQ ≤ (L1867Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1867Hhi : ∀ i, ((L1867Cq i).toQ : ℝ) ≤ ((L1867Hi i).toQ : ℝ) := by
  intro i
  have h : (L1867Cq i).toQ ≤ (L1867Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1867Hwlo : ∀ i, ((L1867Cq i).toQ : ℝ) - ((L1867Lo i).toQ : ℝ) ≤ ((L1867Wq i).toQ : ℝ) := by
  intro i
  have h : (L1867Cq i).toQ - (L1867Lo i).toQ ≤ (L1867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1867Hwhi : ∀ i, ((L1867Hi i).toQ : ℝ) - ((L1867Cq i).toQ : ℝ) ≤ ((L1867Wq i).toQ : ℝ) := by
  intro i
  have h : (L1867Hi i).toQ - (L1867Cq i).toQ ≤ (L1867Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1867Ctx : NLCtx L1867Cert :=
  mkCtx L1867Cert L1867Hlo L1867Hhi L1867Hwlo L1867Hwhi

/-- **The packed terminal accepts `L1867`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1867Term : pCheckTerm L1867W L1867Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1867TermPos : ∀ x ∈ L1867Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1867Ctx) L1867W_le L1867W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1867Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1867Shape pshapes_len)
    L1867Shape hpos hfoldPS L1867Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1867Bank {x : Fin 6 → ℝ} (hx : x ∈ L1867Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1867TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1868 -/

def L1868Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1868Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1868Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1868Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1868Cert : NLICert6 := mkRad2Cert L1868Lo L1868Hi L1868Cq L1868Wq

def L1868W : Fin 6 → PInt := rad2W L1868Cert

theorem L1868W_le : ∀ i, (L1868Cert.wq i).toQ ≤ (L1868W i).toQ := rad2W_le _

theorem L1868W_nonneg : ∀ i, 0 ≤ (L1868Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1868Wq i).toQ := by fin_cases i <;> norm_num [L1868Wq, QR.toQ]
  exact h

theorem L1868Shape : L1868Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1868Hlo : ∀ i, ((L1868Lo i).toQ : ℝ) ≤ ((L1868Cq i).toQ : ℝ) := by
  intro i
  have h : (L1868Lo i).toQ ≤ (L1868Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1868Hhi : ∀ i, ((L1868Cq i).toQ : ℝ) ≤ ((L1868Hi i).toQ : ℝ) := by
  intro i
  have h : (L1868Cq i).toQ ≤ (L1868Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1868Hwlo : ∀ i, ((L1868Cq i).toQ : ℝ) - ((L1868Lo i).toQ : ℝ) ≤ ((L1868Wq i).toQ : ℝ) := by
  intro i
  have h : (L1868Cq i).toQ - (L1868Lo i).toQ ≤ (L1868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1868Hwhi : ∀ i, ((L1868Hi i).toQ : ℝ) - ((L1868Cq i).toQ : ℝ) ≤ ((L1868Wq i).toQ : ℝ) := by
  intro i
  have h : (L1868Hi i).toQ - (L1868Cq i).toQ ≤ (L1868Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1868Ctx : NLCtx L1868Cert :=
  mkCtx L1868Cert L1868Hlo L1868Hhi L1868Hwlo L1868Hwhi

/-- **The packed terminal accepts `L1868`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1868Term : pCheckTerm L1868W L1868Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1868TermPos : ∀ x ∈ L1868Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1868Ctx) L1868W_le L1868W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1868Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1868Shape pshapes_len)
    L1868Shape hpos hfoldPS L1868Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1868Bank {x : Fin 6 → ℝ} (hx : x ∈ L1868Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1868TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1869 -/

def L1869Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1869Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1869Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1869Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1869Cert : NLICert6 := mkRad2Cert L1869Lo L1869Hi L1869Cq L1869Wq

def L1869W : Fin 6 → PInt := rad2W L1869Cert

theorem L1869W_le : ∀ i, (L1869Cert.wq i).toQ ≤ (L1869W i).toQ := rad2W_le _

theorem L1869W_nonneg : ∀ i, 0 ≤ (L1869Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1869Wq i).toQ := by fin_cases i <;> norm_num [L1869Wq, QR.toQ]
  exact h

theorem L1869Shape : L1869Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1869Hlo : ∀ i, ((L1869Lo i).toQ : ℝ) ≤ ((L1869Cq i).toQ : ℝ) := by
  intro i
  have h : (L1869Lo i).toQ ≤ (L1869Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1869Hhi : ∀ i, ((L1869Cq i).toQ : ℝ) ≤ ((L1869Hi i).toQ : ℝ) := by
  intro i
  have h : (L1869Cq i).toQ ≤ (L1869Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1869Hwlo : ∀ i, ((L1869Cq i).toQ : ℝ) - ((L1869Lo i).toQ : ℝ) ≤ ((L1869Wq i).toQ : ℝ) := by
  intro i
  have h : (L1869Cq i).toQ - (L1869Lo i).toQ ≤ (L1869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1869Hwhi : ∀ i, ((L1869Hi i).toQ : ℝ) - ((L1869Cq i).toQ : ℝ) ≤ ((L1869Wq i).toQ : ℝ) := by
  intro i
  have h : (L1869Hi i).toQ - (L1869Cq i).toQ ≤ (L1869Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1869Ctx : NLCtx L1869Cert :=
  mkCtx L1869Cert L1869Hlo L1869Hhi L1869Hwlo L1869Hwhi

/-- **The packed terminal accepts `L1869`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1869Term : pCheckTerm L1869W L1869Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1869TermPos : ∀ x ∈ L1869Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1869Ctx) L1869W_le L1869W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1869Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1869Shape pshapes_len)
    L1869Shape hpos hfoldPS L1869Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1869Bank {x : Fin 6 → ℝ} (hx : x ∈ L1869Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1869TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1870 -/

def L1870Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1870Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1870Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1870Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1870Cert : NLICert6 := mkRad2Cert L1870Lo L1870Hi L1870Cq L1870Wq

def L1870W : Fin 6 → PInt := rad2W L1870Cert

theorem L1870W_le : ∀ i, (L1870Cert.wq i).toQ ≤ (L1870W i).toQ := rad2W_le _

theorem L1870W_nonneg : ∀ i, 0 ≤ (L1870Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1870Wq i).toQ := by fin_cases i <;> norm_num [L1870Wq, QR.toQ]
  exact h

theorem L1870Shape : L1870Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1870Hlo : ∀ i, ((L1870Lo i).toQ : ℝ) ≤ ((L1870Cq i).toQ : ℝ) := by
  intro i
  have h : (L1870Lo i).toQ ≤ (L1870Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1870Hhi : ∀ i, ((L1870Cq i).toQ : ℝ) ≤ ((L1870Hi i).toQ : ℝ) := by
  intro i
  have h : (L1870Cq i).toQ ≤ (L1870Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1870Hwlo : ∀ i, ((L1870Cq i).toQ : ℝ) - ((L1870Lo i).toQ : ℝ) ≤ ((L1870Wq i).toQ : ℝ) := by
  intro i
  have h : (L1870Cq i).toQ - (L1870Lo i).toQ ≤ (L1870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1870Hwhi : ∀ i, ((L1870Hi i).toQ : ℝ) - ((L1870Cq i).toQ : ℝ) ≤ ((L1870Wq i).toQ : ℝ) := by
  intro i
  have h : (L1870Hi i).toQ - (L1870Cq i).toQ ≤ (L1870Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1870Ctx : NLCtx L1870Cert :=
  mkCtx L1870Cert L1870Hlo L1870Hhi L1870Hwlo L1870Hwhi

/-- **The packed terminal accepts `L1870`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1870Term : pCheckTerm L1870W L1870Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1870TermPos : ∀ x ∈ L1870Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1870Ctx) L1870W_le L1870W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1870Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1870Shape pshapes_len)
    L1870Shape hpos hfoldPS L1870Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1870Bank {x : Fin 6 → ℝ} (hx : x ∈ L1870Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1870TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1871 -/

def L1871Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1871Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1871Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1871Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1871Cert : NLICert6 := mkRad2Cert L1871Lo L1871Hi L1871Cq L1871Wq

def L1871W : Fin 6 → PInt := rad2W L1871Cert

theorem L1871W_le : ∀ i, (L1871Cert.wq i).toQ ≤ (L1871W i).toQ := rad2W_le _

theorem L1871W_nonneg : ∀ i, 0 ≤ (L1871Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1871Wq i).toQ := by fin_cases i <;> norm_num [L1871Wq, QR.toQ]
  exact h

theorem L1871Shape : L1871Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1871Hlo : ∀ i, ((L1871Lo i).toQ : ℝ) ≤ ((L1871Cq i).toQ : ℝ) := by
  intro i
  have h : (L1871Lo i).toQ ≤ (L1871Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1871Hhi : ∀ i, ((L1871Cq i).toQ : ℝ) ≤ ((L1871Hi i).toQ : ℝ) := by
  intro i
  have h : (L1871Cq i).toQ ≤ (L1871Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1871Hwlo : ∀ i, ((L1871Cq i).toQ : ℝ) - ((L1871Lo i).toQ : ℝ) ≤ ((L1871Wq i).toQ : ℝ) := by
  intro i
  have h : (L1871Cq i).toQ - (L1871Lo i).toQ ≤ (L1871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1871Hwhi : ∀ i, ((L1871Hi i).toQ : ℝ) - ((L1871Cq i).toQ : ℝ) ≤ ((L1871Wq i).toQ : ℝ) := by
  intro i
  have h : (L1871Hi i).toQ - (L1871Cq i).toQ ≤ (L1871Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1871Ctx : NLCtx L1871Cert :=
  mkCtx L1871Cert L1871Hlo L1871Hhi L1871Hwlo L1871Hwhi

/-- **The packed terminal accepts `L1871`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1871Term : pCheckTerm L1871W L1871Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1871TermPos : ∀ x ∈ L1871Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1871Ctx) L1871W_le L1871W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1871Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1871Shape pshapes_len)
    L1871Shape hpos hfoldPS L1871Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1871Bank {x : Fin 6 → ℝ} (hx : x ∈ L1871Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1871TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
