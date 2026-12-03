/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_083 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1328 -/

def L1328Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1328Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1328Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1328Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1328Cert : NLICert6 := mkRad2Cert L1328Lo L1328Hi L1328Cq L1328Wq

def L1328W : Fin 6 → PInt := rad2W L1328Cert

theorem L1328W_le : ∀ i, (L1328Cert.wq i).toQ ≤ (L1328W i).toQ := rad2W_le _

theorem L1328W_nonneg : ∀ i, 0 ≤ (L1328Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1328Wq i).toQ := by fin_cases i <;> norm_num [L1328Wq, QR.toQ]
  exact h

theorem L1328Shape : L1328Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1328Hlo : ∀ i, ((L1328Lo i).toQ : ℝ) ≤ ((L1328Cq i).toQ : ℝ) := by
  intro i
  have h : (L1328Lo i).toQ ≤ (L1328Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1328Hhi : ∀ i, ((L1328Cq i).toQ : ℝ) ≤ ((L1328Hi i).toQ : ℝ) := by
  intro i
  have h : (L1328Cq i).toQ ≤ (L1328Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1328Hwlo : ∀ i, ((L1328Cq i).toQ : ℝ) - ((L1328Lo i).toQ : ℝ) ≤ ((L1328Wq i).toQ : ℝ) := by
  intro i
  have h : (L1328Cq i).toQ - (L1328Lo i).toQ ≤ (L1328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1328Hwhi : ∀ i, ((L1328Hi i).toQ : ℝ) - ((L1328Cq i).toQ : ℝ) ≤ ((L1328Wq i).toQ : ℝ) := by
  intro i
  have h : (L1328Hi i).toQ - (L1328Cq i).toQ ≤ (L1328Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1328Ctx : NLCtx L1328Cert :=
  mkCtx L1328Cert L1328Hlo L1328Hhi L1328Hwlo L1328Hwhi

/-- **The packed terminal accepts `L1328`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1328Term : pCheckTerm L1328W L1328Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1328TermPos : ∀ x ∈ L1328Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1328Ctx) L1328W_le L1328W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1328Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1328Shape pshapes_len)
    L1328Shape hpos hfoldPS L1328Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1328Bank {x : Fin 6 → ℝ} (hx : x ∈ L1328Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1328TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1329 -/

def L1329Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1329Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1329Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1329Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1329Cert : NLICert6 := mkRad2Cert L1329Lo L1329Hi L1329Cq L1329Wq

def L1329W : Fin 6 → PInt := rad2W L1329Cert

theorem L1329W_le : ∀ i, (L1329Cert.wq i).toQ ≤ (L1329W i).toQ := rad2W_le _

theorem L1329W_nonneg : ∀ i, 0 ≤ (L1329Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1329Wq i).toQ := by fin_cases i <;> norm_num [L1329Wq, QR.toQ]
  exact h

theorem L1329Shape : L1329Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1329Hlo : ∀ i, ((L1329Lo i).toQ : ℝ) ≤ ((L1329Cq i).toQ : ℝ) := by
  intro i
  have h : (L1329Lo i).toQ ≤ (L1329Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1329Hhi : ∀ i, ((L1329Cq i).toQ : ℝ) ≤ ((L1329Hi i).toQ : ℝ) := by
  intro i
  have h : (L1329Cq i).toQ ≤ (L1329Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1329Hwlo : ∀ i, ((L1329Cq i).toQ : ℝ) - ((L1329Lo i).toQ : ℝ) ≤ ((L1329Wq i).toQ : ℝ) := by
  intro i
  have h : (L1329Cq i).toQ - (L1329Lo i).toQ ≤ (L1329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1329Hwhi : ∀ i, ((L1329Hi i).toQ : ℝ) - ((L1329Cq i).toQ : ℝ) ≤ ((L1329Wq i).toQ : ℝ) := by
  intro i
  have h : (L1329Hi i).toQ - (L1329Cq i).toQ ≤ (L1329Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1329Ctx : NLCtx L1329Cert :=
  mkCtx L1329Cert L1329Hlo L1329Hhi L1329Hwlo L1329Hwhi

/-- **The packed terminal accepts `L1329`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1329Term : pCheckTerm L1329W L1329Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1329TermPos : ∀ x ∈ L1329Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1329Ctx) L1329W_le L1329W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1329Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1329Shape pshapes_len)
    L1329Shape hpos hfoldPS L1329Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1329Bank {x : Fin 6 → ℝ} (hx : x ∈ L1329Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1329TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1330 -/

def L1330Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1330Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1330Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1330Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1330Cert : NLICert6 := mkRad2Cert L1330Lo L1330Hi L1330Cq L1330Wq

def L1330W : Fin 6 → PInt := rad2W L1330Cert

theorem L1330W_le : ∀ i, (L1330Cert.wq i).toQ ≤ (L1330W i).toQ := rad2W_le _

theorem L1330W_nonneg : ∀ i, 0 ≤ (L1330Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1330Wq i).toQ := by fin_cases i <;> norm_num [L1330Wq, QR.toQ]
  exact h

theorem L1330Shape : L1330Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1330Hlo : ∀ i, ((L1330Lo i).toQ : ℝ) ≤ ((L1330Cq i).toQ : ℝ) := by
  intro i
  have h : (L1330Lo i).toQ ≤ (L1330Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1330Hhi : ∀ i, ((L1330Cq i).toQ : ℝ) ≤ ((L1330Hi i).toQ : ℝ) := by
  intro i
  have h : (L1330Cq i).toQ ≤ (L1330Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1330Hwlo : ∀ i, ((L1330Cq i).toQ : ℝ) - ((L1330Lo i).toQ : ℝ) ≤ ((L1330Wq i).toQ : ℝ) := by
  intro i
  have h : (L1330Cq i).toQ - (L1330Lo i).toQ ≤ (L1330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1330Hwhi : ∀ i, ((L1330Hi i).toQ : ℝ) - ((L1330Cq i).toQ : ℝ) ≤ ((L1330Wq i).toQ : ℝ) := by
  intro i
  have h : (L1330Hi i).toQ - (L1330Cq i).toQ ≤ (L1330Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1330Ctx : NLCtx L1330Cert :=
  mkCtx L1330Cert L1330Hlo L1330Hhi L1330Hwlo L1330Hwhi

/-- **The packed terminal accepts `L1330`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1330Term : pCheckTerm L1330W L1330Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1330TermPos : ∀ x ∈ L1330Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1330Ctx) L1330W_le L1330W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1330Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1330Shape pshapes_len)
    L1330Shape hpos hfoldPS L1330Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1330Bank {x : Fin 6 → ℝ} (hx : x ∈ L1330Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1330TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1331 -/

def L1331Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1331Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1331Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1331Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1331Cert : NLICert6 := mkRad2Cert L1331Lo L1331Hi L1331Cq L1331Wq

def L1331W : Fin 6 → PInt := rad2W L1331Cert

theorem L1331W_le : ∀ i, (L1331Cert.wq i).toQ ≤ (L1331W i).toQ := rad2W_le _

theorem L1331W_nonneg : ∀ i, 0 ≤ (L1331Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1331Wq i).toQ := by fin_cases i <;> norm_num [L1331Wq, QR.toQ]
  exact h

theorem L1331Shape : L1331Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1331Hlo : ∀ i, ((L1331Lo i).toQ : ℝ) ≤ ((L1331Cq i).toQ : ℝ) := by
  intro i
  have h : (L1331Lo i).toQ ≤ (L1331Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1331Hhi : ∀ i, ((L1331Cq i).toQ : ℝ) ≤ ((L1331Hi i).toQ : ℝ) := by
  intro i
  have h : (L1331Cq i).toQ ≤ (L1331Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1331Hwlo : ∀ i, ((L1331Cq i).toQ : ℝ) - ((L1331Lo i).toQ : ℝ) ≤ ((L1331Wq i).toQ : ℝ) := by
  intro i
  have h : (L1331Cq i).toQ - (L1331Lo i).toQ ≤ (L1331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1331Hwhi : ∀ i, ((L1331Hi i).toQ : ℝ) - ((L1331Cq i).toQ : ℝ) ≤ ((L1331Wq i).toQ : ℝ) := by
  intro i
  have h : (L1331Hi i).toQ - (L1331Cq i).toQ ≤ (L1331Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1331Ctx : NLCtx L1331Cert :=
  mkCtx L1331Cert L1331Hlo L1331Hhi L1331Hwlo L1331Hwhi

/-- **The packed terminal accepts `L1331`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1331Term : pCheckTerm L1331W L1331Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1331TermPos : ∀ x ∈ L1331Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1331Ctx) L1331W_le L1331W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1331Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1331Shape pshapes_len)
    L1331Shape hpos hfoldPS L1331Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1331Bank {x : Fin 6 → ℝ} (hx : x ∈ L1331Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1331TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1332 -/

def L1332Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1332Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1332Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1332Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1332Cert : NLICert6 := mkRad2Cert L1332Lo L1332Hi L1332Cq L1332Wq

def L1332W : Fin 6 → PInt := rad2W L1332Cert

theorem L1332W_le : ∀ i, (L1332Cert.wq i).toQ ≤ (L1332W i).toQ := rad2W_le _

theorem L1332W_nonneg : ∀ i, 0 ≤ (L1332Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1332Wq i).toQ := by fin_cases i <;> norm_num [L1332Wq, QR.toQ]
  exact h

theorem L1332Shape : L1332Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1332Hlo : ∀ i, ((L1332Lo i).toQ : ℝ) ≤ ((L1332Cq i).toQ : ℝ) := by
  intro i
  have h : (L1332Lo i).toQ ≤ (L1332Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1332Hhi : ∀ i, ((L1332Cq i).toQ : ℝ) ≤ ((L1332Hi i).toQ : ℝ) := by
  intro i
  have h : (L1332Cq i).toQ ≤ (L1332Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1332Hwlo : ∀ i, ((L1332Cq i).toQ : ℝ) - ((L1332Lo i).toQ : ℝ) ≤ ((L1332Wq i).toQ : ℝ) := by
  intro i
  have h : (L1332Cq i).toQ - (L1332Lo i).toQ ≤ (L1332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1332Hwhi : ∀ i, ((L1332Hi i).toQ : ℝ) - ((L1332Cq i).toQ : ℝ) ≤ ((L1332Wq i).toQ : ℝ) := by
  intro i
  have h : (L1332Hi i).toQ - (L1332Cq i).toQ ≤ (L1332Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1332Ctx : NLCtx L1332Cert :=
  mkCtx L1332Cert L1332Hlo L1332Hhi L1332Hwlo L1332Hwhi

/-- **The packed terminal accepts `L1332`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1332Term : pCheckTerm L1332W L1332Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1332TermPos : ∀ x ∈ L1332Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1332Ctx) L1332W_le L1332W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1332Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1332Shape pshapes_len)
    L1332Shape hpos hfoldPS L1332Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1332Bank {x : Fin 6 → ℝ} (hx : x ∈ L1332Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1332TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1333 -/

def L1333Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1333Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1333Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1333Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1333Cert : NLICert6 := mkRad2Cert L1333Lo L1333Hi L1333Cq L1333Wq

def L1333W : Fin 6 → PInt := rad2W L1333Cert

theorem L1333W_le : ∀ i, (L1333Cert.wq i).toQ ≤ (L1333W i).toQ := rad2W_le _

theorem L1333W_nonneg : ∀ i, 0 ≤ (L1333Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1333Wq i).toQ := by fin_cases i <;> norm_num [L1333Wq, QR.toQ]
  exact h

theorem L1333Shape : L1333Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1333Hlo : ∀ i, ((L1333Lo i).toQ : ℝ) ≤ ((L1333Cq i).toQ : ℝ) := by
  intro i
  have h : (L1333Lo i).toQ ≤ (L1333Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1333Hhi : ∀ i, ((L1333Cq i).toQ : ℝ) ≤ ((L1333Hi i).toQ : ℝ) := by
  intro i
  have h : (L1333Cq i).toQ ≤ (L1333Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1333Hwlo : ∀ i, ((L1333Cq i).toQ : ℝ) - ((L1333Lo i).toQ : ℝ) ≤ ((L1333Wq i).toQ : ℝ) := by
  intro i
  have h : (L1333Cq i).toQ - (L1333Lo i).toQ ≤ (L1333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1333Hwhi : ∀ i, ((L1333Hi i).toQ : ℝ) - ((L1333Cq i).toQ : ℝ) ≤ ((L1333Wq i).toQ : ℝ) := by
  intro i
  have h : (L1333Hi i).toQ - (L1333Cq i).toQ ≤ (L1333Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1333Ctx : NLCtx L1333Cert :=
  mkCtx L1333Cert L1333Hlo L1333Hhi L1333Hwlo L1333Hwhi

/-- **The packed terminal accepts `L1333`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1333Term : pCheckTerm L1333W L1333Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1333TermPos : ∀ x ∈ L1333Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1333Ctx) L1333W_le L1333W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1333Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1333Shape pshapes_len)
    L1333Shape hpos hfoldPS L1333Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1333Bank {x : Fin 6 → ℝ} (hx : x ∈ L1333Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1333TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1334 -/

def L1334Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1334Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1334Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1334Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1334Cert : NLICert6 := mkRad2Cert L1334Lo L1334Hi L1334Cq L1334Wq

def L1334W : Fin 6 → PInt := rad2W L1334Cert

theorem L1334W_le : ∀ i, (L1334Cert.wq i).toQ ≤ (L1334W i).toQ := rad2W_le _

theorem L1334W_nonneg : ∀ i, 0 ≤ (L1334Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1334Wq i).toQ := by fin_cases i <;> norm_num [L1334Wq, QR.toQ]
  exact h

theorem L1334Shape : L1334Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1334Hlo : ∀ i, ((L1334Lo i).toQ : ℝ) ≤ ((L1334Cq i).toQ : ℝ) := by
  intro i
  have h : (L1334Lo i).toQ ≤ (L1334Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1334Hhi : ∀ i, ((L1334Cq i).toQ : ℝ) ≤ ((L1334Hi i).toQ : ℝ) := by
  intro i
  have h : (L1334Cq i).toQ ≤ (L1334Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1334Hwlo : ∀ i, ((L1334Cq i).toQ : ℝ) - ((L1334Lo i).toQ : ℝ) ≤ ((L1334Wq i).toQ : ℝ) := by
  intro i
  have h : (L1334Cq i).toQ - (L1334Lo i).toQ ≤ (L1334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1334Hwhi : ∀ i, ((L1334Hi i).toQ : ℝ) - ((L1334Cq i).toQ : ℝ) ≤ ((L1334Wq i).toQ : ℝ) := by
  intro i
  have h : (L1334Hi i).toQ - (L1334Cq i).toQ ≤ (L1334Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1334Ctx : NLCtx L1334Cert :=
  mkCtx L1334Cert L1334Hlo L1334Hhi L1334Hwlo L1334Hwhi

/-- **The packed terminal accepts `L1334`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1334Term : pCheckTerm L1334W L1334Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1334TermPos : ∀ x ∈ L1334Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1334Ctx) L1334W_le L1334W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1334Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1334Shape pshapes_len)
    L1334Shape hpos hfoldPS L1334Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1334Bank {x : Fin 6 → ℝ} (hx : x ∈ L1334Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1334TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1335 -/

def L1335Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1335Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1335Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1335Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1335Cert : NLICert6 := mkRad2Cert L1335Lo L1335Hi L1335Cq L1335Wq

def L1335W : Fin 6 → PInt := rad2W L1335Cert

theorem L1335W_le : ∀ i, (L1335Cert.wq i).toQ ≤ (L1335W i).toQ := rad2W_le _

theorem L1335W_nonneg : ∀ i, 0 ≤ (L1335Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1335Wq i).toQ := by fin_cases i <;> norm_num [L1335Wq, QR.toQ]
  exact h

theorem L1335Shape : L1335Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1335Hlo : ∀ i, ((L1335Lo i).toQ : ℝ) ≤ ((L1335Cq i).toQ : ℝ) := by
  intro i
  have h : (L1335Lo i).toQ ≤ (L1335Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1335Hhi : ∀ i, ((L1335Cq i).toQ : ℝ) ≤ ((L1335Hi i).toQ : ℝ) := by
  intro i
  have h : (L1335Cq i).toQ ≤ (L1335Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1335Hwlo : ∀ i, ((L1335Cq i).toQ : ℝ) - ((L1335Lo i).toQ : ℝ) ≤ ((L1335Wq i).toQ : ℝ) := by
  intro i
  have h : (L1335Cq i).toQ - (L1335Lo i).toQ ≤ (L1335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1335Hwhi : ∀ i, ((L1335Hi i).toQ : ℝ) - ((L1335Cq i).toQ : ℝ) ≤ ((L1335Wq i).toQ : ℝ) := by
  intro i
  have h : (L1335Hi i).toQ - (L1335Cq i).toQ ≤ (L1335Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1335Ctx : NLCtx L1335Cert :=
  mkCtx L1335Cert L1335Hlo L1335Hhi L1335Hwlo L1335Hwhi

/-- **The packed terminal accepts `L1335`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1335Term : pCheckTerm L1335W L1335Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1335TermPos : ∀ x ∈ L1335Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1335Ctx) L1335W_le L1335W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1335Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1335Shape pshapes_len)
    L1335Shape hpos hfoldPS L1335Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1335Bank {x : Fin 6 → ℝ} (hx : x ∈ L1335Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1335TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1336 -/

def L1336Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1336Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1336Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1336Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1336Cert : NLICert6 := mkRad2Cert L1336Lo L1336Hi L1336Cq L1336Wq

def L1336W : Fin 6 → PInt := rad2W L1336Cert

theorem L1336W_le : ∀ i, (L1336Cert.wq i).toQ ≤ (L1336W i).toQ := rad2W_le _

theorem L1336W_nonneg : ∀ i, 0 ≤ (L1336Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1336Wq i).toQ := by fin_cases i <;> norm_num [L1336Wq, QR.toQ]
  exact h

theorem L1336Shape : L1336Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1336Hlo : ∀ i, ((L1336Lo i).toQ : ℝ) ≤ ((L1336Cq i).toQ : ℝ) := by
  intro i
  have h : (L1336Lo i).toQ ≤ (L1336Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1336Hhi : ∀ i, ((L1336Cq i).toQ : ℝ) ≤ ((L1336Hi i).toQ : ℝ) := by
  intro i
  have h : (L1336Cq i).toQ ≤ (L1336Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1336Hwlo : ∀ i, ((L1336Cq i).toQ : ℝ) - ((L1336Lo i).toQ : ℝ) ≤ ((L1336Wq i).toQ : ℝ) := by
  intro i
  have h : (L1336Cq i).toQ - (L1336Lo i).toQ ≤ (L1336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1336Hwhi : ∀ i, ((L1336Hi i).toQ : ℝ) - ((L1336Cq i).toQ : ℝ) ≤ ((L1336Wq i).toQ : ℝ) := by
  intro i
  have h : (L1336Hi i).toQ - (L1336Cq i).toQ ≤ (L1336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1336Ctx : NLCtx L1336Cert :=
  mkCtx L1336Cert L1336Hlo L1336Hhi L1336Hwlo L1336Hwhi

/-- **The packed terminal accepts `L1336`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1336Term : pCheckTerm L1336W L1336Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1336TermPos : ∀ x ∈ L1336Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1336Ctx) L1336W_le L1336W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1336Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1336Shape pshapes_len)
    L1336Shape hpos hfoldPS L1336Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1336Bank {x : Fin 6 → ℝ} (hx : x ∈ L1336Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1336TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1337 -/

def L1337Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1337Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1337Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1337Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1337Cert : NLICert6 := mkRad2Cert L1337Lo L1337Hi L1337Cq L1337Wq

def L1337W : Fin 6 → PInt := rad2W L1337Cert

theorem L1337W_le : ∀ i, (L1337Cert.wq i).toQ ≤ (L1337W i).toQ := rad2W_le _

theorem L1337W_nonneg : ∀ i, 0 ≤ (L1337Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1337Wq i).toQ := by fin_cases i <;> norm_num [L1337Wq, QR.toQ]
  exact h

theorem L1337Shape : L1337Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1337Hlo : ∀ i, ((L1337Lo i).toQ : ℝ) ≤ ((L1337Cq i).toQ : ℝ) := by
  intro i
  have h : (L1337Lo i).toQ ≤ (L1337Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1337Hhi : ∀ i, ((L1337Cq i).toQ : ℝ) ≤ ((L1337Hi i).toQ : ℝ) := by
  intro i
  have h : (L1337Cq i).toQ ≤ (L1337Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1337Hwlo : ∀ i, ((L1337Cq i).toQ : ℝ) - ((L1337Lo i).toQ : ℝ) ≤ ((L1337Wq i).toQ : ℝ) := by
  intro i
  have h : (L1337Cq i).toQ - (L1337Lo i).toQ ≤ (L1337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1337Hwhi : ∀ i, ((L1337Hi i).toQ : ℝ) - ((L1337Cq i).toQ : ℝ) ≤ ((L1337Wq i).toQ : ℝ) := by
  intro i
  have h : (L1337Hi i).toQ - (L1337Cq i).toQ ≤ (L1337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1337Ctx : NLCtx L1337Cert :=
  mkCtx L1337Cert L1337Hlo L1337Hhi L1337Hwlo L1337Hwhi

/-- **The packed terminal accepts `L1337`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1337Term : pCheckTerm L1337W L1337Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1337TermPos : ∀ x ∈ L1337Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1337Ctx) L1337W_le L1337W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1337Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1337Shape pshapes_len)
    L1337Shape hpos hfoldPS L1337Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1337Bank {x : Fin 6 → ℝ} (hx : x ∈ L1337Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1337TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1338 -/

def L1338Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1338Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1338Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1338Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1338Cert : NLICert6 := mkRad2Cert L1338Lo L1338Hi L1338Cq L1338Wq

def L1338W : Fin 6 → PInt := rad2W L1338Cert

theorem L1338W_le : ∀ i, (L1338Cert.wq i).toQ ≤ (L1338W i).toQ := rad2W_le _

theorem L1338W_nonneg : ∀ i, 0 ≤ (L1338Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1338Wq i).toQ := by fin_cases i <;> norm_num [L1338Wq, QR.toQ]
  exact h

theorem L1338Shape : L1338Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1338Hlo : ∀ i, ((L1338Lo i).toQ : ℝ) ≤ ((L1338Cq i).toQ : ℝ) := by
  intro i
  have h : (L1338Lo i).toQ ≤ (L1338Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1338Hhi : ∀ i, ((L1338Cq i).toQ : ℝ) ≤ ((L1338Hi i).toQ : ℝ) := by
  intro i
  have h : (L1338Cq i).toQ ≤ (L1338Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1338Hwlo : ∀ i, ((L1338Cq i).toQ : ℝ) - ((L1338Lo i).toQ : ℝ) ≤ ((L1338Wq i).toQ : ℝ) := by
  intro i
  have h : (L1338Cq i).toQ - (L1338Lo i).toQ ≤ (L1338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1338Hwhi : ∀ i, ((L1338Hi i).toQ : ℝ) - ((L1338Cq i).toQ : ℝ) ≤ ((L1338Wq i).toQ : ℝ) := by
  intro i
  have h : (L1338Hi i).toQ - (L1338Cq i).toQ ≤ (L1338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1338Ctx : NLCtx L1338Cert :=
  mkCtx L1338Cert L1338Hlo L1338Hhi L1338Hwlo L1338Hwhi

/-- **The packed terminal accepts `L1338`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1338Term : pCheckTerm L1338W L1338Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1338TermPos : ∀ x ∈ L1338Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1338Ctx) L1338W_le L1338W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1338Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1338Shape pshapes_len)
    L1338Shape hpos hfoldPS L1338Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1338Bank {x : Fin 6 → ℝ} (hx : x ∈ L1338Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1338TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1339 -/

def L1339Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1339Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1339Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1339Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1339Cert : NLICert6 := mkRad2Cert L1339Lo L1339Hi L1339Cq L1339Wq

def L1339W : Fin 6 → PInt := rad2W L1339Cert

theorem L1339W_le : ∀ i, (L1339Cert.wq i).toQ ≤ (L1339W i).toQ := rad2W_le _

theorem L1339W_nonneg : ∀ i, 0 ≤ (L1339Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1339Wq i).toQ := by fin_cases i <;> norm_num [L1339Wq, QR.toQ]
  exact h

theorem L1339Shape : L1339Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1339Hlo : ∀ i, ((L1339Lo i).toQ : ℝ) ≤ ((L1339Cq i).toQ : ℝ) := by
  intro i
  have h : (L1339Lo i).toQ ≤ (L1339Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1339Hhi : ∀ i, ((L1339Cq i).toQ : ℝ) ≤ ((L1339Hi i).toQ : ℝ) := by
  intro i
  have h : (L1339Cq i).toQ ≤ (L1339Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1339Hwlo : ∀ i, ((L1339Cq i).toQ : ℝ) - ((L1339Lo i).toQ : ℝ) ≤ ((L1339Wq i).toQ : ℝ) := by
  intro i
  have h : (L1339Cq i).toQ - (L1339Lo i).toQ ≤ (L1339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1339Hwhi : ∀ i, ((L1339Hi i).toQ : ℝ) - ((L1339Cq i).toQ : ℝ) ≤ ((L1339Wq i).toQ : ℝ) := by
  intro i
  have h : (L1339Hi i).toQ - (L1339Cq i).toQ ≤ (L1339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1339Ctx : NLCtx L1339Cert :=
  mkCtx L1339Cert L1339Hlo L1339Hhi L1339Hwlo L1339Hwhi

/-- **The packed terminal accepts `L1339`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1339Term : pCheckTerm L1339W L1339Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1339TermPos : ∀ x ∈ L1339Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1339Ctx) L1339W_le L1339W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1339Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1339Shape pshapes_len)
    L1339Shape hpos hfoldPS L1339Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1339Bank {x : Fin 6 → ℝ} (hx : x ∈ L1339Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1339TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1340 -/

def L1340Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1340Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1340Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1340Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1340Cert : NLICert6 := mkRad2Cert L1340Lo L1340Hi L1340Cq L1340Wq

def L1340W : Fin 6 → PInt := rad2W L1340Cert

theorem L1340W_le : ∀ i, (L1340Cert.wq i).toQ ≤ (L1340W i).toQ := rad2W_le _

theorem L1340W_nonneg : ∀ i, 0 ≤ (L1340Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1340Wq i).toQ := by fin_cases i <;> norm_num [L1340Wq, QR.toQ]
  exact h

theorem L1340Shape : L1340Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1340Hlo : ∀ i, ((L1340Lo i).toQ : ℝ) ≤ ((L1340Cq i).toQ : ℝ) := by
  intro i
  have h : (L1340Lo i).toQ ≤ (L1340Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1340Hhi : ∀ i, ((L1340Cq i).toQ : ℝ) ≤ ((L1340Hi i).toQ : ℝ) := by
  intro i
  have h : (L1340Cq i).toQ ≤ (L1340Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1340Hwlo : ∀ i, ((L1340Cq i).toQ : ℝ) - ((L1340Lo i).toQ : ℝ) ≤ ((L1340Wq i).toQ : ℝ) := by
  intro i
  have h : (L1340Cq i).toQ - (L1340Lo i).toQ ≤ (L1340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1340Hwhi : ∀ i, ((L1340Hi i).toQ : ℝ) - ((L1340Cq i).toQ : ℝ) ≤ ((L1340Wq i).toQ : ℝ) := by
  intro i
  have h : (L1340Hi i).toQ - (L1340Cq i).toQ ≤ (L1340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1340Ctx : NLCtx L1340Cert :=
  mkCtx L1340Cert L1340Hlo L1340Hhi L1340Hwlo L1340Hwhi

/-- **The packed terminal accepts `L1340`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1340Term : pCheckTerm L1340W L1340Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1340TermPos : ∀ x ∈ L1340Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1340Ctx) L1340W_le L1340W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1340Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1340Shape pshapes_len)
    L1340Shape hpos hfoldPS L1340Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1340Bank {x : Fin 6 → ℝ} (hx : x ∈ L1340Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1340TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1341 -/

def L1341Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1341Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1341Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1341Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1341Cert : NLICert6 := mkRad2Cert L1341Lo L1341Hi L1341Cq L1341Wq

def L1341W : Fin 6 → PInt := rad2W L1341Cert

theorem L1341W_le : ∀ i, (L1341Cert.wq i).toQ ≤ (L1341W i).toQ := rad2W_le _

theorem L1341W_nonneg : ∀ i, 0 ≤ (L1341Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1341Wq i).toQ := by fin_cases i <;> norm_num [L1341Wq, QR.toQ]
  exact h

theorem L1341Shape : L1341Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1341Hlo : ∀ i, ((L1341Lo i).toQ : ℝ) ≤ ((L1341Cq i).toQ : ℝ) := by
  intro i
  have h : (L1341Lo i).toQ ≤ (L1341Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1341Hhi : ∀ i, ((L1341Cq i).toQ : ℝ) ≤ ((L1341Hi i).toQ : ℝ) := by
  intro i
  have h : (L1341Cq i).toQ ≤ (L1341Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1341Hwlo : ∀ i, ((L1341Cq i).toQ : ℝ) - ((L1341Lo i).toQ : ℝ) ≤ ((L1341Wq i).toQ : ℝ) := by
  intro i
  have h : (L1341Cq i).toQ - (L1341Lo i).toQ ≤ (L1341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1341Hwhi : ∀ i, ((L1341Hi i).toQ : ℝ) - ((L1341Cq i).toQ : ℝ) ≤ ((L1341Wq i).toQ : ℝ) := by
  intro i
  have h : (L1341Hi i).toQ - (L1341Cq i).toQ ≤ (L1341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1341Ctx : NLCtx L1341Cert :=
  mkCtx L1341Cert L1341Hlo L1341Hhi L1341Hwlo L1341Hwhi

/-- **The packed terminal accepts `L1341`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1341Term : pCheckTerm L1341W L1341Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1341TermPos : ∀ x ∈ L1341Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1341Ctx) L1341W_le L1341W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1341Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1341Shape pshapes_len)
    L1341Shape hpos hfoldPS L1341Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1341Bank {x : Fin 6 → ℝ} (hx : x ∈ L1341Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1341TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1342 -/

def L1342Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1342Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1342Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1342Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1342Cert : NLICert6 := mkRad2Cert L1342Lo L1342Hi L1342Cq L1342Wq

def L1342W : Fin 6 → PInt := rad2W L1342Cert

theorem L1342W_le : ∀ i, (L1342Cert.wq i).toQ ≤ (L1342W i).toQ := rad2W_le _

theorem L1342W_nonneg : ∀ i, 0 ≤ (L1342Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1342Wq i).toQ := by fin_cases i <;> norm_num [L1342Wq, QR.toQ]
  exact h

theorem L1342Shape : L1342Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1342Hlo : ∀ i, ((L1342Lo i).toQ : ℝ) ≤ ((L1342Cq i).toQ : ℝ) := by
  intro i
  have h : (L1342Lo i).toQ ≤ (L1342Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1342Hhi : ∀ i, ((L1342Cq i).toQ : ℝ) ≤ ((L1342Hi i).toQ : ℝ) := by
  intro i
  have h : (L1342Cq i).toQ ≤ (L1342Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1342Hwlo : ∀ i, ((L1342Cq i).toQ : ℝ) - ((L1342Lo i).toQ : ℝ) ≤ ((L1342Wq i).toQ : ℝ) := by
  intro i
  have h : (L1342Cq i).toQ - (L1342Lo i).toQ ≤ (L1342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1342Hwhi : ∀ i, ((L1342Hi i).toQ : ℝ) - ((L1342Cq i).toQ : ℝ) ≤ ((L1342Wq i).toQ : ℝ) := by
  intro i
  have h : (L1342Hi i).toQ - (L1342Cq i).toQ ≤ (L1342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1342Ctx : NLCtx L1342Cert :=
  mkCtx L1342Cert L1342Hlo L1342Hhi L1342Hwlo L1342Hwhi

/-- **The packed terminal accepts `L1342`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1342Term : pCheckTerm L1342W L1342Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1342TermPos : ∀ x ∈ L1342Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1342Ctx) L1342W_le L1342W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1342Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1342Shape pshapes_len)
    L1342Shape hpos hfoldPS L1342Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1342Bank {x : Fin 6 → ℝ} (hx : x ∈ L1342Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1342TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1343 -/

def L1343Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1343Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1343Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1343Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1343Cert : NLICert6 := mkRad2Cert L1343Lo L1343Hi L1343Cq L1343Wq

def L1343W : Fin 6 → PInt := rad2W L1343Cert

theorem L1343W_le : ∀ i, (L1343Cert.wq i).toQ ≤ (L1343W i).toQ := rad2W_le _

theorem L1343W_nonneg : ∀ i, 0 ≤ (L1343Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1343Wq i).toQ := by fin_cases i <;> norm_num [L1343Wq, QR.toQ]
  exact h

theorem L1343Shape : L1343Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1343Hlo : ∀ i, ((L1343Lo i).toQ : ℝ) ≤ ((L1343Cq i).toQ : ℝ) := by
  intro i
  have h : (L1343Lo i).toQ ≤ (L1343Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1343Hhi : ∀ i, ((L1343Cq i).toQ : ℝ) ≤ ((L1343Hi i).toQ : ℝ) := by
  intro i
  have h : (L1343Cq i).toQ ≤ (L1343Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1343Hwlo : ∀ i, ((L1343Cq i).toQ : ℝ) - ((L1343Lo i).toQ : ℝ) ≤ ((L1343Wq i).toQ : ℝ) := by
  intro i
  have h : (L1343Cq i).toQ - (L1343Lo i).toQ ≤ (L1343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1343Hwhi : ∀ i, ((L1343Hi i).toQ : ℝ) - ((L1343Cq i).toQ : ℝ) ≤ ((L1343Wq i).toQ : ℝ) := by
  intro i
  have h : (L1343Hi i).toQ - (L1343Cq i).toQ ≤ (L1343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1343Ctx : NLCtx L1343Cert :=
  mkCtx L1343Cert L1343Hlo L1343Hhi L1343Hwlo L1343Hwhi

/-- **The packed terminal accepts `L1343`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1343Term : pCheckTerm L1343W L1343Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1343TermPos : ∀ x ∈ L1343Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1343Ctx) L1343W_le L1343W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1343Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1343Shape pshapes_len)
    L1343Shape hpos hfoldPS L1343Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1343Bank {x : Fin 6 → ℝ} (hx : x ∈ L1343Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1343TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
