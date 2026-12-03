/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_087 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1392 -/

def L1392Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1392Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1392Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1392Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1392Cert : NLICert6 := mkRad2Cert L1392Lo L1392Hi L1392Cq L1392Wq

def L1392W : Fin 6 → PInt := rad2W L1392Cert

theorem L1392W_le : ∀ i, (L1392Cert.wq i).toQ ≤ (L1392W i).toQ := rad2W_le _

theorem L1392W_nonneg : ∀ i, 0 ≤ (L1392Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1392Wq i).toQ := by fin_cases i <;> norm_num [L1392Wq, QR.toQ]
  exact h

theorem L1392Shape : L1392Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1392Hlo : ∀ i, ((L1392Lo i).toQ : ℝ) ≤ ((L1392Cq i).toQ : ℝ) := by
  intro i
  have h : (L1392Lo i).toQ ≤ (L1392Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1392Hhi : ∀ i, ((L1392Cq i).toQ : ℝ) ≤ ((L1392Hi i).toQ : ℝ) := by
  intro i
  have h : (L1392Cq i).toQ ≤ (L1392Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1392Hwlo : ∀ i, ((L1392Cq i).toQ : ℝ) - ((L1392Lo i).toQ : ℝ) ≤ ((L1392Wq i).toQ : ℝ) := by
  intro i
  have h : (L1392Cq i).toQ - (L1392Lo i).toQ ≤ (L1392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1392Hwhi : ∀ i, ((L1392Hi i).toQ : ℝ) - ((L1392Cq i).toQ : ℝ) ≤ ((L1392Wq i).toQ : ℝ) := by
  intro i
  have h : (L1392Hi i).toQ - (L1392Cq i).toQ ≤ (L1392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1392Ctx : NLCtx L1392Cert :=
  mkCtx L1392Cert L1392Hlo L1392Hhi L1392Hwlo L1392Hwhi

/-- **The packed terminal accepts `L1392`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1392Term : pCheckTerm L1392W L1392Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1392TermPos : ∀ x ∈ L1392Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1392Ctx) L1392W_le L1392W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1392Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1392Shape pshapes_len)
    L1392Shape hpos hfoldPS L1392Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1392Bank {x : Fin 6 → ℝ} (hx : x ∈ L1392Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1392TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1393 -/

def L1393Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1393Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1393Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1393Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1393Cert : NLICert6 := mkRad2Cert L1393Lo L1393Hi L1393Cq L1393Wq

def L1393W : Fin 6 → PInt := rad2W L1393Cert

theorem L1393W_le : ∀ i, (L1393Cert.wq i).toQ ≤ (L1393W i).toQ := rad2W_le _

theorem L1393W_nonneg : ∀ i, 0 ≤ (L1393Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1393Wq i).toQ := by fin_cases i <;> norm_num [L1393Wq, QR.toQ]
  exact h

theorem L1393Shape : L1393Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1393Hlo : ∀ i, ((L1393Lo i).toQ : ℝ) ≤ ((L1393Cq i).toQ : ℝ) := by
  intro i
  have h : (L1393Lo i).toQ ≤ (L1393Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1393Hhi : ∀ i, ((L1393Cq i).toQ : ℝ) ≤ ((L1393Hi i).toQ : ℝ) := by
  intro i
  have h : (L1393Cq i).toQ ≤ (L1393Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1393Hwlo : ∀ i, ((L1393Cq i).toQ : ℝ) - ((L1393Lo i).toQ : ℝ) ≤ ((L1393Wq i).toQ : ℝ) := by
  intro i
  have h : (L1393Cq i).toQ - (L1393Lo i).toQ ≤ (L1393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1393Hwhi : ∀ i, ((L1393Hi i).toQ : ℝ) - ((L1393Cq i).toQ : ℝ) ≤ ((L1393Wq i).toQ : ℝ) := by
  intro i
  have h : (L1393Hi i).toQ - (L1393Cq i).toQ ≤ (L1393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1393Ctx : NLCtx L1393Cert :=
  mkCtx L1393Cert L1393Hlo L1393Hhi L1393Hwlo L1393Hwhi

/-- **The packed terminal accepts `L1393`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1393Term : pCheckTerm L1393W L1393Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1393TermPos : ∀ x ∈ L1393Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1393Ctx) L1393W_le L1393W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1393Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1393Shape pshapes_len)
    L1393Shape hpos hfoldPS L1393Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1393Bank {x : Fin 6 → ℝ} (hx : x ∈ L1393Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1393TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1394 -/

def L1394Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1394Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1394Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1394Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1394Cert : NLICert6 := mkRad2Cert L1394Lo L1394Hi L1394Cq L1394Wq

def L1394W : Fin 6 → PInt := rad2W L1394Cert

theorem L1394W_le : ∀ i, (L1394Cert.wq i).toQ ≤ (L1394W i).toQ := rad2W_le _

theorem L1394W_nonneg : ∀ i, 0 ≤ (L1394Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1394Wq i).toQ := by fin_cases i <;> norm_num [L1394Wq, QR.toQ]
  exact h

theorem L1394Shape : L1394Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1394Hlo : ∀ i, ((L1394Lo i).toQ : ℝ) ≤ ((L1394Cq i).toQ : ℝ) := by
  intro i
  have h : (L1394Lo i).toQ ≤ (L1394Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1394Hhi : ∀ i, ((L1394Cq i).toQ : ℝ) ≤ ((L1394Hi i).toQ : ℝ) := by
  intro i
  have h : (L1394Cq i).toQ ≤ (L1394Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1394Hwlo : ∀ i, ((L1394Cq i).toQ : ℝ) - ((L1394Lo i).toQ : ℝ) ≤ ((L1394Wq i).toQ : ℝ) := by
  intro i
  have h : (L1394Cq i).toQ - (L1394Lo i).toQ ≤ (L1394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1394Hwhi : ∀ i, ((L1394Hi i).toQ : ℝ) - ((L1394Cq i).toQ : ℝ) ≤ ((L1394Wq i).toQ : ℝ) := by
  intro i
  have h : (L1394Hi i).toQ - (L1394Cq i).toQ ≤ (L1394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1394Ctx : NLCtx L1394Cert :=
  mkCtx L1394Cert L1394Hlo L1394Hhi L1394Hwlo L1394Hwhi

/-- **The packed terminal accepts `L1394`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1394Term : pCheckTerm L1394W L1394Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1394TermPos : ∀ x ∈ L1394Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1394Ctx) L1394W_le L1394W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1394Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1394Shape pshapes_len)
    L1394Shape hpos hfoldPS L1394Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1394Bank {x : Fin 6 → ℝ} (hx : x ∈ L1394Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1394TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1395 -/

def L1395Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1395Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1395Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1395Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1395Cert : NLICert6 := mkRad2Cert L1395Lo L1395Hi L1395Cq L1395Wq

def L1395W : Fin 6 → PInt := rad2W L1395Cert

theorem L1395W_le : ∀ i, (L1395Cert.wq i).toQ ≤ (L1395W i).toQ := rad2W_le _

theorem L1395W_nonneg : ∀ i, 0 ≤ (L1395Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1395Wq i).toQ := by fin_cases i <;> norm_num [L1395Wq, QR.toQ]
  exact h

theorem L1395Shape : L1395Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1395Hlo : ∀ i, ((L1395Lo i).toQ : ℝ) ≤ ((L1395Cq i).toQ : ℝ) := by
  intro i
  have h : (L1395Lo i).toQ ≤ (L1395Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1395Hhi : ∀ i, ((L1395Cq i).toQ : ℝ) ≤ ((L1395Hi i).toQ : ℝ) := by
  intro i
  have h : (L1395Cq i).toQ ≤ (L1395Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1395Hwlo : ∀ i, ((L1395Cq i).toQ : ℝ) - ((L1395Lo i).toQ : ℝ) ≤ ((L1395Wq i).toQ : ℝ) := by
  intro i
  have h : (L1395Cq i).toQ - (L1395Lo i).toQ ≤ (L1395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1395Hwhi : ∀ i, ((L1395Hi i).toQ : ℝ) - ((L1395Cq i).toQ : ℝ) ≤ ((L1395Wq i).toQ : ℝ) := by
  intro i
  have h : (L1395Hi i).toQ - (L1395Cq i).toQ ≤ (L1395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1395Ctx : NLCtx L1395Cert :=
  mkCtx L1395Cert L1395Hlo L1395Hhi L1395Hwlo L1395Hwhi

/-- **The packed terminal accepts `L1395`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1395Term : pCheckTerm L1395W L1395Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1395TermPos : ∀ x ∈ L1395Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1395Ctx) L1395W_le L1395W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1395Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1395Shape pshapes_len)
    L1395Shape hpos hfoldPS L1395Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1395Bank {x : Fin 6 → ℝ} (hx : x ∈ L1395Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1395TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1396 -/

def L1396Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1396Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1396Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1396Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1396Cert : NLICert6 := mkRad2Cert L1396Lo L1396Hi L1396Cq L1396Wq

def L1396W : Fin 6 → PInt := rad2W L1396Cert

theorem L1396W_le : ∀ i, (L1396Cert.wq i).toQ ≤ (L1396W i).toQ := rad2W_le _

theorem L1396W_nonneg : ∀ i, 0 ≤ (L1396Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1396Wq i).toQ := by fin_cases i <;> norm_num [L1396Wq, QR.toQ]
  exact h

theorem L1396Shape : L1396Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1396Hlo : ∀ i, ((L1396Lo i).toQ : ℝ) ≤ ((L1396Cq i).toQ : ℝ) := by
  intro i
  have h : (L1396Lo i).toQ ≤ (L1396Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1396Hhi : ∀ i, ((L1396Cq i).toQ : ℝ) ≤ ((L1396Hi i).toQ : ℝ) := by
  intro i
  have h : (L1396Cq i).toQ ≤ (L1396Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1396Hwlo : ∀ i, ((L1396Cq i).toQ : ℝ) - ((L1396Lo i).toQ : ℝ) ≤ ((L1396Wq i).toQ : ℝ) := by
  intro i
  have h : (L1396Cq i).toQ - (L1396Lo i).toQ ≤ (L1396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1396Hwhi : ∀ i, ((L1396Hi i).toQ : ℝ) - ((L1396Cq i).toQ : ℝ) ≤ ((L1396Wq i).toQ : ℝ) := by
  intro i
  have h : (L1396Hi i).toQ - (L1396Cq i).toQ ≤ (L1396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1396Ctx : NLCtx L1396Cert :=
  mkCtx L1396Cert L1396Hlo L1396Hhi L1396Hwlo L1396Hwhi

/-- **The packed terminal accepts `L1396`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1396Term : pCheckTerm L1396W L1396Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1396TermPos : ∀ x ∈ L1396Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1396Ctx) L1396W_le L1396W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1396Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1396Shape pshapes_len)
    L1396Shape hpos hfoldPS L1396Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1396Bank {x : Fin 6 → ℝ} (hx : x ∈ L1396Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1396TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1397 -/

def L1397Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1397Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1397Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1397Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1397Cert : NLICert6 := mkRad2Cert L1397Lo L1397Hi L1397Cq L1397Wq

def L1397W : Fin 6 → PInt := rad2W L1397Cert

theorem L1397W_le : ∀ i, (L1397Cert.wq i).toQ ≤ (L1397W i).toQ := rad2W_le _

theorem L1397W_nonneg : ∀ i, 0 ≤ (L1397Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1397Wq i).toQ := by fin_cases i <;> norm_num [L1397Wq, QR.toQ]
  exact h

theorem L1397Shape : L1397Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1397Hlo : ∀ i, ((L1397Lo i).toQ : ℝ) ≤ ((L1397Cq i).toQ : ℝ) := by
  intro i
  have h : (L1397Lo i).toQ ≤ (L1397Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1397Hhi : ∀ i, ((L1397Cq i).toQ : ℝ) ≤ ((L1397Hi i).toQ : ℝ) := by
  intro i
  have h : (L1397Cq i).toQ ≤ (L1397Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1397Hwlo : ∀ i, ((L1397Cq i).toQ : ℝ) - ((L1397Lo i).toQ : ℝ) ≤ ((L1397Wq i).toQ : ℝ) := by
  intro i
  have h : (L1397Cq i).toQ - (L1397Lo i).toQ ≤ (L1397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1397Hwhi : ∀ i, ((L1397Hi i).toQ : ℝ) - ((L1397Cq i).toQ : ℝ) ≤ ((L1397Wq i).toQ : ℝ) := by
  intro i
  have h : (L1397Hi i).toQ - (L1397Cq i).toQ ≤ (L1397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1397Ctx : NLCtx L1397Cert :=
  mkCtx L1397Cert L1397Hlo L1397Hhi L1397Hwlo L1397Hwhi

/-- **The packed terminal accepts `L1397`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1397Term : pCheckTerm L1397W L1397Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1397TermPos : ∀ x ∈ L1397Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1397Ctx) L1397W_le L1397W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1397Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1397Shape pshapes_len)
    L1397Shape hpos hfoldPS L1397Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1397Bank {x : Fin 6 → ℝ} (hx : x ∈ L1397Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1397TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1398 -/

def L1398Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1398Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1398Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1398Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1398Cert : NLICert6 := mkRad2Cert L1398Lo L1398Hi L1398Cq L1398Wq

def L1398W : Fin 6 → PInt := rad2W L1398Cert

theorem L1398W_le : ∀ i, (L1398Cert.wq i).toQ ≤ (L1398W i).toQ := rad2W_le _

theorem L1398W_nonneg : ∀ i, 0 ≤ (L1398Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1398Wq i).toQ := by fin_cases i <;> norm_num [L1398Wq, QR.toQ]
  exact h

theorem L1398Shape : L1398Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1398Hlo : ∀ i, ((L1398Lo i).toQ : ℝ) ≤ ((L1398Cq i).toQ : ℝ) := by
  intro i
  have h : (L1398Lo i).toQ ≤ (L1398Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1398Hhi : ∀ i, ((L1398Cq i).toQ : ℝ) ≤ ((L1398Hi i).toQ : ℝ) := by
  intro i
  have h : (L1398Cq i).toQ ≤ (L1398Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1398Hwlo : ∀ i, ((L1398Cq i).toQ : ℝ) - ((L1398Lo i).toQ : ℝ) ≤ ((L1398Wq i).toQ : ℝ) := by
  intro i
  have h : (L1398Cq i).toQ - (L1398Lo i).toQ ≤ (L1398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1398Hwhi : ∀ i, ((L1398Hi i).toQ : ℝ) - ((L1398Cq i).toQ : ℝ) ≤ ((L1398Wq i).toQ : ℝ) := by
  intro i
  have h : (L1398Hi i).toQ - (L1398Cq i).toQ ≤ (L1398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1398Ctx : NLCtx L1398Cert :=
  mkCtx L1398Cert L1398Hlo L1398Hhi L1398Hwlo L1398Hwhi

/-- **The packed terminal accepts `L1398`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1398Term : pCheckTerm L1398W L1398Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1398TermPos : ∀ x ∈ L1398Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1398Ctx) L1398W_le L1398W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1398Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1398Shape pshapes_len)
    L1398Shape hpos hfoldPS L1398Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1398Bank {x : Fin 6 → ℝ} (hx : x ∈ L1398Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1398TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1399 -/

def L1399Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1399Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1399Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1399Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1399Cert : NLICert6 := mkRad2Cert L1399Lo L1399Hi L1399Cq L1399Wq

def L1399W : Fin 6 → PInt := rad2W L1399Cert

theorem L1399W_le : ∀ i, (L1399Cert.wq i).toQ ≤ (L1399W i).toQ := rad2W_le _

theorem L1399W_nonneg : ∀ i, 0 ≤ (L1399Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1399Wq i).toQ := by fin_cases i <;> norm_num [L1399Wq, QR.toQ]
  exact h

theorem L1399Shape : L1399Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1399Hlo : ∀ i, ((L1399Lo i).toQ : ℝ) ≤ ((L1399Cq i).toQ : ℝ) := by
  intro i
  have h : (L1399Lo i).toQ ≤ (L1399Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1399Hhi : ∀ i, ((L1399Cq i).toQ : ℝ) ≤ ((L1399Hi i).toQ : ℝ) := by
  intro i
  have h : (L1399Cq i).toQ ≤ (L1399Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1399Hwlo : ∀ i, ((L1399Cq i).toQ : ℝ) - ((L1399Lo i).toQ : ℝ) ≤ ((L1399Wq i).toQ : ℝ) := by
  intro i
  have h : (L1399Cq i).toQ - (L1399Lo i).toQ ≤ (L1399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1399Hwhi : ∀ i, ((L1399Hi i).toQ : ℝ) - ((L1399Cq i).toQ : ℝ) ≤ ((L1399Wq i).toQ : ℝ) := by
  intro i
  have h : (L1399Hi i).toQ - (L1399Cq i).toQ ≤ (L1399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1399Ctx : NLCtx L1399Cert :=
  mkCtx L1399Cert L1399Hlo L1399Hhi L1399Hwlo L1399Hwhi

/-- **The packed terminal accepts `L1399`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1399Term : pCheckTerm L1399W L1399Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1399TermPos : ∀ x ∈ L1399Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1399Ctx) L1399W_le L1399W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1399Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1399Shape pshapes_len)
    L1399Shape hpos hfoldPS L1399Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1399Bank {x : Fin 6 → ℝ} (hx : x ∈ L1399Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1399TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1400 -/

def L1400Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1400Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1400Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1400Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1400Cert : NLICert6 := mkRad2Cert L1400Lo L1400Hi L1400Cq L1400Wq

def L1400W : Fin 6 → PInt := rad2W L1400Cert

theorem L1400W_le : ∀ i, (L1400Cert.wq i).toQ ≤ (L1400W i).toQ := rad2W_le _

theorem L1400W_nonneg : ∀ i, 0 ≤ (L1400Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1400Wq i).toQ := by fin_cases i <;> norm_num [L1400Wq, QR.toQ]
  exact h

theorem L1400Shape : L1400Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1400Hlo : ∀ i, ((L1400Lo i).toQ : ℝ) ≤ ((L1400Cq i).toQ : ℝ) := by
  intro i
  have h : (L1400Lo i).toQ ≤ (L1400Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1400Hhi : ∀ i, ((L1400Cq i).toQ : ℝ) ≤ ((L1400Hi i).toQ : ℝ) := by
  intro i
  have h : (L1400Cq i).toQ ≤ (L1400Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1400Hwlo : ∀ i, ((L1400Cq i).toQ : ℝ) - ((L1400Lo i).toQ : ℝ) ≤ ((L1400Wq i).toQ : ℝ) := by
  intro i
  have h : (L1400Cq i).toQ - (L1400Lo i).toQ ≤ (L1400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1400Hwhi : ∀ i, ((L1400Hi i).toQ : ℝ) - ((L1400Cq i).toQ : ℝ) ≤ ((L1400Wq i).toQ : ℝ) := by
  intro i
  have h : (L1400Hi i).toQ - (L1400Cq i).toQ ≤ (L1400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1400Ctx : NLCtx L1400Cert :=
  mkCtx L1400Cert L1400Hlo L1400Hhi L1400Hwlo L1400Hwhi

/-- **The packed terminal accepts `L1400`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1400Term : pCheckTerm L1400W L1400Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1400TermPos : ∀ x ∈ L1400Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1400Ctx) L1400W_le L1400W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1400Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1400Shape pshapes_len)
    L1400Shape hpos hfoldPS L1400Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1400Bank {x : Fin 6 → ℝ} (hx : x ∈ L1400Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1400TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1401 -/

def L1401Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1401Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1401Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1401Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1401Cert : NLICert6 := mkRad2Cert L1401Lo L1401Hi L1401Cq L1401Wq

def L1401W : Fin 6 → PInt := rad2W L1401Cert

theorem L1401W_le : ∀ i, (L1401Cert.wq i).toQ ≤ (L1401W i).toQ := rad2W_le _

theorem L1401W_nonneg : ∀ i, 0 ≤ (L1401Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1401Wq i).toQ := by fin_cases i <;> norm_num [L1401Wq, QR.toQ]
  exact h

theorem L1401Shape : L1401Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1401Hlo : ∀ i, ((L1401Lo i).toQ : ℝ) ≤ ((L1401Cq i).toQ : ℝ) := by
  intro i
  have h : (L1401Lo i).toQ ≤ (L1401Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1401Hhi : ∀ i, ((L1401Cq i).toQ : ℝ) ≤ ((L1401Hi i).toQ : ℝ) := by
  intro i
  have h : (L1401Cq i).toQ ≤ (L1401Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1401Hwlo : ∀ i, ((L1401Cq i).toQ : ℝ) - ((L1401Lo i).toQ : ℝ) ≤ ((L1401Wq i).toQ : ℝ) := by
  intro i
  have h : (L1401Cq i).toQ - (L1401Lo i).toQ ≤ (L1401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1401Hwhi : ∀ i, ((L1401Hi i).toQ : ℝ) - ((L1401Cq i).toQ : ℝ) ≤ ((L1401Wq i).toQ : ℝ) := by
  intro i
  have h : (L1401Hi i).toQ - (L1401Cq i).toQ ≤ (L1401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1401Ctx : NLCtx L1401Cert :=
  mkCtx L1401Cert L1401Hlo L1401Hhi L1401Hwlo L1401Hwhi

/-- **The packed terminal accepts `L1401`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1401Term : pCheckTerm L1401W L1401Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1401TermPos : ∀ x ∈ L1401Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1401Ctx) L1401W_le L1401W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1401Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1401Shape pshapes_len)
    L1401Shape hpos hfoldPS L1401Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1401Bank {x : Fin 6 → ℝ} (hx : x ∈ L1401Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1401TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1402 -/

def L1402Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1402Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1402Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1402Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1402Cert : NLICert6 := mkRad2Cert L1402Lo L1402Hi L1402Cq L1402Wq

def L1402W : Fin 6 → PInt := rad2W L1402Cert

theorem L1402W_le : ∀ i, (L1402Cert.wq i).toQ ≤ (L1402W i).toQ := rad2W_le _

theorem L1402W_nonneg : ∀ i, 0 ≤ (L1402Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1402Wq i).toQ := by fin_cases i <;> norm_num [L1402Wq, QR.toQ]
  exact h

theorem L1402Shape : L1402Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1402Hlo : ∀ i, ((L1402Lo i).toQ : ℝ) ≤ ((L1402Cq i).toQ : ℝ) := by
  intro i
  have h : (L1402Lo i).toQ ≤ (L1402Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1402Hhi : ∀ i, ((L1402Cq i).toQ : ℝ) ≤ ((L1402Hi i).toQ : ℝ) := by
  intro i
  have h : (L1402Cq i).toQ ≤ (L1402Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1402Hwlo : ∀ i, ((L1402Cq i).toQ : ℝ) - ((L1402Lo i).toQ : ℝ) ≤ ((L1402Wq i).toQ : ℝ) := by
  intro i
  have h : (L1402Cq i).toQ - (L1402Lo i).toQ ≤ (L1402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1402Hwhi : ∀ i, ((L1402Hi i).toQ : ℝ) - ((L1402Cq i).toQ : ℝ) ≤ ((L1402Wq i).toQ : ℝ) := by
  intro i
  have h : (L1402Hi i).toQ - (L1402Cq i).toQ ≤ (L1402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1402Ctx : NLCtx L1402Cert :=
  mkCtx L1402Cert L1402Hlo L1402Hhi L1402Hwlo L1402Hwhi

/-- **The packed terminal accepts `L1402`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1402Term : pCheckTerm L1402W L1402Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1402TermPos : ∀ x ∈ L1402Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1402Ctx) L1402W_le L1402W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1402Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1402Shape pshapes_len)
    L1402Shape hpos hfoldPS L1402Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1402Bank {x : Fin 6 → ℝ} (hx : x ∈ L1402Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1402TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1403 -/

def L1403Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1403Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1403Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1403Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1403Cert : NLICert6 := mkRad2Cert L1403Lo L1403Hi L1403Cq L1403Wq

def L1403W : Fin 6 → PInt := rad2W L1403Cert

theorem L1403W_le : ∀ i, (L1403Cert.wq i).toQ ≤ (L1403W i).toQ := rad2W_le _

theorem L1403W_nonneg : ∀ i, 0 ≤ (L1403Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1403Wq i).toQ := by fin_cases i <;> norm_num [L1403Wq, QR.toQ]
  exact h

theorem L1403Shape : L1403Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1403Hlo : ∀ i, ((L1403Lo i).toQ : ℝ) ≤ ((L1403Cq i).toQ : ℝ) := by
  intro i
  have h : (L1403Lo i).toQ ≤ (L1403Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1403Hhi : ∀ i, ((L1403Cq i).toQ : ℝ) ≤ ((L1403Hi i).toQ : ℝ) := by
  intro i
  have h : (L1403Cq i).toQ ≤ (L1403Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1403Hwlo : ∀ i, ((L1403Cq i).toQ : ℝ) - ((L1403Lo i).toQ : ℝ) ≤ ((L1403Wq i).toQ : ℝ) := by
  intro i
  have h : (L1403Cq i).toQ - (L1403Lo i).toQ ≤ (L1403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1403Hwhi : ∀ i, ((L1403Hi i).toQ : ℝ) - ((L1403Cq i).toQ : ℝ) ≤ ((L1403Wq i).toQ : ℝ) := by
  intro i
  have h : (L1403Hi i).toQ - (L1403Cq i).toQ ≤ (L1403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1403Ctx : NLCtx L1403Cert :=
  mkCtx L1403Cert L1403Hlo L1403Hhi L1403Hwlo L1403Hwhi

/-- **The packed terminal accepts `L1403`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1403Term : pCheckTerm L1403W L1403Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1403TermPos : ∀ x ∈ L1403Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1403Ctx) L1403W_le L1403W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1403Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1403Shape pshapes_len)
    L1403Shape hpos hfoldPS L1403Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1403Bank {x : Fin 6 → ℝ} (hx : x ∈ L1403Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1403TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1404 -/

def L1404Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1404Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1404Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1404Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1404Cert : NLICert6 := mkRad2Cert L1404Lo L1404Hi L1404Cq L1404Wq

def L1404W : Fin 6 → PInt := rad2W L1404Cert

theorem L1404W_le : ∀ i, (L1404Cert.wq i).toQ ≤ (L1404W i).toQ := rad2W_le _

theorem L1404W_nonneg : ∀ i, 0 ≤ (L1404Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1404Wq i).toQ := by fin_cases i <;> norm_num [L1404Wq, QR.toQ]
  exact h

theorem L1404Shape : L1404Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1404Hlo : ∀ i, ((L1404Lo i).toQ : ℝ) ≤ ((L1404Cq i).toQ : ℝ) := by
  intro i
  have h : (L1404Lo i).toQ ≤ (L1404Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1404Hhi : ∀ i, ((L1404Cq i).toQ : ℝ) ≤ ((L1404Hi i).toQ : ℝ) := by
  intro i
  have h : (L1404Cq i).toQ ≤ (L1404Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1404Hwlo : ∀ i, ((L1404Cq i).toQ : ℝ) - ((L1404Lo i).toQ : ℝ) ≤ ((L1404Wq i).toQ : ℝ) := by
  intro i
  have h : (L1404Cq i).toQ - (L1404Lo i).toQ ≤ (L1404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1404Hwhi : ∀ i, ((L1404Hi i).toQ : ℝ) - ((L1404Cq i).toQ : ℝ) ≤ ((L1404Wq i).toQ : ℝ) := by
  intro i
  have h : (L1404Hi i).toQ - (L1404Cq i).toQ ≤ (L1404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1404Ctx : NLCtx L1404Cert :=
  mkCtx L1404Cert L1404Hlo L1404Hhi L1404Hwlo L1404Hwhi

/-- **The packed terminal accepts `L1404`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1404Term : pCheckTerm L1404W L1404Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1404TermPos : ∀ x ∈ L1404Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1404Ctx) L1404W_le L1404W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1404Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1404Shape pshapes_len)
    L1404Shape hpos hfoldPS L1404Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1404Bank {x : Fin 6 → ℝ} (hx : x ∈ L1404Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1404TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1405 -/

def L1405Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1405Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1405Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1405Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1405Cert : NLICert6 := mkRad2Cert L1405Lo L1405Hi L1405Cq L1405Wq

def L1405W : Fin 6 → PInt := rad2W L1405Cert

theorem L1405W_le : ∀ i, (L1405Cert.wq i).toQ ≤ (L1405W i).toQ := rad2W_le _

theorem L1405W_nonneg : ∀ i, 0 ≤ (L1405Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1405Wq i).toQ := by fin_cases i <;> norm_num [L1405Wq, QR.toQ]
  exact h

theorem L1405Shape : L1405Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1405Hlo : ∀ i, ((L1405Lo i).toQ : ℝ) ≤ ((L1405Cq i).toQ : ℝ) := by
  intro i
  have h : (L1405Lo i).toQ ≤ (L1405Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1405Hhi : ∀ i, ((L1405Cq i).toQ : ℝ) ≤ ((L1405Hi i).toQ : ℝ) := by
  intro i
  have h : (L1405Cq i).toQ ≤ (L1405Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1405Hwlo : ∀ i, ((L1405Cq i).toQ : ℝ) - ((L1405Lo i).toQ : ℝ) ≤ ((L1405Wq i).toQ : ℝ) := by
  intro i
  have h : (L1405Cq i).toQ - (L1405Lo i).toQ ≤ (L1405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1405Hwhi : ∀ i, ((L1405Hi i).toQ : ℝ) - ((L1405Cq i).toQ : ℝ) ≤ ((L1405Wq i).toQ : ℝ) := by
  intro i
  have h : (L1405Hi i).toQ - (L1405Cq i).toQ ≤ (L1405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1405Ctx : NLCtx L1405Cert :=
  mkCtx L1405Cert L1405Hlo L1405Hhi L1405Hwlo L1405Hwhi

/-- **The packed terminal accepts `L1405`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1405Term : pCheckTerm L1405W L1405Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1405TermPos : ∀ x ∈ L1405Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1405Ctx) L1405W_le L1405W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1405Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1405Shape pshapes_len)
    L1405Shape hpos hfoldPS L1405Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1405Bank {x : Fin 6 → ℝ} (hx : x ∈ L1405Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1405TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1406 -/

def L1406Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1406Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1406Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L1406Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L1406Cert : NLICert6 := mkRad2Cert L1406Lo L1406Hi L1406Cq L1406Wq

def L1406W : Fin 6 → PInt := rad2W L1406Cert

theorem L1406W_le : ∀ i, (L1406Cert.wq i).toQ ≤ (L1406W i).toQ := rad2W_le _

theorem L1406W_nonneg : ∀ i, 0 ≤ (L1406Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1406Wq i).toQ := by fin_cases i <;> norm_num [L1406Wq, QR.toQ]
  exact h

theorem L1406Shape : L1406Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1406Hlo : ∀ i, ((L1406Lo i).toQ : ℝ) ≤ ((L1406Cq i).toQ : ℝ) := by
  intro i
  have h : (L1406Lo i).toQ ≤ (L1406Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1406Hhi : ∀ i, ((L1406Cq i).toQ : ℝ) ≤ ((L1406Hi i).toQ : ℝ) := by
  intro i
  have h : (L1406Cq i).toQ ≤ (L1406Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1406Hwlo : ∀ i, ((L1406Cq i).toQ : ℝ) - ((L1406Lo i).toQ : ℝ) ≤ ((L1406Wq i).toQ : ℝ) := by
  intro i
  have h : (L1406Cq i).toQ - (L1406Lo i).toQ ≤ (L1406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1406Hwhi : ∀ i, ((L1406Hi i).toQ : ℝ) - ((L1406Cq i).toQ : ℝ) ≤ ((L1406Wq i).toQ : ℝ) := by
  intro i
  have h : (L1406Hi i).toQ - (L1406Cq i).toQ ≤ (L1406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1406Ctx : NLCtx L1406Cert :=
  mkCtx L1406Cert L1406Hlo L1406Hhi L1406Hwlo L1406Hwhi

/-- **The packed terminal accepts `L1406`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1406Term : pCheckTerm L1406W L1406Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1406TermPos : ∀ x ∈ L1406Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1406Ctx) L1406W_le L1406W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1406Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1406Shape pshapes_len)
    L1406Shape hpos hfoldPS L1406Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1406Bank {x : Fin 6 → ℝ} (hx : x ∈ L1406Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1406TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1407 -/

def L1407Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L1407Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1407Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L1407Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L1407Cert : NLICert6 := mkRad2Cert L1407Lo L1407Hi L1407Cq L1407Wq

def L1407W : Fin 6 → PInt := rad2W L1407Cert

theorem L1407W_le : ∀ i, (L1407Cert.wq i).toQ ≤ (L1407W i).toQ := rad2W_le _

theorem L1407W_nonneg : ∀ i, 0 ≤ (L1407Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1407Wq i).toQ := by fin_cases i <;> norm_num [L1407Wq, QR.toQ]
  exact h

theorem L1407Shape : L1407Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1407Hlo : ∀ i, ((L1407Lo i).toQ : ℝ) ≤ ((L1407Cq i).toQ : ℝ) := by
  intro i
  have h : (L1407Lo i).toQ ≤ (L1407Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1407Hhi : ∀ i, ((L1407Cq i).toQ : ℝ) ≤ ((L1407Hi i).toQ : ℝ) := by
  intro i
  have h : (L1407Cq i).toQ ≤ (L1407Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1407Hwlo : ∀ i, ((L1407Cq i).toQ : ℝ) - ((L1407Lo i).toQ : ℝ) ≤ ((L1407Wq i).toQ : ℝ) := by
  intro i
  have h : (L1407Cq i).toQ - (L1407Lo i).toQ ≤ (L1407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1407Hwhi : ∀ i, ((L1407Hi i).toQ : ℝ) - ((L1407Cq i).toQ : ℝ) ≤ ((L1407Wq i).toQ : ℝ) := by
  intro i
  have h : (L1407Hi i).toQ - (L1407Cq i).toQ ≤ (L1407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1407Ctx : NLCtx L1407Cert :=
  mkCtx L1407Cert L1407Hlo L1407Hhi L1407Hwlo L1407Hwhi

/-- **The packed terminal accepts `L1407`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1407Term : pCheckTerm L1407W L1407Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1407TermPos : ∀ x ∈ L1407Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1407Ctx) L1407W_le L1407W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1407Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1407Shape pshapes_len)
    L1407Shape hpos hfoldPS L1407Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1407Bank {x : Fin 6 → ℝ} (hx : x ∈ L1407Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1407TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
