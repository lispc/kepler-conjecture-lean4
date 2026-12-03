/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_212 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3392 -/

def L3392Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3392Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3392Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3392Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3392Cert : NLICert6 := mkRad2Cert L3392Lo L3392Hi L3392Cq L3392Wq

def L3392W : Fin 6 → PInt := rad2W L3392Cert

theorem L3392W_le : ∀ i, (L3392Cert.wq i).toQ ≤ (L3392W i).toQ := rad2W_le _

theorem L3392W_nonneg : ∀ i, 0 ≤ (L3392Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3392Wq i).toQ := by fin_cases i <;> norm_num [L3392Wq, QR.toQ]
  exact h

theorem L3392Shape : L3392Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3392Hlo : ∀ i, ((L3392Lo i).toQ : ℝ) ≤ ((L3392Cq i).toQ : ℝ) := by
  intro i
  have h : (L3392Lo i).toQ ≤ (L3392Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3392Hhi : ∀ i, ((L3392Cq i).toQ : ℝ) ≤ ((L3392Hi i).toQ : ℝ) := by
  intro i
  have h : (L3392Cq i).toQ ≤ (L3392Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3392Hwlo : ∀ i, ((L3392Cq i).toQ : ℝ) - ((L3392Lo i).toQ : ℝ) ≤ ((L3392Wq i).toQ : ℝ) := by
  intro i
  have h : (L3392Cq i).toQ - (L3392Lo i).toQ ≤ (L3392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3392Hwhi : ∀ i, ((L3392Hi i).toQ : ℝ) - ((L3392Cq i).toQ : ℝ) ≤ ((L3392Wq i).toQ : ℝ) := by
  intro i
  have h : (L3392Hi i).toQ - (L3392Cq i).toQ ≤ (L3392Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3392Ctx : NLCtx L3392Cert :=
  mkCtx L3392Cert L3392Hlo L3392Hhi L3392Hwlo L3392Hwhi

/-- **The packed terminal accepts `L3392`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3392Term : pCheckTerm L3392W L3392Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3392TermPos : ∀ x ∈ L3392Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3392Ctx) L3392W_le L3392W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3392Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3392Shape pshapes_len)
    L3392Shape hpos hfoldPS L3392Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3392Bank {x : Fin 6 → ℝ} (hx : x ∈ L3392Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3392TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3393 -/

def L3393Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L3393Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3393Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3393Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3393Cert : NLICert6 := mkRad2Cert L3393Lo L3393Hi L3393Cq L3393Wq

def L3393W : Fin 6 → PInt := rad2W L3393Cert

theorem L3393W_le : ∀ i, (L3393Cert.wq i).toQ ≤ (L3393W i).toQ := rad2W_le _

theorem L3393W_nonneg : ∀ i, 0 ≤ (L3393Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3393Wq i).toQ := by fin_cases i <;> norm_num [L3393Wq, QR.toQ]
  exact h

theorem L3393Shape : L3393Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3393Hlo : ∀ i, ((L3393Lo i).toQ : ℝ) ≤ ((L3393Cq i).toQ : ℝ) := by
  intro i
  have h : (L3393Lo i).toQ ≤ (L3393Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3393Hhi : ∀ i, ((L3393Cq i).toQ : ℝ) ≤ ((L3393Hi i).toQ : ℝ) := by
  intro i
  have h : (L3393Cq i).toQ ≤ (L3393Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3393Hwlo : ∀ i, ((L3393Cq i).toQ : ℝ) - ((L3393Lo i).toQ : ℝ) ≤ ((L3393Wq i).toQ : ℝ) := by
  intro i
  have h : (L3393Cq i).toQ - (L3393Lo i).toQ ≤ (L3393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3393Hwhi : ∀ i, ((L3393Hi i).toQ : ℝ) - ((L3393Cq i).toQ : ℝ) ≤ ((L3393Wq i).toQ : ℝ) := by
  intro i
  have h : (L3393Hi i).toQ - (L3393Cq i).toQ ≤ (L3393Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3393Ctx : NLCtx L3393Cert :=
  mkCtx L3393Cert L3393Hlo L3393Hhi L3393Hwlo L3393Hwhi

/-- **The packed terminal accepts `L3393`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3393Term : pCheckTerm L3393W L3393Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3393TermPos : ∀ x ∈ L3393Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3393Ctx) L3393W_le L3393W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3393Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3393Shape pshapes_len)
    L3393Shape hpos hfoldPS L3393Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3393Bank {x : Fin 6 → ℝ} (hx : x ∈ L3393Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3393TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3394 -/

def L3394Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3394Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3394Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3394Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3394Cert : NLICert6 := mkRad2Cert L3394Lo L3394Hi L3394Cq L3394Wq

def L3394W : Fin 6 → PInt := rad2W L3394Cert

theorem L3394W_le : ∀ i, (L3394Cert.wq i).toQ ≤ (L3394W i).toQ := rad2W_le _

theorem L3394W_nonneg : ∀ i, 0 ≤ (L3394Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3394Wq i).toQ := by fin_cases i <;> norm_num [L3394Wq, QR.toQ]
  exact h

theorem L3394Shape : L3394Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3394Hlo : ∀ i, ((L3394Lo i).toQ : ℝ) ≤ ((L3394Cq i).toQ : ℝ) := by
  intro i
  have h : (L3394Lo i).toQ ≤ (L3394Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3394Hhi : ∀ i, ((L3394Cq i).toQ : ℝ) ≤ ((L3394Hi i).toQ : ℝ) := by
  intro i
  have h : (L3394Cq i).toQ ≤ (L3394Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3394Hwlo : ∀ i, ((L3394Cq i).toQ : ℝ) - ((L3394Lo i).toQ : ℝ) ≤ ((L3394Wq i).toQ : ℝ) := by
  intro i
  have h : (L3394Cq i).toQ - (L3394Lo i).toQ ≤ (L3394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3394Hwhi : ∀ i, ((L3394Hi i).toQ : ℝ) - ((L3394Cq i).toQ : ℝ) ≤ ((L3394Wq i).toQ : ℝ) := by
  intro i
  have h : (L3394Hi i).toQ - (L3394Cq i).toQ ≤ (L3394Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3394Ctx : NLCtx L3394Cert :=
  mkCtx L3394Cert L3394Hlo L3394Hhi L3394Hwlo L3394Hwhi

/-- **The packed terminal accepts `L3394`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3394Term : pCheckTerm L3394W L3394Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3394TermPos : ∀ x ∈ L3394Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3394Ctx) L3394W_le L3394W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3394Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3394Shape pshapes_len)
    L3394Shape hpos hfoldPS L3394Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3394Bank {x : Fin 6 → ℝ} (hx : x ∈ L3394Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3394TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3395 -/

def L3395Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3395Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3395Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3395Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3395Cert : NLICert6 := mkRad2Cert L3395Lo L3395Hi L3395Cq L3395Wq

def L3395W : Fin 6 → PInt := rad2W L3395Cert

theorem L3395W_le : ∀ i, (L3395Cert.wq i).toQ ≤ (L3395W i).toQ := rad2W_le _

theorem L3395W_nonneg : ∀ i, 0 ≤ (L3395Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3395Wq i).toQ := by fin_cases i <;> norm_num [L3395Wq, QR.toQ]
  exact h

theorem L3395Shape : L3395Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3395Hlo : ∀ i, ((L3395Lo i).toQ : ℝ) ≤ ((L3395Cq i).toQ : ℝ) := by
  intro i
  have h : (L3395Lo i).toQ ≤ (L3395Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3395Hhi : ∀ i, ((L3395Cq i).toQ : ℝ) ≤ ((L3395Hi i).toQ : ℝ) := by
  intro i
  have h : (L3395Cq i).toQ ≤ (L3395Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3395Hwlo : ∀ i, ((L3395Cq i).toQ : ℝ) - ((L3395Lo i).toQ : ℝ) ≤ ((L3395Wq i).toQ : ℝ) := by
  intro i
  have h : (L3395Cq i).toQ - (L3395Lo i).toQ ≤ (L3395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3395Hwhi : ∀ i, ((L3395Hi i).toQ : ℝ) - ((L3395Cq i).toQ : ℝ) ≤ ((L3395Wq i).toQ : ℝ) := by
  intro i
  have h : (L3395Hi i).toQ - (L3395Cq i).toQ ≤ (L3395Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3395Ctx : NLCtx L3395Cert :=
  mkCtx L3395Cert L3395Hlo L3395Hhi L3395Hwlo L3395Hwhi

/-- **The packed terminal accepts `L3395`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3395Term : pCheckTerm L3395W L3395Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3395TermPos : ∀ x ∈ L3395Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3395Ctx) L3395W_le L3395W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3395Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3395Shape pshapes_len)
    L3395Shape hpos hfoldPS L3395Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3395Bank {x : Fin 6 → ℝ} (hx : x ∈ L3395Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3395TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3396 -/

def L3396Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3396Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3396Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(202897 : Int), 99999⟩]
def L3396Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3396Cert : NLICert6 := mkRad2Cert L3396Lo L3396Hi L3396Cq L3396Wq

def L3396W : Fin 6 → PInt := rad2W L3396Cert

theorem L3396W_le : ∀ i, (L3396Cert.wq i).toQ ≤ (L3396W i).toQ := rad2W_le _

theorem L3396W_nonneg : ∀ i, 0 ≤ (L3396Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3396Wq i).toQ := by fin_cases i <;> norm_num [L3396Wq, QR.toQ]
  exact h

theorem L3396Shape : L3396Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3396Hlo : ∀ i, ((L3396Lo i).toQ : ℝ) ≤ ((L3396Cq i).toQ : ℝ) := by
  intro i
  have h : (L3396Lo i).toQ ≤ (L3396Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3396Hhi : ∀ i, ((L3396Cq i).toQ : ℝ) ≤ ((L3396Hi i).toQ : ℝ) := by
  intro i
  have h : (L3396Cq i).toQ ≤ (L3396Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3396Hwlo : ∀ i, ((L3396Cq i).toQ : ℝ) - ((L3396Lo i).toQ : ℝ) ≤ ((L3396Wq i).toQ : ℝ) := by
  intro i
  have h : (L3396Cq i).toQ - (L3396Lo i).toQ ≤ (L3396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3396Hwhi : ∀ i, ((L3396Hi i).toQ : ℝ) - ((L3396Cq i).toQ : ℝ) ≤ ((L3396Wq i).toQ : ℝ) := by
  intro i
  have h : (L3396Hi i).toQ - (L3396Cq i).toQ ≤ (L3396Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3396Ctx : NLCtx L3396Cert :=
  mkCtx L3396Cert L3396Hlo L3396Hhi L3396Hwlo L3396Hwhi

/-- **The packed terminal accepts `L3396`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3396Term : pCheckTerm L3396W L3396Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3396TermPos : ∀ x ∈ L3396Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3396Ctx) L3396W_le L3396W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3396Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3396Shape pshapes_len)
    L3396Shape hpos hfoldPS L3396Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3396Bank {x : Fin 6 → ℝ} (hx : x ∈ L3396Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3396TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3397 -/

def L3397Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3397Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3397Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3397Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3397Cert : NLICert6 := mkRad2Cert L3397Lo L3397Hi L3397Cq L3397Wq

def L3397W : Fin 6 → PInt := rad2W L3397Cert

theorem L3397W_le : ∀ i, (L3397Cert.wq i).toQ ≤ (L3397W i).toQ := rad2W_le _

theorem L3397W_nonneg : ∀ i, 0 ≤ (L3397Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3397Wq i).toQ := by fin_cases i <;> norm_num [L3397Wq, QR.toQ]
  exact h

theorem L3397Shape : L3397Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3397Hlo : ∀ i, ((L3397Lo i).toQ : ℝ) ≤ ((L3397Cq i).toQ : ℝ) := by
  intro i
  have h : (L3397Lo i).toQ ≤ (L3397Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3397Hhi : ∀ i, ((L3397Cq i).toQ : ℝ) ≤ ((L3397Hi i).toQ : ℝ) := by
  intro i
  have h : (L3397Cq i).toQ ≤ (L3397Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3397Hwlo : ∀ i, ((L3397Cq i).toQ : ℝ) - ((L3397Lo i).toQ : ℝ) ≤ ((L3397Wq i).toQ : ℝ) := by
  intro i
  have h : (L3397Cq i).toQ - (L3397Lo i).toQ ≤ (L3397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3397Hwhi : ∀ i, ((L3397Hi i).toQ : ℝ) - ((L3397Cq i).toQ : ℝ) ≤ ((L3397Wq i).toQ : ℝ) := by
  intro i
  have h : (L3397Hi i).toQ - (L3397Cq i).toQ ≤ (L3397Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3397Ctx : NLCtx L3397Cert :=
  mkCtx L3397Cert L3397Hlo L3397Hhi L3397Hwlo L3397Hwhi

/-- **The packed terminal accepts `L3397`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3397Term : pCheckTerm L3397W L3397Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3397TermPos : ∀ x ∈ L3397Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3397Ctx) L3397W_le L3397W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3397Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3397Shape pshapes_len)
    L3397Shape hpos hfoldPS L3397Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3397Bank {x : Fin 6 → ℝ} (hx : x ∈ L3397Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3397TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3398 -/

def L3398Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L3398Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3398Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(202897 : Int), 99999⟩]
def L3398Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3398Cert : NLICert6 := mkRad2Cert L3398Lo L3398Hi L3398Cq L3398Wq

def L3398W : Fin 6 → PInt := rad2W L3398Cert

theorem L3398W_le : ∀ i, (L3398Cert.wq i).toQ ≤ (L3398W i).toQ := rad2W_le _

theorem L3398W_nonneg : ∀ i, 0 ≤ (L3398Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3398Wq i).toQ := by fin_cases i <;> norm_num [L3398Wq, QR.toQ]
  exact h

theorem L3398Shape : L3398Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3398Hlo : ∀ i, ((L3398Lo i).toQ : ℝ) ≤ ((L3398Cq i).toQ : ℝ) := by
  intro i
  have h : (L3398Lo i).toQ ≤ (L3398Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3398Hhi : ∀ i, ((L3398Cq i).toQ : ℝ) ≤ ((L3398Hi i).toQ : ℝ) := by
  intro i
  have h : (L3398Cq i).toQ ≤ (L3398Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3398Hwlo : ∀ i, ((L3398Cq i).toQ : ℝ) - ((L3398Lo i).toQ : ℝ) ≤ ((L3398Wq i).toQ : ℝ) := by
  intro i
  have h : (L3398Cq i).toQ - (L3398Lo i).toQ ≤ (L3398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3398Hwhi : ∀ i, ((L3398Hi i).toQ : ℝ) - ((L3398Cq i).toQ : ℝ) ≤ ((L3398Wq i).toQ : ℝ) := by
  intro i
  have h : (L3398Hi i).toQ - (L3398Cq i).toQ ≤ (L3398Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3398Ctx : NLCtx L3398Cert :=
  mkCtx L3398Cert L3398Hlo L3398Hhi L3398Hwlo L3398Hwhi

/-- **The packed terminal accepts `L3398`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3398Term : pCheckTerm L3398W L3398Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3398TermPos : ∀ x ∈ L3398Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3398Ctx) L3398W_le L3398W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3398Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3398Shape pshapes_len)
    L3398Shape hpos hfoldPS L3398Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3398Bank {x : Fin 6 → ℝ} (hx : x ∈ L3398Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3398TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3399 -/

def L3399Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3399Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3399Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(208691 : Int), 99999⟩]
def L3399Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3399Cert : NLICert6 := mkRad2Cert L3399Lo L3399Hi L3399Cq L3399Wq

def L3399W : Fin 6 → PInt := rad2W L3399Cert

theorem L3399W_le : ∀ i, (L3399Cert.wq i).toQ ≤ (L3399W i).toQ := rad2W_le _

theorem L3399W_nonneg : ∀ i, 0 ≤ (L3399Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3399Wq i).toQ := by fin_cases i <;> norm_num [L3399Wq, QR.toQ]
  exact h

theorem L3399Shape : L3399Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3399Hlo : ∀ i, ((L3399Lo i).toQ : ℝ) ≤ ((L3399Cq i).toQ : ℝ) := by
  intro i
  have h : (L3399Lo i).toQ ≤ (L3399Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3399Hhi : ∀ i, ((L3399Cq i).toQ : ℝ) ≤ ((L3399Hi i).toQ : ℝ) := by
  intro i
  have h : (L3399Cq i).toQ ≤ (L3399Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3399Hwlo : ∀ i, ((L3399Cq i).toQ : ℝ) - ((L3399Lo i).toQ : ℝ) ≤ ((L3399Wq i).toQ : ℝ) := by
  intro i
  have h : (L3399Cq i).toQ - (L3399Lo i).toQ ≤ (L3399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3399Hwhi : ∀ i, ((L3399Hi i).toQ : ℝ) - ((L3399Cq i).toQ : ℝ) ≤ ((L3399Wq i).toQ : ℝ) := by
  intro i
  have h : (L3399Hi i).toQ - (L3399Cq i).toQ ≤ (L3399Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3399Ctx : NLCtx L3399Cert :=
  mkCtx L3399Cert L3399Hlo L3399Hhi L3399Hwlo L3399Hwhi

/-- **The packed terminal accepts `L3399`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3399Term : pCheckTerm L3399W L3399Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3399TermPos : ∀ x ∈ L3399Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3399Ctx) L3399W_le L3399W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3399Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3399Shape pshapes_len)
    L3399Shape hpos hfoldPS L3399Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3399Bank {x : Fin 6 → ℝ} (hx : x ∈ L3399Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3399TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3400 -/

def L3400Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3400Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3400Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3400Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3400Cert : NLICert6 := mkRad2Cert L3400Lo L3400Hi L3400Cq L3400Wq

def L3400W : Fin 6 → PInt := rad2W L3400Cert

theorem L3400W_le : ∀ i, (L3400Cert.wq i).toQ ≤ (L3400W i).toQ := rad2W_le _

theorem L3400W_nonneg : ∀ i, 0 ≤ (L3400Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3400Wq i).toQ := by fin_cases i <;> norm_num [L3400Wq, QR.toQ]
  exact h

theorem L3400Shape : L3400Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3400Hlo : ∀ i, ((L3400Lo i).toQ : ℝ) ≤ ((L3400Cq i).toQ : ℝ) := by
  intro i
  have h : (L3400Lo i).toQ ≤ (L3400Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3400Hhi : ∀ i, ((L3400Cq i).toQ : ℝ) ≤ ((L3400Hi i).toQ : ℝ) := by
  intro i
  have h : (L3400Cq i).toQ ≤ (L3400Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3400Hwlo : ∀ i, ((L3400Cq i).toQ : ℝ) - ((L3400Lo i).toQ : ℝ) ≤ ((L3400Wq i).toQ : ℝ) := by
  intro i
  have h : (L3400Cq i).toQ - (L3400Lo i).toQ ≤ (L3400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3400Hwhi : ∀ i, ((L3400Hi i).toQ : ℝ) - ((L3400Cq i).toQ : ℝ) ≤ ((L3400Wq i).toQ : ℝ) := by
  intro i
  have h : (L3400Hi i).toQ - (L3400Cq i).toQ ≤ (L3400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3400Ctx : NLCtx L3400Cert :=
  mkCtx L3400Cert L3400Hlo L3400Hhi L3400Hwlo L3400Hwhi

/-- **The packed terminal accepts `L3400`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3400Term : pCheckTerm L3400W L3400Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3400TermPos : ∀ x ∈ L3400Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3400Ctx) L3400W_le L3400W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3400Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3400Shape pshapes_len)
    L3400Shape hpos hfoldPS L3400Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3400Bank {x : Fin 6 → ℝ} (hx : x ∈ L3400Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3400TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3401 -/

def L3401Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3401Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3401Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3401Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3401Cert : NLICert6 := mkRad2Cert L3401Lo L3401Hi L3401Cq L3401Wq

def L3401W : Fin 6 → PInt := rad2W L3401Cert

theorem L3401W_le : ∀ i, (L3401Cert.wq i).toQ ≤ (L3401W i).toQ := rad2W_le _

theorem L3401W_nonneg : ∀ i, 0 ≤ (L3401Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3401Wq i).toQ := by fin_cases i <;> norm_num [L3401Wq, QR.toQ]
  exact h

theorem L3401Shape : L3401Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3401Hlo : ∀ i, ((L3401Lo i).toQ : ℝ) ≤ ((L3401Cq i).toQ : ℝ) := by
  intro i
  have h : (L3401Lo i).toQ ≤ (L3401Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3401Hhi : ∀ i, ((L3401Cq i).toQ : ℝ) ≤ ((L3401Hi i).toQ : ℝ) := by
  intro i
  have h : (L3401Cq i).toQ ≤ (L3401Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3401Hwlo : ∀ i, ((L3401Cq i).toQ : ℝ) - ((L3401Lo i).toQ : ℝ) ≤ ((L3401Wq i).toQ : ℝ) := by
  intro i
  have h : (L3401Cq i).toQ - (L3401Lo i).toQ ≤ (L3401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3401Hwhi : ∀ i, ((L3401Hi i).toQ : ℝ) - ((L3401Cq i).toQ : ℝ) ≤ ((L3401Wq i).toQ : ℝ) := by
  intro i
  have h : (L3401Hi i).toQ - (L3401Cq i).toQ ≤ (L3401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3401Ctx : NLCtx L3401Cert :=
  mkCtx L3401Cert L3401Hlo L3401Hhi L3401Hwlo L3401Hwhi

/-- **The packed terminal accepts `L3401`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3401Term : pCheckTerm L3401W L3401Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3401TermPos : ∀ x ∈ L3401Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3401Ctx) L3401W_le L3401W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3401Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3401Shape pshapes_len)
    L3401Shape hpos hfoldPS L3401Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3401Bank {x : Fin 6 → ℝ} (hx : x ∈ L3401Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3401TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3402 -/

def L3402Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3402Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3402Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3402Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3402Cert : NLICert6 := mkRad2Cert L3402Lo L3402Hi L3402Cq L3402Wq

def L3402W : Fin 6 → PInt := rad2W L3402Cert

theorem L3402W_le : ∀ i, (L3402Cert.wq i).toQ ≤ (L3402W i).toQ := rad2W_le _

theorem L3402W_nonneg : ∀ i, 0 ≤ (L3402Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3402Wq i).toQ := by fin_cases i <;> norm_num [L3402Wq, QR.toQ]
  exact h

theorem L3402Shape : L3402Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3402Hlo : ∀ i, ((L3402Lo i).toQ : ℝ) ≤ ((L3402Cq i).toQ : ℝ) := by
  intro i
  have h : (L3402Lo i).toQ ≤ (L3402Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3402Hhi : ∀ i, ((L3402Cq i).toQ : ℝ) ≤ ((L3402Hi i).toQ : ℝ) := by
  intro i
  have h : (L3402Cq i).toQ ≤ (L3402Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3402Hwlo : ∀ i, ((L3402Cq i).toQ : ℝ) - ((L3402Lo i).toQ : ℝ) ≤ ((L3402Wq i).toQ : ℝ) := by
  intro i
  have h : (L3402Cq i).toQ - (L3402Lo i).toQ ≤ (L3402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3402Hwhi : ∀ i, ((L3402Hi i).toQ : ℝ) - ((L3402Cq i).toQ : ℝ) ≤ ((L3402Wq i).toQ : ℝ) := by
  intro i
  have h : (L3402Hi i).toQ - (L3402Cq i).toQ ≤ (L3402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3402Ctx : NLCtx L3402Cert :=
  mkCtx L3402Cert L3402Hlo L3402Hhi L3402Hwlo L3402Hwhi

/-- **The packed terminal accepts `L3402`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3402Term : pCheckTerm L3402W L3402Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3402TermPos : ∀ x ∈ L3402Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3402Ctx) L3402W_le L3402W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3402Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3402Shape pshapes_len)
    L3402Shape hpos hfoldPS L3402Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3402Bank {x : Fin 6 → ℝ} (hx : x ∈ L3402Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3402TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3403 -/

def L3403Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3403Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3403Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3403Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3403Cert : NLICert6 := mkRad2Cert L3403Lo L3403Hi L3403Cq L3403Wq

def L3403W : Fin 6 → PInt := rad2W L3403Cert

theorem L3403W_le : ∀ i, (L3403Cert.wq i).toQ ≤ (L3403W i).toQ := rad2W_le _

theorem L3403W_nonneg : ∀ i, 0 ≤ (L3403Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3403Wq i).toQ := by fin_cases i <;> norm_num [L3403Wq, QR.toQ]
  exact h

theorem L3403Shape : L3403Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3403Hlo : ∀ i, ((L3403Lo i).toQ : ℝ) ≤ ((L3403Cq i).toQ : ℝ) := by
  intro i
  have h : (L3403Lo i).toQ ≤ (L3403Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3403Hhi : ∀ i, ((L3403Cq i).toQ : ℝ) ≤ ((L3403Hi i).toQ : ℝ) := by
  intro i
  have h : (L3403Cq i).toQ ≤ (L3403Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3403Hwlo : ∀ i, ((L3403Cq i).toQ : ℝ) - ((L3403Lo i).toQ : ℝ) ≤ ((L3403Wq i).toQ : ℝ) := by
  intro i
  have h : (L3403Cq i).toQ - (L3403Lo i).toQ ≤ (L3403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3403Hwhi : ∀ i, ((L3403Hi i).toQ : ℝ) - ((L3403Cq i).toQ : ℝ) ≤ ((L3403Wq i).toQ : ℝ) := by
  intro i
  have h : (L3403Hi i).toQ - (L3403Cq i).toQ ≤ (L3403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3403Ctx : NLCtx L3403Cert :=
  mkCtx L3403Cert L3403Hlo L3403Hhi L3403Hwlo L3403Hwhi

/-- **The packed terminal accepts `L3403`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3403Term : pCheckTerm L3403W L3403Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3403TermPos : ∀ x ∈ L3403Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3403Ctx) L3403W_le L3403W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3403Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3403Shape pshapes_len)
    L3403Shape hpos hfoldPS L3403Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3403Bank {x : Fin 6 → ℝ} (hx : x ∈ L3403Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3403TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3404 -/

def L3404Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3404Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3404Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3404Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3404Cert : NLICert6 := mkRad2Cert L3404Lo L3404Hi L3404Cq L3404Wq

def L3404W : Fin 6 → PInt := rad2W L3404Cert

theorem L3404W_le : ∀ i, (L3404Cert.wq i).toQ ≤ (L3404W i).toQ := rad2W_le _

theorem L3404W_nonneg : ∀ i, 0 ≤ (L3404Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3404Wq i).toQ := by fin_cases i <;> norm_num [L3404Wq, QR.toQ]
  exact h

theorem L3404Shape : L3404Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3404Hlo : ∀ i, ((L3404Lo i).toQ : ℝ) ≤ ((L3404Cq i).toQ : ℝ) := by
  intro i
  have h : (L3404Lo i).toQ ≤ (L3404Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3404Hhi : ∀ i, ((L3404Cq i).toQ : ℝ) ≤ ((L3404Hi i).toQ : ℝ) := by
  intro i
  have h : (L3404Cq i).toQ ≤ (L3404Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3404Hwlo : ∀ i, ((L3404Cq i).toQ : ℝ) - ((L3404Lo i).toQ : ℝ) ≤ ((L3404Wq i).toQ : ℝ) := by
  intro i
  have h : (L3404Cq i).toQ - (L3404Lo i).toQ ≤ (L3404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3404Hwhi : ∀ i, ((L3404Hi i).toQ : ℝ) - ((L3404Cq i).toQ : ℝ) ≤ ((L3404Wq i).toQ : ℝ) := by
  intro i
  have h : (L3404Hi i).toQ - (L3404Cq i).toQ ≤ (L3404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3404Ctx : NLCtx L3404Cert :=
  mkCtx L3404Cert L3404Hlo L3404Hhi L3404Hwlo L3404Hwhi

/-- **The packed terminal accepts `L3404`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3404Term : pCheckTerm L3404W L3404Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3404TermPos : ∀ x ∈ L3404Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3404Ctx) L3404W_le L3404W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3404Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3404Shape pshapes_len)
    L3404Shape hpos hfoldPS L3404Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3404Bank {x : Fin 6 → ℝ} (hx : x ∈ L3404Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3404TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3405 -/

def L3405Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3405Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3405Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3405Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3405Cert : NLICert6 := mkRad2Cert L3405Lo L3405Hi L3405Cq L3405Wq

def L3405W : Fin 6 → PInt := rad2W L3405Cert

theorem L3405W_le : ∀ i, (L3405Cert.wq i).toQ ≤ (L3405W i).toQ := rad2W_le _

theorem L3405W_nonneg : ∀ i, 0 ≤ (L3405Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3405Wq i).toQ := by fin_cases i <;> norm_num [L3405Wq, QR.toQ]
  exact h

theorem L3405Shape : L3405Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3405Hlo : ∀ i, ((L3405Lo i).toQ : ℝ) ≤ ((L3405Cq i).toQ : ℝ) := by
  intro i
  have h : (L3405Lo i).toQ ≤ (L3405Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3405Hhi : ∀ i, ((L3405Cq i).toQ : ℝ) ≤ ((L3405Hi i).toQ : ℝ) := by
  intro i
  have h : (L3405Cq i).toQ ≤ (L3405Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3405Hwlo : ∀ i, ((L3405Cq i).toQ : ℝ) - ((L3405Lo i).toQ : ℝ) ≤ ((L3405Wq i).toQ : ℝ) := by
  intro i
  have h : (L3405Cq i).toQ - (L3405Lo i).toQ ≤ (L3405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3405Hwhi : ∀ i, ((L3405Hi i).toQ : ℝ) - ((L3405Cq i).toQ : ℝ) ≤ ((L3405Wq i).toQ : ℝ) := by
  intro i
  have h : (L3405Hi i).toQ - (L3405Cq i).toQ ≤ (L3405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3405Ctx : NLCtx L3405Cert :=
  mkCtx L3405Cert L3405Hlo L3405Hhi L3405Hwlo L3405Hwhi

/-- **The packed terminal accepts `L3405`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3405Term : pCheckTerm L3405W L3405Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3405TermPos : ∀ x ∈ L3405Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3405Ctx) L3405W_le L3405W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3405Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3405Shape pshapes_len)
    L3405Shape hpos hfoldPS L3405Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3405Bank {x : Fin 6 → ℝ} (hx : x ∈ L3405Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3405TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3406 -/

def L3406Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3406Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3406Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3406Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3406Cert : NLICert6 := mkRad2Cert L3406Lo L3406Hi L3406Cq L3406Wq

def L3406W : Fin 6 → PInt := rad2W L3406Cert

theorem L3406W_le : ∀ i, (L3406Cert.wq i).toQ ≤ (L3406W i).toQ := rad2W_le _

theorem L3406W_nonneg : ∀ i, 0 ≤ (L3406Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3406Wq i).toQ := by fin_cases i <;> norm_num [L3406Wq, QR.toQ]
  exact h

theorem L3406Shape : L3406Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3406Hlo : ∀ i, ((L3406Lo i).toQ : ℝ) ≤ ((L3406Cq i).toQ : ℝ) := by
  intro i
  have h : (L3406Lo i).toQ ≤ (L3406Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3406Hhi : ∀ i, ((L3406Cq i).toQ : ℝ) ≤ ((L3406Hi i).toQ : ℝ) := by
  intro i
  have h : (L3406Cq i).toQ ≤ (L3406Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3406Hwlo : ∀ i, ((L3406Cq i).toQ : ℝ) - ((L3406Lo i).toQ : ℝ) ≤ ((L3406Wq i).toQ : ℝ) := by
  intro i
  have h : (L3406Cq i).toQ - (L3406Lo i).toQ ≤ (L3406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3406Hwhi : ∀ i, ((L3406Hi i).toQ : ℝ) - ((L3406Cq i).toQ : ℝ) ≤ ((L3406Wq i).toQ : ℝ) := by
  intro i
  have h : (L3406Hi i).toQ - (L3406Cq i).toQ ≤ (L3406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3406Ctx : NLCtx L3406Cert :=
  mkCtx L3406Cert L3406Hlo L3406Hhi L3406Hwlo L3406Hwhi

/-- **The packed terminal accepts `L3406`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3406Term : pCheckTerm L3406W L3406Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3406TermPos : ∀ x ∈ L3406Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3406Ctx) L3406W_le L3406W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3406Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3406Shape pshapes_len)
    L3406Shape hpos hfoldPS L3406Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3406Bank {x : Fin 6 → ℝ} (hx : x ∈ L3406Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3406TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3407 -/

def L3407Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3407Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3407Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3407Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3407Cert : NLICert6 := mkRad2Cert L3407Lo L3407Hi L3407Cq L3407Wq

def L3407W : Fin 6 → PInt := rad2W L3407Cert

theorem L3407W_le : ∀ i, (L3407Cert.wq i).toQ ≤ (L3407W i).toQ := rad2W_le _

theorem L3407W_nonneg : ∀ i, 0 ≤ (L3407Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3407Wq i).toQ := by fin_cases i <;> norm_num [L3407Wq, QR.toQ]
  exact h

theorem L3407Shape : L3407Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3407Hlo : ∀ i, ((L3407Lo i).toQ : ℝ) ≤ ((L3407Cq i).toQ : ℝ) := by
  intro i
  have h : (L3407Lo i).toQ ≤ (L3407Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3407Hhi : ∀ i, ((L3407Cq i).toQ : ℝ) ≤ ((L3407Hi i).toQ : ℝ) := by
  intro i
  have h : (L3407Cq i).toQ ≤ (L3407Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3407Hwlo : ∀ i, ((L3407Cq i).toQ : ℝ) - ((L3407Lo i).toQ : ℝ) ≤ ((L3407Wq i).toQ : ℝ) := by
  intro i
  have h : (L3407Cq i).toQ - (L3407Lo i).toQ ≤ (L3407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3407Hwhi : ∀ i, ((L3407Hi i).toQ : ℝ) - ((L3407Cq i).toQ : ℝ) ≤ ((L3407Wq i).toQ : ℝ) := by
  intro i
  have h : (L3407Hi i).toQ - (L3407Cq i).toQ ≤ (L3407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3407Ctx : NLCtx L3407Cert :=
  mkCtx L3407Cert L3407Hlo L3407Hhi L3407Hwlo L3407Hwhi

/-- **The packed terminal accepts `L3407`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3407Term : pCheckTerm L3407W L3407Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3407TermPos : ∀ x ∈ L3407Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3407Ctx) L3407W_le L3407W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3407Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3407Shape pshapes_len)
    L3407Shape hpos hfoldPS L3407Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3407Bank {x : Fin 6 → ℝ} (hx : x ∈ L3407Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3407TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
