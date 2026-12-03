/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_205 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3280 -/

def L3280Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3280Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3280Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3280Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3280Cert : NLICert6 := mkRad2Cert L3280Lo L3280Hi L3280Cq L3280Wq

def L3280W : Fin 6 → PInt := rad2W L3280Cert

theorem L3280W_le : ∀ i, (L3280Cert.wq i).toQ ≤ (L3280W i).toQ := rad2W_le _

theorem L3280W_nonneg : ∀ i, 0 ≤ (L3280Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3280Wq i).toQ := by fin_cases i <;> norm_num [L3280Wq, QR.toQ]
  exact h

theorem L3280Shape : L3280Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3280Hlo : ∀ i, ((L3280Lo i).toQ : ℝ) ≤ ((L3280Cq i).toQ : ℝ) := by
  intro i
  have h : (L3280Lo i).toQ ≤ (L3280Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3280Hhi : ∀ i, ((L3280Cq i).toQ : ℝ) ≤ ((L3280Hi i).toQ : ℝ) := by
  intro i
  have h : (L3280Cq i).toQ ≤ (L3280Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3280Hwlo : ∀ i, ((L3280Cq i).toQ : ℝ) - ((L3280Lo i).toQ : ℝ) ≤ ((L3280Wq i).toQ : ℝ) := by
  intro i
  have h : (L3280Cq i).toQ - (L3280Lo i).toQ ≤ (L3280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3280Hwhi : ∀ i, ((L3280Hi i).toQ : ℝ) - ((L3280Cq i).toQ : ℝ) ≤ ((L3280Wq i).toQ : ℝ) := by
  intro i
  have h : (L3280Hi i).toQ - (L3280Cq i).toQ ≤ (L3280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3280Ctx : NLCtx L3280Cert :=
  mkCtx L3280Cert L3280Hlo L3280Hhi L3280Hwlo L3280Hwhi

/-- **The packed terminal accepts `L3280`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3280Term : pCheckTerm L3280W L3280Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3280TermPos : ∀ x ∈ L3280Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3280Ctx) L3280W_le L3280W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3280Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3280Shape pshapes_len)
    L3280Shape hpos hfoldPS L3280Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3280Bank {x : Fin 6 → ℝ} (hx : x ∈ L3280Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3280TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3281 -/

def L3281Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3281Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3281Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3281Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3281Cert : NLICert6 := mkRad2Cert L3281Lo L3281Hi L3281Cq L3281Wq

def L3281W : Fin 6 → PInt := rad2W L3281Cert

theorem L3281W_le : ∀ i, (L3281Cert.wq i).toQ ≤ (L3281W i).toQ := rad2W_le _

theorem L3281W_nonneg : ∀ i, 0 ≤ (L3281Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3281Wq i).toQ := by fin_cases i <;> norm_num [L3281Wq, QR.toQ]
  exact h

theorem L3281Shape : L3281Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3281Hlo : ∀ i, ((L3281Lo i).toQ : ℝ) ≤ ((L3281Cq i).toQ : ℝ) := by
  intro i
  have h : (L3281Lo i).toQ ≤ (L3281Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3281Hhi : ∀ i, ((L3281Cq i).toQ : ℝ) ≤ ((L3281Hi i).toQ : ℝ) := by
  intro i
  have h : (L3281Cq i).toQ ≤ (L3281Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3281Hwlo : ∀ i, ((L3281Cq i).toQ : ℝ) - ((L3281Lo i).toQ : ℝ) ≤ ((L3281Wq i).toQ : ℝ) := by
  intro i
  have h : (L3281Cq i).toQ - (L3281Lo i).toQ ≤ (L3281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3281Hwhi : ∀ i, ((L3281Hi i).toQ : ℝ) - ((L3281Cq i).toQ : ℝ) ≤ ((L3281Wq i).toQ : ℝ) := by
  intro i
  have h : (L3281Hi i).toQ - (L3281Cq i).toQ ≤ (L3281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3281Ctx : NLCtx L3281Cert :=
  mkCtx L3281Cert L3281Hlo L3281Hhi L3281Hwlo L3281Hwhi

/-- **The packed terminal accepts `L3281`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3281Term : pCheckTerm L3281W L3281Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3281TermPos : ∀ x ∈ L3281Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3281Ctx) L3281W_le L3281W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3281Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3281Shape pshapes_len)
    L3281Shape hpos hfoldPS L3281Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3281Bank {x : Fin 6 → ℝ} (hx : x ∈ L3281Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3281TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3282 -/

def L3282Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3282Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3282Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3282Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3282Cert : NLICert6 := mkRad2Cert L3282Lo L3282Hi L3282Cq L3282Wq

def L3282W : Fin 6 → PInt := rad2W L3282Cert

theorem L3282W_le : ∀ i, (L3282Cert.wq i).toQ ≤ (L3282W i).toQ := rad2W_le _

theorem L3282W_nonneg : ∀ i, 0 ≤ (L3282Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3282Wq i).toQ := by fin_cases i <;> norm_num [L3282Wq, QR.toQ]
  exact h

theorem L3282Shape : L3282Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3282Hlo : ∀ i, ((L3282Lo i).toQ : ℝ) ≤ ((L3282Cq i).toQ : ℝ) := by
  intro i
  have h : (L3282Lo i).toQ ≤ (L3282Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3282Hhi : ∀ i, ((L3282Cq i).toQ : ℝ) ≤ ((L3282Hi i).toQ : ℝ) := by
  intro i
  have h : (L3282Cq i).toQ ≤ (L3282Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3282Hwlo : ∀ i, ((L3282Cq i).toQ : ℝ) - ((L3282Lo i).toQ : ℝ) ≤ ((L3282Wq i).toQ : ℝ) := by
  intro i
  have h : (L3282Cq i).toQ - (L3282Lo i).toQ ≤ (L3282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3282Hwhi : ∀ i, ((L3282Hi i).toQ : ℝ) - ((L3282Cq i).toQ : ℝ) ≤ ((L3282Wq i).toQ : ℝ) := by
  intro i
  have h : (L3282Hi i).toQ - (L3282Cq i).toQ ≤ (L3282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3282Ctx : NLCtx L3282Cert :=
  mkCtx L3282Cert L3282Hlo L3282Hhi L3282Hwlo L3282Hwhi

/-- **The packed terminal accepts `L3282`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3282Term : pCheckTerm L3282W L3282Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3282TermPos : ∀ x ∈ L3282Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3282Ctx) L3282W_le L3282W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3282Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3282Shape pshapes_len)
    L3282Shape hpos hfoldPS L3282Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3282Bank {x : Fin 6 → ℝ} (hx : x ∈ L3282Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3282TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3283 -/

def L3283Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3283Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3283Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3283Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3283Cert : NLICert6 := mkRad2Cert L3283Lo L3283Hi L3283Cq L3283Wq

def L3283W : Fin 6 → PInt := rad2W L3283Cert

theorem L3283W_le : ∀ i, (L3283Cert.wq i).toQ ≤ (L3283W i).toQ := rad2W_le _

theorem L3283W_nonneg : ∀ i, 0 ≤ (L3283Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3283Wq i).toQ := by fin_cases i <;> norm_num [L3283Wq, QR.toQ]
  exact h

theorem L3283Shape : L3283Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3283Hlo : ∀ i, ((L3283Lo i).toQ : ℝ) ≤ ((L3283Cq i).toQ : ℝ) := by
  intro i
  have h : (L3283Lo i).toQ ≤ (L3283Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3283Hhi : ∀ i, ((L3283Cq i).toQ : ℝ) ≤ ((L3283Hi i).toQ : ℝ) := by
  intro i
  have h : (L3283Cq i).toQ ≤ (L3283Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3283Hwlo : ∀ i, ((L3283Cq i).toQ : ℝ) - ((L3283Lo i).toQ : ℝ) ≤ ((L3283Wq i).toQ : ℝ) := by
  intro i
  have h : (L3283Cq i).toQ - (L3283Lo i).toQ ≤ (L3283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3283Hwhi : ∀ i, ((L3283Hi i).toQ : ℝ) - ((L3283Cq i).toQ : ℝ) ≤ ((L3283Wq i).toQ : ℝ) := by
  intro i
  have h : (L3283Hi i).toQ - (L3283Cq i).toQ ≤ (L3283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3283Ctx : NLCtx L3283Cert :=
  mkCtx L3283Cert L3283Hlo L3283Hhi L3283Hwlo L3283Hwhi

/-- **The packed terminal accepts `L3283`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3283Term : pCheckTerm L3283W L3283Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3283TermPos : ∀ x ∈ L3283Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3283Ctx) L3283W_le L3283W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3283Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3283Shape pshapes_len)
    L3283Shape hpos hfoldPS L3283Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3283Bank {x : Fin 6 → ℝ} (hx : x ∈ L3283Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3283TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3284 -/

def L3284Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3284Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3284Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3284Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3284Cert : NLICert6 := mkRad2Cert L3284Lo L3284Hi L3284Cq L3284Wq

def L3284W : Fin 6 → PInt := rad2W L3284Cert

theorem L3284W_le : ∀ i, (L3284Cert.wq i).toQ ≤ (L3284W i).toQ := rad2W_le _

theorem L3284W_nonneg : ∀ i, 0 ≤ (L3284Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3284Wq i).toQ := by fin_cases i <;> norm_num [L3284Wq, QR.toQ]
  exact h

theorem L3284Shape : L3284Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3284Hlo : ∀ i, ((L3284Lo i).toQ : ℝ) ≤ ((L3284Cq i).toQ : ℝ) := by
  intro i
  have h : (L3284Lo i).toQ ≤ (L3284Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3284Hhi : ∀ i, ((L3284Cq i).toQ : ℝ) ≤ ((L3284Hi i).toQ : ℝ) := by
  intro i
  have h : (L3284Cq i).toQ ≤ (L3284Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3284Hwlo : ∀ i, ((L3284Cq i).toQ : ℝ) - ((L3284Lo i).toQ : ℝ) ≤ ((L3284Wq i).toQ : ℝ) := by
  intro i
  have h : (L3284Cq i).toQ - (L3284Lo i).toQ ≤ (L3284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3284Hwhi : ∀ i, ((L3284Hi i).toQ : ℝ) - ((L3284Cq i).toQ : ℝ) ≤ ((L3284Wq i).toQ : ℝ) := by
  intro i
  have h : (L3284Hi i).toQ - (L3284Cq i).toQ ≤ (L3284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3284Ctx : NLCtx L3284Cert :=
  mkCtx L3284Cert L3284Hlo L3284Hhi L3284Hwlo L3284Hwhi

/-- **The packed terminal accepts `L3284`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3284Term : pCheckTerm L3284W L3284Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3284TermPos : ∀ x ∈ L3284Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3284Ctx) L3284W_le L3284W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3284Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3284Shape pshapes_len)
    L3284Shape hpos hfoldPS L3284Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3284Bank {x : Fin 6 → ℝ} (hx : x ∈ L3284Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3284TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3285 -/

def L3285Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3285Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3285Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3285Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3285Cert : NLICert6 := mkRad2Cert L3285Lo L3285Hi L3285Cq L3285Wq

def L3285W : Fin 6 → PInt := rad2W L3285Cert

theorem L3285W_le : ∀ i, (L3285Cert.wq i).toQ ≤ (L3285W i).toQ := rad2W_le _

theorem L3285W_nonneg : ∀ i, 0 ≤ (L3285Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3285Wq i).toQ := by fin_cases i <;> norm_num [L3285Wq, QR.toQ]
  exact h

theorem L3285Shape : L3285Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3285Hlo : ∀ i, ((L3285Lo i).toQ : ℝ) ≤ ((L3285Cq i).toQ : ℝ) := by
  intro i
  have h : (L3285Lo i).toQ ≤ (L3285Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3285Hhi : ∀ i, ((L3285Cq i).toQ : ℝ) ≤ ((L3285Hi i).toQ : ℝ) := by
  intro i
  have h : (L3285Cq i).toQ ≤ (L3285Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3285Hwlo : ∀ i, ((L3285Cq i).toQ : ℝ) - ((L3285Lo i).toQ : ℝ) ≤ ((L3285Wq i).toQ : ℝ) := by
  intro i
  have h : (L3285Cq i).toQ - (L3285Lo i).toQ ≤ (L3285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3285Hwhi : ∀ i, ((L3285Hi i).toQ : ℝ) - ((L3285Cq i).toQ : ℝ) ≤ ((L3285Wq i).toQ : ℝ) := by
  intro i
  have h : (L3285Hi i).toQ - (L3285Cq i).toQ ≤ (L3285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3285Ctx : NLCtx L3285Cert :=
  mkCtx L3285Cert L3285Hlo L3285Hhi L3285Hwlo L3285Hwhi

/-- **The packed terminal accepts `L3285`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3285Term : pCheckTerm L3285W L3285Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3285TermPos : ∀ x ∈ L3285Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3285Ctx) L3285W_le L3285W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3285Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3285Shape pshapes_len)
    L3285Shape hpos hfoldPS L3285Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3285Bank {x : Fin 6 → ℝ} (hx : x ∈ L3285Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3285TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3286 -/

def L3286Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3286Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3286Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3286Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3286Cert : NLICert6 := mkRad2Cert L3286Lo L3286Hi L3286Cq L3286Wq

def L3286W : Fin 6 → PInt := rad2W L3286Cert

theorem L3286W_le : ∀ i, (L3286Cert.wq i).toQ ≤ (L3286W i).toQ := rad2W_le _

theorem L3286W_nonneg : ∀ i, 0 ≤ (L3286Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3286Wq i).toQ := by fin_cases i <;> norm_num [L3286Wq, QR.toQ]
  exact h

theorem L3286Shape : L3286Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3286Hlo : ∀ i, ((L3286Lo i).toQ : ℝ) ≤ ((L3286Cq i).toQ : ℝ) := by
  intro i
  have h : (L3286Lo i).toQ ≤ (L3286Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3286Hhi : ∀ i, ((L3286Cq i).toQ : ℝ) ≤ ((L3286Hi i).toQ : ℝ) := by
  intro i
  have h : (L3286Cq i).toQ ≤ (L3286Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3286Hwlo : ∀ i, ((L3286Cq i).toQ : ℝ) - ((L3286Lo i).toQ : ℝ) ≤ ((L3286Wq i).toQ : ℝ) := by
  intro i
  have h : (L3286Cq i).toQ - (L3286Lo i).toQ ≤ (L3286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3286Hwhi : ∀ i, ((L3286Hi i).toQ : ℝ) - ((L3286Cq i).toQ : ℝ) ≤ ((L3286Wq i).toQ : ℝ) := by
  intro i
  have h : (L3286Hi i).toQ - (L3286Cq i).toQ ≤ (L3286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3286Ctx : NLCtx L3286Cert :=
  mkCtx L3286Cert L3286Hlo L3286Hhi L3286Hwlo L3286Hwhi

/-- **The packed terminal accepts `L3286`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3286Term : pCheckTerm L3286W L3286Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3286TermPos : ∀ x ∈ L3286Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3286Ctx) L3286W_le L3286W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3286Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3286Shape pshapes_len)
    L3286Shape hpos hfoldPS L3286Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3286Bank {x : Fin 6 → ℝ} (hx : x ∈ L3286Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3286TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3287 -/

def L3287Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3287Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3287Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3287Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3287Cert : NLICert6 := mkRad2Cert L3287Lo L3287Hi L3287Cq L3287Wq

def L3287W : Fin 6 → PInt := rad2W L3287Cert

theorem L3287W_le : ∀ i, (L3287Cert.wq i).toQ ≤ (L3287W i).toQ := rad2W_le _

theorem L3287W_nonneg : ∀ i, 0 ≤ (L3287Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3287Wq i).toQ := by fin_cases i <;> norm_num [L3287Wq, QR.toQ]
  exact h

theorem L3287Shape : L3287Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3287Hlo : ∀ i, ((L3287Lo i).toQ : ℝ) ≤ ((L3287Cq i).toQ : ℝ) := by
  intro i
  have h : (L3287Lo i).toQ ≤ (L3287Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3287Hhi : ∀ i, ((L3287Cq i).toQ : ℝ) ≤ ((L3287Hi i).toQ : ℝ) := by
  intro i
  have h : (L3287Cq i).toQ ≤ (L3287Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3287Hwlo : ∀ i, ((L3287Cq i).toQ : ℝ) - ((L3287Lo i).toQ : ℝ) ≤ ((L3287Wq i).toQ : ℝ) := by
  intro i
  have h : (L3287Cq i).toQ - (L3287Lo i).toQ ≤ (L3287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3287Hwhi : ∀ i, ((L3287Hi i).toQ : ℝ) - ((L3287Cq i).toQ : ℝ) ≤ ((L3287Wq i).toQ : ℝ) := by
  intro i
  have h : (L3287Hi i).toQ - (L3287Cq i).toQ ≤ (L3287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3287Ctx : NLCtx L3287Cert :=
  mkCtx L3287Cert L3287Hlo L3287Hhi L3287Hwlo L3287Hwhi

/-- **The packed terminal accepts `L3287`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3287Term : pCheckTerm L3287W L3287Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3287TermPos : ∀ x ∈ L3287Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3287Ctx) L3287W_le L3287W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3287Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3287Shape pshapes_len)
    L3287Shape hpos hfoldPS L3287Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3287Bank {x : Fin 6 → ℝ} (hx : x ∈ L3287Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3287TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3288 -/

def L3288Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3288Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3288Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3288Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3288Cert : NLICert6 := mkRad2Cert L3288Lo L3288Hi L3288Cq L3288Wq

def L3288W : Fin 6 → PInt := rad2W L3288Cert

theorem L3288W_le : ∀ i, (L3288Cert.wq i).toQ ≤ (L3288W i).toQ := rad2W_le _

theorem L3288W_nonneg : ∀ i, 0 ≤ (L3288Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3288Wq i).toQ := by fin_cases i <;> norm_num [L3288Wq, QR.toQ]
  exact h

theorem L3288Shape : L3288Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3288Hlo : ∀ i, ((L3288Lo i).toQ : ℝ) ≤ ((L3288Cq i).toQ : ℝ) := by
  intro i
  have h : (L3288Lo i).toQ ≤ (L3288Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3288Hhi : ∀ i, ((L3288Cq i).toQ : ℝ) ≤ ((L3288Hi i).toQ : ℝ) := by
  intro i
  have h : (L3288Cq i).toQ ≤ (L3288Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3288Hwlo : ∀ i, ((L3288Cq i).toQ : ℝ) - ((L3288Lo i).toQ : ℝ) ≤ ((L3288Wq i).toQ : ℝ) := by
  intro i
  have h : (L3288Cq i).toQ - (L3288Lo i).toQ ≤ (L3288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3288Hwhi : ∀ i, ((L3288Hi i).toQ : ℝ) - ((L3288Cq i).toQ : ℝ) ≤ ((L3288Wq i).toQ : ℝ) := by
  intro i
  have h : (L3288Hi i).toQ - (L3288Cq i).toQ ≤ (L3288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3288Ctx : NLCtx L3288Cert :=
  mkCtx L3288Cert L3288Hlo L3288Hhi L3288Hwlo L3288Hwhi

/-- **The packed terminal accepts `L3288`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3288Term : pCheckTerm L3288W L3288Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3288TermPos : ∀ x ∈ L3288Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3288Ctx) L3288W_le L3288W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3288Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3288Shape pshapes_len)
    L3288Shape hpos hfoldPS L3288Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3288Bank {x : Fin 6 → ℝ} (hx : x ∈ L3288Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3288TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3289 -/

def L3289Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3289Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3289Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3289Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3289Cert : NLICert6 := mkRad2Cert L3289Lo L3289Hi L3289Cq L3289Wq

def L3289W : Fin 6 → PInt := rad2W L3289Cert

theorem L3289W_le : ∀ i, (L3289Cert.wq i).toQ ≤ (L3289W i).toQ := rad2W_le _

theorem L3289W_nonneg : ∀ i, 0 ≤ (L3289Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3289Wq i).toQ := by fin_cases i <;> norm_num [L3289Wq, QR.toQ]
  exact h

theorem L3289Shape : L3289Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3289Hlo : ∀ i, ((L3289Lo i).toQ : ℝ) ≤ ((L3289Cq i).toQ : ℝ) := by
  intro i
  have h : (L3289Lo i).toQ ≤ (L3289Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3289Hhi : ∀ i, ((L3289Cq i).toQ : ℝ) ≤ ((L3289Hi i).toQ : ℝ) := by
  intro i
  have h : (L3289Cq i).toQ ≤ (L3289Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3289Hwlo : ∀ i, ((L3289Cq i).toQ : ℝ) - ((L3289Lo i).toQ : ℝ) ≤ ((L3289Wq i).toQ : ℝ) := by
  intro i
  have h : (L3289Cq i).toQ - (L3289Lo i).toQ ≤ (L3289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3289Hwhi : ∀ i, ((L3289Hi i).toQ : ℝ) - ((L3289Cq i).toQ : ℝ) ≤ ((L3289Wq i).toQ : ℝ) := by
  intro i
  have h : (L3289Hi i).toQ - (L3289Cq i).toQ ≤ (L3289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3289Ctx : NLCtx L3289Cert :=
  mkCtx L3289Cert L3289Hlo L3289Hhi L3289Hwlo L3289Hwhi

/-- **The packed terminal accepts `L3289`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3289Term : pCheckTerm L3289W L3289Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3289TermPos : ∀ x ∈ L3289Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3289Ctx) L3289W_le L3289W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3289Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3289Shape pshapes_len)
    L3289Shape hpos hfoldPS L3289Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3289Bank {x : Fin 6 → ℝ} (hx : x ∈ L3289Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3289TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3290 -/

def L3290Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3290Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3290Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3290Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3290Cert : NLICert6 := mkRad2Cert L3290Lo L3290Hi L3290Cq L3290Wq

def L3290W : Fin 6 → PInt := rad2W L3290Cert

theorem L3290W_le : ∀ i, (L3290Cert.wq i).toQ ≤ (L3290W i).toQ := rad2W_le _

theorem L3290W_nonneg : ∀ i, 0 ≤ (L3290Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3290Wq i).toQ := by fin_cases i <;> norm_num [L3290Wq, QR.toQ]
  exact h

theorem L3290Shape : L3290Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3290Hlo : ∀ i, ((L3290Lo i).toQ : ℝ) ≤ ((L3290Cq i).toQ : ℝ) := by
  intro i
  have h : (L3290Lo i).toQ ≤ (L3290Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3290Hhi : ∀ i, ((L3290Cq i).toQ : ℝ) ≤ ((L3290Hi i).toQ : ℝ) := by
  intro i
  have h : (L3290Cq i).toQ ≤ (L3290Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3290Hwlo : ∀ i, ((L3290Cq i).toQ : ℝ) - ((L3290Lo i).toQ : ℝ) ≤ ((L3290Wq i).toQ : ℝ) := by
  intro i
  have h : (L3290Cq i).toQ - (L3290Lo i).toQ ≤ (L3290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3290Hwhi : ∀ i, ((L3290Hi i).toQ : ℝ) - ((L3290Cq i).toQ : ℝ) ≤ ((L3290Wq i).toQ : ℝ) := by
  intro i
  have h : (L3290Hi i).toQ - (L3290Cq i).toQ ≤ (L3290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3290Ctx : NLCtx L3290Cert :=
  mkCtx L3290Cert L3290Hlo L3290Hhi L3290Hwlo L3290Hwhi

/-- **The packed terminal accepts `L3290`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3290Term : pCheckTerm L3290W L3290Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3290TermPos : ∀ x ∈ L3290Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3290Ctx) L3290W_le L3290W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3290Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3290Shape pshapes_len)
    L3290Shape hpos hfoldPS L3290Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3290Bank {x : Fin 6 → ℝ} (hx : x ∈ L3290Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3290TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3291 -/

def L3291Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3291Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3291Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3291Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3291Cert : NLICert6 := mkRad2Cert L3291Lo L3291Hi L3291Cq L3291Wq

def L3291W : Fin 6 → PInt := rad2W L3291Cert

theorem L3291W_le : ∀ i, (L3291Cert.wq i).toQ ≤ (L3291W i).toQ := rad2W_le _

theorem L3291W_nonneg : ∀ i, 0 ≤ (L3291Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3291Wq i).toQ := by fin_cases i <;> norm_num [L3291Wq, QR.toQ]
  exact h

theorem L3291Shape : L3291Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3291Hlo : ∀ i, ((L3291Lo i).toQ : ℝ) ≤ ((L3291Cq i).toQ : ℝ) := by
  intro i
  have h : (L3291Lo i).toQ ≤ (L3291Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3291Hhi : ∀ i, ((L3291Cq i).toQ : ℝ) ≤ ((L3291Hi i).toQ : ℝ) := by
  intro i
  have h : (L3291Cq i).toQ ≤ (L3291Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3291Hwlo : ∀ i, ((L3291Cq i).toQ : ℝ) - ((L3291Lo i).toQ : ℝ) ≤ ((L3291Wq i).toQ : ℝ) := by
  intro i
  have h : (L3291Cq i).toQ - (L3291Lo i).toQ ≤ (L3291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3291Hwhi : ∀ i, ((L3291Hi i).toQ : ℝ) - ((L3291Cq i).toQ : ℝ) ≤ ((L3291Wq i).toQ : ℝ) := by
  intro i
  have h : (L3291Hi i).toQ - (L3291Cq i).toQ ≤ (L3291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3291Ctx : NLCtx L3291Cert :=
  mkCtx L3291Cert L3291Hlo L3291Hhi L3291Hwlo L3291Hwhi

/-- **The packed terminal accepts `L3291`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3291Term : pCheckTerm L3291W L3291Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3291TermPos : ∀ x ∈ L3291Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3291Ctx) L3291W_le L3291W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3291Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3291Shape pshapes_len)
    L3291Shape hpos hfoldPS L3291Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3291Bank {x : Fin 6 → ℝ} (hx : x ∈ L3291Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3291TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3292 -/

def L3292Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3292Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3292Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3292Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3292Cert : NLICert6 := mkRad2Cert L3292Lo L3292Hi L3292Cq L3292Wq

def L3292W : Fin 6 → PInt := rad2W L3292Cert

theorem L3292W_le : ∀ i, (L3292Cert.wq i).toQ ≤ (L3292W i).toQ := rad2W_le _

theorem L3292W_nonneg : ∀ i, 0 ≤ (L3292Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3292Wq i).toQ := by fin_cases i <;> norm_num [L3292Wq, QR.toQ]
  exact h

theorem L3292Shape : L3292Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3292Hlo : ∀ i, ((L3292Lo i).toQ : ℝ) ≤ ((L3292Cq i).toQ : ℝ) := by
  intro i
  have h : (L3292Lo i).toQ ≤ (L3292Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3292Hhi : ∀ i, ((L3292Cq i).toQ : ℝ) ≤ ((L3292Hi i).toQ : ℝ) := by
  intro i
  have h : (L3292Cq i).toQ ≤ (L3292Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3292Hwlo : ∀ i, ((L3292Cq i).toQ : ℝ) - ((L3292Lo i).toQ : ℝ) ≤ ((L3292Wq i).toQ : ℝ) := by
  intro i
  have h : (L3292Cq i).toQ - (L3292Lo i).toQ ≤ (L3292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3292Hwhi : ∀ i, ((L3292Hi i).toQ : ℝ) - ((L3292Cq i).toQ : ℝ) ≤ ((L3292Wq i).toQ : ℝ) := by
  intro i
  have h : (L3292Hi i).toQ - (L3292Cq i).toQ ≤ (L3292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3292Ctx : NLCtx L3292Cert :=
  mkCtx L3292Cert L3292Hlo L3292Hhi L3292Hwlo L3292Hwhi

/-- **The packed terminal accepts `L3292`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3292Term : pCheckTerm L3292W L3292Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3292TermPos : ∀ x ∈ L3292Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3292Ctx) L3292W_le L3292W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3292Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3292Shape pshapes_len)
    L3292Shape hpos hfoldPS L3292Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3292Bank {x : Fin 6 → ℝ} (hx : x ∈ L3292Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3292TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3293 -/

def L3293Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3293Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3293Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3293Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3293Cert : NLICert6 := mkRad2Cert L3293Lo L3293Hi L3293Cq L3293Wq

def L3293W : Fin 6 → PInt := rad2W L3293Cert

theorem L3293W_le : ∀ i, (L3293Cert.wq i).toQ ≤ (L3293W i).toQ := rad2W_le _

theorem L3293W_nonneg : ∀ i, 0 ≤ (L3293Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3293Wq i).toQ := by fin_cases i <;> norm_num [L3293Wq, QR.toQ]
  exact h

theorem L3293Shape : L3293Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3293Hlo : ∀ i, ((L3293Lo i).toQ : ℝ) ≤ ((L3293Cq i).toQ : ℝ) := by
  intro i
  have h : (L3293Lo i).toQ ≤ (L3293Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3293Hhi : ∀ i, ((L3293Cq i).toQ : ℝ) ≤ ((L3293Hi i).toQ : ℝ) := by
  intro i
  have h : (L3293Cq i).toQ ≤ (L3293Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3293Hwlo : ∀ i, ((L3293Cq i).toQ : ℝ) - ((L3293Lo i).toQ : ℝ) ≤ ((L3293Wq i).toQ : ℝ) := by
  intro i
  have h : (L3293Cq i).toQ - (L3293Lo i).toQ ≤ (L3293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3293Hwhi : ∀ i, ((L3293Hi i).toQ : ℝ) - ((L3293Cq i).toQ : ℝ) ≤ ((L3293Wq i).toQ : ℝ) := by
  intro i
  have h : (L3293Hi i).toQ - (L3293Cq i).toQ ≤ (L3293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3293Ctx : NLCtx L3293Cert :=
  mkCtx L3293Cert L3293Hlo L3293Hhi L3293Hwlo L3293Hwhi

/-- **The packed terminal accepts `L3293`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3293Term : pCheckTerm L3293W L3293Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3293TermPos : ∀ x ∈ L3293Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3293Ctx) L3293W_le L3293W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3293Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3293Shape pshapes_len)
    L3293Shape hpos hfoldPS L3293Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3293Bank {x : Fin 6 → ℝ} (hx : x ∈ L3293Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3293TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3294 -/

def L3294Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3294Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3294Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3294Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3294Cert : NLICert6 := mkRad2Cert L3294Lo L3294Hi L3294Cq L3294Wq

def L3294W : Fin 6 → PInt := rad2W L3294Cert

theorem L3294W_le : ∀ i, (L3294Cert.wq i).toQ ≤ (L3294W i).toQ := rad2W_le _

theorem L3294W_nonneg : ∀ i, 0 ≤ (L3294Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3294Wq i).toQ := by fin_cases i <;> norm_num [L3294Wq, QR.toQ]
  exact h

theorem L3294Shape : L3294Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3294Hlo : ∀ i, ((L3294Lo i).toQ : ℝ) ≤ ((L3294Cq i).toQ : ℝ) := by
  intro i
  have h : (L3294Lo i).toQ ≤ (L3294Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3294Hhi : ∀ i, ((L3294Cq i).toQ : ℝ) ≤ ((L3294Hi i).toQ : ℝ) := by
  intro i
  have h : (L3294Cq i).toQ ≤ (L3294Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3294Hwlo : ∀ i, ((L3294Cq i).toQ : ℝ) - ((L3294Lo i).toQ : ℝ) ≤ ((L3294Wq i).toQ : ℝ) := by
  intro i
  have h : (L3294Cq i).toQ - (L3294Lo i).toQ ≤ (L3294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3294Hwhi : ∀ i, ((L3294Hi i).toQ : ℝ) - ((L3294Cq i).toQ : ℝ) ≤ ((L3294Wq i).toQ : ℝ) := by
  intro i
  have h : (L3294Hi i).toQ - (L3294Cq i).toQ ≤ (L3294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3294Ctx : NLCtx L3294Cert :=
  mkCtx L3294Cert L3294Hlo L3294Hhi L3294Hwlo L3294Hwhi

/-- **The packed terminal accepts `L3294`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3294Term : pCheckTerm L3294W L3294Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3294TermPos : ∀ x ∈ L3294Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3294Ctx) L3294W_le L3294W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3294Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3294Shape pshapes_len)
    L3294Shape hpos hfoldPS L3294Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3294Bank {x : Fin 6 → ℝ} (hx : x ∈ L3294Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3294TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3295 -/

def L3295Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3295Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3295Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3295Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3295Cert : NLICert6 := mkRad2Cert L3295Lo L3295Hi L3295Cq L3295Wq

def L3295W : Fin 6 → PInt := rad2W L3295Cert

theorem L3295W_le : ∀ i, (L3295Cert.wq i).toQ ≤ (L3295W i).toQ := rad2W_le _

theorem L3295W_nonneg : ∀ i, 0 ≤ (L3295Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3295Wq i).toQ := by fin_cases i <;> norm_num [L3295Wq, QR.toQ]
  exact h

theorem L3295Shape : L3295Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3295Hlo : ∀ i, ((L3295Lo i).toQ : ℝ) ≤ ((L3295Cq i).toQ : ℝ) := by
  intro i
  have h : (L3295Lo i).toQ ≤ (L3295Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3295Hhi : ∀ i, ((L3295Cq i).toQ : ℝ) ≤ ((L3295Hi i).toQ : ℝ) := by
  intro i
  have h : (L3295Cq i).toQ ≤ (L3295Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3295Hwlo : ∀ i, ((L3295Cq i).toQ : ℝ) - ((L3295Lo i).toQ : ℝ) ≤ ((L3295Wq i).toQ : ℝ) := by
  intro i
  have h : (L3295Cq i).toQ - (L3295Lo i).toQ ≤ (L3295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3295Hwhi : ∀ i, ((L3295Hi i).toQ : ℝ) - ((L3295Cq i).toQ : ℝ) ≤ ((L3295Wq i).toQ : ℝ) := by
  intro i
  have h : (L3295Hi i).toQ - (L3295Cq i).toQ ≤ (L3295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3295Ctx : NLCtx L3295Cert :=
  mkCtx L3295Cert L3295Hlo L3295Hhi L3295Hwlo L3295Hwhi

/-- **The packed terminal accepts `L3295`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3295Term : pCheckTerm L3295W L3295Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3295TermPos : ∀ x ∈ L3295Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3295Ctx) L3295W_le L3295W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3295Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3295Shape pshapes_len)
    L3295Shape hpos hfoldPS L3295Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3295Bank {x : Fin 6 → ℝ} (hx : x ∈ L3295Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3295TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
