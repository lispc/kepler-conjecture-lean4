/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_034 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0544 -/

def L0544Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0544Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0544Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0544Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0544Cert : NLICert6 := mkRad2Cert L0544Lo L0544Hi L0544Cq L0544Wq

def L0544W : Fin 6 → PInt := rad2W L0544Cert

theorem L0544W_le : ∀ i, (L0544Cert.wq i).toQ ≤ (L0544W i).toQ := rad2W_le _

theorem L0544W_nonneg : ∀ i, 0 ≤ (L0544Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0544Wq i).toQ := by fin_cases i <;> norm_num [L0544Wq, QR.toQ]
  exact h

theorem L0544Shape : L0544Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0544Hlo : ∀ i, ((L0544Lo i).toQ : ℝ) ≤ ((L0544Cq i).toQ : ℝ) := by
  intro i
  have h : (L0544Lo i).toQ ≤ (L0544Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0544Hhi : ∀ i, ((L0544Cq i).toQ : ℝ) ≤ ((L0544Hi i).toQ : ℝ) := by
  intro i
  have h : (L0544Cq i).toQ ≤ (L0544Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0544Hwlo : ∀ i, ((L0544Cq i).toQ : ℝ) - ((L0544Lo i).toQ : ℝ) ≤ ((L0544Wq i).toQ : ℝ) := by
  intro i
  have h : (L0544Cq i).toQ - (L0544Lo i).toQ ≤ (L0544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0544Hwhi : ∀ i, ((L0544Hi i).toQ : ℝ) - ((L0544Cq i).toQ : ℝ) ≤ ((L0544Wq i).toQ : ℝ) := by
  intro i
  have h : (L0544Hi i).toQ - (L0544Cq i).toQ ≤ (L0544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0544Ctx : NLCtx L0544Cert :=
  mkCtx L0544Cert L0544Hlo L0544Hhi L0544Hwlo L0544Hwhi

/-- **The packed terminal accepts `L0544`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0544Term : pCheckTerm L0544W L0544Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0544TermPos : ∀ x ∈ L0544Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0544Ctx) L0544W_le L0544W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0544Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0544Shape pshapes_len)
    L0544Shape hpos hfoldPS L0544Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0544Bank {x : Fin 6 → ℝ} (hx : x ∈ L0544Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0544TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0545 -/

def L0545Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0545Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0545Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0545Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0545Cert : NLICert6 := mkRad2Cert L0545Lo L0545Hi L0545Cq L0545Wq

def L0545W : Fin 6 → PInt := rad2W L0545Cert

theorem L0545W_le : ∀ i, (L0545Cert.wq i).toQ ≤ (L0545W i).toQ := rad2W_le _

theorem L0545W_nonneg : ∀ i, 0 ≤ (L0545Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0545Wq i).toQ := by fin_cases i <;> norm_num [L0545Wq, QR.toQ]
  exact h

theorem L0545Shape : L0545Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0545Hlo : ∀ i, ((L0545Lo i).toQ : ℝ) ≤ ((L0545Cq i).toQ : ℝ) := by
  intro i
  have h : (L0545Lo i).toQ ≤ (L0545Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0545Hhi : ∀ i, ((L0545Cq i).toQ : ℝ) ≤ ((L0545Hi i).toQ : ℝ) := by
  intro i
  have h : (L0545Cq i).toQ ≤ (L0545Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0545Hwlo : ∀ i, ((L0545Cq i).toQ : ℝ) - ((L0545Lo i).toQ : ℝ) ≤ ((L0545Wq i).toQ : ℝ) := by
  intro i
  have h : (L0545Cq i).toQ - (L0545Lo i).toQ ≤ (L0545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0545Hwhi : ∀ i, ((L0545Hi i).toQ : ℝ) - ((L0545Cq i).toQ : ℝ) ≤ ((L0545Wq i).toQ : ℝ) := by
  intro i
  have h : (L0545Hi i).toQ - (L0545Cq i).toQ ≤ (L0545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0545Ctx : NLCtx L0545Cert :=
  mkCtx L0545Cert L0545Hlo L0545Hhi L0545Hwlo L0545Hwhi

/-- **The packed terminal accepts `L0545`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0545Term : pCheckTerm L0545W L0545Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0545TermPos : ∀ x ∈ L0545Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0545Ctx) L0545W_le L0545W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0545Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0545Shape pshapes_len)
    L0545Shape hpos hfoldPS L0545Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0545Bank {x : Fin 6 → ℝ} (hx : x ∈ L0545Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0545TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0546 -/

def L0546Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0546Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0546Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0546Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0546Cert : NLICert6 := mkRad2Cert L0546Lo L0546Hi L0546Cq L0546Wq

def L0546W : Fin 6 → PInt := rad2W L0546Cert

theorem L0546W_le : ∀ i, (L0546Cert.wq i).toQ ≤ (L0546W i).toQ := rad2W_le _

theorem L0546W_nonneg : ∀ i, 0 ≤ (L0546Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0546Wq i).toQ := by fin_cases i <;> norm_num [L0546Wq, QR.toQ]
  exact h

theorem L0546Shape : L0546Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0546Hlo : ∀ i, ((L0546Lo i).toQ : ℝ) ≤ ((L0546Cq i).toQ : ℝ) := by
  intro i
  have h : (L0546Lo i).toQ ≤ (L0546Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0546Hhi : ∀ i, ((L0546Cq i).toQ : ℝ) ≤ ((L0546Hi i).toQ : ℝ) := by
  intro i
  have h : (L0546Cq i).toQ ≤ (L0546Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0546Hwlo : ∀ i, ((L0546Cq i).toQ : ℝ) - ((L0546Lo i).toQ : ℝ) ≤ ((L0546Wq i).toQ : ℝ) := by
  intro i
  have h : (L0546Cq i).toQ - (L0546Lo i).toQ ≤ (L0546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0546Hwhi : ∀ i, ((L0546Hi i).toQ : ℝ) - ((L0546Cq i).toQ : ℝ) ≤ ((L0546Wq i).toQ : ℝ) := by
  intro i
  have h : (L0546Hi i).toQ - (L0546Cq i).toQ ≤ (L0546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0546Ctx : NLCtx L0546Cert :=
  mkCtx L0546Cert L0546Hlo L0546Hhi L0546Hwlo L0546Hwhi

/-- **The packed terminal accepts `L0546`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0546Term : pCheckTerm L0546W L0546Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0546TermPos : ∀ x ∈ L0546Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0546Ctx) L0546W_le L0546W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0546Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0546Shape pshapes_len)
    L0546Shape hpos hfoldPS L0546Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0546Bank {x : Fin 6 → ℝ} (hx : x ∈ L0546Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0546TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0547 -/

def L0547Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0547Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0547Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0547Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0547Cert : NLICert6 := mkRad2Cert L0547Lo L0547Hi L0547Cq L0547Wq

def L0547W : Fin 6 → PInt := rad2W L0547Cert

theorem L0547W_le : ∀ i, (L0547Cert.wq i).toQ ≤ (L0547W i).toQ := rad2W_le _

theorem L0547W_nonneg : ∀ i, 0 ≤ (L0547Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0547Wq i).toQ := by fin_cases i <;> norm_num [L0547Wq, QR.toQ]
  exact h

theorem L0547Shape : L0547Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0547Hlo : ∀ i, ((L0547Lo i).toQ : ℝ) ≤ ((L0547Cq i).toQ : ℝ) := by
  intro i
  have h : (L0547Lo i).toQ ≤ (L0547Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0547Hhi : ∀ i, ((L0547Cq i).toQ : ℝ) ≤ ((L0547Hi i).toQ : ℝ) := by
  intro i
  have h : (L0547Cq i).toQ ≤ (L0547Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0547Hwlo : ∀ i, ((L0547Cq i).toQ : ℝ) - ((L0547Lo i).toQ : ℝ) ≤ ((L0547Wq i).toQ : ℝ) := by
  intro i
  have h : (L0547Cq i).toQ - (L0547Lo i).toQ ≤ (L0547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0547Hwhi : ∀ i, ((L0547Hi i).toQ : ℝ) - ((L0547Cq i).toQ : ℝ) ≤ ((L0547Wq i).toQ : ℝ) := by
  intro i
  have h : (L0547Hi i).toQ - (L0547Cq i).toQ ≤ (L0547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0547Ctx : NLCtx L0547Cert :=
  mkCtx L0547Cert L0547Hlo L0547Hhi L0547Hwlo L0547Hwhi

/-- **The packed terminal accepts `L0547`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0547Term : pCheckTerm L0547W L0547Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0547TermPos : ∀ x ∈ L0547Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0547Ctx) L0547W_le L0547W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0547Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0547Shape pshapes_len)
    L0547Shape hpos hfoldPS L0547Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0547Bank {x : Fin 6 → ℝ} (hx : x ∈ L0547Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0547TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0548 -/

def L0548Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0548Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0548Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0548Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0548Cert : NLICert6 := mkRad2Cert L0548Lo L0548Hi L0548Cq L0548Wq

def L0548W : Fin 6 → PInt := rad2W L0548Cert

theorem L0548W_le : ∀ i, (L0548Cert.wq i).toQ ≤ (L0548W i).toQ := rad2W_le _

theorem L0548W_nonneg : ∀ i, 0 ≤ (L0548Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0548Wq i).toQ := by fin_cases i <;> norm_num [L0548Wq, QR.toQ]
  exact h

theorem L0548Shape : L0548Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0548Hlo : ∀ i, ((L0548Lo i).toQ : ℝ) ≤ ((L0548Cq i).toQ : ℝ) := by
  intro i
  have h : (L0548Lo i).toQ ≤ (L0548Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0548Hhi : ∀ i, ((L0548Cq i).toQ : ℝ) ≤ ((L0548Hi i).toQ : ℝ) := by
  intro i
  have h : (L0548Cq i).toQ ≤ (L0548Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0548Hwlo : ∀ i, ((L0548Cq i).toQ : ℝ) - ((L0548Lo i).toQ : ℝ) ≤ ((L0548Wq i).toQ : ℝ) := by
  intro i
  have h : (L0548Cq i).toQ - (L0548Lo i).toQ ≤ (L0548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0548Hwhi : ∀ i, ((L0548Hi i).toQ : ℝ) - ((L0548Cq i).toQ : ℝ) ≤ ((L0548Wq i).toQ : ℝ) := by
  intro i
  have h : (L0548Hi i).toQ - (L0548Cq i).toQ ≤ (L0548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0548Ctx : NLCtx L0548Cert :=
  mkCtx L0548Cert L0548Hlo L0548Hhi L0548Hwlo L0548Hwhi

/-- **The packed terminal accepts `L0548`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0548Term : pCheckTerm L0548W L0548Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0548TermPos : ∀ x ∈ L0548Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0548Ctx) L0548W_le L0548W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0548Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0548Shape pshapes_len)
    L0548Shape hpos hfoldPS L0548Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0548Bank {x : Fin 6 → ℝ} (hx : x ∈ L0548Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0548TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0549 -/

def L0549Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0549Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0549Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0549Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0549Cert : NLICert6 := mkRad2Cert L0549Lo L0549Hi L0549Cq L0549Wq

def L0549W : Fin 6 → PInt := rad2W L0549Cert

theorem L0549W_le : ∀ i, (L0549Cert.wq i).toQ ≤ (L0549W i).toQ := rad2W_le _

theorem L0549W_nonneg : ∀ i, 0 ≤ (L0549Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0549Wq i).toQ := by fin_cases i <;> norm_num [L0549Wq, QR.toQ]
  exact h

theorem L0549Shape : L0549Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0549Hlo : ∀ i, ((L0549Lo i).toQ : ℝ) ≤ ((L0549Cq i).toQ : ℝ) := by
  intro i
  have h : (L0549Lo i).toQ ≤ (L0549Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0549Hhi : ∀ i, ((L0549Cq i).toQ : ℝ) ≤ ((L0549Hi i).toQ : ℝ) := by
  intro i
  have h : (L0549Cq i).toQ ≤ (L0549Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0549Hwlo : ∀ i, ((L0549Cq i).toQ : ℝ) - ((L0549Lo i).toQ : ℝ) ≤ ((L0549Wq i).toQ : ℝ) := by
  intro i
  have h : (L0549Cq i).toQ - (L0549Lo i).toQ ≤ (L0549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0549Hwhi : ∀ i, ((L0549Hi i).toQ : ℝ) - ((L0549Cq i).toQ : ℝ) ≤ ((L0549Wq i).toQ : ℝ) := by
  intro i
  have h : (L0549Hi i).toQ - (L0549Cq i).toQ ≤ (L0549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0549Ctx : NLCtx L0549Cert :=
  mkCtx L0549Cert L0549Hlo L0549Hhi L0549Hwlo L0549Hwhi

/-- **The packed terminal accepts `L0549`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0549Term : pCheckTerm L0549W L0549Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0549TermPos : ∀ x ∈ L0549Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0549Ctx) L0549W_le L0549W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0549Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0549Shape pshapes_len)
    L0549Shape hpos hfoldPS L0549Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0549Bank {x : Fin 6 → ℝ} (hx : x ∈ L0549Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0549TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0550 -/

def L0550Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0550Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0550Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0550Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0550Cert : NLICert6 := mkRad2Cert L0550Lo L0550Hi L0550Cq L0550Wq

def L0550W : Fin 6 → PInt := rad2W L0550Cert

theorem L0550W_le : ∀ i, (L0550Cert.wq i).toQ ≤ (L0550W i).toQ := rad2W_le _

theorem L0550W_nonneg : ∀ i, 0 ≤ (L0550Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0550Wq i).toQ := by fin_cases i <;> norm_num [L0550Wq, QR.toQ]
  exact h

theorem L0550Shape : L0550Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0550Hlo : ∀ i, ((L0550Lo i).toQ : ℝ) ≤ ((L0550Cq i).toQ : ℝ) := by
  intro i
  have h : (L0550Lo i).toQ ≤ (L0550Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0550Hhi : ∀ i, ((L0550Cq i).toQ : ℝ) ≤ ((L0550Hi i).toQ : ℝ) := by
  intro i
  have h : (L0550Cq i).toQ ≤ (L0550Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0550Hwlo : ∀ i, ((L0550Cq i).toQ : ℝ) - ((L0550Lo i).toQ : ℝ) ≤ ((L0550Wq i).toQ : ℝ) := by
  intro i
  have h : (L0550Cq i).toQ - (L0550Lo i).toQ ≤ (L0550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0550Hwhi : ∀ i, ((L0550Hi i).toQ : ℝ) - ((L0550Cq i).toQ : ℝ) ≤ ((L0550Wq i).toQ : ℝ) := by
  intro i
  have h : (L0550Hi i).toQ - (L0550Cq i).toQ ≤ (L0550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0550Ctx : NLCtx L0550Cert :=
  mkCtx L0550Cert L0550Hlo L0550Hhi L0550Hwlo L0550Hwhi

/-- **The packed terminal accepts `L0550`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0550Term : pCheckTerm L0550W L0550Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0550TermPos : ∀ x ∈ L0550Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0550Ctx) L0550W_le L0550W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0550Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0550Shape pshapes_len)
    L0550Shape hpos hfoldPS L0550Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0550Bank {x : Fin 6 → ℝ} (hx : x ∈ L0550Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0550TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0551 -/

def L0551Lo : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0551Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0551Cq : Fin 6 → QR := ![⟨(84451 : Int), 31999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0551Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0551Cert : NLICert6 := mkRad2Cert L0551Lo L0551Hi L0551Cq L0551Wq

def L0551W : Fin 6 → PInt := rad2W L0551Cert

theorem L0551W_le : ∀ i, (L0551Cert.wq i).toQ ≤ (L0551W i).toQ := rad2W_le _

theorem L0551W_nonneg : ∀ i, 0 ≤ (L0551Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0551Wq i).toQ := by fin_cases i <;> norm_num [L0551Wq, QR.toQ]
  exact h

theorem L0551Shape : L0551Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0551Hlo : ∀ i, ((L0551Lo i).toQ : ℝ) ≤ ((L0551Cq i).toQ : ℝ) := by
  intro i
  have h : (L0551Lo i).toQ ≤ (L0551Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0551Hhi : ∀ i, ((L0551Cq i).toQ : ℝ) ≤ ((L0551Hi i).toQ : ℝ) := by
  intro i
  have h : (L0551Cq i).toQ ≤ (L0551Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0551Hwlo : ∀ i, ((L0551Cq i).toQ : ℝ) - ((L0551Lo i).toQ : ℝ) ≤ ((L0551Wq i).toQ : ℝ) := by
  intro i
  have h : (L0551Cq i).toQ - (L0551Lo i).toQ ≤ (L0551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0551Hwhi : ∀ i, ((L0551Hi i).toQ : ℝ) - ((L0551Cq i).toQ : ℝ) ≤ ((L0551Wq i).toQ : ℝ) := by
  intro i
  have h : (L0551Hi i).toQ - (L0551Cq i).toQ ≤ (L0551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0551Ctx : NLCtx L0551Cert :=
  mkCtx L0551Cert L0551Hlo L0551Hhi L0551Hwlo L0551Hwhi

/-- **The packed terminal accepts `L0551`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0551Term : pCheckTerm L0551W L0551Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0551TermPos : ∀ x ∈ L0551Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0551Ctx) L0551W_le L0551W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0551Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0551Shape pshapes_len)
    L0551Shape hpos hfoldPS L0551Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0551Bank {x : Fin 6 → ℝ} (hx : x ∈ L0551Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0551TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0552 -/

def L0552Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0552Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0552Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0552Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0552Cert : NLICert6 := mkRad2Cert L0552Lo L0552Hi L0552Cq L0552Wq

def L0552W : Fin 6 → PInt := rad2W L0552Cert

theorem L0552W_le : ∀ i, (L0552Cert.wq i).toQ ≤ (L0552W i).toQ := rad2W_le _

theorem L0552W_nonneg : ∀ i, 0 ≤ (L0552Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0552Wq i).toQ := by fin_cases i <;> norm_num [L0552Wq, QR.toQ]
  exact h

theorem L0552Shape : L0552Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0552Hlo : ∀ i, ((L0552Lo i).toQ : ℝ) ≤ ((L0552Cq i).toQ : ℝ) := by
  intro i
  have h : (L0552Lo i).toQ ≤ (L0552Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0552Hhi : ∀ i, ((L0552Cq i).toQ : ℝ) ≤ ((L0552Hi i).toQ : ℝ) := by
  intro i
  have h : (L0552Cq i).toQ ≤ (L0552Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0552Hwlo : ∀ i, ((L0552Cq i).toQ : ℝ) - ((L0552Lo i).toQ : ℝ) ≤ ((L0552Wq i).toQ : ℝ) := by
  intro i
  have h : (L0552Cq i).toQ - (L0552Lo i).toQ ≤ (L0552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0552Hwhi : ∀ i, ((L0552Hi i).toQ : ℝ) - ((L0552Cq i).toQ : ℝ) ≤ ((L0552Wq i).toQ : ℝ) := by
  intro i
  have h : (L0552Hi i).toQ - (L0552Cq i).toQ ≤ (L0552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0552Ctx : NLCtx L0552Cert :=
  mkCtx L0552Cert L0552Hlo L0552Hhi L0552Hwlo L0552Hwhi

/-- **The packed terminal accepts `L0552`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0552Term : pCheckTerm L0552W L0552Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0552TermPos : ∀ x ∈ L0552Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0552Ctx) L0552W_le L0552W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0552Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0552Shape pshapes_len)
    L0552Shape hpos hfoldPS L0552Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0552Bank {x : Fin 6 → ℝ} (hx : x ∈ L0552Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0552TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0553 -/

def L0553Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0553Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0553Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0553Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0553Cert : NLICert6 := mkRad2Cert L0553Lo L0553Hi L0553Cq L0553Wq

def L0553W : Fin 6 → PInt := rad2W L0553Cert

theorem L0553W_le : ∀ i, (L0553Cert.wq i).toQ ≤ (L0553W i).toQ := rad2W_le _

theorem L0553W_nonneg : ∀ i, 0 ≤ (L0553Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0553Wq i).toQ := by fin_cases i <;> norm_num [L0553Wq, QR.toQ]
  exact h

theorem L0553Shape : L0553Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0553Hlo : ∀ i, ((L0553Lo i).toQ : ℝ) ≤ ((L0553Cq i).toQ : ℝ) := by
  intro i
  have h : (L0553Lo i).toQ ≤ (L0553Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0553Hhi : ∀ i, ((L0553Cq i).toQ : ℝ) ≤ ((L0553Hi i).toQ : ℝ) := by
  intro i
  have h : (L0553Cq i).toQ ≤ (L0553Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0553Hwlo : ∀ i, ((L0553Cq i).toQ : ℝ) - ((L0553Lo i).toQ : ℝ) ≤ ((L0553Wq i).toQ : ℝ) := by
  intro i
  have h : (L0553Cq i).toQ - (L0553Lo i).toQ ≤ (L0553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0553Hwhi : ∀ i, ((L0553Hi i).toQ : ℝ) - ((L0553Cq i).toQ : ℝ) ≤ ((L0553Wq i).toQ : ℝ) := by
  intro i
  have h : (L0553Hi i).toQ - (L0553Cq i).toQ ≤ (L0553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0553Ctx : NLCtx L0553Cert :=
  mkCtx L0553Cert L0553Hlo L0553Hhi L0553Hwlo L0553Hwhi

/-- **The packed terminal accepts `L0553`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0553Term : pCheckTerm L0553W L0553Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0553TermPos : ∀ x ∈ L0553Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0553Ctx) L0553W_le L0553W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0553Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0553Shape pshapes_len)
    L0553Shape hpos hfoldPS L0553Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0553Bank {x : Fin 6 → ℝ} (hx : x ∈ L0553Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0553TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0554 -/

def L0554Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0554Hi : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0554Cq : Fin 6 → QR := ![⟨(411017 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0554Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0554Cert : NLICert6 := mkRad2Cert L0554Lo L0554Hi L0554Cq L0554Wq

def L0554W : Fin 6 → PInt := rad2W L0554Cert

theorem L0554W_le : ∀ i, (L0554Cert.wq i).toQ ≤ (L0554W i).toQ := rad2W_le _

theorem L0554W_nonneg : ∀ i, 0 ≤ (L0554Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0554Wq i).toQ := by fin_cases i <;> norm_num [L0554Wq, QR.toQ]
  exact h

theorem L0554Shape : L0554Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0554Hlo : ∀ i, ((L0554Lo i).toQ : ℝ) ≤ ((L0554Cq i).toQ : ℝ) := by
  intro i
  have h : (L0554Lo i).toQ ≤ (L0554Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0554Hhi : ∀ i, ((L0554Cq i).toQ : ℝ) ≤ ((L0554Hi i).toQ : ℝ) := by
  intro i
  have h : (L0554Cq i).toQ ≤ (L0554Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0554Hwlo : ∀ i, ((L0554Cq i).toQ : ℝ) - ((L0554Lo i).toQ : ℝ) ≤ ((L0554Wq i).toQ : ℝ) := by
  intro i
  have h : (L0554Cq i).toQ - (L0554Lo i).toQ ≤ (L0554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0554Hwhi : ∀ i, ((L0554Hi i).toQ : ℝ) - ((L0554Cq i).toQ : ℝ) ≤ ((L0554Wq i).toQ : ℝ) := by
  intro i
  have h : (L0554Hi i).toQ - (L0554Cq i).toQ ≤ (L0554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0554Ctx : NLCtx L0554Cert :=
  mkCtx L0554Cert L0554Hlo L0554Hhi L0554Hwlo L0554Hwhi

/-- **The packed terminal accepts `L0554`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0554Term : pCheckTerm L0554W L0554Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0554TermPos : ∀ x ∈ L0554Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0554Ctx) L0554W_le L0554W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0554Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0554Shape pshapes_len)
    L0554Shape hpos hfoldPS L0554Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0554Bank {x : Fin 6 → ℝ} (hx : x ∈ L0554Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0554TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0555 -/

def L0555Lo : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0555Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0555Cq : Fin 6 → QR := ![⟨(414763 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0555Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0555Cert : NLICert6 := mkRad2Cert L0555Lo L0555Hi L0555Cq L0555Wq

def L0555W : Fin 6 → PInt := rad2W L0555Cert

theorem L0555W_le : ∀ i, (L0555Cert.wq i).toQ ≤ (L0555W i).toQ := rad2W_le _

theorem L0555W_nonneg : ∀ i, 0 ≤ (L0555Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0555Wq i).toQ := by fin_cases i <;> norm_num [L0555Wq, QR.toQ]
  exact h

theorem L0555Shape : L0555Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0555Hlo : ∀ i, ((L0555Lo i).toQ : ℝ) ≤ ((L0555Cq i).toQ : ℝ) := by
  intro i
  have h : (L0555Lo i).toQ ≤ (L0555Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0555Hhi : ∀ i, ((L0555Cq i).toQ : ℝ) ≤ ((L0555Hi i).toQ : ℝ) := by
  intro i
  have h : (L0555Cq i).toQ ≤ (L0555Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0555Hwlo : ∀ i, ((L0555Cq i).toQ : ℝ) - ((L0555Lo i).toQ : ℝ) ≤ ((L0555Wq i).toQ : ℝ) := by
  intro i
  have h : (L0555Cq i).toQ - (L0555Lo i).toQ ≤ (L0555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0555Hwhi : ∀ i, ((L0555Hi i).toQ : ℝ) - ((L0555Cq i).toQ : ℝ) ≤ ((L0555Wq i).toQ : ℝ) := by
  intro i
  have h : (L0555Hi i).toQ - (L0555Cq i).toQ ≤ (L0555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0555Ctx : NLCtx L0555Cert :=
  mkCtx L0555Cert L0555Hlo L0555Hhi L0555Hwlo L0555Hwhi

/-- **The packed terminal accepts `L0555`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0555Term : pCheckTerm L0555W L0555Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0555TermPos : ∀ x ∈ L0555Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0555Ctx) L0555W_le L0555W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0555Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0555Shape pshapes_len)
    L0555Shape hpos hfoldPS L0555Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0555Bank {x : Fin 6 → ℝ} (hx : x ∈ L0555Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0555TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0556 -/

def L0556Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0556Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0556Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0556Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0556Cert : NLICert6 := mkRad2Cert L0556Lo L0556Hi L0556Cq L0556Wq

def L0556W : Fin 6 → PInt := rad2W L0556Cert

theorem L0556W_le : ∀ i, (L0556Cert.wq i).toQ ≤ (L0556W i).toQ := rad2W_le _

theorem L0556W_nonneg : ∀ i, 0 ≤ (L0556Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0556Wq i).toQ := by fin_cases i <;> norm_num [L0556Wq, QR.toQ]
  exact h

theorem L0556Shape : L0556Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0556Hlo : ∀ i, ((L0556Lo i).toQ : ℝ) ≤ ((L0556Cq i).toQ : ℝ) := by
  intro i
  have h : (L0556Lo i).toQ ≤ (L0556Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0556Hhi : ∀ i, ((L0556Cq i).toQ : ℝ) ≤ ((L0556Hi i).toQ : ℝ) := by
  intro i
  have h : (L0556Cq i).toQ ≤ (L0556Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0556Hwlo : ∀ i, ((L0556Cq i).toQ : ℝ) - ((L0556Lo i).toQ : ℝ) ≤ ((L0556Wq i).toQ : ℝ) := by
  intro i
  have h : (L0556Cq i).toQ - (L0556Lo i).toQ ≤ (L0556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0556Hwhi : ∀ i, ((L0556Hi i).toQ : ℝ) - ((L0556Cq i).toQ : ℝ) ≤ ((L0556Wq i).toQ : ℝ) := by
  intro i
  have h : (L0556Hi i).toQ - (L0556Cq i).toQ ≤ (L0556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0556Ctx : NLCtx L0556Cert :=
  mkCtx L0556Cert L0556Hlo L0556Hhi L0556Hwlo L0556Hwhi

/-- **The packed terminal accepts `L0556`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0556Term : pCheckTerm L0556W L0556Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0556TermPos : ∀ x ∈ L0556Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0556Ctx) L0556W_le L0556W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0556Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0556Shape pshapes_len)
    L0556Shape hpos hfoldPS L0556Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0556Bank {x : Fin 6 → ℝ} (hx : x ∈ L0556Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0556TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0557 -/

def L0557Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0557Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0557Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0557Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0557Cert : NLICert6 := mkRad2Cert L0557Lo L0557Hi L0557Cq L0557Wq

def L0557W : Fin 6 → PInt := rad2W L0557Cert

theorem L0557W_le : ∀ i, (L0557Cert.wq i).toQ ≤ (L0557W i).toQ := rad2W_le _

theorem L0557W_nonneg : ∀ i, 0 ≤ (L0557Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0557Wq i).toQ := by fin_cases i <;> norm_num [L0557Wq, QR.toQ]
  exact h

theorem L0557Shape : L0557Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0557Hlo : ∀ i, ((L0557Lo i).toQ : ℝ) ≤ ((L0557Cq i).toQ : ℝ) := by
  intro i
  have h : (L0557Lo i).toQ ≤ (L0557Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0557Hhi : ∀ i, ((L0557Cq i).toQ : ℝ) ≤ ((L0557Hi i).toQ : ℝ) := by
  intro i
  have h : (L0557Cq i).toQ ≤ (L0557Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0557Hwlo : ∀ i, ((L0557Cq i).toQ : ℝ) - ((L0557Lo i).toQ : ℝ) ≤ ((L0557Wq i).toQ : ℝ) := by
  intro i
  have h : (L0557Cq i).toQ - (L0557Lo i).toQ ≤ (L0557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0557Hwhi : ∀ i, ((L0557Hi i).toQ : ℝ) - ((L0557Cq i).toQ : ℝ) ≤ ((L0557Wq i).toQ : ℝ) := by
  intro i
  have h : (L0557Hi i).toQ - (L0557Cq i).toQ ≤ (L0557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0557Ctx : NLCtx L0557Cert :=
  mkCtx L0557Cert L0557Hlo L0557Hhi L0557Hwlo L0557Hwhi

/-- **The packed terminal accepts `L0557`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0557Term : pCheckTerm L0557W L0557Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0557TermPos : ∀ x ∈ L0557Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0557Ctx) L0557W_le L0557W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0557Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0557Shape pshapes_len)
    L0557Shape hpos hfoldPS L0557Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0557Bank {x : Fin 6 → ℝ} (hx : x ∈ L0557Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0557TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0558 -/

def L0558Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0558Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0558Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0558Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0558Cert : NLICert6 := mkRad2Cert L0558Lo L0558Hi L0558Cq L0558Wq

def L0558W : Fin 6 → PInt := rad2W L0558Cert

theorem L0558W_le : ∀ i, (L0558Cert.wq i).toQ ≤ (L0558W i).toQ := rad2W_le _

theorem L0558W_nonneg : ∀ i, 0 ≤ (L0558Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0558Wq i).toQ := by fin_cases i <;> norm_num [L0558Wq, QR.toQ]
  exact h

theorem L0558Shape : L0558Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0558Hlo : ∀ i, ((L0558Lo i).toQ : ℝ) ≤ ((L0558Cq i).toQ : ℝ) := by
  intro i
  have h : (L0558Lo i).toQ ≤ (L0558Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0558Hhi : ∀ i, ((L0558Cq i).toQ : ℝ) ≤ ((L0558Hi i).toQ : ℝ) := by
  intro i
  have h : (L0558Cq i).toQ ≤ (L0558Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0558Hwlo : ∀ i, ((L0558Cq i).toQ : ℝ) - ((L0558Lo i).toQ : ℝ) ≤ ((L0558Wq i).toQ : ℝ) := by
  intro i
  have h : (L0558Cq i).toQ - (L0558Lo i).toQ ≤ (L0558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0558Hwhi : ∀ i, ((L0558Hi i).toQ : ℝ) - ((L0558Cq i).toQ : ℝ) ≤ ((L0558Wq i).toQ : ℝ) := by
  intro i
  have h : (L0558Hi i).toQ - (L0558Cq i).toQ ≤ (L0558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0558Ctx : NLCtx L0558Cert :=
  mkCtx L0558Cert L0558Hlo L0558Hhi L0558Hwlo L0558Hwhi

/-- **The packed terminal accepts `L0558`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0558Term : pCheckTerm L0558W L0558Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0558TermPos : ∀ x ∈ L0558Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0558Ctx) L0558W_le L0558W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0558Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0558Shape pshapes_len)
    L0558Shape hpos hfoldPS L0558Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0558Bank {x : Fin 6 → ℝ} (hx : x ∈ L0558Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0558TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0559 -/

def L0559Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0559Hi : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0559Cq : Fin 6 → QR := ![⟨(418509 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0559Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0559Cert : NLICert6 := mkRad2Cert L0559Lo L0559Hi L0559Cq L0559Wq

def L0559W : Fin 6 → PInt := rad2W L0559Cert

theorem L0559W_le : ∀ i, (L0559Cert.wq i).toQ ≤ (L0559W i).toQ := rad2W_le _

theorem L0559W_nonneg : ∀ i, 0 ≤ (L0559Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0559Wq i).toQ := by fin_cases i <;> norm_num [L0559Wq, QR.toQ]
  exact h

theorem L0559Shape : L0559Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0559Hlo : ∀ i, ((L0559Lo i).toQ : ℝ) ≤ ((L0559Cq i).toQ : ℝ) := by
  intro i
  have h : (L0559Lo i).toQ ≤ (L0559Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0559Hhi : ∀ i, ((L0559Cq i).toQ : ℝ) ≤ ((L0559Hi i).toQ : ℝ) := by
  intro i
  have h : (L0559Cq i).toQ ≤ (L0559Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0559Hwlo : ∀ i, ((L0559Cq i).toQ : ℝ) - ((L0559Lo i).toQ : ℝ) ≤ ((L0559Wq i).toQ : ℝ) := by
  intro i
  have h : (L0559Cq i).toQ - (L0559Lo i).toQ ≤ (L0559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0559Hwhi : ∀ i, ((L0559Hi i).toQ : ℝ) - ((L0559Cq i).toQ : ℝ) ≤ ((L0559Wq i).toQ : ℝ) := by
  intro i
  have h : (L0559Hi i).toQ - (L0559Cq i).toQ ≤ (L0559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0559Ctx : NLCtx L0559Cert :=
  mkCtx L0559Cert L0559Hlo L0559Hhi L0559Hwlo L0559Hwhi

/-- **The packed terminal accepts `L0559`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0559Term : pCheckTerm L0559W L0559Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0559TermPos : ∀ x ∈ L0559Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0559Ctx) L0559W_le L0559W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0559Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0559Shape pshapes_len)
    L0559Shape hpos hfoldPS L0559Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0559Bank {x : Fin 6 → ℝ} (hx : x ∈ L0559Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0559TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
