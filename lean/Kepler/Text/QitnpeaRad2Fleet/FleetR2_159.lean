/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_159 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2544 -/

def L2544Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2544Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2544Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2544Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2544Cert : NLICert6 := mkRad2Cert L2544Lo L2544Hi L2544Cq L2544Wq

def L2544W : Fin 6 → PInt := rad2W L2544Cert

theorem L2544W_le : ∀ i, (L2544Cert.wq i).toQ ≤ (L2544W i).toQ := rad2W_le _

theorem L2544W_nonneg : ∀ i, 0 ≤ (L2544Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2544Wq i).toQ := by fin_cases i <;> norm_num [L2544Wq, QR.toQ]
  exact h

theorem L2544Shape : L2544Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2544Hlo : ∀ i, ((L2544Lo i).toQ : ℝ) ≤ ((L2544Cq i).toQ : ℝ) := by
  intro i
  have h : (L2544Lo i).toQ ≤ (L2544Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2544Hhi : ∀ i, ((L2544Cq i).toQ : ℝ) ≤ ((L2544Hi i).toQ : ℝ) := by
  intro i
  have h : (L2544Cq i).toQ ≤ (L2544Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2544Hwlo : ∀ i, ((L2544Cq i).toQ : ℝ) - ((L2544Lo i).toQ : ℝ) ≤ ((L2544Wq i).toQ : ℝ) := by
  intro i
  have h : (L2544Cq i).toQ - (L2544Lo i).toQ ≤ (L2544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2544Hwhi : ∀ i, ((L2544Hi i).toQ : ℝ) - ((L2544Cq i).toQ : ℝ) ≤ ((L2544Wq i).toQ : ℝ) := by
  intro i
  have h : (L2544Hi i).toQ - (L2544Cq i).toQ ≤ (L2544Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2544Ctx : NLCtx L2544Cert :=
  mkCtx L2544Cert L2544Hlo L2544Hhi L2544Hwlo L2544Hwhi

/-- **The packed terminal accepts `L2544`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2544Term : pCheckTerm L2544W L2544Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2544TermPos : ∀ x ∈ L2544Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2544Ctx) L2544W_le L2544W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2544Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2544Shape pshapes_len)
    L2544Shape hpos hfoldPS L2544Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2544Bank {x : Fin 6 → ℝ} (hx : x ∈ L2544Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2544TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2545 -/

def L2545Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2545Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2545Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2545Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2545Cert : NLICert6 := mkRad2Cert L2545Lo L2545Hi L2545Cq L2545Wq

def L2545W : Fin 6 → PInt := rad2W L2545Cert

theorem L2545W_le : ∀ i, (L2545Cert.wq i).toQ ≤ (L2545W i).toQ := rad2W_le _

theorem L2545W_nonneg : ∀ i, 0 ≤ (L2545Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2545Wq i).toQ := by fin_cases i <;> norm_num [L2545Wq, QR.toQ]
  exact h

theorem L2545Shape : L2545Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2545Hlo : ∀ i, ((L2545Lo i).toQ : ℝ) ≤ ((L2545Cq i).toQ : ℝ) := by
  intro i
  have h : (L2545Lo i).toQ ≤ (L2545Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2545Hhi : ∀ i, ((L2545Cq i).toQ : ℝ) ≤ ((L2545Hi i).toQ : ℝ) := by
  intro i
  have h : (L2545Cq i).toQ ≤ (L2545Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2545Hwlo : ∀ i, ((L2545Cq i).toQ : ℝ) - ((L2545Lo i).toQ : ℝ) ≤ ((L2545Wq i).toQ : ℝ) := by
  intro i
  have h : (L2545Cq i).toQ - (L2545Lo i).toQ ≤ (L2545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2545Hwhi : ∀ i, ((L2545Hi i).toQ : ℝ) - ((L2545Cq i).toQ : ℝ) ≤ ((L2545Wq i).toQ : ℝ) := by
  intro i
  have h : (L2545Hi i).toQ - (L2545Cq i).toQ ≤ (L2545Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2545Ctx : NLCtx L2545Cert :=
  mkCtx L2545Cert L2545Hlo L2545Hhi L2545Hwlo L2545Hwhi

/-- **The packed terminal accepts `L2545`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2545Term : pCheckTerm L2545W L2545Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2545TermPos : ∀ x ∈ L2545Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2545Ctx) L2545W_le L2545W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2545Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2545Shape pshapes_len)
    L2545Shape hpos hfoldPS L2545Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2545Bank {x : Fin 6 → ℝ} (hx : x ∈ L2545Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2545TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2546 -/

def L2546Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2546Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2546Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2546Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2546Cert : NLICert6 := mkRad2Cert L2546Lo L2546Hi L2546Cq L2546Wq

def L2546W : Fin 6 → PInt := rad2W L2546Cert

theorem L2546W_le : ∀ i, (L2546Cert.wq i).toQ ≤ (L2546W i).toQ := rad2W_le _

theorem L2546W_nonneg : ∀ i, 0 ≤ (L2546Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2546Wq i).toQ := by fin_cases i <;> norm_num [L2546Wq, QR.toQ]
  exact h

theorem L2546Shape : L2546Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2546Hlo : ∀ i, ((L2546Lo i).toQ : ℝ) ≤ ((L2546Cq i).toQ : ℝ) := by
  intro i
  have h : (L2546Lo i).toQ ≤ (L2546Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2546Hhi : ∀ i, ((L2546Cq i).toQ : ℝ) ≤ ((L2546Hi i).toQ : ℝ) := by
  intro i
  have h : (L2546Cq i).toQ ≤ (L2546Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2546Hwlo : ∀ i, ((L2546Cq i).toQ : ℝ) - ((L2546Lo i).toQ : ℝ) ≤ ((L2546Wq i).toQ : ℝ) := by
  intro i
  have h : (L2546Cq i).toQ - (L2546Lo i).toQ ≤ (L2546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2546Hwhi : ∀ i, ((L2546Hi i).toQ : ℝ) - ((L2546Cq i).toQ : ℝ) ≤ ((L2546Wq i).toQ : ℝ) := by
  intro i
  have h : (L2546Hi i).toQ - (L2546Cq i).toQ ≤ (L2546Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2546Ctx : NLCtx L2546Cert :=
  mkCtx L2546Cert L2546Hlo L2546Hhi L2546Hwlo L2546Hwhi

/-- **The packed terminal accepts `L2546`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2546Term : pCheckTerm L2546W L2546Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2546TermPos : ∀ x ∈ L2546Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2546Ctx) L2546W_le L2546W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2546Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2546Shape pshapes_len)
    L2546Shape hpos hfoldPS L2546Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2546Bank {x : Fin 6 → ℝ} (hx : x ∈ L2546Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2546TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2547 -/

def L2547Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2547Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2547Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2547Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2547Cert : NLICert6 := mkRad2Cert L2547Lo L2547Hi L2547Cq L2547Wq

def L2547W : Fin 6 → PInt := rad2W L2547Cert

theorem L2547W_le : ∀ i, (L2547Cert.wq i).toQ ≤ (L2547W i).toQ := rad2W_le _

theorem L2547W_nonneg : ∀ i, 0 ≤ (L2547Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2547Wq i).toQ := by fin_cases i <;> norm_num [L2547Wq, QR.toQ]
  exact h

theorem L2547Shape : L2547Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2547Hlo : ∀ i, ((L2547Lo i).toQ : ℝ) ≤ ((L2547Cq i).toQ : ℝ) := by
  intro i
  have h : (L2547Lo i).toQ ≤ (L2547Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2547Hhi : ∀ i, ((L2547Cq i).toQ : ℝ) ≤ ((L2547Hi i).toQ : ℝ) := by
  intro i
  have h : (L2547Cq i).toQ ≤ (L2547Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2547Hwlo : ∀ i, ((L2547Cq i).toQ : ℝ) - ((L2547Lo i).toQ : ℝ) ≤ ((L2547Wq i).toQ : ℝ) := by
  intro i
  have h : (L2547Cq i).toQ - (L2547Lo i).toQ ≤ (L2547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2547Hwhi : ∀ i, ((L2547Hi i).toQ : ℝ) - ((L2547Cq i).toQ : ℝ) ≤ ((L2547Wq i).toQ : ℝ) := by
  intro i
  have h : (L2547Hi i).toQ - (L2547Cq i).toQ ≤ (L2547Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2547Ctx : NLCtx L2547Cert :=
  mkCtx L2547Cert L2547Hlo L2547Hhi L2547Hwlo L2547Hwhi

/-- **The packed terminal accepts `L2547`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2547Term : pCheckTerm L2547W L2547Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2547TermPos : ∀ x ∈ L2547Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2547Ctx) L2547W_le L2547W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2547Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2547Shape pshapes_len)
    L2547Shape hpos hfoldPS L2547Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2547Bank {x : Fin 6 → ℝ} (hx : x ∈ L2547Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2547TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2548 -/

def L2548Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2548Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2548Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2548Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2548Cert : NLICert6 := mkRad2Cert L2548Lo L2548Hi L2548Cq L2548Wq

def L2548W : Fin 6 → PInt := rad2W L2548Cert

theorem L2548W_le : ∀ i, (L2548Cert.wq i).toQ ≤ (L2548W i).toQ := rad2W_le _

theorem L2548W_nonneg : ∀ i, 0 ≤ (L2548Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2548Wq i).toQ := by fin_cases i <;> norm_num [L2548Wq, QR.toQ]
  exact h

theorem L2548Shape : L2548Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2548Hlo : ∀ i, ((L2548Lo i).toQ : ℝ) ≤ ((L2548Cq i).toQ : ℝ) := by
  intro i
  have h : (L2548Lo i).toQ ≤ (L2548Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2548Hhi : ∀ i, ((L2548Cq i).toQ : ℝ) ≤ ((L2548Hi i).toQ : ℝ) := by
  intro i
  have h : (L2548Cq i).toQ ≤ (L2548Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2548Hwlo : ∀ i, ((L2548Cq i).toQ : ℝ) - ((L2548Lo i).toQ : ℝ) ≤ ((L2548Wq i).toQ : ℝ) := by
  intro i
  have h : (L2548Cq i).toQ - (L2548Lo i).toQ ≤ (L2548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2548Hwhi : ∀ i, ((L2548Hi i).toQ : ℝ) - ((L2548Cq i).toQ : ℝ) ≤ ((L2548Wq i).toQ : ℝ) := by
  intro i
  have h : (L2548Hi i).toQ - (L2548Cq i).toQ ≤ (L2548Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2548Ctx : NLCtx L2548Cert :=
  mkCtx L2548Cert L2548Hlo L2548Hhi L2548Hwlo L2548Hwhi

/-- **The packed terminal accepts `L2548`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2548Term : pCheckTerm L2548W L2548Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2548TermPos : ∀ x ∈ L2548Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2548Ctx) L2548W_le L2548W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2548Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2548Shape pshapes_len)
    L2548Shape hpos hfoldPS L2548Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2548Bank {x : Fin 6 → ℝ} (hx : x ∈ L2548Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2548TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2549 -/

def L2549Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2549Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2549Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2549Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2549Cert : NLICert6 := mkRad2Cert L2549Lo L2549Hi L2549Cq L2549Wq

def L2549W : Fin 6 → PInt := rad2W L2549Cert

theorem L2549W_le : ∀ i, (L2549Cert.wq i).toQ ≤ (L2549W i).toQ := rad2W_le _

theorem L2549W_nonneg : ∀ i, 0 ≤ (L2549Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2549Wq i).toQ := by fin_cases i <;> norm_num [L2549Wq, QR.toQ]
  exact h

theorem L2549Shape : L2549Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2549Hlo : ∀ i, ((L2549Lo i).toQ : ℝ) ≤ ((L2549Cq i).toQ : ℝ) := by
  intro i
  have h : (L2549Lo i).toQ ≤ (L2549Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2549Hhi : ∀ i, ((L2549Cq i).toQ : ℝ) ≤ ((L2549Hi i).toQ : ℝ) := by
  intro i
  have h : (L2549Cq i).toQ ≤ (L2549Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2549Hwlo : ∀ i, ((L2549Cq i).toQ : ℝ) - ((L2549Lo i).toQ : ℝ) ≤ ((L2549Wq i).toQ : ℝ) := by
  intro i
  have h : (L2549Cq i).toQ - (L2549Lo i).toQ ≤ (L2549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2549Hwhi : ∀ i, ((L2549Hi i).toQ : ℝ) - ((L2549Cq i).toQ : ℝ) ≤ ((L2549Wq i).toQ : ℝ) := by
  intro i
  have h : (L2549Hi i).toQ - (L2549Cq i).toQ ≤ (L2549Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2549Ctx : NLCtx L2549Cert :=
  mkCtx L2549Cert L2549Hlo L2549Hhi L2549Hwlo L2549Hwhi

/-- **The packed terminal accepts `L2549`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2549Term : pCheckTerm L2549W L2549Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2549TermPos : ∀ x ∈ L2549Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2549Ctx) L2549W_le L2549W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2549Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2549Shape pshapes_len)
    L2549Shape hpos hfoldPS L2549Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2549Bank {x : Fin 6 → ℝ} (hx : x ∈ L2549Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2549TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2550 -/

def L2550Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2550Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2550Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2550Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2550Cert : NLICert6 := mkRad2Cert L2550Lo L2550Hi L2550Cq L2550Wq

def L2550W : Fin 6 → PInt := rad2W L2550Cert

theorem L2550W_le : ∀ i, (L2550Cert.wq i).toQ ≤ (L2550W i).toQ := rad2W_le _

theorem L2550W_nonneg : ∀ i, 0 ≤ (L2550Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2550Wq i).toQ := by fin_cases i <;> norm_num [L2550Wq, QR.toQ]
  exact h

theorem L2550Shape : L2550Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2550Hlo : ∀ i, ((L2550Lo i).toQ : ℝ) ≤ ((L2550Cq i).toQ : ℝ) := by
  intro i
  have h : (L2550Lo i).toQ ≤ (L2550Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2550Hhi : ∀ i, ((L2550Cq i).toQ : ℝ) ≤ ((L2550Hi i).toQ : ℝ) := by
  intro i
  have h : (L2550Cq i).toQ ≤ (L2550Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2550Hwlo : ∀ i, ((L2550Cq i).toQ : ℝ) - ((L2550Lo i).toQ : ℝ) ≤ ((L2550Wq i).toQ : ℝ) := by
  intro i
  have h : (L2550Cq i).toQ - (L2550Lo i).toQ ≤ (L2550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2550Hwhi : ∀ i, ((L2550Hi i).toQ : ℝ) - ((L2550Cq i).toQ : ℝ) ≤ ((L2550Wq i).toQ : ℝ) := by
  intro i
  have h : (L2550Hi i).toQ - (L2550Cq i).toQ ≤ (L2550Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2550Ctx : NLCtx L2550Cert :=
  mkCtx L2550Cert L2550Hlo L2550Hhi L2550Hwlo L2550Hwhi

/-- **The packed terminal accepts `L2550`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2550Term : pCheckTerm L2550W L2550Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2550TermPos : ∀ x ∈ L2550Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2550Ctx) L2550W_le L2550W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2550Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2550Shape pshapes_len)
    L2550Shape hpos hfoldPS L2550Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2550Bank {x : Fin 6 → ℝ} (hx : x ∈ L2550Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2550TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2551 -/

def L2551Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2551Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2551Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2551Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2551Cert : NLICert6 := mkRad2Cert L2551Lo L2551Hi L2551Cq L2551Wq

def L2551W : Fin 6 → PInt := rad2W L2551Cert

theorem L2551W_le : ∀ i, (L2551Cert.wq i).toQ ≤ (L2551W i).toQ := rad2W_le _

theorem L2551W_nonneg : ∀ i, 0 ≤ (L2551Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2551Wq i).toQ := by fin_cases i <;> norm_num [L2551Wq, QR.toQ]
  exact h

theorem L2551Shape : L2551Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2551Hlo : ∀ i, ((L2551Lo i).toQ : ℝ) ≤ ((L2551Cq i).toQ : ℝ) := by
  intro i
  have h : (L2551Lo i).toQ ≤ (L2551Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2551Hhi : ∀ i, ((L2551Cq i).toQ : ℝ) ≤ ((L2551Hi i).toQ : ℝ) := by
  intro i
  have h : (L2551Cq i).toQ ≤ (L2551Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2551Hwlo : ∀ i, ((L2551Cq i).toQ : ℝ) - ((L2551Lo i).toQ : ℝ) ≤ ((L2551Wq i).toQ : ℝ) := by
  intro i
  have h : (L2551Cq i).toQ - (L2551Lo i).toQ ≤ (L2551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2551Hwhi : ∀ i, ((L2551Hi i).toQ : ℝ) - ((L2551Cq i).toQ : ℝ) ≤ ((L2551Wq i).toQ : ℝ) := by
  intro i
  have h : (L2551Hi i).toQ - (L2551Cq i).toQ ≤ (L2551Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2551Ctx : NLCtx L2551Cert :=
  mkCtx L2551Cert L2551Hlo L2551Hhi L2551Hwlo L2551Hwhi

/-- **The packed terminal accepts `L2551`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2551Term : pCheckTerm L2551W L2551Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2551TermPos : ∀ x ∈ L2551Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2551Ctx) L2551W_le L2551W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2551Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2551Shape pshapes_len)
    L2551Shape hpos hfoldPS L2551Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2551Bank {x : Fin 6 → ℝ} (hx : x ∈ L2551Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2551TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2552 -/

def L2552Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2552Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2552Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2552Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2552Cert : NLICert6 := mkRad2Cert L2552Lo L2552Hi L2552Cq L2552Wq

def L2552W : Fin 6 → PInt := rad2W L2552Cert

theorem L2552W_le : ∀ i, (L2552Cert.wq i).toQ ≤ (L2552W i).toQ := rad2W_le _

theorem L2552W_nonneg : ∀ i, 0 ≤ (L2552Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2552Wq i).toQ := by fin_cases i <;> norm_num [L2552Wq, QR.toQ]
  exact h

theorem L2552Shape : L2552Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2552Hlo : ∀ i, ((L2552Lo i).toQ : ℝ) ≤ ((L2552Cq i).toQ : ℝ) := by
  intro i
  have h : (L2552Lo i).toQ ≤ (L2552Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2552Hhi : ∀ i, ((L2552Cq i).toQ : ℝ) ≤ ((L2552Hi i).toQ : ℝ) := by
  intro i
  have h : (L2552Cq i).toQ ≤ (L2552Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2552Hwlo : ∀ i, ((L2552Cq i).toQ : ℝ) - ((L2552Lo i).toQ : ℝ) ≤ ((L2552Wq i).toQ : ℝ) := by
  intro i
  have h : (L2552Cq i).toQ - (L2552Lo i).toQ ≤ (L2552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2552Hwhi : ∀ i, ((L2552Hi i).toQ : ℝ) - ((L2552Cq i).toQ : ℝ) ≤ ((L2552Wq i).toQ : ℝ) := by
  intro i
  have h : (L2552Hi i).toQ - (L2552Cq i).toQ ≤ (L2552Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2552Ctx : NLCtx L2552Cert :=
  mkCtx L2552Cert L2552Hlo L2552Hhi L2552Hwlo L2552Hwhi

/-- **The packed terminal accepts `L2552`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2552Term : pCheckTerm L2552W L2552Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2552TermPos : ∀ x ∈ L2552Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2552Ctx) L2552W_le L2552W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2552Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2552Shape pshapes_len)
    L2552Shape hpos hfoldPS L2552Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2552Bank {x : Fin 6 → ℝ} (hx : x ∈ L2552Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2552TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2553 -/

def L2553Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2553Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2553Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2553Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2553Cert : NLICert6 := mkRad2Cert L2553Lo L2553Hi L2553Cq L2553Wq

def L2553W : Fin 6 → PInt := rad2W L2553Cert

theorem L2553W_le : ∀ i, (L2553Cert.wq i).toQ ≤ (L2553W i).toQ := rad2W_le _

theorem L2553W_nonneg : ∀ i, 0 ≤ (L2553Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2553Wq i).toQ := by fin_cases i <;> norm_num [L2553Wq, QR.toQ]
  exact h

theorem L2553Shape : L2553Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2553Hlo : ∀ i, ((L2553Lo i).toQ : ℝ) ≤ ((L2553Cq i).toQ : ℝ) := by
  intro i
  have h : (L2553Lo i).toQ ≤ (L2553Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2553Hhi : ∀ i, ((L2553Cq i).toQ : ℝ) ≤ ((L2553Hi i).toQ : ℝ) := by
  intro i
  have h : (L2553Cq i).toQ ≤ (L2553Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2553Hwlo : ∀ i, ((L2553Cq i).toQ : ℝ) - ((L2553Lo i).toQ : ℝ) ≤ ((L2553Wq i).toQ : ℝ) := by
  intro i
  have h : (L2553Cq i).toQ - (L2553Lo i).toQ ≤ (L2553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2553Hwhi : ∀ i, ((L2553Hi i).toQ : ℝ) - ((L2553Cq i).toQ : ℝ) ≤ ((L2553Wq i).toQ : ℝ) := by
  intro i
  have h : (L2553Hi i).toQ - (L2553Cq i).toQ ≤ (L2553Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2553Ctx : NLCtx L2553Cert :=
  mkCtx L2553Cert L2553Hlo L2553Hhi L2553Hwlo L2553Hwhi

/-- **The packed terminal accepts `L2553`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2553Term : pCheckTerm L2553W L2553Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2553TermPos : ∀ x ∈ L2553Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2553Ctx) L2553W_le L2553W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2553Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2553Shape pshapes_len)
    L2553Shape hpos hfoldPS L2553Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2553Bank {x : Fin 6 → ℝ} (hx : x ∈ L2553Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2553TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2554 -/

def L2554Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2554Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2554Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2554Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2554Cert : NLICert6 := mkRad2Cert L2554Lo L2554Hi L2554Cq L2554Wq

def L2554W : Fin 6 → PInt := rad2W L2554Cert

theorem L2554W_le : ∀ i, (L2554Cert.wq i).toQ ≤ (L2554W i).toQ := rad2W_le _

theorem L2554W_nonneg : ∀ i, 0 ≤ (L2554Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2554Wq i).toQ := by fin_cases i <;> norm_num [L2554Wq, QR.toQ]
  exact h

theorem L2554Shape : L2554Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2554Hlo : ∀ i, ((L2554Lo i).toQ : ℝ) ≤ ((L2554Cq i).toQ : ℝ) := by
  intro i
  have h : (L2554Lo i).toQ ≤ (L2554Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2554Hhi : ∀ i, ((L2554Cq i).toQ : ℝ) ≤ ((L2554Hi i).toQ : ℝ) := by
  intro i
  have h : (L2554Cq i).toQ ≤ (L2554Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2554Hwlo : ∀ i, ((L2554Cq i).toQ : ℝ) - ((L2554Lo i).toQ : ℝ) ≤ ((L2554Wq i).toQ : ℝ) := by
  intro i
  have h : (L2554Cq i).toQ - (L2554Lo i).toQ ≤ (L2554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2554Hwhi : ∀ i, ((L2554Hi i).toQ : ℝ) - ((L2554Cq i).toQ : ℝ) ≤ ((L2554Wq i).toQ : ℝ) := by
  intro i
  have h : (L2554Hi i).toQ - (L2554Cq i).toQ ≤ (L2554Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2554Ctx : NLCtx L2554Cert :=
  mkCtx L2554Cert L2554Hlo L2554Hhi L2554Hwlo L2554Hwhi

/-- **The packed terminal accepts `L2554`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2554Term : pCheckTerm L2554W L2554Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2554TermPos : ∀ x ∈ L2554Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2554Ctx) L2554W_le L2554W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2554Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2554Shape pshapes_len)
    L2554Shape hpos hfoldPS L2554Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2554Bank {x : Fin 6 → ℝ} (hx : x ∈ L2554Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2554TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2555 -/

def L2555Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2555Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2555Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2555Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2555Cert : NLICert6 := mkRad2Cert L2555Lo L2555Hi L2555Cq L2555Wq

def L2555W : Fin 6 → PInt := rad2W L2555Cert

theorem L2555W_le : ∀ i, (L2555Cert.wq i).toQ ≤ (L2555W i).toQ := rad2W_le _

theorem L2555W_nonneg : ∀ i, 0 ≤ (L2555Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2555Wq i).toQ := by fin_cases i <;> norm_num [L2555Wq, QR.toQ]
  exact h

theorem L2555Shape : L2555Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2555Hlo : ∀ i, ((L2555Lo i).toQ : ℝ) ≤ ((L2555Cq i).toQ : ℝ) := by
  intro i
  have h : (L2555Lo i).toQ ≤ (L2555Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2555Hhi : ∀ i, ((L2555Cq i).toQ : ℝ) ≤ ((L2555Hi i).toQ : ℝ) := by
  intro i
  have h : (L2555Cq i).toQ ≤ (L2555Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2555Hwlo : ∀ i, ((L2555Cq i).toQ : ℝ) - ((L2555Lo i).toQ : ℝ) ≤ ((L2555Wq i).toQ : ℝ) := by
  intro i
  have h : (L2555Cq i).toQ - (L2555Lo i).toQ ≤ (L2555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2555Hwhi : ∀ i, ((L2555Hi i).toQ : ℝ) - ((L2555Cq i).toQ : ℝ) ≤ ((L2555Wq i).toQ : ℝ) := by
  intro i
  have h : (L2555Hi i).toQ - (L2555Cq i).toQ ≤ (L2555Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2555Ctx : NLCtx L2555Cert :=
  mkCtx L2555Cert L2555Hlo L2555Hhi L2555Hwlo L2555Hwhi

/-- **The packed terminal accepts `L2555`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2555Term : pCheckTerm L2555W L2555Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2555TermPos : ∀ x ∈ L2555Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2555Ctx) L2555W_le L2555W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2555Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2555Shape pshapes_len)
    L2555Shape hpos hfoldPS L2555Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2555Bank {x : Fin 6 → ℝ} (hx : x ∈ L2555Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2555TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2556 -/

def L2556Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2556Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2556Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2556Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2556Cert : NLICert6 := mkRad2Cert L2556Lo L2556Hi L2556Cq L2556Wq

def L2556W : Fin 6 → PInt := rad2W L2556Cert

theorem L2556W_le : ∀ i, (L2556Cert.wq i).toQ ≤ (L2556W i).toQ := rad2W_le _

theorem L2556W_nonneg : ∀ i, 0 ≤ (L2556Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2556Wq i).toQ := by fin_cases i <;> norm_num [L2556Wq, QR.toQ]
  exact h

theorem L2556Shape : L2556Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2556Hlo : ∀ i, ((L2556Lo i).toQ : ℝ) ≤ ((L2556Cq i).toQ : ℝ) := by
  intro i
  have h : (L2556Lo i).toQ ≤ (L2556Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2556Hhi : ∀ i, ((L2556Cq i).toQ : ℝ) ≤ ((L2556Hi i).toQ : ℝ) := by
  intro i
  have h : (L2556Cq i).toQ ≤ (L2556Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2556Hwlo : ∀ i, ((L2556Cq i).toQ : ℝ) - ((L2556Lo i).toQ : ℝ) ≤ ((L2556Wq i).toQ : ℝ) := by
  intro i
  have h : (L2556Cq i).toQ - (L2556Lo i).toQ ≤ (L2556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2556Hwhi : ∀ i, ((L2556Hi i).toQ : ℝ) - ((L2556Cq i).toQ : ℝ) ≤ ((L2556Wq i).toQ : ℝ) := by
  intro i
  have h : (L2556Hi i).toQ - (L2556Cq i).toQ ≤ (L2556Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2556Ctx : NLCtx L2556Cert :=
  mkCtx L2556Cert L2556Hlo L2556Hhi L2556Hwlo L2556Hwhi

/-- **The packed terminal accepts `L2556`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2556Term : pCheckTerm L2556W L2556Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2556TermPos : ∀ x ∈ L2556Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2556Ctx) L2556W_le L2556W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2556Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2556Shape pshapes_len)
    L2556Shape hpos hfoldPS L2556Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2556Bank {x : Fin 6 → ℝ} (hx : x ∈ L2556Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2556TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2557 -/

def L2557Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2557Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2557Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2557Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2557Cert : NLICert6 := mkRad2Cert L2557Lo L2557Hi L2557Cq L2557Wq

def L2557W : Fin 6 → PInt := rad2W L2557Cert

theorem L2557W_le : ∀ i, (L2557Cert.wq i).toQ ≤ (L2557W i).toQ := rad2W_le _

theorem L2557W_nonneg : ∀ i, 0 ≤ (L2557Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2557Wq i).toQ := by fin_cases i <;> norm_num [L2557Wq, QR.toQ]
  exact h

theorem L2557Shape : L2557Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2557Hlo : ∀ i, ((L2557Lo i).toQ : ℝ) ≤ ((L2557Cq i).toQ : ℝ) := by
  intro i
  have h : (L2557Lo i).toQ ≤ (L2557Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2557Hhi : ∀ i, ((L2557Cq i).toQ : ℝ) ≤ ((L2557Hi i).toQ : ℝ) := by
  intro i
  have h : (L2557Cq i).toQ ≤ (L2557Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2557Hwlo : ∀ i, ((L2557Cq i).toQ : ℝ) - ((L2557Lo i).toQ : ℝ) ≤ ((L2557Wq i).toQ : ℝ) := by
  intro i
  have h : (L2557Cq i).toQ - (L2557Lo i).toQ ≤ (L2557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2557Hwhi : ∀ i, ((L2557Hi i).toQ : ℝ) - ((L2557Cq i).toQ : ℝ) ≤ ((L2557Wq i).toQ : ℝ) := by
  intro i
  have h : (L2557Hi i).toQ - (L2557Cq i).toQ ≤ (L2557Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2557Ctx : NLCtx L2557Cert :=
  mkCtx L2557Cert L2557Hlo L2557Hhi L2557Hwlo L2557Hwhi

/-- **The packed terminal accepts `L2557`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2557Term : pCheckTerm L2557W L2557Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2557TermPos : ∀ x ∈ L2557Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2557Ctx) L2557W_le L2557W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2557Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2557Shape pshapes_len)
    L2557Shape hpos hfoldPS L2557Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2557Bank {x : Fin 6 → ℝ} (hx : x ∈ L2557Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2557TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2558 -/

def L2558Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2558Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2558Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2558Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2558Cert : NLICert6 := mkRad2Cert L2558Lo L2558Hi L2558Cq L2558Wq

def L2558W : Fin 6 → PInt := rad2W L2558Cert

theorem L2558W_le : ∀ i, (L2558Cert.wq i).toQ ≤ (L2558W i).toQ := rad2W_le _

theorem L2558W_nonneg : ∀ i, 0 ≤ (L2558Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2558Wq i).toQ := by fin_cases i <;> norm_num [L2558Wq, QR.toQ]
  exact h

theorem L2558Shape : L2558Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2558Hlo : ∀ i, ((L2558Lo i).toQ : ℝ) ≤ ((L2558Cq i).toQ : ℝ) := by
  intro i
  have h : (L2558Lo i).toQ ≤ (L2558Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2558Hhi : ∀ i, ((L2558Cq i).toQ : ℝ) ≤ ((L2558Hi i).toQ : ℝ) := by
  intro i
  have h : (L2558Cq i).toQ ≤ (L2558Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2558Hwlo : ∀ i, ((L2558Cq i).toQ : ℝ) - ((L2558Lo i).toQ : ℝ) ≤ ((L2558Wq i).toQ : ℝ) := by
  intro i
  have h : (L2558Cq i).toQ - (L2558Lo i).toQ ≤ (L2558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2558Hwhi : ∀ i, ((L2558Hi i).toQ : ℝ) - ((L2558Cq i).toQ : ℝ) ≤ ((L2558Wq i).toQ : ℝ) := by
  intro i
  have h : (L2558Hi i).toQ - (L2558Cq i).toQ ≤ (L2558Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2558Ctx : NLCtx L2558Cert :=
  mkCtx L2558Cert L2558Hlo L2558Hhi L2558Hwlo L2558Hwhi

/-- **The packed terminal accepts `L2558`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2558Term : pCheckTerm L2558W L2558Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2558TermPos : ∀ x ∈ L2558Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2558Ctx) L2558W_le L2558W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2558Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2558Shape pshapes_len)
    L2558Shape hpos hfoldPS L2558Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2558Bank {x : Fin 6 → ℝ} (hx : x ∈ L2558Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2558TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2559 -/

def L2559Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2559Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2559Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2559Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2559Cert : NLICert6 := mkRad2Cert L2559Lo L2559Hi L2559Cq L2559Wq

def L2559W : Fin 6 → PInt := rad2W L2559Cert

theorem L2559W_le : ∀ i, (L2559Cert.wq i).toQ ≤ (L2559W i).toQ := rad2W_le _

theorem L2559W_nonneg : ∀ i, 0 ≤ (L2559Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2559Wq i).toQ := by fin_cases i <;> norm_num [L2559Wq, QR.toQ]
  exact h

theorem L2559Shape : L2559Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2559Hlo : ∀ i, ((L2559Lo i).toQ : ℝ) ≤ ((L2559Cq i).toQ : ℝ) := by
  intro i
  have h : (L2559Lo i).toQ ≤ (L2559Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2559Hhi : ∀ i, ((L2559Cq i).toQ : ℝ) ≤ ((L2559Hi i).toQ : ℝ) := by
  intro i
  have h : (L2559Cq i).toQ ≤ (L2559Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2559Hwlo : ∀ i, ((L2559Cq i).toQ : ℝ) - ((L2559Lo i).toQ : ℝ) ≤ ((L2559Wq i).toQ : ℝ) := by
  intro i
  have h : (L2559Cq i).toQ - (L2559Lo i).toQ ≤ (L2559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2559Hwhi : ∀ i, ((L2559Hi i).toQ : ℝ) - ((L2559Cq i).toQ : ℝ) ≤ ((L2559Wq i).toQ : ℝ) := by
  intro i
  have h : (L2559Hi i).toQ - (L2559Cq i).toQ ≤ (L2559Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2559Ctx : NLCtx L2559Cert :=
  mkCtx L2559Cert L2559Hlo L2559Hhi L2559Hwlo L2559Hwhi

/-- **The packed terminal accepts `L2559`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2559Term : pCheckTerm L2559W L2559Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2559TermPos : ∀ x ∈ L2559Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2559Ctx) L2559W_le L2559W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2559Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2559Shape pshapes_len)
    L2559Shape hpos hfoldPS L2559Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2559Bank {x : Fin 6 → ℝ} (hx : x ∈ L2559Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2559TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
