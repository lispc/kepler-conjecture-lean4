/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_154 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2464 -/

def L2464Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2464Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2464Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2464Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2464Cert : NLICert6 := mkRad2Cert L2464Lo L2464Hi L2464Cq L2464Wq

def L2464W : Fin 6 → PInt := rad2W L2464Cert

theorem L2464W_le : ∀ i, (L2464Cert.wq i).toQ ≤ (L2464W i).toQ := rad2W_le _

theorem L2464W_nonneg : ∀ i, 0 ≤ (L2464Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2464Wq i).toQ := by fin_cases i <;> norm_num [L2464Wq, QR.toQ]
  exact h

theorem L2464Shape : L2464Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2464Hlo : ∀ i, ((L2464Lo i).toQ : ℝ) ≤ ((L2464Cq i).toQ : ℝ) := by
  intro i
  have h : (L2464Lo i).toQ ≤ (L2464Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2464Hhi : ∀ i, ((L2464Cq i).toQ : ℝ) ≤ ((L2464Hi i).toQ : ℝ) := by
  intro i
  have h : (L2464Cq i).toQ ≤ (L2464Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2464Hwlo : ∀ i, ((L2464Cq i).toQ : ℝ) - ((L2464Lo i).toQ : ℝ) ≤ ((L2464Wq i).toQ : ℝ) := by
  intro i
  have h : (L2464Cq i).toQ - (L2464Lo i).toQ ≤ (L2464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2464Hwhi : ∀ i, ((L2464Hi i).toQ : ℝ) - ((L2464Cq i).toQ : ℝ) ≤ ((L2464Wq i).toQ : ℝ) := by
  intro i
  have h : (L2464Hi i).toQ - (L2464Cq i).toQ ≤ (L2464Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2464Ctx : NLCtx L2464Cert :=
  mkCtx L2464Cert L2464Hlo L2464Hhi L2464Hwlo L2464Hwhi

/-- **The packed terminal accepts `L2464`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2464Term : pCheckTerm L2464W L2464Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2464TermPos : ∀ x ∈ L2464Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2464Ctx) L2464W_le L2464W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2464Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2464Shape pshapes_len)
    L2464Shape hpos hfoldPS L2464Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2464Bank {x : Fin 6 → ℝ} (hx : x ∈ L2464Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2464TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2465 -/

def L2465Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2465Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2465Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2465Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2465Cert : NLICert6 := mkRad2Cert L2465Lo L2465Hi L2465Cq L2465Wq

def L2465W : Fin 6 → PInt := rad2W L2465Cert

theorem L2465W_le : ∀ i, (L2465Cert.wq i).toQ ≤ (L2465W i).toQ := rad2W_le _

theorem L2465W_nonneg : ∀ i, 0 ≤ (L2465Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2465Wq i).toQ := by fin_cases i <;> norm_num [L2465Wq, QR.toQ]
  exact h

theorem L2465Shape : L2465Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2465Hlo : ∀ i, ((L2465Lo i).toQ : ℝ) ≤ ((L2465Cq i).toQ : ℝ) := by
  intro i
  have h : (L2465Lo i).toQ ≤ (L2465Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2465Hhi : ∀ i, ((L2465Cq i).toQ : ℝ) ≤ ((L2465Hi i).toQ : ℝ) := by
  intro i
  have h : (L2465Cq i).toQ ≤ (L2465Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2465Hwlo : ∀ i, ((L2465Cq i).toQ : ℝ) - ((L2465Lo i).toQ : ℝ) ≤ ((L2465Wq i).toQ : ℝ) := by
  intro i
  have h : (L2465Cq i).toQ - (L2465Lo i).toQ ≤ (L2465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2465Hwhi : ∀ i, ((L2465Hi i).toQ : ℝ) - ((L2465Cq i).toQ : ℝ) ≤ ((L2465Wq i).toQ : ℝ) := by
  intro i
  have h : (L2465Hi i).toQ - (L2465Cq i).toQ ≤ (L2465Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2465Ctx : NLCtx L2465Cert :=
  mkCtx L2465Cert L2465Hlo L2465Hhi L2465Hwlo L2465Hwhi

/-- **The packed terminal accepts `L2465`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2465Term : pCheckTerm L2465W L2465Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2465TermPos : ∀ x ∈ L2465Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2465Ctx) L2465W_le L2465W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2465Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2465Shape pshapes_len)
    L2465Shape hpos hfoldPS L2465Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2465Bank {x : Fin 6 → ℝ} (hx : x ∈ L2465Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2465TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2466 -/

def L2466Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2466Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2466Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2466Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2466Cert : NLICert6 := mkRad2Cert L2466Lo L2466Hi L2466Cq L2466Wq

def L2466W : Fin 6 → PInt := rad2W L2466Cert

theorem L2466W_le : ∀ i, (L2466Cert.wq i).toQ ≤ (L2466W i).toQ := rad2W_le _

theorem L2466W_nonneg : ∀ i, 0 ≤ (L2466Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2466Wq i).toQ := by fin_cases i <;> norm_num [L2466Wq, QR.toQ]
  exact h

theorem L2466Shape : L2466Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2466Hlo : ∀ i, ((L2466Lo i).toQ : ℝ) ≤ ((L2466Cq i).toQ : ℝ) := by
  intro i
  have h : (L2466Lo i).toQ ≤ (L2466Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2466Hhi : ∀ i, ((L2466Cq i).toQ : ℝ) ≤ ((L2466Hi i).toQ : ℝ) := by
  intro i
  have h : (L2466Cq i).toQ ≤ (L2466Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2466Hwlo : ∀ i, ((L2466Cq i).toQ : ℝ) - ((L2466Lo i).toQ : ℝ) ≤ ((L2466Wq i).toQ : ℝ) := by
  intro i
  have h : (L2466Cq i).toQ - (L2466Lo i).toQ ≤ (L2466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2466Hwhi : ∀ i, ((L2466Hi i).toQ : ℝ) - ((L2466Cq i).toQ : ℝ) ≤ ((L2466Wq i).toQ : ℝ) := by
  intro i
  have h : (L2466Hi i).toQ - (L2466Cq i).toQ ≤ (L2466Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2466Ctx : NLCtx L2466Cert :=
  mkCtx L2466Cert L2466Hlo L2466Hhi L2466Hwlo L2466Hwhi

/-- **The packed terminal accepts `L2466`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2466Term : pCheckTerm L2466W L2466Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2466TermPos : ∀ x ∈ L2466Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2466Ctx) L2466W_le L2466W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2466Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2466Shape pshapes_len)
    L2466Shape hpos hfoldPS L2466Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2466Bank {x : Fin 6 → ℝ} (hx : x ∈ L2466Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2466TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2467 -/

def L2467Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2467Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2467Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2467Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2467Cert : NLICert6 := mkRad2Cert L2467Lo L2467Hi L2467Cq L2467Wq

def L2467W : Fin 6 → PInt := rad2W L2467Cert

theorem L2467W_le : ∀ i, (L2467Cert.wq i).toQ ≤ (L2467W i).toQ := rad2W_le _

theorem L2467W_nonneg : ∀ i, 0 ≤ (L2467Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2467Wq i).toQ := by fin_cases i <;> norm_num [L2467Wq, QR.toQ]
  exact h

theorem L2467Shape : L2467Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2467Hlo : ∀ i, ((L2467Lo i).toQ : ℝ) ≤ ((L2467Cq i).toQ : ℝ) := by
  intro i
  have h : (L2467Lo i).toQ ≤ (L2467Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2467Hhi : ∀ i, ((L2467Cq i).toQ : ℝ) ≤ ((L2467Hi i).toQ : ℝ) := by
  intro i
  have h : (L2467Cq i).toQ ≤ (L2467Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2467Hwlo : ∀ i, ((L2467Cq i).toQ : ℝ) - ((L2467Lo i).toQ : ℝ) ≤ ((L2467Wq i).toQ : ℝ) := by
  intro i
  have h : (L2467Cq i).toQ - (L2467Lo i).toQ ≤ (L2467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2467Hwhi : ∀ i, ((L2467Hi i).toQ : ℝ) - ((L2467Cq i).toQ : ℝ) ≤ ((L2467Wq i).toQ : ℝ) := by
  intro i
  have h : (L2467Hi i).toQ - (L2467Cq i).toQ ≤ (L2467Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2467Ctx : NLCtx L2467Cert :=
  mkCtx L2467Cert L2467Hlo L2467Hhi L2467Hwlo L2467Hwhi

/-- **The packed terminal accepts `L2467`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2467Term : pCheckTerm L2467W L2467Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2467TermPos : ∀ x ∈ L2467Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2467Ctx) L2467W_le L2467W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2467Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2467Shape pshapes_len)
    L2467Shape hpos hfoldPS L2467Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2467Bank {x : Fin 6 → ℝ} (hx : x ∈ L2467Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2467TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2468 -/

def L2468Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2468Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2468Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2468Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2468Cert : NLICert6 := mkRad2Cert L2468Lo L2468Hi L2468Cq L2468Wq

def L2468W : Fin 6 → PInt := rad2W L2468Cert

theorem L2468W_le : ∀ i, (L2468Cert.wq i).toQ ≤ (L2468W i).toQ := rad2W_le _

theorem L2468W_nonneg : ∀ i, 0 ≤ (L2468Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2468Wq i).toQ := by fin_cases i <;> norm_num [L2468Wq, QR.toQ]
  exact h

theorem L2468Shape : L2468Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2468Hlo : ∀ i, ((L2468Lo i).toQ : ℝ) ≤ ((L2468Cq i).toQ : ℝ) := by
  intro i
  have h : (L2468Lo i).toQ ≤ (L2468Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2468Hhi : ∀ i, ((L2468Cq i).toQ : ℝ) ≤ ((L2468Hi i).toQ : ℝ) := by
  intro i
  have h : (L2468Cq i).toQ ≤ (L2468Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2468Hwlo : ∀ i, ((L2468Cq i).toQ : ℝ) - ((L2468Lo i).toQ : ℝ) ≤ ((L2468Wq i).toQ : ℝ) := by
  intro i
  have h : (L2468Cq i).toQ - (L2468Lo i).toQ ≤ (L2468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2468Hwhi : ∀ i, ((L2468Hi i).toQ : ℝ) - ((L2468Cq i).toQ : ℝ) ≤ ((L2468Wq i).toQ : ℝ) := by
  intro i
  have h : (L2468Hi i).toQ - (L2468Cq i).toQ ≤ (L2468Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2468Ctx : NLCtx L2468Cert :=
  mkCtx L2468Cert L2468Hlo L2468Hhi L2468Hwlo L2468Hwhi

/-- **The packed terminal accepts `L2468`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2468Term : pCheckTerm L2468W L2468Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2468TermPos : ∀ x ∈ L2468Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2468Ctx) L2468W_le L2468W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2468Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2468Shape pshapes_len)
    L2468Shape hpos hfoldPS L2468Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2468Bank {x : Fin 6 → ℝ} (hx : x ∈ L2468Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2468TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2469 -/

def L2469Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2469Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2469Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2469Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2469Cert : NLICert6 := mkRad2Cert L2469Lo L2469Hi L2469Cq L2469Wq

def L2469W : Fin 6 → PInt := rad2W L2469Cert

theorem L2469W_le : ∀ i, (L2469Cert.wq i).toQ ≤ (L2469W i).toQ := rad2W_le _

theorem L2469W_nonneg : ∀ i, 0 ≤ (L2469Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2469Wq i).toQ := by fin_cases i <;> norm_num [L2469Wq, QR.toQ]
  exact h

theorem L2469Shape : L2469Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2469Hlo : ∀ i, ((L2469Lo i).toQ : ℝ) ≤ ((L2469Cq i).toQ : ℝ) := by
  intro i
  have h : (L2469Lo i).toQ ≤ (L2469Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2469Hhi : ∀ i, ((L2469Cq i).toQ : ℝ) ≤ ((L2469Hi i).toQ : ℝ) := by
  intro i
  have h : (L2469Cq i).toQ ≤ (L2469Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2469Hwlo : ∀ i, ((L2469Cq i).toQ : ℝ) - ((L2469Lo i).toQ : ℝ) ≤ ((L2469Wq i).toQ : ℝ) := by
  intro i
  have h : (L2469Cq i).toQ - (L2469Lo i).toQ ≤ (L2469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2469Hwhi : ∀ i, ((L2469Hi i).toQ : ℝ) - ((L2469Cq i).toQ : ℝ) ≤ ((L2469Wq i).toQ : ℝ) := by
  intro i
  have h : (L2469Hi i).toQ - (L2469Cq i).toQ ≤ (L2469Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2469Ctx : NLCtx L2469Cert :=
  mkCtx L2469Cert L2469Hlo L2469Hhi L2469Hwlo L2469Hwhi

/-- **The packed terminal accepts `L2469`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2469Term : pCheckTerm L2469W L2469Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2469TermPos : ∀ x ∈ L2469Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2469Ctx) L2469W_le L2469W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2469Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2469Shape pshapes_len)
    L2469Shape hpos hfoldPS L2469Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2469Bank {x : Fin 6 → ℝ} (hx : x ∈ L2469Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2469TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2470 -/

def L2470Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2470Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2470Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2470Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2470Cert : NLICert6 := mkRad2Cert L2470Lo L2470Hi L2470Cq L2470Wq

def L2470W : Fin 6 → PInt := rad2W L2470Cert

theorem L2470W_le : ∀ i, (L2470Cert.wq i).toQ ≤ (L2470W i).toQ := rad2W_le _

theorem L2470W_nonneg : ∀ i, 0 ≤ (L2470Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2470Wq i).toQ := by fin_cases i <;> norm_num [L2470Wq, QR.toQ]
  exact h

theorem L2470Shape : L2470Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2470Hlo : ∀ i, ((L2470Lo i).toQ : ℝ) ≤ ((L2470Cq i).toQ : ℝ) := by
  intro i
  have h : (L2470Lo i).toQ ≤ (L2470Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2470Hhi : ∀ i, ((L2470Cq i).toQ : ℝ) ≤ ((L2470Hi i).toQ : ℝ) := by
  intro i
  have h : (L2470Cq i).toQ ≤ (L2470Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2470Hwlo : ∀ i, ((L2470Cq i).toQ : ℝ) - ((L2470Lo i).toQ : ℝ) ≤ ((L2470Wq i).toQ : ℝ) := by
  intro i
  have h : (L2470Cq i).toQ - (L2470Lo i).toQ ≤ (L2470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2470Hwhi : ∀ i, ((L2470Hi i).toQ : ℝ) - ((L2470Cq i).toQ : ℝ) ≤ ((L2470Wq i).toQ : ℝ) := by
  intro i
  have h : (L2470Hi i).toQ - (L2470Cq i).toQ ≤ (L2470Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2470Ctx : NLCtx L2470Cert :=
  mkCtx L2470Cert L2470Hlo L2470Hhi L2470Hwlo L2470Hwhi

/-- **The packed terminal accepts `L2470`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2470Term : pCheckTerm L2470W L2470Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2470TermPos : ∀ x ∈ L2470Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2470Ctx) L2470W_le L2470W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2470Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2470Shape pshapes_len)
    L2470Shape hpos hfoldPS L2470Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2470Bank {x : Fin 6 → ℝ} (hx : x ∈ L2470Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2470TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2471 -/

def L2471Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2471Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2471Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2471Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2471Cert : NLICert6 := mkRad2Cert L2471Lo L2471Hi L2471Cq L2471Wq

def L2471W : Fin 6 → PInt := rad2W L2471Cert

theorem L2471W_le : ∀ i, (L2471Cert.wq i).toQ ≤ (L2471W i).toQ := rad2W_le _

theorem L2471W_nonneg : ∀ i, 0 ≤ (L2471Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2471Wq i).toQ := by fin_cases i <;> norm_num [L2471Wq, QR.toQ]
  exact h

theorem L2471Shape : L2471Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2471Hlo : ∀ i, ((L2471Lo i).toQ : ℝ) ≤ ((L2471Cq i).toQ : ℝ) := by
  intro i
  have h : (L2471Lo i).toQ ≤ (L2471Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2471Hhi : ∀ i, ((L2471Cq i).toQ : ℝ) ≤ ((L2471Hi i).toQ : ℝ) := by
  intro i
  have h : (L2471Cq i).toQ ≤ (L2471Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2471Hwlo : ∀ i, ((L2471Cq i).toQ : ℝ) - ((L2471Lo i).toQ : ℝ) ≤ ((L2471Wq i).toQ : ℝ) := by
  intro i
  have h : (L2471Cq i).toQ - (L2471Lo i).toQ ≤ (L2471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2471Hwhi : ∀ i, ((L2471Hi i).toQ : ℝ) - ((L2471Cq i).toQ : ℝ) ≤ ((L2471Wq i).toQ : ℝ) := by
  intro i
  have h : (L2471Hi i).toQ - (L2471Cq i).toQ ≤ (L2471Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2471Ctx : NLCtx L2471Cert :=
  mkCtx L2471Cert L2471Hlo L2471Hhi L2471Hwlo L2471Hwhi

/-- **The packed terminal accepts `L2471`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2471Term : pCheckTerm L2471W L2471Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2471TermPos : ∀ x ∈ L2471Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2471Ctx) L2471W_le L2471W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2471Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2471Shape pshapes_len)
    L2471Shape hpos hfoldPS L2471Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2471Bank {x : Fin 6 → ℝ} (hx : x ∈ L2471Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2471TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2472 -/

def L2472Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2472Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2472Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2472Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2472Cert : NLICert6 := mkRad2Cert L2472Lo L2472Hi L2472Cq L2472Wq

def L2472W : Fin 6 → PInt := rad2W L2472Cert

theorem L2472W_le : ∀ i, (L2472Cert.wq i).toQ ≤ (L2472W i).toQ := rad2W_le _

theorem L2472W_nonneg : ∀ i, 0 ≤ (L2472Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2472Wq i).toQ := by fin_cases i <;> norm_num [L2472Wq, QR.toQ]
  exact h

theorem L2472Shape : L2472Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2472Hlo : ∀ i, ((L2472Lo i).toQ : ℝ) ≤ ((L2472Cq i).toQ : ℝ) := by
  intro i
  have h : (L2472Lo i).toQ ≤ (L2472Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2472Hhi : ∀ i, ((L2472Cq i).toQ : ℝ) ≤ ((L2472Hi i).toQ : ℝ) := by
  intro i
  have h : (L2472Cq i).toQ ≤ (L2472Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2472Hwlo : ∀ i, ((L2472Cq i).toQ : ℝ) - ((L2472Lo i).toQ : ℝ) ≤ ((L2472Wq i).toQ : ℝ) := by
  intro i
  have h : (L2472Cq i).toQ - (L2472Lo i).toQ ≤ (L2472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2472Hwhi : ∀ i, ((L2472Hi i).toQ : ℝ) - ((L2472Cq i).toQ : ℝ) ≤ ((L2472Wq i).toQ : ℝ) := by
  intro i
  have h : (L2472Hi i).toQ - (L2472Cq i).toQ ≤ (L2472Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2472Ctx : NLCtx L2472Cert :=
  mkCtx L2472Cert L2472Hlo L2472Hhi L2472Hwlo L2472Hwhi

/-- **The packed terminal accepts `L2472`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2472Term : pCheckTerm L2472W L2472Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2472TermPos : ∀ x ∈ L2472Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2472Ctx) L2472W_le L2472W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2472Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2472Shape pshapes_len)
    L2472Shape hpos hfoldPS L2472Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2472Bank {x : Fin 6 → ℝ} (hx : x ∈ L2472Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2472TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2473 -/

def L2473Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2473Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2473Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2473Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2473Cert : NLICert6 := mkRad2Cert L2473Lo L2473Hi L2473Cq L2473Wq

def L2473W : Fin 6 → PInt := rad2W L2473Cert

theorem L2473W_le : ∀ i, (L2473Cert.wq i).toQ ≤ (L2473W i).toQ := rad2W_le _

theorem L2473W_nonneg : ∀ i, 0 ≤ (L2473Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2473Wq i).toQ := by fin_cases i <;> norm_num [L2473Wq, QR.toQ]
  exact h

theorem L2473Shape : L2473Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2473Hlo : ∀ i, ((L2473Lo i).toQ : ℝ) ≤ ((L2473Cq i).toQ : ℝ) := by
  intro i
  have h : (L2473Lo i).toQ ≤ (L2473Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2473Hhi : ∀ i, ((L2473Cq i).toQ : ℝ) ≤ ((L2473Hi i).toQ : ℝ) := by
  intro i
  have h : (L2473Cq i).toQ ≤ (L2473Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2473Hwlo : ∀ i, ((L2473Cq i).toQ : ℝ) - ((L2473Lo i).toQ : ℝ) ≤ ((L2473Wq i).toQ : ℝ) := by
  intro i
  have h : (L2473Cq i).toQ - (L2473Lo i).toQ ≤ (L2473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2473Hwhi : ∀ i, ((L2473Hi i).toQ : ℝ) - ((L2473Cq i).toQ : ℝ) ≤ ((L2473Wq i).toQ : ℝ) := by
  intro i
  have h : (L2473Hi i).toQ - (L2473Cq i).toQ ≤ (L2473Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2473Ctx : NLCtx L2473Cert :=
  mkCtx L2473Cert L2473Hlo L2473Hhi L2473Hwlo L2473Hwhi

/-- **The packed terminal accepts `L2473`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2473Term : pCheckTerm L2473W L2473Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2473TermPos : ∀ x ∈ L2473Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2473Ctx) L2473W_le L2473W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2473Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2473Shape pshapes_len)
    L2473Shape hpos hfoldPS L2473Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2473Bank {x : Fin 6 → ℝ} (hx : x ∈ L2473Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2473TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2474 -/

def L2474Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2474Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2474Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2474Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2474Cert : NLICert6 := mkRad2Cert L2474Lo L2474Hi L2474Cq L2474Wq

def L2474W : Fin 6 → PInt := rad2W L2474Cert

theorem L2474W_le : ∀ i, (L2474Cert.wq i).toQ ≤ (L2474W i).toQ := rad2W_le _

theorem L2474W_nonneg : ∀ i, 0 ≤ (L2474Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2474Wq i).toQ := by fin_cases i <;> norm_num [L2474Wq, QR.toQ]
  exact h

theorem L2474Shape : L2474Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2474Hlo : ∀ i, ((L2474Lo i).toQ : ℝ) ≤ ((L2474Cq i).toQ : ℝ) := by
  intro i
  have h : (L2474Lo i).toQ ≤ (L2474Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2474Hhi : ∀ i, ((L2474Cq i).toQ : ℝ) ≤ ((L2474Hi i).toQ : ℝ) := by
  intro i
  have h : (L2474Cq i).toQ ≤ (L2474Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2474Hwlo : ∀ i, ((L2474Cq i).toQ : ℝ) - ((L2474Lo i).toQ : ℝ) ≤ ((L2474Wq i).toQ : ℝ) := by
  intro i
  have h : (L2474Cq i).toQ - (L2474Lo i).toQ ≤ (L2474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2474Hwhi : ∀ i, ((L2474Hi i).toQ : ℝ) - ((L2474Cq i).toQ : ℝ) ≤ ((L2474Wq i).toQ : ℝ) := by
  intro i
  have h : (L2474Hi i).toQ - (L2474Cq i).toQ ≤ (L2474Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2474Ctx : NLCtx L2474Cert :=
  mkCtx L2474Cert L2474Hlo L2474Hhi L2474Hwlo L2474Hwhi

/-- **The packed terminal accepts `L2474`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2474Term : pCheckTerm L2474W L2474Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2474TermPos : ∀ x ∈ L2474Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2474Ctx) L2474W_le L2474W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2474Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2474Shape pshapes_len)
    L2474Shape hpos hfoldPS L2474Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2474Bank {x : Fin 6 → ℝ} (hx : x ∈ L2474Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2474TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2475 -/

def L2475Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2475Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2475Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2475Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2475Cert : NLICert6 := mkRad2Cert L2475Lo L2475Hi L2475Cq L2475Wq

def L2475W : Fin 6 → PInt := rad2W L2475Cert

theorem L2475W_le : ∀ i, (L2475Cert.wq i).toQ ≤ (L2475W i).toQ := rad2W_le _

theorem L2475W_nonneg : ∀ i, 0 ≤ (L2475Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2475Wq i).toQ := by fin_cases i <;> norm_num [L2475Wq, QR.toQ]
  exact h

theorem L2475Shape : L2475Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2475Hlo : ∀ i, ((L2475Lo i).toQ : ℝ) ≤ ((L2475Cq i).toQ : ℝ) := by
  intro i
  have h : (L2475Lo i).toQ ≤ (L2475Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2475Hhi : ∀ i, ((L2475Cq i).toQ : ℝ) ≤ ((L2475Hi i).toQ : ℝ) := by
  intro i
  have h : (L2475Cq i).toQ ≤ (L2475Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2475Hwlo : ∀ i, ((L2475Cq i).toQ : ℝ) - ((L2475Lo i).toQ : ℝ) ≤ ((L2475Wq i).toQ : ℝ) := by
  intro i
  have h : (L2475Cq i).toQ - (L2475Lo i).toQ ≤ (L2475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2475Hwhi : ∀ i, ((L2475Hi i).toQ : ℝ) - ((L2475Cq i).toQ : ℝ) ≤ ((L2475Wq i).toQ : ℝ) := by
  intro i
  have h : (L2475Hi i).toQ - (L2475Cq i).toQ ≤ (L2475Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2475Ctx : NLCtx L2475Cert :=
  mkCtx L2475Cert L2475Hlo L2475Hhi L2475Hwlo L2475Hwhi

/-- **The packed terminal accepts `L2475`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2475Term : pCheckTerm L2475W L2475Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2475TermPos : ∀ x ∈ L2475Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2475Ctx) L2475W_le L2475W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2475Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2475Shape pshapes_len)
    L2475Shape hpos hfoldPS L2475Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2475Bank {x : Fin 6 → ℝ} (hx : x ∈ L2475Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2475TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2476 -/

def L2476Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2476Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2476Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2476Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2476Cert : NLICert6 := mkRad2Cert L2476Lo L2476Hi L2476Cq L2476Wq

def L2476W : Fin 6 → PInt := rad2W L2476Cert

theorem L2476W_le : ∀ i, (L2476Cert.wq i).toQ ≤ (L2476W i).toQ := rad2W_le _

theorem L2476W_nonneg : ∀ i, 0 ≤ (L2476Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2476Wq i).toQ := by fin_cases i <;> norm_num [L2476Wq, QR.toQ]
  exact h

theorem L2476Shape : L2476Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2476Hlo : ∀ i, ((L2476Lo i).toQ : ℝ) ≤ ((L2476Cq i).toQ : ℝ) := by
  intro i
  have h : (L2476Lo i).toQ ≤ (L2476Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2476Hhi : ∀ i, ((L2476Cq i).toQ : ℝ) ≤ ((L2476Hi i).toQ : ℝ) := by
  intro i
  have h : (L2476Cq i).toQ ≤ (L2476Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2476Hwlo : ∀ i, ((L2476Cq i).toQ : ℝ) - ((L2476Lo i).toQ : ℝ) ≤ ((L2476Wq i).toQ : ℝ) := by
  intro i
  have h : (L2476Cq i).toQ - (L2476Lo i).toQ ≤ (L2476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2476Hwhi : ∀ i, ((L2476Hi i).toQ : ℝ) - ((L2476Cq i).toQ : ℝ) ≤ ((L2476Wq i).toQ : ℝ) := by
  intro i
  have h : (L2476Hi i).toQ - (L2476Cq i).toQ ≤ (L2476Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2476Ctx : NLCtx L2476Cert :=
  mkCtx L2476Cert L2476Hlo L2476Hhi L2476Hwlo L2476Hwhi

/-- **The packed terminal accepts `L2476`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2476Term : pCheckTerm L2476W L2476Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2476TermPos : ∀ x ∈ L2476Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2476Ctx) L2476W_le L2476W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2476Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2476Shape pshapes_len)
    L2476Shape hpos hfoldPS L2476Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2476Bank {x : Fin 6 → ℝ} (hx : x ∈ L2476Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2476TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2477 -/

def L2477Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2477Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2477Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2477Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2477Cert : NLICert6 := mkRad2Cert L2477Lo L2477Hi L2477Cq L2477Wq

def L2477W : Fin 6 → PInt := rad2W L2477Cert

theorem L2477W_le : ∀ i, (L2477Cert.wq i).toQ ≤ (L2477W i).toQ := rad2W_le _

theorem L2477W_nonneg : ∀ i, 0 ≤ (L2477Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2477Wq i).toQ := by fin_cases i <;> norm_num [L2477Wq, QR.toQ]
  exact h

theorem L2477Shape : L2477Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2477Hlo : ∀ i, ((L2477Lo i).toQ : ℝ) ≤ ((L2477Cq i).toQ : ℝ) := by
  intro i
  have h : (L2477Lo i).toQ ≤ (L2477Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2477Hhi : ∀ i, ((L2477Cq i).toQ : ℝ) ≤ ((L2477Hi i).toQ : ℝ) := by
  intro i
  have h : (L2477Cq i).toQ ≤ (L2477Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2477Hwlo : ∀ i, ((L2477Cq i).toQ : ℝ) - ((L2477Lo i).toQ : ℝ) ≤ ((L2477Wq i).toQ : ℝ) := by
  intro i
  have h : (L2477Cq i).toQ - (L2477Lo i).toQ ≤ (L2477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2477Hwhi : ∀ i, ((L2477Hi i).toQ : ℝ) - ((L2477Cq i).toQ : ℝ) ≤ ((L2477Wq i).toQ : ℝ) := by
  intro i
  have h : (L2477Hi i).toQ - (L2477Cq i).toQ ≤ (L2477Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2477Ctx : NLCtx L2477Cert :=
  mkCtx L2477Cert L2477Hlo L2477Hhi L2477Hwlo L2477Hwhi

/-- **The packed terminal accepts `L2477`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2477Term : pCheckTerm L2477W L2477Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2477TermPos : ∀ x ∈ L2477Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2477Ctx) L2477W_le L2477W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2477Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2477Shape pshapes_len)
    L2477Shape hpos hfoldPS L2477Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2477Bank {x : Fin 6 → ℝ} (hx : x ∈ L2477Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2477TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2478 -/

def L2478Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2478Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2478Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2478Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2478Cert : NLICert6 := mkRad2Cert L2478Lo L2478Hi L2478Cq L2478Wq

def L2478W : Fin 6 → PInt := rad2W L2478Cert

theorem L2478W_le : ∀ i, (L2478Cert.wq i).toQ ≤ (L2478W i).toQ := rad2W_le _

theorem L2478W_nonneg : ∀ i, 0 ≤ (L2478Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2478Wq i).toQ := by fin_cases i <;> norm_num [L2478Wq, QR.toQ]
  exact h

theorem L2478Shape : L2478Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2478Hlo : ∀ i, ((L2478Lo i).toQ : ℝ) ≤ ((L2478Cq i).toQ : ℝ) := by
  intro i
  have h : (L2478Lo i).toQ ≤ (L2478Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2478Hhi : ∀ i, ((L2478Cq i).toQ : ℝ) ≤ ((L2478Hi i).toQ : ℝ) := by
  intro i
  have h : (L2478Cq i).toQ ≤ (L2478Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2478Hwlo : ∀ i, ((L2478Cq i).toQ : ℝ) - ((L2478Lo i).toQ : ℝ) ≤ ((L2478Wq i).toQ : ℝ) := by
  intro i
  have h : (L2478Cq i).toQ - (L2478Lo i).toQ ≤ (L2478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2478Hwhi : ∀ i, ((L2478Hi i).toQ : ℝ) - ((L2478Cq i).toQ : ℝ) ≤ ((L2478Wq i).toQ : ℝ) := by
  intro i
  have h : (L2478Hi i).toQ - (L2478Cq i).toQ ≤ (L2478Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2478Ctx : NLCtx L2478Cert :=
  mkCtx L2478Cert L2478Hlo L2478Hhi L2478Hwlo L2478Hwhi

/-- **The packed terminal accepts `L2478`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2478Term : pCheckTerm L2478W L2478Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2478TermPos : ∀ x ∈ L2478Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2478Ctx) L2478W_le L2478W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2478Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2478Shape pshapes_len)
    L2478Shape hpos hfoldPS L2478Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2478Bank {x : Fin 6 → ℝ} (hx : x ∈ L2478Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2478TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2479 -/

def L2479Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2479Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2479Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2479Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2479Cert : NLICert6 := mkRad2Cert L2479Lo L2479Hi L2479Cq L2479Wq

def L2479W : Fin 6 → PInt := rad2W L2479Cert

theorem L2479W_le : ∀ i, (L2479Cert.wq i).toQ ≤ (L2479W i).toQ := rad2W_le _

theorem L2479W_nonneg : ∀ i, 0 ≤ (L2479Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2479Wq i).toQ := by fin_cases i <;> norm_num [L2479Wq, QR.toQ]
  exact h

theorem L2479Shape : L2479Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2479Hlo : ∀ i, ((L2479Lo i).toQ : ℝ) ≤ ((L2479Cq i).toQ : ℝ) := by
  intro i
  have h : (L2479Lo i).toQ ≤ (L2479Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2479Hhi : ∀ i, ((L2479Cq i).toQ : ℝ) ≤ ((L2479Hi i).toQ : ℝ) := by
  intro i
  have h : (L2479Cq i).toQ ≤ (L2479Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2479Hwlo : ∀ i, ((L2479Cq i).toQ : ℝ) - ((L2479Lo i).toQ : ℝ) ≤ ((L2479Wq i).toQ : ℝ) := by
  intro i
  have h : (L2479Cq i).toQ - (L2479Lo i).toQ ≤ (L2479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2479Hwhi : ∀ i, ((L2479Hi i).toQ : ℝ) - ((L2479Cq i).toQ : ℝ) ≤ ((L2479Wq i).toQ : ℝ) := by
  intro i
  have h : (L2479Hi i).toQ - (L2479Cq i).toQ ≤ (L2479Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2479Ctx : NLCtx L2479Cert :=
  mkCtx L2479Cert L2479Hlo L2479Hhi L2479Hwlo L2479Hwhi

/-- **The packed terminal accepts `L2479`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2479Term : pCheckTerm L2479W L2479Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2479TermPos : ∀ x ∈ L2479Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2479Ctx) L2479W_le L2479W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2479Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2479Shape pshapes_len)
    L2479Shape hpos hfoldPS L2479Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2479Bank {x : Fin 6 → ℝ} (hx : x ∈ L2479Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2479TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
