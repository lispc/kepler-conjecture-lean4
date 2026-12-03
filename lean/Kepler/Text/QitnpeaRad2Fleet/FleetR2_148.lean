/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_148 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2368 -/

def L2368Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2368Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2368Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2368Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2368Cert : NLICert6 := mkRad2Cert L2368Lo L2368Hi L2368Cq L2368Wq

def L2368W : Fin 6 → PInt := rad2W L2368Cert

theorem L2368W_le : ∀ i, (L2368Cert.wq i).toQ ≤ (L2368W i).toQ := rad2W_le _

theorem L2368W_nonneg : ∀ i, 0 ≤ (L2368Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2368Wq i).toQ := by fin_cases i <;> norm_num [L2368Wq, QR.toQ]
  exact h

theorem L2368Shape : L2368Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2368Hlo : ∀ i, ((L2368Lo i).toQ : ℝ) ≤ ((L2368Cq i).toQ : ℝ) := by
  intro i
  have h : (L2368Lo i).toQ ≤ (L2368Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2368Hhi : ∀ i, ((L2368Cq i).toQ : ℝ) ≤ ((L2368Hi i).toQ : ℝ) := by
  intro i
  have h : (L2368Cq i).toQ ≤ (L2368Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2368Hwlo : ∀ i, ((L2368Cq i).toQ : ℝ) - ((L2368Lo i).toQ : ℝ) ≤ ((L2368Wq i).toQ : ℝ) := by
  intro i
  have h : (L2368Cq i).toQ - (L2368Lo i).toQ ≤ (L2368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2368Hwhi : ∀ i, ((L2368Hi i).toQ : ℝ) - ((L2368Cq i).toQ : ℝ) ≤ ((L2368Wq i).toQ : ℝ) := by
  intro i
  have h : (L2368Hi i).toQ - (L2368Cq i).toQ ≤ (L2368Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2368Ctx : NLCtx L2368Cert :=
  mkCtx L2368Cert L2368Hlo L2368Hhi L2368Hwlo L2368Hwhi

/-- **The packed terminal accepts `L2368`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2368Term : pCheckTerm L2368W L2368Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2368TermPos : ∀ x ∈ L2368Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2368Ctx) L2368W_le L2368W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2368Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2368Shape pshapes_len)
    L2368Shape hpos hfoldPS L2368Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2368Bank {x : Fin 6 → ℝ} (hx : x ∈ L2368Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2368TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2369 -/

def L2369Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2369Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2369Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2369Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2369Cert : NLICert6 := mkRad2Cert L2369Lo L2369Hi L2369Cq L2369Wq

def L2369W : Fin 6 → PInt := rad2W L2369Cert

theorem L2369W_le : ∀ i, (L2369Cert.wq i).toQ ≤ (L2369W i).toQ := rad2W_le _

theorem L2369W_nonneg : ∀ i, 0 ≤ (L2369Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2369Wq i).toQ := by fin_cases i <;> norm_num [L2369Wq, QR.toQ]
  exact h

theorem L2369Shape : L2369Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2369Hlo : ∀ i, ((L2369Lo i).toQ : ℝ) ≤ ((L2369Cq i).toQ : ℝ) := by
  intro i
  have h : (L2369Lo i).toQ ≤ (L2369Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2369Hhi : ∀ i, ((L2369Cq i).toQ : ℝ) ≤ ((L2369Hi i).toQ : ℝ) := by
  intro i
  have h : (L2369Cq i).toQ ≤ (L2369Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2369Hwlo : ∀ i, ((L2369Cq i).toQ : ℝ) - ((L2369Lo i).toQ : ℝ) ≤ ((L2369Wq i).toQ : ℝ) := by
  intro i
  have h : (L2369Cq i).toQ - (L2369Lo i).toQ ≤ (L2369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2369Hwhi : ∀ i, ((L2369Hi i).toQ : ℝ) - ((L2369Cq i).toQ : ℝ) ≤ ((L2369Wq i).toQ : ℝ) := by
  intro i
  have h : (L2369Hi i).toQ - (L2369Cq i).toQ ≤ (L2369Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2369Ctx : NLCtx L2369Cert :=
  mkCtx L2369Cert L2369Hlo L2369Hhi L2369Hwlo L2369Hwhi

/-- **The packed terminal accepts `L2369`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2369Term : pCheckTerm L2369W L2369Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2369TermPos : ∀ x ∈ L2369Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2369Ctx) L2369W_le L2369W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2369Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2369Shape pshapes_len)
    L2369Shape hpos hfoldPS L2369Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2369Bank {x : Fin 6 → ℝ} (hx : x ∈ L2369Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2369TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2370 -/

def L2370Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2370Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2370Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2370Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2370Cert : NLICert6 := mkRad2Cert L2370Lo L2370Hi L2370Cq L2370Wq

def L2370W : Fin 6 → PInt := rad2W L2370Cert

theorem L2370W_le : ∀ i, (L2370Cert.wq i).toQ ≤ (L2370W i).toQ := rad2W_le _

theorem L2370W_nonneg : ∀ i, 0 ≤ (L2370Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2370Wq i).toQ := by fin_cases i <;> norm_num [L2370Wq, QR.toQ]
  exact h

theorem L2370Shape : L2370Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2370Hlo : ∀ i, ((L2370Lo i).toQ : ℝ) ≤ ((L2370Cq i).toQ : ℝ) := by
  intro i
  have h : (L2370Lo i).toQ ≤ (L2370Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2370Hhi : ∀ i, ((L2370Cq i).toQ : ℝ) ≤ ((L2370Hi i).toQ : ℝ) := by
  intro i
  have h : (L2370Cq i).toQ ≤ (L2370Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2370Hwlo : ∀ i, ((L2370Cq i).toQ : ℝ) - ((L2370Lo i).toQ : ℝ) ≤ ((L2370Wq i).toQ : ℝ) := by
  intro i
  have h : (L2370Cq i).toQ - (L2370Lo i).toQ ≤ (L2370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2370Hwhi : ∀ i, ((L2370Hi i).toQ : ℝ) - ((L2370Cq i).toQ : ℝ) ≤ ((L2370Wq i).toQ : ℝ) := by
  intro i
  have h : (L2370Hi i).toQ - (L2370Cq i).toQ ≤ (L2370Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2370Ctx : NLCtx L2370Cert :=
  mkCtx L2370Cert L2370Hlo L2370Hhi L2370Hwlo L2370Hwhi

/-- **The packed terminal accepts `L2370`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2370Term : pCheckTerm L2370W L2370Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2370TermPos : ∀ x ∈ L2370Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2370Ctx) L2370W_le L2370W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2370Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2370Shape pshapes_len)
    L2370Shape hpos hfoldPS L2370Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2370Bank {x : Fin 6 → ℝ} (hx : x ∈ L2370Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2370TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2371 -/

def L2371Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2371Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2371Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2371Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2371Cert : NLICert6 := mkRad2Cert L2371Lo L2371Hi L2371Cq L2371Wq

def L2371W : Fin 6 → PInt := rad2W L2371Cert

theorem L2371W_le : ∀ i, (L2371Cert.wq i).toQ ≤ (L2371W i).toQ := rad2W_le _

theorem L2371W_nonneg : ∀ i, 0 ≤ (L2371Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2371Wq i).toQ := by fin_cases i <;> norm_num [L2371Wq, QR.toQ]
  exact h

theorem L2371Shape : L2371Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2371Hlo : ∀ i, ((L2371Lo i).toQ : ℝ) ≤ ((L2371Cq i).toQ : ℝ) := by
  intro i
  have h : (L2371Lo i).toQ ≤ (L2371Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2371Hhi : ∀ i, ((L2371Cq i).toQ : ℝ) ≤ ((L2371Hi i).toQ : ℝ) := by
  intro i
  have h : (L2371Cq i).toQ ≤ (L2371Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2371Hwlo : ∀ i, ((L2371Cq i).toQ : ℝ) - ((L2371Lo i).toQ : ℝ) ≤ ((L2371Wq i).toQ : ℝ) := by
  intro i
  have h : (L2371Cq i).toQ - (L2371Lo i).toQ ≤ (L2371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2371Hwhi : ∀ i, ((L2371Hi i).toQ : ℝ) - ((L2371Cq i).toQ : ℝ) ≤ ((L2371Wq i).toQ : ℝ) := by
  intro i
  have h : (L2371Hi i).toQ - (L2371Cq i).toQ ≤ (L2371Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2371Ctx : NLCtx L2371Cert :=
  mkCtx L2371Cert L2371Hlo L2371Hhi L2371Hwlo L2371Hwhi

/-- **The packed terminal accepts `L2371`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2371Term : pCheckTerm L2371W L2371Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2371TermPos : ∀ x ∈ L2371Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2371Ctx) L2371W_le L2371W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2371Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2371Shape pshapes_len)
    L2371Shape hpos hfoldPS L2371Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2371Bank {x : Fin 6 → ℝ} (hx : x ∈ L2371Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2371TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2372 -/

def L2372Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2372Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2372Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2372Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2372Cert : NLICert6 := mkRad2Cert L2372Lo L2372Hi L2372Cq L2372Wq

def L2372W : Fin 6 → PInt := rad2W L2372Cert

theorem L2372W_le : ∀ i, (L2372Cert.wq i).toQ ≤ (L2372W i).toQ := rad2W_le _

theorem L2372W_nonneg : ∀ i, 0 ≤ (L2372Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2372Wq i).toQ := by fin_cases i <;> norm_num [L2372Wq, QR.toQ]
  exact h

theorem L2372Shape : L2372Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2372Hlo : ∀ i, ((L2372Lo i).toQ : ℝ) ≤ ((L2372Cq i).toQ : ℝ) := by
  intro i
  have h : (L2372Lo i).toQ ≤ (L2372Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2372Hhi : ∀ i, ((L2372Cq i).toQ : ℝ) ≤ ((L2372Hi i).toQ : ℝ) := by
  intro i
  have h : (L2372Cq i).toQ ≤ (L2372Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2372Hwlo : ∀ i, ((L2372Cq i).toQ : ℝ) - ((L2372Lo i).toQ : ℝ) ≤ ((L2372Wq i).toQ : ℝ) := by
  intro i
  have h : (L2372Cq i).toQ - (L2372Lo i).toQ ≤ (L2372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2372Hwhi : ∀ i, ((L2372Hi i).toQ : ℝ) - ((L2372Cq i).toQ : ℝ) ≤ ((L2372Wq i).toQ : ℝ) := by
  intro i
  have h : (L2372Hi i).toQ - (L2372Cq i).toQ ≤ (L2372Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2372Ctx : NLCtx L2372Cert :=
  mkCtx L2372Cert L2372Hlo L2372Hhi L2372Hwlo L2372Hwhi

/-- **The packed terminal accepts `L2372`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2372Term : pCheckTerm L2372W L2372Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2372TermPos : ∀ x ∈ L2372Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2372Ctx) L2372W_le L2372W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2372Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2372Shape pshapes_len)
    L2372Shape hpos hfoldPS L2372Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2372Bank {x : Fin 6 → ℝ} (hx : x ∈ L2372Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2372TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2373 -/

def L2373Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2373Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2373Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2373Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2373Cert : NLICert6 := mkRad2Cert L2373Lo L2373Hi L2373Cq L2373Wq

def L2373W : Fin 6 → PInt := rad2W L2373Cert

theorem L2373W_le : ∀ i, (L2373Cert.wq i).toQ ≤ (L2373W i).toQ := rad2W_le _

theorem L2373W_nonneg : ∀ i, 0 ≤ (L2373Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2373Wq i).toQ := by fin_cases i <;> norm_num [L2373Wq, QR.toQ]
  exact h

theorem L2373Shape : L2373Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2373Hlo : ∀ i, ((L2373Lo i).toQ : ℝ) ≤ ((L2373Cq i).toQ : ℝ) := by
  intro i
  have h : (L2373Lo i).toQ ≤ (L2373Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2373Hhi : ∀ i, ((L2373Cq i).toQ : ℝ) ≤ ((L2373Hi i).toQ : ℝ) := by
  intro i
  have h : (L2373Cq i).toQ ≤ (L2373Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2373Hwlo : ∀ i, ((L2373Cq i).toQ : ℝ) - ((L2373Lo i).toQ : ℝ) ≤ ((L2373Wq i).toQ : ℝ) := by
  intro i
  have h : (L2373Cq i).toQ - (L2373Lo i).toQ ≤ (L2373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2373Hwhi : ∀ i, ((L2373Hi i).toQ : ℝ) - ((L2373Cq i).toQ : ℝ) ≤ ((L2373Wq i).toQ : ℝ) := by
  intro i
  have h : (L2373Hi i).toQ - (L2373Cq i).toQ ≤ (L2373Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2373Ctx : NLCtx L2373Cert :=
  mkCtx L2373Cert L2373Hlo L2373Hhi L2373Hwlo L2373Hwhi

/-- **The packed terminal accepts `L2373`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2373Term : pCheckTerm L2373W L2373Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2373TermPos : ∀ x ∈ L2373Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2373Ctx) L2373W_le L2373W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2373Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2373Shape pshapes_len)
    L2373Shape hpos hfoldPS L2373Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2373Bank {x : Fin 6 → ℝ} (hx : x ∈ L2373Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2373TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2374 -/

def L2374Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2374Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2374Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2374Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2374Cert : NLICert6 := mkRad2Cert L2374Lo L2374Hi L2374Cq L2374Wq

def L2374W : Fin 6 → PInt := rad2W L2374Cert

theorem L2374W_le : ∀ i, (L2374Cert.wq i).toQ ≤ (L2374W i).toQ := rad2W_le _

theorem L2374W_nonneg : ∀ i, 0 ≤ (L2374Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2374Wq i).toQ := by fin_cases i <;> norm_num [L2374Wq, QR.toQ]
  exact h

theorem L2374Shape : L2374Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2374Hlo : ∀ i, ((L2374Lo i).toQ : ℝ) ≤ ((L2374Cq i).toQ : ℝ) := by
  intro i
  have h : (L2374Lo i).toQ ≤ (L2374Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2374Hhi : ∀ i, ((L2374Cq i).toQ : ℝ) ≤ ((L2374Hi i).toQ : ℝ) := by
  intro i
  have h : (L2374Cq i).toQ ≤ (L2374Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2374Hwlo : ∀ i, ((L2374Cq i).toQ : ℝ) - ((L2374Lo i).toQ : ℝ) ≤ ((L2374Wq i).toQ : ℝ) := by
  intro i
  have h : (L2374Cq i).toQ - (L2374Lo i).toQ ≤ (L2374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2374Hwhi : ∀ i, ((L2374Hi i).toQ : ℝ) - ((L2374Cq i).toQ : ℝ) ≤ ((L2374Wq i).toQ : ℝ) := by
  intro i
  have h : (L2374Hi i).toQ - (L2374Cq i).toQ ≤ (L2374Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2374Ctx : NLCtx L2374Cert :=
  mkCtx L2374Cert L2374Hlo L2374Hhi L2374Hwlo L2374Hwhi

/-- **The packed terminal accepts `L2374`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2374Term : pCheckTerm L2374W L2374Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2374TermPos : ∀ x ∈ L2374Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2374Ctx) L2374W_le L2374W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2374Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2374Shape pshapes_len)
    L2374Shape hpos hfoldPS L2374Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2374Bank {x : Fin 6 → ℝ} (hx : x ∈ L2374Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2374TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2375 -/

def L2375Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2375Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2375Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2375Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2375Cert : NLICert6 := mkRad2Cert L2375Lo L2375Hi L2375Cq L2375Wq

def L2375W : Fin 6 → PInt := rad2W L2375Cert

theorem L2375W_le : ∀ i, (L2375Cert.wq i).toQ ≤ (L2375W i).toQ := rad2W_le _

theorem L2375W_nonneg : ∀ i, 0 ≤ (L2375Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2375Wq i).toQ := by fin_cases i <;> norm_num [L2375Wq, QR.toQ]
  exact h

theorem L2375Shape : L2375Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2375Hlo : ∀ i, ((L2375Lo i).toQ : ℝ) ≤ ((L2375Cq i).toQ : ℝ) := by
  intro i
  have h : (L2375Lo i).toQ ≤ (L2375Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2375Hhi : ∀ i, ((L2375Cq i).toQ : ℝ) ≤ ((L2375Hi i).toQ : ℝ) := by
  intro i
  have h : (L2375Cq i).toQ ≤ (L2375Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2375Hwlo : ∀ i, ((L2375Cq i).toQ : ℝ) - ((L2375Lo i).toQ : ℝ) ≤ ((L2375Wq i).toQ : ℝ) := by
  intro i
  have h : (L2375Cq i).toQ - (L2375Lo i).toQ ≤ (L2375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2375Hwhi : ∀ i, ((L2375Hi i).toQ : ℝ) - ((L2375Cq i).toQ : ℝ) ≤ ((L2375Wq i).toQ : ℝ) := by
  intro i
  have h : (L2375Hi i).toQ - (L2375Cq i).toQ ≤ (L2375Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2375Ctx : NLCtx L2375Cert :=
  mkCtx L2375Cert L2375Hlo L2375Hhi L2375Hwlo L2375Hwhi

/-- **The packed terminal accepts `L2375`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2375Term : pCheckTerm L2375W L2375Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2375TermPos : ∀ x ∈ L2375Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2375Ctx) L2375W_le L2375W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2375Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2375Shape pshapes_len)
    L2375Shape hpos hfoldPS L2375Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2375Bank {x : Fin 6 → ℝ} (hx : x ∈ L2375Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2375TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2376 -/

def L2376Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2376Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2376Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2376Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2376Cert : NLICert6 := mkRad2Cert L2376Lo L2376Hi L2376Cq L2376Wq

def L2376W : Fin 6 → PInt := rad2W L2376Cert

theorem L2376W_le : ∀ i, (L2376Cert.wq i).toQ ≤ (L2376W i).toQ := rad2W_le _

theorem L2376W_nonneg : ∀ i, 0 ≤ (L2376Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2376Wq i).toQ := by fin_cases i <;> norm_num [L2376Wq, QR.toQ]
  exact h

theorem L2376Shape : L2376Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2376Hlo : ∀ i, ((L2376Lo i).toQ : ℝ) ≤ ((L2376Cq i).toQ : ℝ) := by
  intro i
  have h : (L2376Lo i).toQ ≤ (L2376Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2376Hhi : ∀ i, ((L2376Cq i).toQ : ℝ) ≤ ((L2376Hi i).toQ : ℝ) := by
  intro i
  have h : (L2376Cq i).toQ ≤ (L2376Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2376Hwlo : ∀ i, ((L2376Cq i).toQ : ℝ) - ((L2376Lo i).toQ : ℝ) ≤ ((L2376Wq i).toQ : ℝ) := by
  intro i
  have h : (L2376Cq i).toQ - (L2376Lo i).toQ ≤ (L2376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2376Hwhi : ∀ i, ((L2376Hi i).toQ : ℝ) - ((L2376Cq i).toQ : ℝ) ≤ ((L2376Wq i).toQ : ℝ) := by
  intro i
  have h : (L2376Hi i).toQ - (L2376Cq i).toQ ≤ (L2376Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2376Ctx : NLCtx L2376Cert :=
  mkCtx L2376Cert L2376Hlo L2376Hhi L2376Hwlo L2376Hwhi

/-- **The packed terminal accepts `L2376`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2376Term : pCheckTerm L2376W L2376Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2376TermPos : ∀ x ∈ L2376Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2376Ctx) L2376W_le L2376W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2376Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2376Shape pshapes_len)
    L2376Shape hpos hfoldPS L2376Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2376Bank {x : Fin 6 → ℝ} (hx : x ∈ L2376Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2376TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2377 -/

def L2377Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2377Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2377Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2377Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2377Cert : NLICert6 := mkRad2Cert L2377Lo L2377Hi L2377Cq L2377Wq

def L2377W : Fin 6 → PInt := rad2W L2377Cert

theorem L2377W_le : ∀ i, (L2377Cert.wq i).toQ ≤ (L2377W i).toQ := rad2W_le _

theorem L2377W_nonneg : ∀ i, 0 ≤ (L2377Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2377Wq i).toQ := by fin_cases i <;> norm_num [L2377Wq, QR.toQ]
  exact h

theorem L2377Shape : L2377Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2377Hlo : ∀ i, ((L2377Lo i).toQ : ℝ) ≤ ((L2377Cq i).toQ : ℝ) := by
  intro i
  have h : (L2377Lo i).toQ ≤ (L2377Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2377Hhi : ∀ i, ((L2377Cq i).toQ : ℝ) ≤ ((L2377Hi i).toQ : ℝ) := by
  intro i
  have h : (L2377Cq i).toQ ≤ (L2377Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2377Hwlo : ∀ i, ((L2377Cq i).toQ : ℝ) - ((L2377Lo i).toQ : ℝ) ≤ ((L2377Wq i).toQ : ℝ) := by
  intro i
  have h : (L2377Cq i).toQ - (L2377Lo i).toQ ≤ (L2377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2377Hwhi : ∀ i, ((L2377Hi i).toQ : ℝ) - ((L2377Cq i).toQ : ℝ) ≤ ((L2377Wq i).toQ : ℝ) := by
  intro i
  have h : (L2377Hi i).toQ - (L2377Cq i).toQ ≤ (L2377Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2377Ctx : NLCtx L2377Cert :=
  mkCtx L2377Cert L2377Hlo L2377Hhi L2377Hwlo L2377Hwhi

/-- **The packed terminal accepts `L2377`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2377Term : pCheckTerm L2377W L2377Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2377TermPos : ∀ x ∈ L2377Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2377Ctx) L2377W_le L2377W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2377Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2377Shape pshapes_len)
    L2377Shape hpos hfoldPS L2377Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2377Bank {x : Fin 6 → ℝ} (hx : x ∈ L2377Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2377TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2378 -/

def L2378Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2378Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2378Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2378Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2378Cert : NLICert6 := mkRad2Cert L2378Lo L2378Hi L2378Cq L2378Wq

def L2378W : Fin 6 → PInt := rad2W L2378Cert

theorem L2378W_le : ∀ i, (L2378Cert.wq i).toQ ≤ (L2378W i).toQ := rad2W_le _

theorem L2378W_nonneg : ∀ i, 0 ≤ (L2378Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2378Wq i).toQ := by fin_cases i <;> norm_num [L2378Wq, QR.toQ]
  exact h

theorem L2378Shape : L2378Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2378Hlo : ∀ i, ((L2378Lo i).toQ : ℝ) ≤ ((L2378Cq i).toQ : ℝ) := by
  intro i
  have h : (L2378Lo i).toQ ≤ (L2378Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2378Hhi : ∀ i, ((L2378Cq i).toQ : ℝ) ≤ ((L2378Hi i).toQ : ℝ) := by
  intro i
  have h : (L2378Cq i).toQ ≤ (L2378Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2378Hwlo : ∀ i, ((L2378Cq i).toQ : ℝ) - ((L2378Lo i).toQ : ℝ) ≤ ((L2378Wq i).toQ : ℝ) := by
  intro i
  have h : (L2378Cq i).toQ - (L2378Lo i).toQ ≤ (L2378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2378Hwhi : ∀ i, ((L2378Hi i).toQ : ℝ) - ((L2378Cq i).toQ : ℝ) ≤ ((L2378Wq i).toQ : ℝ) := by
  intro i
  have h : (L2378Hi i).toQ - (L2378Cq i).toQ ≤ (L2378Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2378Ctx : NLCtx L2378Cert :=
  mkCtx L2378Cert L2378Hlo L2378Hhi L2378Hwlo L2378Hwhi

/-- **The packed terminal accepts `L2378`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2378Term : pCheckTerm L2378W L2378Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2378TermPos : ∀ x ∈ L2378Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2378Ctx) L2378W_le L2378W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2378Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2378Shape pshapes_len)
    L2378Shape hpos hfoldPS L2378Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2378Bank {x : Fin 6 → ℝ} (hx : x ∈ L2378Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2378TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2379 -/

def L2379Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2379Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2379Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2379Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2379Cert : NLICert6 := mkRad2Cert L2379Lo L2379Hi L2379Cq L2379Wq

def L2379W : Fin 6 → PInt := rad2W L2379Cert

theorem L2379W_le : ∀ i, (L2379Cert.wq i).toQ ≤ (L2379W i).toQ := rad2W_le _

theorem L2379W_nonneg : ∀ i, 0 ≤ (L2379Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2379Wq i).toQ := by fin_cases i <;> norm_num [L2379Wq, QR.toQ]
  exact h

theorem L2379Shape : L2379Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2379Hlo : ∀ i, ((L2379Lo i).toQ : ℝ) ≤ ((L2379Cq i).toQ : ℝ) := by
  intro i
  have h : (L2379Lo i).toQ ≤ (L2379Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2379Hhi : ∀ i, ((L2379Cq i).toQ : ℝ) ≤ ((L2379Hi i).toQ : ℝ) := by
  intro i
  have h : (L2379Cq i).toQ ≤ (L2379Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2379Hwlo : ∀ i, ((L2379Cq i).toQ : ℝ) - ((L2379Lo i).toQ : ℝ) ≤ ((L2379Wq i).toQ : ℝ) := by
  intro i
  have h : (L2379Cq i).toQ - (L2379Lo i).toQ ≤ (L2379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2379Hwhi : ∀ i, ((L2379Hi i).toQ : ℝ) - ((L2379Cq i).toQ : ℝ) ≤ ((L2379Wq i).toQ : ℝ) := by
  intro i
  have h : (L2379Hi i).toQ - (L2379Cq i).toQ ≤ (L2379Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2379Ctx : NLCtx L2379Cert :=
  mkCtx L2379Cert L2379Hlo L2379Hhi L2379Hwlo L2379Hwhi

/-- **The packed terminal accepts `L2379`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2379Term : pCheckTerm L2379W L2379Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2379TermPos : ∀ x ∈ L2379Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2379Ctx) L2379W_le L2379W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2379Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2379Shape pshapes_len)
    L2379Shape hpos hfoldPS L2379Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2379Bank {x : Fin 6 → ℝ} (hx : x ∈ L2379Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2379TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2380 -/

def L2380Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2380Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2380Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2380Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2380Cert : NLICert6 := mkRad2Cert L2380Lo L2380Hi L2380Cq L2380Wq

def L2380W : Fin 6 → PInt := rad2W L2380Cert

theorem L2380W_le : ∀ i, (L2380Cert.wq i).toQ ≤ (L2380W i).toQ := rad2W_le _

theorem L2380W_nonneg : ∀ i, 0 ≤ (L2380Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2380Wq i).toQ := by fin_cases i <;> norm_num [L2380Wq, QR.toQ]
  exact h

theorem L2380Shape : L2380Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2380Hlo : ∀ i, ((L2380Lo i).toQ : ℝ) ≤ ((L2380Cq i).toQ : ℝ) := by
  intro i
  have h : (L2380Lo i).toQ ≤ (L2380Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2380Hhi : ∀ i, ((L2380Cq i).toQ : ℝ) ≤ ((L2380Hi i).toQ : ℝ) := by
  intro i
  have h : (L2380Cq i).toQ ≤ (L2380Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2380Hwlo : ∀ i, ((L2380Cq i).toQ : ℝ) - ((L2380Lo i).toQ : ℝ) ≤ ((L2380Wq i).toQ : ℝ) := by
  intro i
  have h : (L2380Cq i).toQ - (L2380Lo i).toQ ≤ (L2380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2380Hwhi : ∀ i, ((L2380Hi i).toQ : ℝ) - ((L2380Cq i).toQ : ℝ) ≤ ((L2380Wq i).toQ : ℝ) := by
  intro i
  have h : (L2380Hi i).toQ - (L2380Cq i).toQ ≤ (L2380Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2380Ctx : NLCtx L2380Cert :=
  mkCtx L2380Cert L2380Hlo L2380Hhi L2380Hwlo L2380Hwhi

/-- **The packed terminal accepts `L2380`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2380Term : pCheckTerm L2380W L2380Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2380TermPos : ∀ x ∈ L2380Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2380Ctx) L2380W_le L2380W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2380Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2380Shape pshapes_len)
    L2380Shape hpos hfoldPS L2380Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2380Bank {x : Fin 6 → ℝ} (hx : x ∈ L2380Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2380TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2381 -/

def L2381Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2381Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2381Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2381Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2381Cert : NLICert6 := mkRad2Cert L2381Lo L2381Hi L2381Cq L2381Wq

def L2381W : Fin 6 → PInt := rad2W L2381Cert

theorem L2381W_le : ∀ i, (L2381Cert.wq i).toQ ≤ (L2381W i).toQ := rad2W_le _

theorem L2381W_nonneg : ∀ i, 0 ≤ (L2381Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2381Wq i).toQ := by fin_cases i <;> norm_num [L2381Wq, QR.toQ]
  exact h

theorem L2381Shape : L2381Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2381Hlo : ∀ i, ((L2381Lo i).toQ : ℝ) ≤ ((L2381Cq i).toQ : ℝ) := by
  intro i
  have h : (L2381Lo i).toQ ≤ (L2381Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2381Hhi : ∀ i, ((L2381Cq i).toQ : ℝ) ≤ ((L2381Hi i).toQ : ℝ) := by
  intro i
  have h : (L2381Cq i).toQ ≤ (L2381Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2381Hwlo : ∀ i, ((L2381Cq i).toQ : ℝ) - ((L2381Lo i).toQ : ℝ) ≤ ((L2381Wq i).toQ : ℝ) := by
  intro i
  have h : (L2381Cq i).toQ - (L2381Lo i).toQ ≤ (L2381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2381Hwhi : ∀ i, ((L2381Hi i).toQ : ℝ) - ((L2381Cq i).toQ : ℝ) ≤ ((L2381Wq i).toQ : ℝ) := by
  intro i
  have h : (L2381Hi i).toQ - (L2381Cq i).toQ ≤ (L2381Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2381Ctx : NLCtx L2381Cert :=
  mkCtx L2381Cert L2381Hlo L2381Hhi L2381Hwlo L2381Hwhi

/-- **The packed terminal accepts `L2381`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2381Term : pCheckTerm L2381W L2381Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2381TermPos : ∀ x ∈ L2381Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2381Ctx) L2381W_le L2381W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2381Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2381Shape pshapes_len)
    L2381Shape hpos hfoldPS L2381Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2381Bank {x : Fin 6 → ℝ} (hx : x ∈ L2381Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2381TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2382 -/

def L2382Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2382Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2382Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2382Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2382Cert : NLICert6 := mkRad2Cert L2382Lo L2382Hi L2382Cq L2382Wq

def L2382W : Fin 6 → PInt := rad2W L2382Cert

theorem L2382W_le : ∀ i, (L2382Cert.wq i).toQ ≤ (L2382W i).toQ := rad2W_le _

theorem L2382W_nonneg : ∀ i, 0 ≤ (L2382Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2382Wq i).toQ := by fin_cases i <;> norm_num [L2382Wq, QR.toQ]
  exact h

theorem L2382Shape : L2382Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2382Hlo : ∀ i, ((L2382Lo i).toQ : ℝ) ≤ ((L2382Cq i).toQ : ℝ) := by
  intro i
  have h : (L2382Lo i).toQ ≤ (L2382Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2382Hhi : ∀ i, ((L2382Cq i).toQ : ℝ) ≤ ((L2382Hi i).toQ : ℝ) := by
  intro i
  have h : (L2382Cq i).toQ ≤ (L2382Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2382Hwlo : ∀ i, ((L2382Cq i).toQ : ℝ) - ((L2382Lo i).toQ : ℝ) ≤ ((L2382Wq i).toQ : ℝ) := by
  intro i
  have h : (L2382Cq i).toQ - (L2382Lo i).toQ ≤ (L2382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2382Hwhi : ∀ i, ((L2382Hi i).toQ : ℝ) - ((L2382Cq i).toQ : ℝ) ≤ ((L2382Wq i).toQ : ℝ) := by
  intro i
  have h : (L2382Hi i).toQ - (L2382Cq i).toQ ≤ (L2382Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2382Ctx : NLCtx L2382Cert :=
  mkCtx L2382Cert L2382Hlo L2382Hhi L2382Hwlo L2382Hwhi

/-- **The packed terminal accepts `L2382`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2382Term : pCheckTerm L2382W L2382Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2382TermPos : ∀ x ∈ L2382Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2382Ctx) L2382W_le L2382W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2382Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2382Shape pshapes_len)
    L2382Shape hpos hfoldPS L2382Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2382Bank {x : Fin 6 → ℝ} (hx : x ∈ L2382Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2382TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2383 -/

def L2383Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2383Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2383Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2383Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2383Cert : NLICert6 := mkRad2Cert L2383Lo L2383Hi L2383Cq L2383Wq

def L2383W : Fin 6 → PInt := rad2W L2383Cert

theorem L2383W_le : ∀ i, (L2383Cert.wq i).toQ ≤ (L2383W i).toQ := rad2W_le _

theorem L2383W_nonneg : ∀ i, 0 ≤ (L2383Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2383Wq i).toQ := by fin_cases i <;> norm_num [L2383Wq, QR.toQ]
  exact h

theorem L2383Shape : L2383Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2383Hlo : ∀ i, ((L2383Lo i).toQ : ℝ) ≤ ((L2383Cq i).toQ : ℝ) := by
  intro i
  have h : (L2383Lo i).toQ ≤ (L2383Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2383Hhi : ∀ i, ((L2383Cq i).toQ : ℝ) ≤ ((L2383Hi i).toQ : ℝ) := by
  intro i
  have h : (L2383Cq i).toQ ≤ (L2383Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2383Hwlo : ∀ i, ((L2383Cq i).toQ : ℝ) - ((L2383Lo i).toQ : ℝ) ≤ ((L2383Wq i).toQ : ℝ) := by
  intro i
  have h : (L2383Cq i).toQ - (L2383Lo i).toQ ≤ (L2383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2383Hwhi : ∀ i, ((L2383Hi i).toQ : ℝ) - ((L2383Cq i).toQ : ℝ) ≤ ((L2383Wq i).toQ : ℝ) := by
  intro i
  have h : (L2383Hi i).toQ - (L2383Cq i).toQ ≤ (L2383Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2383Ctx : NLCtx L2383Cert :=
  mkCtx L2383Cert L2383Hlo L2383Hhi L2383Hwlo L2383Hwhi

/-- **The packed terminal accepts `L2383`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2383Term : pCheckTerm L2383W L2383Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2383TermPos : ∀ x ∈ L2383Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2383Ctx) L2383W_le L2383W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2383Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2383Shape pshapes_len)
    L2383Shape hpos hfoldPS L2383Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2383Bank {x : Fin 6 → ℝ} (hx : x ∈ L2383Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2383TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
