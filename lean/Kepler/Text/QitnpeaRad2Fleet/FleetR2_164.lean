/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_164 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2624 -/

def L2624Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2624Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2624Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2624Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2624Cert : NLICert6 := mkRad2Cert L2624Lo L2624Hi L2624Cq L2624Wq

def L2624W : Fin 6 → PInt := rad2W L2624Cert

theorem L2624W_le : ∀ i, (L2624Cert.wq i).toQ ≤ (L2624W i).toQ := rad2W_le _

theorem L2624W_nonneg : ∀ i, 0 ≤ (L2624Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2624Wq i).toQ := by fin_cases i <;> norm_num [L2624Wq, QR.toQ]
  exact h

theorem L2624Shape : L2624Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2624Hlo : ∀ i, ((L2624Lo i).toQ : ℝ) ≤ ((L2624Cq i).toQ : ℝ) := by
  intro i
  have h : (L2624Lo i).toQ ≤ (L2624Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2624Hhi : ∀ i, ((L2624Cq i).toQ : ℝ) ≤ ((L2624Hi i).toQ : ℝ) := by
  intro i
  have h : (L2624Cq i).toQ ≤ (L2624Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2624Hwlo : ∀ i, ((L2624Cq i).toQ : ℝ) - ((L2624Lo i).toQ : ℝ) ≤ ((L2624Wq i).toQ : ℝ) := by
  intro i
  have h : (L2624Cq i).toQ - (L2624Lo i).toQ ≤ (L2624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2624Hwhi : ∀ i, ((L2624Hi i).toQ : ℝ) - ((L2624Cq i).toQ : ℝ) ≤ ((L2624Wq i).toQ : ℝ) := by
  intro i
  have h : (L2624Hi i).toQ - (L2624Cq i).toQ ≤ (L2624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2624Ctx : NLCtx L2624Cert :=
  mkCtx L2624Cert L2624Hlo L2624Hhi L2624Hwlo L2624Hwhi

/-- **The packed terminal accepts `L2624`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2624Term : pCheckTerm L2624W L2624Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2624TermPos : ∀ x ∈ L2624Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2624Ctx) L2624W_le L2624W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2624Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2624Shape pshapes_len)
    L2624Shape hpos hfoldPS L2624Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2624Bank {x : Fin 6 → ℝ} (hx : x ∈ L2624Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2624TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2625 -/

def L2625Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2625Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2625Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2625Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2625Cert : NLICert6 := mkRad2Cert L2625Lo L2625Hi L2625Cq L2625Wq

def L2625W : Fin 6 → PInt := rad2W L2625Cert

theorem L2625W_le : ∀ i, (L2625Cert.wq i).toQ ≤ (L2625W i).toQ := rad2W_le _

theorem L2625W_nonneg : ∀ i, 0 ≤ (L2625Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2625Wq i).toQ := by fin_cases i <;> norm_num [L2625Wq, QR.toQ]
  exact h

theorem L2625Shape : L2625Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2625Hlo : ∀ i, ((L2625Lo i).toQ : ℝ) ≤ ((L2625Cq i).toQ : ℝ) := by
  intro i
  have h : (L2625Lo i).toQ ≤ (L2625Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2625Hhi : ∀ i, ((L2625Cq i).toQ : ℝ) ≤ ((L2625Hi i).toQ : ℝ) := by
  intro i
  have h : (L2625Cq i).toQ ≤ (L2625Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2625Hwlo : ∀ i, ((L2625Cq i).toQ : ℝ) - ((L2625Lo i).toQ : ℝ) ≤ ((L2625Wq i).toQ : ℝ) := by
  intro i
  have h : (L2625Cq i).toQ - (L2625Lo i).toQ ≤ (L2625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2625Hwhi : ∀ i, ((L2625Hi i).toQ : ℝ) - ((L2625Cq i).toQ : ℝ) ≤ ((L2625Wq i).toQ : ℝ) := by
  intro i
  have h : (L2625Hi i).toQ - (L2625Cq i).toQ ≤ (L2625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2625Ctx : NLCtx L2625Cert :=
  mkCtx L2625Cert L2625Hlo L2625Hhi L2625Hwlo L2625Hwhi

/-- **The packed terminal accepts `L2625`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2625Term : pCheckTerm L2625W L2625Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2625TermPos : ∀ x ∈ L2625Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2625Ctx) L2625W_le L2625W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2625Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2625Shape pshapes_len)
    L2625Shape hpos hfoldPS L2625Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2625Bank {x : Fin 6 → ℝ} (hx : x ∈ L2625Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2625TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2626 -/

def L2626Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2626Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2626Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2626Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2626Cert : NLICert6 := mkRad2Cert L2626Lo L2626Hi L2626Cq L2626Wq

def L2626W : Fin 6 → PInt := rad2W L2626Cert

theorem L2626W_le : ∀ i, (L2626Cert.wq i).toQ ≤ (L2626W i).toQ := rad2W_le _

theorem L2626W_nonneg : ∀ i, 0 ≤ (L2626Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2626Wq i).toQ := by fin_cases i <;> norm_num [L2626Wq, QR.toQ]
  exact h

theorem L2626Shape : L2626Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2626Hlo : ∀ i, ((L2626Lo i).toQ : ℝ) ≤ ((L2626Cq i).toQ : ℝ) := by
  intro i
  have h : (L2626Lo i).toQ ≤ (L2626Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2626Hhi : ∀ i, ((L2626Cq i).toQ : ℝ) ≤ ((L2626Hi i).toQ : ℝ) := by
  intro i
  have h : (L2626Cq i).toQ ≤ (L2626Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2626Hwlo : ∀ i, ((L2626Cq i).toQ : ℝ) - ((L2626Lo i).toQ : ℝ) ≤ ((L2626Wq i).toQ : ℝ) := by
  intro i
  have h : (L2626Cq i).toQ - (L2626Lo i).toQ ≤ (L2626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2626Hwhi : ∀ i, ((L2626Hi i).toQ : ℝ) - ((L2626Cq i).toQ : ℝ) ≤ ((L2626Wq i).toQ : ℝ) := by
  intro i
  have h : (L2626Hi i).toQ - (L2626Cq i).toQ ≤ (L2626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2626Ctx : NLCtx L2626Cert :=
  mkCtx L2626Cert L2626Hlo L2626Hhi L2626Hwlo L2626Hwhi

/-- **The packed terminal accepts `L2626`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2626Term : pCheckTerm L2626W L2626Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2626TermPos : ∀ x ∈ L2626Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2626Ctx) L2626W_le L2626W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2626Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2626Shape pshapes_len)
    L2626Shape hpos hfoldPS L2626Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2626Bank {x : Fin 6 → ℝ} (hx : x ∈ L2626Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2626TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2627 -/

def L2627Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2627Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2627Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2627Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2627Cert : NLICert6 := mkRad2Cert L2627Lo L2627Hi L2627Cq L2627Wq

def L2627W : Fin 6 → PInt := rad2W L2627Cert

theorem L2627W_le : ∀ i, (L2627Cert.wq i).toQ ≤ (L2627W i).toQ := rad2W_le _

theorem L2627W_nonneg : ∀ i, 0 ≤ (L2627Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2627Wq i).toQ := by fin_cases i <;> norm_num [L2627Wq, QR.toQ]
  exact h

theorem L2627Shape : L2627Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2627Hlo : ∀ i, ((L2627Lo i).toQ : ℝ) ≤ ((L2627Cq i).toQ : ℝ) := by
  intro i
  have h : (L2627Lo i).toQ ≤ (L2627Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2627Hhi : ∀ i, ((L2627Cq i).toQ : ℝ) ≤ ((L2627Hi i).toQ : ℝ) := by
  intro i
  have h : (L2627Cq i).toQ ≤ (L2627Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2627Hwlo : ∀ i, ((L2627Cq i).toQ : ℝ) - ((L2627Lo i).toQ : ℝ) ≤ ((L2627Wq i).toQ : ℝ) := by
  intro i
  have h : (L2627Cq i).toQ - (L2627Lo i).toQ ≤ (L2627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2627Hwhi : ∀ i, ((L2627Hi i).toQ : ℝ) - ((L2627Cq i).toQ : ℝ) ≤ ((L2627Wq i).toQ : ℝ) := by
  intro i
  have h : (L2627Hi i).toQ - (L2627Cq i).toQ ≤ (L2627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2627Ctx : NLCtx L2627Cert :=
  mkCtx L2627Cert L2627Hlo L2627Hhi L2627Hwlo L2627Hwhi

/-- **The packed terminal accepts `L2627`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2627Term : pCheckTerm L2627W L2627Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2627TermPos : ∀ x ∈ L2627Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2627Ctx) L2627W_le L2627W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2627Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2627Shape pshapes_len)
    L2627Shape hpos hfoldPS L2627Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2627Bank {x : Fin 6 → ℝ} (hx : x ∈ L2627Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2627TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2628 -/

def L2628Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2628Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2628Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2628Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2628Cert : NLICert6 := mkRad2Cert L2628Lo L2628Hi L2628Cq L2628Wq

def L2628W : Fin 6 → PInt := rad2W L2628Cert

theorem L2628W_le : ∀ i, (L2628Cert.wq i).toQ ≤ (L2628W i).toQ := rad2W_le _

theorem L2628W_nonneg : ∀ i, 0 ≤ (L2628Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2628Wq i).toQ := by fin_cases i <;> norm_num [L2628Wq, QR.toQ]
  exact h

theorem L2628Shape : L2628Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2628Hlo : ∀ i, ((L2628Lo i).toQ : ℝ) ≤ ((L2628Cq i).toQ : ℝ) := by
  intro i
  have h : (L2628Lo i).toQ ≤ (L2628Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2628Hhi : ∀ i, ((L2628Cq i).toQ : ℝ) ≤ ((L2628Hi i).toQ : ℝ) := by
  intro i
  have h : (L2628Cq i).toQ ≤ (L2628Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2628Hwlo : ∀ i, ((L2628Cq i).toQ : ℝ) - ((L2628Lo i).toQ : ℝ) ≤ ((L2628Wq i).toQ : ℝ) := by
  intro i
  have h : (L2628Cq i).toQ - (L2628Lo i).toQ ≤ (L2628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2628Hwhi : ∀ i, ((L2628Hi i).toQ : ℝ) - ((L2628Cq i).toQ : ℝ) ≤ ((L2628Wq i).toQ : ℝ) := by
  intro i
  have h : (L2628Hi i).toQ - (L2628Cq i).toQ ≤ (L2628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2628Ctx : NLCtx L2628Cert :=
  mkCtx L2628Cert L2628Hlo L2628Hhi L2628Hwlo L2628Hwhi

/-- **The packed terminal accepts `L2628`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2628Term : pCheckTerm L2628W L2628Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2628TermPos : ∀ x ∈ L2628Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2628Ctx) L2628W_le L2628W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2628Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2628Shape pshapes_len)
    L2628Shape hpos hfoldPS L2628Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2628Bank {x : Fin 6 → ℝ} (hx : x ∈ L2628Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2628TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2629 -/

def L2629Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2629Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2629Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2629Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2629Cert : NLICert6 := mkRad2Cert L2629Lo L2629Hi L2629Cq L2629Wq

def L2629W : Fin 6 → PInt := rad2W L2629Cert

theorem L2629W_le : ∀ i, (L2629Cert.wq i).toQ ≤ (L2629W i).toQ := rad2W_le _

theorem L2629W_nonneg : ∀ i, 0 ≤ (L2629Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2629Wq i).toQ := by fin_cases i <;> norm_num [L2629Wq, QR.toQ]
  exact h

theorem L2629Shape : L2629Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2629Hlo : ∀ i, ((L2629Lo i).toQ : ℝ) ≤ ((L2629Cq i).toQ : ℝ) := by
  intro i
  have h : (L2629Lo i).toQ ≤ (L2629Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2629Hhi : ∀ i, ((L2629Cq i).toQ : ℝ) ≤ ((L2629Hi i).toQ : ℝ) := by
  intro i
  have h : (L2629Cq i).toQ ≤ (L2629Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2629Hwlo : ∀ i, ((L2629Cq i).toQ : ℝ) - ((L2629Lo i).toQ : ℝ) ≤ ((L2629Wq i).toQ : ℝ) := by
  intro i
  have h : (L2629Cq i).toQ - (L2629Lo i).toQ ≤ (L2629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2629Hwhi : ∀ i, ((L2629Hi i).toQ : ℝ) - ((L2629Cq i).toQ : ℝ) ≤ ((L2629Wq i).toQ : ℝ) := by
  intro i
  have h : (L2629Hi i).toQ - (L2629Cq i).toQ ≤ (L2629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2629Ctx : NLCtx L2629Cert :=
  mkCtx L2629Cert L2629Hlo L2629Hhi L2629Hwlo L2629Hwhi

/-- **The packed terminal accepts `L2629`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2629Term : pCheckTerm L2629W L2629Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2629TermPos : ∀ x ∈ L2629Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2629Ctx) L2629W_le L2629W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2629Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2629Shape pshapes_len)
    L2629Shape hpos hfoldPS L2629Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2629Bank {x : Fin 6 → ℝ} (hx : x ∈ L2629Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2629TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2630 -/

def L2630Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2630Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2630Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2630Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2630Cert : NLICert6 := mkRad2Cert L2630Lo L2630Hi L2630Cq L2630Wq

def L2630W : Fin 6 → PInt := rad2W L2630Cert

theorem L2630W_le : ∀ i, (L2630Cert.wq i).toQ ≤ (L2630W i).toQ := rad2W_le _

theorem L2630W_nonneg : ∀ i, 0 ≤ (L2630Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2630Wq i).toQ := by fin_cases i <;> norm_num [L2630Wq, QR.toQ]
  exact h

theorem L2630Shape : L2630Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2630Hlo : ∀ i, ((L2630Lo i).toQ : ℝ) ≤ ((L2630Cq i).toQ : ℝ) := by
  intro i
  have h : (L2630Lo i).toQ ≤ (L2630Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2630Hhi : ∀ i, ((L2630Cq i).toQ : ℝ) ≤ ((L2630Hi i).toQ : ℝ) := by
  intro i
  have h : (L2630Cq i).toQ ≤ (L2630Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2630Hwlo : ∀ i, ((L2630Cq i).toQ : ℝ) - ((L2630Lo i).toQ : ℝ) ≤ ((L2630Wq i).toQ : ℝ) := by
  intro i
  have h : (L2630Cq i).toQ - (L2630Lo i).toQ ≤ (L2630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2630Hwhi : ∀ i, ((L2630Hi i).toQ : ℝ) - ((L2630Cq i).toQ : ℝ) ≤ ((L2630Wq i).toQ : ℝ) := by
  intro i
  have h : (L2630Hi i).toQ - (L2630Cq i).toQ ≤ (L2630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2630Ctx : NLCtx L2630Cert :=
  mkCtx L2630Cert L2630Hlo L2630Hhi L2630Hwlo L2630Hwhi

/-- **The packed terminal accepts `L2630`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2630Term : pCheckTerm L2630W L2630Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2630TermPos : ∀ x ∈ L2630Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2630Ctx) L2630W_le L2630W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2630Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2630Shape pshapes_len)
    L2630Shape hpos hfoldPS L2630Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2630Bank {x : Fin 6 → ℝ} (hx : x ∈ L2630Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2630TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2631 -/

def L2631Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2631Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2631Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2631Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2631Cert : NLICert6 := mkRad2Cert L2631Lo L2631Hi L2631Cq L2631Wq

def L2631W : Fin 6 → PInt := rad2W L2631Cert

theorem L2631W_le : ∀ i, (L2631Cert.wq i).toQ ≤ (L2631W i).toQ := rad2W_le _

theorem L2631W_nonneg : ∀ i, 0 ≤ (L2631Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2631Wq i).toQ := by fin_cases i <;> norm_num [L2631Wq, QR.toQ]
  exact h

theorem L2631Shape : L2631Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2631Hlo : ∀ i, ((L2631Lo i).toQ : ℝ) ≤ ((L2631Cq i).toQ : ℝ) := by
  intro i
  have h : (L2631Lo i).toQ ≤ (L2631Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2631Hhi : ∀ i, ((L2631Cq i).toQ : ℝ) ≤ ((L2631Hi i).toQ : ℝ) := by
  intro i
  have h : (L2631Cq i).toQ ≤ (L2631Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2631Hwlo : ∀ i, ((L2631Cq i).toQ : ℝ) - ((L2631Lo i).toQ : ℝ) ≤ ((L2631Wq i).toQ : ℝ) := by
  intro i
  have h : (L2631Cq i).toQ - (L2631Lo i).toQ ≤ (L2631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2631Hwhi : ∀ i, ((L2631Hi i).toQ : ℝ) - ((L2631Cq i).toQ : ℝ) ≤ ((L2631Wq i).toQ : ℝ) := by
  intro i
  have h : (L2631Hi i).toQ - (L2631Cq i).toQ ≤ (L2631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2631Ctx : NLCtx L2631Cert :=
  mkCtx L2631Cert L2631Hlo L2631Hhi L2631Hwlo L2631Hwhi

/-- **The packed terminal accepts `L2631`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2631Term : pCheckTerm L2631W L2631Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2631TermPos : ∀ x ∈ L2631Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2631Ctx) L2631W_le L2631W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2631Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2631Shape pshapes_len)
    L2631Shape hpos hfoldPS L2631Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2631Bank {x : Fin 6 → ℝ} (hx : x ∈ L2631Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2631TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2632 -/

def L2632Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2632Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2632Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2632Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2632Cert : NLICert6 := mkRad2Cert L2632Lo L2632Hi L2632Cq L2632Wq

def L2632W : Fin 6 → PInt := rad2W L2632Cert

theorem L2632W_le : ∀ i, (L2632Cert.wq i).toQ ≤ (L2632W i).toQ := rad2W_le _

theorem L2632W_nonneg : ∀ i, 0 ≤ (L2632Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2632Wq i).toQ := by fin_cases i <;> norm_num [L2632Wq, QR.toQ]
  exact h

theorem L2632Shape : L2632Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2632Hlo : ∀ i, ((L2632Lo i).toQ : ℝ) ≤ ((L2632Cq i).toQ : ℝ) := by
  intro i
  have h : (L2632Lo i).toQ ≤ (L2632Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2632Hhi : ∀ i, ((L2632Cq i).toQ : ℝ) ≤ ((L2632Hi i).toQ : ℝ) := by
  intro i
  have h : (L2632Cq i).toQ ≤ (L2632Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2632Hwlo : ∀ i, ((L2632Cq i).toQ : ℝ) - ((L2632Lo i).toQ : ℝ) ≤ ((L2632Wq i).toQ : ℝ) := by
  intro i
  have h : (L2632Cq i).toQ - (L2632Lo i).toQ ≤ (L2632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2632Hwhi : ∀ i, ((L2632Hi i).toQ : ℝ) - ((L2632Cq i).toQ : ℝ) ≤ ((L2632Wq i).toQ : ℝ) := by
  intro i
  have h : (L2632Hi i).toQ - (L2632Cq i).toQ ≤ (L2632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2632Ctx : NLCtx L2632Cert :=
  mkCtx L2632Cert L2632Hlo L2632Hhi L2632Hwlo L2632Hwhi

/-- **The packed terminal accepts `L2632`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2632Term : pCheckTerm L2632W L2632Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2632TermPos : ∀ x ∈ L2632Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2632Ctx) L2632W_le L2632W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2632Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2632Shape pshapes_len)
    L2632Shape hpos hfoldPS L2632Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2632Bank {x : Fin 6 → ℝ} (hx : x ∈ L2632Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2632TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2633 -/

def L2633Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2633Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2633Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2633Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2633Cert : NLICert6 := mkRad2Cert L2633Lo L2633Hi L2633Cq L2633Wq

def L2633W : Fin 6 → PInt := rad2W L2633Cert

theorem L2633W_le : ∀ i, (L2633Cert.wq i).toQ ≤ (L2633W i).toQ := rad2W_le _

theorem L2633W_nonneg : ∀ i, 0 ≤ (L2633Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2633Wq i).toQ := by fin_cases i <;> norm_num [L2633Wq, QR.toQ]
  exact h

theorem L2633Shape : L2633Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2633Hlo : ∀ i, ((L2633Lo i).toQ : ℝ) ≤ ((L2633Cq i).toQ : ℝ) := by
  intro i
  have h : (L2633Lo i).toQ ≤ (L2633Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2633Hhi : ∀ i, ((L2633Cq i).toQ : ℝ) ≤ ((L2633Hi i).toQ : ℝ) := by
  intro i
  have h : (L2633Cq i).toQ ≤ (L2633Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2633Hwlo : ∀ i, ((L2633Cq i).toQ : ℝ) - ((L2633Lo i).toQ : ℝ) ≤ ((L2633Wq i).toQ : ℝ) := by
  intro i
  have h : (L2633Cq i).toQ - (L2633Lo i).toQ ≤ (L2633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2633Hwhi : ∀ i, ((L2633Hi i).toQ : ℝ) - ((L2633Cq i).toQ : ℝ) ≤ ((L2633Wq i).toQ : ℝ) := by
  intro i
  have h : (L2633Hi i).toQ - (L2633Cq i).toQ ≤ (L2633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2633Ctx : NLCtx L2633Cert :=
  mkCtx L2633Cert L2633Hlo L2633Hhi L2633Hwlo L2633Hwhi

/-- **The packed terminal accepts `L2633`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2633Term : pCheckTerm L2633W L2633Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2633TermPos : ∀ x ∈ L2633Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2633Ctx) L2633W_le L2633W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2633Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2633Shape pshapes_len)
    L2633Shape hpos hfoldPS L2633Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2633Bank {x : Fin 6 → ℝ} (hx : x ∈ L2633Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2633TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2634 -/

def L2634Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2634Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2634Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(237661 : Int), 99999⟩]
def L2634Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2634Cert : NLICert6 := mkRad2Cert L2634Lo L2634Hi L2634Cq L2634Wq

def L2634W : Fin 6 → PInt := rad2W L2634Cert

theorem L2634W_le : ∀ i, (L2634Cert.wq i).toQ ≤ (L2634W i).toQ := rad2W_le _

theorem L2634W_nonneg : ∀ i, 0 ≤ (L2634Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2634Wq i).toQ := by fin_cases i <;> norm_num [L2634Wq, QR.toQ]
  exact h

theorem L2634Shape : L2634Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2634Hlo : ∀ i, ((L2634Lo i).toQ : ℝ) ≤ ((L2634Cq i).toQ : ℝ) := by
  intro i
  have h : (L2634Lo i).toQ ≤ (L2634Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2634Hhi : ∀ i, ((L2634Cq i).toQ : ℝ) ≤ ((L2634Hi i).toQ : ℝ) := by
  intro i
  have h : (L2634Cq i).toQ ≤ (L2634Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2634Hwlo : ∀ i, ((L2634Cq i).toQ : ℝ) - ((L2634Lo i).toQ : ℝ) ≤ ((L2634Wq i).toQ : ℝ) := by
  intro i
  have h : (L2634Cq i).toQ - (L2634Lo i).toQ ≤ (L2634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2634Hwhi : ∀ i, ((L2634Hi i).toQ : ℝ) - ((L2634Cq i).toQ : ℝ) ≤ ((L2634Wq i).toQ : ℝ) := by
  intro i
  have h : (L2634Hi i).toQ - (L2634Cq i).toQ ≤ (L2634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2634Ctx : NLCtx L2634Cert :=
  mkCtx L2634Cert L2634Hlo L2634Hhi L2634Hwlo L2634Hwhi

/-- **The packed terminal accepts `L2634`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2634Term : pCheckTerm L2634W L2634Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2634TermPos : ∀ x ∈ L2634Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2634Ctx) L2634W_le L2634W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2634Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2634Shape pshapes_len)
    L2634Shape hpos hfoldPS L2634Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2634Bank {x : Fin 6 → ℝ} (hx : x ∈ L2634Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2634TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2635 -/

def L2635Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2635Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2635Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2635Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2635Cert : NLICert6 := mkRad2Cert L2635Lo L2635Hi L2635Cq L2635Wq

def L2635W : Fin 6 → PInt := rad2W L2635Cert

theorem L2635W_le : ∀ i, (L2635Cert.wq i).toQ ≤ (L2635W i).toQ := rad2W_le _

theorem L2635W_nonneg : ∀ i, 0 ≤ (L2635Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2635Wq i).toQ := by fin_cases i <;> norm_num [L2635Wq, QR.toQ]
  exact h

theorem L2635Shape : L2635Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2635Hlo : ∀ i, ((L2635Lo i).toQ : ℝ) ≤ ((L2635Cq i).toQ : ℝ) := by
  intro i
  have h : (L2635Lo i).toQ ≤ (L2635Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2635Hhi : ∀ i, ((L2635Cq i).toQ : ℝ) ≤ ((L2635Hi i).toQ : ℝ) := by
  intro i
  have h : (L2635Cq i).toQ ≤ (L2635Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2635Hwlo : ∀ i, ((L2635Cq i).toQ : ℝ) - ((L2635Lo i).toQ : ℝ) ≤ ((L2635Wq i).toQ : ℝ) := by
  intro i
  have h : (L2635Cq i).toQ - (L2635Lo i).toQ ≤ (L2635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2635Hwhi : ∀ i, ((L2635Hi i).toQ : ℝ) - ((L2635Cq i).toQ : ℝ) ≤ ((L2635Wq i).toQ : ℝ) := by
  intro i
  have h : (L2635Hi i).toQ - (L2635Cq i).toQ ≤ (L2635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2635Ctx : NLCtx L2635Cert :=
  mkCtx L2635Cert L2635Hlo L2635Hhi L2635Hwlo L2635Hwhi

/-- **The packed terminal accepts `L2635`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2635Term : pCheckTerm L2635W L2635Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2635TermPos : ∀ x ∈ L2635Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2635Ctx) L2635W_le L2635W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2635Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2635Shape pshapes_len)
    L2635Shape hpos hfoldPS L2635Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2635Bank {x : Fin 6 → ℝ} (hx : x ∈ L2635Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2635TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2636 -/

def L2636Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2636Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2636Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2636Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2636Cert : NLICert6 := mkRad2Cert L2636Lo L2636Hi L2636Cq L2636Wq

def L2636W : Fin 6 → PInt := rad2W L2636Cert

theorem L2636W_le : ∀ i, (L2636Cert.wq i).toQ ≤ (L2636W i).toQ := rad2W_le _

theorem L2636W_nonneg : ∀ i, 0 ≤ (L2636Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2636Wq i).toQ := by fin_cases i <;> norm_num [L2636Wq, QR.toQ]
  exact h

theorem L2636Shape : L2636Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2636Hlo : ∀ i, ((L2636Lo i).toQ : ℝ) ≤ ((L2636Cq i).toQ : ℝ) := by
  intro i
  have h : (L2636Lo i).toQ ≤ (L2636Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2636Hhi : ∀ i, ((L2636Cq i).toQ : ℝ) ≤ ((L2636Hi i).toQ : ℝ) := by
  intro i
  have h : (L2636Cq i).toQ ≤ (L2636Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2636Hwlo : ∀ i, ((L2636Cq i).toQ : ℝ) - ((L2636Lo i).toQ : ℝ) ≤ ((L2636Wq i).toQ : ℝ) := by
  intro i
  have h : (L2636Cq i).toQ - (L2636Lo i).toQ ≤ (L2636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2636Hwhi : ∀ i, ((L2636Hi i).toQ : ℝ) - ((L2636Cq i).toQ : ℝ) ≤ ((L2636Wq i).toQ : ℝ) := by
  intro i
  have h : (L2636Hi i).toQ - (L2636Cq i).toQ ≤ (L2636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2636Ctx : NLCtx L2636Cert :=
  mkCtx L2636Cert L2636Hlo L2636Hhi L2636Hwlo L2636Hwhi

/-- **The packed terminal accepts `L2636`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2636Term : pCheckTerm L2636W L2636Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2636TermPos : ∀ x ∈ L2636Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2636Ctx) L2636W_le L2636W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2636Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2636Shape pshapes_len)
    L2636Shape hpos hfoldPS L2636Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2636Bank {x : Fin 6 → ℝ} (hx : x ∈ L2636Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2636TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2637 -/

def L2637Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2637Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2637Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2637Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2637Cert : NLICert6 := mkRad2Cert L2637Lo L2637Hi L2637Cq L2637Wq

def L2637W : Fin 6 → PInt := rad2W L2637Cert

theorem L2637W_le : ∀ i, (L2637Cert.wq i).toQ ≤ (L2637W i).toQ := rad2W_le _

theorem L2637W_nonneg : ∀ i, 0 ≤ (L2637Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2637Wq i).toQ := by fin_cases i <;> norm_num [L2637Wq, QR.toQ]
  exact h

theorem L2637Shape : L2637Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2637Hlo : ∀ i, ((L2637Lo i).toQ : ℝ) ≤ ((L2637Cq i).toQ : ℝ) := by
  intro i
  have h : (L2637Lo i).toQ ≤ (L2637Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2637Hhi : ∀ i, ((L2637Cq i).toQ : ℝ) ≤ ((L2637Hi i).toQ : ℝ) := by
  intro i
  have h : (L2637Cq i).toQ ≤ (L2637Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2637Hwlo : ∀ i, ((L2637Cq i).toQ : ℝ) - ((L2637Lo i).toQ : ℝ) ≤ ((L2637Wq i).toQ : ℝ) := by
  intro i
  have h : (L2637Cq i).toQ - (L2637Lo i).toQ ≤ (L2637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2637Hwhi : ∀ i, ((L2637Hi i).toQ : ℝ) - ((L2637Cq i).toQ : ℝ) ≤ ((L2637Wq i).toQ : ℝ) := by
  intro i
  have h : (L2637Hi i).toQ - (L2637Cq i).toQ ≤ (L2637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2637Ctx : NLCtx L2637Cert :=
  mkCtx L2637Cert L2637Hlo L2637Hhi L2637Hwlo L2637Hwhi

/-- **The packed terminal accepts `L2637`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2637Term : pCheckTerm L2637W L2637Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2637TermPos : ∀ x ∈ L2637Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2637Ctx) L2637W_le L2637W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2637Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2637Shape pshapes_len)
    L2637Shape hpos hfoldPS L2637Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2637Bank {x : Fin 6 → ℝ} (hx : x ∈ L2637Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2637TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2638 -/

def L2638Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2638Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2638Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2638Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2638Cert : NLICert6 := mkRad2Cert L2638Lo L2638Hi L2638Cq L2638Wq

def L2638W : Fin 6 → PInt := rad2W L2638Cert

theorem L2638W_le : ∀ i, (L2638Cert.wq i).toQ ≤ (L2638W i).toQ := rad2W_le _

theorem L2638W_nonneg : ∀ i, 0 ≤ (L2638Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2638Wq i).toQ := by fin_cases i <;> norm_num [L2638Wq, QR.toQ]
  exact h

theorem L2638Shape : L2638Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2638Hlo : ∀ i, ((L2638Lo i).toQ : ℝ) ≤ ((L2638Cq i).toQ : ℝ) := by
  intro i
  have h : (L2638Lo i).toQ ≤ (L2638Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2638Hhi : ∀ i, ((L2638Cq i).toQ : ℝ) ≤ ((L2638Hi i).toQ : ℝ) := by
  intro i
  have h : (L2638Cq i).toQ ≤ (L2638Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2638Hwlo : ∀ i, ((L2638Cq i).toQ : ℝ) - ((L2638Lo i).toQ : ℝ) ≤ ((L2638Wq i).toQ : ℝ) := by
  intro i
  have h : (L2638Cq i).toQ - (L2638Lo i).toQ ≤ (L2638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2638Hwhi : ∀ i, ((L2638Hi i).toQ : ℝ) - ((L2638Cq i).toQ : ℝ) ≤ ((L2638Wq i).toQ : ℝ) := by
  intro i
  have h : (L2638Hi i).toQ - (L2638Cq i).toQ ≤ (L2638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2638Ctx : NLCtx L2638Cert :=
  mkCtx L2638Cert L2638Hlo L2638Hhi L2638Hwlo L2638Hwhi

/-- **The packed terminal accepts `L2638`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2638Term : pCheckTerm L2638W L2638Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2638TermPos : ∀ x ∈ L2638Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2638Ctx) L2638W_le L2638W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2638Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2638Shape pshapes_len)
    L2638Shape hpos hfoldPS L2638Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2638Bank {x : Fin 6 → ℝ} (hx : x ∈ L2638Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2638TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2639 -/

def L2639Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2639Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2639Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2639Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2639Cert : NLICert6 := mkRad2Cert L2639Lo L2639Hi L2639Cq L2639Wq

def L2639W : Fin 6 → PInt := rad2W L2639Cert

theorem L2639W_le : ∀ i, (L2639Cert.wq i).toQ ≤ (L2639W i).toQ := rad2W_le _

theorem L2639W_nonneg : ∀ i, 0 ≤ (L2639Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2639Wq i).toQ := by fin_cases i <;> norm_num [L2639Wq, QR.toQ]
  exact h

theorem L2639Shape : L2639Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2639Hlo : ∀ i, ((L2639Lo i).toQ : ℝ) ≤ ((L2639Cq i).toQ : ℝ) := by
  intro i
  have h : (L2639Lo i).toQ ≤ (L2639Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2639Hhi : ∀ i, ((L2639Cq i).toQ : ℝ) ≤ ((L2639Hi i).toQ : ℝ) := by
  intro i
  have h : (L2639Cq i).toQ ≤ (L2639Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2639Hwlo : ∀ i, ((L2639Cq i).toQ : ℝ) - ((L2639Lo i).toQ : ℝ) ≤ ((L2639Wq i).toQ : ℝ) := by
  intro i
  have h : (L2639Cq i).toQ - (L2639Lo i).toQ ≤ (L2639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2639Hwhi : ∀ i, ((L2639Hi i).toQ : ℝ) - ((L2639Cq i).toQ : ℝ) ≤ ((L2639Wq i).toQ : ℝ) := by
  intro i
  have h : (L2639Hi i).toQ - (L2639Cq i).toQ ≤ (L2639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2639Ctx : NLCtx L2639Cert :=
  mkCtx L2639Cert L2639Hlo L2639Hhi L2639Hwlo L2639Hwhi

/-- **The packed terminal accepts `L2639`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2639Term : pCheckTerm L2639W L2639Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2639TermPos : ∀ x ∈ L2639Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2639Ctx) L2639W_le L2639W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2639Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2639Shape pshapes_len)
    L2639Shape hpos hfoldPS L2639Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2639Bank {x : Fin 6 → ℝ} (hx : x ∈ L2639Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2639TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
