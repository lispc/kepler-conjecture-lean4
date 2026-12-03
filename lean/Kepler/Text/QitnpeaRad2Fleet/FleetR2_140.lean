/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_140 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2240 -/

def L2240Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2240Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2240Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2240Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2240Cert : NLICert6 := mkRad2Cert L2240Lo L2240Hi L2240Cq L2240Wq

def L2240W : Fin 6 → PInt := rad2W L2240Cert

theorem L2240W_le : ∀ i, (L2240Cert.wq i).toQ ≤ (L2240W i).toQ := rad2W_le _

theorem L2240W_nonneg : ∀ i, 0 ≤ (L2240Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2240Wq i).toQ := by fin_cases i <;> norm_num [L2240Wq, QR.toQ]
  exact h

theorem L2240Shape : L2240Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2240Hlo : ∀ i, ((L2240Lo i).toQ : ℝ) ≤ ((L2240Cq i).toQ : ℝ) := by
  intro i
  have h : (L2240Lo i).toQ ≤ (L2240Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2240Hhi : ∀ i, ((L2240Cq i).toQ : ℝ) ≤ ((L2240Hi i).toQ : ℝ) := by
  intro i
  have h : (L2240Cq i).toQ ≤ (L2240Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2240Hwlo : ∀ i, ((L2240Cq i).toQ : ℝ) - ((L2240Lo i).toQ : ℝ) ≤ ((L2240Wq i).toQ : ℝ) := by
  intro i
  have h : (L2240Cq i).toQ - (L2240Lo i).toQ ≤ (L2240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2240Hwhi : ∀ i, ((L2240Hi i).toQ : ℝ) - ((L2240Cq i).toQ : ℝ) ≤ ((L2240Wq i).toQ : ℝ) := by
  intro i
  have h : (L2240Hi i).toQ - (L2240Cq i).toQ ≤ (L2240Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2240Ctx : NLCtx L2240Cert :=
  mkCtx L2240Cert L2240Hlo L2240Hhi L2240Hwlo L2240Hwhi

/-- **The packed terminal accepts `L2240`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2240Term : pCheckTerm L2240W L2240Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2240TermPos : ∀ x ∈ L2240Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2240Ctx) L2240W_le L2240W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2240Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2240Shape pshapes_len)
    L2240Shape hpos hfoldPS L2240Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2240Bank {x : Fin 6 → ℝ} (hx : x ∈ L2240Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2240TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2241 -/

def L2241Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2241Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2241Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2241Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2241Cert : NLICert6 := mkRad2Cert L2241Lo L2241Hi L2241Cq L2241Wq

def L2241W : Fin 6 → PInt := rad2W L2241Cert

theorem L2241W_le : ∀ i, (L2241Cert.wq i).toQ ≤ (L2241W i).toQ := rad2W_le _

theorem L2241W_nonneg : ∀ i, 0 ≤ (L2241Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2241Wq i).toQ := by fin_cases i <;> norm_num [L2241Wq, QR.toQ]
  exact h

theorem L2241Shape : L2241Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2241Hlo : ∀ i, ((L2241Lo i).toQ : ℝ) ≤ ((L2241Cq i).toQ : ℝ) := by
  intro i
  have h : (L2241Lo i).toQ ≤ (L2241Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2241Hhi : ∀ i, ((L2241Cq i).toQ : ℝ) ≤ ((L2241Hi i).toQ : ℝ) := by
  intro i
  have h : (L2241Cq i).toQ ≤ (L2241Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2241Hwlo : ∀ i, ((L2241Cq i).toQ : ℝ) - ((L2241Lo i).toQ : ℝ) ≤ ((L2241Wq i).toQ : ℝ) := by
  intro i
  have h : (L2241Cq i).toQ - (L2241Lo i).toQ ≤ (L2241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2241Hwhi : ∀ i, ((L2241Hi i).toQ : ℝ) - ((L2241Cq i).toQ : ℝ) ≤ ((L2241Wq i).toQ : ℝ) := by
  intro i
  have h : (L2241Hi i).toQ - (L2241Cq i).toQ ≤ (L2241Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2241Ctx : NLCtx L2241Cert :=
  mkCtx L2241Cert L2241Hlo L2241Hhi L2241Hwlo L2241Hwhi

/-- **The packed terminal accepts `L2241`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2241Term : pCheckTerm L2241W L2241Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2241TermPos : ∀ x ∈ L2241Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2241Ctx) L2241W_le L2241W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2241Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2241Shape pshapes_len)
    L2241Shape hpos hfoldPS L2241Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2241Bank {x : Fin 6 → ℝ} (hx : x ∈ L2241Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2241TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2242 -/

def L2242Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2242Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2242Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2242Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2242Cert : NLICert6 := mkRad2Cert L2242Lo L2242Hi L2242Cq L2242Wq

def L2242W : Fin 6 → PInt := rad2W L2242Cert

theorem L2242W_le : ∀ i, (L2242Cert.wq i).toQ ≤ (L2242W i).toQ := rad2W_le _

theorem L2242W_nonneg : ∀ i, 0 ≤ (L2242Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2242Wq i).toQ := by fin_cases i <;> norm_num [L2242Wq, QR.toQ]
  exact h

theorem L2242Shape : L2242Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2242Hlo : ∀ i, ((L2242Lo i).toQ : ℝ) ≤ ((L2242Cq i).toQ : ℝ) := by
  intro i
  have h : (L2242Lo i).toQ ≤ (L2242Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2242Hhi : ∀ i, ((L2242Cq i).toQ : ℝ) ≤ ((L2242Hi i).toQ : ℝ) := by
  intro i
  have h : (L2242Cq i).toQ ≤ (L2242Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2242Hwlo : ∀ i, ((L2242Cq i).toQ : ℝ) - ((L2242Lo i).toQ : ℝ) ≤ ((L2242Wq i).toQ : ℝ) := by
  intro i
  have h : (L2242Cq i).toQ - (L2242Lo i).toQ ≤ (L2242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2242Hwhi : ∀ i, ((L2242Hi i).toQ : ℝ) - ((L2242Cq i).toQ : ℝ) ≤ ((L2242Wq i).toQ : ℝ) := by
  intro i
  have h : (L2242Hi i).toQ - (L2242Cq i).toQ ≤ (L2242Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2242Ctx : NLCtx L2242Cert :=
  mkCtx L2242Cert L2242Hlo L2242Hhi L2242Hwlo L2242Hwhi

/-- **The packed terminal accepts `L2242`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2242Term : pCheckTerm L2242W L2242Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2242TermPos : ∀ x ∈ L2242Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2242Ctx) L2242W_le L2242W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2242Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2242Shape pshapes_len)
    L2242Shape hpos hfoldPS L2242Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2242Bank {x : Fin 6 → ℝ} (hx : x ∈ L2242Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2242TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2243 -/

def L2243Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2243Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2243Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2243Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2243Cert : NLICert6 := mkRad2Cert L2243Lo L2243Hi L2243Cq L2243Wq

def L2243W : Fin 6 → PInt := rad2W L2243Cert

theorem L2243W_le : ∀ i, (L2243Cert.wq i).toQ ≤ (L2243W i).toQ := rad2W_le _

theorem L2243W_nonneg : ∀ i, 0 ≤ (L2243Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2243Wq i).toQ := by fin_cases i <;> norm_num [L2243Wq, QR.toQ]
  exact h

theorem L2243Shape : L2243Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2243Hlo : ∀ i, ((L2243Lo i).toQ : ℝ) ≤ ((L2243Cq i).toQ : ℝ) := by
  intro i
  have h : (L2243Lo i).toQ ≤ (L2243Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2243Hhi : ∀ i, ((L2243Cq i).toQ : ℝ) ≤ ((L2243Hi i).toQ : ℝ) := by
  intro i
  have h : (L2243Cq i).toQ ≤ (L2243Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2243Hwlo : ∀ i, ((L2243Cq i).toQ : ℝ) - ((L2243Lo i).toQ : ℝ) ≤ ((L2243Wq i).toQ : ℝ) := by
  intro i
  have h : (L2243Cq i).toQ - (L2243Lo i).toQ ≤ (L2243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2243Hwhi : ∀ i, ((L2243Hi i).toQ : ℝ) - ((L2243Cq i).toQ : ℝ) ≤ ((L2243Wq i).toQ : ℝ) := by
  intro i
  have h : (L2243Hi i).toQ - (L2243Cq i).toQ ≤ (L2243Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2243Ctx : NLCtx L2243Cert :=
  mkCtx L2243Cert L2243Hlo L2243Hhi L2243Hwlo L2243Hwhi

/-- **The packed terminal accepts `L2243`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2243Term : pCheckTerm L2243W L2243Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2243TermPos : ∀ x ∈ L2243Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2243Ctx) L2243W_le L2243W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2243Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2243Shape pshapes_len)
    L2243Shape hpos hfoldPS L2243Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2243Bank {x : Fin 6 → ℝ} (hx : x ∈ L2243Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2243TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2244 -/

def L2244Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2244Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2244Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2244Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2244Cert : NLICert6 := mkRad2Cert L2244Lo L2244Hi L2244Cq L2244Wq

def L2244W : Fin 6 → PInt := rad2W L2244Cert

theorem L2244W_le : ∀ i, (L2244Cert.wq i).toQ ≤ (L2244W i).toQ := rad2W_le _

theorem L2244W_nonneg : ∀ i, 0 ≤ (L2244Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2244Wq i).toQ := by fin_cases i <;> norm_num [L2244Wq, QR.toQ]
  exact h

theorem L2244Shape : L2244Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2244Hlo : ∀ i, ((L2244Lo i).toQ : ℝ) ≤ ((L2244Cq i).toQ : ℝ) := by
  intro i
  have h : (L2244Lo i).toQ ≤ (L2244Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2244Hhi : ∀ i, ((L2244Cq i).toQ : ℝ) ≤ ((L2244Hi i).toQ : ℝ) := by
  intro i
  have h : (L2244Cq i).toQ ≤ (L2244Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2244Hwlo : ∀ i, ((L2244Cq i).toQ : ℝ) - ((L2244Lo i).toQ : ℝ) ≤ ((L2244Wq i).toQ : ℝ) := by
  intro i
  have h : (L2244Cq i).toQ - (L2244Lo i).toQ ≤ (L2244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2244Hwhi : ∀ i, ((L2244Hi i).toQ : ℝ) - ((L2244Cq i).toQ : ℝ) ≤ ((L2244Wq i).toQ : ℝ) := by
  intro i
  have h : (L2244Hi i).toQ - (L2244Cq i).toQ ≤ (L2244Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2244Ctx : NLCtx L2244Cert :=
  mkCtx L2244Cert L2244Hlo L2244Hhi L2244Hwlo L2244Hwhi

/-- **The packed terminal accepts `L2244`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2244Term : pCheckTerm L2244W L2244Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2244TermPos : ∀ x ∈ L2244Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2244Ctx) L2244W_le L2244W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2244Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2244Shape pshapes_len)
    L2244Shape hpos hfoldPS L2244Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2244Bank {x : Fin 6 → ℝ} (hx : x ∈ L2244Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2244TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2245 -/

def L2245Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2245Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2245Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2245Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2245Cert : NLICert6 := mkRad2Cert L2245Lo L2245Hi L2245Cq L2245Wq

def L2245W : Fin 6 → PInt := rad2W L2245Cert

theorem L2245W_le : ∀ i, (L2245Cert.wq i).toQ ≤ (L2245W i).toQ := rad2W_le _

theorem L2245W_nonneg : ∀ i, 0 ≤ (L2245Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2245Wq i).toQ := by fin_cases i <;> norm_num [L2245Wq, QR.toQ]
  exact h

theorem L2245Shape : L2245Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2245Hlo : ∀ i, ((L2245Lo i).toQ : ℝ) ≤ ((L2245Cq i).toQ : ℝ) := by
  intro i
  have h : (L2245Lo i).toQ ≤ (L2245Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2245Hhi : ∀ i, ((L2245Cq i).toQ : ℝ) ≤ ((L2245Hi i).toQ : ℝ) := by
  intro i
  have h : (L2245Cq i).toQ ≤ (L2245Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2245Hwlo : ∀ i, ((L2245Cq i).toQ : ℝ) - ((L2245Lo i).toQ : ℝ) ≤ ((L2245Wq i).toQ : ℝ) := by
  intro i
  have h : (L2245Cq i).toQ - (L2245Lo i).toQ ≤ (L2245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2245Hwhi : ∀ i, ((L2245Hi i).toQ : ℝ) - ((L2245Cq i).toQ : ℝ) ≤ ((L2245Wq i).toQ : ℝ) := by
  intro i
  have h : (L2245Hi i).toQ - (L2245Cq i).toQ ≤ (L2245Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2245Ctx : NLCtx L2245Cert :=
  mkCtx L2245Cert L2245Hlo L2245Hhi L2245Hwlo L2245Hwhi

/-- **The packed terminal accepts `L2245`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2245Term : pCheckTerm L2245W L2245Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2245TermPos : ∀ x ∈ L2245Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2245Ctx) L2245W_le L2245W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2245Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2245Shape pshapes_len)
    L2245Shape hpos hfoldPS L2245Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2245Bank {x : Fin 6 → ℝ} (hx : x ∈ L2245Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2245TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2246 -/

def L2246Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2246Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2246Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2246Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2246Cert : NLICert6 := mkRad2Cert L2246Lo L2246Hi L2246Cq L2246Wq

def L2246W : Fin 6 → PInt := rad2W L2246Cert

theorem L2246W_le : ∀ i, (L2246Cert.wq i).toQ ≤ (L2246W i).toQ := rad2W_le _

theorem L2246W_nonneg : ∀ i, 0 ≤ (L2246Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2246Wq i).toQ := by fin_cases i <;> norm_num [L2246Wq, QR.toQ]
  exact h

theorem L2246Shape : L2246Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2246Hlo : ∀ i, ((L2246Lo i).toQ : ℝ) ≤ ((L2246Cq i).toQ : ℝ) := by
  intro i
  have h : (L2246Lo i).toQ ≤ (L2246Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2246Hhi : ∀ i, ((L2246Cq i).toQ : ℝ) ≤ ((L2246Hi i).toQ : ℝ) := by
  intro i
  have h : (L2246Cq i).toQ ≤ (L2246Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2246Hwlo : ∀ i, ((L2246Cq i).toQ : ℝ) - ((L2246Lo i).toQ : ℝ) ≤ ((L2246Wq i).toQ : ℝ) := by
  intro i
  have h : (L2246Cq i).toQ - (L2246Lo i).toQ ≤ (L2246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2246Hwhi : ∀ i, ((L2246Hi i).toQ : ℝ) - ((L2246Cq i).toQ : ℝ) ≤ ((L2246Wq i).toQ : ℝ) := by
  intro i
  have h : (L2246Hi i).toQ - (L2246Cq i).toQ ≤ (L2246Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2246Ctx : NLCtx L2246Cert :=
  mkCtx L2246Cert L2246Hlo L2246Hhi L2246Hwlo L2246Hwhi

/-- **The packed terminal accepts `L2246`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2246Term : pCheckTerm L2246W L2246Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2246TermPos : ∀ x ∈ L2246Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2246Ctx) L2246W_le L2246W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2246Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2246Shape pshapes_len)
    L2246Shape hpos hfoldPS L2246Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2246Bank {x : Fin 6 → ℝ} (hx : x ∈ L2246Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2246TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2247 -/

def L2247Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2247Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2247Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2247Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2247Cert : NLICert6 := mkRad2Cert L2247Lo L2247Hi L2247Cq L2247Wq

def L2247W : Fin 6 → PInt := rad2W L2247Cert

theorem L2247W_le : ∀ i, (L2247Cert.wq i).toQ ≤ (L2247W i).toQ := rad2W_le _

theorem L2247W_nonneg : ∀ i, 0 ≤ (L2247Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2247Wq i).toQ := by fin_cases i <;> norm_num [L2247Wq, QR.toQ]
  exact h

theorem L2247Shape : L2247Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2247Hlo : ∀ i, ((L2247Lo i).toQ : ℝ) ≤ ((L2247Cq i).toQ : ℝ) := by
  intro i
  have h : (L2247Lo i).toQ ≤ (L2247Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2247Hhi : ∀ i, ((L2247Cq i).toQ : ℝ) ≤ ((L2247Hi i).toQ : ℝ) := by
  intro i
  have h : (L2247Cq i).toQ ≤ (L2247Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2247Hwlo : ∀ i, ((L2247Cq i).toQ : ℝ) - ((L2247Lo i).toQ : ℝ) ≤ ((L2247Wq i).toQ : ℝ) := by
  intro i
  have h : (L2247Cq i).toQ - (L2247Lo i).toQ ≤ (L2247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2247Hwhi : ∀ i, ((L2247Hi i).toQ : ℝ) - ((L2247Cq i).toQ : ℝ) ≤ ((L2247Wq i).toQ : ℝ) := by
  intro i
  have h : (L2247Hi i).toQ - (L2247Cq i).toQ ≤ (L2247Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2247Ctx : NLCtx L2247Cert :=
  mkCtx L2247Cert L2247Hlo L2247Hhi L2247Hwlo L2247Hwhi

/-- **The packed terminal accepts `L2247`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2247Term : pCheckTerm L2247W L2247Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2247TermPos : ∀ x ∈ L2247Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2247Ctx) L2247W_le L2247W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2247Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2247Shape pshapes_len)
    L2247Shape hpos hfoldPS L2247Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2247Bank {x : Fin 6 → ℝ} (hx : x ∈ L2247Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2247TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2248 -/

def L2248Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2248Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2248Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2248Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2248Cert : NLICert6 := mkRad2Cert L2248Lo L2248Hi L2248Cq L2248Wq

def L2248W : Fin 6 → PInt := rad2W L2248Cert

theorem L2248W_le : ∀ i, (L2248Cert.wq i).toQ ≤ (L2248W i).toQ := rad2W_le _

theorem L2248W_nonneg : ∀ i, 0 ≤ (L2248Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2248Wq i).toQ := by fin_cases i <;> norm_num [L2248Wq, QR.toQ]
  exact h

theorem L2248Shape : L2248Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2248Hlo : ∀ i, ((L2248Lo i).toQ : ℝ) ≤ ((L2248Cq i).toQ : ℝ) := by
  intro i
  have h : (L2248Lo i).toQ ≤ (L2248Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2248Hhi : ∀ i, ((L2248Cq i).toQ : ℝ) ≤ ((L2248Hi i).toQ : ℝ) := by
  intro i
  have h : (L2248Cq i).toQ ≤ (L2248Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2248Hwlo : ∀ i, ((L2248Cq i).toQ : ℝ) - ((L2248Lo i).toQ : ℝ) ≤ ((L2248Wq i).toQ : ℝ) := by
  intro i
  have h : (L2248Cq i).toQ - (L2248Lo i).toQ ≤ (L2248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2248Hwhi : ∀ i, ((L2248Hi i).toQ : ℝ) - ((L2248Cq i).toQ : ℝ) ≤ ((L2248Wq i).toQ : ℝ) := by
  intro i
  have h : (L2248Hi i).toQ - (L2248Cq i).toQ ≤ (L2248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2248Ctx : NLCtx L2248Cert :=
  mkCtx L2248Cert L2248Hlo L2248Hhi L2248Hwlo L2248Hwhi

/-- **The packed terminal accepts `L2248`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2248Term : pCheckTerm L2248W L2248Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2248TermPos : ∀ x ∈ L2248Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2248Ctx) L2248W_le L2248W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2248Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2248Shape pshapes_len)
    L2248Shape hpos hfoldPS L2248Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2248Bank {x : Fin 6 → ℝ} (hx : x ∈ L2248Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2248TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2249 -/

def L2249Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2249Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2249Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2249Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2249Cert : NLICert6 := mkRad2Cert L2249Lo L2249Hi L2249Cq L2249Wq

def L2249W : Fin 6 → PInt := rad2W L2249Cert

theorem L2249W_le : ∀ i, (L2249Cert.wq i).toQ ≤ (L2249W i).toQ := rad2W_le _

theorem L2249W_nonneg : ∀ i, 0 ≤ (L2249Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2249Wq i).toQ := by fin_cases i <;> norm_num [L2249Wq, QR.toQ]
  exact h

theorem L2249Shape : L2249Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2249Hlo : ∀ i, ((L2249Lo i).toQ : ℝ) ≤ ((L2249Cq i).toQ : ℝ) := by
  intro i
  have h : (L2249Lo i).toQ ≤ (L2249Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2249Hhi : ∀ i, ((L2249Cq i).toQ : ℝ) ≤ ((L2249Hi i).toQ : ℝ) := by
  intro i
  have h : (L2249Cq i).toQ ≤ (L2249Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2249Hwlo : ∀ i, ((L2249Cq i).toQ : ℝ) - ((L2249Lo i).toQ : ℝ) ≤ ((L2249Wq i).toQ : ℝ) := by
  intro i
  have h : (L2249Cq i).toQ - (L2249Lo i).toQ ≤ (L2249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2249Hwhi : ∀ i, ((L2249Hi i).toQ : ℝ) - ((L2249Cq i).toQ : ℝ) ≤ ((L2249Wq i).toQ : ℝ) := by
  intro i
  have h : (L2249Hi i).toQ - (L2249Cq i).toQ ≤ (L2249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2249Ctx : NLCtx L2249Cert :=
  mkCtx L2249Cert L2249Hlo L2249Hhi L2249Hwlo L2249Hwhi

/-- **The packed terminal accepts `L2249`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2249Term : pCheckTerm L2249W L2249Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2249TermPos : ∀ x ∈ L2249Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2249Ctx) L2249W_le L2249W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2249Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2249Shape pshapes_len)
    L2249Shape hpos hfoldPS L2249Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2249Bank {x : Fin 6 → ℝ} (hx : x ∈ L2249Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2249TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2250 -/

def L2250Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2250Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2250Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2250Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2250Cert : NLICert6 := mkRad2Cert L2250Lo L2250Hi L2250Cq L2250Wq

def L2250W : Fin 6 → PInt := rad2W L2250Cert

theorem L2250W_le : ∀ i, (L2250Cert.wq i).toQ ≤ (L2250W i).toQ := rad2W_le _

theorem L2250W_nonneg : ∀ i, 0 ≤ (L2250Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2250Wq i).toQ := by fin_cases i <;> norm_num [L2250Wq, QR.toQ]
  exact h

theorem L2250Shape : L2250Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2250Hlo : ∀ i, ((L2250Lo i).toQ : ℝ) ≤ ((L2250Cq i).toQ : ℝ) := by
  intro i
  have h : (L2250Lo i).toQ ≤ (L2250Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2250Hhi : ∀ i, ((L2250Cq i).toQ : ℝ) ≤ ((L2250Hi i).toQ : ℝ) := by
  intro i
  have h : (L2250Cq i).toQ ≤ (L2250Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2250Hwlo : ∀ i, ((L2250Cq i).toQ : ℝ) - ((L2250Lo i).toQ : ℝ) ≤ ((L2250Wq i).toQ : ℝ) := by
  intro i
  have h : (L2250Cq i).toQ - (L2250Lo i).toQ ≤ (L2250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2250Hwhi : ∀ i, ((L2250Hi i).toQ : ℝ) - ((L2250Cq i).toQ : ℝ) ≤ ((L2250Wq i).toQ : ℝ) := by
  intro i
  have h : (L2250Hi i).toQ - (L2250Cq i).toQ ≤ (L2250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2250Ctx : NLCtx L2250Cert :=
  mkCtx L2250Cert L2250Hlo L2250Hhi L2250Hwlo L2250Hwhi

/-- **The packed terminal accepts `L2250`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2250Term : pCheckTerm L2250W L2250Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2250TermPos : ∀ x ∈ L2250Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2250Ctx) L2250W_le L2250W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2250Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2250Shape pshapes_len)
    L2250Shape hpos hfoldPS L2250Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2250Bank {x : Fin 6 → ℝ} (hx : x ∈ L2250Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2250TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2251 -/

def L2251Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2251Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2251Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2251Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2251Cert : NLICert6 := mkRad2Cert L2251Lo L2251Hi L2251Cq L2251Wq

def L2251W : Fin 6 → PInt := rad2W L2251Cert

theorem L2251W_le : ∀ i, (L2251Cert.wq i).toQ ≤ (L2251W i).toQ := rad2W_le _

theorem L2251W_nonneg : ∀ i, 0 ≤ (L2251Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2251Wq i).toQ := by fin_cases i <;> norm_num [L2251Wq, QR.toQ]
  exact h

theorem L2251Shape : L2251Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2251Hlo : ∀ i, ((L2251Lo i).toQ : ℝ) ≤ ((L2251Cq i).toQ : ℝ) := by
  intro i
  have h : (L2251Lo i).toQ ≤ (L2251Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2251Hhi : ∀ i, ((L2251Cq i).toQ : ℝ) ≤ ((L2251Hi i).toQ : ℝ) := by
  intro i
  have h : (L2251Cq i).toQ ≤ (L2251Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2251Hwlo : ∀ i, ((L2251Cq i).toQ : ℝ) - ((L2251Lo i).toQ : ℝ) ≤ ((L2251Wq i).toQ : ℝ) := by
  intro i
  have h : (L2251Cq i).toQ - (L2251Lo i).toQ ≤ (L2251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2251Hwhi : ∀ i, ((L2251Hi i).toQ : ℝ) - ((L2251Cq i).toQ : ℝ) ≤ ((L2251Wq i).toQ : ℝ) := by
  intro i
  have h : (L2251Hi i).toQ - (L2251Cq i).toQ ≤ (L2251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2251Ctx : NLCtx L2251Cert :=
  mkCtx L2251Cert L2251Hlo L2251Hhi L2251Hwlo L2251Hwhi

/-- **The packed terminal accepts `L2251`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2251Term : pCheckTerm L2251W L2251Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2251TermPos : ∀ x ∈ L2251Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2251Ctx) L2251W_le L2251W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2251Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2251Shape pshapes_len)
    L2251Shape hpos hfoldPS L2251Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2251Bank {x : Fin 6 → ℝ} (hx : x ∈ L2251Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2251TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2252 -/

def L2252Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2252Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2252Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2252Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2252Cert : NLICert6 := mkRad2Cert L2252Lo L2252Hi L2252Cq L2252Wq

def L2252W : Fin 6 → PInt := rad2W L2252Cert

theorem L2252W_le : ∀ i, (L2252Cert.wq i).toQ ≤ (L2252W i).toQ := rad2W_le _

theorem L2252W_nonneg : ∀ i, 0 ≤ (L2252Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2252Wq i).toQ := by fin_cases i <;> norm_num [L2252Wq, QR.toQ]
  exact h

theorem L2252Shape : L2252Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2252Hlo : ∀ i, ((L2252Lo i).toQ : ℝ) ≤ ((L2252Cq i).toQ : ℝ) := by
  intro i
  have h : (L2252Lo i).toQ ≤ (L2252Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2252Hhi : ∀ i, ((L2252Cq i).toQ : ℝ) ≤ ((L2252Hi i).toQ : ℝ) := by
  intro i
  have h : (L2252Cq i).toQ ≤ (L2252Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2252Hwlo : ∀ i, ((L2252Cq i).toQ : ℝ) - ((L2252Lo i).toQ : ℝ) ≤ ((L2252Wq i).toQ : ℝ) := by
  intro i
  have h : (L2252Cq i).toQ - (L2252Lo i).toQ ≤ (L2252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2252Hwhi : ∀ i, ((L2252Hi i).toQ : ℝ) - ((L2252Cq i).toQ : ℝ) ≤ ((L2252Wq i).toQ : ℝ) := by
  intro i
  have h : (L2252Hi i).toQ - (L2252Cq i).toQ ≤ (L2252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2252Ctx : NLCtx L2252Cert :=
  mkCtx L2252Cert L2252Hlo L2252Hhi L2252Hwlo L2252Hwhi

/-- **The packed terminal accepts `L2252`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2252Term : pCheckTerm L2252W L2252Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2252TermPos : ∀ x ∈ L2252Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2252Ctx) L2252W_le L2252W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2252Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2252Shape pshapes_len)
    L2252Shape hpos hfoldPS L2252Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2252Bank {x : Fin 6 → ℝ} (hx : x ∈ L2252Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2252TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2253 -/

def L2253Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2253Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2253Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2253Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2253Cert : NLICert6 := mkRad2Cert L2253Lo L2253Hi L2253Cq L2253Wq

def L2253W : Fin 6 → PInt := rad2W L2253Cert

theorem L2253W_le : ∀ i, (L2253Cert.wq i).toQ ≤ (L2253W i).toQ := rad2W_le _

theorem L2253W_nonneg : ∀ i, 0 ≤ (L2253Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2253Wq i).toQ := by fin_cases i <;> norm_num [L2253Wq, QR.toQ]
  exact h

theorem L2253Shape : L2253Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2253Hlo : ∀ i, ((L2253Lo i).toQ : ℝ) ≤ ((L2253Cq i).toQ : ℝ) := by
  intro i
  have h : (L2253Lo i).toQ ≤ (L2253Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2253Hhi : ∀ i, ((L2253Cq i).toQ : ℝ) ≤ ((L2253Hi i).toQ : ℝ) := by
  intro i
  have h : (L2253Cq i).toQ ≤ (L2253Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2253Hwlo : ∀ i, ((L2253Cq i).toQ : ℝ) - ((L2253Lo i).toQ : ℝ) ≤ ((L2253Wq i).toQ : ℝ) := by
  intro i
  have h : (L2253Cq i).toQ - (L2253Lo i).toQ ≤ (L2253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2253Hwhi : ∀ i, ((L2253Hi i).toQ : ℝ) - ((L2253Cq i).toQ : ℝ) ≤ ((L2253Wq i).toQ : ℝ) := by
  intro i
  have h : (L2253Hi i).toQ - (L2253Cq i).toQ ≤ (L2253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2253Ctx : NLCtx L2253Cert :=
  mkCtx L2253Cert L2253Hlo L2253Hhi L2253Hwlo L2253Hwhi

/-- **The packed terminal accepts `L2253`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2253Term : pCheckTerm L2253W L2253Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2253TermPos : ∀ x ∈ L2253Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2253Ctx) L2253W_le L2253W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2253Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2253Shape pshapes_len)
    L2253Shape hpos hfoldPS L2253Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2253Bank {x : Fin 6 → ℝ} (hx : x ∈ L2253Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2253TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2254 -/

def L2254Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2254Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2254Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2254Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2254Cert : NLICert6 := mkRad2Cert L2254Lo L2254Hi L2254Cq L2254Wq

def L2254W : Fin 6 → PInt := rad2W L2254Cert

theorem L2254W_le : ∀ i, (L2254Cert.wq i).toQ ≤ (L2254W i).toQ := rad2W_le _

theorem L2254W_nonneg : ∀ i, 0 ≤ (L2254Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2254Wq i).toQ := by fin_cases i <;> norm_num [L2254Wq, QR.toQ]
  exact h

theorem L2254Shape : L2254Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2254Hlo : ∀ i, ((L2254Lo i).toQ : ℝ) ≤ ((L2254Cq i).toQ : ℝ) := by
  intro i
  have h : (L2254Lo i).toQ ≤ (L2254Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2254Hhi : ∀ i, ((L2254Cq i).toQ : ℝ) ≤ ((L2254Hi i).toQ : ℝ) := by
  intro i
  have h : (L2254Cq i).toQ ≤ (L2254Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2254Hwlo : ∀ i, ((L2254Cq i).toQ : ℝ) - ((L2254Lo i).toQ : ℝ) ≤ ((L2254Wq i).toQ : ℝ) := by
  intro i
  have h : (L2254Cq i).toQ - (L2254Lo i).toQ ≤ (L2254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2254Hwhi : ∀ i, ((L2254Hi i).toQ : ℝ) - ((L2254Cq i).toQ : ℝ) ≤ ((L2254Wq i).toQ : ℝ) := by
  intro i
  have h : (L2254Hi i).toQ - (L2254Cq i).toQ ≤ (L2254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2254Ctx : NLCtx L2254Cert :=
  mkCtx L2254Cert L2254Hlo L2254Hhi L2254Hwlo L2254Hwhi

/-- **The packed terminal accepts `L2254`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2254Term : pCheckTerm L2254W L2254Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2254TermPos : ∀ x ∈ L2254Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2254Ctx) L2254W_le L2254W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2254Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2254Shape pshapes_len)
    L2254Shape hpos hfoldPS L2254Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2254Bank {x : Fin 6 → ℝ} (hx : x ∈ L2254Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2254TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2255 -/

def L2255Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2255Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2255Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2255Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2255Cert : NLICert6 := mkRad2Cert L2255Lo L2255Hi L2255Cq L2255Wq

def L2255W : Fin 6 → PInt := rad2W L2255Cert

theorem L2255W_le : ∀ i, (L2255Cert.wq i).toQ ≤ (L2255W i).toQ := rad2W_le _

theorem L2255W_nonneg : ∀ i, 0 ≤ (L2255Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2255Wq i).toQ := by fin_cases i <;> norm_num [L2255Wq, QR.toQ]
  exact h

theorem L2255Shape : L2255Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2255Hlo : ∀ i, ((L2255Lo i).toQ : ℝ) ≤ ((L2255Cq i).toQ : ℝ) := by
  intro i
  have h : (L2255Lo i).toQ ≤ (L2255Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2255Hhi : ∀ i, ((L2255Cq i).toQ : ℝ) ≤ ((L2255Hi i).toQ : ℝ) := by
  intro i
  have h : (L2255Cq i).toQ ≤ (L2255Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2255Hwlo : ∀ i, ((L2255Cq i).toQ : ℝ) - ((L2255Lo i).toQ : ℝ) ≤ ((L2255Wq i).toQ : ℝ) := by
  intro i
  have h : (L2255Cq i).toQ - (L2255Lo i).toQ ≤ (L2255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2255Hwhi : ∀ i, ((L2255Hi i).toQ : ℝ) - ((L2255Cq i).toQ : ℝ) ≤ ((L2255Wq i).toQ : ℝ) := by
  intro i
  have h : (L2255Hi i).toQ - (L2255Cq i).toQ ≤ (L2255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2255Ctx : NLCtx L2255Cert :=
  mkCtx L2255Cert L2255Hlo L2255Hhi L2255Hwlo L2255Hwhi

/-- **The packed terminal accepts `L2255`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2255Term : pCheckTerm L2255W L2255Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2255TermPos : ∀ x ∈ L2255Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2255Ctx) L2255W_le L2255W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2255Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2255Shape pshapes_len)
    L2255Shape hpos hfoldPS L2255Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2255Bank {x : Fin 6 → ℝ} (hx : x ∈ L2255Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2255TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
