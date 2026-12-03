/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_112 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1792 -/

def L1792Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1792Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1792Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1792Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1792Cert : NLICert6 := mkRad2Cert L1792Lo L1792Hi L1792Cq L1792Wq

def L1792W : Fin 6 → PInt := rad2W L1792Cert

theorem L1792W_le : ∀ i, (L1792Cert.wq i).toQ ≤ (L1792W i).toQ := rad2W_le _

theorem L1792W_nonneg : ∀ i, 0 ≤ (L1792Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1792Wq i).toQ := by fin_cases i <;> norm_num [L1792Wq, QR.toQ]
  exact h

theorem L1792Shape : L1792Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1792Hlo : ∀ i, ((L1792Lo i).toQ : ℝ) ≤ ((L1792Cq i).toQ : ℝ) := by
  intro i
  have h : (L1792Lo i).toQ ≤ (L1792Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1792Hhi : ∀ i, ((L1792Cq i).toQ : ℝ) ≤ ((L1792Hi i).toQ : ℝ) := by
  intro i
  have h : (L1792Cq i).toQ ≤ (L1792Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1792Hwlo : ∀ i, ((L1792Cq i).toQ : ℝ) - ((L1792Lo i).toQ : ℝ) ≤ ((L1792Wq i).toQ : ℝ) := by
  intro i
  have h : (L1792Cq i).toQ - (L1792Lo i).toQ ≤ (L1792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1792Hwhi : ∀ i, ((L1792Hi i).toQ : ℝ) - ((L1792Cq i).toQ : ℝ) ≤ ((L1792Wq i).toQ : ℝ) := by
  intro i
  have h : (L1792Hi i).toQ - (L1792Cq i).toQ ≤ (L1792Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1792Ctx : NLCtx L1792Cert :=
  mkCtx L1792Cert L1792Hlo L1792Hhi L1792Hwlo L1792Hwhi

/-- **The packed terminal accepts `L1792`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1792Term : pCheckTerm L1792W L1792Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1792TermPos : ∀ x ∈ L1792Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1792Ctx) L1792W_le L1792W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1792Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1792Shape pshapes_len)
    L1792Shape hpos hfoldPS L1792Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1792Bank {x : Fin 6 → ℝ} (hx : x ∈ L1792Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1792TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1793 -/

def L1793Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1793Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1793Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1793Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1793Cert : NLICert6 := mkRad2Cert L1793Lo L1793Hi L1793Cq L1793Wq

def L1793W : Fin 6 → PInt := rad2W L1793Cert

theorem L1793W_le : ∀ i, (L1793Cert.wq i).toQ ≤ (L1793W i).toQ := rad2W_le _

theorem L1793W_nonneg : ∀ i, 0 ≤ (L1793Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1793Wq i).toQ := by fin_cases i <;> norm_num [L1793Wq, QR.toQ]
  exact h

theorem L1793Shape : L1793Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1793Hlo : ∀ i, ((L1793Lo i).toQ : ℝ) ≤ ((L1793Cq i).toQ : ℝ) := by
  intro i
  have h : (L1793Lo i).toQ ≤ (L1793Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1793Hhi : ∀ i, ((L1793Cq i).toQ : ℝ) ≤ ((L1793Hi i).toQ : ℝ) := by
  intro i
  have h : (L1793Cq i).toQ ≤ (L1793Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1793Hwlo : ∀ i, ((L1793Cq i).toQ : ℝ) - ((L1793Lo i).toQ : ℝ) ≤ ((L1793Wq i).toQ : ℝ) := by
  intro i
  have h : (L1793Cq i).toQ - (L1793Lo i).toQ ≤ (L1793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1793Hwhi : ∀ i, ((L1793Hi i).toQ : ℝ) - ((L1793Cq i).toQ : ℝ) ≤ ((L1793Wq i).toQ : ℝ) := by
  intro i
  have h : (L1793Hi i).toQ - (L1793Cq i).toQ ≤ (L1793Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1793Ctx : NLCtx L1793Cert :=
  mkCtx L1793Cert L1793Hlo L1793Hhi L1793Hwlo L1793Hwhi

/-- **The packed terminal accepts `L1793`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1793Term : pCheckTerm L1793W L1793Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1793TermPos : ∀ x ∈ L1793Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1793Ctx) L1793W_le L1793W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1793Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1793Shape pshapes_len)
    L1793Shape hpos hfoldPS L1793Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1793Bank {x : Fin 6 → ℝ} (hx : x ∈ L1793Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1793TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1794 -/

def L1794Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1794Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1794Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1794Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1794Cert : NLICert6 := mkRad2Cert L1794Lo L1794Hi L1794Cq L1794Wq

def L1794W : Fin 6 → PInt := rad2W L1794Cert

theorem L1794W_le : ∀ i, (L1794Cert.wq i).toQ ≤ (L1794W i).toQ := rad2W_le _

theorem L1794W_nonneg : ∀ i, 0 ≤ (L1794Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1794Wq i).toQ := by fin_cases i <;> norm_num [L1794Wq, QR.toQ]
  exact h

theorem L1794Shape : L1794Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1794Hlo : ∀ i, ((L1794Lo i).toQ : ℝ) ≤ ((L1794Cq i).toQ : ℝ) := by
  intro i
  have h : (L1794Lo i).toQ ≤ (L1794Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1794Hhi : ∀ i, ((L1794Cq i).toQ : ℝ) ≤ ((L1794Hi i).toQ : ℝ) := by
  intro i
  have h : (L1794Cq i).toQ ≤ (L1794Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1794Hwlo : ∀ i, ((L1794Cq i).toQ : ℝ) - ((L1794Lo i).toQ : ℝ) ≤ ((L1794Wq i).toQ : ℝ) := by
  intro i
  have h : (L1794Cq i).toQ - (L1794Lo i).toQ ≤ (L1794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1794Hwhi : ∀ i, ((L1794Hi i).toQ : ℝ) - ((L1794Cq i).toQ : ℝ) ≤ ((L1794Wq i).toQ : ℝ) := by
  intro i
  have h : (L1794Hi i).toQ - (L1794Cq i).toQ ≤ (L1794Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1794Ctx : NLCtx L1794Cert :=
  mkCtx L1794Cert L1794Hlo L1794Hhi L1794Hwlo L1794Hwhi

/-- **The packed terminal accepts `L1794`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1794Term : pCheckTerm L1794W L1794Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1794TermPos : ∀ x ∈ L1794Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1794Ctx) L1794W_le L1794W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1794Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1794Shape pshapes_len)
    L1794Shape hpos hfoldPS L1794Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1794Bank {x : Fin 6 → ℝ} (hx : x ∈ L1794Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1794TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1795 -/

def L1795Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1795Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1795Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1795Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1795Cert : NLICert6 := mkRad2Cert L1795Lo L1795Hi L1795Cq L1795Wq

def L1795W : Fin 6 → PInt := rad2W L1795Cert

theorem L1795W_le : ∀ i, (L1795Cert.wq i).toQ ≤ (L1795W i).toQ := rad2W_le _

theorem L1795W_nonneg : ∀ i, 0 ≤ (L1795Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1795Wq i).toQ := by fin_cases i <;> norm_num [L1795Wq, QR.toQ]
  exact h

theorem L1795Shape : L1795Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1795Hlo : ∀ i, ((L1795Lo i).toQ : ℝ) ≤ ((L1795Cq i).toQ : ℝ) := by
  intro i
  have h : (L1795Lo i).toQ ≤ (L1795Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1795Hhi : ∀ i, ((L1795Cq i).toQ : ℝ) ≤ ((L1795Hi i).toQ : ℝ) := by
  intro i
  have h : (L1795Cq i).toQ ≤ (L1795Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1795Hwlo : ∀ i, ((L1795Cq i).toQ : ℝ) - ((L1795Lo i).toQ : ℝ) ≤ ((L1795Wq i).toQ : ℝ) := by
  intro i
  have h : (L1795Cq i).toQ - (L1795Lo i).toQ ≤ (L1795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1795Hwhi : ∀ i, ((L1795Hi i).toQ : ℝ) - ((L1795Cq i).toQ : ℝ) ≤ ((L1795Wq i).toQ : ℝ) := by
  intro i
  have h : (L1795Hi i).toQ - (L1795Cq i).toQ ≤ (L1795Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1795Ctx : NLCtx L1795Cert :=
  mkCtx L1795Cert L1795Hlo L1795Hhi L1795Hwlo L1795Hwhi

/-- **The packed terminal accepts `L1795`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1795Term : pCheckTerm L1795W L1795Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1795TermPos : ∀ x ∈ L1795Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1795Ctx) L1795W_le L1795W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1795Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1795Shape pshapes_len)
    L1795Shape hpos hfoldPS L1795Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1795Bank {x : Fin 6 → ℝ} (hx : x ∈ L1795Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1795TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1796 -/

def L1796Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1796Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1796Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1796Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1796Cert : NLICert6 := mkRad2Cert L1796Lo L1796Hi L1796Cq L1796Wq

def L1796W : Fin 6 → PInt := rad2W L1796Cert

theorem L1796W_le : ∀ i, (L1796Cert.wq i).toQ ≤ (L1796W i).toQ := rad2W_le _

theorem L1796W_nonneg : ∀ i, 0 ≤ (L1796Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1796Wq i).toQ := by fin_cases i <;> norm_num [L1796Wq, QR.toQ]
  exact h

theorem L1796Shape : L1796Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1796Hlo : ∀ i, ((L1796Lo i).toQ : ℝ) ≤ ((L1796Cq i).toQ : ℝ) := by
  intro i
  have h : (L1796Lo i).toQ ≤ (L1796Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1796Hhi : ∀ i, ((L1796Cq i).toQ : ℝ) ≤ ((L1796Hi i).toQ : ℝ) := by
  intro i
  have h : (L1796Cq i).toQ ≤ (L1796Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1796Hwlo : ∀ i, ((L1796Cq i).toQ : ℝ) - ((L1796Lo i).toQ : ℝ) ≤ ((L1796Wq i).toQ : ℝ) := by
  intro i
  have h : (L1796Cq i).toQ - (L1796Lo i).toQ ≤ (L1796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1796Hwhi : ∀ i, ((L1796Hi i).toQ : ℝ) - ((L1796Cq i).toQ : ℝ) ≤ ((L1796Wq i).toQ : ℝ) := by
  intro i
  have h : (L1796Hi i).toQ - (L1796Cq i).toQ ≤ (L1796Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1796Ctx : NLCtx L1796Cert :=
  mkCtx L1796Cert L1796Hlo L1796Hhi L1796Hwlo L1796Hwhi

/-- **The packed terminal accepts `L1796`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1796Term : pCheckTerm L1796W L1796Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1796TermPos : ∀ x ∈ L1796Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1796Ctx) L1796W_le L1796W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1796Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1796Shape pshapes_len)
    L1796Shape hpos hfoldPS L1796Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1796Bank {x : Fin 6 → ℝ} (hx : x ∈ L1796Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1796TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1797 -/

def L1797Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1797Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1797Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1797Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1797Cert : NLICert6 := mkRad2Cert L1797Lo L1797Hi L1797Cq L1797Wq

def L1797W : Fin 6 → PInt := rad2W L1797Cert

theorem L1797W_le : ∀ i, (L1797Cert.wq i).toQ ≤ (L1797W i).toQ := rad2W_le _

theorem L1797W_nonneg : ∀ i, 0 ≤ (L1797Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1797Wq i).toQ := by fin_cases i <;> norm_num [L1797Wq, QR.toQ]
  exact h

theorem L1797Shape : L1797Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1797Hlo : ∀ i, ((L1797Lo i).toQ : ℝ) ≤ ((L1797Cq i).toQ : ℝ) := by
  intro i
  have h : (L1797Lo i).toQ ≤ (L1797Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1797Hhi : ∀ i, ((L1797Cq i).toQ : ℝ) ≤ ((L1797Hi i).toQ : ℝ) := by
  intro i
  have h : (L1797Cq i).toQ ≤ (L1797Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1797Hwlo : ∀ i, ((L1797Cq i).toQ : ℝ) - ((L1797Lo i).toQ : ℝ) ≤ ((L1797Wq i).toQ : ℝ) := by
  intro i
  have h : (L1797Cq i).toQ - (L1797Lo i).toQ ≤ (L1797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1797Hwhi : ∀ i, ((L1797Hi i).toQ : ℝ) - ((L1797Cq i).toQ : ℝ) ≤ ((L1797Wq i).toQ : ℝ) := by
  intro i
  have h : (L1797Hi i).toQ - (L1797Cq i).toQ ≤ (L1797Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1797Ctx : NLCtx L1797Cert :=
  mkCtx L1797Cert L1797Hlo L1797Hhi L1797Hwlo L1797Hwhi

/-- **The packed terminal accepts `L1797`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1797Term : pCheckTerm L1797W L1797Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1797TermPos : ∀ x ∈ L1797Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1797Ctx) L1797W_le L1797W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1797Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1797Shape pshapes_len)
    L1797Shape hpos hfoldPS L1797Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1797Bank {x : Fin 6 → ℝ} (hx : x ∈ L1797Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1797TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1798 -/

def L1798Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1798Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1798Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1798Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1798Cert : NLICert6 := mkRad2Cert L1798Lo L1798Hi L1798Cq L1798Wq

def L1798W : Fin 6 → PInt := rad2W L1798Cert

theorem L1798W_le : ∀ i, (L1798Cert.wq i).toQ ≤ (L1798W i).toQ := rad2W_le _

theorem L1798W_nonneg : ∀ i, 0 ≤ (L1798Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1798Wq i).toQ := by fin_cases i <;> norm_num [L1798Wq, QR.toQ]
  exact h

theorem L1798Shape : L1798Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1798Hlo : ∀ i, ((L1798Lo i).toQ : ℝ) ≤ ((L1798Cq i).toQ : ℝ) := by
  intro i
  have h : (L1798Lo i).toQ ≤ (L1798Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1798Hhi : ∀ i, ((L1798Cq i).toQ : ℝ) ≤ ((L1798Hi i).toQ : ℝ) := by
  intro i
  have h : (L1798Cq i).toQ ≤ (L1798Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1798Hwlo : ∀ i, ((L1798Cq i).toQ : ℝ) - ((L1798Lo i).toQ : ℝ) ≤ ((L1798Wq i).toQ : ℝ) := by
  intro i
  have h : (L1798Cq i).toQ - (L1798Lo i).toQ ≤ (L1798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1798Hwhi : ∀ i, ((L1798Hi i).toQ : ℝ) - ((L1798Cq i).toQ : ℝ) ≤ ((L1798Wq i).toQ : ℝ) := by
  intro i
  have h : (L1798Hi i).toQ - (L1798Cq i).toQ ≤ (L1798Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1798Ctx : NLCtx L1798Cert :=
  mkCtx L1798Cert L1798Hlo L1798Hhi L1798Hwlo L1798Hwhi

/-- **The packed terminal accepts `L1798`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1798Term : pCheckTerm L1798W L1798Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1798TermPos : ∀ x ∈ L1798Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1798Ctx) L1798W_le L1798W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1798Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1798Shape pshapes_len)
    L1798Shape hpos hfoldPS L1798Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1798Bank {x : Fin 6 → ℝ} (hx : x ∈ L1798Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1798TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1799 -/

def L1799Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1799Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1799Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1799Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1799Cert : NLICert6 := mkRad2Cert L1799Lo L1799Hi L1799Cq L1799Wq

def L1799W : Fin 6 → PInt := rad2W L1799Cert

theorem L1799W_le : ∀ i, (L1799Cert.wq i).toQ ≤ (L1799W i).toQ := rad2W_le _

theorem L1799W_nonneg : ∀ i, 0 ≤ (L1799Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1799Wq i).toQ := by fin_cases i <;> norm_num [L1799Wq, QR.toQ]
  exact h

theorem L1799Shape : L1799Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1799Hlo : ∀ i, ((L1799Lo i).toQ : ℝ) ≤ ((L1799Cq i).toQ : ℝ) := by
  intro i
  have h : (L1799Lo i).toQ ≤ (L1799Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1799Hhi : ∀ i, ((L1799Cq i).toQ : ℝ) ≤ ((L1799Hi i).toQ : ℝ) := by
  intro i
  have h : (L1799Cq i).toQ ≤ (L1799Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1799Hwlo : ∀ i, ((L1799Cq i).toQ : ℝ) - ((L1799Lo i).toQ : ℝ) ≤ ((L1799Wq i).toQ : ℝ) := by
  intro i
  have h : (L1799Cq i).toQ - (L1799Lo i).toQ ≤ (L1799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1799Hwhi : ∀ i, ((L1799Hi i).toQ : ℝ) - ((L1799Cq i).toQ : ℝ) ≤ ((L1799Wq i).toQ : ℝ) := by
  intro i
  have h : (L1799Hi i).toQ - (L1799Cq i).toQ ≤ (L1799Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1799Ctx : NLCtx L1799Cert :=
  mkCtx L1799Cert L1799Hlo L1799Hhi L1799Hwlo L1799Hwhi

/-- **The packed terminal accepts `L1799`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1799Term : pCheckTerm L1799W L1799Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1799TermPos : ∀ x ∈ L1799Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1799Ctx) L1799W_le L1799W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1799Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1799Shape pshapes_len)
    L1799Shape hpos hfoldPS L1799Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1799Bank {x : Fin 6 → ℝ} (hx : x ∈ L1799Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1799TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1800 -/

def L1800Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1800Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1800Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1800Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1800Cert : NLICert6 := mkRad2Cert L1800Lo L1800Hi L1800Cq L1800Wq

def L1800W : Fin 6 → PInt := rad2W L1800Cert

theorem L1800W_le : ∀ i, (L1800Cert.wq i).toQ ≤ (L1800W i).toQ := rad2W_le _

theorem L1800W_nonneg : ∀ i, 0 ≤ (L1800Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1800Wq i).toQ := by fin_cases i <;> norm_num [L1800Wq, QR.toQ]
  exact h

theorem L1800Shape : L1800Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1800Hlo : ∀ i, ((L1800Lo i).toQ : ℝ) ≤ ((L1800Cq i).toQ : ℝ) := by
  intro i
  have h : (L1800Lo i).toQ ≤ (L1800Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1800Hhi : ∀ i, ((L1800Cq i).toQ : ℝ) ≤ ((L1800Hi i).toQ : ℝ) := by
  intro i
  have h : (L1800Cq i).toQ ≤ (L1800Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1800Hwlo : ∀ i, ((L1800Cq i).toQ : ℝ) - ((L1800Lo i).toQ : ℝ) ≤ ((L1800Wq i).toQ : ℝ) := by
  intro i
  have h : (L1800Cq i).toQ - (L1800Lo i).toQ ≤ (L1800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1800Hwhi : ∀ i, ((L1800Hi i).toQ : ℝ) - ((L1800Cq i).toQ : ℝ) ≤ ((L1800Wq i).toQ : ℝ) := by
  intro i
  have h : (L1800Hi i).toQ - (L1800Cq i).toQ ≤ (L1800Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1800Ctx : NLCtx L1800Cert :=
  mkCtx L1800Cert L1800Hlo L1800Hhi L1800Hwlo L1800Hwhi

/-- **The packed terminal accepts `L1800`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1800Term : pCheckTerm L1800W L1800Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1800TermPos : ∀ x ∈ L1800Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1800Ctx) L1800W_le L1800W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1800Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1800Shape pshapes_len)
    L1800Shape hpos hfoldPS L1800Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1800Bank {x : Fin 6 → ℝ} (hx : x ∈ L1800Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1800TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1801 -/

def L1801Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1801Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1801Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1801Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1801Cert : NLICert6 := mkRad2Cert L1801Lo L1801Hi L1801Cq L1801Wq

def L1801W : Fin 6 → PInt := rad2W L1801Cert

theorem L1801W_le : ∀ i, (L1801Cert.wq i).toQ ≤ (L1801W i).toQ := rad2W_le _

theorem L1801W_nonneg : ∀ i, 0 ≤ (L1801Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1801Wq i).toQ := by fin_cases i <;> norm_num [L1801Wq, QR.toQ]
  exact h

theorem L1801Shape : L1801Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1801Hlo : ∀ i, ((L1801Lo i).toQ : ℝ) ≤ ((L1801Cq i).toQ : ℝ) := by
  intro i
  have h : (L1801Lo i).toQ ≤ (L1801Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1801Hhi : ∀ i, ((L1801Cq i).toQ : ℝ) ≤ ((L1801Hi i).toQ : ℝ) := by
  intro i
  have h : (L1801Cq i).toQ ≤ (L1801Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1801Hwlo : ∀ i, ((L1801Cq i).toQ : ℝ) - ((L1801Lo i).toQ : ℝ) ≤ ((L1801Wq i).toQ : ℝ) := by
  intro i
  have h : (L1801Cq i).toQ - (L1801Lo i).toQ ≤ (L1801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1801Hwhi : ∀ i, ((L1801Hi i).toQ : ℝ) - ((L1801Cq i).toQ : ℝ) ≤ ((L1801Wq i).toQ : ℝ) := by
  intro i
  have h : (L1801Hi i).toQ - (L1801Cq i).toQ ≤ (L1801Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1801Ctx : NLCtx L1801Cert :=
  mkCtx L1801Cert L1801Hlo L1801Hhi L1801Hwlo L1801Hwhi

/-- **The packed terminal accepts `L1801`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1801Term : pCheckTerm L1801W L1801Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1801TermPos : ∀ x ∈ L1801Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1801Ctx) L1801W_le L1801W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1801Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1801Shape pshapes_len)
    L1801Shape hpos hfoldPS L1801Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1801Bank {x : Fin 6 → ℝ} (hx : x ∈ L1801Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1801TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1802 -/

def L1802Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1802Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1802Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1802Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1802Cert : NLICert6 := mkRad2Cert L1802Lo L1802Hi L1802Cq L1802Wq

def L1802W : Fin 6 → PInt := rad2W L1802Cert

theorem L1802W_le : ∀ i, (L1802Cert.wq i).toQ ≤ (L1802W i).toQ := rad2W_le _

theorem L1802W_nonneg : ∀ i, 0 ≤ (L1802Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1802Wq i).toQ := by fin_cases i <;> norm_num [L1802Wq, QR.toQ]
  exact h

theorem L1802Shape : L1802Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1802Hlo : ∀ i, ((L1802Lo i).toQ : ℝ) ≤ ((L1802Cq i).toQ : ℝ) := by
  intro i
  have h : (L1802Lo i).toQ ≤ (L1802Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1802Hhi : ∀ i, ((L1802Cq i).toQ : ℝ) ≤ ((L1802Hi i).toQ : ℝ) := by
  intro i
  have h : (L1802Cq i).toQ ≤ (L1802Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1802Hwlo : ∀ i, ((L1802Cq i).toQ : ℝ) - ((L1802Lo i).toQ : ℝ) ≤ ((L1802Wq i).toQ : ℝ) := by
  intro i
  have h : (L1802Cq i).toQ - (L1802Lo i).toQ ≤ (L1802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1802Hwhi : ∀ i, ((L1802Hi i).toQ : ℝ) - ((L1802Cq i).toQ : ℝ) ≤ ((L1802Wq i).toQ : ℝ) := by
  intro i
  have h : (L1802Hi i).toQ - (L1802Cq i).toQ ≤ (L1802Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1802Ctx : NLCtx L1802Cert :=
  mkCtx L1802Cert L1802Hlo L1802Hhi L1802Hwlo L1802Hwhi

/-- **The packed terminal accepts `L1802`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1802Term : pCheckTerm L1802W L1802Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1802TermPos : ∀ x ∈ L1802Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1802Ctx) L1802W_le L1802W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1802Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1802Shape pshapes_len)
    L1802Shape hpos hfoldPS L1802Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1802Bank {x : Fin 6 → ℝ} (hx : x ∈ L1802Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1802TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1803 -/

def L1803Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1803Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1803Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1803Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1803Cert : NLICert6 := mkRad2Cert L1803Lo L1803Hi L1803Cq L1803Wq

def L1803W : Fin 6 → PInt := rad2W L1803Cert

theorem L1803W_le : ∀ i, (L1803Cert.wq i).toQ ≤ (L1803W i).toQ := rad2W_le _

theorem L1803W_nonneg : ∀ i, 0 ≤ (L1803Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1803Wq i).toQ := by fin_cases i <;> norm_num [L1803Wq, QR.toQ]
  exact h

theorem L1803Shape : L1803Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1803Hlo : ∀ i, ((L1803Lo i).toQ : ℝ) ≤ ((L1803Cq i).toQ : ℝ) := by
  intro i
  have h : (L1803Lo i).toQ ≤ (L1803Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1803Hhi : ∀ i, ((L1803Cq i).toQ : ℝ) ≤ ((L1803Hi i).toQ : ℝ) := by
  intro i
  have h : (L1803Cq i).toQ ≤ (L1803Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1803Hwlo : ∀ i, ((L1803Cq i).toQ : ℝ) - ((L1803Lo i).toQ : ℝ) ≤ ((L1803Wq i).toQ : ℝ) := by
  intro i
  have h : (L1803Cq i).toQ - (L1803Lo i).toQ ≤ (L1803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1803Hwhi : ∀ i, ((L1803Hi i).toQ : ℝ) - ((L1803Cq i).toQ : ℝ) ≤ ((L1803Wq i).toQ : ℝ) := by
  intro i
  have h : (L1803Hi i).toQ - (L1803Cq i).toQ ≤ (L1803Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1803Ctx : NLCtx L1803Cert :=
  mkCtx L1803Cert L1803Hlo L1803Hhi L1803Hwlo L1803Hwhi

/-- **The packed terminal accepts `L1803`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1803Term : pCheckTerm L1803W L1803Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1803TermPos : ∀ x ∈ L1803Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1803Ctx) L1803W_le L1803W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1803Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1803Shape pshapes_len)
    L1803Shape hpos hfoldPS L1803Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1803Bank {x : Fin 6 → ℝ} (hx : x ∈ L1803Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1803TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1804 -/

def L1804Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1804Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1804Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1804Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1804Cert : NLICert6 := mkRad2Cert L1804Lo L1804Hi L1804Cq L1804Wq

def L1804W : Fin 6 → PInt := rad2W L1804Cert

theorem L1804W_le : ∀ i, (L1804Cert.wq i).toQ ≤ (L1804W i).toQ := rad2W_le _

theorem L1804W_nonneg : ∀ i, 0 ≤ (L1804Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1804Wq i).toQ := by fin_cases i <;> norm_num [L1804Wq, QR.toQ]
  exact h

theorem L1804Shape : L1804Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1804Hlo : ∀ i, ((L1804Lo i).toQ : ℝ) ≤ ((L1804Cq i).toQ : ℝ) := by
  intro i
  have h : (L1804Lo i).toQ ≤ (L1804Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1804Hhi : ∀ i, ((L1804Cq i).toQ : ℝ) ≤ ((L1804Hi i).toQ : ℝ) := by
  intro i
  have h : (L1804Cq i).toQ ≤ (L1804Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1804Hwlo : ∀ i, ((L1804Cq i).toQ : ℝ) - ((L1804Lo i).toQ : ℝ) ≤ ((L1804Wq i).toQ : ℝ) := by
  intro i
  have h : (L1804Cq i).toQ - (L1804Lo i).toQ ≤ (L1804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1804Hwhi : ∀ i, ((L1804Hi i).toQ : ℝ) - ((L1804Cq i).toQ : ℝ) ≤ ((L1804Wq i).toQ : ℝ) := by
  intro i
  have h : (L1804Hi i).toQ - (L1804Cq i).toQ ≤ (L1804Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1804Ctx : NLCtx L1804Cert :=
  mkCtx L1804Cert L1804Hlo L1804Hhi L1804Hwlo L1804Hwhi

/-- **The packed terminal accepts `L1804`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1804Term : pCheckTerm L1804W L1804Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1804TermPos : ∀ x ∈ L1804Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1804Ctx) L1804W_le L1804W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1804Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1804Shape pshapes_len)
    L1804Shape hpos hfoldPS L1804Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1804Bank {x : Fin 6 → ℝ} (hx : x ∈ L1804Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1804TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1805 -/

def L1805Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1805Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1805Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1805Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1805Cert : NLICert6 := mkRad2Cert L1805Lo L1805Hi L1805Cq L1805Wq

def L1805W : Fin 6 → PInt := rad2W L1805Cert

theorem L1805W_le : ∀ i, (L1805Cert.wq i).toQ ≤ (L1805W i).toQ := rad2W_le _

theorem L1805W_nonneg : ∀ i, 0 ≤ (L1805Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1805Wq i).toQ := by fin_cases i <;> norm_num [L1805Wq, QR.toQ]
  exact h

theorem L1805Shape : L1805Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1805Hlo : ∀ i, ((L1805Lo i).toQ : ℝ) ≤ ((L1805Cq i).toQ : ℝ) := by
  intro i
  have h : (L1805Lo i).toQ ≤ (L1805Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1805Hhi : ∀ i, ((L1805Cq i).toQ : ℝ) ≤ ((L1805Hi i).toQ : ℝ) := by
  intro i
  have h : (L1805Cq i).toQ ≤ (L1805Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1805Hwlo : ∀ i, ((L1805Cq i).toQ : ℝ) - ((L1805Lo i).toQ : ℝ) ≤ ((L1805Wq i).toQ : ℝ) := by
  intro i
  have h : (L1805Cq i).toQ - (L1805Lo i).toQ ≤ (L1805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1805Hwhi : ∀ i, ((L1805Hi i).toQ : ℝ) - ((L1805Cq i).toQ : ℝ) ≤ ((L1805Wq i).toQ : ℝ) := by
  intro i
  have h : (L1805Hi i).toQ - (L1805Cq i).toQ ≤ (L1805Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1805Ctx : NLCtx L1805Cert :=
  mkCtx L1805Cert L1805Hlo L1805Hhi L1805Hwlo L1805Hwhi

/-- **The packed terminal accepts `L1805`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1805Term : pCheckTerm L1805W L1805Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1805TermPos : ∀ x ∈ L1805Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1805Ctx) L1805W_le L1805W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1805Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1805Shape pshapes_len)
    L1805Shape hpos hfoldPS L1805Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1805Bank {x : Fin 6 → ℝ} (hx : x ∈ L1805Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1805TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1806 -/

def L1806Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1806Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1806Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1806Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1806Cert : NLICert6 := mkRad2Cert L1806Lo L1806Hi L1806Cq L1806Wq

def L1806W : Fin 6 → PInt := rad2W L1806Cert

theorem L1806W_le : ∀ i, (L1806Cert.wq i).toQ ≤ (L1806W i).toQ := rad2W_le _

theorem L1806W_nonneg : ∀ i, 0 ≤ (L1806Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1806Wq i).toQ := by fin_cases i <;> norm_num [L1806Wq, QR.toQ]
  exact h

theorem L1806Shape : L1806Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1806Hlo : ∀ i, ((L1806Lo i).toQ : ℝ) ≤ ((L1806Cq i).toQ : ℝ) := by
  intro i
  have h : (L1806Lo i).toQ ≤ (L1806Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1806Hhi : ∀ i, ((L1806Cq i).toQ : ℝ) ≤ ((L1806Hi i).toQ : ℝ) := by
  intro i
  have h : (L1806Cq i).toQ ≤ (L1806Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1806Hwlo : ∀ i, ((L1806Cq i).toQ : ℝ) - ((L1806Lo i).toQ : ℝ) ≤ ((L1806Wq i).toQ : ℝ) := by
  intro i
  have h : (L1806Cq i).toQ - (L1806Lo i).toQ ≤ (L1806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1806Hwhi : ∀ i, ((L1806Hi i).toQ : ℝ) - ((L1806Cq i).toQ : ℝ) ≤ ((L1806Wq i).toQ : ℝ) := by
  intro i
  have h : (L1806Hi i).toQ - (L1806Cq i).toQ ≤ (L1806Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1806Ctx : NLCtx L1806Cert :=
  mkCtx L1806Cert L1806Hlo L1806Hhi L1806Hwlo L1806Hwhi

/-- **The packed terminal accepts `L1806`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1806Term : pCheckTerm L1806W L1806Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1806TermPos : ∀ x ∈ L1806Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1806Ctx) L1806W_le L1806W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1806Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1806Shape pshapes_len)
    L1806Shape hpos hfoldPS L1806Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1806Bank {x : Fin 6 → ℝ} (hx : x ∈ L1806Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1806TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1807 -/

def L1807Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1807Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1807Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1807Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1807Cert : NLICert6 := mkRad2Cert L1807Lo L1807Hi L1807Cq L1807Wq

def L1807W : Fin 6 → PInt := rad2W L1807Cert

theorem L1807W_le : ∀ i, (L1807Cert.wq i).toQ ≤ (L1807W i).toQ := rad2W_le _

theorem L1807W_nonneg : ∀ i, 0 ≤ (L1807Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1807Wq i).toQ := by fin_cases i <;> norm_num [L1807Wq, QR.toQ]
  exact h

theorem L1807Shape : L1807Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1807Hlo : ∀ i, ((L1807Lo i).toQ : ℝ) ≤ ((L1807Cq i).toQ : ℝ) := by
  intro i
  have h : (L1807Lo i).toQ ≤ (L1807Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1807Hhi : ∀ i, ((L1807Cq i).toQ : ℝ) ≤ ((L1807Hi i).toQ : ℝ) := by
  intro i
  have h : (L1807Cq i).toQ ≤ (L1807Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1807Hwlo : ∀ i, ((L1807Cq i).toQ : ℝ) - ((L1807Lo i).toQ : ℝ) ≤ ((L1807Wq i).toQ : ℝ) := by
  intro i
  have h : (L1807Cq i).toQ - (L1807Lo i).toQ ≤ (L1807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1807Hwhi : ∀ i, ((L1807Hi i).toQ : ℝ) - ((L1807Cq i).toQ : ℝ) ≤ ((L1807Wq i).toQ : ℝ) := by
  intro i
  have h : (L1807Hi i).toQ - (L1807Cq i).toQ ≤ (L1807Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1807Ctx : NLCtx L1807Cert :=
  mkCtx L1807Cert L1807Hlo L1807Hhi L1807Hwlo L1807Hwhi

/-- **The packed terminal accepts `L1807`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1807Term : pCheckTerm L1807W L1807Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1807TermPos : ∀ x ∈ L1807Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1807Ctx) L1807W_le L1807W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1807Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1807Shape pshapes_len)
    L1807Shape hpos hfoldPS L1807Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1807Bank {x : Fin 6 → ℝ} (hx : x ∈ L1807Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1807TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
