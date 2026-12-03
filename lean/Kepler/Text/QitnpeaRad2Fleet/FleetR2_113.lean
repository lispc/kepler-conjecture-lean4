/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_113 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1808 -/

def L1808Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1808Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1808Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1808Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1808Cert : NLICert6 := mkRad2Cert L1808Lo L1808Hi L1808Cq L1808Wq

def L1808W : Fin 6 → PInt := rad2W L1808Cert

theorem L1808W_le : ∀ i, (L1808Cert.wq i).toQ ≤ (L1808W i).toQ := rad2W_le _

theorem L1808W_nonneg : ∀ i, 0 ≤ (L1808Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1808Wq i).toQ := by fin_cases i <;> norm_num [L1808Wq, QR.toQ]
  exact h

theorem L1808Shape : L1808Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1808Hlo : ∀ i, ((L1808Lo i).toQ : ℝ) ≤ ((L1808Cq i).toQ : ℝ) := by
  intro i
  have h : (L1808Lo i).toQ ≤ (L1808Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1808Hhi : ∀ i, ((L1808Cq i).toQ : ℝ) ≤ ((L1808Hi i).toQ : ℝ) := by
  intro i
  have h : (L1808Cq i).toQ ≤ (L1808Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1808Hwlo : ∀ i, ((L1808Cq i).toQ : ℝ) - ((L1808Lo i).toQ : ℝ) ≤ ((L1808Wq i).toQ : ℝ) := by
  intro i
  have h : (L1808Cq i).toQ - (L1808Lo i).toQ ≤ (L1808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1808Hwhi : ∀ i, ((L1808Hi i).toQ : ℝ) - ((L1808Cq i).toQ : ℝ) ≤ ((L1808Wq i).toQ : ℝ) := by
  intro i
  have h : (L1808Hi i).toQ - (L1808Cq i).toQ ≤ (L1808Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1808Ctx : NLCtx L1808Cert :=
  mkCtx L1808Cert L1808Hlo L1808Hhi L1808Hwlo L1808Hwhi

/-- **The packed terminal accepts `L1808`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1808Term : pCheckTerm L1808W L1808Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1808TermPos : ∀ x ∈ L1808Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1808Ctx) L1808W_le L1808W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1808Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1808Shape pshapes_len)
    L1808Shape hpos hfoldPS L1808Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1808Bank {x : Fin 6 → ℝ} (hx : x ∈ L1808Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1808TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1809 -/

def L1809Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1809Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1809Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1809Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1809Cert : NLICert6 := mkRad2Cert L1809Lo L1809Hi L1809Cq L1809Wq

def L1809W : Fin 6 → PInt := rad2W L1809Cert

theorem L1809W_le : ∀ i, (L1809Cert.wq i).toQ ≤ (L1809W i).toQ := rad2W_le _

theorem L1809W_nonneg : ∀ i, 0 ≤ (L1809Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1809Wq i).toQ := by fin_cases i <;> norm_num [L1809Wq, QR.toQ]
  exact h

theorem L1809Shape : L1809Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1809Hlo : ∀ i, ((L1809Lo i).toQ : ℝ) ≤ ((L1809Cq i).toQ : ℝ) := by
  intro i
  have h : (L1809Lo i).toQ ≤ (L1809Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1809Hhi : ∀ i, ((L1809Cq i).toQ : ℝ) ≤ ((L1809Hi i).toQ : ℝ) := by
  intro i
  have h : (L1809Cq i).toQ ≤ (L1809Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1809Hwlo : ∀ i, ((L1809Cq i).toQ : ℝ) - ((L1809Lo i).toQ : ℝ) ≤ ((L1809Wq i).toQ : ℝ) := by
  intro i
  have h : (L1809Cq i).toQ - (L1809Lo i).toQ ≤ (L1809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1809Hwhi : ∀ i, ((L1809Hi i).toQ : ℝ) - ((L1809Cq i).toQ : ℝ) ≤ ((L1809Wq i).toQ : ℝ) := by
  intro i
  have h : (L1809Hi i).toQ - (L1809Cq i).toQ ≤ (L1809Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1809Ctx : NLCtx L1809Cert :=
  mkCtx L1809Cert L1809Hlo L1809Hhi L1809Hwlo L1809Hwhi

/-- **The packed terminal accepts `L1809`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1809Term : pCheckTerm L1809W L1809Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1809TermPos : ∀ x ∈ L1809Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1809Ctx) L1809W_le L1809W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1809Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1809Shape pshapes_len)
    L1809Shape hpos hfoldPS L1809Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1809Bank {x : Fin 6 → ℝ} (hx : x ∈ L1809Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1809TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1810 -/

def L1810Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1810Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1810Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1810Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1810Cert : NLICert6 := mkRad2Cert L1810Lo L1810Hi L1810Cq L1810Wq

def L1810W : Fin 6 → PInt := rad2W L1810Cert

theorem L1810W_le : ∀ i, (L1810Cert.wq i).toQ ≤ (L1810W i).toQ := rad2W_le _

theorem L1810W_nonneg : ∀ i, 0 ≤ (L1810Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1810Wq i).toQ := by fin_cases i <;> norm_num [L1810Wq, QR.toQ]
  exact h

theorem L1810Shape : L1810Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1810Hlo : ∀ i, ((L1810Lo i).toQ : ℝ) ≤ ((L1810Cq i).toQ : ℝ) := by
  intro i
  have h : (L1810Lo i).toQ ≤ (L1810Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1810Hhi : ∀ i, ((L1810Cq i).toQ : ℝ) ≤ ((L1810Hi i).toQ : ℝ) := by
  intro i
  have h : (L1810Cq i).toQ ≤ (L1810Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1810Hwlo : ∀ i, ((L1810Cq i).toQ : ℝ) - ((L1810Lo i).toQ : ℝ) ≤ ((L1810Wq i).toQ : ℝ) := by
  intro i
  have h : (L1810Cq i).toQ - (L1810Lo i).toQ ≤ (L1810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1810Hwhi : ∀ i, ((L1810Hi i).toQ : ℝ) - ((L1810Cq i).toQ : ℝ) ≤ ((L1810Wq i).toQ : ℝ) := by
  intro i
  have h : (L1810Hi i).toQ - (L1810Cq i).toQ ≤ (L1810Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1810Ctx : NLCtx L1810Cert :=
  mkCtx L1810Cert L1810Hlo L1810Hhi L1810Hwlo L1810Hwhi

/-- **The packed terminal accepts `L1810`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1810Term : pCheckTerm L1810W L1810Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1810TermPos : ∀ x ∈ L1810Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1810Ctx) L1810W_le L1810W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1810Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1810Shape pshapes_len)
    L1810Shape hpos hfoldPS L1810Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1810Bank {x : Fin 6 → ℝ} (hx : x ∈ L1810Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1810TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1811 -/

def L1811Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1811Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1811Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1811Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1811Cert : NLICert6 := mkRad2Cert L1811Lo L1811Hi L1811Cq L1811Wq

def L1811W : Fin 6 → PInt := rad2W L1811Cert

theorem L1811W_le : ∀ i, (L1811Cert.wq i).toQ ≤ (L1811W i).toQ := rad2W_le _

theorem L1811W_nonneg : ∀ i, 0 ≤ (L1811Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1811Wq i).toQ := by fin_cases i <;> norm_num [L1811Wq, QR.toQ]
  exact h

theorem L1811Shape : L1811Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1811Hlo : ∀ i, ((L1811Lo i).toQ : ℝ) ≤ ((L1811Cq i).toQ : ℝ) := by
  intro i
  have h : (L1811Lo i).toQ ≤ (L1811Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1811Hhi : ∀ i, ((L1811Cq i).toQ : ℝ) ≤ ((L1811Hi i).toQ : ℝ) := by
  intro i
  have h : (L1811Cq i).toQ ≤ (L1811Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1811Hwlo : ∀ i, ((L1811Cq i).toQ : ℝ) - ((L1811Lo i).toQ : ℝ) ≤ ((L1811Wq i).toQ : ℝ) := by
  intro i
  have h : (L1811Cq i).toQ - (L1811Lo i).toQ ≤ (L1811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1811Hwhi : ∀ i, ((L1811Hi i).toQ : ℝ) - ((L1811Cq i).toQ : ℝ) ≤ ((L1811Wq i).toQ : ℝ) := by
  intro i
  have h : (L1811Hi i).toQ - (L1811Cq i).toQ ≤ (L1811Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1811Ctx : NLCtx L1811Cert :=
  mkCtx L1811Cert L1811Hlo L1811Hhi L1811Hwlo L1811Hwhi

/-- **The packed terminal accepts `L1811`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1811Term : pCheckTerm L1811W L1811Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1811TermPos : ∀ x ∈ L1811Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1811Ctx) L1811W_le L1811W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1811Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1811Shape pshapes_len)
    L1811Shape hpos hfoldPS L1811Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1811Bank {x : Fin 6 → ℝ} (hx : x ∈ L1811Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1811TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1812 -/

def L1812Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1812Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1812Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1812Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1812Cert : NLICert6 := mkRad2Cert L1812Lo L1812Hi L1812Cq L1812Wq

def L1812W : Fin 6 → PInt := rad2W L1812Cert

theorem L1812W_le : ∀ i, (L1812Cert.wq i).toQ ≤ (L1812W i).toQ := rad2W_le _

theorem L1812W_nonneg : ∀ i, 0 ≤ (L1812Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1812Wq i).toQ := by fin_cases i <;> norm_num [L1812Wq, QR.toQ]
  exact h

theorem L1812Shape : L1812Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1812Hlo : ∀ i, ((L1812Lo i).toQ : ℝ) ≤ ((L1812Cq i).toQ : ℝ) := by
  intro i
  have h : (L1812Lo i).toQ ≤ (L1812Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1812Hhi : ∀ i, ((L1812Cq i).toQ : ℝ) ≤ ((L1812Hi i).toQ : ℝ) := by
  intro i
  have h : (L1812Cq i).toQ ≤ (L1812Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1812Hwlo : ∀ i, ((L1812Cq i).toQ : ℝ) - ((L1812Lo i).toQ : ℝ) ≤ ((L1812Wq i).toQ : ℝ) := by
  intro i
  have h : (L1812Cq i).toQ - (L1812Lo i).toQ ≤ (L1812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1812Hwhi : ∀ i, ((L1812Hi i).toQ : ℝ) - ((L1812Cq i).toQ : ℝ) ≤ ((L1812Wq i).toQ : ℝ) := by
  intro i
  have h : (L1812Hi i).toQ - (L1812Cq i).toQ ≤ (L1812Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1812Ctx : NLCtx L1812Cert :=
  mkCtx L1812Cert L1812Hlo L1812Hhi L1812Hwlo L1812Hwhi

/-- **The packed terminal accepts `L1812`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1812Term : pCheckTerm L1812W L1812Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1812TermPos : ∀ x ∈ L1812Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1812Ctx) L1812W_le L1812W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1812Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1812Shape pshapes_len)
    L1812Shape hpos hfoldPS L1812Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1812Bank {x : Fin 6 → ℝ} (hx : x ∈ L1812Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1812TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1813 -/

def L1813Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1813Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1813Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1813Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1813Cert : NLICert6 := mkRad2Cert L1813Lo L1813Hi L1813Cq L1813Wq

def L1813W : Fin 6 → PInt := rad2W L1813Cert

theorem L1813W_le : ∀ i, (L1813Cert.wq i).toQ ≤ (L1813W i).toQ := rad2W_le _

theorem L1813W_nonneg : ∀ i, 0 ≤ (L1813Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1813Wq i).toQ := by fin_cases i <;> norm_num [L1813Wq, QR.toQ]
  exact h

theorem L1813Shape : L1813Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1813Hlo : ∀ i, ((L1813Lo i).toQ : ℝ) ≤ ((L1813Cq i).toQ : ℝ) := by
  intro i
  have h : (L1813Lo i).toQ ≤ (L1813Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1813Hhi : ∀ i, ((L1813Cq i).toQ : ℝ) ≤ ((L1813Hi i).toQ : ℝ) := by
  intro i
  have h : (L1813Cq i).toQ ≤ (L1813Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1813Hwlo : ∀ i, ((L1813Cq i).toQ : ℝ) - ((L1813Lo i).toQ : ℝ) ≤ ((L1813Wq i).toQ : ℝ) := by
  intro i
  have h : (L1813Cq i).toQ - (L1813Lo i).toQ ≤ (L1813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1813Hwhi : ∀ i, ((L1813Hi i).toQ : ℝ) - ((L1813Cq i).toQ : ℝ) ≤ ((L1813Wq i).toQ : ℝ) := by
  intro i
  have h : (L1813Hi i).toQ - (L1813Cq i).toQ ≤ (L1813Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1813Ctx : NLCtx L1813Cert :=
  mkCtx L1813Cert L1813Hlo L1813Hhi L1813Hwlo L1813Hwhi

/-- **The packed terminal accepts `L1813`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1813Term : pCheckTerm L1813W L1813Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1813TermPos : ∀ x ∈ L1813Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1813Ctx) L1813W_le L1813W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1813Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1813Shape pshapes_len)
    L1813Shape hpos hfoldPS L1813Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1813Bank {x : Fin 6 → ℝ} (hx : x ∈ L1813Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1813TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1814 -/

def L1814Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1814Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1814Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1814Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1814Cert : NLICert6 := mkRad2Cert L1814Lo L1814Hi L1814Cq L1814Wq

def L1814W : Fin 6 → PInt := rad2W L1814Cert

theorem L1814W_le : ∀ i, (L1814Cert.wq i).toQ ≤ (L1814W i).toQ := rad2W_le _

theorem L1814W_nonneg : ∀ i, 0 ≤ (L1814Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1814Wq i).toQ := by fin_cases i <;> norm_num [L1814Wq, QR.toQ]
  exact h

theorem L1814Shape : L1814Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1814Hlo : ∀ i, ((L1814Lo i).toQ : ℝ) ≤ ((L1814Cq i).toQ : ℝ) := by
  intro i
  have h : (L1814Lo i).toQ ≤ (L1814Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1814Hhi : ∀ i, ((L1814Cq i).toQ : ℝ) ≤ ((L1814Hi i).toQ : ℝ) := by
  intro i
  have h : (L1814Cq i).toQ ≤ (L1814Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1814Hwlo : ∀ i, ((L1814Cq i).toQ : ℝ) - ((L1814Lo i).toQ : ℝ) ≤ ((L1814Wq i).toQ : ℝ) := by
  intro i
  have h : (L1814Cq i).toQ - (L1814Lo i).toQ ≤ (L1814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1814Hwhi : ∀ i, ((L1814Hi i).toQ : ℝ) - ((L1814Cq i).toQ : ℝ) ≤ ((L1814Wq i).toQ : ℝ) := by
  intro i
  have h : (L1814Hi i).toQ - (L1814Cq i).toQ ≤ (L1814Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1814Ctx : NLCtx L1814Cert :=
  mkCtx L1814Cert L1814Hlo L1814Hhi L1814Hwlo L1814Hwhi

/-- **The packed terminal accepts `L1814`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1814Term : pCheckTerm L1814W L1814Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1814TermPos : ∀ x ∈ L1814Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1814Ctx) L1814W_le L1814W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1814Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1814Shape pshapes_len)
    L1814Shape hpos hfoldPS L1814Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1814Bank {x : Fin 6 → ℝ} (hx : x ∈ L1814Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1814TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1815 -/

def L1815Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1815Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1815Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1815Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1815Cert : NLICert6 := mkRad2Cert L1815Lo L1815Hi L1815Cq L1815Wq

def L1815W : Fin 6 → PInt := rad2W L1815Cert

theorem L1815W_le : ∀ i, (L1815Cert.wq i).toQ ≤ (L1815W i).toQ := rad2W_le _

theorem L1815W_nonneg : ∀ i, 0 ≤ (L1815Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1815Wq i).toQ := by fin_cases i <;> norm_num [L1815Wq, QR.toQ]
  exact h

theorem L1815Shape : L1815Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1815Hlo : ∀ i, ((L1815Lo i).toQ : ℝ) ≤ ((L1815Cq i).toQ : ℝ) := by
  intro i
  have h : (L1815Lo i).toQ ≤ (L1815Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1815Hhi : ∀ i, ((L1815Cq i).toQ : ℝ) ≤ ((L1815Hi i).toQ : ℝ) := by
  intro i
  have h : (L1815Cq i).toQ ≤ (L1815Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1815Hwlo : ∀ i, ((L1815Cq i).toQ : ℝ) - ((L1815Lo i).toQ : ℝ) ≤ ((L1815Wq i).toQ : ℝ) := by
  intro i
  have h : (L1815Cq i).toQ - (L1815Lo i).toQ ≤ (L1815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1815Hwhi : ∀ i, ((L1815Hi i).toQ : ℝ) - ((L1815Cq i).toQ : ℝ) ≤ ((L1815Wq i).toQ : ℝ) := by
  intro i
  have h : (L1815Hi i).toQ - (L1815Cq i).toQ ≤ (L1815Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1815Ctx : NLCtx L1815Cert :=
  mkCtx L1815Cert L1815Hlo L1815Hhi L1815Hwlo L1815Hwhi

/-- **The packed terminal accepts `L1815`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1815Term : pCheckTerm L1815W L1815Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1815TermPos : ∀ x ∈ L1815Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1815Ctx) L1815W_le L1815W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1815Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1815Shape pshapes_len)
    L1815Shape hpos hfoldPS L1815Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1815Bank {x : Fin 6 → ℝ} (hx : x ∈ L1815Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1815TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1816 -/

def L1816Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1816Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1816Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1816Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1816Cert : NLICert6 := mkRad2Cert L1816Lo L1816Hi L1816Cq L1816Wq

def L1816W : Fin 6 → PInt := rad2W L1816Cert

theorem L1816W_le : ∀ i, (L1816Cert.wq i).toQ ≤ (L1816W i).toQ := rad2W_le _

theorem L1816W_nonneg : ∀ i, 0 ≤ (L1816Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1816Wq i).toQ := by fin_cases i <;> norm_num [L1816Wq, QR.toQ]
  exact h

theorem L1816Shape : L1816Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1816Hlo : ∀ i, ((L1816Lo i).toQ : ℝ) ≤ ((L1816Cq i).toQ : ℝ) := by
  intro i
  have h : (L1816Lo i).toQ ≤ (L1816Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1816Hhi : ∀ i, ((L1816Cq i).toQ : ℝ) ≤ ((L1816Hi i).toQ : ℝ) := by
  intro i
  have h : (L1816Cq i).toQ ≤ (L1816Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1816Hwlo : ∀ i, ((L1816Cq i).toQ : ℝ) - ((L1816Lo i).toQ : ℝ) ≤ ((L1816Wq i).toQ : ℝ) := by
  intro i
  have h : (L1816Cq i).toQ - (L1816Lo i).toQ ≤ (L1816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1816Hwhi : ∀ i, ((L1816Hi i).toQ : ℝ) - ((L1816Cq i).toQ : ℝ) ≤ ((L1816Wq i).toQ : ℝ) := by
  intro i
  have h : (L1816Hi i).toQ - (L1816Cq i).toQ ≤ (L1816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1816Ctx : NLCtx L1816Cert :=
  mkCtx L1816Cert L1816Hlo L1816Hhi L1816Hwlo L1816Hwhi

/-- **The packed terminal accepts `L1816`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1816Term : pCheckTerm L1816W L1816Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1816TermPos : ∀ x ∈ L1816Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1816Ctx) L1816W_le L1816W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1816Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1816Shape pshapes_len)
    L1816Shape hpos hfoldPS L1816Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1816Bank {x : Fin 6 → ℝ} (hx : x ∈ L1816Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1816TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1817 -/

def L1817Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1817Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1817Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1817Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1817Cert : NLICert6 := mkRad2Cert L1817Lo L1817Hi L1817Cq L1817Wq

def L1817W : Fin 6 → PInt := rad2W L1817Cert

theorem L1817W_le : ∀ i, (L1817Cert.wq i).toQ ≤ (L1817W i).toQ := rad2W_le _

theorem L1817W_nonneg : ∀ i, 0 ≤ (L1817Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1817Wq i).toQ := by fin_cases i <;> norm_num [L1817Wq, QR.toQ]
  exact h

theorem L1817Shape : L1817Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1817Hlo : ∀ i, ((L1817Lo i).toQ : ℝ) ≤ ((L1817Cq i).toQ : ℝ) := by
  intro i
  have h : (L1817Lo i).toQ ≤ (L1817Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1817Hhi : ∀ i, ((L1817Cq i).toQ : ℝ) ≤ ((L1817Hi i).toQ : ℝ) := by
  intro i
  have h : (L1817Cq i).toQ ≤ (L1817Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1817Hwlo : ∀ i, ((L1817Cq i).toQ : ℝ) - ((L1817Lo i).toQ : ℝ) ≤ ((L1817Wq i).toQ : ℝ) := by
  intro i
  have h : (L1817Cq i).toQ - (L1817Lo i).toQ ≤ (L1817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1817Hwhi : ∀ i, ((L1817Hi i).toQ : ℝ) - ((L1817Cq i).toQ : ℝ) ≤ ((L1817Wq i).toQ : ℝ) := by
  intro i
  have h : (L1817Hi i).toQ - (L1817Cq i).toQ ≤ (L1817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1817Ctx : NLCtx L1817Cert :=
  mkCtx L1817Cert L1817Hlo L1817Hhi L1817Hwlo L1817Hwhi

/-- **The packed terminal accepts `L1817`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1817Term : pCheckTerm L1817W L1817Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1817TermPos : ∀ x ∈ L1817Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1817Ctx) L1817W_le L1817W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1817Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1817Shape pshapes_len)
    L1817Shape hpos hfoldPS L1817Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1817Bank {x : Fin 6 → ℝ} (hx : x ∈ L1817Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1817TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1818 -/

def L1818Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1818Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1818Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1818Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1818Cert : NLICert6 := mkRad2Cert L1818Lo L1818Hi L1818Cq L1818Wq

def L1818W : Fin 6 → PInt := rad2W L1818Cert

theorem L1818W_le : ∀ i, (L1818Cert.wq i).toQ ≤ (L1818W i).toQ := rad2W_le _

theorem L1818W_nonneg : ∀ i, 0 ≤ (L1818Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1818Wq i).toQ := by fin_cases i <;> norm_num [L1818Wq, QR.toQ]
  exact h

theorem L1818Shape : L1818Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1818Hlo : ∀ i, ((L1818Lo i).toQ : ℝ) ≤ ((L1818Cq i).toQ : ℝ) := by
  intro i
  have h : (L1818Lo i).toQ ≤ (L1818Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1818Hhi : ∀ i, ((L1818Cq i).toQ : ℝ) ≤ ((L1818Hi i).toQ : ℝ) := by
  intro i
  have h : (L1818Cq i).toQ ≤ (L1818Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1818Hwlo : ∀ i, ((L1818Cq i).toQ : ℝ) - ((L1818Lo i).toQ : ℝ) ≤ ((L1818Wq i).toQ : ℝ) := by
  intro i
  have h : (L1818Cq i).toQ - (L1818Lo i).toQ ≤ (L1818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1818Hwhi : ∀ i, ((L1818Hi i).toQ : ℝ) - ((L1818Cq i).toQ : ℝ) ≤ ((L1818Wq i).toQ : ℝ) := by
  intro i
  have h : (L1818Hi i).toQ - (L1818Cq i).toQ ≤ (L1818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1818Ctx : NLCtx L1818Cert :=
  mkCtx L1818Cert L1818Hlo L1818Hhi L1818Hwlo L1818Hwhi

/-- **The packed terminal accepts `L1818`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1818Term : pCheckTerm L1818W L1818Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1818TermPos : ∀ x ∈ L1818Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1818Ctx) L1818W_le L1818W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1818Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1818Shape pshapes_len)
    L1818Shape hpos hfoldPS L1818Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1818Bank {x : Fin 6 → ℝ} (hx : x ∈ L1818Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1818TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1819 -/

def L1819Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1819Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1819Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1819Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1819Cert : NLICert6 := mkRad2Cert L1819Lo L1819Hi L1819Cq L1819Wq

def L1819W : Fin 6 → PInt := rad2W L1819Cert

theorem L1819W_le : ∀ i, (L1819Cert.wq i).toQ ≤ (L1819W i).toQ := rad2W_le _

theorem L1819W_nonneg : ∀ i, 0 ≤ (L1819Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1819Wq i).toQ := by fin_cases i <;> norm_num [L1819Wq, QR.toQ]
  exact h

theorem L1819Shape : L1819Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1819Hlo : ∀ i, ((L1819Lo i).toQ : ℝ) ≤ ((L1819Cq i).toQ : ℝ) := by
  intro i
  have h : (L1819Lo i).toQ ≤ (L1819Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1819Hhi : ∀ i, ((L1819Cq i).toQ : ℝ) ≤ ((L1819Hi i).toQ : ℝ) := by
  intro i
  have h : (L1819Cq i).toQ ≤ (L1819Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1819Hwlo : ∀ i, ((L1819Cq i).toQ : ℝ) - ((L1819Lo i).toQ : ℝ) ≤ ((L1819Wq i).toQ : ℝ) := by
  intro i
  have h : (L1819Cq i).toQ - (L1819Lo i).toQ ≤ (L1819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1819Hwhi : ∀ i, ((L1819Hi i).toQ : ℝ) - ((L1819Cq i).toQ : ℝ) ≤ ((L1819Wq i).toQ : ℝ) := by
  intro i
  have h : (L1819Hi i).toQ - (L1819Cq i).toQ ≤ (L1819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1819Ctx : NLCtx L1819Cert :=
  mkCtx L1819Cert L1819Hlo L1819Hhi L1819Hwlo L1819Hwhi

/-- **The packed terminal accepts `L1819`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1819Term : pCheckTerm L1819W L1819Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1819TermPos : ∀ x ∈ L1819Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1819Ctx) L1819W_le L1819W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1819Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1819Shape pshapes_len)
    L1819Shape hpos hfoldPS L1819Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1819Bank {x : Fin 6 → ℝ} (hx : x ∈ L1819Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1819TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1820 -/

def L1820Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1820Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1820Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1820Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1820Cert : NLICert6 := mkRad2Cert L1820Lo L1820Hi L1820Cq L1820Wq

def L1820W : Fin 6 → PInt := rad2W L1820Cert

theorem L1820W_le : ∀ i, (L1820Cert.wq i).toQ ≤ (L1820W i).toQ := rad2W_le _

theorem L1820W_nonneg : ∀ i, 0 ≤ (L1820Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1820Wq i).toQ := by fin_cases i <;> norm_num [L1820Wq, QR.toQ]
  exact h

theorem L1820Shape : L1820Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1820Hlo : ∀ i, ((L1820Lo i).toQ : ℝ) ≤ ((L1820Cq i).toQ : ℝ) := by
  intro i
  have h : (L1820Lo i).toQ ≤ (L1820Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1820Hhi : ∀ i, ((L1820Cq i).toQ : ℝ) ≤ ((L1820Hi i).toQ : ℝ) := by
  intro i
  have h : (L1820Cq i).toQ ≤ (L1820Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1820Hwlo : ∀ i, ((L1820Cq i).toQ : ℝ) - ((L1820Lo i).toQ : ℝ) ≤ ((L1820Wq i).toQ : ℝ) := by
  intro i
  have h : (L1820Cq i).toQ - (L1820Lo i).toQ ≤ (L1820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1820Hwhi : ∀ i, ((L1820Hi i).toQ : ℝ) - ((L1820Cq i).toQ : ℝ) ≤ ((L1820Wq i).toQ : ℝ) := by
  intro i
  have h : (L1820Hi i).toQ - (L1820Cq i).toQ ≤ (L1820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1820Ctx : NLCtx L1820Cert :=
  mkCtx L1820Cert L1820Hlo L1820Hhi L1820Hwlo L1820Hwhi

/-- **The packed terminal accepts `L1820`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1820Term : pCheckTerm L1820W L1820Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1820TermPos : ∀ x ∈ L1820Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1820Ctx) L1820W_le L1820W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1820Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1820Shape pshapes_len)
    L1820Shape hpos hfoldPS L1820Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1820Bank {x : Fin 6 → ℝ} (hx : x ∈ L1820Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1820TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1821 -/

def L1821Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1821Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1821Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1821Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1821Cert : NLICert6 := mkRad2Cert L1821Lo L1821Hi L1821Cq L1821Wq

def L1821W : Fin 6 → PInt := rad2W L1821Cert

theorem L1821W_le : ∀ i, (L1821Cert.wq i).toQ ≤ (L1821W i).toQ := rad2W_le _

theorem L1821W_nonneg : ∀ i, 0 ≤ (L1821Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1821Wq i).toQ := by fin_cases i <;> norm_num [L1821Wq, QR.toQ]
  exact h

theorem L1821Shape : L1821Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1821Hlo : ∀ i, ((L1821Lo i).toQ : ℝ) ≤ ((L1821Cq i).toQ : ℝ) := by
  intro i
  have h : (L1821Lo i).toQ ≤ (L1821Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1821Hhi : ∀ i, ((L1821Cq i).toQ : ℝ) ≤ ((L1821Hi i).toQ : ℝ) := by
  intro i
  have h : (L1821Cq i).toQ ≤ (L1821Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1821Hwlo : ∀ i, ((L1821Cq i).toQ : ℝ) - ((L1821Lo i).toQ : ℝ) ≤ ((L1821Wq i).toQ : ℝ) := by
  intro i
  have h : (L1821Cq i).toQ - (L1821Lo i).toQ ≤ (L1821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1821Hwhi : ∀ i, ((L1821Hi i).toQ : ℝ) - ((L1821Cq i).toQ : ℝ) ≤ ((L1821Wq i).toQ : ℝ) := by
  intro i
  have h : (L1821Hi i).toQ - (L1821Cq i).toQ ≤ (L1821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1821Ctx : NLCtx L1821Cert :=
  mkCtx L1821Cert L1821Hlo L1821Hhi L1821Hwlo L1821Hwhi

/-- **The packed terminal accepts `L1821`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1821Term : pCheckTerm L1821W L1821Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1821TermPos : ∀ x ∈ L1821Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1821Ctx) L1821W_le L1821W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1821Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1821Shape pshapes_len)
    L1821Shape hpos hfoldPS L1821Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1821Bank {x : Fin 6 → ℝ} (hx : x ∈ L1821Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1821TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1822 -/

def L1822Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1822Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1822Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1822Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1822Cert : NLICert6 := mkRad2Cert L1822Lo L1822Hi L1822Cq L1822Wq

def L1822W : Fin 6 → PInt := rad2W L1822Cert

theorem L1822W_le : ∀ i, (L1822Cert.wq i).toQ ≤ (L1822W i).toQ := rad2W_le _

theorem L1822W_nonneg : ∀ i, 0 ≤ (L1822Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1822Wq i).toQ := by fin_cases i <;> norm_num [L1822Wq, QR.toQ]
  exact h

theorem L1822Shape : L1822Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1822Hlo : ∀ i, ((L1822Lo i).toQ : ℝ) ≤ ((L1822Cq i).toQ : ℝ) := by
  intro i
  have h : (L1822Lo i).toQ ≤ (L1822Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1822Hhi : ∀ i, ((L1822Cq i).toQ : ℝ) ≤ ((L1822Hi i).toQ : ℝ) := by
  intro i
  have h : (L1822Cq i).toQ ≤ (L1822Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1822Hwlo : ∀ i, ((L1822Cq i).toQ : ℝ) - ((L1822Lo i).toQ : ℝ) ≤ ((L1822Wq i).toQ : ℝ) := by
  intro i
  have h : (L1822Cq i).toQ - (L1822Lo i).toQ ≤ (L1822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1822Hwhi : ∀ i, ((L1822Hi i).toQ : ℝ) - ((L1822Cq i).toQ : ℝ) ≤ ((L1822Wq i).toQ : ℝ) := by
  intro i
  have h : (L1822Hi i).toQ - (L1822Cq i).toQ ≤ (L1822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1822Ctx : NLCtx L1822Cert :=
  mkCtx L1822Cert L1822Hlo L1822Hhi L1822Hwlo L1822Hwhi

/-- **The packed terminal accepts `L1822`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1822Term : pCheckTerm L1822W L1822Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1822TermPos : ∀ x ∈ L1822Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1822Ctx) L1822W_le L1822W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1822Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1822Shape pshapes_len)
    L1822Shape hpos hfoldPS L1822Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1822Bank {x : Fin 6 → ℝ} (hx : x ∈ L1822Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1822TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1823 -/

def L1823Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1823Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1823Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1823Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1823Cert : NLICert6 := mkRad2Cert L1823Lo L1823Hi L1823Cq L1823Wq

def L1823W : Fin 6 → PInt := rad2W L1823Cert

theorem L1823W_le : ∀ i, (L1823Cert.wq i).toQ ≤ (L1823W i).toQ := rad2W_le _

theorem L1823W_nonneg : ∀ i, 0 ≤ (L1823Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1823Wq i).toQ := by fin_cases i <;> norm_num [L1823Wq, QR.toQ]
  exact h

theorem L1823Shape : L1823Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1823Hlo : ∀ i, ((L1823Lo i).toQ : ℝ) ≤ ((L1823Cq i).toQ : ℝ) := by
  intro i
  have h : (L1823Lo i).toQ ≤ (L1823Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1823Hhi : ∀ i, ((L1823Cq i).toQ : ℝ) ≤ ((L1823Hi i).toQ : ℝ) := by
  intro i
  have h : (L1823Cq i).toQ ≤ (L1823Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1823Hwlo : ∀ i, ((L1823Cq i).toQ : ℝ) - ((L1823Lo i).toQ : ℝ) ≤ ((L1823Wq i).toQ : ℝ) := by
  intro i
  have h : (L1823Cq i).toQ - (L1823Lo i).toQ ≤ (L1823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1823Hwhi : ∀ i, ((L1823Hi i).toQ : ℝ) - ((L1823Cq i).toQ : ℝ) ≤ ((L1823Wq i).toQ : ℝ) := by
  intro i
  have h : (L1823Hi i).toQ - (L1823Cq i).toQ ≤ (L1823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1823Ctx : NLCtx L1823Cert :=
  mkCtx L1823Cert L1823Hlo L1823Hhi L1823Hwlo L1823Hwhi

/-- **The packed terminal accepts `L1823`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1823Term : pCheckTerm L1823W L1823Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1823TermPos : ∀ x ∈ L1823Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1823Ctx) L1823W_le L1823W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1823Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1823Shape pshapes_len)
    L1823Shape hpos hfoldPS L1823Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1823Bank {x : Fin 6 → ℝ} (hx : x ∈ L1823Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1823TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
