/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_078 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1248 -/

def L1248Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1248Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1248Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1248Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1248Cert : NLICert6 := mkRad2Cert L1248Lo L1248Hi L1248Cq L1248Wq

def L1248W : Fin 6 → PInt := rad2W L1248Cert

theorem L1248W_le : ∀ i, (L1248Cert.wq i).toQ ≤ (L1248W i).toQ := rad2W_le _

theorem L1248W_nonneg : ∀ i, 0 ≤ (L1248Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1248Wq i).toQ := by fin_cases i <;> norm_num [L1248Wq, QR.toQ]
  exact h

theorem L1248Shape : L1248Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1248Hlo : ∀ i, ((L1248Lo i).toQ : ℝ) ≤ ((L1248Cq i).toQ : ℝ) := by
  intro i
  have h : (L1248Lo i).toQ ≤ (L1248Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1248Hhi : ∀ i, ((L1248Cq i).toQ : ℝ) ≤ ((L1248Hi i).toQ : ℝ) := by
  intro i
  have h : (L1248Cq i).toQ ≤ (L1248Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1248Hwlo : ∀ i, ((L1248Cq i).toQ : ℝ) - ((L1248Lo i).toQ : ℝ) ≤ ((L1248Wq i).toQ : ℝ) := by
  intro i
  have h : (L1248Cq i).toQ - (L1248Lo i).toQ ≤ (L1248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1248Hwhi : ∀ i, ((L1248Hi i).toQ : ℝ) - ((L1248Cq i).toQ : ℝ) ≤ ((L1248Wq i).toQ : ℝ) := by
  intro i
  have h : (L1248Hi i).toQ - (L1248Cq i).toQ ≤ (L1248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1248Ctx : NLCtx L1248Cert :=
  mkCtx L1248Cert L1248Hlo L1248Hhi L1248Hwlo L1248Hwhi

/-- **The packed terminal accepts `L1248`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1248Term : pCheckTerm L1248W L1248Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1248TermPos : ∀ x ∈ L1248Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1248Ctx) L1248W_le L1248W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1248Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1248Shape pshapes_len)
    L1248Shape hpos hfoldPS L1248Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1248Bank {x : Fin 6 → ℝ} (hx : x ∈ L1248Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1248TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1249 -/

def L1249Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1249Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1249Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1249Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1249Cert : NLICert6 := mkRad2Cert L1249Lo L1249Hi L1249Cq L1249Wq

def L1249W : Fin 6 → PInt := rad2W L1249Cert

theorem L1249W_le : ∀ i, (L1249Cert.wq i).toQ ≤ (L1249W i).toQ := rad2W_le _

theorem L1249W_nonneg : ∀ i, 0 ≤ (L1249Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1249Wq i).toQ := by fin_cases i <;> norm_num [L1249Wq, QR.toQ]
  exact h

theorem L1249Shape : L1249Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1249Hlo : ∀ i, ((L1249Lo i).toQ : ℝ) ≤ ((L1249Cq i).toQ : ℝ) := by
  intro i
  have h : (L1249Lo i).toQ ≤ (L1249Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1249Hhi : ∀ i, ((L1249Cq i).toQ : ℝ) ≤ ((L1249Hi i).toQ : ℝ) := by
  intro i
  have h : (L1249Cq i).toQ ≤ (L1249Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1249Hwlo : ∀ i, ((L1249Cq i).toQ : ℝ) - ((L1249Lo i).toQ : ℝ) ≤ ((L1249Wq i).toQ : ℝ) := by
  intro i
  have h : (L1249Cq i).toQ - (L1249Lo i).toQ ≤ (L1249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1249Hwhi : ∀ i, ((L1249Hi i).toQ : ℝ) - ((L1249Cq i).toQ : ℝ) ≤ ((L1249Wq i).toQ : ℝ) := by
  intro i
  have h : (L1249Hi i).toQ - (L1249Cq i).toQ ≤ (L1249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1249Ctx : NLCtx L1249Cert :=
  mkCtx L1249Cert L1249Hlo L1249Hhi L1249Hwlo L1249Hwhi

/-- **The packed terminal accepts `L1249`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1249Term : pCheckTerm L1249W L1249Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1249TermPos : ∀ x ∈ L1249Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1249Ctx) L1249W_le L1249W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1249Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1249Shape pshapes_len)
    L1249Shape hpos hfoldPS L1249Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1249Bank {x : Fin 6 → ℝ} (hx : x ∈ L1249Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1249TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1250 -/

def L1250Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1250Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1250Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1250Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1250Cert : NLICert6 := mkRad2Cert L1250Lo L1250Hi L1250Cq L1250Wq

def L1250W : Fin 6 → PInt := rad2W L1250Cert

theorem L1250W_le : ∀ i, (L1250Cert.wq i).toQ ≤ (L1250W i).toQ := rad2W_le _

theorem L1250W_nonneg : ∀ i, 0 ≤ (L1250Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1250Wq i).toQ := by fin_cases i <;> norm_num [L1250Wq, QR.toQ]
  exact h

theorem L1250Shape : L1250Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1250Hlo : ∀ i, ((L1250Lo i).toQ : ℝ) ≤ ((L1250Cq i).toQ : ℝ) := by
  intro i
  have h : (L1250Lo i).toQ ≤ (L1250Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1250Hhi : ∀ i, ((L1250Cq i).toQ : ℝ) ≤ ((L1250Hi i).toQ : ℝ) := by
  intro i
  have h : (L1250Cq i).toQ ≤ (L1250Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1250Hwlo : ∀ i, ((L1250Cq i).toQ : ℝ) - ((L1250Lo i).toQ : ℝ) ≤ ((L1250Wq i).toQ : ℝ) := by
  intro i
  have h : (L1250Cq i).toQ - (L1250Lo i).toQ ≤ (L1250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1250Hwhi : ∀ i, ((L1250Hi i).toQ : ℝ) - ((L1250Cq i).toQ : ℝ) ≤ ((L1250Wq i).toQ : ℝ) := by
  intro i
  have h : (L1250Hi i).toQ - (L1250Cq i).toQ ≤ (L1250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1250Ctx : NLCtx L1250Cert :=
  mkCtx L1250Cert L1250Hlo L1250Hhi L1250Hwlo L1250Hwhi

/-- **The packed terminal accepts `L1250`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1250Term : pCheckTerm L1250W L1250Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1250TermPos : ∀ x ∈ L1250Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1250Ctx) L1250W_le L1250W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1250Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1250Shape pshapes_len)
    L1250Shape hpos hfoldPS L1250Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1250Bank {x : Fin 6 → ℝ} (hx : x ∈ L1250Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1250TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1251 -/

def L1251Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1251Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1251Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1251Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1251Cert : NLICert6 := mkRad2Cert L1251Lo L1251Hi L1251Cq L1251Wq

def L1251W : Fin 6 → PInt := rad2W L1251Cert

theorem L1251W_le : ∀ i, (L1251Cert.wq i).toQ ≤ (L1251W i).toQ := rad2W_le _

theorem L1251W_nonneg : ∀ i, 0 ≤ (L1251Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1251Wq i).toQ := by fin_cases i <;> norm_num [L1251Wq, QR.toQ]
  exact h

theorem L1251Shape : L1251Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1251Hlo : ∀ i, ((L1251Lo i).toQ : ℝ) ≤ ((L1251Cq i).toQ : ℝ) := by
  intro i
  have h : (L1251Lo i).toQ ≤ (L1251Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1251Hhi : ∀ i, ((L1251Cq i).toQ : ℝ) ≤ ((L1251Hi i).toQ : ℝ) := by
  intro i
  have h : (L1251Cq i).toQ ≤ (L1251Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1251Hwlo : ∀ i, ((L1251Cq i).toQ : ℝ) - ((L1251Lo i).toQ : ℝ) ≤ ((L1251Wq i).toQ : ℝ) := by
  intro i
  have h : (L1251Cq i).toQ - (L1251Lo i).toQ ≤ (L1251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1251Hwhi : ∀ i, ((L1251Hi i).toQ : ℝ) - ((L1251Cq i).toQ : ℝ) ≤ ((L1251Wq i).toQ : ℝ) := by
  intro i
  have h : (L1251Hi i).toQ - (L1251Cq i).toQ ≤ (L1251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1251Ctx : NLCtx L1251Cert :=
  mkCtx L1251Cert L1251Hlo L1251Hhi L1251Hwlo L1251Hwhi

/-- **The packed terminal accepts `L1251`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1251Term : pCheckTerm L1251W L1251Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1251TermPos : ∀ x ∈ L1251Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1251Ctx) L1251W_le L1251W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1251Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1251Shape pshapes_len)
    L1251Shape hpos hfoldPS L1251Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1251Bank {x : Fin 6 → ℝ} (hx : x ∈ L1251Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1251TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1252 -/

def L1252Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1252Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1252Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1252Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1252Cert : NLICert6 := mkRad2Cert L1252Lo L1252Hi L1252Cq L1252Wq

def L1252W : Fin 6 → PInt := rad2W L1252Cert

theorem L1252W_le : ∀ i, (L1252Cert.wq i).toQ ≤ (L1252W i).toQ := rad2W_le _

theorem L1252W_nonneg : ∀ i, 0 ≤ (L1252Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1252Wq i).toQ := by fin_cases i <;> norm_num [L1252Wq, QR.toQ]
  exact h

theorem L1252Shape : L1252Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1252Hlo : ∀ i, ((L1252Lo i).toQ : ℝ) ≤ ((L1252Cq i).toQ : ℝ) := by
  intro i
  have h : (L1252Lo i).toQ ≤ (L1252Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1252Hhi : ∀ i, ((L1252Cq i).toQ : ℝ) ≤ ((L1252Hi i).toQ : ℝ) := by
  intro i
  have h : (L1252Cq i).toQ ≤ (L1252Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1252Hwlo : ∀ i, ((L1252Cq i).toQ : ℝ) - ((L1252Lo i).toQ : ℝ) ≤ ((L1252Wq i).toQ : ℝ) := by
  intro i
  have h : (L1252Cq i).toQ - (L1252Lo i).toQ ≤ (L1252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1252Hwhi : ∀ i, ((L1252Hi i).toQ : ℝ) - ((L1252Cq i).toQ : ℝ) ≤ ((L1252Wq i).toQ : ℝ) := by
  intro i
  have h : (L1252Hi i).toQ - (L1252Cq i).toQ ≤ (L1252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1252Ctx : NLCtx L1252Cert :=
  mkCtx L1252Cert L1252Hlo L1252Hhi L1252Hwlo L1252Hwhi

/-- **The packed terminal accepts `L1252`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1252Term : pCheckTerm L1252W L1252Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1252TermPos : ∀ x ∈ L1252Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1252Ctx) L1252W_le L1252W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1252Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1252Shape pshapes_len)
    L1252Shape hpos hfoldPS L1252Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1252Bank {x : Fin 6 → ℝ} (hx : x ∈ L1252Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1252TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1253 -/

def L1253Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1253Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1253Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1253Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1253Cert : NLICert6 := mkRad2Cert L1253Lo L1253Hi L1253Cq L1253Wq

def L1253W : Fin 6 → PInt := rad2W L1253Cert

theorem L1253W_le : ∀ i, (L1253Cert.wq i).toQ ≤ (L1253W i).toQ := rad2W_le _

theorem L1253W_nonneg : ∀ i, 0 ≤ (L1253Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1253Wq i).toQ := by fin_cases i <;> norm_num [L1253Wq, QR.toQ]
  exact h

theorem L1253Shape : L1253Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1253Hlo : ∀ i, ((L1253Lo i).toQ : ℝ) ≤ ((L1253Cq i).toQ : ℝ) := by
  intro i
  have h : (L1253Lo i).toQ ≤ (L1253Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1253Hhi : ∀ i, ((L1253Cq i).toQ : ℝ) ≤ ((L1253Hi i).toQ : ℝ) := by
  intro i
  have h : (L1253Cq i).toQ ≤ (L1253Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1253Hwlo : ∀ i, ((L1253Cq i).toQ : ℝ) - ((L1253Lo i).toQ : ℝ) ≤ ((L1253Wq i).toQ : ℝ) := by
  intro i
  have h : (L1253Cq i).toQ - (L1253Lo i).toQ ≤ (L1253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1253Hwhi : ∀ i, ((L1253Hi i).toQ : ℝ) - ((L1253Cq i).toQ : ℝ) ≤ ((L1253Wq i).toQ : ℝ) := by
  intro i
  have h : (L1253Hi i).toQ - (L1253Cq i).toQ ≤ (L1253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1253Ctx : NLCtx L1253Cert :=
  mkCtx L1253Cert L1253Hlo L1253Hhi L1253Hwlo L1253Hwhi

/-- **The packed terminal accepts `L1253`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1253Term : pCheckTerm L1253W L1253Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1253TermPos : ∀ x ∈ L1253Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1253Ctx) L1253W_le L1253W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1253Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1253Shape pshapes_len)
    L1253Shape hpos hfoldPS L1253Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1253Bank {x : Fin 6 → ℝ} (hx : x ∈ L1253Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1253TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1254 -/

def L1254Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1254Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1254Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1254Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1254Cert : NLICert6 := mkRad2Cert L1254Lo L1254Hi L1254Cq L1254Wq

def L1254W : Fin 6 → PInt := rad2W L1254Cert

theorem L1254W_le : ∀ i, (L1254Cert.wq i).toQ ≤ (L1254W i).toQ := rad2W_le _

theorem L1254W_nonneg : ∀ i, 0 ≤ (L1254Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1254Wq i).toQ := by fin_cases i <;> norm_num [L1254Wq, QR.toQ]
  exact h

theorem L1254Shape : L1254Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1254Hlo : ∀ i, ((L1254Lo i).toQ : ℝ) ≤ ((L1254Cq i).toQ : ℝ) := by
  intro i
  have h : (L1254Lo i).toQ ≤ (L1254Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1254Hhi : ∀ i, ((L1254Cq i).toQ : ℝ) ≤ ((L1254Hi i).toQ : ℝ) := by
  intro i
  have h : (L1254Cq i).toQ ≤ (L1254Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1254Hwlo : ∀ i, ((L1254Cq i).toQ : ℝ) - ((L1254Lo i).toQ : ℝ) ≤ ((L1254Wq i).toQ : ℝ) := by
  intro i
  have h : (L1254Cq i).toQ - (L1254Lo i).toQ ≤ (L1254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1254Hwhi : ∀ i, ((L1254Hi i).toQ : ℝ) - ((L1254Cq i).toQ : ℝ) ≤ ((L1254Wq i).toQ : ℝ) := by
  intro i
  have h : (L1254Hi i).toQ - (L1254Cq i).toQ ≤ (L1254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1254Ctx : NLCtx L1254Cert :=
  mkCtx L1254Cert L1254Hlo L1254Hhi L1254Hwlo L1254Hwhi

/-- **The packed terminal accepts `L1254`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1254Term : pCheckTerm L1254W L1254Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1254TermPos : ∀ x ∈ L1254Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1254Ctx) L1254W_le L1254W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1254Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1254Shape pshapes_len)
    L1254Shape hpos hfoldPS L1254Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1254Bank {x : Fin 6 → ℝ} (hx : x ∈ L1254Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1254TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1255 -/

def L1255Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1255Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1255Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1255Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1255Cert : NLICert6 := mkRad2Cert L1255Lo L1255Hi L1255Cq L1255Wq

def L1255W : Fin 6 → PInt := rad2W L1255Cert

theorem L1255W_le : ∀ i, (L1255Cert.wq i).toQ ≤ (L1255W i).toQ := rad2W_le _

theorem L1255W_nonneg : ∀ i, 0 ≤ (L1255Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1255Wq i).toQ := by fin_cases i <;> norm_num [L1255Wq, QR.toQ]
  exact h

theorem L1255Shape : L1255Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1255Hlo : ∀ i, ((L1255Lo i).toQ : ℝ) ≤ ((L1255Cq i).toQ : ℝ) := by
  intro i
  have h : (L1255Lo i).toQ ≤ (L1255Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1255Hhi : ∀ i, ((L1255Cq i).toQ : ℝ) ≤ ((L1255Hi i).toQ : ℝ) := by
  intro i
  have h : (L1255Cq i).toQ ≤ (L1255Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1255Hwlo : ∀ i, ((L1255Cq i).toQ : ℝ) - ((L1255Lo i).toQ : ℝ) ≤ ((L1255Wq i).toQ : ℝ) := by
  intro i
  have h : (L1255Cq i).toQ - (L1255Lo i).toQ ≤ (L1255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1255Hwhi : ∀ i, ((L1255Hi i).toQ : ℝ) - ((L1255Cq i).toQ : ℝ) ≤ ((L1255Wq i).toQ : ℝ) := by
  intro i
  have h : (L1255Hi i).toQ - (L1255Cq i).toQ ≤ (L1255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1255Ctx : NLCtx L1255Cert :=
  mkCtx L1255Cert L1255Hlo L1255Hhi L1255Hwlo L1255Hwhi

/-- **The packed terminal accepts `L1255`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1255Term : pCheckTerm L1255W L1255Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1255TermPos : ∀ x ∈ L1255Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1255Ctx) L1255W_le L1255W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1255Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1255Shape pshapes_len)
    L1255Shape hpos hfoldPS L1255Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1255Bank {x : Fin 6 → ℝ} (hx : x ∈ L1255Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1255TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1256 -/

def L1256Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1256Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1256Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1256Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1256Cert : NLICert6 := mkRad2Cert L1256Lo L1256Hi L1256Cq L1256Wq

def L1256W : Fin 6 → PInt := rad2W L1256Cert

theorem L1256W_le : ∀ i, (L1256Cert.wq i).toQ ≤ (L1256W i).toQ := rad2W_le _

theorem L1256W_nonneg : ∀ i, 0 ≤ (L1256Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1256Wq i).toQ := by fin_cases i <;> norm_num [L1256Wq, QR.toQ]
  exact h

theorem L1256Shape : L1256Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1256Hlo : ∀ i, ((L1256Lo i).toQ : ℝ) ≤ ((L1256Cq i).toQ : ℝ) := by
  intro i
  have h : (L1256Lo i).toQ ≤ (L1256Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1256Hhi : ∀ i, ((L1256Cq i).toQ : ℝ) ≤ ((L1256Hi i).toQ : ℝ) := by
  intro i
  have h : (L1256Cq i).toQ ≤ (L1256Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1256Hwlo : ∀ i, ((L1256Cq i).toQ : ℝ) - ((L1256Lo i).toQ : ℝ) ≤ ((L1256Wq i).toQ : ℝ) := by
  intro i
  have h : (L1256Cq i).toQ - (L1256Lo i).toQ ≤ (L1256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1256Hwhi : ∀ i, ((L1256Hi i).toQ : ℝ) - ((L1256Cq i).toQ : ℝ) ≤ ((L1256Wq i).toQ : ℝ) := by
  intro i
  have h : (L1256Hi i).toQ - (L1256Cq i).toQ ≤ (L1256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1256Ctx : NLCtx L1256Cert :=
  mkCtx L1256Cert L1256Hlo L1256Hhi L1256Hwlo L1256Hwhi

/-- **The packed terminal accepts `L1256`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1256Term : pCheckTerm L1256W L1256Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1256TermPos : ∀ x ∈ L1256Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1256Ctx) L1256W_le L1256W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1256Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1256Shape pshapes_len)
    L1256Shape hpos hfoldPS L1256Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1256Bank {x : Fin 6 → ℝ} (hx : x ∈ L1256Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1256TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1257 -/

def L1257Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1257Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1257Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1257Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1257Cert : NLICert6 := mkRad2Cert L1257Lo L1257Hi L1257Cq L1257Wq

def L1257W : Fin 6 → PInt := rad2W L1257Cert

theorem L1257W_le : ∀ i, (L1257Cert.wq i).toQ ≤ (L1257W i).toQ := rad2W_le _

theorem L1257W_nonneg : ∀ i, 0 ≤ (L1257Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1257Wq i).toQ := by fin_cases i <;> norm_num [L1257Wq, QR.toQ]
  exact h

theorem L1257Shape : L1257Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1257Hlo : ∀ i, ((L1257Lo i).toQ : ℝ) ≤ ((L1257Cq i).toQ : ℝ) := by
  intro i
  have h : (L1257Lo i).toQ ≤ (L1257Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1257Hhi : ∀ i, ((L1257Cq i).toQ : ℝ) ≤ ((L1257Hi i).toQ : ℝ) := by
  intro i
  have h : (L1257Cq i).toQ ≤ (L1257Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1257Hwlo : ∀ i, ((L1257Cq i).toQ : ℝ) - ((L1257Lo i).toQ : ℝ) ≤ ((L1257Wq i).toQ : ℝ) := by
  intro i
  have h : (L1257Cq i).toQ - (L1257Lo i).toQ ≤ (L1257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1257Hwhi : ∀ i, ((L1257Hi i).toQ : ℝ) - ((L1257Cq i).toQ : ℝ) ≤ ((L1257Wq i).toQ : ℝ) := by
  intro i
  have h : (L1257Hi i).toQ - (L1257Cq i).toQ ≤ (L1257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1257Ctx : NLCtx L1257Cert :=
  mkCtx L1257Cert L1257Hlo L1257Hhi L1257Hwlo L1257Hwhi

/-- **The packed terminal accepts `L1257`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1257Term : pCheckTerm L1257W L1257Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1257TermPos : ∀ x ∈ L1257Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1257Ctx) L1257W_le L1257W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1257Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1257Shape pshapes_len)
    L1257Shape hpos hfoldPS L1257Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1257Bank {x : Fin 6 → ℝ} (hx : x ∈ L1257Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1257TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1258 -/

def L1258Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1258Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1258Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1258Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1258Cert : NLICert6 := mkRad2Cert L1258Lo L1258Hi L1258Cq L1258Wq

def L1258W : Fin 6 → PInt := rad2W L1258Cert

theorem L1258W_le : ∀ i, (L1258Cert.wq i).toQ ≤ (L1258W i).toQ := rad2W_le _

theorem L1258W_nonneg : ∀ i, 0 ≤ (L1258Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1258Wq i).toQ := by fin_cases i <;> norm_num [L1258Wq, QR.toQ]
  exact h

theorem L1258Shape : L1258Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1258Hlo : ∀ i, ((L1258Lo i).toQ : ℝ) ≤ ((L1258Cq i).toQ : ℝ) := by
  intro i
  have h : (L1258Lo i).toQ ≤ (L1258Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1258Hhi : ∀ i, ((L1258Cq i).toQ : ℝ) ≤ ((L1258Hi i).toQ : ℝ) := by
  intro i
  have h : (L1258Cq i).toQ ≤ (L1258Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1258Hwlo : ∀ i, ((L1258Cq i).toQ : ℝ) - ((L1258Lo i).toQ : ℝ) ≤ ((L1258Wq i).toQ : ℝ) := by
  intro i
  have h : (L1258Cq i).toQ - (L1258Lo i).toQ ≤ (L1258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1258Hwhi : ∀ i, ((L1258Hi i).toQ : ℝ) - ((L1258Cq i).toQ : ℝ) ≤ ((L1258Wq i).toQ : ℝ) := by
  intro i
  have h : (L1258Hi i).toQ - (L1258Cq i).toQ ≤ (L1258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1258Ctx : NLCtx L1258Cert :=
  mkCtx L1258Cert L1258Hlo L1258Hhi L1258Hwlo L1258Hwhi

/-- **The packed terminal accepts `L1258`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1258Term : pCheckTerm L1258W L1258Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1258TermPos : ∀ x ∈ L1258Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1258Ctx) L1258W_le L1258W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1258Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1258Shape pshapes_len)
    L1258Shape hpos hfoldPS L1258Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1258Bank {x : Fin 6 → ℝ} (hx : x ∈ L1258Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1258TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1259 -/

def L1259Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1259Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1259Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1259Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1259Cert : NLICert6 := mkRad2Cert L1259Lo L1259Hi L1259Cq L1259Wq

def L1259W : Fin 6 → PInt := rad2W L1259Cert

theorem L1259W_le : ∀ i, (L1259Cert.wq i).toQ ≤ (L1259W i).toQ := rad2W_le _

theorem L1259W_nonneg : ∀ i, 0 ≤ (L1259Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1259Wq i).toQ := by fin_cases i <;> norm_num [L1259Wq, QR.toQ]
  exact h

theorem L1259Shape : L1259Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1259Hlo : ∀ i, ((L1259Lo i).toQ : ℝ) ≤ ((L1259Cq i).toQ : ℝ) := by
  intro i
  have h : (L1259Lo i).toQ ≤ (L1259Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1259Hhi : ∀ i, ((L1259Cq i).toQ : ℝ) ≤ ((L1259Hi i).toQ : ℝ) := by
  intro i
  have h : (L1259Cq i).toQ ≤ (L1259Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1259Hwlo : ∀ i, ((L1259Cq i).toQ : ℝ) - ((L1259Lo i).toQ : ℝ) ≤ ((L1259Wq i).toQ : ℝ) := by
  intro i
  have h : (L1259Cq i).toQ - (L1259Lo i).toQ ≤ (L1259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1259Hwhi : ∀ i, ((L1259Hi i).toQ : ℝ) - ((L1259Cq i).toQ : ℝ) ≤ ((L1259Wq i).toQ : ℝ) := by
  intro i
  have h : (L1259Hi i).toQ - (L1259Cq i).toQ ≤ (L1259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1259Ctx : NLCtx L1259Cert :=
  mkCtx L1259Cert L1259Hlo L1259Hhi L1259Hwlo L1259Hwhi

/-- **The packed terminal accepts `L1259`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1259Term : pCheckTerm L1259W L1259Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1259TermPos : ∀ x ∈ L1259Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1259Ctx) L1259W_le L1259W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1259Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1259Shape pshapes_len)
    L1259Shape hpos hfoldPS L1259Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1259Bank {x : Fin 6 → ℝ} (hx : x ∈ L1259Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1259TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1260 -/

def L1260Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1260Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1260Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1260Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1260Cert : NLICert6 := mkRad2Cert L1260Lo L1260Hi L1260Cq L1260Wq

def L1260W : Fin 6 → PInt := rad2W L1260Cert

theorem L1260W_le : ∀ i, (L1260Cert.wq i).toQ ≤ (L1260W i).toQ := rad2W_le _

theorem L1260W_nonneg : ∀ i, 0 ≤ (L1260Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1260Wq i).toQ := by fin_cases i <;> norm_num [L1260Wq, QR.toQ]
  exact h

theorem L1260Shape : L1260Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1260Hlo : ∀ i, ((L1260Lo i).toQ : ℝ) ≤ ((L1260Cq i).toQ : ℝ) := by
  intro i
  have h : (L1260Lo i).toQ ≤ (L1260Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1260Hhi : ∀ i, ((L1260Cq i).toQ : ℝ) ≤ ((L1260Hi i).toQ : ℝ) := by
  intro i
  have h : (L1260Cq i).toQ ≤ (L1260Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1260Hwlo : ∀ i, ((L1260Cq i).toQ : ℝ) - ((L1260Lo i).toQ : ℝ) ≤ ((L1260Wq i).toQ : ℝ) := by
  intro i
  have h : (L1260Cq i).toQ - (L1260Lo i).toQ ≤ (L1260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1260Hwhi : ∀ i, ((L1260Hi i).toQ : ℝ) - ((L1260Cq i).toQ : ℝ) ≤ ((L1260Wq i).toQ : ℝ) := by
  intro i
  have h : (L1260Hi i).toQ - (L1260Cq i).toQ ≤ (L1260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1260Ctx : NLCtx L1260Cert :=
  mkCtx L1260Cert L1260Hlo L1260Hhi L1260Hwlo L1260Hwhi

/-- **The packed terminal accepts `L1260`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1260Term : pCheckTerm L1260W L1260Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1260TermPos : ∀ x ∈ L1260Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1260Ctx) L1260W_le L1260W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1260Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1260Shape pshapes_len)
    L1260Shape hpos hfoldPS L1260Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1260Bank {x : Fin 6 → ℝ} (hx : x ∈ L1260Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1260TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1261 -/

def L1261Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1261Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1261Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1261Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1261Cert : NLICert6 := mkRad2Cert L1261Lo L1261Hi L1261Cq L1261Wq

def L1261W : Fin 6 → PInt := rad2W L1261Cert

theorem L1261W_le : ∀ i, (L1261Cert.wq i).toQ ≤ (L1261W i).toQ := rad2W_le _

theorem L1261W_nonneg : ∀ i, 0 ≤ (L1261Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1261Wq i).toQ := by fin_cases i <;> norm_num [L1261Wq, QR.toQ]
  exact h

theorem L1261Shape : L1261Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1261Hlo : ∀ i, ((L1261Lo i).toQ : ℝ) ≤ ((L1261Cq i).toQ : ℝ) := by
  intro i
  have h : (L1261Lo i).toQ ≤ (L1261Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1261Hhi : ∀ i, ((L1261Cq i).toQ : ℝ) ≤ ((L1261Hi i).toQ : ℝ) := by
  intro i
  have h : (L1261Cq i).toQ ≤ (L1261Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1261Hwlo : ∀ i, ((L1261Cq i).toQ : ℝ) - ((L1261Lo i).toQ : ℝ) ≤ ((L1261Wq i).toQ : ℝ) := by
  intro i
  have h : (L1261Cq i).toQ - (L1261Lo i).toQ ≤ (L1261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1261Hwhi : ∀ i, ((L1261Hi i).toQ : ℝ) - ((L1261Cq i).toQ : ℝ) ≤ ((L1261Wq i).toQ : ℝ) := by
  intro i
  have h : (L1261Hi i).toQ - (L1261Cq i).toQ ≤ (L1261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1261Ctx : NLCtx L1261Cert :=
  mkCtx L1261Cert L1261Hlo L1261Hhi L1261Hwlo L1261Hwhi

/-- **The packed terminal accepts `L1261`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1261Term : pCheckTerm L1261W L1261Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1261TermPos : ∀ x ∈ L1261Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1261Ctx) L1261W_le L1261W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1261Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1261Shape pshapes_len)
    L1261Shape hpos hfoldPS L1261Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1261Bank {x : Fin 6 → ℝ} (hx : x ∈ L1261Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1261TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1262 -/

def L1262Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1262Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1262Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1262Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1262Cert : NLICert6 := mkRad2Cert L1262Lo L1262Hi L1262Cq L1262Wq

def L1262W : Fin 6 → PInt := rad2W L1262Cert

theorem L1262W_le : ∀ i, (L1262Cert.wq i).toQ ≤ (L1262W i).toQ := rad2W_le _

theorem L1262W_nonneg : ∀ i, 0 ≤ (L1262Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1262Wq i).toQ := by fin_cases i <;> norm_num [L1262Wq, QR.toQ]
  exact h

theorem L1262Shape : L1262Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1262Hlo : ∀ i, ((L1262Lo i).toQ : ℝ) ≤ ((L1262Cq i).toQ : ℝ) := by
  intro i
  have h : (L1262Lo i).toQ ≤ (L1262Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1262Hhi : ∀ i, ((L1262Cq i).toQ : ℝ) ≤ ((L1262Hi i).toQ : ℝ) := by
  intro i
  have h : (L1262Cq i).toQ ≤ (L1262Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1262Hwlo : ∀ i, ((L1262Cq i).toQ : ℝ) - ((L1262Lo i).toQ : ℝ) ≤ ((L1262Wq i).toQ : ℝ) := by
  intro i
  have h : (L1262Cq i).toQ - (L1262Lo i).toQ ≤ (L1262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1262Hwhi : ∀ i, ((L1262Hi i).toQ : ℝ) - ((L1262Cq i).toQ : ℝ) ≤ ((L1262Wq i).toQ : ℝ) := by
  intro i
  have h : (L1262Hi i).toQ - (L1262Cq i).toQ ≤ (L1262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1262Ctx : NLCtx L1262Cert :=
  mkCtx L1262Cert L1262Hlo L1262Hhi L1262Hwlo L1262Hwhi

/-- **The packed terminal accepts `L1262`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1262Term : pCheckTerm L1262W L1262Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1262TermPos : ∀ x ∈ L1262Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1262Ctx) L1262W_le L1262W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1262Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1262Shape pshapes_len)
    L1262Shape hpos hfoldPS L1262Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1262Bank {x : Fin 6 → ℝ} (hx : x ∈ L1262Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1262TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1263 -/

def L1263Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1263Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1263Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1263Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1263Cert : NLICert6 := mkRad2Cert L1263Lo L1263Hi L1263Cq L1263Wq

def L1263W : Fin 6 → PInt := rad2W L1263Cert

theorem L1263W_le : ∀ i, (L1263Cert.wq i).toQ ≤ (L1263W i).toQ := rad2W_le _

theorem L1263W_nonneg : ∀ i, 0 ≤ (L1263Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1263Wq i).toQ := by fin_cases i <;> norm_num [L1263Wq, QR.toQ]
  exact h

theorem L1263Shape : L1263Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1263Hlo : ∀ i, ((L1263Lo i).toQ : ℝ) ≤ ((L1263Cq i).toQ : ℝ) := by
  intro i
  have h : (L1263Lo i).toQ ≤ (L1263Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1263Hhi : ∀ i, ((L1263Cq i).toQ : ℝ) ≤ ((L1263Hi i).toQ : ℝ) := by
  intro i
  have h : (L1263Cq i).toQ ≤ (L1263Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1263Hwlo : ∀ i, ((L1263Cq i).toQ : ℝ) - ((L1263Lo i).toQ : ℝ) ≤ ((L1263Wq i).toQ : ℝ) := by
  intro i
  have h : (L1263Cq i).toQ - (L1263Lo i).toQ ≤ (L1263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1263Hwhi : ∀ i, ((L1263Hi i).toQ : ℝ) - ((L1263Cq i).toQ : ℝ) ≤ ((L1263Wq i).toQ : ℝ) := by
  intro i
  have h : (L1263Hi i).toQ - (L1263Cq i).toQ ≤ (L1263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1263Ctx : NLCtx L1263Cert :=
  mkCtx L1263Cert L1263Hlo L1263Hhi L1263Hwlo L1263Hwhi

/-- **The packed terminal accepts `L1263`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1263Term : pCheckTerm L1263W L1263Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1263TermPos : ∀ x ∈ L1263Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1263Ctx) L1263W_le L1263W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1263Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1263Shape pshapes_len)
    L1263Shape hpos hfoldPS L1263Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1263Bank {x : Fin 6 → ℝ} (hx : x ∈ L1263Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1263TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
