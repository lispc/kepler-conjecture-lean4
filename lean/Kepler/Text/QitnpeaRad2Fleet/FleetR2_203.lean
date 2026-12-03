/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_203 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3248 -/

def L3248Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3248Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3248Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3248Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3248Cert : NLICert6 := mkRad2Cert L3248Lo L3248Hi L3248Cq L3248Wq

def L3248W : Fin 6 → PInt := rad2W L3248Cert

theorem L3248W_le : ∀ i, (L3248Cert.wq i).toQ ≤ (L3248W i).toQ := rad2W_le _

theorem L3248W_nonneg : ∀ i, 0 ≤ (L3248Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3248Wq i).toQ := by fin_cases i <;> norm_num [L3248Wq, QR.toQ]
  exact h

theorem L3248Shape : L3248Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3248Hlo : ∀ i, ((L3248Lo i).toQ : ℝ) ≤ ((L3248Cq i).toQ : ℝ) := by
  intro i
  have h : (L3248Lo i).toQ ≤ (L3248Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3248Hhi : ∀ i, ((L3248Cq i).toQ : ℝ) ≤ ((L3248Hi i).toQ : ℝ) := by
  intro i
  have h : (L3248Cq i).toQ ≤ (L3248Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3248Hwlo : ∀ i, ((L3248Cq i).toQ : ℝ) - ((L3248Lo i).toQ : ℝ) ≤ ((L3248Wq i).toQ : ℝ) := by
  intro i
  have h : (L3248Cq i).toQ - (L3248Lo i).toQ ≤ (L3248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3248Hwhi : ∀ i, ((L3248Hi i).toQ : ℝ) - ((L3248Cq i).toQ : ℝ) ≤ ((L3248Wq i).toQ : ℝ) := by
  intro i
  have h : (L3248Hi i).toQ - (L3248Cq i).toQ ≤ (L3248Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3248Ctx : NLCtx L3248Cert :=
  mkCtx L3248Cert L3248Hlo L3248Hhi L3248Hwlo L3248Hwhi

/-- **The packed terminal accepts `L3248`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3248Term : pCheckTerm L3248W L3248Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3248TermPos : ∀ x ∈ L3248Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3248Ctx) L3248W_le L3248W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3248Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3248Shape pshapes_len)
    L3248Shape hpos hfoldPS L3248Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3248Bank {x : Fin 6 → ℝ} (hx : x ∈ L3248Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3248TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3249 -/

def L3249Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3249Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3249Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3249Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3249Cert : NLICert6 := mkRad2Cert L3249Lo L3249Hi L3249Cq L3249Wq

def L3249W : Fin 6 → PInt := rad2W L3249Cert

theorem L3249W_le : ∀ i, (L3249Cert.wq i).toQ ≤ (L3249W i).toQ := rad2W_le _

theorem L3249W_nonneg : ∀ i, 0 ≤ (L3249Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3249Wq i).toQ := by fin_cases i <;> norm_num [L3249Wq, QR.toQ]
  exact h

theorem L3249Shape : L3249Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3249Hlo : ∀ i, ((L3249Lo i).toQ : ℝ) ≤ ((L3249Cq i).toQ : ℝ) := by
  intro i
  have h : (L3249Lo i).toQ ≤ (L3249Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3249Hhi : ∀ i, ((L3249Cq i).toQ : ℝ) ≤ ((L3249Hi i).toQ : ℝ) := by
  intro i
  have h : (L3249Cq i).toQ ≤ (L3249Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3249Hwlo : ∀ i, ((L3249Cq i).toQ : ℝ) - ((L3249Lo i).toQ : ℝ) ≤ ((L3249Wq i).toQ : ℝ) := by
  intro i
  have h : (L3249Cq i).toQ - (L3249Lo i).toQ ≤ (L3249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3249Hwhi : ∀ i, ((L3249Hi i).toQ : ℝ) - ((L3249Cq i).toQ : ℝ) ≤ ((L3249Wq i).toQ : ℝ) := by
  intro i
  have h : (L3249Hi i).toQ - (L3249Cq i).toQ ≤ (L3249Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3249Ctx : NLCtx L3249Cert :=
  mkCtx L3249Cert L3249Hlo L3249Hhi L3249Hwlo L3249Hwhi

/-- **The packed terminal accepts `L3249`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3249Term : pCheckTerm L3249W L3249Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3249TermPos : ∀ x ∈ L3249Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3249Ctx) L3249W_le L3249W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3249Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3249Shape pshapes_len)
    L3249Shape hpos hfoldPS L3249Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3249Bank {x : Fin 6 → ℝ} (hx : x ∈ L3249Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3249TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3250 -/

def L3250Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3250Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3250Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3250Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3250Cert : NLICert6 := mkRad2Cert L3250Lo L3250Hi L3250Cq L3250Wq

def L3250W : Fin 6 → PInt := rad2W L3250Cert

theorem L3250W_le : ∀ i, (L3250Cert.wq i).toQ ≤ (L3250W i).toQ := rad2W_le _

theorem L3250W_nonneg : ∀ i, 0 ≤ (L3250Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3250Wq i).toQ := by fin_cases i <;> norm_num [L3250Wq, QR.toQ]
  exact h

theorem L3250Shape : L3250Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3250Hlo : ∀ i, ((L3250Lo i).toQ : ℝ) ≤ ((L3250Cq i).toQ : ℝ) := by
  intro i
  have h : (L3250Lo i).toQ ≤ (L3250Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3250Hhi : ∀ i, ((L3250Cq i).toQ : ℝ) ≤ ((L3250Hi i).toQ : ℝ) := by
  intro i
  have h : (L3250Cq i).toQ ≤ (L3250Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3250Hwlo : ∀ i, ((L3250Cq i).toQ : ℝ) - ((L3250Lo i).toQ : ℝ) ≤ ((L3250Wq i).toQ : ℝ) := by
  intro i
  have h : (L3250Cq i).toQ - (L3250Lo i).toQ ≤ (L3250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3250Hwhi : ∀ i, ((L3250Hi i).toQ : ℝ) - ((L3250Cq i).toQ : ℝ) ≤ ((L3250Wq i).toQ : ℝ) := by
  intro i
  have h : (L3250Hi i).toQ - (L3250Cq i).toQ ≤ (L3250Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3250Ctx : NLCtx L3250Cert :=
  mkCtx L3250Cert L3250Hlo L3250Hhi L3250Hwlo L3250Hwhi

/-- **The packed terminal accepts `L3250`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3250Term : pCheckTerm L3250W L3250Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3250TermPos : ∀ x ∈ L3250Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3250Ctx) L3250W_le L3250W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3250Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3250Shape pshapes_len)
    L3250Shape hpos hfoldPS L3250Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3250Bank {x : Fin 6 → ℝ} (hx : x ∈ L3250Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3250TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3251 -/

def L3251Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3251Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3251Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3251Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3251Cert : NLICert6 := mkRad2Cert L3251Lo L3251Hi L3251Cq L3251Wq

def L3251W : Fin 6 → PInt := rad2W L3251Cert

theorem L3251W_le : ∀ i, (L3251Cert.wq i).toQ ≤ (L3251W i).toQ := rad2W_le _

theorem L3251W_nonneg : ∀ i, 0 ≤ (L3251Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3251Wq i).toQ := by fin_cases i <;> norm_num [L3251Wq, QR.toQ]
  exact h

theorem L3251Shape : L3251Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3251Hlo : ∀ i, ((L3251Lo i).toQ : ℝ) ≤ ((L3251Cq i).toQ : ℝ) := by
  intro i
  have h : (L3251Lo i).toQ ≤ (L3251Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3251Hhi : ∀ i, ((L3251Cq i).toQ : ℝ) ≤ ((L3251Hi i).toQ : ℝ) := by
  intro i
  have h : (L3251Cq i).toQ ≤ (L3251Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3251Hwlo : ∀ i, ((L3251Cq i).toQ : ℝ) - ((L3251Lo i).toQ : ℝ) ≤ ((L3251Wq i).toQ : ℝ) := by
  intro i
  have h : (L3251Cq i).toQ - (L3251Lo i).toQ ≤ (L3251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3251Hwhi : ∀ i, ((L3251Hi i).toQ : ℝ) - ((L3251Cq i).toQ : ℝ) ≤ ((L3251Wq i).toQ : ℝ) := by
  intro i
  have h : (L3251Hi i).toQ - (L3251Cq i).toQ ≤ (L3251Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3251Ctx : NLCtx L3251Cert :=
  mkCtx L3251Cert L3251Hlo L3251Hhi L3251Hwlo L3251Hwhi

/-- **The packed terminal accepts `L3251`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3251Term : pCheckTerm L3251W L3251Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3251TermPos : ∀ x ∈ L3251Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3251Ctx) L3251W_le L3251W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3251Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3251Shape pshapes_len)
    L3251Shape hpos hfoldPS L3251Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3251Bank {x : Fin 6 → ℝ} (hx : x ∈ L3251Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3251TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3252 -/

def L3252Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3252Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3252Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3252Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3252Cert : NLICert6 := mkRad2Cert L3252Lo L3252Hi L3252Cq L3252Wq

def L3252W : Fin 6 → PInt := rad2W L3252Cert

theorem L3252W_le : ∀ i, (L3252Cert.wq i).toQ ≤ (L3252W i).toQ := rad2W_le _

theorem L3252W_nonneg : ∀ i, 0 ≤ (L3252Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3252Wq i).toQ := by fin_cases i <;> norm_num [L3252Wq, QR.toQ]
  exact h

theorem L3252Shape : L3252Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3252Hlo : ∀ i, ((L3252Lo i).toQ : ℝ) ≤ ((L3252Cq i).toQ : ℝ) := by
  intro i
  have h : (L3252Lo i).toQ ≤ (L3252Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3252Hhi : ∀ i, ((L3252Cq i).toQ : ℝ) ≤ ((L3252Hi i).toQ : ℝ) := by
  intro i
  have h : (L3252Cq i).toQ ≤ (L3252Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3252Hwlo : ∀ i, ((L3252Cq i).toQ : ℝ) - ((L3252Lo i).toQ : ℝ) ≤ ((L3252Wq i).toQ : ℝ) := by
  intro i
  have h : (L3252Cq i).toQ - (L3252Lo i).toQ ≤ (L3252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3252Hwhi : ∀ i, ((L3252Hi i).toQ : ℝ) - ((L3252Cq i).toQ : ℝ) ≤ ((L3252Wq i).toQ : ℝ) := by
  intro i
  have h : (L3252Hi i).toQ - (L3252Cq i).toQ ≤ (L3252Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3252Ctx : NLCtx L3252Cert :=
  mkCtx L3252Cert L3252Hlo L3252Hhi L3252Hwlo L3252Hwhi

/-- **The packed terminal accepts `L3252`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3252Term : pCheckTerm L3252W L3252Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3252TermPos : ∀ x ∈ L3252Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3252Ctx) L3252W_le L3252W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3252Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3252Shape pshapes_len)
    L3252Shape hpos hfoldPS L3252Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3252Bank {x : Fin 6 → ℝ} (hx : x ∈ L3252Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3252TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3253 -/

def L3253Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3253Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3253Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3253Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3253Cert : NLICert6 := mkRad2Cert L3253Lo L3253Hi L3253Cq L3253Wq

def L3253W : Fin 6 → PInt := rad2W L3253Cert

theorem L3253W_le : ∀ i, (L3253Cert.wq i).toQ ≤ (L3253W i).toQ := rad2W_le _

theorem L3253W_nonneg : ∀ i, 0 ≤ (L3253Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3253Wq i).toQ := by fin_cases i <;> norm_num [L3253Wq, QR.toQ]
  exact h

theorem L3253Shape : L3253Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3253Hlo : ∀ i, ((L3253Lo i).toQ : ℝ) ≤ ((L3253Cq i).toQ : ℝ) := by
  intro i
  have h : (L3253Lo i).toQ ≤ (L3253Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3253Hhi : ∀ i, ((L3253Cq i).toQ : ℝ) ≤ ((L3253Hi i).toQ : ℝ) := by
  intro i
  have h : (L3253Cq i).toQ ≤ (L3253Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3253Hwlo : ∀ i, ((L3253Cq i).toQ : ℝ) - ((L3253Lo i).toQ : ℝ) ≤ ((L3253Wq i).toQ : ℝ) := by
  intro i
  have h : (L3253Cq i).toQ - (L3253Lo i).toQ ≤ (L3253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3253Hwhi : ∀ i, ((L3253Hi i).toQ : ℝ) - ((L3253Cq i).toQ : ℝ) ≤ ((L3253Wq i).toQ : ℝ) := by
  intro i
  have h : (L3253Hi i).toQ - (L3253Cq i).toQ ≤ (L3253Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3253Ctx : NLCtx L3253Cert :=
  mkCtx L3253Cert L3253Hlo L3253Hhi L3253Hwlo L3253Hwhi

/-- **The packed terminal accepts `L3253`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3253Term : pCheckTerm L3253W L3253Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3253TermPos : ∀ x ∈ L3253Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3253Ctx) L3253W_le L3253W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3253Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3253Shape pshapes_len)
    L3253Shape hpos hfoldPS L3253Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3253Bank {x : Fin 6 → ℝ} (hx : x ∈ L3253Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3253TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3254 -/

def L3254Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3254Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3254Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3254Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3254Cert : NLICert6 := mkRad2Cert L3254Lo L3254Hi L3254Cq L3254Wq

def L3254W : Fin 6 → PInt := rad2W L3254Cert

theorem L3254W_le : ∀ i, (L3254Cert.wq i).toQ ≤ (L3254W i).toQ := rad2W_le _

theorem L3254W_nonneg : ∀ i, 0 ≤ (L3254Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3254Wq i).toQ := by fin_cases i <;> norm_num [L3254Wq, QR.toQ]
  exact h

theorem L3254Shape : L3254Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3254Hlo : ∀ i, ((L3254Lo i).toQ : ℝ) ≤ ((L3254Cq i).toQ : ℝ) := by
  intro i
  have h : (L3254Lo i).toQ ≤ (L3254Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3254Hhi : ∀ i, ((L3254Cq i).toQ : ℝ) ≤ ((L3254Hi i).toQ : ℝ) := by
  intro i
  have h : (L3254Cq i).toQ ≤ (L3254Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3254Hwlo : ∀ i, ((L3254Cq i).toQ : ℝ) - ((L3254Lo i).toQ : ℝ) ≤ ((L3254Wq i).toQ : ℝ) := by
  intro i
  have h : (L3254Cq i).toQ - (L3254Lo i).toQ ≤ (L3254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3254Hwhi : ∀ i, ((L3254Hi i).toQ : ℝ) - ((L3254Cq i).toQ : ℝ) ≤ ((L3254Wq i).toQ : ℝ) := by
  intro i
  have h : (L3254Hi i).toQ - (L3254Cq i).toQ ≤ (L3254Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3254Ctx : NLCtx L3254Cert :=
  mkCtx L3254Cert L3254Hlo L3254Hhi L3254Hwlo L3254Hwhi

/-- **The packed terminal accepts `L3254`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3254Term : pCheckTerm L3254W L3254Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3254TermPos : ∀ x ∈ L3254Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3254Ctx) L3254W_le L3254W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3254Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3254Shape pshapes_len)
    L3254Shape hpos hfoldPS L3254Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3254Bank {x : Fin 6 → ℝ} (hx : x ∈ L3254Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3254TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3255 -/

def L3255Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3255Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3255Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3255Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3255Cert : NLICert6 := mkRad2Cert L3255Lo L3255Hi L3255Cq L3255Wq

def L3255W : Fin 6 → PInt := rad2W L3255Cert

theorem L3255W_le : ∀ i, (L3255Cert.wq i).toQ ≤ (L3255W i).toQ := rad2W_le _

theorem L3255W_nonneg : ∀ i, 0 ≤ (L3255Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3255Wq i).toQ := by fin_cases i <;> norm_num [L3255Wq, QR.toQ]
  exact h

theorem L3255Shape : L3255Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3255Hlo : ∀ i, ((L3255Lo i).toQ : ℝ) ≤ ((L3255Cq i).toQ : ℝ) := by
  intro i
  have h : (L3255Lo i).toQ ≤ (L3255Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3255Hhi : ∀ i, ((L3255Cq i).toQ : ℝ) ≤ ((L3255Hi i).toQ : ℝ) := by
  intro i
  have h : (L3255Cq i).toQ ≤ (L3255Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3255Hwlo : ∀ i, ((L3255Cq i).toQ : ℝ) - ((L3255Lo i).toQ : ℝ) ≤ ((L3255Wq i).toQ : ℝ) := by
  intro i
  have h : (L3255Cq i).toQ - (L3255Lo i).toQ ≤ (L3255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3255Hwhi : ∀ i, ((L3255Hi i).toQ : ℝ) - ((L3255Cq i).toQ : ℝ) ≤ ((L3255Wq i).toQ : ℝ) := by
  intro i
  have h : (L3255Hi i).toQ - (L3255Cq i).toQ ≤ (L3255Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3255Ctx : NLCtx L3255Cert :=
  mkCtx L3255Cert L3255Hlo L3255Hhi L3255Hwlo L3255Hwhi

/-- **The packed terminal accepts `L3255`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3255Term : pCheckTerm L3255W L3255Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3255TermPos : ∀ x ∈ L3255Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3255Ctx) L3255W_le L3255W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3255Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3255Shape pshapes_len)
    L3255Shape hpos hfoldPS L3255Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3255Bank {x : Fin 6 → ℝ} (hx : x ∈ L3255Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3255TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3256 -/

def L3256Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3256Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3256Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3256Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3256Cert : NLICert6 := mkRad2Cert L3256Lo L3256Hi L3256Cq L3256Wq

def L3256W : Fin 6 → PInt := rad2W L3256Cert

theorem L3256W_le : ∀ i, (L3256Cert.wq i).toQ ≤ (L3256W i).toQ := rad2W_le _

theorem L3256W_nonneg : ∀ i, 0 ≤ (L3256Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3256Wq i).toQ := by fin_cases i <;> norm_num [L3256Wq, QR.toQ]
  exact h

theorem L3256Shape : L3256Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3256Hlo : ∀ i, ((L3256Lo i).toQ : ℝ) ≤ ((L3256Cq i).toQ : ℝ) := by
  intro i
  have h : (L3256Lo i).toQ ≤ (L3256Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3256Hhi : ∀ i, ((L3256Cq i).toQ : ℝ) ≤ ((L3256Hi i).toQ : ℝ) := by
  intro i
  have h : (L3256Cq i).toQ ≤ (L3256Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3256Hwlo : ∀ i, ((L3256Cq i).toQ : ℝ) - ((L3256Lo i).toQ : ℝ) ≤ ((L3256Wq i).toQ : ℝ) := by
  intro i
  have h : (L3256Cq i).toQ - (L3256Lo i).toQ ≤ (L3256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3256Hwhi : ∀ i, ((L3256Hi i).toQ : ℝ) - ((L3256Cq i).toQ : ℝ) ≤ ((L3256Wq i).toQ : ℝ) := by
  intro i
  have h : (L3256Hi i).toQ - (L3256Cq i).toQ ≤ (L3256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3256Ctx : NLCtx L3256Cert :=
  mkCtx L3256Cert L3256Hlo L3256Hhi L3256Hwlo L3256Hwhi

/-- **The packed terminal accepts `L3256`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3256Term : pCheckTerm L3256W L3256Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3256TermPos : ∀ x ∈ L3256Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3256Ctx) L3256W_le L3256W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3256Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3256Shape pshapes_len)
    L3256Shape hpos hfoldPS L3256Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3256Bank {x : Fin 6 → ℝ} (hx : x ∈ L3256Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3256TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3257 -/

def L3257Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3257Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3257Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3257Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3257Cert : NLICert6 := mkRad2Cert L3257Lo L3257Hi L3257Cq L3257Wq

def L3257W : Fin 6 → PInt := rad2W L3257Cert

theorem L3257W_le : ∀ i, (L3257Cert.wq i).toQ ≤ (L3257W i).toQ := rad2W_le _

theorem L3257W_nonneg : ∀ i, 0 ≤ (L3257Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3257Wq i).toQ := by fin_cases i <;> norm_num [L3257Wq, QR.toQ]
  exact h

theorem L3257Shape : L3257Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3257Hlo : ∀ i, ((L3257Lo i).toQ : ℝ) ≤ ((L3257Cq i).toQ : ℝ) := by
  intro i
  have h : (L3257Lo i).toQ ≤ (L3257Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3257Hhi : ∀ i, ((L3257Cq i).toQ : ℝ) ≤ ((L3257Hi i).toQ : ℝ) := by
  intro i
  have h : (L3257Cq i).toQ ≤ (L3257Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3257Hwlo : ∀ i, ((L3257Cq i).toQ : ℝ) - ((L3257Lo i).toQ : ℝ) ≤ ((L3257Wq i).toQ : ℝ) := by
  intro i
  have h : (L3257Cq i).toQ - (L3257Lo i).toQ ≤ (L3257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3257Hwhi : ∀ i, ((L3257Hi i).toQ : ℝ) - ((L3257Cq i).toQ : ℝ) ≤ ((L3257Wq i).toQ : ℝ) := by
  intro i
  have h : (L3257Hi i).toQ - (L3257Cq i).toQ ≤ (L3257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3257Ctx : NLCtx L3257Cert :=
  mkCtx L3257Cert L3257Hlo L3257Hhi L3257Hwlo L3257Hwhi

/-- **The packed terminal accepts `L3257`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3257Term : pCheckTerm L3257W L3257Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3257TermPos : ∀ x ∈ L3257Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3257Ctx) L3257W_le L3257W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3257Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3257Shape pshapes_len)
    L3257Shape hpos hfoldPS L3257Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3257Bank {x : Fin 6 → ℝ} (hx : x ∈ L3257Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3257TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3258 -/

def L3258Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3258Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3258Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3258Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3258Cert : NLICert6 := mkRad2Cert L3258Lo L3258Hi L3258Cq L3258Wq

def L3258W : Fin 6 → PInt := rad2W L3258Cert

theorem L3258W_le : ∀ i, (L3258Cert.wq i).toQ ≤ (L3258W i).toQ := rad2W_le _

theorem L3258W_nonneg : ∀ i, 0 ≤ (L3258Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3258Wq i).toQ := by fin_cases i <;> norm_num [L3258Wq, QR.toQ]
  exact h

theorem L3258Shape : L3258Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3258Hlo : ∀ i, ((L3258Lo i).toQ : ℝ) ≤ ((L3258Cq i).toQ : ℝ) := by
  intro i
  have h : (L3258Lo i).toQ ≤ (L3258Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3258Hhi : ∀ i, ((L3258Cq i).toQ : ℝ) ≤ ((L3258Hi i).toQ : ℝ) := by
  intro i
  have h : (L3258Cq i).toQ ≤ (L3258Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3258Hwlo : ∀ i, ((L3258Cq i).toQ : ℝ) - ((L3258Lo i).toQ : ℝ) ≤ ((L3258Wq i).toQ : ℝ) := by
  intro i
  have h : (L3258Cq i).toQ - (L3258Lo i).toQ ≤ (L3258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3258Hwhi : ∀ i, ((L3258Hi i).toQ : ℝ) - ((L3258Cq i).toQ : ℝ) ≤ ((L3258Wq i).toQ : ℝ) := by
  intro i
  have h : (L3258Hi i).toQ - (L3258Cq i).toQ ≤ (L3258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3258Ctx : NLCtx L3258Cert :=
  mkCtx L3258Cert L3258Hlo L3258Hhi L3258Hwlo L3258Hwhi

/-- **The packed terminal accepts `L3258`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3258Term : pCheckTerm L3258W L3258Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3258TermPos : ∀ x ∈ L3258Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3258Ctx) L3258W_le L3258W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3258Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3258Shape pshapes_len)
    L3258Shape hpos hfoldPS L3258Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3258Bank {x : Fin 6 → ℝ} (hx : x ∈ L3258Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3258TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3259 -/

def L3259Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3259Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3259Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3259Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3259Cert : NLICert6 := mkRad2Cert L3259Lo L3259Hi L3259Cq L3259Wq

def L3259W : Fin 6 → PInt := rad2W L3259Cert

theorem L3259W_le : ∀ i, (L3259Cert.wq i).toQ ≤ (L3259W i).toQ := rad2W_le _

theorem L3259W_nonneg : ∀ i, 0 ≤ (L3259Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3259Wq i).toQ := by fin_cases i <;> norm_num [L3259Wq, QR.toQ]
  exact h

theorem L3259Shape : L3259Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3259Hlo : ∀ i, ((L3259Lo i).toQ : ℝ) ≤ ((L3259Cq i).toQ : ℝ) := by
  intro i
  have h : (L3259Lo i).toQ ≤ (L3259Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3259Hhi : ∀ i, ((L3259Cq i).toQ : ℝ) ≤ ((L3259Hi i).toQ : ℝ) := by
  intro i
  have h : (L3259Cq i).toQ ≤ (L3259Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3259Hwlo : ∀ i, ((L3259Cq i).toQ : ℝ) - ((L3259Lo i).toQ : ℝ) ≤ ((L3259Wq i).toQ : ℝ) := by
  intro i
  have h : (L3259Cq i).toQ - (L3259Lo i).toQ ≤ (L3259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3259Hwhi : ∀ i, ((L3259Hi i).toQ : ℝ) - ((L3259Cq i).toQ : ℝ) ≤ ((L3259Wq i).toQ : ℝ) := by
  intro i
  have h : (L3259Hi i).toQ - (L3259Cq i).toQ ≤ (L3259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3259Ctx : NLCtx L3259Cert :=
  mkCtx L3259Cert L3259Hlo L3259Hhi L3259Hwlo L3259Hwhi

/-- **The packed terminal accepts `L3259`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3259Term : pCheckTerm L3259W L3259Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3259TermPos : ∀ x ∈ L3259Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3259Ctx) L3259W_le L3259W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3259Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3259Shape pshapes_len)
    L3259Shape hpos hfoldPS L3259Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3259Bank {x : Fin 6 → ℝ} (hx : x ∈ L3259Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3259TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3260 -/

def L3260Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3260Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3260Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3260Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3260Cert : NLICert6 := mkRad2Cert L3260Lo L3260Hi L3260Cq L3260Wq

def L3260W : Fin 6 → PInt := rad2W L3260Cert

theorem L3260W_le : ∀ i, (L3260Cert.wq i).toQ ≤ (L3260W i).toQ := rad2W_le _

theorem L3260W_nonneg : ∀ i, 0 ≤ (L3260Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3260Wq i).toQ := by fin_cases i <;> norm_num [L3260Wq, QR.toQ]
  exact h

theorem L3260Shape : L3260Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3260Hlo : ∀ i, ((L3260Lo i).toQ : ℝ) ≤ ((L3260Cq i).toQ : ℝ) := by
  intro i
  have h : (L3260Lo i).toQ ≤ (L3260Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3260Hhi : ∀ i, ((L3260Cq i).toQ : ℝ) ≤ ((L3260Hi i).toQ : ℝ) := by
  intro i
  have h : (L3260Cq i).toQ ≤ (L3260Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3260Hwlo : ∀ i, ((L3260Cq i).toQ : ℝ) - ((L3260Lo i).toQ : ℝ) ≤ ((L3260Wq i).toQ : ℝ) := by
  intro i
  have h : (L3260Cq i).toQ - (L3260Lo i).toQ ≤ (L3260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3260Hwhi : ∀ i, ((L3260Hi i).toQ : ℝ) - ((L3260Cq i).toQ : ℝ) ≤ ((L3260Wq i).toQ : ℝ) := by
  intro i
  have h : (L3260Hi i).toQ - (L3260Cq i).toQ ≤ (L3260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3260Ctx : NLCtx L3260Cert :=
  mkCtx L3260Cert L3260Hlo L3260Hhi L3260Hwlo L3260Hwhi

/-- **The packed terminal accepts `L3260`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3260Term : pCheckTerm L3260W L3260Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3260TermPos : ∀ x ∈ L3260Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3260Ctx) L3260W_le L3260W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3260Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3260Shape pshapes_len)
    L3260Shape hpos hfoldPS L3260Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3260Bank {x : Fin 6 → ℝ} (hx : x ∈ L3260Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3260TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3261 -/

def L3261Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3261Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3261Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3261Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3261Cert : NLICert6 := mkRad2Cert L3261Lo L3261Hi L3261Cq L3261Wq

def L3261W : Fin 6 → PInt := rad2W L3261Cert

theorem L3261W_le : ∀ i, (L3261Cert.wq i).toQ ≤ (L3261W i).toQ := rad2W_le _

theorem L3261W_nonneg : ∀ i, 0 ≤ (L3261Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3261Wq i).toQ := by fin_cases i <;> norm_num [L3261Wq, QR.toQ]
  exact h

theorem L3261Shape : L3261Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3261Hlo : ∀ i, ((L3261Lo i).toQ : ℝ) ≤ ((L3261Cq i).toQ : ℝ) := by
  intro i
  have h : (L3261Lo i).toQ ≤ (L3261Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3261Hhi : ∀ i, ((L3261Cq i).toQ : ℝ) ≤ ((L3261Hi i).toQ : ℝ) := by
  intro i
  have h : (L3261Cq i).toQ ≤ (L3261Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3261Hwlo : ∀ i, ((L3261Cq i).toQ : ℝ) - ((L3261Lo i).toQ : ℝ) ≤ ((L3261Wq i).toQ : ℝ) := by
  intro i
  have h : (L3261Cq i).toQ - (L3261Lo i).toQ ≤ (L3261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3261Hwhi : ∀ i, ((L3261Hi i).toQ : ℝ) - ((L3261Cq i).toQ : ℝ) ≤ ((L3261Wq i).toQ : ℝ) := by
  intro i
  have h : (L3261Hi i).toQ - (L3261Cq i).toQ ≤ (L3261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3261Ctx : NLCtx L3261Cert :=
  mkCtx L3261Cert L3261Hlo L3261Hhi L3261Hwlo L3261Hwhi

/-- **The packed terminal accepts `L3261`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3261Term : pCheckTerm L3261W L3261Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3261TermPos : ∀ x ∈ L3261Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3261Ctx) L3261W_le L3261W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3261Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3261Shape pshapes_len)
    L3261Shape hpos hfoldPS L3261Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3261Bank {x : Fin 6 → ℝ} (hx : x ∈ L3261Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3261TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3262 -/

def L3262Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3262Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3262Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3262Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3262Cert : NLICert6 := mkRad2Cert L3262Lo L3262Hi L3262Cq L3262Wq

def L3262W : Fin 6 → PInt := rad2W L3262Cert

theorem L3262W_le : ∀ i, (L3262Cert.wq i).toQ ≤ (L3262W i).toQ := rad2W_le _

theorem L3262W_nonneg : ∀ i, 0 ≤ (L3262Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3262Wq i).toQ := by fin_cases i <;> norm_num [L3262Wq, QR.toQ]
  exact h

theorem L3262Shape : L3262Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3262Hlo : ∀ i, ((L3262Lo i).toQ : ℝ) ≤ ((L3262Cq i).toQ : ℝ) := by
  intro i
  have h : (L3262Lo i).toQ ≤ (L3262Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3262Hhi : ∀ i, ((L3262Cq i).toQ : ℝ) ≤ ((L3262Hi i).toQ : ℝ) := by
  intro i
  have h : (L3262Cq i).toQ ≤ (L3262Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3262Hwlo : ∀ i, ((L3262Cq i).toQ : ℝ) - ((L3262Lo i).toQ : ℝ) ≤ ((L3262Wq i).toQ : ℝ) := by
  intro i
  have h : (L3262Cq i).toQ - (L3262Lo i).toQ ≤ (L3262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3262Hwhi : ∀ i, ((L3262Hi i).toQ : ℝ) - ((L3262Cq i).toQ : ℝ) ≤ ((L3262Wq i).toQ : ℝ) := by
  intro i
  have h : (L3262Hi i).toQ - (L3262Cq i).toQ ≤ (L3262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3262Ctx : NLCtx L3262Cert :=
  mkCtx L3262Cert L3262Hlo L3262Hhi L3262Hwlo L3262Hwhi

/-- **The packed terminal accepts `L3262`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3262Term : pCheckTerm L3262W L3262Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3262TermPos : ∀ x ∈ L3262Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3262Ctx) L3262W_le L3262W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3262Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3262Shape pshapes_len)
    L3262Shape hpos hfoldPS L3262Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3262Bank {x : Fin 6 → ℝ} (hx : x ∈ L3262Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3262TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3263 -/

def L3263Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3263Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3263Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3263Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3263Cert : NLICert6 := mkRad2Cert L3263Lo L3263Hi L3263Cq L3263Wq

def L3263W : Fin 6 → PInt := rad2W L3263Cert

theorem L3263W_le : ∀ i, (L3263Cert.wq i).toQ ≤ (L3263W i).toQ := rad2W_le _

theorem L3263W_nonneg : ∀ i, 0 ≤ (L3263Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3263Wq i).toQ := by fin_cases i <;> norm_num [L3263Wq, QR.toQ]
  exact h

theorem L3263Shape : L3263Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3263Hlo : ∀ i, ((L3263Lo i).toQ : ℝ) ≤ ((L3263Cq i).toQ : ℝ) := by
  intro i
  have h : (L3263Lo i).toQ ≤ (L3263Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3263Hhi : ∀ i, ((L3263Cq i).toQ : ℝ) ≤ ((L3263Hi i).toQ : ℝ) := by
  intro i
  have h : (L3263Cq i).toQ ≤ (L3263Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3263Hwlo : ∀ i, ((L3263Cq i).toQ : ℝ) - ((L3263Lo i).toQ : ℝ) ≤ ((L3263Wq i).toQ : ℝ) := by
  intro i
  have h : (L3263Cq i).toQ - (L3263Lo i).toQ ≤ (L3263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3263Hwhi : ∀ i, ((L3263Hi i).toQ : ℝ) - ((L3263Cq i).toQ : ℝ) ≤ ((L3263Wq i).toQ : ℝ) := by
  intro i
  have h : (L3263Hi i).toQ - (L3263Cq i).toQ ≤ (L3263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3263Ctx : NLCtx L3263Cert :=
  mkCtx L3263Cert L3263Hlo L3263Hhi L3263Hwlo L3263Hwhi

/-- **The packed terminal accepts `L3263`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3263Term : pCheckTerm L3263W L3263Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3263TermPos : ∀ x ∈ L3263Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3263Ctx) L3263W_le L3263W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3263Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3263Shape pshapes_len)
    L3263Shape hpos hfoldPS L3263Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3263Bank {x : Fin 6 → ℝ} (hx : x ∈ L3263Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3263TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
