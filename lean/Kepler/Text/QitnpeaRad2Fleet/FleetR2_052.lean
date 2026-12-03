/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_052 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0832 -/

def L0832Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0832Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0832Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0832Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0832Cert : NLICert6 := mkRad2Cert L0832Lo L0832Hi L0832Cq L0832Wq

def L0832W : Fin 6 → PInt := rad2W L0832Cert

theorem L0832W_le : ∀ i, (L0832Cert.wq i).toQ ≤ (L0832W i).toQ := rad2W_le _

theorem L0832W_nonneg : ∀ i, 0 ≤ (L0832Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0832Wq i).toQ := by fin_cases i <;> norm_num [L0832Wq, QR.toQ]
  exact h

theorem L0832Shape : L0832Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0832Hlo : ∀ i, ((L0832Lo i).toQ : ℝ) ≤ ((L0832Cq i).toQ : ℝ) := by
  intro i
  have h : (L0832Lo i).toQ ≤ (L0832Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0832Hhi : ∀ i, ((L0832Cq i).toQ : ℝ) ≤ ((L0832Hi i).toQ : ℝ) := by
  intro i
  have h : (L0832Cq i).toQ ≤ (L0832Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0832Hwlo : ∀ i, ((L0832Cq i).toQ : ℝ) - ((L0832Lo i).toQ : ℝ) ≤ ((L0832Wq i).toQ : ℝ) := by
  intro i
  have h : (L0832Cq i).toQ - (L0832Lo i).toQ ≤ (L0832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0832Hwhi : ∀ i, ((L0832Hi i).toQ : ℝ) - ((L0832Cq i).toQ : ℝ) ≤ ((L0832Wq i).toQ : ℝ) := by
  intro i
  have h : (L0832Hi i).toQ - (L0832Cq i).toQ ≤ (L0832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0832Ctx : NLCtx L0832Cert :=
  mkCtx L0832Cert L0832Hlo L0832Hhi L0832Hwlo L0832Hwhi

/-- **The packed terminal accepts `L0832`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0832Term : pCheckTerm L0832W L0832Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0832TermPos : ∀ x ∈ L0832Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0832Ctx) L0832W_le L0832W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0832Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0832Shape pshapes_len)
    L0832Shape hpos hfoldPS L0832Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0832Bank {x : Fin 6 → ℝ} (hx : x ∈ L0832Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0832TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0833 -/

def L0833Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0833Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0833Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0833Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0833Cert : NLICert6 := mkRad2Cert L0833Lo L0833Hi L0833Cq L0833Wq

def L0833W : Fin 6 → PInt := rad2W L0833Cert

theorem L0833W_le : ∀ i, (L0833Cert.wq i).toQ ≤ (L0833W i).toQ := rad2W_le _

theorem L0833W_nonneg : ∀ i, 0 ≤ (L0833Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0833Wq i).toQ := by fin_cases i <;> norm_num [L0833Wq, QR.toQ]
  exact h

theorem L0833Shape : L0833Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0833Hlo : ∀ i, ((L0833Lo i).toQ : ℝ) ≤ ((L0833Cq i).toQ : ℝ) := by
  intro i
  have h : (L0833Lo i).toQ ≤ (L0833Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0833Hhi : ∀ i, ((L0833Cq i).toQ : ℝ) ≤ ((L0833Hi i).toQ : ℝ) := by
  intro i
  have h : (L0833Cq i).toQ ≤ (L0833Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0833Hwlo : ∀ i, ((L0833Cq i).toQ : ℝ) - ((L0833Lo i).toQ : ℝ) ≤ ((L0833Wq i).toQ : ℝ) := by
  intro i
  have h : (L0833Cq i).toQ - (L0833Lo i).toQ ≤ (L0833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0833Hwhi : ∀ i, ((L0833Hi i).toQ : ℝ) - ((L0833Cq i).toQ : ℝ) ≤ ((L0833Wq i).toQ : ℝ) := by
  intro i
  have h : (L0833Hi i).toQ - (L0833Cq i).toQ ≤ (L0833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0833Ctx : NLCtx L0833Cert :=
  mkCtx L0833Cert L0833Hlo L0833Hhi L0833Hwlo L0833Hwhi

/-- **The packed terminal accepts `L0833`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0833Term : pCheckTerm L0833W L0833Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0833TermPos : ∀ x ∈ L0833Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0833Ctx) L0833W_le L0833W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0833Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0833Shape pshapes_len)
    L0833Shape hpos hfoldPS L0833Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0833Bank {x : Fin 6 → ℝ} (hx : x ∈ L0833Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0833TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0834 -/

def L0834Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0834Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0834Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0834Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0834Cert : NLICert6 := mkRad2Cert L0834Lo L0834Hi L0834Cq L0834Wq

def L0834W : Fin 6 → PInt := rad2W L0834Cert

theorem L0834W_le : ∀ i, (L0834Cert.wq i).toQ ≤ (L0834W i).toQ := rad2W_le _

theorem L0834W_nonneg : ∀ i, 0 ≤ (L0834Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0834Wq i).toQ := by fin_cases i <;> norm_num [L0834Wq, QR.toQ]
  exact h

theorem L0834Shape : L0834Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0834Hlo : ∀ i, ((L0834Lo i).toQ : ℝ) ≤ ((L0834Cq i).toQ : ℝ) := by
  intro i
  have h : (L0834Lo i).toQ ≤ (L0834Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0834Hhi : ∀ i, ((L0834Cq i).toQ : ℝ) ≤ ((L0834Hi i).toQ : ℝ) := by
  intro i
  have h : (L0834Cq i).toQ ≤ (L0834Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0834Hwlo : ∀ i, ((L0834Cq i).toQ : ℝ) - ((L0834Lo i).toQ : ℝ) ≤ ((L0834Wq i).toQ : ℝ) := by
  intro i
  have h : (L0834Cq i).toQ - (L0834Lo i).toQ ≤ (L0834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0834Hwhi : ∀ i, ((L0834Hi i).toQ : ℝ) - ((L0834Cq i).toQ : ℝ) ≤ ((L0834Wq i).toQ : ℝ) := by
  intro i
  have h : (L0834Hi i).toQ - (L0834Cq i).toQ ≤ (L0834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0834Ctx : NLCtx L0834Cert :=
  mkCtx L0834Cert L0834Hlo L0834Hhi L0834Hwlo L0834Hwhi

/-- **The packed terminal accepts `L0834`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0834Term : pCheckTerm L0834W L0834Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0834TermPos : ∀ x ∈ L0834Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0834Ctx) L0834W_le L0834W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0834Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0834Shape pshapes_len)
    L0834Shape hpos hfoldPS L0834Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0834Bank {x : Fin 6 → ℝ} (hx : x ∈ L0834Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0834TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0835 -/

def L0835Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0835Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0835Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0835Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0835Cert : NLICert6 := mkRad2Cert L0835Lo L0835Hi L0835Cq L0835Wq

def L0835W : Fin 6 → PInt := rad2W L0835Cert

theorem L0835W_le : ∀ i, (L0835Cert.wq i).toQ ≤ (L0835W i).toQ := rad2W_le _

theorem L0835W_nonneg : ∀ i, 0 ≤ (L0835Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0835Wq i).toQ := by fin_cases i <;> norm_num [L0835Wq, QR.toQ]
  exact h

theorem L0835Shape : L0835Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0835Hlo : ∀ i, ((L0835Lo i).toQ : ℝ) ≤ ((L0835Cq i).toQ : ℝ) := by
  intro i
  have h : (L0835Lo i).toQ ≤ (L0835Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0835Hhi : ∀ i, ((L0835Cq i).toQ : ℝ) ≤ ((L0835Hi i).toQ : ℝ) := by
  intro i
  have h : (L0835Cq i).toQ ≤ (L0835Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0835Hwlo : ∀ i, ((L0835Cq i).toQ : ℝ) - ((L0835Lo i).toQ : ℝ) ≤ ((L0835Wq i).toQ : ℝ) := by
  intro i
  have h : (L0835Cq i).toQ - (L0835Lo i).toQ ≤ (L0835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0835Hwhi : ∀ i, ((L0835Hi i).toQ : ℝ) - ((L0835Cq i).toQ : ℝ) ≤ ((L0835Wq i).toQ : ℝ) := by
  intro i
  have h : (L0835Hi i).toQ - (L0835Cq i).toQ ≤ (L0835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0835Ctx : NLCtx L0835Cert :=
  mkCtx L0835Cert L0835Hlo L0835Hhi L0835Hwlo L0835Hwhi

/-- **The packed terminal accepts `L0835`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0835Term : pCheckTerm L0835W L0835Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0835TermPos : ∀ x ∈ L0835Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0835Ctx) L0835W_le L0835W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0835Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0835Shape pshapes_len)
    L0835Shape hpos hfoldPS L0835Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0835Bank {x : Fin 6 → ℝ} (hx : x ∈ L0835Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0835TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0836 -/

def L0836Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0836Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0836Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0836Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0836Cert : NLICert6 := mkRad2Cert L0836Lo L0836Hi L0836Cq L0836Wq

def L0836W : Fin 6 → PInt := rad2W L0836Cert

theorem L0836W_le : ∀ i, (L0836Cert.wq i).toQ ≤ (L0836W i).toQ := rad2W_le _

theorem L0836W_nonneg : ∀ i, 0 ≤ (L0836Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0836Wq i).toQ := by fin_cases i <;> norm_num [L0836Wq, QR.toQ]
  exact h

theorem L0836Shape : L0836Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0836Hlo : ∀ i, ((L0836Lo i).toQ : ℝ) ≤ ((L0836Cq i).toQ : ℝ) := by
  intro i
  have h : (L0836Lo i).toQ ≤ (L0836Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0836Hhi : ∀ i, ((L0836Cq i).toQ : ℝ) ≤ ((L0836Hi i).toQ : ℝ) := by
  intro i
  have h : (L0836Cq i).toQ ≤ (L0836Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0836Hwlo : ∀ i, ((L0836Cq i).toQ : ℝ) - ((L0836Lo i).toQ : ℝ) ≤ ((L0836Wq i).toQ : ℝ) := by
  intro i
  have h : (L0836Cq i).toQ - (L0836Lo i).toQ ≤ (L0836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0836Hwhi : ∀ i, ((L0836Hi i).toQ : ℝ) - ((L0836Cq i).toQ : ℝ) ≤ ((L0836Wq i).toQ : ℝ) := by
  intro i
  have h : (L0836Hi i).toQ - (L0836Cq i).toQ ≤ (L0836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0836Ctx : NLCtx L0836Cert :=
  mkCtx L0836Cert L0836Hlo L0836Hhi L0836Hwlo L0836Hwhi

/-- **The packed terminal accepts `L0836`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0836Term : pCheckTerm L0836W L0836Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0836TermPos : ∀ x ∈ L0836Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0836Ctx) L0836W_le L0836W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0836Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0836Shape pshapes_len)
    L0836Shape hpos hfoldPS L0836Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0836Bank {x : Fin 6 → ℝ} (hx : x ∈ L0836Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0836TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0837 -/

def L0837Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0837Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0837Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0837Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0837Cert : NLICert6 := mkRad2Cert L0837Lo L0837Hi L0837Cq L0837Wq

def L0837W : Fin 6 → PInt := rad2W L0837Cert

theorem L0837W_le : ∀ i, (L0837Cert.wq i).toQ ≤ (L0837W i).toQ := rad2W_le _

theorem L0837W_nonneg : ∀ i, 0 ≤ (L0837Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0837Wq i).toQ := by fin_cases i <;> norm_num [L0837Wq, QR.toQ]
  exact h

theorem L0837Shape : L0837Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0837Hlo : ∀ i, ((L0837Lo i).toQ : ℝ) ≤ ((L0837Cq i).toQ : ℝ) := by
  intro i
  have h : (L0837Lo i).toQ ≤ (L0837Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0837Hhi : ∀ i, ((L0837Cq i).toQ : ℝ) ≤ ((L0837Hi i).toQ : ℝ) := by
  intro i
  have h : (L0837Cq i).toQ ≤ (L0837Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0837Hwlo : ∀ i, ((L0837Cq i).toQ : ℝ) - ((L0837Lo i).toQ : ℝ) ≤ ((L0837Wq i).toQ : ℝ) := by
  intro i
  have h : (L0837Cq i).toQ - (L0837Lo i).toQ ≤ (L0837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0837Hwhi : ∀ i, ((L0837Hi i).toQ : ℝ) - ((L0837Cq i).toQ : ℝ) ≤ ((L0837Wq i).toQ : ℝ) := by
  intro i
  have h : (L0837Hi i).toQ - (L0837Cq i).toQ ≤ (L0837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0837Ctx : NLCtx L0837Cert :=
  mkCtx L0837Cert L0837Hlo L0837Hhi L0837Hwlo L0837Hwhi

/-- **The packed terminal accepts `L0837`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0837Term : pCheckTerm L0837W L0837Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0837TermPos : ∀ x ∈ L0837Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0837Ctx) L0837W_le L0837W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0837Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0837Shape pshapes_len)
    L0837Shape hpos hfoldPS L0837Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0837Bank {x : Fin 6 → ℝ} (hx : x ∈ L0837Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0837TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0838 -/

def L0838Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0838Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0838Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0838Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0838Cert : NLICert6 := mkRad2Cert L0838Lo L0838Hi L0838Cq L0838Wq

def L0838W : Fin 6 → PInt := rad2W L0838Cert

theorem L0838W_le : ∀ i, (L0838Cert.wq i).toQ ≤ (L0838W i).toQ := rad2W_le _

theorem L0838W_nonneg : ∀ i, 0 ≤ (L0838Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0838Wq i).toQ := by fin_cases i <;> norm_num [L0838Wq, QR.toQ]
  exact h

theorem L0838Shape : L0838Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0838Hlo : ∀ i, ((L0838Lo i).toQ : ℝ) ≤ ((L0838Cq i).toQ : ℝ) := by
  intro i
  have h : (L0838Lo i).toQ ≤ (L0838Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0838Hhi : ∀ i, ((L0838Cq i).toQ : ℝ) ≤ ((L0838Hi i).toQ : ℝ) := by
  intro i
  have h : (L0838Cq i).toQ ≤ (L0838Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0838Hwlo : ∀ i, ((L0838Cq i).toQ : ℝ) - ((L0838Lo i).toQ : ℝ) ≤ ((L0838Wq i).toQ : ℝ) := by
  intro i
  have h : (L0838Cq i).toQ - (L0838Lo i).toQ ≤ (L0838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0838Hwhi : ∀ i, ((L0838Hi i).toQ : ℝ) - ((L0838Cq i).toQ : ℝ) ≤ ((L0838Wq i).toQ : ℝ) := by
  intro i
  have h : (L0838Hi i).toQ - (L0838Cq i).toQ ≤ (L0838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0838Ctx : NLCtx L0838Cert :=
  mkCtx L0838Cert L0838Hlo L0838Hhi L0838Hwlo L0838Hwhi

/-- **The packed terminal accepts `L0838`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0838Term : pCheckTerm L0838W L0838Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0838TermPos : ∀ x ∈ L0838Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0838Ctx) L0838W_le L0838W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0838Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0838Shape pshapes_len)
    L0838Shape hpos hfoldPS L0838Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0838Bank {x : Fin 6 → ℝ} (hx : x ∈ L0838Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0838TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0839 -/

def L0839Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0839Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0839Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0839Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0839Cert : NLICert6 := mkRad2Cert L0839Lo L0839Hi L0839Cq L0839Wq

def L0839W : Fin 6 → PInt := rad2W L0839Cert

theorem L0839W_le : ∀ i, (L0839Cert.wq i).toQ ≤ (L0839W i).toQ := rad2W_le _

theorem L0839W_nonneg : ∀ i, 0 ≤ (L0839Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0839Wq i).toQ := by fin_cases i <;> norm_num [L0839Wq, QR.toQ]
  exact h

theorem L0839Shape : L0839Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0839Hlo : ∀ i, ((L0839Lo i).toQ : ℝ) ≤ ((L0839Cq i).toQ : ℝ) := by
  intro i
  have h : (L0839Lo i).toQ ≤ (L0839Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0839Hhi : ∀ i, ((L0839Cq i).toQ : ℝ) ≤ ((L0839Hi i).toQ : ℝ) := by
  intro i
  have h : (L0839Cq i).toQ ≤ (L0839Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0839Hwlo : ∀ i, ((L0839Cq i).toQ : ℝ) - ((L0839Lo i).toQ : ℝ) ≤ ((L0839Wq i).toQ : ℝ) := by
  intro i
  have h : (L0839Cq i).toQ - (L0839Lo i).toQ ≤ (L0839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0839Hwhi : ∀ i, ((L0839Hi i).toQ : ℝ) - ((L0839Cq i).toQ : ℝ) ≤ ((L0839Wq i).toQ : ℝ) := by
  intro i
  have h : (L0839Hi i).toQ - (L0839Cq i).toQ ≤ (L0839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0839Ctx : NLCtx L0839Cert :=
  mkCtx L0839Cert L0839Hlo L0839Hhi L0839Hwlo L0839Hwhi

/-- **The packed terminal accepts `L0839`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0839Term : pCheckTerm L0839W L0839Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0839TermPos : ∀ x ∈ L0839Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0839Ctx) L0839W_le L0839W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0839Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0839Shape pshapes_len)
    L0839Shape hpos hfoldPS L0839Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0839Bank {x : Fin 6 → ℝ} (hx : x ∈ L0839Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0839TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0840 -/

def L0840Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0840Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0840Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0840Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0840Cert : NLICert6 := mkRad2Cert L0840Lo L0840Hi L0840Cq L0840Wq

def L0840W : Fin 6 → PInt := rad2W L0840Cert

theorem L0840W_le : ∀ i, (L0840Cert.wq i).toQ ≤ (L0840W i).toQ := rad2W_le _

theorem L0840W_nonneg : ∀ i, 0 ≤ (L0840Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0840Wq i).toQ := by fin_cases i <;> norm_num [L0840Wq, QR.toQ]
  exact h

theorem L0840Shape : L0840Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0840Hlo : ∀ i, ((L0840Lo i).toQ : ℝ) ≤ ((L0840Cq i).toQ : ℝ) := by
  intro i
  have h : (L0840Lo i).toQ ≤ (L0840Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0840Hhi : ∀ i, ((L0840Cq i).toQ : ℝ) ≤ ((L0840Hi i).toQ : ℝ) := by
  intro i
  have h : (L0840Cq i).toQ ≤ (L0840Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0840Hwlo : ∀ i, ((L0840Cq i).toQ : ℝ) - ((L0840Lo i).toQ : ℝ) ≤ ((L0840Wq i).toQ : ℝ) := by
  intro i
  have h : (L0840Cq i).toQ - (L0840Lo i).toQ ≤ (L0840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0840Hwhi : ∀ i, ((L0840Hi i).toQ : ℝ) - ((L0840Cq i).toQ : ℝ) ≤ ((L0840Wq i).toQ : ℝ) := by
  intro i
  have h : (L0840Hi i).toQ - (L0840Cq i).toQ ≤ (L0840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0840Ctx : NLCtx L0840Cert :=
  mkCtx L0840Cert L0840Hlo L0840Hhi L0840Hwlo L0840Hwhi

/-- **The packed terminal accepts `L0840`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0840Term : pCheckTerm L0840W L0840Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0840TermPos : ∀ x ∈ L0840Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0840Ctx) L0840W_le L0840W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0840Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0840Shape pshapes_len)
    L0840Shape hpos hfoldPS L0840Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0840Bank {x : Fin 6 → ℝ} (hx : x ∈ L0840Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0840TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0841 -/

def L0841Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0841Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0841Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0841Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0841Cert : NLICert6 := mkRad2Cert L0841Lo L0841Hi L0841Cq L0841Wq

def L0841W : Fin 6 → PInt := rad2W L0841Cert

theorem L0841W_le : ∀ i, (L0841Cert.wq i).toQ ≤ (L0841W i).toQ := rad2W_le _

theorem L0841W_nonneg : ∀ i, 0 ≤ (L0841Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0841Wq i).toQ := by fin_cases i <;> norm_num [L0841Wq, QR.toQ]
  exact h

theorem L0841Shape : L0841Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0841Hlo : ∀ i, ((L0841Lo i).toQ : ℝ) ≤ ((L0841Cq i).toQ : ℝ) := by
  intro i
  have h : (L0841Lo i).toQ ≤ (L0841Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0841Hhi : ∀ i, ((L0841Cq i).toQ : ℝ) ≤ ((L0841Hi i).toQ : ℝ) := by
  intro i
  have h : (L0841Cq i).toQ ≤ (L0841Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0841Hwlo : ∀ i, ((L0841Cq i).toQ : ℝ) - ((L0841Lo i).toQ : ℝ) ≤ ((L0841Wq i).toQ : ℝ) := by
  intro i
  have h : (L0841Cq i).toQ - (L0841Lo i).toQ ≤ (L0841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0841Hwhi : ∀ i, ((L0841Hi i).toQ : ℝ) - ((L0841Cq i).toQ : ℝ) ≤ ((L0841Wq i).toQ : ℝ) := by
  intro i
  have h : (L0841Hi i).toQ - (L0841Cq i).toQ ≤ (L0841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0841Ctx : NLCtx L0841Cert :=
  mkCtx L0841Cert L0841Hlo L0841Hhi L0841Hwlo L0841Hwhi

/-- **The packed terminal accepts `L0841`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0841Term : pCheckTerm L0841W L0841Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0841TermPos : ∀ x ∈ L0841Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0841Ctx) L0841W_le L0841W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0841Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0841Shape pshapes_len)
    L0841Shape hpos hfoldPS L0841Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0841Bank {x : Fin 6 → ℝ} (hx : x ∈ L0841Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0841TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0842 -/

def L0842Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0842Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0842Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0842Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0842Cert : NLICert6 := mkRad2Cert L0842Lo L0842Hi L0842Cq L0842Wq

def L0842W : Fin 6 → PInt := rad2W L0842Cert

theorem L0842W_le : ∀ i, (L0842Cert.wq i).toQ ≤ (L0842W i).toQ := rad2W_le _

theorem L0842W_nonneg : ∀ i, 0 ≤ (L0842Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0842Wq i).toQ := by fin_cases i <;> norm_num [L0842Wq, QR.toQ]
  exact h

theorem L0842Shape : L0842Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0842Hlo : ∀ i, ((L0842Lo i).toQ : ℝ) ≤ ((L0842Cq i).toQ : ℝ) := by
  intro i
  have h : (L0842Lo i).toQ ≤ (L0842Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0842Hhi : ∀ i, ((L0842Cq i).toQ : ℝ) ≤ ((L0842Hi i).toQ : ℝ) := by
  intro i
  have h : (L0842Cq i).toQ ≤ (L0842Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0842Hwlo : ∀ i, ((L0842Cq i).toQ : ℝ) - ((L0842Lo i).toQ : ℝ) ≤ ((L0842Wq i).toQ : ℝ) := by
  intro i
  have h : (L0842Cq i).toQ - (L0842Lo i).toQ ≤ (L0842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0842Hwhi : ∀ i, ((L0842Hi i).toQ : ℝ) - ((L0842Cq i).toQ : ℝ) ≤ ((L0842Wq i).toQ : ℝ) := by
  intro i
  have h : (L0842Hi i).toQ - (L0842Cq i).toQ ≤ (L0842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0842Ctx : NLCtx L0842Cert :=
  mkCtx L0842Cert L0842Hlo L0842Hhi L0842Hwlo L0842Hwhi

/-- **The packed terminal accepts `L0842`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0842Term : pCheckTerm L0842W L0842Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0842TermPos : ∀ x ∈ L0842Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0842Ctx) L0842W_le L0842W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0842Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0842Shape pshapes_len)
    L0842Shape hpos hfoldPS L0842Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0842Bank {x : Fin 6 → ℝ} (hx : x ∈ L0842Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0842TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0843 -/

def L0843Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0843Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0843Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0843Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0843Cert : NLICert6 := mkRad2Cert L0843Lo L0843Hi L0843Cq L0843Wq

def L0843W : Fin 6 → PInt := rad2W L0843Cert

theorem L0843W_le : ∀ i, (L0843Cert.wq i).toQ ≤ (L0843W i).toQ := rad2W_le _

theorem L0843W_nonneg : ∀ i, 0 ≤ (L0843Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0843Wq i).toQ := by fin_cases i <;> norm_num [L0843Wq, QR.toQ]
  exact h

theorem L0843Shape : L0843Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0843Hlo : ∀ i, ((L0843Lo i).toQ : ℝ) ≤ ((L0843Cq i).toQ : ℝ) := by
  intro i
  have h : (L0843Lo i).toQ ≤ (L0843Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0843Hhi : ∀ i, ((L0843Cq i).toQ : ℝ) ≤ ((L0843Hi i).toQ : ℝ) := by
  intro i
  have h : (L0843Cq i).toQ ≤ (L0843Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0843Hwlo : ∀ i, ((L0843Cq i).toQ : ℝ) - ((L0843Lo i).toQ : ℝ) ≤ ((L0843Wq i).toQ : ℝ) := by
  intro i
  have h : (L0843Cq i).toQ - (L0843Lo i).toQ ≤ (L0843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0843Hwhi : ∀ i, ((L0843Hi i).toQ : ℝ) - ((L0843Cq i).toQ : ℝ) ≤ ((L0843Wq i).toQ : ℝ) := by
  intro i
  have h : (L0843Hi i).toQ - (L0843Cq i).toQ ≤ (L0843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0843Ctx : NLCtx L0843Cert :=
  mkCtx L0843Cert L0843Hlo L0843Hhi L0843Hwlo L0843Hwhi

/-- **The packed terminal accepts `L0843`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0843Term : pCheckTerm L0843W L0843Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0843TermPos : ∀ x ∈ L0843Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0843Ctx) L0843W_le L0843W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0843Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0843Shape pshapes_len)
    L0843Shape hpos hfoldPS L0843Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0843Bank {x : Fin 6 → ℝ} (hx : x ∈ L0843Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0843TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0844 -/

def L0844Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0844Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0844Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0844Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0844Cert : NLICert6 := mkRad2Cert L0844Lo L0844Hi L0844Cq L0844Wq

def L0844W : Fin 6 → PInt := rad2W L0844Cert

theorem L0844W_le : ∀ i, (L0844Cert.wq i).toQ ≤ (L0844W i).toQ := rad2W_le _

theorem L0844W_nonneg : ∀ i, 0 ≤ (L0844Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0844Wq i).toQ := by fin_cases i <;> norm_num [L0844Wq, QR.toQ]
  exact h

theorem L0844Shape : L0844Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0844Hlo : ∀ i, ((L0844Lo i).toQ : ℝ) ≤ ((L0844Cq i).toQ : ℝ) := by
  intro i
  have h : (L0844Lo i).toQ ≤ (L0844Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0844Hhi : ∀ i, ((L0844Cq i).toQ : ℝ) ≤ ((L0844Hi i).toQ : ℝ) := by
  intro i
  have h : (L0844Cq i).toQ ≤ (L0844Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0844Hwlo : ∀ i, ((L0844Cq i).toQ : ℝ) - ((L0844Lo i).toQ : ℝ) ≤ ((L0844Wq i).toQ : ℝ) := by
  intro i
  have h : (L0844Cq i).toQ - (L0844Lo i).toQ ≤ (L0844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0844Hwhi : ∀ i, ((L0844Hi i).toQ : ℝ) - ((L0844Cq i).toQ : ℝ) ≤ ((L0844Wq i).toQ : ℝ) := by
  intro i
  have h : (L0844Hi i).toQ - (L0844Cq i).toQ ≤ (L0844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0844Ctx : NLCtx L0844Cert :=
  mkCtx L0844Cert L0844Hlo L0844Hhi L0844Hwlo L0844Hwhi

/-- **The packed terminal accepts `L0844`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0844Term : pCheckTerm L0844W L0844Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0844TermPos : ∀ x ∈ L0844Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0844Ctx) L0844W_le L0844W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0844Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0844Shape pshapes_len)
    L0844Shape hpos hfoldPS L0844Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0844Bank {x : Fin 6 → ℝ} (hx : x ∈ L0844Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0844TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0845 -/

def L0845Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0845Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0845Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0845Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0845Cert : NLICert6 := mkRad2Cert L0845Lo L0845Hi L0845Cq L0845Wq

def L0845W : Fin 6 → PInt := rad2W L0845Cert

theorem L0845W_le : ∀ i, (L0845Cert.wq i).toQ ≤ (L0845W i).toQ := rad2W_le _

theorem L0845W_nonneg : ∀ i, 0 ≤ (L0845Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0845Wq i).toQ := by fin_cases i <;> norm_num [L0845Wq, QR.toQ]
  exact h

theorem L0845Shape : L0845Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0845Hlo : ∀ i, ((L0845Lo i).toQ : ℝ) ≤ ((L0845Cq i).toQ : ℝ) := by
  intro i
  have h : (L0845Lo i).toQ ≤ (L0845Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0845Hhi : ∀ i, ((L0845Cq i).toQ : ℝ) ≤ ((L0845Hi i).toQ : ℝ) := by
  intro i
  have h : (L0845Cq i).toQ ≤ (L0845Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0845Hwlo : ∀ i, ((L0845Cq i).toQ : ℝ) - ((L0845Lo i).toQ : ℝ) ≤ ((L0845Wq i).toQ : ℝ) := by
  intro i
  have h : (L0845Cq i).toQ - (L0845Lo i).toQ ≤ (L0845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0845Hwhi : ∀ i, ((L0845Hi i).toQ : ℝ) - ((L0845Cq i).toQ : ℝ) ≤ ((L0845Wq i).toQ : ℝ) := by
  intro i
  have h : (L0845Hi i).toQ - (L0845Cq i).toQ ≤ (L0845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0845Ctx : NLCtx L0845Cert :=
  mkCtx L0845Cert L0845Hlo L0845Hhi L0845Hwlo L0845Hwhi

/-- **The packed terminal accepts `L0845`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0845Term : pCheckTerm L0845W L0845Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0845TermPos : ∀ x ∈ L0845Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0845Ctx) L0845W_le L0845W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0845Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0845Shape pshapes_len)
    L0845Shape hpos hfoldPS L0845Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0845Bank {x : Fin 6 → ℝ} (hx : x ∈ L0845Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0845TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0846 -/

def L0846Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0846Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0846Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0846Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0846Cert : NLICert6 := mkRad2Cert L0846Lo L0846Hi L0846Cq L0846Wq

def L0846W : Fin 6 → PInt := rad2W L0846Cert

theorem L0846W_le : ∀ i, (L0846Cert.wq i).toQ ≤ (L0846W i).toQ := rad2W_le _

theorem L0846W_nonneg : ∀ i, 0 ≤ (L0846Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0846Wq i).toQ := by fin_cases i <;> norm_num [L0846Wq, QR.toQ]
  exact h

theorem L0846Shape : L0846Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0846Hlo : ∀ i, ((L0846Lo i).toQ : ℝ) ≤ ((L0846Cq i).toQ : ℝ) := by
  intro i
  have h : (L0846Lo i).toQ ≤ (L0846Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0846Hhi : ∀ i, ((L0846Cq i).toQ : ℝ) ≤ ((L0846Hi i).toQ : ℝ) := by
  intro i
  have h : (L0846Cq i).toQ ≤ (L0846Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0846Hwlo : ∀ i, ((L0846Cq i).toQ : ℝ) - ((L0846Lo i).toQ : ℝ) ≤ ((L0846Wq i).toQ : ℝ) := by
  intro i
  have h : (L0846Cq i).toQ - (L0846Lo i).toQ ≤ (L0846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0846Hwhi : ∀ i, ((L0846Hi i).toQ : ℝ) - ((L0846Cq i).toQ : ℝ) ≤ ((L0846Wq i).toQ : ℝ) := by
  intro i
  have h : (L0846Hi i).toQ - (L0846Cq i).toQ ≤ (L0846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0846Ctx : NLCtx L0846Cert :=
  mkCtx L0846Cert L0846Hlo L0846Hhi L0846Hwlo L0846Hwhi

/-- **The packed terminal accepts `L0846`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0846Term : pCheckTerm L0846W L0846Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0846TermPos : ∀ x ∈ L0846Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0846Ctx) L0846W_le L0846W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0846Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0846Shape pshapes_len)
    L0846Shape hpos hfoldPS L0846Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0846Bank {x : Fin 6 → ℝ} (hx : x ∈ L0846Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0846TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0847 -/

def L0847Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0847Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0847Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0847Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0847Cert : NLICert6 := mkRad2Cert L0847Lo L0847Hi L0847Cq L0847Wq

def L0847W : Fin 6 → PInt := rad2W L0847Cert

theorem L0847W_le : ∀ i, (L0847Cert.wq i).toQ ≤ (L0847W i).toQ := rad2W_le _

theorem L0847W_nonneg : ∀ i, 0 ≤ (L0847Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0847Wq i).toQ := by fin_cases i <;> norm_num [L0847Wq, QR.toQ]
  exact h

theorem L0847Shape : L0847Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0847Hlo : ∀ i, ((L0847Lo i).toQ : ℝ) ≤ ((L0847Cq i).toQ : ℝ) := by
  intro i
  have h : (L0847Lo i).toQ ≤ (L0847Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0847Hhi : ∀ i, ((L0847Cq i).toQ : ℝ) ≤ ((L0847Hi i).toQ : ℝ) := by
  intro i
  have h : (L0847Cq i).toQ ≤ (L0847Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0847Hwlo : ∀ i, ((L0847Cq i).toQ : ℝ) - ((L0847Lo i).toQ : ℝ) ≤ ((L0847Wq i).toQ : ℝ) := by
  intro i
  have h : (L0847Cq i).toQ - (L0847Lo i).toQ ≤ (L0847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0847Hwhi : ∀ i, ((L0847Hi i).toQ : ℝ) - ((L0847Cq i).toQ : ℝ) ≤ ((L0847Wq i).toQ : ℝ) := by
  intro i
  have h : (L0847Hi i).toQ - (L0847Cq i).toQ ≤ (L0847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0847Ctx : NLCtx L0847Cert :=
  mkCtx L0847Cert L0847Hlo L0847Hhi L0847Hwlo L0847Hwhi

/-- **The packed terminal accepts `L0847`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0847Term : pCheckTerm L0847W L0847Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0847TermPos : ∀ x ∈ L0847Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0847Ctx) L0847W_le L0847W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0847Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0847Shape pshapes_len)
    L0847Shape hpos hfoldPS L0847Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0847Bank {x : Fin 6 → ℝ} (hx : x ∈ L0847Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0847TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
