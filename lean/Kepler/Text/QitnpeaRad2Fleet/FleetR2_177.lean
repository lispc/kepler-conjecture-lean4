/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_177 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2832 -/

def L2832Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2832Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2832Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2832Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2832Cert : NLICert6 := mkRad2Cert L2832Lo L2832Hi L2832Cq L2832Wq

def L2832W : Fin 6 → PInt := rad2W L2832Cert

theorem L2832W_le : ∀ i, (L2832Cert.wq i).toQ ≤ (L2832W i).toQ := rad2W_le _

theorem L2832W_nonneg : ∀ i, 0 ≤ (L2832Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2832Wq i).toQ := by fin_cases i <;> norm_num [L2832Wq, QR.toQ]
  exact h

theorem L2832Shape : L2832Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2832Hlo : ∀ i, ((L2832Lo i).toQ : ℝ) ≤ ((L2832Cq i).toQ : ℝ) := by
  intro i
  have h : (L2832Lo i).toQ ≤ (L2832Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2832Hhi : ∀ i, ((L2832Cq i).toQ : ℝ) ≤ ((L2832Hi i).toQ : ℝ) := by
  intro i
  have h : (L2832Cq i).toQ ≤ (L2832Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2832Hwlo : ∀ i, ((L2832Cq i).toQ : ℝ) - ((L2832Lo i).toQ : ℝ) ≤ ((L2832Wq i).toQ : ℝ) := by
  intro i
  have h : (L2832Cq i).toQ - (L2832Lo i).toQ ≤ (L2832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2832Hwhi : ∀ i, ((L2832Hi i).toQ : ℝ) - ((L2832Cq i).toQ : ℝ) ≤ ((L2832Wq i).toQ : ℝ) := by
  intro i
  have h : (L2832Hi i).toQ - (L2832Cq i).toQ ≤ (L2832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2832Ctx : NLCtx L2832Cert :=
  mkCtx L2832Cert L2832Hlo L2832Hhi L2832Hwlo L2832Hwhi

/-- **The packed terminal accepts `L2832`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2832Term : pCheckTerm L2832W L2832Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2832TermPos : ∀ x ∈ L2832Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2832Ctx) L2832W_le L2832W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2832Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2832Shape pshapes_len)
    L2832Shape hpos hfoldPS L2832Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2832Bank {x : Fin 6 → ℝ} (hx : x ∈ L2832Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2832TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2833 -/

def L2833Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2833Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2833Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2833Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2833Cert : NLICert6 := mkRad2Cert L2833Lo L2833Hi L2833Cq L2833Wq

def L2833W : Fin 6 → PInt := rad2W L2833Cert

theorem L2833W_le : ∀ i, (L2833Cert.wq i).toQ ≤ (L2833W i).toQ := rad2W_le _

theorem L2833W_nonneg : ∀ i, 0 ≤ (L2833Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2833Wq i).toQ := by fin_cases i <;> norm_num [L2833Wq, QR.toQ]
  exact h

theorem L2833Shape : L2833Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2833Hlo : ∀ i, ((L2833Lo i).toQ : ℝ) ≤ ((L2833Cq i).toQ : ℝ) := by
  intro i
  have h : (L2833Lo i).toQ ≤ (L2833Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2833Hhi : ∀ i, ((L2833Cq i).toQ : ℝ) ≤ ((L2833Hi i).toQ : ℝ) := by
  intro i
  have h : (L2833Cq i).toQ ≤ (L2833Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2833Hwlo : ∀ i, ((L2833Cq i).toQ : ℝ) - ((L2833Lo i).toQ : ℝ) ≤ ((L2833Wq i).toQ : ℝ) := by
  intro i
  have h : (L2833Cq i).toQ - (L2833Lo i).toQ ≤ (L2833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2833Hwhi : ∀ i, ((L2833Hi i).toQ : ℝ) - ((L2833Cq i).toQ : ℝ) ≤ ((L2833Wq i).toQ : ℝ) := by
  intro i
  have h : (L2833Hi i).toQ - (L2833Cq i).toQ ≤ (L2833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2833Ctx : NLCtx L2833Cert :=
  mkCtx L2833Cert L2833Hlo L2833Hhi L2833Hwlo L2833Hwhi

/-- **The packed terminal accepts `L2833`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2833Term : pCheckTerm L2833W L2833Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2833TermPos : ∀ x ∈ L2833Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2833Ctx) L2833W_le L2833W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2833Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2833Shape pshapes_len)
    L2833Shape hpos hfoldPS L2833Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2833Bank {x : Fin 6 → ℝ} (hx : x ∈ L2833Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2833TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2834 -/

def L2834Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2834Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2834Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2834Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2834Cert : NLICert6 := mkRad2Cert L2834Lo L2834Hi L2834Cq L2834Wq

def L2834W : Fin 6 → PInt := rad2W L2834Cert

theorem L2834W_le : ∀ i, (L2834Cert.wq i).toQ ≤ (L2834W i).toQ := rad2W_le _

theorem L2834W_nonneg : ∀ i, 0 ≤ (L2834Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2834Wq i).toQ := by fin_cases i <;> norm_num [L2834Wq, QR.toQ]
  exact h

theorem L2834Shape : L2834Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2834Hlo : ∀ i, ((L2834Lo i).toQ : ℝ) ≤ ((L2834Cq i).toQ : ℝ) := by
  intro i
  have h : (L2834Lo i).toQ ≤ (L2834Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2834Hhi : ∀ i, ((L2834Cq i).toQ : ℝ) ≤ ((L2834Hi i).toQ : ℝ) := by
  intro i
  have h : (L2834Cq i).toQ ≤ (L2834Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2834Hwlo : ∀ i, ((L2834Cq i).toQ : ℝ) - ((L2834Lo i).toQ : ℝ) ≤ ((L2834Wq i).toQ : ℝ) := by
  intro i
  have h : (L2834Cq i).toQ - (L2834Lo i).toQ ≤ (L2834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2834Hwhi : ∀ i, ((L2834Hi i).toQ : ℝ) - ((L2834Cq i).toQ : ℝ) ≤ ((L2834Wq i).toQ : ℝ) := by
  intro i
  have h : (L2834Hi i).toQ - (L2834Cq i).toQ ≤ (L2834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2834Ctx : NLCtx L2834Cert :=
  mkCtx L2834Cert L2834Hlo L2834Hhi L2834Hwlo L2834Hwhi

/-- **The packed terminal accepts `L2834`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2834Term : pCheckTerm L2834W L2834Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2834TermPos : ∀ x ∈ L2834Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2834Ctx) L2834W_le L2834W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2834Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2834Shape pshapes_len)
    L2834Shape hpos hfoldPS L2834Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2834Bank {x : Fin 6 → ℝ} (hx : x ∈ L2834Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2834TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2835 -/

def L2835Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2835Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2835Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2835Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2835Cert : NLICert6 := mkRad2Cert L2835Lo L2835Hi L2835Cq L2835Wq

def L2835W : Fin 6 → PInt := rad2W L2835Cert

theorem L2835W_le : ∀ i, (L2835Cert.wq i).toQ ≤ (L2835W i).toQ := rad2W_le _

theorem L2835W_nonneg : ∀ i, 0 ≤ (L2835Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2835Wq i).toQ := by fin_cases i <;> norm_num [L2835Wq, QR.toQ]
  exact h

theorem L2835Shape : L2835Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2835Hlo : ∀ i, ((L2835Lo i).toQ : ℝ) ≤ ((L2835Cq i).toQ : ℝ) := by
  intro i
  have h : (L2835Lo i).toQ ≤ (L2835Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2835Hhi : ∀ i, ((L2835Cq i).toQ : ℝ) ≤ ((L2835Hi i).toQ : ℝ) := by
  intro i
  have h : (L2835Cq i).toQ ≤ (L2835Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2835Hwlo : ∀ i, ((L2835Cq i).toQ : ℝ) - ((L2835Lo i).toQ : ℝ) ≤ ((L2835Wq i).toQ : ℝ) := by
  intro i
  have h : (L2835Cq i).toQ - (L2835Lo i).toQ ≤ (L2835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2835Hwhi : ∀ i, ((L2835Hi i).toQ : ℝ) - ((L2835Cq i).toQ : ℝ) ≤ ((L2835Wq i).toQ : ℝ) := by
  intro i
  have h : (L2835Hi i).toQ - (L2835Cq i).toQ ≤ (L2835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2835Ctx : NLCtx L2835Cert :=
  mkCtx L2835Cert L2835Hlo L2835Hhi L2835Hwlo L2835Hwhi

/-- **The packed terminal accepts `L2835`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2835Term : pCheckTerm L2835W L2835Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2835TermPos : ∀ x ∈ L2835Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2835Ctx) L2835W_le L2835W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2835Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2835Shape pshapes_len)
    L2835Shape hpos hfoldPS L2835Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2835Bank {x : Fin 6 → ℝ} (hx : x ∈ L2835Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2835TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2836 -/

def L2836Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2836Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2836Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2836Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2836Cert : NLICert6 := mkRad2Cert L2836Lo L2836Hi L2836Cq L2836Wq

def L2836W : Fin 6 → PInt := rad2W L2836Cert

theorem L2836W_le : ∀ i, (L2836Cert.wq i).toQ ≤ (L2836W i).toQ := rad2W_le _

theorem L2836W_nonneg : ∀ i, 0 ≤ (L2836Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2836Wq i).toQ := by fin_cases i <;> norm_num [L2836Wq, QR.toQ]
  exact h

theorem L2836Shape : L2836Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2836Hlo : ∀ i, ((L2836Lo i).toQ : ℝ) ≤ ((L2836Cq i).toQ : ℝ) := by
  intro i
  have h : (L2836Lo i).toQ ≤ (L2836Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2836Hhi : ∀ i, ((L2836Cq i).toQ : ℝ) ≤ ((L2836Hi i).toQ : ℝ) := by
  intro i
  have h : (L2836Cq i).toQ ≤ (L2836Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2836Hwlo : ∀ i, ((L2836Cq i).toQ : ℝ) - ((L2836Lo i).toQ : ℝ) ≤ ((L2836Wq i).toQ : ℝ) := by
  intro i
  have h : (L2836Cq i).toQ - (L2836Lo i).toQ ≤ (L2836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2836Hwhi : ∀ i, ((L2836Hi i).toQ : ℝ) - ((L2836Cq i).toQ : ℝ) ≤ ((L2836Wq i).toQ : ℝ) := by
  intro i
  have h : (L2836Hi i).toQ - (L2836Cq i).toQ ≤ (L2836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2836Ctx : NLCtx L2836Cert :=
  mkCtx L2836Cert L2836Hlo L2836Hhi L2836Hwlo L2836Hwhi

/-- **The packed terminal accepts `L2836`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2836Term : pCheckTerm L2836W L2836Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2836TermPos : ∀ x ∈ L2836Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2836Ctx) L2836W_le L2836W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2836Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2836Shape pshapes_len)
    L2836Shape hpos hfoldPS L2836Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2836Bank {x : Fin 6 → ℝ} (hx : x ∈ L2836Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2836TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2837 -/

def L2837Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2837Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2837Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2837Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2837Cert : NLICert6 := mkRad2Cert L2837Lo L2837Hi L2837Cq L2837Wq

def L2837W : Fin 6 → PInt := rad2W L2837Cert

theorem L2837W_le : ∀ i, (L2837Cert.wq i).toQ ≤ (L2837W i).toQ := rad2W_le _

theorem L2837W_nonneg : ∀ i, 0 ≤ (L2837Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2837Wq i).toQ := by fin_cases i <;> norm_num [L2837Wq, QR.toQ]
  exact h

theorem L2837Shape : L2837Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2837Hlo : ∀ i, ((L2837Lo i).toQ : ℝ) ≤ ((L2837Cq i).toQ : ℝ) := by
  intro i
  have h : (L2837Lo i).toQ ≤ (L2837Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2837Hhi : ∀ i, ((L2837Cq i).toQ : ℝ) ≤ ((L2837Hi i).toQ : ℝ) := by
  intro i
  have h : (L2837Cq i).toQ ≤ (L2837Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2837Hwlo : ∀ i, ((L2837Cq i).toQ : ℝ) - ((L2837Lo i).toQ : ℝ) ≤ ((L2837Wq i).toQ : ℝ) := by
  intro i
  have h : (L2837Cq i).toQ - (L2837Lo i).toQ ≤ (L2837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2837Hwhi : ∀ i, ((L2837Hi i).toQ : ℝ) - ((L2837Cq i).toQ : ℝ) ≤ ((L2837Wq i).toQ : ℝ) := by
  intro i
  have h : (L2837Hi i).toQ - (L2837Cq i).toQ ≤ (L2837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2837Ctx : NLCtx L2837Cert :=
  mkCtx L2837Cert L2837Hlo L2837Hhi L2837Hwlo L2837Hwhi

/-- **The packed terminal accepts `L2837`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2837Term : pCheckTerm L2837W L2837Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2837TermPos : ∀ x ∈ L2837Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2837Ctx) L2837W_le L2837W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2837Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2837Shape pshapes_len)
    L2837Shape hpos hfoldPS L2837Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2837Bank {x : Fin 6 → ℝ} (hx : x ∈ L2837Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2837TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2838 -/

def L2838Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2838Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2838Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2838Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2838Cert : NLICert6 := mkRad2Cert L2838Lo L2838Hi L2838Cq L2838Wq

def L2838W : Fin 6 → PInt := rad2W L2838Cert

theorem L2838W_le : ∀ i, (L2838Cert.wq i).toQ ≤ (L2838W i).toQ := rad2W_le _

theorem L2838W_nonneg : ∀ i, 0 ≤ (L2838Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2838Wq i).toQ := by fin_cases i <;> norm_num [L2838Wq, QR.toQ]
  exact h

theorem L2838Shape : L2838Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2838Hlo : ∀ i, ((L2838Lo i).toQ : ℝ) ≤ ((L2838Cq i).toQ : ℝ) := by
  intro i
  have h : (L2838Lo i).toQ ≤ (L2838Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2838Hhi : ∀ i, ((L2838Cq i).toQ : ℝ) ≤ ((L2838Hi i).toQ : ℝ) := by
  intro i
  have h : (L2838Cq i).toQ ≤ (L2838Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2838Hwlo : ∀ i, ((L2838Cq i).toQ : ℝ) - ((L2838Lo i).toQ : ℝ) ≤ ((L2838Wq i).toQ : ℝ) := by
  intro i
  have h : (L2838Cq i).toQ - (L2838Lo i).toQ ≤ (L2838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2838Hwhi : ∀ i, ((L2838Hi i).toQ : ℝ) - ((L2838Cq i).toQ : ℝ) ≤ ((L2838Wq i).toQ : ℝ) := by
  intro i
  have h : (L2838Hi i).toQ - (L2838Cq i).toQ ≤ (L2838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2838Ctx : NLCtx L2838Cert :=
  mkCtx L2838Cert L2838Hlo L2838Hhi L2838Hwlo L2838Hwhi

/-- **The packed terminal accepts `L2838`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2838Term : pCheckTerm L2838W L2838Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2838TermPos : ∀ x ∈ L2838Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2838Ctx) L2838W_le L2838W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2838Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2838Shape pshapes_len)
    L2838Shape hpos hfoldPS L2838Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2838Bank {x : Fin 6 → ℝ} (hx : x ∈ L2838Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2838TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2839 -/

def L2839Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2839Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2839Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L2839Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2839Cert : NLICert6 := mkRad2Cert L2839Lo L2839Hi L2839Cq L2839Wq

def L2839W : Fin 6 → PInt := rad2W L2839Cert

theorem L2839W_le : ∀ i, (L2839Cert.wq i).toQ ≤ (L2839W i).toQ := rad2W_le _

theorem L2839W_nonneg : ∀ i, 0 ≤ (L2839Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2839Wq i).toQ := by fin_cases i <;> norm_num [L2839Wq, QR.toQ]
  exact h

theorem L2839Shape : L2839Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2839Hlo : ∀ i, ((L2839Lo i).toQ : ℝ) ≤ ((L2839Cq i).toQ : ℝ) := by
  intro i
  have h : (L2839Lo i).toQ ≤ (L2839Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2839Hhi : ∀ i, ((L2839Cq i).toQ : ℝ) ≤ ((L2839Hi i).toQ : ℝ) := by
  intro i
  have h : (L2839Cq i).toQ ≤ (L2839Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2839Hwlo : ∀ i, ((L2839Cq i).toQ : ℝ) - ((L2839Lo i).toQ : ℝ) ≤ ((L2839Wq i).toQ : ℝ) := by
  intro i
  have h : (L2839Cq i).toQ - (L2839Lo i).toQ ≤ (L2839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2839Hwhi : ∀ i, ((L2839Hi i).toQ : ℝ) - ((L2839Cq i).toQ : ℝ) ≤ ((L2839Wq i).toQ : ℝ) := by
  intro i
  have h : (L2839Hi i).toQ - (L2839Cq i).toQ ≤ (L2839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2839Ctx : NLCtx L2839Cert :=
  mkCtx L2839Cert L2839Hlo L2839Hhi L2839Hwlo L2839Hwhi

/-- **The packed terminal accepts `L2839`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2839Term : pCheckTerm L2839W L2839Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2839TermPos : ∀ x ∈ L2839Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2839Ctx) L2839W_le L2839W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2839Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2839Shape pshapes_len)
    L2839Shape hpos hfoldPS L2839Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2839Bank {x : Fin 6 → ℝ} (hx : x ∈ L2839Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2839TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2840 -/

def L2840Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2840Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2840Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2840Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2840Cert : NLICert6 := mkRad2Cert L2840Lo L2840Hi L2840Cq L2840Wq

def L2840W : Fin 6 → PInt := rad2W L2840Cert

theorem L2840W_le : ∀ i, (L2840Cert.wq i).toQ ≤ (L2840W i).toQ := rad2W_le _

theorem L2840W_nonneg : ∀ i, 0 ≤ (L2840Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2840Wq i).toQ := by fin_cases i <;> norm_num [L2840Wq, QR.toQ]
  exact h

theorem L2840Shape : L2840Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2840Hlo : ∀ i, ((L2840Lo i).toQ : ℝ) ≤ ((L2840Cq i).toQ : ℝ) := by
  intro i
  have h : (L2840Lo i).toQ ≤ (L2840Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2840Hhi : ∀ i, ((L2840Cq i).toQ : ℝ) ≤ ((L2840Hi i).toQ : ℝ) := by
  intro i
  have h : (L2840Cq i).toQ ≤ (L2840Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2840Hwlo : ∀ i, ((L2840Cq i).toQ : ℝ) - ((L2840Lo i).toQ : ℝ) ≤ ((L2840Wq i).toQ : ℝ) := by
  intro i
  have h : (L2840Cq i).toQ - (L2840Lo i).toQ ≤ (L2840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2840Hwhi : ∀ i, ((L2840Hi i).toQ : ℝ) - ((L2840Cq i).toQ : ℝ) ≤ ((L2840Wq i).toQ : ℝ) := by
  intro i
  have h : (L2840Hi i).toQ - (L2840Cq i).toQ ≤ (L2840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2840Ctx : NLCtx L2840Cert :=
  mkCtx L2840Cert L2840Hlo L2840Hhi L2840Hwlo L2840Hwhi

/-- **The packed terminal accepts `L2840`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2840Term : pCheckTerm L2840W L2840Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2840TermPos : ∀ x ∈ L2840Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2840Ctx) L2840W_le L2840W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2840Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2840Shape pshapes_len)
    L2840Shape hpos hfoldPS L2840Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2840Bank {x : Fin 6 → ℝ} (hx : x ∈ L2840Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2840TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2841 -/

def L2841Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2841Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2841Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2841Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2841Cert : NLICert6 := mkRad2Cert L2841Lo L2841Hi L2841Cq L2841Wq

def L2841W : Fin 6 → PInt := rad2W L2841Cert

theorem L2841W_le : ∀ i, (L2841Cert.wq i).toQ ≤ (L2841W i).toQ := rad2W_le _

theorem L2841W_nonneg : ∀ i, 0 ≤ (L2841Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2841Wq i).toQ := by fin_cases i <;> norm_num [L2841Wq, QR.toQ]
  exact h

theorem L2841Shape : L2841Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2841Hlo : ∀ i, ((L2841Lo i).toQ : ℝ) ≤ ((L2841Cq i).toQ : ℝ) := by
  intro i
  have h : (L2841Lo i).toQ ≤ (L2841Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2841Hhi : ∀ i, ((L2841Cq i).toQ : ℝ) ≤ ((L2841Hi i).toQ : ℝ) := by
  intro i
  have h : (L2841Cq i).toQ ≤ (L2841Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2841Hwlo : ∀ i, ((L2841Cq i).toQ : ℝ) - ((L2841Lo i).toQ : ℝ) ≤ ((L2841Wq i).toQ : ℝ) := by
  intro i
  have h : (L2841Cq i).toQ - (L2841Lo i).toQ ≤ (L2841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2841Hwhi : ∀ i, ((L2841Hi i).toQ : ℝ) - ((L2841Cq i).toQ : ℝ) ≤ ((L2841Wq i).toQ : ℝ) := by
  intro i
  have h : (L2841Hi i).toQ - (L2841Cq i).toQ ≤ (L2841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2841Ctx : NLCtx L2841Cert :=
  mkCtx L2841Cert L2841Hlo L2841Hhi L2841Hwlo L2841Hwhi

/-- **The packed terminal accepts `L2841`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2841Term : pCheckTerm L2841W L2841Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2841TermPos : ∀ x ∈ L2841Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2841Ctx) L2841W_le L2841W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2841Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2841Shape pshapes_len)
    L2841Shape hpos hfoldPS L2841Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2841Bank {x : Fin 6 → ℝ} (hx : x ∈ L2841Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2841TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2842 -/

def L2842Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2842Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2842Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2842Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2842Cert : NLICert6 := mkRad2Cert L2842Lo L2842Hi L2842Cq L2842Wq

def L2842W : Fin 6 → PInt := rad2W L2842Cert

theorem L2842W_le : ∀ i, (L2842Cert.wq i).toQ ≤ (L2842W i).toQ := rad2W_le _

theorem L2842W_nonneg : ∀ i, 0 ≤ (L2842Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2842Wq i).toQ := by fin_cases i <;> norm_num [L2842Wq, QR.toQ]
  exact h

theorem L2842Shape : L2842Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2842Hlo : ∀ i, ((L2842Lo i).toQ : ℝ) ≤ ((L2842Cq i).toQ : ℝ) := by
  intro i
  have h : (L2842Lo i).toQ ≤ (L2842Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2842Hhi : ∀ i, ((L2842Cq i).toQ : ℝ) ≤ ((L2842Hi i).toQ : ℝ) := by
  intro i
  have h : (L2842Cq i).toQ ≤ (L2842Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2842Hwlo : ∀ i, ((L2842Cq i).toQ : ℝ) - ((L2842Lo i).toQ : ℝ) ≤ ((L2842Wq i).toQ : ℝ) := by
  intro i
  have h : (L2842Cq i).toQ - (L2842Lo i).toQ ≤ (L2842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2842Hwhi : ∀ i, ((L2842Hi i).toQ : ℝ) - ((L2842Cq i).toQ : ℝ) ≤ ((L2842Wq i).toQ : ℝ) := by
  intro i
  have h : (L2842Hi i).toQ - (L2842Cq i).toQ ≤ (L2842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2842Ctx : NLCtx L2842Cert :=
  mkCtx L2842Cert L2842Hlo L2842Hhi L2842Hwlo L2842Hwhi

/-- **The packed terminal accepts `L2842`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2842Term : pCheckTerm L2842W L2842Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2842TermPos : ∀ x ∈ L2842Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2842Ctx) L2842W_le L2842W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2842Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2842Shape pshapes_len)
    L2842Shape hpos hfoldPS L2842Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2842Bank {x : Fin 6 → ℝ} (hx : x ∈ L2842Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2842TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2843 -/

def L2843Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2843Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2843Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2843Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2843Cert : NLICert6 := mkRad2Cert L2843Lo L2843Hi L2843Cq L2843Wq

def L2843W : Fin 6 → PInt := rad2W L2843Cert

theorem L2843W_le : ∀ i, (L2843Cert.wq i).toQ ≤ (L2843W i).toQ := rad2W_le _

theorem L2843W_nonneg : ∀ i, 0 ≤ (L2843Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2843Wq i).toQ := by fin_cases i <;> norm_num [L2843Wq, QR.toQ]
  exact h

theorem L2843Shape : L2843Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2843Hlo : ∀ i, ((L2843Lo i).toQ : ℝ) ≤ ((L2843Cq i).toQ : ℝ) := by
  intro i
  have h : (L2843Lo i).toQ ≤ (L2843Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2843Hhi : ∀ i, ((L2843Cq i).toQ : ℝ) ≤ ((L2843Hi i).toQ : ℝ) := by
  intro i
  have h : (L2843Cq i).toQ ≤ (L2843Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2843Hwlo : ∀ i, ((L2843Cq i).toQ : ℝ) - ((L2843Lo i).toQ : ℝ) ≤ ((L2843Wq i).toQ : ℝ) := by
  intro i
  have h : (L2843Cq i).toQ - (L2843Lo i).toQ ≤ (L2843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2843Hwhi : ∀ i, ((L2843Hi i).toQ : ℝ) - ((L2843Cq i).toQ : ℝ) ≤ ((L2843Wq i).toQ : ℝ) := by
  intro i
  have h : (L2843Hi i).toQ - (L2843Cq i).toQ ≤ (L2843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2843Ctx : NLCtx L2843Cert :=
  mkCtx L2843Cert L2843Hlo L2843Hhi L2843Hwlo L2843Hwhi

/-- **The packed terminal accepts `L2843`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2843Term : pCheckTerm L2843W L2843Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2843TermPos : ∀ x ∈ L2843Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2843Ctx) L2843W_le L2843W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2843Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2843Shape pshapes_len)
    L2843Shape hpos hfoldPS L2843Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2843Bank {x : Fin 6 → ℝ} (hx : x ∈ L2843Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2843TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2844 -/

def L2844Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2844Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2844Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2844Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2844Cert : NLICert6 := mkRad2Cert L2844Lo L2844Hi L2844Cq L2844Wq

def L2844W : Fin 6 → PInt := rad2W L2844Cert

theorem L2844W_le : ∀ i, (L2844Cert.wq i).toQ ≤ (L2844W i).toQ := rad2W_le _

theorem L2844W_nonneg : ∀ i, 0 ≤ (L2844Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2844Wq i).toQ := by fin_cases i <;> norm_num [L2844Wq, QR.toQ]
  exact h

theorem L2844Shape : L2844Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2844Hlo : ∀ i, ((L2844Lo i).toQ : ℝ) ≤ ((L2844Cq i).toQ : ℝ) := by
  intro i
  have h : (L2844Lo i).toQ ≤ (L2844Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2844Hhi : ∀ i, ((L2844Cq i).toQ : ℝ) ≤ ((L2844Hi i).toQ : ℝ) := by
  intro i
  have h : (L2844Cq i).toQ ≤ (L2844Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2844Hwlo : ∀ i, ((L2844Cq i).toQ : ℝ) - ((L2844Lo i).toQ : ℝ) ≤ ((L2844Wq i).toQ : ℝ) := by
  intro i
  have h : (L2844Cq i).toQ - (L2844Lo i).toQ ≤ (L2844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2844Hwhi : ∀ i, ((L2844Hi i).toQ : ℝ) - ((L2844Cq i).toQ : ℝ) ≤ ((L2844Wq i).toQ : ℝ) := by
  intro i
  have h : (L2844Hi i).toQ - (L2844Cq i).toQ ≤ (L2844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2844Ctx : NLCtx L2844Cert :=
  mkCtx L2844Cert L2844Hlo L2844Hhi L2844Hwlo L2844Hwhi

/-- **The packed terminal accepts `L2844`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2844Term : pCheckTerm L2844W L2844Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2844TermPos : ∀ x ∈ L2844Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2844Ctx) L2844W_le L2844W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2844Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2844Shape pshapes_len)
    L2844Shape hpos hfoldPS L2844Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2844Bank {x : Fin 6 → ℝ} (hx : x ∈ L2844Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2844TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2845 -/

def L2845Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2845Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2845Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2845Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2845Cert : NLICert6 := mkRad2Cert L2845Lo L2845Hi L2845Cq L2845Wq

def L2845W : Fin 6 → PInt := rad2W L2845Cert

theorem L2845W_le : ∀ i, (L2845Cert.wq i).toQ ≤ (L2845W i).toQ := rad2W_le _

theorem L2845W_nonneg : ∀ i, 0 ≤ (L2845Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2845Wq i).toQ := by fin_cases i <;> norm_num [L2845Wq, QR.toQ]
  exact h

theorem L2845Shape : L2845Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2845Hlo : ∀ i, ((L2845Lo i).toQ : ℝ) ≤ ((L2845Cq i).toQ : ℝ) := by
  intro i
  have h : (L2845Lo i).toQ ≤ (L2845Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2845Hhi : ∀ i, ((L2845Cq i).toQ : ℝ) ≤ ((L2845Hi i).toQ : ℝ) := by
  intro i
  have h : (L2845Cq i).toQ ≤ (L2845Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2845Hwlo : ∀ i, ((L2845Cq i).toQ : ℝ) - ((L2845Lo i).toQ : ℝ) ≤ ((L2845Wq i).toQ : ℝ) := by
  intro i
  have h : (L2845Cq i).toQ - (L2845Lo i).toQ ≤ (L2845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2845Hwhi : ∀ i, ((L2845Hi i).toQ : ℝ) - ((L2845Cq i).toQ : ℝ) ≤ ((L2845Wq i).toQ : ℝ) := by
  intro i
  have h : (L2845Hi i).toQ - (L2845Cq i).toQ ≤ (L2845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2845Ctx : NLCtx L2845Cert :=
  mkCtx L2845Cert L2845Hlo L2845Hhi L2845Hwlo L2845Hwhi

/-- **The packed terminal accepts `L2845`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2845Term : pCheckTerm L2845W L2845Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2845TermPos : ∀ x ∈ L2845Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2845Ctx) L2845W_le L2845W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2845Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2845Shape pshapes_len)
    L2845Shape hpos hfoldPS L2845Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2845Bank {x : Fin 6 → ℝ} (hx : x ∈ L2845Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2845TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2846 -/

def L2846Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2846Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2846Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2846Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2846Cert : NLICert6 := mkRad2Cert L2846Lo L2846Hi L2846Cq L2846Wq

def L2846W : Fin 6 → PInt := rad2W L2846Cert

theorem L2846W_le : ∀ i, (L2846Cert.wq i).toQ ≤ (L2846W i).toQ := rad2W_le _

theorem L2846W_nonneg : ∀ i, 0 ≤ (L2846Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2846Wq i).toQ := by fin_cases i <;> norm_num [L2846Wq, QR.toQ]
  exact h

theorem L2846Shape : L2846Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2846Hlo : ∀ i, ((L2846Lo i).toQ : ℝ) ≤ ((L2846Cq i).toQ : ℝ) := by
  intro i
  have h : (L2846Lo i).toQ ≤ (L2846Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2846Hhi : ∀ i, ((L2846Cq i).toQ : ℝ) ≤ ((L2846Hi i).toQ : ℝ) := by
  intro i
  have h : (L2846Cq i).toQ ≤ (L2846Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2846Hwlo : ∀ i, ((L2846Cq i).toQ : ℝ) - ((L2846Lo i).toQ : ℝ) ≤ ((L2846Wq i).toQ : ℝ) := by
  intro i
  have h : (L2846Cq i).toQ - (L2846Lo i).toQ ≤ (L2846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2846Hwhi : ∀ i, ((L2846Hi i).toQ : ℝ) - ((L2846Cq i).toQ : ℝ) ≤ ((L2846Wq i).toQ : ℝ) := by
  intro i
  have h : (L2846Hi i).toQ - (L2846Cq i).toQ ≤ (L2846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2846Ctx : NLCtx L2846Cert :=
  mkCtx L2846Cert L2846Hlo L2846Hhi L2846Hwlo L2846Hwhi

/-- **The packed terminal accepts `L2846`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2846Term : pCheckTerm L2846W L2846Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2846TermPos : ∀ x ∈ L2846Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2846Ctx) L2846W_le L2846W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2846Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2846Shape pshapes_len)
    L2846Shape hpos hfoldPS L2846Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2846Bank {x : Fin 6 → ℝ} (hx : x ∈ L2846Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2846TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2847 -/

def L2847Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2847Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2847Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2847Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2847Cert : NLICert6 := mkRad2Cert L2847Lo L2847Hi L2847Cq L2847Wq

def L2847W : Fin 6 → PInt := rad2W L2847Cert

theorem L2847W_le : ∀ i, (L2847Cert.wq i).toQ ≤ (L2847W i).toQ := rad2W_le _

theorem L2847W_nonneg : ∀ i, 0 ≤ (L2847Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2847Wq i).toQ := by fin_cases i <;> norm_num [L2847Wq, QR.toQ]
  exact h

theorem L2847Shape : L2847Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2847Hlo : ∀ i, ((L2847Lo i).toQ : ℝ) ≤ ((L2847Cq i).toQ : ℝ) := by
  intro i
  have h : (L2847Lo i).toQ ≤ (L2847Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2847Hhi : ∀ i, ((L2847Cq i).toQ : ℝ) ≤ ((L2847Hi i).toQ : ℝ) := by
  intro i
  have h : (L2847Cq i).toQ ≤ (L2847Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2847Hwlo : ∀ i, ((L2847Cq i).toQ : ℝ) - ((L2847Lo i).toQ : ℝ) ≤ ((L2847Wq i).toQ : ℝ) := by
  intro i
  have h : (L2847Cq i).toQ - (L2847Lo i).toQ ≤ (L2847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2847Hwhi : ∀ i, ((L2847Hi i).toQ : ℝ) - ((L2847Cq i).toQ : ℝ) ≤ ((L2847Wq i).toQ : ℝ) := by
  intro i
  have h : (L2847Hi i).toQ - (L2847Cq i).toQ ≤ (L2847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2847Ctx : NLCtx L2847Cert :=
  mkCtx L2847Cert L2847Hlo L2847Hhi L2847Hwlo L2847Hwhi

/-- **The packed terminal accepts `L2847`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2847Term : pCheckTerm L2847W L2847Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2847TermPos : ∀ x ∈ L2847Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2847Ctx) L2847W_le L2847W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2847Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2847Shape pshapes_len)
    L2847Shape hpos hfoldPS L2847Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2847Bank {x : Fin 6 → ℝ} (hx : x ∈ L2847Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2847TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
