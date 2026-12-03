/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_008 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0128 -/

def L0128Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0128Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0128Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0128Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0128Cert : NLICert6 := mkRad2Cert L0128Lo L0128Hi L0128Cq L0128Wq

def L0128W : Fin 6 → PInt := rad2W L0128Cert

theorem L0128W_le : ∀ i, (L0128Cert.wq i).toQ ≤ (L0128W i).toQ := rad2W_le _

theorem L0128W_nonneg : ∀ i, 0 ≤ (L0128Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0128Wq i).toQ := by fin_cases i <;> norm_num [L0128Wq, QR.toQ]
  exact h

theorem L0128Shape : L0128Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0128Hlo : ∀ i, ((L0128Lo i).toQ : ℝ) ≤ ((L0128Cq i).toQ : ℝ) := by
  intro i
  have h : (L0128Lo i).toQ ≤ (L0128Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0128Hhi : ∀ i, ((L0128Cq i).toQ : ℝ) ≤ ((L0128Hi i).toQ : ℝ) := by
  intro i
  have h : (L0128Cq i).toQ ≤ (L0128Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0128Hwlo : ∀ i, ((L0128Cq i).toQ : ℝ) - ((L0128Lo i).toQ : ℝ) ≤ ((L0128Wq i).toQ : ℝ) := by
  intro i
  have h : (L0128Cq i).toQ - (L0128Lo i).toQ ≤ (L0128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0128Hwhi : ∀ i, ((L0128Hi i).toQ : ℝ) - ((L0128Cq i).toQ : ℝ) ≤ ((L0128Wq i).toQ : ℝ) := by
  intro i
  have h : (L0128Hi i).toQ - (L0128Cq i).toQ ≤ (L0128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0128Ctx : NLCtx L0128Cert :=
  mkCtx L0128Cert L0128Hlo L0128Hhi L0128Hwlo L0128Hwhi

/-- **The packed terminal accepts `L0128`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0128Term : pCheckTerm L0128W L0128Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0128TermPos : ∀ x ∈ L0128Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0128Ctx) L0128W_le L0128W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0128Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0128Shape pshapes_len)
    L0128Shape hpos hfoldPS L0128Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0128Bank {x : Fin 6 → ℝ} (hx : x ∈ L0128Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0128TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0129 -/

def L0129Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0129Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0129Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0129Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0129Cert : NLICert6 := mkRad2Cert L0129Lo L0129Hi L0129Cq L0129Wq

def L0129W : Fin 6 → PInt := rad2W L0129Cert

theorem L0129W_le : ∀ i, (L0129Cert.wq i).toQ ≤ (L0129W i).toQ := rad2W_le _

theorem L0129W_nonneg : ∀ i, 0 ≤ (L0129Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0129Wq i).toQ := by fin_cases i <;> norm_num [L0129Wq, QR.toQ]
  exact h

theorem L0129Shape : L0129Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0129Hlo : ∀ i, ((L0129Lo i).toQ : ℝ) ≤ ((L0129Cq i).toQ : ℝ) := by
  intro i
  have h : (L0129Lo i).toQ ≤ (L0129Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0129Hhi : ∀ i, ((L0129Cq i).toQ : ℝ) ≤ ((L0129Hi i).toQ : ℝ) := by
  intro i
  have h : (L0129Cq i).toQ ≤ (L0129Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0129Hwlo : ∀ i, ((L0129Cq i).toQ : ℝ) - ((L0129Lo i).toQ : ℝ) ≤ ((L0129Wq i).toQ : ℝ) := by
  intro i
  have h : (L0129Cq i).toQ - (L0129Lo i).toQ ≤ (L0129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0129Hwhi : ∀ i, ((L0129Hi i).toQ : ℝ) - ((L0129Cq i).toQ : ℝ) ≤ ((L0129Wq i).toQ : ℝ) := by
  intro i
  have h : (L0129Hi i).toQ - (L0129Cq i).toQ ≤ (L0129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0129Ctx : NLCtx L0129Cert :=
  mkCtx L0129Cert L0129Hlo L0129Hhi L0129Hwlo L0129Hwhi

/-- **The packed terminal accepts `L0129`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0129Term : pCheckTerm L0129W L0129Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0129TermPos : ∀ x ∈ L0129Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0129Ctx) L0129W_le L0129W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0129Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0129Shape pshapes_len)
    L0129Shape hpos hfoldPS L0129Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0129Bank {x : Fin 6 → ℝ} (hx : x ∈ L0129Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0129TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0130 -/

def L0130Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0130Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0130Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0130Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0130Cert : NLICert6 := mkRad2Cert L0130Lo L0130Hi L0130Cq L0130Wq

def L0130W : Fin 6 → PInt := rad2W L0130Cert

theorem L0130W_le : ∀ i, (L0130Cert.wq i).toQ ≤ (L0130W i).toQ := rad2W_le _

theorem L0130W_nonneg : ∀ i, 0 ≤ (L0130Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0130Wq i).toQ := by fin_cases i <;> norm_num [L0130Wq, QR.toQ]
  exact h

theorem L0130Shape : L0130Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0130Hlo : ∀ i, ((L0130Lo i).toQ : ℝ) ≤ ((L0130Cq i).toQ : ℝ) := by
  intro i
  have h : (L0130Lo i).toQ ≤ (L0130Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0130Hhi : ∀ i, ((L0130Cq i).toQ : ℝ) ≤ ((L0130Hi i).toQ : ℝ) := by
  intro i
  have h : (L0130Cq i).toQ ≤ (L0130Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0130Hwlo : ∀ i, ((L0130Cq i).toQ : ℝ) - ((L0130Lo i).toQ : ℝ) ≤ ((L0130Wq i).toQ : ℝ) := by
  intro i
  have h : (L0130Cq i).toQ - (L0130Lo i).toQ ≤ (L0130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0130Hwhi : ∀ i, ((L0130Hi i).toQ : ℝ) - ((L0130Cq i).toQ : ℝ) ≤ ((L0130Wq i).toQ : ℝ) := by
  intro i
  have h : (L0130Hi i).toQ - (L0130Cq i).toQ ≤ (L0130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0130Ctx : NLCtx L0130Cert :=
  mkCtx L0130Cert L0130Hlo L0130Hhi L0130Hwlo L0130Hwhi

/-- **The packed terminal accepts `L0130`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0130Term : pCheckTerm L0130W L0130Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0130TermPos : ∀ x ∈ L0130Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0130Ctx) L0130W_le L0130W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0130Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0130Shape pshapes_len)
    L0130Shape hpos hfoldPS L0130Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0130Bank {x : Fin 6 → ℝ} (hx : x ∈ L0130Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0130TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0131 -/

def L0131Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0131Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0131Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0131Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0131Cert : NLICert6 := mkRad2Cert L0131Lo L0131Hi L0131Cq L0131Wq

def L0131W : Fin 6 → PInt := rad2W L0131Cert

theorem L0131W_le : ∀ i, (L0131Cert.wq i).toQ ≤ (L0131W i).toQ := rad2W_le _

theorem L0131W_nonneg : ∀ i, 0 ≤ (L0131Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0131Wq i).toQ := by fin_cases i <;> norm_num [L0131Wq, QR.toQ]
  exact h

theorem L0131Shape : L0131Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0131Hlo : ∀ i, ((L0131Lo i).toQ : ℝ) ≤ ((L0131Cq i).toQ : ℝ) := by
  intro i
  have h : (L0131Lo i).toQ ≤ (L0131Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0131Hhi : ∀ i, ((L0131Cq i).toQ : ℝ) ≤ ((L0131Hi i).toQ : ℝ) := by
  intro i
  have h : (L0131Cq i).toQ ≤ (L0131Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0131Hwlo : ∀ i, ((L0131Cq i).toQ : ℝ) - ((L0131Lo i).toQ : ℝ) ≤ ((L0131Wq i).toQ : ℝ) := by
  intro i
  have h : (L0131Cq i).toQ - (L0131Lo i).toQ ≤ (L0131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0131Hwhi : ∀ i, ((L0131Hi i).toQ : ℝ) - ((L0131Cq i).toQ : ℝ) ≤ ((L0131Wq i).toQ : ℝ) := by
  intro i
  have h : (L0131Hi i).toQ - (L0131Cq i).toQ ≤ (L0131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0131Ctx : NLCtx L0131Cert :=
  mkCtx L0131Cert L0131Hlo L0131Hhi L0131Hwlo L0131Hwhi

/-- **The packed terminal accepts `L0131`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0131Term : pCheckTerm L0131W L0131Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0131TermPos : ∀ x ∈ L0131Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0131Ctx) L0131W_le L0131W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0131Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0131Shape pshapes_len)
    L0131Shape hpos hfoldPS L0131Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0131Bank {x : Fin 6 → ℝ} (hx : x ∈ L0131Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0131TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0132 -/

def L0132Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0132Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0132Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0132Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0132Cert : NLICert6 := mkRad2Cert L0132Lo L0132Hi L0132Cq L0132Wq

def L0132W : Fin 6 → PInt := rad2W L0132Cert

theorem L0132W_le : ∀ i, (L0132Cert.wq i).toQ ≤ (L0132W i).toQ := rad2W_le _

theorem L0132W_nonneg : ∀ i, 0 ≤ (L0132Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0132Wq i).toQ := by fin_cases i <;> norm_num [L0132Wq, QR.toQ]
  exact h

theorem L0132Shape : L0132Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0132Hlo : ∀ i, ((L0132Lo i).toQ : ℝ) ≤ ((L0132Cq i).toQ : ℝ) := by
  intro i
  have h : (L0132Lo i).toQ ≤ (L0132Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0132Hhi : ∀ i, ((L0132Cq i).toQ : ℝ) ≤ ((L0132Hi i).toQ : ℝ) := by
  intro i
  have h : (L0132Cq i).toQ ≤ (L0132Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0132Hwlo : ∀ i, ((L0132Cq i).toQ : ℝ) - ((L0132Lo i).toQ : ℝ) ≤ ((L0132Wq i).toQ : ℝ) := by
  intro i
  have h : (L0132Cq i).toQ - (L0132Lo i).toQ ≤ (L0132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0132Hwhi : ∀ i, ((L0132Hi i).toQ : ℝ) - ((L0132Cq i).toQ : ℝ) ≤ ((L0132Wq i).toQ : ℝ) := by
  intro i
  have h : (L0132Hi i).toQ - (L0132Cq i).toQ ≤ (L0132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0132Ctx : NLCtx L0132Cert :=
  mkCtx L0132Cert L0132Hlo L0132Hhi L0132Hwlo L0132Hwhi

/-- **The packed terminal accepts `L0132`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0132Term : pCheckTerm L0132W L0132Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0132TermPos : ∀ x ∈ L0132Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0132Ctx) L0132W_le L0132W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0132Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0132Shape pshapes_len)
    L0132Shape hpos hfoldPS L0132Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0132Bank {x : Fin 6 → ℝ} (hx : x ∈ L0132Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0132TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0133 -/

def L0133Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0133Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0133Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0133Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0133Cert : NLICert6 := mkRad2Cert L0133Lo L0133Hi L0133Cq L0133Wq

def L0133W : Fin 6 → PInt := rad2W L0133Cert

theorem L0133W_le : ∀ i, (L0133Cert.wq i).toQ ≤ (L0133W i).toQ := rad2W_le _

theorem L0133W_nonneg : ∀ i, 0 ≤ (L0133Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0133Wq i).toQ := by fin_cases i <;> norm_num [L0133Wq, QR.toQ]
  exact h

theorem L0133Shape : L0133Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0133Hlo : ∀ i, ((L0133Lo i).toQ : ℝ) ≤ ((L0133Cq i).toQ : ℝ) := by
  intro i
  have h : (L0133Lo i).toQ ≤ (L0133Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0133Hhi : ∀ i, ((L0133Cq i).toQ : ℝ) ≤ ((L0133Hi i).toQ : ℝ) := by
  intro i
  have h : (L0133Cq i).toQ ≤ (L0133Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0133Hwlo : ∀ i, ((L0133Cq i).toQ : ℝ) - ((L0133Lo i).toQ : ℝ) ≤ ((L0133Wq i).toQ : ℝ) := by
  intro i
  have h : (L0133Cq i).toQ - (L0133Lo i).toQ ≤ (L0133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0133Hwhi : ∀ i, ((L0133Hi i).toQ : ℝ) - ((L0133Cq i).toQ : ℝ) ≤ ((L0133Wq i).toQ : ℝ) := by
  intro i
  have h : (L0133Hi i).toQ - (L0133Cq i).toQ ≤ (L0133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0133Ctx : NLCtx L0133Cert :=
  mkCtx L0133Cert L0133Hlo L0133Hhi L0133Hwlo L0133Hwhi

/-- **The packed terminal accepts `L0133`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0133Term : pCheckTerm L0133W L0133Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0133TermPos : ∀ x ∈ L0133Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0133Ctx) L0133W_le L0133W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0133Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0133Shape pshapes_len)
    L0133Shape hpos hfoldPS L0133Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0133Bank {x : Fin 6 → ℝ} (hx : x ∈ L0133Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0133TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0134 -/

def L0134Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0134Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0134Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0134Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0134Cert : NLICert6 := mkRad2Cert L0134Lo L0134Hi L0134Cq L0134Wq

def L0134W : Fin 6 → PInt := rad2W L0134Cert

theorem L0134W_le : ∀ i, (L0134Cert.wq i).toQ ≤ (L0134W i).toQ := rad2W_le _

theorem L0134W_nonneg : ∀ i, 0 ≤ (L0134Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0134Wq i).toQ := by fin_cases i <;> norm_num [L0134Wq, QR.toQ]
  exact h

theorem L0134Shape : L0134Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0134Hlo : ∀ i, ((L0134Lo i).toQ : ℝ) ≤ ((L0134Cq i).toQ : ℝ) := by
  intro i
  have h : (L0134Lo i).toQ ≤ (L0134Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0134Hhi : ∀ i, ((L0134Cq i).toQ : ℝ) ≤ ((L0134Hi i).toQ : ℝ) := by
  intro i
  have h : (L0134Cq i).toQ ≤ (L0134Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0134Hwlo : ∀ i, ((L0134Cq i).toQ : ℝ) - ((L0134Lo i).toQ : ℝ) ≤ ((L0134Wq i).toQ : ℝ) := by
  intro i
  have h : (L0134Cq i).toQ - (L0134Lo i).toQ ≤ (L0134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0134Hwhi : ∀ i, ((L0134Hi i).toQ : ℝ) - ((L0134Cq i).toQ : ℝ) ≤ ((L0134Wq i).toQ : ℝ) := by
  intro i
  have h : (L0134Hi i).toQ - (L0134Cq i).toQ ≤ (L0134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0134Ctx : NLCtx L0134Cert :=
  mkCtx L0134Cert L0134Hlo L0134Hhi L0134Hwlo L0134Hwhi

/-- **The packed terminal accepts `L0134`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0134Term : pCheckTerm L0134W L0134Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0134TermPos : ∀ x ∈ L0134Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0134Ctx) L0134W_le L0134W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0134Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0134Shape pshapes_len)
    L0134Shape hpos hfoldPS L0134Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0134Bank {x : Fin 6 → ℝ} (hx : x ∈ L0134Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0134TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0135 -/

def L0135Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0135Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0135Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0135Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0135Cert : NLICert6 := mkRad2Cert L0135Lo L0135Hi L0135Cq L0135Wq

def L0135W : Fin 6 → PInt := rad2W L0135Cert

theorem L0135W_le : ∀ i, (L0135Cert.wq i).toQ ≤ (L0135W i).toQ := rad2W_le _

theorem L0135W_nonneg : ∀ i, 0 ≤ (L0135Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0135Wq i).toQ := by fin_cases i <;> norm_num [L0135Wq, QR.toQ]
  exact h

theorem L0135Shape : L0135Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0135Hlo : ∀ i, ((L0135Lo i).toQ : ℝ) ≤ ((L0135Cq i).toQ : ℝ) := by
  intro i
  have h : (L0135Lo i).toQ ≤ (L0135Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0135Hhi : ∀ i, ((L0135Cq i).toQ : ℝ) ≤ ((L0135Hi i).toQ : ℝ) := by
  intro i
  have h : (L0135Cq i).toQ ≤ (L0135Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0135Hwlo : ∀ i, ((L0135Cq i).toQ : ℝ) - ((L0135Lo i).toQ : ℝ) ≤ ((L0135Wq i).toQ : ℝ) := by
  intro i
  have h : (L0135Cq i).toQ - (L0135Lo i).toQ ≤ (L0135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0135Hwhi : ∀ i, ((L0135Hi i).toQ : ℝ) - ((L0135Cq i).toQ : ℝ) ≤ ((L0135Wq i).toQ : ℝ) := by
  intro i
  have h : (L0135Hi i).toQ - (L0135Cq i).toQ ≤ (L0135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0135Ctx : NLCtx L0135Cert :=
  mkCtx L0135Cert L0135Hlo L0135Hhi L0135Hwlo L0135Hwhi

/-- **The packed terminal accepts `L0135`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0135Term : pCheckTerm L0135W L0135Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0135TermPos : ∀ x ∈ L0135Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0135Ctx) L0135W_le L0135W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0135Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0135Shape pshapes_len)
    L0135Shape hpos hfoldPS L0135Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0135Bank {x : Fin 6 → ℝ} (hx : x ∈ L0135Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0135TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0136 -/

def L0136Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0136Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0136Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0136Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0136Cert : NLICert6 := mkRad2Cert L0136Lo L0136Hi L0136Cq L0136Wq

def L0136W : Fin 6 → PInt := rad2W L0136Cert

theorem L0136W_le : ∀ i, (L0136Cert.wq i).toQ ≤ (L0136W i).toQ := rad2W_le _

theorem L0136W_nonneg : ∀ i, 0 ≤ (L0136Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0136Wq i).toQ := by fin_cases i <;> norm_num [L0136Wq, QR.toQ]
  exact h

theorem L0136Shape : L0136Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0136Hlo : ∀ i, ((L0136Lo i).toQ : ℝ) ≤ ((L0136Cq i).toQ : ℝ) := by
  intro i
  have h : (L0136Lo i).toQ ≤ (L0136Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0136Hhi : ∀ i, ((L0136Cq i).toQ : ℝ) ≤ ((L0136Hi i).toQ : ℝ) := by
  intro i
  have h : (L0136Cq i).toQ ≤ (L0136Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0136Hwlo : ∀ i, ((L0136Cq i).toQ : ℝ) - ((L0136Lo i).toQ : ℝ) ≤ ((L0136Wq i).toQ : ℝ) := by
  intro i
  have h : (L0136Cq i).toQ - (L0136Lo i).toQ ≤ (L0136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0136Hwhi : ∀ i, ((L0136Hi i).toQ : ℝ) - ((L0136Cq i).toQ : ℝ) ≤ ((L0136Wq i).toQ : ℝ) := by
  intro i
  have h : (L0136Hi i).toQ - (L0136Cq i).toQ ≤ (L0136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0136Ctx : NLCtx L0136Cert :=
  mkCtx L0136Cert L0136Hlo L0136Hhi L0136Hwlo L0136Hwhi

/-- **The packed terminal accepts `L0136`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0136Term : pCheckTerm L0136W L0136Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0136TermPos : ∀ x ∈ L0136Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0136Ctx) L0136W_le L0136W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0136Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0136Shape pshapes_len)
    L0136Shape hpos hfoldPS L0136Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0136Bank {x : Fin 6 → ℝ} (hx : x ∈ L0136Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0136TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0137 -/

def L0137Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0137Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0137Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0137Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0137Cert : NLICert6 := mkRad2Cert L0137Lo L0137Hi L0137Cq L0137Wq

def L0137W : Fin 6 → PInt := rad2W L0137Cert

theorem L0137W_le : ∀ i, (L0137Cert.wq i).toQ ≤ (L0137W i).toQ := rad2W_le _

theorem L0137W_nonneg : ∀ i, 0 ≤ (L0137Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0137Wq i).toQ := by fin_cases i <;> norm_num [L0137Wq, QR.toQ]
  exact h

theorem L0137Shape : L0137Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0137Hlo : ∀ i, ((L0137Lo i).toQ : ℝ) ≤ ((L0137Cq i).toQ : ℝ) := by
  intro i
  have h : (L0137Lo i).toQ ≤ (L0137Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0137Hhi : ∀ i, ((L0137Cq i).toQ : ℝ) ≤ ((L0137Hi i).toQ : ℝ) := by
  intro i
  have h : (L0137Cq i).toQ ≤ (L0137Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0137Hwlo : ∀ i, ((L0137Cq i).toQ : ℝ) - ((L0137Lo i).toQ : ℝ) ≤ ((L0137Wq i).toQ : ℝ) := by
  intro i
  have h : (L0137Cq i).toQ - (L0137Lo i).toQ ≤ (L0137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0137Hwhi : ∀ i, ((L0137Hi i).toQ : ℝ) - ((L0137Cq i).toQ : ℝ) ≤ ((L0137Wq i).toQ : ℝ) := by
  intro i
  have h : (L0137Hi i).toQ - (L0137Cq i).toQ ≤ (L0137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0137Ctx : NLCtx L0137Cert :=
  mkCtx L0137Cert L0137Hlo L0137Hhi L0137Hwlo L0137Hwhi

/-- **The packed terminal accepts `L0137`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0137Term : pCheckTerm L0137W L0137Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0137TermPos : ∀ x ∈ L0137Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0137Ctx) L0137W_le L0137W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0137Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0137Shape pshapes_len)
    L0137Shape hpos hfoldPS L0137Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0137Bank {x : Fin 6 → ℝ} (hx : x ∈ L0137Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0137TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0138 -/

def L0138Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0138Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0138Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0138Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0138Cert : NLICert6 := mkRad2Cert L0138Lo L0138Hi L0138Cq L0138Wq

def L0138W : Fin 6 → PInt := rad2W L0138Cert

theorem L0138W_le : ∀ i, (L0138Cert.wq i).toQ ≤ (L0138W i).toQ := rad2W_le _

theorem L0138W_nonneg : ∀ i, 0 ≤ (L0138Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0138Wq i).toQ := by fin_cases i <;> norm_num [L0138Wq, QR.toQ]
  exact h

theorem L0138Shape : L0138Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0138Hlo : ∀ i, ((L0138Lo i).toQ : ℝ) ≤ ((L0138Cq i).toQ : ℝ) := by
  intro i
  have h : (L0138Lo i).toQ ≤ (L0138Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0138Hhi : ∀ i, ((L0138Cq i).toQ : ℝ) ≤ ((L0138Hi i).toQ : ℝ) := by
  intro i
  have h : (L0138Cq i).toQ ≤ (L0138Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0138Hwlo : ∀ i, ((L0138Cq i).toQ : ℝ) - ((L0138Lo i).toQ : ℝ) ≤ ((L0138Wq i).toQ : ℝ) := by
  intro i
  have h : (L0138Cq i).toQ - (L0138Lo i).toQ ≤ (L0138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0138Hwhi : ∀ i, ((L0138Hi i).toQ : ℝ) - ((L0138Cq i).toQ : ℝ) ≤ ((L0138Wq i).toQ : ℝ) := by
  intro i
  have h : (L0138Hi i).toQ - (L0138Cq i).toQ ≤ (L0138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0138Ctx : NLCtx L0138Cert :=
  mkCtx L0138Cert L0138Hlo L0138Hhi L0138Hwlo L0138Hwhi

/-- **The packed terminal accepts `L0138`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0138Term : pCheckTerm L0138W L0138Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0138TermPos : ∀ x ∈ L0138Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0138Ctx) L0138W_le L0138W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0138Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0138Shape pshapes_len)
    L0138Shape hpos hfoldPS L0138Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0138Bank {x : Fin 6 → ℝ} (hx : x ∈ L0138Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0138TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0139 -/

def L0139Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0139Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0139Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0139Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0139Cert : NLICert6 := mkRad2Cert L0139Lo L0139Hi L0139Cq L0139Wq

def L0139W : Fin 6 → PInt := rad2W L0139Cert

theorem L0139W_le : ∀ i, (L0139Cert.wq i).toQ ≤ (L0139W i).toQ := rad2W_le _

theorem L0139W_nonneg : ∀ i, 0 ≤ (L0139Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0139Wq i).toQ := by fin_cases i <;> norm_num [L0139Wq, QR.toQ]
  exact h

theorem L0139Shape : L0139Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0139Hlo : ∀ i, ((L0139Lo i).toQ : ℝ) ≤ ((L0139Cq i).toQ : ℝ) := by
  intro i
  have h : (L0139Lo i).toQ ≤ (L0139Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0139Hhi : ∀ i, ((L0139Cq i).toQ : ℝ) ≤ ((L0139Hi i).toQ : ℝ) := by
  intro i
  have h : (L0139Cq i).toQ ≤ (L0139Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0139Hwlo : ∀ i, ((L0139Cq i).toQ : ℝ) - ((L0139Lo i).toQ : ℝ) ≤ ((L0139Wq i).toQ : ℝ) := by
  intro i
  have h : (L0139Cq i).toQ - (L0139Lo i).toQ ≤ (L0139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0139Hwhi : ∀ i, ((L0139Hi i).toQ : ℝ) - ((L0139Cq i).toQ : ℝ) ≤ ((L0139Wq i).toQ : ℝ) := by
  intro i
  have h : (L0139Hi i).toQ - (L0139Cq i).toQ ≤ (L0139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0139Ctx : NLCtx L0139Cert :=
  mkCtx L0139Cert L0139Hlo L0139Hhi L0139Hwlo L0139Hwhi

/-- **The packed terminal accepts `L0139`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0139Term : pCheckTerm L0139W L0139Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0139TermPos : ∀ x ∈ L0139Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0139Ctx) L0139W_le L0139W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0139Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0139Shape pshapes_len)
    L0139Shape hpos hfoldPS L0139Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0139Bank {x : Fin 6 → ℝ} (hx : x ∈ L0139Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0139TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0140 -/

def L0140Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0140Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0140Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0140Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0140Cert : NLICert6 := mkRad2Cert L0140Lo L0140Hi L0140Cq L0140Wq

def L0140W : Fin 6 → PInt := rad2W L0140Cert

theorem L0140W_le : ∀ i, (L0140Cert.wq i).toQ ≤ (L0140W i).toQ := rad2W_le _

theorem L0140W_nonneg : ∀ i, 0 ≤ (L0140Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0140Wq i).toQ := by fin_cases i <;> norm_num [L0140Wq, QR.toQ]
  exact h

theorem L0140Shape : L0140Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0140Hlo : ∀ i, ((L0140Lo i).toQ : ℝ) ≤ ((L0140Cq i).toQ : ℝ) := by
  intro i
  have h : (L0140Lo i).toQ ≤ (L0140Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0140Hhi : ∀ i, ((L0140Cq i).toQ : ℝ) ≤ ((L0140Hi i).toQ : ℝ) := by
  intro i
  have h : (L0140Cq i).toQ ≤ (L0140Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0140Hwlo : ∀ i, ((L0140Cq i).toQ : ℝ) - ((L0140Lo i).toQ : ℝ) ≤ ((L0140Wq i).toQ : ℝ) := by
  intro i
  have h : (L0140Cq i).toQ - (L0140Lo i).toQ ≤ (L0140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0140Hwhi : ∀ i, ((L0140Hi i).toQ : ℝ) - ((L0140Cq i).toQ : ℝ) ≤ ((L0140Wq i).toQ : ℝ) := by
  intro i
  have h : (L0140Hi i).toQ - (L0140Cq i).toQ ≤ (L0140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0140Ctx : NLCtx L0140Cert :=
  mkCtx L0140Cert L0140Hlo L0140Hhi L0140Hwlo L0140Hwhi

/-- **The packed terminal accepts `L0140`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0140Term : pCheckTerm L0140W L0140Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0140TermPos : ∀ x ∈ L0140Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0140Ctx) L0140W_le L0140W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0140Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0140Shape pshapes_len)
    L0140Shape hpos hfoldPS L0140Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0140Bank {x : Fin 6 → ℝ} (hx : x ∈ L0140Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0140TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0141 -/

def L0141Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0141Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0141Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0141Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0141Cert : NLICert6 := mkRad2Cert L0141Lo L0141Hi L0141Cq L0141Wq

def L0141W : Fin 6 → PInt := rad2W L0141Cert

theorem L0141W_le : ∀ i, (L0141Cert.wq i).toQ ≤ (L0141W i).toQ := rad2W_le _

theorem L0141W_nonneg : ∀ i, 0 ≤ (L0141Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0141Wq i).toQ := by fin_cases i <;> norm_num [L0141Wq, QR.toQ]
  exact h

theorem L0141Shape : L0141Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0141Hlo : ∀ i, ((L0141Lo i).toQ : ℝ) ≤ ((L0141Cq i).toQ : ℝ) := by
  intro i
  have h : (L0141Lo i).toQ ≤ (L0141Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0141Hhi : ∀ i, ((L0141Cq i).toQ : ℝ) ≤ ((L0141Hi i).toQ : ℝ) := by
  intro i
  have h : (L0141Cq i).toQ ≤ (L0141Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0141Hwlo : ∀ i, ((L0141Cq i).toQ : ℝ) - ((L0141Lo i).toQ : ℝ) ≤ ((L0141Wq i).toQ : ℝ) := by
  intro i
  have h : (L0141Cq i).toQ - (L0141Lo i).toQ ≤ (L0141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0141Hwhi : ∀ i, ((L0141Hi i).toQ : ℝ) - ((L0141Cq i).toQ : ℝ) ≤ ((L0141Wq i).toQ : ℝ) := by
  intro i
  have h : (L0141Hi i).toQ - (L0141Cq i).toQ ≤ (L0141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0141Ctx : NLCtx L0141Cert :=
  mkCtx L0141Cert L0141Hlo L0141Hhi L0141Hwlo L0141Hwhi

/-- **The packed terminal accepts `L0141`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0141Term : pCheckTerm L0141W L0141Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0141TermPos : ∀ x ∈ L0141Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0141Ctx) L0141W_le L0141W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0141Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0141Shape pshapes_len)
    L0141Shape hpos hfoldPS L0141Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0141Bank {x : Fin 6 → ℝ} (hx : x ∈ L0141Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0141TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0142 -/

def L0142Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0142Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0142Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0142Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0142Cert : NLICert6 := mkRad2Cert L0142Lo L0142Hi L0142Cq L0142Wq

def L0142W : Fin 6 → PInt := rad2W L0142Cert

theorem L0142W_le : ∀ i, (L0142Cert.wq i).toQ ≤ (L0142W i).toQ := rad2W_le _

theorem L0142W_nonneg : ∀ i, 0 ≤ (L0142Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0142Wq i).toQ := by fin_cases i <;> norm_num [L0142Wq, QR.toQ]
  exact h

theorem L0142Shape : L0142Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0142Hlo : ∀ i, ((L0142Lo i).toQ : ℝ) ≤ ((L0142Cq i).toQ : ℝ) := by
  intro i
  have h : (L0142Lo i).toQ ≤ (L0142Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0142Hhi : ∀ i, ((L0142Cq i).toQ : ℝ) ≤ ((L0142Hi i).toQ : ℝ) := by
  intro i
  have h : (L0142Cq i).toQ ≤ (L0142Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0142Hwlo : ∀ i, ((L0142Cq i).toQ : ℝ) - ((L0142Lo i).toQ : ℝ) ≤ ((L0142Wq i).toQ : ℝ) := by
  intro i
  have h : (L0142Cq i).toQ - (L0142Lo i).toQ ≤ (L0142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0142Hwhi : ∀ i, ((L0142Hi i).toQ : ℝ) - ((L0142Cq i).toQ : ℝ) ≤ ((L0142Wq i).toQ : ℝ) := by
  intro i
  have h : (L0142Hi i).toQ - (L0142Cq i).toQ ≤ (L0142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0142Ctx : NLCtx L0142Cert :=
  mkCtx L0142Cert L0142Hlo L0142Hhi L0142Hwlo L0142Hwhi

/-- **The packed terminal accepts `L0142`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0142Term : pCheckTerm L0142W L0142Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0142TermPos : ∀ x ∈ L0142Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0142Ctx) L0142W_le L0142W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0142Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0142Shape pshapes_len)
    L0142Shape hpos hfoldPS L0142Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0142Bank {x : Fin 6 → ℝ} (hx : x ∈ L0142Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0142TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0143 -/

def L0143Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0143Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0143Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0143Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0143Cert : NLICert6 := mkRad2Cert L0143Lo L0143Hi L0143Cq L0143Wq

def L0143W : Fin 6 → PInt := rad2W L0143Cert

theorem L0143W_le : ∀ i, (L0143Cert.wq i).toQ ≤ (L0143W i).toQ := rad2W_le _

theorem L0143W_nonneg : ∀ i, 0 ≤ (L0143Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0143Wq i).toQ := by fin_cases i <;> norm_num [L0143Wq, QR.toQ]
  exact h

theorem L0143Shape : L0143Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0143Hlo : ∀ i, ((L0143Lo i).toQ : ℝ) ≤ ((L0143Cq i).toQ : ℝ) := by
  intro i
  have h : (L0143Lo i).toQ ≤ (L0143Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0143Hhi : ∀ i, ((L0143Cq i).toQ : ℝ) ≤ ((L0143Hi i).toQ : ℝ) := by
  intro i
  have h : (L0143Cq i).toQ ≤ (L0143Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0143Hwlo : ∀ i, ((L0143Cq i).toQ : ℝ) - ((L0143Lo i).toQ : ℝ) ≤ ((L0143Wq i).toQ : ℝ) := by
  intro i
  have h : (L0143Cq i).toQ - (L0143Lo i).toQ ≤ (L0143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0143Hwhi : ∀ i, ((L0143Hi i).toQ : ℝ) - ((L0143Cq i).toQ : ℝ) ≤ ((L0143Wq i).toQ : ℝ) := by
  intro i
  have h : (L0143Hi i).toQ - (L0143Cq i).toQ ≤ (L0143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0143Ctx : NLCtx L0143Cert :=
  mkCtx L0143Cert L0143Hlo L0143Hhi L0143Hwlo L0143Hwhi

/-- **The packed terminal accepts `L0143`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0143Term : pCheckTerm L0143W L0143Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0143TermPos : ∀ x ∈ L0143Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0143Ctx) L0143W_le L0143W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0143Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0143Shape pshapes_len)
    L0143Shape hpos hfoldPS L0143Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0143Bank {x : Fin 6 → ℝ} (hx : x ∈ L0143Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0143TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
