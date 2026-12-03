/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_058 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0928 -/

def L0928Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0928Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0928Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0928Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0928Cert : NLICert6 := mkRad2Cert L0928Lo L0928Hi L0928Cq L0928Wq

def L0928W : Fin 6 → PInt := rad2W L0928Cert

theorem L0928W_le : ∀ i, (L0928Cert.wq i).toQ ≤ (L0928W i).toQ := rad2W_le _

theorem L0928W_nonneg : ∀ i, 0 ≤ (L0928Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0928Wq i).toQ := by fin_cases i <;> norm_num [L0928Wq, QR.toQ]
  exact h

theorem L0928Shape : L0928Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0928Hlo : ∀ i, ((L0928Lo i).toQ : ℝ) ≤ ((L0928Cq i).toQ : ℝ) := by
  intro i
  have h : (L0928Lo i).toQ ≤ (L0928Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0928Hhi : ∀ i, ((L0928Cq i).toQ : ℝ) ≤ ((L0928Hi i).toQ : ℝ) := by
  intro i
  have h : (L0928Cq i).toQ ≤ (L0928Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0928Hwlo : ∀ i, ((L0928Cq i).toQ : ℝ) - ((L0928Lo i).toQ : ℝ) ≤ ((L0928Wq i).toQ : ℝ) := by
  intro i
  have h : (L0928Cq i).toQ - (L0928Lo i).toQ ≤ (L0928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0928Hwhi : ∀ i, ((L0928Hi i).toQ : ℝ) - ((L0928Cq i).toQ : ℝ) ≤ ((L0928Wq i).toQ : ℝ) := by
  intro i
  have h : (L0928Hi i).toQ - (L0928Cq i).toQ ≤ (L0928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0928Ctx : NLCtx L0928Cert :=
  mkCtx L0928Cert L0928Hlo L0928Hhi L0928Hwlo L0928Hwhi

/-- **The packed terminal accepts `L0928`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0928Term : pCheckTerm L0928W L0928Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0928TermPos : ∀ x ∈ L0928Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0928Ctx) L0928W_le L0928W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0928Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0928Shape pshapes_len)
    L0928Shape hpos hfoldPS L0928Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0928Bank {x : Fin 6 → ℝ} (hx : x ∈ L0928Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0928TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0929 -/

def L0929Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0929Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0929Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0929Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0929Cert : NLICert6 := mkRad2Cert L0929Lo L0929Hi L0929Cq L0929Wq

def L0929W : Fin 6 → PInt := rad2W L0929Cert

theorem L0929W_le : ∀ i, (L0929Cert.wq i).toQ ≤ (L0929W i).toQ := rad2W_le _

theorem L0929W_nonneg : ∀ i, 0 ≤ (L0929Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0929Wq i).toQ := by fin_cases i <;> norm_num [L0929Wq, QR.toQ]
  exact h

theorem L0929Shape : L0929Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0929Hlo : ∀ i, ((L0929Lo i).toQ : ℝ) ≤ ((L0929Cq i).toQ : ℝ) := by
  intro i
  have h : (L0929Lo i).toQ ≤ (L0929Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0929Hhi : ∀ i, ((L0929Cq i).toQ : ℝ) ≤ ((L0929Hi i).toQ : ℝ) := by
  intro i
  have h : (L0929Cq i).toQ ≤ (L0929Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0929Hwlo : ∀ i, ((L0929Cq i).toQ : ℝ) - ((L0929Lo i).toQ : ℝ) ≤ ((L0929Wq i).toQ : ℝ) := by
  intro i
  have h : (L0929Cq i).toQ - (L0929Lo i).toQ ≤ (L0929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0929Hwhi : ∀ i, ((L0929Hi i).toQ : ℝ) - ((L0929Cq i).toQ : ℝ) ≤ ((L0929Wq i).toQ : ℝ) := by
  intro i
  have h : (L0929Hi i).toQ - (L0929Cq i).toQ ≤ (L0929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0929Ctx : NLCtx L0929Cert :=
  mkCtx L0929Cert L0929Hlo L0929Hhi L0929Hwlo L0929Hwhi

/-- **The packed terminal accepts `L0929`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0929Term : pCheckTerm L0929W L0929Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0929TermPos : ∀ x ∈ L0929Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0929Ctx) L0929W_le L0929W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0929Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0929Shape pshapes_len)
    L0929Shape hpos hfoldPS L0929Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0929Bank {x : Fin 6 → ℝ} (hx : x ∈ L0929Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0929TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0930 -/

def L0930Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0930Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0930Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0930Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0930Cert : NLICert6 := mkRad2Cert L0930Lo L0930Hi L0930Cq L0930Wq

def L0930W : Fin 6 → PInt := rad2W L0930Cert

theorem L0930W_le : ∀ i, (L0930Cert.wq i).toQ ≤ (L0930W i).toQ := rad2W_le _

theorem L0930W_nonneg : ∀ i, 0 ≤ (L0930Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0930Wq i).toQ := by fin_cases i <;> norm_num [L0930Wq, QR.toQ]
  exact h

theorem L0930Shape : L0930Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0930Hlo : ∀ i, ((L0930Lo i).toQ : ℝ) ≤ ((L0930Cq i).toQ : ℝ) := by
  intro i
  have h : (L0930Lo i).toQ ≤ (L0930Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0930Hhi : ∀ i, ((L0930Cq i).toQ : ℝ) ≤ ((L0930Hi i).toQ : ℝ) := by
  intro i
  have h : (L0930Cq i).toQ ≤ (L0930Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0930Hwlo : ∀ i, ((L0930Cq i).toQ : ℝ) - ((L0930Lo i).toQ : ℝ) ≤ ((L0930Wq i).toQ : ℝ) := by
  intro i
  have h : (L0930Cq i).toQ - (L0930Lo i).toQ ≤ (L0930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0930Hwhi : ∀ i, ((L0930Hi i).toQ : ℝ) - ((L0930Cq i).toQ : ℝ) ≤ ((L0930Wq i).toQ : ℝ) := by
  intro i
  have h : (L0930Hi i).toQ - (L0930Cq i).toQ ≤ (L0930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0930Ctx : NLCtx L0930Cert :=
  mkCtx L0930Cert L0930Hlo L0930Hhi L0930Hwlo L0930Hwhi

/-- **The packed terminal accepts `L0930`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0930Term : pCheckTerm L0930W L0930Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0930TermPos : ∀ x ∈ L0930Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0930Ctx) L0930W_le L0930W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0930Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0930Shape pshapes_len)
    L0930Shape hpos hfoldPS L0930Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0930Bank {x : Fin 6 → ℝ} (hx : x ∈ L0930Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0930TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0931 -/

def L0931Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0931Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0931Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0931Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0931Cert : NLICert6 := mkRad2Cert L0931Lo L0931Hi L0931Cq L0931Wq

def L0931W : Fin 6 → PInt := rad2W L0931Cert

theorem L0931W_le : ∀ i, (L0931Cert.wq i).toQ ≤ (L0931W i).toQ := rad2W_le _

theorem L0931W_nonneg : ∀ i, 0 ≤ (L0931Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0931Wq i).toQ := by fin_cases i <;> norm_num [L0931Wq, QR.toQ]
  exact h

theorem L0931Shape : L0931Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0931Hlo : ∀ i, ((L0931Lo i).toQ : ℝ) ≤ ((L0931Cq i).toQ : ℝ) := by
  intro i
  have h : (L0931Lo i).toQ ≤ (L0931Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0931Hhi : ∀ i, ((L0931Cq i).toQ : ℝ) ≤ ((L0931Hi i).toQ : ℝ) := by
  intro i
  have h : (L0931Cq i).toQ ≤ (L0931Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0931Hwlo : ∀ i, ((L0931Cq i).toQ : ℝ) - ((L0931Lo i).toQ : ℝ) ≤ ((L0931Wq i).toQ : ℝ) := by
  intro i
  have h : (L0931Cq i).toQ - (L0931Lo i).toQ ≤ (L0931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0931Hwhi : ∀ i, ((L0931Hi i).toQ : ℝ) - ((L0931Cq i).toQ : ℝ) ≤ ((L0931Wq i).toQ : ℝ) := by
  intro i
  have h : (L0931Hi i).toQ - (L0931Cq i).toQ ≤ (L0931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0931Ctx : NLCtx L0931Cert :=
  mkCtx L0931Cert L0931Hlo L0931Hhi L0931Hwlo L0931Hwhi

/-- **The packed terminal accepts `L0931`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0931Term : pCheckTerm L0931W L0931Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0931TermPos : ∀ x ∈ L0931Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0931Ctx) L0931W_le L0931W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0931Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0931Shape pshapes_len)
    L0931Shape hpos hfoldPS L0931Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0931Bank {x : Fin 6 → ℝ} (hx : x ∈ L0931Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0931TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0932 -/

def L0932Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0932Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0932Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0932Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0932Cert : NLICert6 := mkRad2Cert L0932Lo L0932Hi L0932Cq L0932Wq

def L0932W : Fin 6 → PInt := rad2W L0932Cert

theorem L0932W_le : ∀ i, (L0932Cert.wq i).toQ ≤ (L0932W i).toQ := rad2W_le _

theorem L0932W_nonneg : ∀ i, 0 ≤ (L0932Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0932Wq i).toQ := by fin_cases i <;> norm_num [L0932Wq, QR.toQ]
  exact h

theorem L0932Shape : L0932Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0932Hlo : ∀ i, ((L0932Lo i).toQ : ℝ) ≤ ((L0932Cq i).toQ : ℝ) := by
  intro i
  have h : (L0932Lo i).toQ ≤ (L0932Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0932Hhi : ∀ i, ((L0932Cq i).toQ : ℝ) ≤ ((L0932Hi i).toQ : ℝ) := by
  intro i
  have h : (L0932Cq i).toQ ≤ (L0932Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0932Hwlo : ∀ i, ((L0932Cq i).toQ : ℝ) - ((L0932Lo i).toQ : ℝ) ≤ ((L0932Wq i).toQ : ℝ) := by
  intro i
  have h : (L0932Cq i).toQ - (L0932Lo i).toQ ≤ (L0932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0932Hwhi : ∀ i, ((L0932Hi i).toQ : ℝ) - ((L0932Cq i).toQ : ℝ) ≤ ((L0932Wq i).toQ : ℝ) := by
  intro i
  have h : (L0932Hi i).toQ - (L0932Cq i).toQ ≤ (L0932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0932Ctx : NLCtx L0932Cert :=
  mkCtx L0932Cert L0932Hlo L0932Hhi L0932Hwlo L0932Hwhi

/-- **The packed terminal accepts `L0932`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0932Term : pCheckTerm L0932W L0932Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0932TermPos : ∀ x ∈ L0932Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0932Ctx) L0932W_le L0932W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0932Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0932Shape pshapes_len)
    L0932Shape hpos hfoldPS L0932Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0932Bank {x : Fin 6 → ℝ} (hx : x ∈ L0932Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0932TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0933 -/

def L0933Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0933Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0933Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0933Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0933Cert : NLICert6 := mkRad2Cert L0933Lo L0933Hi L0933Cq L0933Wq

def L0933W : Fin 6 → PInt := rad2W L0933Cert

theorem L0933W_le : ∀ i, (L0933Cert.wq i).toQ ≤ (L0933W i).toQ := rad2W_le _

theorem L0933W_nonneg : ∀ i, 0 ≤ (L0933Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0933Wq i).toQ := by fin_cases i <;> norm_num [L0933Wq, QR.toQ]
  exact h

theorem L0933Shape : L0933Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0933Hlo : ∀ i, ((L0933Lo i).toQ : ℝ) ≤ ((L0933Cq i).toQ : ℝ) := by
  intro i
  have h : (L0933Lo i).toQ ≤ (L0933Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0933Hhi : ∀ i, ((L0933Cq i).toQ : ℝ) ≤ ((L0933Hi i).toQ : ℝ) := by
  intro i
  have h : (L0933Cq i).toQ ≤ (L0933Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0933Hwlo : ∀ i, ((L0933Cq i).toQ : ℝ) - ((L0933Lo i).toQ : ℝ) ≤ ((L0933Wq i).toQ : ℝ) := by
  intro i
  have h : (L0933Cq i).toQ - (L0933Lo i).toQ ≤ (L0933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0933Hwhi : ∀ i, ((L0933Hi i).toQ : ℝ) - ((L0933Cq i).toQ : ℝ) ≤ ((L0933Wq i).toQ : ℝ) := by
  intro i
  have h : (L0933Hi i).toQ - (L0933Cq i).toQ ≤ (L0933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0933Ctx : NLCtx L0933Cert :=
  mkCtx L0933Cert L0933Hlo L0933Hhi L0933Hwlo L0933Hwhi

/-- **The packed terminal accepts `L0933`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0933Term : pCheckTerm L0933W L0933Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0933TermPos : ∀ x ∈ L0933Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0933Ctx) L0933W_le L0933W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0933Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0933Shape pshapes_len)
    L0933Shape hpos hfoldPS L0933Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0933Bank {x : Fin 6 → ℝ} (hx : x ∈ L0933Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0933TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0934 -/

def L0934Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0934Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0934Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0934Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0934Cert : NLICert6 := mkRad2Cert L0934Lo L0934Hi L0934Cq L0934Wq

def L0934W : Fin 6 → PInt := rad2W L0934Cert

theorem L0934W_le : ∀ i, (L0934Cert.wq i).toQ ≤ (L0934W i).toQ := rad2W_le _

theorem L0934W_nonneg : ∀ i, 0 ≤ (L0934Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0934Wq i).toQ := by fin_cases i <;> norm_num [L0934Wq, QR.toQ]
  exact h

theorem L0934Shape : L0934Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0934Hlo : ∀ i, ((L0934Lo i).toQ : ℝ) ≤ ((L0934Cq i).toQ : ℝ) := by
  intro i
  have h : (L0934Lo i).toQ ≤ (L0934Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0934Hhi : ∀ i, ((L0934Cq i).toQ : ℝ) ≤ ((L0934Hi i).toQ : ℝ) := by
  intro i
  have h : (L0934Cq i).toQ ≤ (L0934Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0934Hwlo : ∀ i, ((L0934Cq i).toQ : ℝ) - ((L0934Lo i).toQ : ℝ) ≤ ((L0934Wq i).toQ : ℝ) := by
  intro i
  have h : (L0934Cq i).toQ - (L0934Lo i).toQ ≤ (L0934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0934Hwhi : ∀ i, ((L0934Hi i).toQ : ℝ) - ((L0934Cq i).toQ : ℝ) ≤ ((L0934Wq i).toQ : ℝ) := by
  intro i
  have h : (L0934Hi i).toQ - (L0934Cq i).toQ ≤ (L0934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0934Ctx : NLCtx L0934Cert :=
  mkCtx L0934Cert L0934Hlo L0934Hhi L0934Hwlo L0934Hwhi

/-- **The packed terminal accepts `L0934`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0934Term : pCheckTerm L0934W L0934Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0934TermPos : ∀ x ∈ L0934Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0934Ctx) L0934W_le L0934W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0934Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0934Shape pshapes_len)
    L0934Shape hpos hfoldPS L0934Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0934Bank {x : Fin 6 → ℝ} (hx : x ∈ L0934Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0934TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0935 -/

def L0935Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0935Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0935Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0935Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0935Cert : NLICert6 := mkRad2Cert L0935Lo L0935Hi L0935Cq L0935Wq

def L0935W : Fin 6 → PInt := rad2W L0935Cert

theorem L0935W_le : ∀ i, (L0935Cert.wq i).toQ ≤ (L0935W i).toQ := rad2W_le _

theorem L0935W_nonneg : ∀ i, 0 ≤ (L0935Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0935Wq i).toQ := by fin_cases i <;> norm_num [L0935Wq, QR.toQ]
  exact h

theorem L0935Shape : L0935Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0935Hlo : ∀ i, ((L0935Lo i).toQ : ℝ) ≤ ((L0935Cq i).toQ : ℝ) := by
  intro i
  have h : (L0935Lo i).toQ ≤ (L0935Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0935Hhi : ∀ i, ((L0935Cq i).toQ : ℝ) ≤ ((L0935Hi i).toQ : ℝ) := by
  intro i
  have h : (L0935Cq i).toQ ≤ (L0935Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0935Hwlo : ∀ i, ((L0935Cq i).toQ : ℝ) - ((L0935Lo i).toQ : ℝ) ≤ ((L0935Wq i).toQ : ℝ) := by
  intro i
  have h : (L0935Cq i).toQ - (L0935Lo i).toQ ≤ (L0935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0935Hwhi : ∀ i, ((L0935Hi i).toQ : ℝ) - ((L0935Cq i).toQ : ℝ) ≤ ((L0935Wq i).toQ : ℝ) := by
  intro i
  have h : (L0935Hi i).toQ - (L0935Cq i).toQ ≤ (L0935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0935Ctx : NLCtx L0935Cert :=
  mkCtx L0935Cert L0935Hlo L0935Hhi L0935Hwlo L0935Hwhi

/-- **The packed terminal accepts `L0935`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0935Term : pCheckTerm L0935W L0935Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0935TermPos : ∀ x ∈ L0935Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0935Ctx) L0935W_le L0935W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0935Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0935Shape pshapes_len)
    L0935Shape hpos hfoldPS L0935Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0935Bank {x : Fin 6 → ℝ} (hx : x ∈ L0935Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0935TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0936 -/

def L0936Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0936Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0936Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0936Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0936Cert : NLICert6 := mkRad2Cert L0936Lo L0936Hi L0936Cq L0936Wq

def L0936W : Fin 6 → PInt := rad2W L0936Cert

theorem L0936W_le : ∀ i, (L0936Cert.wq i).toQ ≤ (L0936W i).toQ := rad2W_le _

theorem L0936W_nonneg : ∀ i, 0 ≤ (L0936Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0936Wq i).toQ := by fin_cases i <;> norm_num [L0936Wq, QR.toQ]
  exact h

theorem L0936Shape : L0936Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0936Hlo : ∀ i, ((L0936Lo i).toQ : ℝ) ≤ ((L0936Cq i).toQ : ℝ) := by
  intro i
  have h : (L0936Lo i).toQ ≤ (L0936Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0936Hhi : ∀ i, ((L0936Cq i).toQ : ℝ) ≤ ((L0936Hi i).toQ : ℝ) := by
  intro i
  have h : (L0936Cq i).toQ ≤ (L0936Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0936Hwlo : ∀ i, ((L0936Cq i).toQ : ℝ) - ((L0936Lo i).toQ : ℝ) ≤ ((L0936Wq i).toQ : ℝ) := by
  intro i
  have h : (L0936Cq i).toQ - (L0936Lo i).toQ ≤ (L0936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0936Hwhi : ∀ i, ((L0936Hi i).toQ : ℝ) - ((L0936Cq i).toQ : ℝ) ≤ ((L0936Wq i).toQ : ℝ) := by
  intro i
  have h : (L0936Hi i).toQ - (L0936Cq i).toQ ≤ (L0936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0936Ctx : NLCtx L0936Cert :=
  mkCtx L0936Cert L0936Hlo L0936Hhi L0936Hwlo L0936Hwhi

/-- **The packed terminal accepts `L0936`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0936Term : pCheckTerm L0936W L0936Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0936TermPos : ∀ x ∈ L0936Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0936Ctx) L0936W_le L0936W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0936Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0936Shape pshapes_len)
    L0936Shape hpos hfoldPS L0936Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0936Bank {x : Fin 6 → ℝ} (hx : x ∈ L0936Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0936TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0937 -/

def L0937Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0937Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0937Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0937Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0937Cert : NLICert6 := mkRad2Cert L0937Lo L0937Hi L0937Cq L0937Wq

def L0937W : Fin 6 → PInt := rad2W L0937Cert

theorem L0937W_le : ∀ i, (L0937Cert.wq i).toQ ≤ (L0937W i).toQ := rad2W_le _

theorem L0937W_nonneg : ∀ i, 0 ≤ (L0937Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0937Wq i).toQ := by fin_cases i <;> norm_num [L0937Wq, QR.toQ]
  exact h

theorem L0937Shape : L0937Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0937Hlo : ∀ i, ((L0937Lo i).toQ : ℝ) ≤ ((L0937Cq i).toQ : ℝ) := by
  intro i
  have h : (L0937Lo i).toQ ≤ (L0937Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0937Hhi : ∀ i, ((L0937Cq i).toQ : ℝ) ≤ ((L0937Hi i).toQ : ℝ) := by
  intro i
  have h : (L0937Cq i).toQ ≤ (L0937Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0937Hwlo : ∀ i, ((L0937Cq i).toQ : ℝ) - ((L0937Lo i).toQ : ℝ) ≤ ((L0937Wq i).toQ : ℝ) := by
  intro i
  have h : (L0937Cq i).toQ - (L0937Lo i).toQ ≤ (L0937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0937Hwhi : ∀ i, ((L0937Hi i).toQ : ℝ) - ((L0937Cq i).toQ : ℝ) ≤ ((L0937Wq i).toQ : ℝ) := by
  intro i
  have h : (L0937Hi i).toQ - (L0937Cq i).toQ ≤ (L0937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0937Ctx : NLCtx L0937Cert :=
  mkCtx L0937Cert L0937Hlo L0937Hhi L0937Hwlo L0937Hwhi

/-- **The packed terminal accepts `L0937`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0937Term : pCheckTerm L0937W L0937Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0937TermPos : ∀ x ∈ L0937Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0937Ctx) L0937W_le L0937W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0937Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0937Shape pshapes_len)
    L0937Shape hpos hfoldPS L0937Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0937Bank {x : Fin 6 → ℝ} (hx : x ∈ L0937Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0937TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0938 -/

def L0938Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0938Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0938Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0938Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0938Cert : NLICert6 := mkRad2Cert L0938Lo L0938Hi L0938Cq L0938Wq

def L0938W : Fin 6 → PInt := rad2W L0938Cert

theorem L0938W_le : ∀ i, (L0938Cert.wq i).toQ ≤ (L0938W i).toQ := rad2W_le _

theorem L0938W_nonneg : ∀ i, 0 ≤ (L0938Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0938Wq i).toQ := by fin_cases i <;> norm_num [L0938Wq, QR.toQ]
  exact h

theorem L0938Shape : L0938Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0938Hlo : ∀ i, ((L0938Lo i).toQ : ℝ) ≤ ((L0938Cq i).toQ : ℝ) := by
  intro i
  have h : (L0938Lo i).toQ ≤ (L0938Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0938Hhi : ∀ i, ((L0938Cq i).toQ : ℝ) ≤ ((L0938Hi i).toQ : ℝ) := by
  intro i
  have h : (L0938Cq i).toQ ≤ (L0938Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0938Hwlo : ∀ i, ((L0938Cq i).toQ : ℝ) - ((L0938Lo i).toQ : ℝ) ≤ ((L0938Wq i).toQ : ℝ) := by
  intro i
  have h : (L0938Cq i).toQ - (L0938Lo i).toQ ≤ (L0938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0938Hwhi : ∀ i, ((L0938Hi i).toQ : ℝ) - ((L0938Cq i).toQ : ℝ) ≤ ((L0938Wq i).toQ : ℝ) := by
  intro i
  have h : (L0938Hi i).toQ - (L0938Cq i).toQ ≤ (L0938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0938Ctx : NLCtx L0938Cert :=
  mkCtx L0938Cert L0938Hlo L0938Hhi L0938Hwlo L0938Hwhi

/-- **The packed terminal accepts `L0938`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0938Term : pCheckTerm L0938W L0938Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0938TermPos : ∀ x ∈ L0938Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0938Ctx) L0938W_le L0938W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0938Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0938Shape pshapes_len)
    L0938Shape hpos hfoldPS L0938Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0938Bank {x : Fin 6 → ℝ} (hx : x ∈ L0938Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0938TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0939 -/

def L0939Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0939Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0939Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0939Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0939Cert : NLICert6 := mkRad2Cert L0939Lo L0939Hi L0939Cq L0939Wq

def L0939W : Fin 6 → PInt := rad2W L0939Cert

theorem L0939W_le : ∀ i, (L0939Cert.wq i).toQ ≤ (L0939W i).toQ := rad2W_le _

theorem L0939W_nonneg : ∀ i, 0 ≤ (L0939Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0939Wq i).toQ := by fin_cases i <;> norm_num [L0939Wq, QR.toQ]
  exact h

theorem L0939Shape : L0939Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0939Hlo : ∀ i, ((L0939Lo i).toQ : ℝ) ≤ ((L0939Cq i).toQ : ℝ) := by
  intro i
  have h : (L0939Lo i).toQ ≤ (L0939Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0939Hhi : ∀ i, ((L0939Cq i).toQ : ℝ) ≤ ((L0939Hi i).toQ : ℝ) := by
  intro i
  have h : (L0939Cq i).toQ ≤ (L0939Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0939Hwlo : ∀ i, ((L0939Cq i).toQ : ℝ) - ((L0939Lo i).toQ : ℝ) ≤ ((L0939Wq i).toQ : ℝ) := by
  intro i
  have h : (L0939Cq i).toQ - (L0939Lo i).toQ ≤ (L0939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0939Hwhi : ∀ i, ((L0939Hi i).toQ : ℝ) - ((L0939Cq i).toQ : ℝ) ≤ ((L0939Wq i).toQ : ℝ) := by
  intro i
  have h : (L0939Hi i).toQ - (L0939Cq i).toQ ≤ (L0939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0939Ctx : NLCtx L0939Cert :=
  mkCtx L0939Cert L0939Hlo L0939Hhi L0939Hwlo L0939Hwhi

/-- **The packed terminal accepts `L0939`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0939Term : pCheckTerm L0939W L0939Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0939TermPos : ∀ x ∈ L0939Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0939Ctx) L0939W_le L0939W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0939Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0939Shape pshapes_len)
    L0939Shape hpos hfoldPS L0939Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0939Bank {x : Fin 6 → ℝ} (hx : x ∈ L0939Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0939TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0940 -/

def L0940Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0940Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0940Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0940Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0940Cert : NLICert6 := mkRad2Cert L0940Lo L0940Hi L0940Cq L0940Wq

def L0940W : Fin 6 → PInt := rad2W L0940Cert

theorem L0940W_le : ∀ i, (L0940Cert.wq i).toQ ≤ (L0940W i).toQ := rad2W_le _

theorem L0940W_nonneg : ∀ i, 0 ≤ (L0940Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0940Wq i).toQ := by fin_cases i <;> norm_num [L0940Wq, QR.toQ]
  exact h

theorem L0940Shape : L0940Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0940Hlo : ∀ i, ((L0940Lo i).toQ : ℝ) ≤ ((L0940Cq i).toQ : ℝ) := by
  intro i
  have h : (L0940Lo i).toQ ≤ (L0940Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0940Hhi : ∀ i, ((L0940Cq i).toQ : ℝ) ≤ ((L0940Hi i).toQ : ℝ) := by
  intro i
  have h : (L0940Cq i).toQ ≤ (L0940Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0940Hwlo : ∀ i, ((L0940Cq i).toQ : ℝ) - ((L0940Lo i).toQ : ℝ) ≤ ((L0940Wq i).toQ : ℝ) := by
  intro i
  have h : (L0940Cq i).toQ - (L0940Lo i).toQ ≤ (L0940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0940Hwhi : ∀ i, ((L0940Hi i).toQ : ℝ) - ((L0940Cq i).toQ : ℝ) ≤ ((L0940Wq i).toQ : ℝ) := by
  intro i
  have h : (L0940Hi i).toQ - (L0940Cq i).toQ ≤ (L0940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0940Ctx : NLCtx L0940Cert :=
  mkCtx L0940Cert L0940Hlo L0940Hhi L0940Hwlo L0940Hwhi

/-- **The packed terminal accepts `L0940`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0940Term : pCheckTerm L0940W L0940Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0940TermPos : ∀ x ∈ L0940Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0940Ctx) L0940W_le L0940W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0940Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0940Shape pshapes_len)
    L0940Shape hpos hfoldPS L0940Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0940Bank {x : Fin 6 → ℝ} (hx : x ∈ L0940Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0940TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0941 -/

def L0941Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0941Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0941Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0941Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0941Cert : NLICert6 := mkRad2Cert L0941Lo L0941Hi L0941Cq L0941Wq

def L0941W : Fin 6 → PInt := rad2W L0941Cert

theorem L0941W_le : ∀ i, (L0941Cert.wq i).toQ ≤ (L0941W i).toQ := rad2W_le _

theorem L0941W_nonneg : ∀ i, 0 ≤ (L0941Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0941Wq i).toQ := by fin_cases i <;> norm_num [L0941Wq, QR.toQ]
  exact h

theorem L0941Shape : L0941Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0941Hlo : ∀ i, ((L0941Lo i).toQ : ℝ) ≤ ((L0941Cq i).toQ : ℝ) := by
  intro i
  have h : (L0941Lo i).toQ ≤ (L0941Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0941Hhi : ∀ i, ((L0941Cq i).toQ : ℝ) ≤ ((L0941Hi i).toQ : ℝ) := by
  intro i
  have h : (L0941Cq i).toQ ≤ (L0941Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0941Hwlo : ∀ i, ((L0941Cq i).toQ : ℝ) - ((L0941Lo i).toQ : ℝ) ≤ ((L0941Wq i).toQ : ℝ) := by
  intro i
  have h : (L0941Cq i).toQ - (L0941Lo i).toQ ≤ (L0941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0941Hwhi : ∀ i, ((L0941Hi i).toQ : ℝ) - ((L0941Cq i).toQ : ℝ) ≤ ((L0941Wq i).toQ : ℝ) := by
  intro i
  have h : (L0941Hi i).toQ - (L0941Cq i).toQ ≤ (L0941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0941Ctx : NLCtx L0941Cert :=
  mkCtx L0941Cert L0941Hlo L0941Hhi L0941Hwlo L0941Hwhi

/-- **The packed terminal accepts `L0941`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0941Term : pCheckTerm L0941W L0941Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0941TermPos : ∀ x ∈ L0941Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0941Ctx) L0941W_le L0941W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0941Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0941Shape pshapes_len)
    L0941Shape hpos hfoldPS L0941Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0941Bank {x : Fin 6 → ℝ} (hx : x ∈ L0941Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0941TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0942 -/

def L0942Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0942Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0942Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0942Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0942Cert : NLICert6 := mkRad2Cert L0942Lo L0942Hi L0942Cq L0942Wq

def L0942W : Fin 6 → PInt := rad2W L0942Cert

theorem L0942W_le : ∀ i, (L0942Cert.wq i).toQ ≤ (L0942W i).toQ := rad2W_le _

theorem L0942W_nonneg : ∀ i, 0 ≤ (L0942Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0942Wq i).toQ := by fin_cases i <;> norm_num [L0942Wq, QR.toQ]
  exact h

theorem L0942Shape : L0942Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0942Hlo : ∀ i, ((L0942Lo i).toQ : ℝ) ≤ ((L0942Cq i).toQ : ℝ) := by
  intro i
  have h : (L0942Lo i).toQ ≤ (L0942Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0942Hhi : ∀ i, ((L0942Cq i).toQ : ℝ) ≤ ((L0942Hi i).toQ : ℝ) := by
  intro i
  have h : (L0942Cq i).toQ ≤ (L0942Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0942Hwlo : ∀ i, ((L0942Cq i).toQ : ℝ) - ((L0942Lo i).toQ : ℝ) ≤ ((L0942Wq i).toQ : ℝ) := by
  intro i
  have h : (L0942Cq i).toQ - (L0942Lo i).toQ ≤ (L0942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0942Hwhi : ∀ i, ((L0942Hi i).toQ : ℝ) - ((L0942Cq i).toQ : ℝ) ≤ ((L0942Wq i).toQ : ℝ) := by
  intro i
  have h : (L0942Hi i).toQ - (L0942Cq i).toQ ≤ (L0942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0942Ctx : NLCtx L0942Cert :=
  mkCtx L0942Cert L0942Hlo L0942Hhi L0942Hwlo L0942Hwhi

/-- **The packed terminal accepts `L0942`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0942Term : pCheckTerm L0942W L0942Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0942TermPos : ∀ x ∈ L0942Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0942Ctx) L0942W_le L0942W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0942Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0942Shape pshapes_len)
    L0942Shape hpos hfoldPS L0942Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0942Bank {x : Fin 6 → ℝ} (hx : x ∈ L0942Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0942TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0943 -/

def L0943Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0943Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0943Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0943Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0943Cert : NLICert6 := mkRad2Cert L0943Lo L0943Hi L0943Cq L0943Wq

def L0943W : Fin 6 → PInt := rad2W L0943Cert

theorem L0943W_le : ∀ i, (L0943Cert.wq i).toQ ≤ (L0943W i).toQ := rad2W_le _

theorem L0943W_nonneg : ∀ i, 0 ≤ (L0943Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0943Wq i).toQ := by fin_cases i <;> norm_num [L0943Wq, QR.toQ]
  exact h

theorem L0943Shape : L0943Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0943Hlo : ∀ i, ((L0943Lo i).toQ : ℝ) ≤ ((L0943Cq i).toQ : ℝ) := by
  intro i
  have h : (L0943Lo i).toQ ≤ (L0943Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0943Hhi : ∀ i, ((L0943Cq i).toQ : ℝ) ≤ ((L0943Hi i).toQ : ℝ) := by
  intro i
  have h : (L0943Cq i).toQ ≤ (L0943Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0943Hwlo : ∀ i, ((L0943Cq i).toQ : ℝ) - ((L0943Lo i).toQ : ℝ) ≤ ((L0943Wq i).toQ : ℝ) := by
  intro i
  have h : (L0943Cq i).toQ - (L0943Lo i).toQ ≤ (L0943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0943Hwhi : ∀ i, ((L0943Hi i).toQ : ℝ) - ((L0943Cq i).toQ : ℝ) ≤ ((L0943Wq i).toQ : ℝ) := by
  intro i
  have h : (L0943Hi i).toQ - (L0943Cq i).toQ ≤ (L0943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0943Ctx : NLCtx L0943Cert :=
  mkCtx L0943Cert L0943Hlo L0943Hhi L0943Hwlo L0943Hwhi

/-- **The packed terminal accepts `L0943`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0943Term : pCheckTerm L0943W L0943Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0943TermPos : ∀ x ∈ L0943Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0943Ctx) L0943W_le L0943W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0943Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0943Shape pshapes_len)
    L0943Shape hpos hfoldPS L0943Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0943Bank {x : Fin 6 → ℝ} (hx : x ∈ L0943Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0943TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
