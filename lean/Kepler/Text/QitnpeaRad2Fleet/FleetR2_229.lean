/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_229 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3664 -/

def L3664Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3664Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3664Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3664Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3664Cert : NLICert6 := mkRad2Cert L3664Lo L3664Hi L3664Cq L3664Wq

def L3664W : Fin 6 → PInt := rad2W L3664Cert

theorem L3664W_le : ∀ i, (L3664Cert.wq i).toQ ≤ (L3664W i).toQ := rad2W_le _

theorem L3664W_nonneg : ∀ i, 0 ≤ (L3664Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3664Wq i).toQ := by fin_cases i <;> norm_num [L3664Wq, QR.toQ]
  exact h

theorem L3664Shape : L3664Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3664Hlo : ∀ i, ((L3664Lo i).toQ : ℝ) ≤ ((L3664Cq i).toQ : ℝ) := by
  intro i
  have h : (L3664Lo i).toQ ≤ (L3664Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3664Hhi : ∀ i, ((L3664Cq i).toQ : ℝ) ≤ ((L3664Hi i).toQ : ℝ) := by
  intro i
  have h : (L3664Cq i).toQ ≤ (L3664Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3664Hwlo : ∀ i, ((L3664Cq i).toQ : ℝ) - ((L3664Lo i).toQ : ℝ) ≤ ((L3664Wq i).toQ : ℝ) := by
  intro i
  have h : (L3664Cq i).toQ - (L3664Lo i).toQ ≤ (L3664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3664Hwhi : ∀ i, ((L3664Hi i).toQ : ℝ) - ((L3664Cq i).toQ : ℝ) ≤ ((L3664Wq i).toQ : ℝ) := by
  intro i
  have h : (L3664Hi i).toQ - (L3664Cq i).toQ ≤ (L3664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3664Ctx : NLCtx L3664Cert :=
  mkCtx L3664Cert L3664Hlo L3664Hhi L3664Hwlo L3664Hwhi

/-- **The packed terminal accepts `L3664`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3664Term : pCheckTerm L3664W L3664Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3664TermPos : ∀ x ∈ L3664Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3664Ctx) L3664W_le L3664W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3664Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3664Shape pshapes_len)
    L3664Shape hpos hfoldPS L3664Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3664Bank {x : Fin 6 → ℝ} (hx : x ∈ L3664Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3664TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3665 -/

def L3665Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3665Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3665Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3665Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3665Cert : NLICert6 := mkRad2Cert L3665Lo L3665Hi L3665Cq L3665Wq

def L3665W : Fin 6 → PInt := rad2W L3665Cert

theorem L3665W_le : ∀ i, (L3665Cert.wq i).toQ ≤ (L3665W i).toQ := rad2W_le _

theorem L3665W_nonneg : ∀ i, 0 ≤ (L3665Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3665Wq i).toQ := by fin_cases i <;> norm_num [L3665Wq, QR.toQ]
  exact h

theorem L3665Shape : L3665Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3665Hlo : ∀ i, ((L3665Lo i).toQ : ℝ) ≤ ((L3665Cq i).toQ : ℝ) := by
  intro i
  have h : (L3665Lo i).toQ ≤ (L3665Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3665Hhi : ∀ i, ((L3665Cq i).toQ : ℝ) ≤ ((L3665Hi i).toQ : ℝ) := by
  intro i
  have h : (L3665Cq i).toQ ≤ (L3665Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3665Hwlo : ∀ i, ((L3665Cq i).toQ : ℝ) - ((L3665Lo i).toQ : ℝ) ≤ ((L3665Wq i).toQ : ℝ) := by
  intro i
  have h : (L3665Cq i).toQ - (L3665Lo i).toQ ≤ (L3665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3665Hwhi : ∀ i, ((L3665Hi i).toQ : ℝ) - ((L3665Cq i).toQ : ℝ) ≤ ((L3665Wq i).toQ : ℝ) := by
  intro i
  have h : (L3665Hi i).toQ - (L3665Cq i).toQ ≤ (L3665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3665Ctx : NLCtx L3665Cert :=
  mkCtx L3665Cert L3665Hlo L3665Hhi L3665Hwlo L3665Hwhi

/-- **The packed terminal accepts `L3665`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3665Term : pCheckTerm L3665W L3665Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3665TermPos : ∀ x ∈ L3665Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3665Ctx) L3665W_le L3665W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3665Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3665Shape pshapes_len)
    L3665Shape hpos hfoldPS L3665Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3665Bank {x : Fin 6 → ℝ} (hx : x ∈ L3665Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3665TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3666 -/

def L3666Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3666Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3666Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3666Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3666Cert : NLICert6 := mkRad2Cert L3666Lo L3666Hi L3666Cq L3666Wq

def L3666W : Fin 6 → PInt := rad2W L3666Cert

theorem L3666W_le : ∀ i, (L3666Cert.wq i).toQ ≤ (L3666W i).toQ := rad2W_le _

theorem L3666W_nonneg : ∀ i, 0 ≤ (L3666Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3666Wq i).toQ := by fin_cases i <;> norm_num [L3666Wq, QR.toQ]
  exact h

theorem L3666Shape : L3666Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3666Hlo : ∀ i, ((L3666Lo i).toQ : ℝ) ≤ ((L3666Cq i).toQ : ℝ) := by
  intro i
  have h : (L3666Lo i).toQ ≤ (L3666Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3666Hhi : ∀ i, ((L3666Cq i).toQ : ℝ) ≤ ((L3666Hi i).toQ : ℝ) := by
  intro i
  have h : (L3666Cq i).toQ ≤ (L3666Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3666Hwlo : ∀ i, ((L3666Cq i).toQ : ℝ) - ((L3666Lo i).toQ : ℝ) ≤ ((L3666Wq i).toQ : ℝ) := by
  intro i
  have h : (L3666Cq i).toQ - (L3666Lo i).toQ ≤ (L3666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3666Hwhi : ∀ i, ((L3666Hi i).toQ : ℝ) - ((L3666Cq i).toQ : ℝ) ≤ ((L3666Wq i).toQ : ℝ) := by
  intro i
  have h : (L3666Hi i).toQ - (L3666Cq i).toQ ≤ (L3666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3666Ctx : NLCtx L3666Cert :=
  mkCtx L3666Cert L3666Hlo L3666Hhi L3666Hwlo L3666Hwhi

/-- **The packed terminal accepts `L3666`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3666Term : pCheckTerm L3666W L3666Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3666TermPos : ∀ x ∈ L3666Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3666Ctx) L3666W_le L3666W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3666Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3666Shape pshapes_len)
    L3666Shape hpos hfoldPS L3666Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3666Bank {x : Fin 6 → ℝ} (hx : x ∈ L3666Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3666TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3667 -/

def L3667Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3667Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3667Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3667Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3667Cert : NLICert6 := mkRad2Cert L3667Lo L3667Hi L3667Cq L3667Wq

def L3667W : Fin 6 → PInt := rad2W L3667Cert

theorem L3667W_le : ∀ i, (L3667Cert.wq i).toQ ≤ (L3667W i).toQ := rad2W_le _

theorem L3667W_nonneg : ∀ i, 0 ≤ (L3667Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3667Wq i).toQ := by fin_cases i <;> norm_num [L3667Wq, QR.toQ]
  exact h

theorem L3667Shape : L3667Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3667Hlo : ∀ i, ((L3667Lo i).toQ : ℝ) ≤ ((L3667Cq i).toQ : ℝ) := by
  intro i
  have h : (L3667Lo i).toQ ≤ (L3667Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3667Hhi : ∀ i, ((L3667Cq i).toQ : ℝ) ≤ ((L3667Hi i).toQ : ℝ) := by
  intro i
  have h : (L3667Cq i).toQ ≤ (L3667Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3667Hwlo : ∀ i, ((L3667Cq i).toQ : ℝ) - ((L3667Lo i).toQ : ℝ) ≤ ((L3667Wq i).toQ : ℝ) := by
  intro i
  have h : (L3667Cq i).toQ - (L3667Lo i).toQ ≤ (L3667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3667Hwhi : ∀ i, ((L3667Hi i).toQ : ℝ) - ((L3667Cq i).toQ : ℝ) ≤ ((L3667Wq i).toQ : ℝ) := by
  intro i
  have h : (L3667Hi i).toQ - (L3667Cq i).toQ ≤ (L3667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3667Ctx : NLCtx L3667Cert :=
  mkCtx L3667Cert L3667Hlo L3667Hhi L3667Hwlo L3667Hwhi

/-- **The packed terminal accepts `L3667`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3667Term : pCheckTerm L3667W L3667Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3667TermPos : ∀ x ∈ L3667Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3667Ctx) L3667W_le L3667W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3667Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3667Shape pshapes_len)
    L3667Shape hpos hfoldPS L3667Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3667Bank {x : Fin 6 → ℝ} (hx : x ∈ L3667Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3667TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3668 -/

def L3668Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3668Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3668Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3668Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3668Cert : NLICert6 := mkRad2Cert L3668Lo L3668Hi L3668Cq L3668Wq

def L3668W : Fin 6 → PInt := rad2W L3668Cert

theorem L3668W_le : ∀ i, (L3668Cert.wq i).toQ ≤ (L3668W i).toQ := rad2W_le _

theorem L3668W_nonneg : ∀ i, 0 ≤ (L3668Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3668Wq i).toQ := by fin_cases i <;> norm_num [L3668Wq, QR.toQ]
  exact h

theorem L3668Shape : L3668Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3668Hlo : ∀ i, ((L3668Lo i).toQ : ℝ) ≤ ((L3668Cq i).toQ : ℝ) := by
  intro i
  have h : (L3668Lo i).toQ ≤ (L3668Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3668Hhi : ∀ i, ((L3668Cq i).toQ : ℝ) ≤ ((L3668Hi i).toQ : ℝ) := by
  intro i
  have h : (L3668Cq i).toQ ≤ (L3668Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3668Hwlo : ∀ i, ((L3668Cq i).toQ : ℝ) - ((L3668Lo i).toQ : ℝ) ≤ ((L3668Wq i).toQ : ℝ) := by
  intro i
  have h : (L3668Cq i).toQ - (L3668Lo i).toQ ≤ (L3668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3668Hwhi : ∀ i, ((L3668Hi i).toQ : ℝ) - ((L3668Cq i).toQ : ℝ) ≤ ((L3668Wq i).toQ : ℝ) := by
  intro i
  have h : (L3668Hi i).toQ - (L3668Cq i).toQ ≤ (L3668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3668Ctx : NLCtx L3668Cert :=
  mkCtx L3668Cert L3668Hlo L3668Hhi L3668Hwlo L3668Hwhi

/-- **The packed terminal accepts `L3668`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3668Term : pCheckTerm L3668W L3668Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3668TermPos : ∀ x ∈ L3668Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3668Ctx) L3668W_le L3668W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3668Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3668Shape pshapes_len)
    L3668Shape hpos hfoldPS L3668Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3668Bank {x : Fin 6 → ℝ} (hx : x ∈ L3668Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3668TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3669 -/

def L3669Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3669Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3669Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3669Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3669Cert : NLICert6 := mkRad2Cert L3669Lo L3669Hi L3669Cq L3669Wq

def L3669W : Fin 6 → PInt := rad2W L3669Cert

theorem L3669W_le : ∀ i, (L3669Cert.wq i).toQ ≤ (L3669W i).toQ := rad2W_le _

theorem L3669W_nonneg : ∀ i, 0 ≤ (L3669Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3669Wq i).toQ := by fin_cases i <;> norm_num [L3669Wq, QR.toQ]
  exact h

theorem L3669Shape : L3669Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3669Hlo : ∀ i, ((L3669Lo i).toQ : ℝ) ≤ ((L3669Cq i).toQ : ℝ) := by
  intro i
  have h : (L3669Lo i).toQ ≤ (L3669Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3669Hhi : ∀ i, ((L3669Cq i).toQ : ℝ) ≤ ((L3669Hi i).toQ : ℝ) := by
  intro i
  have h : (L3669Cq i).toQ ≤ (L3669Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3669Hwlo : ∀ i, ((L3669Cq i).toQ : ℝ) - ((L3669Lo i).toQ : ℝ) ≤ ((L3669Wq i).toQ : ℝ) := by
  intro i
  have h : (L3669Cq i).toQ - (L3669Lo i).toQ ≤ (L3669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3669Hwhi : ∀ i, ((L3669Hi i).toQ : ℝ) - ((L3669Cq i).toQ : ℝ) ≤ ((L3669Wq i).toQ : ℝ) := by
  intro i
  have h : (L3669Hi i).toQ - (L3669Cq i).toQ ≤ (L3669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3669Ctx : NLCtx L3669Cert :=
  mkCtx L3669Cert L3669Hlo L3669Hhi L3669Hwlo L3669Hwhi

/-- **The packed terminal accepts `L3669`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3669Term : pCheckTerm L3669W L3669Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3669TermPos : ∀ x ∈ L3669Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3669Ctx) L3669W_le L3669W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3669Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3669Shape pshapes_len)
    L3669Shape hpos hfoldPS L3669Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3669Bank {x : Fin 6 → ℝ} (hx : x ∈ L3669Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3669TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3670 -/

def L3670Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3670Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3670Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3670Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3670Cert : NLICert6 := mkRad2Cert L3670Lo L3670Hi L3670Cq L3670Wq

def L3670W : Fin 6 → PInt := rad2W L3670Cert

theorem L3670W_le : ∀ i, (L3670Cert.wq i).toQ ≤ (L3670W i).toQ := rad2W_le _

theorem L3670W_nonneg : ∀ i, 0 ≤ (L3670Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3670Wq i).toQ := by fin_cases i <;> norm_num [L3670Wq, QR.toQ]
  exact h

theorem L3670Shape : L3670Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3670Hlo : ∀ i, ((L3670Lo i).toQ : ℝ) ≤ ((L3670Cq i).toQ : ℝ) := by
  intro i
  have h : (L3670Lo i).toQ ≤ (L3670Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3670Hhi : ∀ i, ((L3670Cq i).toQ : ℝ) ≤ ((L3670Hi i).toQ : ℝ) := by
  intro i
  have h : (L3670Cq i).toQ ≤ (L3670Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3670Hwlo : ∀ i, ((L3670Cq i).toQ : ℝ) - ((L3670Lo i).toQ : ℝ) ≤ ((L3670Wq i).toQ : ℝ) := by
  intro i
  have h : (L3670Cq i).toQ - (L3670Lo i).toQ ≤ (L3670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3670Hwhi : ∀ i, ((L3670Hi i).toQ : ℝ) - ((L3670Cq i).toQ : ℝ) ≤ ((L3670Wq i).toQ : ℝ) := by
  intro i
  have h : (L3670Hi i).toQ - (L3670Cq i).toQ ≤ (L3670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3670Ctx : NLCtx L3670Cert :=
  mkCtx L3670Cert L3670Hlo L3670Hhi L3670Hwlo L3670Hwhi

/-- **The packed terminal accepts `L3670`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3670Term : pCheckTerm L3670W L3670Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3670TermPos : ∀ x ∈ L3670Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3670Ctx) L3670W_le L3670W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3670Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3670Shape pshapes_len)
    L3670Shape hpos hfoldPS L3670Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3670Bank {x : Fin 6 → ℝ} (hx : x ∈ L3670Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3670TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3671 -/

def L3671Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3671Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3671Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3671Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3671Cert : NLICert6 := mkRad2Cert L3671Lo L3671Hi L3671Cq L3671Wq

def L3671W : Fin 6 → PInt := rad2W L3671Cert

theorem L3671W_le : ∀ i, (L3671Cert.wq i).toQ ≤ (L3671W i).toQ := rad2W_le _

theorem L3671W_nonneg : ∀ i, 0 ≤ (L3671Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3671Wq i).toQ := by fin_cases i <;> norm_num [L3671Wq, QR.toQ]
  exact h

theorem L3671Shape : L3671Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3671Hlo : ∀ i, ((L3671Lo i).toQ : ℝ) ≤ ((L3671Cq i).toQ : ℝ) := by
  intro i
  have h : (L3671Lo i).toQ ≤ (L3671Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3671Hhi : ∀ i, ((L3671Cq i).toQ : ℝ) ≤ ((L3671Hi i).toQ : ℝ) := by
  intro i
  have h : (L3671Cq i).toQ ≤ (L3671Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3671Hwlo : ∀ i, ((L3671Cq i).toQ : ℝ) - ((L3671Lo i).toQ : ℝ) ≤ ((L3671Wq i).toQ : ℝ) := by
  intro i
  have h : (L3671Cq i).toQ - (L3671Lo i).toQ ≤ (L3671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3671Hwhi : ∀ i, ((L3671Hi i).toQ : ℝ) - ((L3671Cq i).toQ : ℝ) ≤ ((L3671Wq i).toQ : ℝ) := by
  intro i
  have h : (L3671Hi i).toQ - (L3671Cq i).toQ ≤ (L3671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3671Ctx : NLCtx L3671Cert :=
  mkCtx L3671Cert L3671Hlo L3671Hhi L3671Hwlo L3671Hwhi

/-- **The packed terminal accepts `L3671`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3671Term : pCheckTerm L3671W L3671Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3671TermPos : ∀ x ∈ L3671Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3671Ctx) L3671W_le L3671W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3671Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3671Shape pshapes_len)
    L3671Shape hpos hfoldPS L3671Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3671Bank {x : Fin 6 → ℝ} (hx : x ∈ L3671Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3671TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3672 -/

def L3672Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3672Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3672Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3672Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3672Cert : NLICert6 := mkRad2Cert L3672Lo L3672Hi L3672Cq L3672Wq

def L3672W : Fin 6 → PInt := rad2W L3672Cert

theorem L3672W_le : ∀ i, (L3672Cert.wq i).toQ ≤ (L3672W i).toQ := rad2W_le _

theorem L3672W_nonneg : ∀ i, 0 ≤ (L3672Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3672Wq i).toQ := by fin_cases i <;> norm_num [L3672Wq, QR.toQ]
  exact h

theorem L3672Shape : L3672Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3672Hlo : ∀ i, ((L3672Lo i).toQ : ℝ) ≤ ((L3672Cq i).toQ : ℝ) := by
  intro i
  have h : (L3672Lo i).toQ ≤ (L3672Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3672Hhi : ∀ i, ((L3672Cq i).toQ : ℝ) ≤ ((L3672Hi i).toQ : ℝ) := by
  intro i
  have h : (L3672Cq i).toQ ≤ (L3672Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3672Hwlo : ∀ i, ((L3672Cq i).toQ : ℝ) - ((L3672Lo i).toQ : ℝ) ≤ ((L3672Wq i).toQ : ℝ) := by
  intro i
  have h : (L3672Cq i).toQ - (L3672Lo i).toQ ≤ (L3672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3672Hwhi : ∀ i, ((L3672Hi i).toQ : ℝ) - ((L3672Cq i).toQ : ℝ) ≤ ((L3672Wq i).toQ : ℝ) := by
  intro i
  have h : (L3672Hi i).toQ - (L3672Cq i).toQ ≤ (L3672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3672Ctx : NLCtx L3672Cert :=
  mkCtx L3672Cert L3672Hlo L3672Hhi L3672Hwlo L3672Hwhi

/-- **The packed terminal accepts `L3672`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3672Term : pCheckTerm L3672W L3672Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3672TermPos : ∀ x ∈ L3672Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3672Ctx) L3672W_le L3672W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3672Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3672Shape pshapes_len)
    L3672Shape hpos hfoldPS L3672Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3672Bank {x : Fin 6 → ℝ} (hx : x ∈ L3672Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3672TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3673 -/

def L3673Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3673Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3673Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3673Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3673Cert : NLICert6 := mkRad2Cert L3673Lo L3673Hi L3673Cq L3673Wq

def L3673W : Fin 6 → PInt := rad2W L3673Cert

theorem L3673W_le : ∀ i, (L3673Cert.wq i).toQ ≤ (L3673W i).toQ := rad2W_le _

theorem L3673W_nonneg : ∀ i, 0 ≤ (L3673Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3673Wq i).toQ := by fin_cases i <;> norm_num [L3673Wq, QR.toQ]
  exact h

theorem L3673Shape : L3673Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3673Hlo : ∀ i, ((L3673Lo i).toQ : ℝ) ≤ ((L3673Cq i).toQ : ℝ) := by
  intro i
  have h : (L3673Lo i).toQ ≤ (L3673Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3673Hhi : ∀ i, ((L3673Cq i).toQ : ℝ) ≤ ((L3673Hi i).toQ : ℝ) := by
  intro i
  have h : (L3673Cq i).toQ ≤ (L3673Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3673Hwlo : ∀ i, ((L3673Cq i).toQ : ℝ) - ((L3673Lo i).toQ : ℝ) ≤ ((L3673Wq i).toQ : ℝ) := by
  intro i
  have h : (L3673Cq i).toQ - (L3673Lo i).toQ ≤ (L3673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3673Hwhi : ∀ i, ((L3673Hi i).toQ : ℝ) - ((L3673Cq i).toQ : ℝ) ≤ ((L3673Wq i).toQ : ℝ) := by
  intro i
  have h : (L3673Hi i).toQ - (L3673Cq i).toQ ≤ (L3673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3673Ctx : NLCtx L3673Cert :=
  mkCtx L3673Cert L3673Hlo L3673Hhi L3673Hwlo L3673Hwhi

/-- **The packed terminal accepts `L3673`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3673Term : pCheckTerm L3673W L3673Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3673TermPos : ∀ x ∈ L3673Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3673Ctx) L3673W_le L3673W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3673Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3673Shape pshapes_len)
    L3673Shape hpos hfoldPS L3673Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3673Bank {x : Fin 6 → ℝ} (hx : x ∈ L3673Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3673TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3674 -/

def L3674Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3674Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3674Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3674Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3674Cert : NLICert6 := mkRad2Cert L3674Lo L3674Hi L3674Cq L3674Wq

def L3674W : Fin 6 → PInt := rad2W L3674Cert

theorem L3674W_le : ∀ i, (L3674Cert.wq i).toQ ≤ (L3674W i).toQ := rad2W_le _

theorem L3674W_nonneg : ∀ i, 0 ≤ (L3674Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3674Wq i).toQ := by fin_cases i <;> norm_num [L3674Wq, QR.toQ]
  exact h

theorem L3674Shape : L3674Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3674Hlo : ∀ i, ((L3674Lo i).toQ : ℝ) ≤ ((L3674Cq i).toQ : ℝ) := by
  intro i
  have h : (L3674Lo i).toQ ≤ (L3674Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3674Hhi : ∀ i, ((L3674Cq i).toQ : ℝ) ≤ ((L3674Hi i).toQ : ℝ) := by
  intro i
  have h : (L3674Cq i).toQ ≤ (L3674Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3674Hwlo : ∀ i, ((L3674Cq i).toQ : ℝ) - ((L3674Lo i).toQ : ℝ) ≤ ((L3674Wq i).toQ : ℝ) := by
  intro i
  have h : (L3674Cq i).toQ - (L3674Lo i).toQ ≤ (L3674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3674Hwhi : ∀ i, ((L3674Hi i).toQ : ℝ) - ((L3674Cq i).toQ : ℝ) ≤ ((L3674Wq i).toQ : ℝ) := by
  intro i
  have h : (L3674Hi i).toQ - (L3674Cq i).toQ ≤ (L3674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3674Ctx : NLCtx L3674Cert :=
  mkCtx L3674Cert L3674Hlo L3674Hhi L3674Hwlo L3674Hwhi

/-- **The packed terminal accepts `L3674`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3674Term : pCheckTerm L3674W L3674Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3674TermPos : ∀ x ∈ L3674Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3674Ctx) L3674W_le L3674W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3674Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3674Shape pshapes_len)
    L3674Shape hpos hfoldPS L3674Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3674Bank {x : Fin 6 → ℝ} (hx : x ∈ L3674Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3674TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3675 -/

def L3675Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3675Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(15397 : Int), 6249⟩]
def L3675Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3675Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3675Cert : NLICert6 := mkRad2Cert L3675Lo L3675Hi L3675Cq L3675Wq

def L3675W : Fin 6 → PInt := rad2W L3675Cert

theorem L3675W_le : ∀ i, (L3675Cert.wq i).toQ ≤ (L3675W i).toQ := rad2W_le _

theorem L3675W_nonneg : ∀ i, 0 ≤ (L3675Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3675Wq i).toQ := by fin_cases i <;> norm_num [L3675Wq, QR.toQ]
  exact h

theorem L3675Shape : L3675Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3675Hlo : ∀ i, ((L3675Lo i).toQ : ℝ) ≤ ((L3675Cq i).toQ : ℝ) := by
  intro i
  have h : (L3675Lo i).toQ ≤ (L3675Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3675Hhi : ∀ i, ((L3675Cq i).toQ : ℝ) ≤ ((L3675Hi i).toQ : ℝ) := by
  intro i
  have h : (L3675Cq i).toQ ≤ (L3675Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3675Hwlo : ∀ i, ((L3675Cq i).toQ : ℝ) - ((L3675Lo i).toQ : ℝ) ≤ ((L3675Wq i).toQ : ℝ) := by
  intro i
  have h : (L3675Cq i).toQ - (L3675Lo i).toQ ≤ (L3675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3675Hwhi : ∀ i, ((L3675Hi i).toQ : ℝ) - ((L3675Cq i).toQ : ℝ) ≤ ((L3675Wq i).toQ : ℝ) := by
  intro i
  have h : (L3675Hi i).toQ - (L3675Cq i).toQ ≤ (L3675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3675Ctx : NLCtx L3675Cert :=
  mkCtx L3675Cert L3675Hlo L3675Hhi L3675Hwlo L3675Hwhi

/-- **The packed terminal accepts `L3675`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3675Term : pCheckTerm L3675W L3675Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3675TermPos : ∀ x ∈ L3675Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3675Ctx) L3675W_le L3675W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3675Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3675Shape pshapes_len)
    L3675Shape hpos hfoldPS L3675Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3675Bank {x : Fin 6 → ℝ} (hx : x ∈ L3675Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3675TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3676 -/

def L3676Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3676Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3676Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3676Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3676Cert : NLICert6 := mkRad2Cert L3676Lo L3676Hi L3676Cq L3676Wq

def L3676W : Fin 6 → PInt := rad2W L3676Cert

theorem L3676W_le : ∀ i, (L3676Cert.wq i).toQ ≤ (L3676W i).toQ := rad2W_le _

theorem L3676W_nonneg : ∀ i, 0 ≤ (L3676Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3676Wq i).toQ := by fin_cases i <;> norm_num [L3676Wq, QR.toQ]
  exact h

theorem L3676Shape : L3676Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3676Hlo : ∀ i, ((L3676Lo i).toQ : ℝ) ≤ ((L3676Cq i).toQ : ℝ) := by
  intro i
  have h : (L3676Lo i).toQ ≤ (L3676Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3676Hhi : ∀ i, ((L3676Cq i).toQ : ℝ) ≤ ((L3676Hi i).toQ : ℝ) := by
  intro i
  have h : (L3676Cq i).toQ ≤ (L3676Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3676Hwlo : ∀ i, ((L3676Cq i).toQ : ℝ) - ((L3676Lo i).toQ : ℝ) ≤ ((L3676Wq i).toQ : ℝ) := by
  intro i
  have h : (L3676Cq i).toQ - (L3676Lo i).toQ ≤ (L3676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3676Hwhi : ∀ i, ((L3676Hi i).toQ : ℝ) - ((L3676Cq i).toQ : ℝ) ≤ ((L3676Wq i).toQ : ℝ) := by
  intro i
  have h : (L3676Hi i).toQ - (L3676Cq i).toQ ≤ (L3676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3676Ctx : NLCtx L3676Cert :=
  mkCtx L3676Cert L3676Hlo L3676Hhi L3676Hwlo L3676Hwhi

/-- **The packed terminal accepts `L3676`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3676Term : pCheckTerm L3676W L3676Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3676TermPos : ∀ x ∈ L3676Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3676Ctx) L3676W_le L3676W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3676Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3676Shape pshapes_len)
    L3676Shape hpos hfoldPS L3676Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3676Bank {x : Fin 6 → ℝ} (hx : x ∈ L3676Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3676TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3677 -/

def L3677Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3677Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3677Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3677Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3677Cert : NLICert6 := mkRad2Cert L3677Lo L3677Hi L3677Cq L3677Wq

def L3677W : Fin 6 → PInt := rad2W L3677Cert

theorem L3677W_le : ∀ i, (L3677Cert.wq i).toQ ≤ (L3677W i).toQ := rad2W_le _

theorem L3677W_nonneg : ∀ i, 0 ≤ (L3677Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3677Wq i).toQ := by fin_cases i <;> norm_num [L3677Wq, QR.toQ]
  exact h

theorem L3677Shape : L3677Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3677Hlo : ∀ i, ((L3677Lo i).toQ : ℝ) ≤ ((L3677Cq i).toQ : ℝ) := by
  intro i
  have h : (L3677Lo i).toQ ≤ (L3677Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3677Hhi : ∀ i, ((L3677Cq i).toQ : ℝ) ≤ ((L3677Hi i).toQ : ℝ) := by
  intro i
  have h : (L3677Cq i).toQ ≤ (L3677Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3677Hwlo : ∀ i, ((L3677Cq i).toQ : ℝ) - ((L3677Lo i).toQ : ℝ) ≤ ((L3677Wq i).toQ : ℝ) := by
  intro i
  have h : (L3677Cq i).toQ - (L3677Lo i).toQ ≤ (L3677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3677Hwhi : ∀ i, ((L3677Hi i).toQ : ℝ) - ((L3677Cq i).toQ : ℝ) ≤ ((L3677Wq i).toQ : ℝ) := by
  intro i
  have h : (L3677Hi i).toQ - (L3677Cq i).toQ ≤ (L3677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3677Ctx : NLCtx L3677Cert :=
  mkCtx L3677Cert L3677Hlo L3677Hhi L3677Hwlo L3677Hwhi

/-- **The packed terminal accepts `L3677`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3677Term : pCheckTerm L3677W L3677Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3677TermPos : ∀ x ∈ L3677Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3677Ctx) L3677W_le L3677W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3677Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3677Shape pshapes_len)
    L3677Shape hpos hfoldPS L3677Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3677Bank {x : Fin 6 → ℝ} (hx : x ∈ L3677Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3677TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3678 -/

def L3678Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3678Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(15397 : Int), 6249⟩]
def L3678Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3678Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3678Cert : NLICert6 := mkRad2Cert L3678Lo L3678Hi L3678Cq L3678Wq

def L3678W : Fin 6 → PInt := rad2W L3678Cert

theorem L3678W_le : ∀ i, (L3678Cert.wq i).toQ ≤ (L3678W i).toQ := rad2W_le _

theorem L3678W_nonneg : ∀ i, 0 ≤ (L3678Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3678Wq i).toQ := by fin_cases i <;> norm_num [L3678Wq, QR.toQ]
  exact h

theorem L3678Shape : L3678Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3678Hlo : ∀ i, ((L3678Lo i).toQ : ℝ) ≤ ((L3678Cq i).toQ : ℝ) := by
  intro i
  have h : (L3678Lo i).toQ ≤ (L3678Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3678Hhi : ∀ i, ((L3678Cq i).toQ : ℝ) ≤ ((L3678Hi i).toQ : ℝ) := by
  intro i
  have h : (L3678Cq i).toQ ≤ (L3678Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3678Hwlo : ∀ i, ((L3678Cq i).toQ : ℝ) - ((L3678Lo i).toQ : ℝ) ≤ ((L3678Wq i).toQ : ℝ) := by
  intro i
  have h : (L3678Cq i).toQ - (L3678Lo i).toQ ≤ (L3678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3678Hwhi : ∀ i, ((L3678Hi i).toQ : ℝ) - ((L3678Cq i).toQ : ℝ) ≤ ((L3678Wq i).toQ : ℝ) := by
  intro i
  have h : (L3678Hi i).toQ - (L3678Cq i).toQ ≤ (L3678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3678Ctx : NLCtx L3678Cert :=
  mkCtx L3678Cert L3678Hlo L3678Hhi L3678Hwlo L3678Hwhi

/-- **The packed terminal accepts `L3678`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3678Term : pCheckTerm L3678W L3678Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3678TermPos : ∀ x ∈ L3678Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3678Ctx) L3678W_le L3678W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3678Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3678Shape pshapes_len)
    L3678Shape hpos hfoldPS L3678Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3678Bank {x : Fin 6 → ℝ} (hx : x ∈ L3678Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3678TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3679 -/

def L3679Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3679Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3679Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L3679Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L3679Cert : NLICert6 := mkRad2Cert L3679Lo L3679Hi L3679Cq L3679Wq

def L3679W : Fin 6 → PInt := rad2W L3679Cert

theorem L3679W_le : ∀ i, (L3679Cert.wq i).toQ ≤ (L3679W i).toQ := rad2W_le _

theorem L3679W_nonneg : ∀ i, 0 ≤ (L3679Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3679Wq i).toQ := by fin_cases i <;> norm_num [L3679Wq, QR.toQ]
  exact h

theorem L3679Shape : L3679Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3679Hlo : ∀ i, ((L3679Lo i).toQ : ℝ) ≤ ((L3679Cq i).toQ : ℝ) := by
  intro i
  have h : (L3679Lo i).toQ ≤ (L3679Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3679Hhi : ∀ i, ((L3679Cq i).toQ : ℝ) ≤ ((L3679Hi i).toQ : ℝ) := by
  intro i
  have h : (L3679Cq i).toQ ≤ (L3679Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3679Hwlo : ∀ i, ((L3679Cq i).toQ : ℝ) - ((L3679Lo i).toQ : ℝ) ≤ ((L3679Wq i).toQ : ℝ) := by
  intro i
  have h : (L3679Cq i).toQ - (L3679Lo i).toQ ≤ (L3679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3679Hwhi : ∀ i, ((L3679Hi i).toQ : ℝ) - ((L3679Cq i).toQ : ℝ) ≤ ((L3679Wq i).toQ : ℝ) := by
  intro i
  have h : (L3679Hi i).toQ - (L3679Cq i).toQ ≤ (L3679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3679Ctx : NLCtx L3679Cert :=
  mkCtx L3679Cert L3679Hlo L3679Hhi L3679Hwlo L3679Hwhi

/-- **The packed terminal accepts `L3679`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3679Term : pCheckTerm L3679W L3679Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3679TermPos : ∀ x ∈ L3679Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3679Ctx) L3679W_le L3679W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3679Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3679Shape pshapes_len)
    L3679Shape hpos hfoldPS L3679Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3679Bank {x : Fin 6 → ℝ} (hx : x ∈ L3679Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3679TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
