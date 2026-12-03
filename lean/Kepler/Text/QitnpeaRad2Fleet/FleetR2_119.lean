/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_119 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1904 -/

def L1904Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1904Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1904Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1904Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1904Cert : NLICert6 := mkRad2Cert L1904Lo L1904Hi L1904Cq L1904Wq

def L1904W : Fin 6 → PInt := rad2W L1904Cert

theorem L1904W_le : ∀ i, (L1904Cert.wq i).toQ ≤ (L1904W i).toQ := rad2W_le _

theorem L1904W_nonneg : ∀ i, 0 ≤ (L1904Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1904Wq i).toQ := by fin_cases i <;> norm_num [L1904Wq, QR.toQ]
  exact h

theorem L1904Shape : L1904Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1904Hlo : ∀ i, ((L1904Lo i).toQ : ℝ) ≤ ((L1904Cq i).toQ : ℝ) := by
  intro i
  have h : (L1904Lo i).toQ ≤ (L1904Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1904Hhi : ∀ i, ((L1904Cq i).toQ : ℝ) ≤ ((L1904Hi i).toQ : ℝ) := by
  intro i
  have h : (L1904Cq i).toQ ≤ (L1904Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1904Hwlo : ∀ i, ((L1904Cq i).toQ : ℝ) - ((L1904Lo i).toQ : ℝ) ≤ ((L1904Wq i).toQ : ℝ) := by
  intro i
  have h : (L1904Cq i).toQ - (L1904Lo i).toQ ≤ (L1904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1904Hwhi : ∀ i, ((L1904Hi i).toQ : ℝ) - ((L1904Cq i).toQ : ℝ) ≤ ((L1904Wq i).toQ : ℝ) := by
  intro i
  have h : (L1904Hi i).toQ - (L1904Cq i).toQ ≤ (L1904Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1904Ctx : NLCtx L1904Cert :=
  mkCtx L1904Cert L1904Hlo L1904Hhi L1904Hwlo L1904Hwhi

/-- **The packed terminal accepts `L1904`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1904Term : pCheckTerm L1904W L1904Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1904TermPos : ∀ x ∈ L1904Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1904Ctx) L1904W_le L1904W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1904Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1904Shape pshapes_len)
    L1904Shape hpos hfoldPS L1904Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1904Bank {x : Fin 6 → ℝ} (hx : x ∈ L1904Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1904TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1905 -/

def L1905Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1905Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1905Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1905Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1905Cert : NLICert6 := mkRad2Cert L1905Lo L1905Hi L1905Cq L1905Wq

def L1905W : Fin 6 → PInt := rad2W L1905Cert

theorem L1905W_le : ∀ i, (L1905Cert.wq i).toQ ≤ (L1905W i).toQ := rad2W_le _

theorem L1905W_nonneg : ∀ i, 0 ≤ (L1905Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1905Wq i).toQ := by fin_cases i <;> norm_num [L1905Wq, QR.toQ]
  exact h

theorem L1905Shape : L1905Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1905Hlo : ∀ i, ((L1905Lo i).toQ : ℝ) ≤ ((L1905Cq i).toQ : ℝ) := by
  intro i
  have h : (L1905Lo i).toQ ≤ (L1905Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1905Hhi : ∀ i, ((L1905Cq i).toQ : ℝ) ≤ ((L1905Hi i).toQ : ℝ) := by
  intro i
  have h : (L1905Cq i).toQ ≤ (L1905Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1905Hwlo : ∀ i, ((L1905Cq i).toQ : ℝ) - ((L1905Lo i).toQ : ℝ) ≤ ((L1905Wq i).toQ : ℝ) := by
  intro i
  have h : (L1905Cq i).toQ - (L1905Lo i).toQ ≤ (L1905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1905Hwhi : ∀ i, ((L1905Hi i).toQ : ℝ) - ((L1905Cq i).toQ : ℝ) ≤ ((L1905Wq i).toQ : ℝ) := by
  intro i
  have h : (L1905Hi i).toQ - (L1905Cq i).toQ ≤ (L1905Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1905Ctx : NLCtx L1905Cert :=
  mkCtx L1905Cert L1905Hlo L1905Hhi L1905Hwlo L1905Hwhi

/-- **The packed terminal accepts `L1905`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1905Term : pCheckTerm L1905W L1905Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1905TermPos : ∀ x ∈ L1905Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1905Ctx) L1905W_le L1905W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1905Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1905Shape pshapes_len)
    L1905Shape hpos hfoldPS L1905Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1905Bank {x : Fin 6 → ℝ} (hx : x ∈ L1905Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1905TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1906 -/

def L1906Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1906Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1906Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1906Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1906Cert : NLICert6 := mkRad2Cert L1906Lo L1906Hi L1906Cq L1906Wq

def L1906W : Fin 6 → PInt := rad2W L1906Cert

theorem L1906W_le : ∀ i, (L1906Cert.wq i).toQ ≤ (L1906W i).toQ := rad2W_le _

theorem L1906W_nonneg : ∀ i, 0 ≤ (L1906Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1906Wq i).toQ := by fin_cases i <;> norm_num [L1906Wq, QR.toQ]
  exact h

theorem L1906Shape : L1906Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1906Hlo : ∀ i, ((L1906Lo i).toQ : ℝ) ≤ ((L1906Cq i).toQ : ℝ) := by
  intro i
  have h : (L1906Lo i).toQ ≤ (L1906Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1906Hhi : ∀ i, ((L1906Cq i).toQ : ℝ) ≤ ((L1906Hi i).toQ : ℝ) := by
  intro i
  have h : (L1906Cq i).toQ ≤ (L1906Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1906Hwlo : ∀ i, ((L1906Cq i).toQ : ℝ) - ((L1906Lo i).toQ : ℝ) ≤ ((L1906Wq i).toQ : ℝ) := by
  intro i
  have h : (L1906Cq i).toQ - (L1906Lo i).toQ ≤ (L1906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1906Hwhi : ∀ i, ((L1906Hi i).toQ : ℝ) - ((L1906Cq i).toQ : ℝ) ≤ ((L1906Wq i).toQ : ℝ) := by
  intro i
  have h : (L1906Hi i).toQ - (L1906Cq i).toQ ≤ (L1906Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1906Ctx : NLCtx L1906Cert :=
  mkCtx L1906Cert L1906Hlo L1906Hhi L1906Hwlo L1906Hwhi

/-- **The packed terminal accepts `L1906`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1906Term : pCheckTerm L1906W L1906Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1906TermPos : ∀ x ∈ L1906Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1906Ctx) L1906W_le L1906W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1906Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1906Shape pshapes_len)
    L1906Shape hpos hfoldPS L1906Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1906Bank {x : Fin 6 → ℝ} (hx : x ∈ L1906Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1906TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1907 -/

def L1907Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1907Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1907Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1907Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1907Cert : NLICert6 := mkRad2Cert L1907Lo L1907Hi L1907Cq L1907Wq

def L1907W : Fin 6 → PInt := rad2W L1907Cert

theorem L1907W_le : ∀ i, (L1907Cert.wq i).toQ ≤ (L1907W i).toQ := rad2W_le _

theorem L1907W_nonneg : ∀ i, 0 ≤ (L1907Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1907Wq i).toQ := by fin_cases i <;> norm_num [L1907Wq, QR.toQ]
  exact h

theorem L1907Shape : L1907Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1907Hlo : ∀ i, ((L1907Lo i).toQ : ℝ) ≤ ((L1907Cq i).toQ : ℝ) := by
  intro i
  have h : (L1907Lo i).toQ ≤ (L1907Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1907Hhi : ∀ i, ((L1907Cq i).toQ : ℝ) ≤ ((L1907Hi i).toQ : ℝ) := by
  intro i
  have h : (L1907Cq i).toQ ≤ (L1907Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1907Hwlo : ∀ i, ((L1907Cq i).toQ : ℝ) - ((L1907Lo i).toQ : ℝ) ≤ ((L1907Wq i).toQ : ℝ) := by
  intro i
  have h : (L1907Cq i).toQ - (L1907Lo i).toQ ≤ (L1907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1907Hwhi : ∀ i, ((L1907Hi i).toQ : ℝ) - ((L1907Cq i).toQ : ℝ) ≤ ((L1907Wq i).toQ : ℝ) := by
  intro i
  have h : (L1907Hi i).toQ - (L1907Cq i).toQ ≤ (L1907Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1907Ctx : NLCtx L1907Cert :=
  mkCtx L1907Cert L1907Hlo L1907Hhi L1907Hwlo L1907Hwhi

/-- **The packed terminal accepts `L1907`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1907Term : pCheckTerm L1907W L1907Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1907TermPos : ∀ x ∈ L1907Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1907Ctx) L1907W_le L1907W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1907Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1907Shape pshapes_len)
    L1907Shape hpos hfoldPS L1907Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1907Bank {x : Fin 6 → ℝ} (hx : x ∈ L1907Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1907TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1908 -/

def L1908Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1908Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1908Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1908Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1908Cert : NLICert6 := mkRad2Cert L1908Lo L1908Hi L1908Cq L1908Wq

def L1908W : Fin 6 → PInt := rad2W L1908Cert

theorem L1908W_le : ∀ i, (L1908Cert.wq i).toQ ≤ (L1908W i).toQ := rad2W_le _

theorem L1908W_nonneg : ∀ i, 0 ≤ (L1908Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1908Wq i).toQ := by fin_cases i <;> norm_num [L1908Wq, QR.toQ]
  exact h

theorem L1908Shape : L1908Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1908Hlo : ∀ i, ((L1908Lo i).toQ : ℝ) ≤ ((L1908Cq i).toQ : ℝ) := by
  intro i
  have h : (L1908Lo i).toQ ≤ (L1908Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1908Hhi : ∀ i, ((L1908Cq i).toQ : ℝ) ≤ ((L1908Hi i).toQ : ℝ) := by
  intro i
  have h : (L1908Cq i).toQ ≤ (L1908Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1908Hwlo : ∀ i, ((L1908Cq i).toQ : ℝ) - ((L1908Lo i).toQ : ℝ) ≤ ((L1908Wq i).toQ : ℝ) := by
  intro i
  have h : (L1908Cq i).toQ - (L1908Lo i).toQ ≤ (L1908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1908Hwhi : ∀ i, ((L1908Hi i).toQ : ℝ) - ((L1908Cq i).toQ : ℝ) ≤ ((L1908Wq i).toQ : ℝ) := by
  intro i
  have h : (L1908Hi i).toQ - (L1908Cq i).toQ ≤ (L1908Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1908Ctx : NLCtx L1908Cert :=
  mkCtx L1908Cert L1908Hlo L1908Hhi L1908Hwlo L1908Hwhi

/-- **The packed terminal accepts `L1908`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1908Term : pCheckTerm L1908W L1908Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1908TermPos : ∀ x ∈ L1908Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1908Ctx) L1908W_le L1908W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1908Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1908Shape pshapes_len)
    L1908Shape hpos hfoldPS L1908Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1908Bank {x : Fin 6 → ℝ} (hx : x ∈ L1908Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1908TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1909 -/

def L1909Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1909Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1909Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1909Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1909Cert : NLICert6 := mkRad2Cert L1909Lo L1909Hi L1909Cq L1909Wq

def L1909W : Fin 6 → PInt := rad2W L1909Cert

theorem L1909W_le : ∀ i, (L1909Cert.wq i).toQ ≤ (L1909W i).toQ := rad2W_le _

theorem L1909W_nonneg : ∀ i, 0 ≤ (L1909Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1909Wq i).toQ := by fin_cases i <;> norm_num [L1909Wq, QR.toQ]
  exact h

theorem L1909Shape : L1909Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1909Hlo : ∀ i, ((L1909Lo i).toQ : ℝ) ≤ ((L1909Cq i).toQ : ℝ) := by
  intro i
  have h : (L1909Lo i).toQ ≤ (L1909Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1909Hhi : ∀ i, ((L1909Cq i).toQ : ℝ) ≤ ((L1909Hi i).toQ : ℝ) := by
  intro i
  have h : (L1909Cq i).toQ ≤ (L1909Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1909Hwlo : ∀ i, ((L1909Cq i).toQ : ℝ) - ((L1909Lo i).toQ : ℝ) ≤ ((L1909Wq i).toQ : ℝ) := by
  intro i
  have h : (L1909Cq i).toQ - (L1909Lo i).toQ ≤ (L1909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1909Hwhi : ∀ i, ((L1909Hi i).toQ : ℝ) - ((L1909Cq i).toQ : ℝ) ≤ ((L1909Wq i).toQ : ℝ) := by
  intro i
  have h : (L1909Hi i).toQ - (L1909Cq i).toQ ≤ (L1909Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1909Ctx : NLCtx L1909Cert :=
  mkCtx L1909Cert L1909Hlo L1909Hhi L1909Hwlo L1909Hwhi

/-- **The packed terminal accepts `L1909`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1909Term : pCheckTerm L1909W L1909Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1909TermPos : ∀ x ∈ L1909Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1909Ctx) L1909W_le L1909W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1909Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1909Shape pshapes_len)
    L1909Shape hpos hfoldPS L1909Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1909Bank {x : Fin 6 → ℝ} (hx : x ∈ L1909Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1909TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1910 -/

def L1910Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1910Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1910Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1910Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1910Cert : NLICert6 := mkRad2Cert L1910Lo L1910Hi L1910Cq L1910Wq

def L1910W : Fin 6 → PInt := rad2W L1910Cert

theorem L1910W_le : ∀ i, (L1910Cert.wq i).toQ ≤ (L1910W i).toQ := rad2W_le _

theorem L1910W_nonneg : ∀ i, 0 ≤ (L1910Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1910Wq i).toQ := by fin_cases i <;> norm_num [L1910Wq, QR.toQ]
  exact h

theorem L1910Shape : L1910Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1910Hlo : ∀ i, ((L1910Lo i).toQ : ℝ) ≤ ((L1910Cq i).toQ : ℝ) := by
  intro i
  have h : (L1910Lo i).toQ ≤ (L1910Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1910Hhi : ∀ i, ((L1910Cq i).toQ : ℝ) ≤ ((L1910Hi i).toQ : ℝ) := by
  intro i
  have h : (L1910Cq i).toQ ≤ (L1910Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1910Hwlo : ∀ i, ((L1910Cq i).toQ : ℝ) - ((L1910Lo i).toQ : ℝ) ≤ ((L1910Wq i).toQ : ℝ) := by
  intro i
  have h : (L1910Cq i).toQ - (L1910Lo i).toQ ≤ (L1910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1910Hwhi : ∀ i, ((L1910Hi i).toQ : ℝ) - ((L1910Cq i).toQ : ℝ) ≤ ((L1910Wq i).toQ : ℝ) := by
  intro i
  have h : (L1910Hi i).toQ - (L1910Cq i).toQ ≤ (L1910Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1910Ctx : NLCtx L1910Cert :=
  mkCtx L1910Cert L1910Hlo L1910Hhi L1910Hwlo L1910Hwhi

/-- **The packed terminal accepts `L1910`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1910Term : pCheckTerm L1910W L1910Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1910TermPos : ∀ x ∈ L1910Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1910Ctx) L1910W_le L1910W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1910Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1910Shape pshapes_len)
    L1910Shape hpos hfoldPS L1910Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1910Bank {x : Fin 6 → ℝ} (hx : x ∈ L1910Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1910TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1911 -/

def L1911Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1911Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1911Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1911Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1911Cert : NLICert6 := mkRad2Cert L1911Lo L1911Hi L1911Cq L1911Wq

def L1911W : Fin 6 → PInt := rad2W L1911Cert

theorem L1911W_le : ∀ i, (L1911Cert.wq i).toQ ≤ (L1911W i).toQ := rad2W_le _

theorem L1911W_nonneg : ∀ i, 0 ≤ (L1911Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1911Wq i).toQ := by fin_cases i <;> norm_num [L1911Wq, QR.toQ]
  exact h

theorem L1911Shape : L1911Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1911Hlo : ∀ i, ((L1911Lo i).toQ : ℝ) ≤ ((L1911Cq i).toQ : ℝ) := by
  intro i
  have h : (L1911Lo i).toQ ≤ (L1911Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1911Hhi : ∀ i, ((L1911Cq i).toQ : ℝ) ≤ ((L1911Hi i).toQ : ℝ) := by
  intro i
  have h : (L1911Cq i).toQ ≤ (L1911Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1911Hwlo : ∀ i, ((L1911Cq i).toQ : ℝ) - ((L1911Lo i).toQ : ℝ) ≤ ((L1911Wq i).toQ : ℝ) := by
  intro i
  have h : (L1911Cq i).toQ - (L1911Lo i).toQ ≤ (L1911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1911Hwhi : ∀ i, ((L1911Hi i).toQ : ℝ) - ((L1911Cq i).toQ : ℝ) ≤ ((L1911Wq i).toQ : ℝ) := by
  intro i
  have h : (L1911Hi i).toQ - (L1911Cq i).toQ ≤ (L1911Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1911Ctx : NLCtx L1911Cert :=
  mkCtx L1911Cert L1911Hlo L1911Hhi L1911Hwlo L1911Hwhi

/-- **The packed terminal accepts `L1911`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1911Term : pCheckTerm L1911W L1911Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1911TermPos : ∀ x ∈ L1911Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1911Ctx) L1911W_le L1911W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1911Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1911Shape pshapes_len)
    L1911Shape hpos hfoldPS L1911Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1911Bank {x : Fin 6 → ℝ} (hx : x ∈ L1911Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1911TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1912 -/

def L1912Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1912Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1912Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1912Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1912Cert : NLICert6 := mkRad2Cert L1912Lo L1912Hi L1912Cq L1912Wq

def L1912W : Fin 6 → PInt := rad2W L1912Cert

theorem L1912W_le : ∀ i, (L1912Cert.wq i).toQ ≤ (L1912W i).toQ := rad2W_le _

theorem L1912W_nonneg : ∀ i, 0 ≤ (L1912Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1912Wq i).toQ := by fin_cases i <;> norm_num [L1912Wq, QR.toQ]
  exact h

theorem L1912Shape : L1912Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1912Hlo : ∀ i, ((L1912Lo i).toQ : ℝ) ≤ ((L1912Cq i).toQ : ℝ) := by
  intro i
  have h : (L1912Lo i).toQ ≤ (L1912Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1912Hhi : ∀ i, ((L1912Cq i).toQ : ℝ) ≤ ((L1912Hi i).toQ : ℝ) := by
  intro i
  have h : (L1912Cq i).toQ ≤ (L1912Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1912Hwlo : ∀ i, ((L1912Cq i).toQ : ℝ) - ((L1912Lo i).toQ : ℝ) ≤ ((L1912Wq i).toQ : ℝ) := by
  intro i
  have h : (L1912Cq i).toQ - (L1912Lo i).toQ ≤ (L1912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1912Hwhi : ∀ i, ((L1912Hi i).toQ : ℝ) - ((L1912Cq i).toQ : ℝ) ≤ ((L1912Wq i).toQ : ℝ) := by
  intro i
  have h : (L1912Hi i).toQ - (L1912Cq i).toQ ≤ (L1912Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1912Ctx : NLCtx L1912Cert :=
  mkCtx L1912Cert L1912Hlo L1912Hhi L1912Hwlo L1912Hwhi

/-- **The packed terminal accepts `L1912`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1912Term : pCheckTerm L1912W L1912Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1912TermPos : ∀ x ∈ L1912Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1912Ctx) L1912W_le L1912W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1912Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1912Shape pshapes_len)
    L1912Shape hpos hfoldPS L1912Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1912Bank {x : Fin 6 → ℝ} (hx : x ∈ L1912Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1912TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1913 -/

def L1913Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1913Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1913Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1913Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1913Cert : NLICert6 := mkRad2Cert L1913Lo L1913Hi L1913Cq L1913Wq

def L1913W : Fin 6 → PInt := rad2W L1913Cert

theorem L1913W_le : ∀ i, (L1913Cert.wq i).toQ ≤ (L1913W i).toQ := rad2W_le _

theorem L1913W_nonneg : ∀ i, 0 ≤ (L1913Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1913Wq i).toQ := by fin_cases i <;> norm_num [L1913Wq, QR.toQ]
  exact h

theorem L1913Shape : L1913Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1913Hlo : ∀ i, ((L1913Lo i).toQ : ℝ) ≤ ((L1913Cq i).toQ : ℝ) := by
  intro i
  have h : (L1913Lo i).toQ ≤ (L1913Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1913Hhi : ∀ i, ((L1913Cq i).toQ : ℝ) ≤ ((L1913Hi i).toQ : ℝ) := by
  intro i
  have h : (L1913Cq i).toQ ≤ (L1913Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1913Hwlo : ∀ i, ((L1913Cq i).toQ : ℝ) - ((L1913Lo i).toQ : ℝ) ≤ ((L1913Wq i).toQ : ℝ) := by
  intro i
  have h : (L1913Cq i).toQ - (L1913Lo i).toQ ≤ (L1913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1913Hwhi : ∀ i, ((L1913Hi i).toQ : ℝ) - ((L1913Cq i).toQ : ℝ) ≤ ((L1913Wq i).toQ : ℝ) := by
  intro i
  have h : (L1913Hi i).toQ - (L1913Cq i).toQ ≤ (L1913Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1913Ctx : NLCtx L1913Cert :=
  mkCtx L1913Cert L1913Hlo L1913Hhi L1913Hwlo L1913Hwhi

/-- **The packed terminal accepts `L1913`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1913Term : pCheckTerm L1913W L1913Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1913TermPos : ∀ x ∈ L1913Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1913Ctx) L1913W_le L1913W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1913Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1913Shape pshapes_len)
    L1913Shape hpos hfoldPS L1913Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1913Bank {x : Fin 6 → ℝ} (hx : x ∈ L1913Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1913TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1914 -/

def L1914Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1914Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1914Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1914Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1914Cert : NLICert6 := mkRad2Cert L1914Lo L1914Hi L1914Cq L1914Wq

def L1914W : Fin 6 → PInt := rad2W L1914Cert

theorem L1914W_le : ∀ i, (L1914Cert.wq i).toQ ≤ (L1914W i).toQ := rad2W_le _

theorem L1914W_nonneg : ∀ i, 0 ≤ (L1914Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1914Wq i).toQ := by fin_cases i <;> norm_num [L1914Wq, QR.toQ]
  exact h

theorem L1914Shape : L1914Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1914Hlo : ∀ i, ((L1914Lo i).toQ : ℝ) ≤ ((L1914Cq i).toQ : ℝ) := by
  intro i
  have h : (L1914Lo i).toQ ≤ (L1914Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1914Hhi : ∀ i, ((L1914Cq i).toQ : ℝ) ≤ ((L1914Hi i).toQ : ℝ) := by
  intro i
  have h : (L1914Cq i).toQ ≤ (L1914Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1914Hwlo : ∀ i, ((L1914Cq i).toQ : ℝ) - ((L1914Lo i).toQ : ℝ) ≤ ((L1914Wq i).toQ : ℝ) := by
  intro i
  have h : (L1914Cq i).toQ - (L1914Lo i).toQ ≤ (L1914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1914Hwhi : ∀ i, ((L1914Hi i).toQ : ℝ) - ((L1914Cq i).toQ : ℝ) ≤ ((L1914Wq i).toQ : ℝ) := by
  intro i
  have h : (L1914Hi i).toQ - (L1914Cq i).toQ ≤ (L1914Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1914Ctx : NLCtx L1914Cert :=
  mkCtx L1914Cert L1914Hlo L1914Hhi L1914Hwlo L1914Hwhi

/-- **The packed terminal accepts `L1914`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1914Term : pCheckTerm L1914W L1914Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1914TermPos : ∀ x ∈ L1914Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1914Ctx) L1914W_le L1914W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1914Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1914Shape pshapes_len)
    L1914Shape hpos hfoldPS L1914Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1914Bank {x : Fin 6 → ℝ} (hx : x ∈ L1914Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1914TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1915 -/

def L1915Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1915Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1915Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1915Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1915Cert : NLICert6 := mkRad2Cert L1915Lo L1915Hi L1915Cq L1915Wq

def L1915W : Fin 6 → PInt := rad2W L1915Cert

theorem L1915W_le : ∀ i, (L1915Cert.wq i).toQ ≤ (L1915W i).toQ := rad2W_le _

theorem L1915W_nonneg : ∀ i, 0 ≤ (L1915Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1915Wq i).toQ := by fin_cases i <;> norm_num [L1915Wq, QR.toQ]
  exact h

theorem L1915Shape : L1915Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1915Hlo : ∀ i, ((L1915Lo i).toQ : ℝ) ≤ ((L1915Cq i).toQ : ℝ) := by
  intro i
  have h : (L1915Lo i).toQ ≤ (L1915Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1915Hhi : ∀ i, ((L1915Cq i).toQ : ℝ) ≤ ((L1915Hi i).toQ : ℝ) := by
  intro i
  have h : (L1915Cq i).toQ ≤ (L1915Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1915Hwlo : ∀ i, ((L1915Cq i).toQ : ℝ) - ((L1915Lo i).toQ : ℝ) ≤ ((L1915Wq i).toQ : ℝ) := by
  intro i
  have h : (L1915Cq i).toQ - (L1915Lo i).toQ ≤ (L1915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1915Hwhi : ∀ i, ((L1915Hi i).toQ : ℝ) - ((L1915Cq i).toQ : ℝ) ≤ ((L1915Wq i).toQ : ℝ) := by
  intro i
  have h : (L1915Hi i).toQ - (L1915Cq i).toQ ≤ (L1915Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1915Ctx : NLCtx L1915Cert :=
  mkCtx L1915Cert L1915Hlo L1915Hhi L1915Hwlo L1915Hwhi

/-- **The packed terminal accepts `L1915`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1915Term : pCheckTerm L1915W L1915Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1915TermPos : ∀ x ∈ L1915Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1915Ctx) L1915W_le L1915W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1915Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1915Shape pshapes_len)
    L1915Shape hpos hfoldPS L1915Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1915Bank {x : Fin 6 → ℝ} (hx : x ∈ L1915Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1915TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1916 -/

def L1916Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1916Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1916Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1916Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1916Cert : NLICert6 := mkRad2Cert L1916Lo L1916Hi L1916Cq L1916Wq

def L1916W : Fin 6 → PInt := rad2W L1916Cert

theorem L1916W_le : ∀ i, (L1916Cert.wq i).toQ ≤ (L1916W i).toQ := rad2W_le _

theorem L1916W_nonneg : ∀ i, 0 ≤ (L1916Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1916Wq i).toQ := by fin_cases i <;> norm_num [L1916Wq, QR.toQ]
  exact h

theorem L1916Shape : L1916Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1916Hlo : ∀ i, ((L1916Lo i).toQ : ℝ) ≤ ((L1916Cq i).toQ : ℝ) := by
  intro i
  have h : (L1916Lo i).toQ ≤ (L1916Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1916Hhi : ∀ i, ((L1916Cq i).toQ : ℝ) ≤ ((L1916Hi i).toQ : ℝ) := by
  intro i
  have h : (L1916Cq i).toQ ≤ (L1916Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1916Hwlo : ∀ i, ((L1916Cq i).toQ : ℝ) - ((L1916Lo i).toQ : ℝ) ≤ ((L1916Wq i).toQ : ℝ) := by
  intro i
  have h : (L1916Cq i).toQ - (L1916Lo i).toQ ≤ (L1916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1916Hwhi : ∀ i, ((L1916Hi i).toQ : ℝ) - ((L1916Cq i).toQ : ℝ) ≤ ((L1916Wq i).toQ : ℝ) := by
  intro i
  have h : (L1916Hi i).toQ - (L1916Cq i).toQ ≤ (L1916Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1916Ctx : NLCtx L1916Cert :=
  mkCtx L1916Cert L1916Hlo L1916Hhi L1916Hwlo L1916Hwhi

/-- **The packed terminal accepts `L1916`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1916Term : pCheckTerm L1916W L1916Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1916TermPos : ∀ x ∈ L1916Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1916Ctx) L1916W_le L1916W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1916Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1916Shape pshapes_len)
    L1916Shape hpos hfoldPS L1916Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1916Bank {x : Fin 6 → ℝ} (hx : x ∈ L1916Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1916TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1917 -/

def L1917Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1917Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1917Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1917Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1917Cert : NLICert6 := mkRad2Cert L1917Lo L1917Hi L1917Cq L1917Wq

def L1917W : Fin 6 → PInt := rad2W L1917Cert

theorem L1917W_le : ∀ i, (L1917Cert.wq i).toQ ≤ (L1917W i).toQ := rad2W_le _

theorem L1917W_nonneg : ∀ i, 0 ≤ (L1917Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1917Wq i).toQ := by fin_cases i <;> norm_num [L1917Wq, QR.toQ]
  exact h

theorem L1917Shape : L1917Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1917Hlo : ∀ i, ((L1917Lo i).toQ : ℝ) ≤ ((L1917Cq i).toQ : ℝ) := by
  intro i
  have h : (L1917Lo i).toQ ≤ (L1917Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1917Hhi : ∀ i, ((L1917Cq i).toQ : ℝ) ≤ ((L1917Hi i).toQ : ℝ) := by
  intro i
  have h : (L1917Cq i).toQ ≤ (L1917Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1917Hwlo : ∀ i, ((L1917Cq i).toQ : ℝ) - ((L1917Lo i).toQ : ℝ) ≤ ((L1917Wq i).toQ : ℝ) := by
  intro i
  have h : (L1917Cq i).toQ - (L1917Lo i).toQ ≤ (L1917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1917Hwhi : ∀ i, ((L1917Hi i).toQ : ℝ) - ((L1917Cq i).toQ : ℝ) ≤ ((L1917Wq i).toQ : ℝ) := by
  intro i
  have h : (L1917Hi i).toQ - (L1917Cq i).toQ ≤ (L1917Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1917Ctx : NLCtx L1917Cert :=
  mkCtx L1917Cert L1917Hlo L1917Hhi L1917Hwlo L1917Hwhi

/-- **The packed terminal accepts `L1917`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1917Term : pCheckTerm L1917W L1917Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1917TermPos : ∀ x ∈ L1917Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1917Ctx) L1917W_le L1917W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1917Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1917Shape pshapes_len)
    L1917Shape hpos hfoldPS L1917Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1917Bank {x : Fin 6 → ℝ} (hx : x ∈ L1917Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1917TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1918 -/

def L1918Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1918Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1918Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1918Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1918Cert : NLICert6 := mkRad2Cert L1918Lo L1918Hi L1918Cq L1918Wq

def L1918W : Fin 6 → PInt := rad2W L1918Cert

theorem L1918W_le : ∀ i, (L1918Cert.wq i).toQ ≤ (L1918W i).toQ := rad2W_le _

theorem L1918W_nonneg : ∀ i, 0 ≤ (L1918Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1918Wq i).toQ := by fin_cases i <;> norm_num [L1918Wq, QR.toQ]
  exact h

theorem L1918Shape : L1918Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1918Hlo : ∀ i, ((L1918Lo i).toQ : ℝ) ≤ ((L1918Cq i).toQ : ℝ) := by
  intro i
  have h : (L1918Lo i).toQ ≤ (L1918Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1918Hhi : ∀ i, ((L1918Cq i).toQ : ℝ) ≤ ((L1918Hi i).toQ : ℝ) := by
  intro i
  have h : (L1918Cq i).toQ ≤ (L1918Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1918Hwlo : ∀ i, ((L1918Cq i).toQ : ℝ) - ((L1918Lo i).toQ : ℝ) ≤ ((L1918Wq i).toQ : ℝ) := by
  intro i
  have h : (L1918Cq i).toQ - (L1918Lo i).toQ ≤ (L1918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1918Hwhi : ∀ i, ((L1918Hi i).toQ : ℝ) - ((L1918Cq i).toQ : ℝ) ≤ ((L1918Wq i).toQ : ℝ) := by
  intro i
  have h : (L1918Hi i).toQ - (L1918Cq i).toQ ≤ (L1918Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1918Ctx : NLCtx L1918Cert :=
  mkCtx L1918Cert L1918Hlo L1918Hhi L1918Hwlo L1918Hwhi

/-- **The packed terminal accepts `L1918`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1918Term : pCheckTerm L1918W L1918Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1918TermPos : ∀ x ∈ L1918Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1918Ctx) L1918W_le L1918W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1918Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1918Shape pshapes_len)
    L1918Shape hpos hfoldPS L1918Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1918Bank {x : Fin 6 → ℝ} (hx : x ∈ L1918Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1918TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1919 -/

def L1919Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1919Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1919Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1919Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1919Cert : NLICert6 := mkRad2Cert L1919Lo L1919Hi L1919Cq L1919Wq

def L1919W : Fin 6 → PInt := rad2W L1919Cert

theorem L1919W_le : ∀ i, (L1919Cert.wq i).toQ ≤ (L1919W i).toQ := rad2W_le _

theorem L1919W_nonneg : ∀ i, 0 ≤ (L1919Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1919Wq i).toQ := by fin_cases i <;> norm_num [L1919Wq, QR.toQ]
  exact h

theorem L1919Shape : L1919Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1919Hlo : ∀ i, ((L1919Lo i).toQ : ℝ) ≤ ((L1919Cq i).toQ : ℝ) := by
  intro i
  have h : (L1919Lo i).toQ ≤ (L1919Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1919Hhi : ∀ i, ((L1919Cq i).toQ : ℝ) ≤ ((L1919Hi i).toQ : ℝ) := by
  intro i
  have h : (L1919Cq i).toQ ≤ (L1919Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1919Hwlo : ∀ i, ((L1919Cq i).toQ : ℝ) - ((L1919Lo i).toQ : ℝ) ≤ ((L1919Wq i).toQ : ℝ) := by
  intro i
  have h : (L1919Cq i).toQ - (L1919Lo i).toQ ≤ (L1919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1919Hwhi : ∀ i, ((L1919Hi i).toQ : ℝ) - ((L1919Cq i).toQ : ℝ) ≤ ((L1919Wq i).toQ : ℝ) := by
  intro i
  have h : (L1919Hi i).toQ - (L1919Cq i).toQ ≤ (L1919Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1919Ctx : NLCtx L1919Cert :=
  mkCtx L1919Cert L1919Hlo L1919Hhi L1919Hwlo L1919Hwhi

/-- **The packed terminal accepts `L1919`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1919Term : pCheckTerm L1919W L1919Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1919TermPos : ∀ x ∈ L1919Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1919Ctx) L1919W_le L1919W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1919Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1919Shape pshapes_len)
    L1919Shape hpos hfoldPS L1919Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1919Bank {x : Fin 6 → ℝ} (hx : x ∈ L1919Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1919TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
