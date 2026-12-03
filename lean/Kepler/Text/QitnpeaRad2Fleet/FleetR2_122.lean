/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_122 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1952 -/

def L1952Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1952Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1952Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1952Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1952Cert : NLICert6 := mkRad2Cert L1952Lo L1952Hi L1952Cq L1952Wq

def L1952W : Fin 6 → PInt := rad2W L1952Cert

theorem L1952W_le : ∀ i, (L1952Cert.wq i).toQ ≤ (L1952W i).toQ := rad2W_le _

theorem L1952W_nonneg : ∀ i, 0 ≤ (L1952Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1952Wq i).toQ := by fin_cases i <;> norm_num [L1952Wq, QR.toQ]
  exact h

theorem L1952Shape : L1952Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1952Hlo : ∀ i, ((L1952Lo i).toQ : ℝ) ≤ ((L1952Cq i).toQ : ℝ) := by
  intro i
  have h : (L1952Lo i).toQ ≤ (L1952Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1952Hhi : ∀ i, ((L1952Cq i).toQ : ℝ) ≤ ((L1952Hi i).toQ : ℝ) := by
  intro i
  have h : (L1952Cq i).toQ ≤ (L1952Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1952Hwlo : ∀ i, ((L1952Cq i).toQ : ℝ) - ((L1952Lo i).toQ : ℝ) ≤ ((L1952Wq i).toQ : ℝ) := by
  intro i
  have h : (L1952Cq i).toQ - (L1952Lo i).toQ ≤ (L1952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1952Hwhi : ∀ i, ((L1952Hi i).toQ : ℝ) - ((L1952Cq i).toQ : ℝ) ≤ ((L1952Wq i).toQ : ℝ) := by
  intro i
  have h : (L1952Hi i).toQ - (L1952Cq i).toQ ≤ (L1952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1952Ctx : NLCtx L1952Cert :=
  mkCtx L1952Cert L1952Hlo L1952Hhi L1952Hwlo L1952Hwhi

/-- **The packed terminal accepts `L1952`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1952Term : pCheckTerm L1952W L1952Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1952TermPos : ∀ x ∈ L1952Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1952Ctx) L1952W_le L1952W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1952Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1952Shape pshapes_len)
    L1952Shape hpos hfoldPS L1952Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1952Bank {x : Fin 6 → ℝ} (hx : x ∈ L1952Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1952TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1953 -/

def L1953Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1953Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1953Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1953Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1953Cert : NLICert6 := mkRad2Cert L1953Lo L1953Hi L1953Cq L1953Wq

def L1953W : Fin 6 → PInt := rad2W L1953Cert

theorem L1953W_le : ∀ i, (L1953Cert.wq i).toQ ≤ (L1953W i).toQ := rad2W_le _

theorem L1953W_nonneg : ∀ i, 0 ≤ (L1953Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1953Wq i).toQ := by fin_cases i <;> norm_num [L1953Wq, QR.toQ]
  exact h

theorem L1953Shape : L1953Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1953Hlo : ∀ i, ((L1953Lo i).toQ : ℝ) ≤ ((L1953Cq i).toQ : ℝ) := by
  intro i
  have h : (L1953Lo i).toQ ≤ (L1953Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1953Hhi : ∀ i, ((L1953Cq i).toQ : ℝ) ≤ ((L1953Hi i).toQ : ℝ) := by
  intro i
  have h : (L1953Cq i).toQ ≤ (L1953Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1953Hwlo : ∀ i, ((L1953Cq i).toQ : ℝ) - ((L1953Lo i).toQ : ℝ) ≤ ((L1953Wq i).toQ : ℝ) := by
  intro i
  have h : (L1953Cq i).toQ - (L1953Lo i).toQ ≤ (L1953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1953Hwhi : ∀ i, ((L1953Hi i).toQ : ℝ) - ((L1953Cq i).toQ : ℝ) ≤ ((L1953Wq i).toQ : ℝ) := by
  intro i
  have h : (L1953Hi i).toQ - (L1953Cq i).toQ ≤ (L1953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1953Ctx : NLCtx L1953Cert :=
  mkCtx L1953Cert L1953Hlo L1953Hhi L1953Hwlo L1953Hwhi

/-- **The packed terminal accepts `L1953`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1953Term : pCheckTerm L1953W L1953Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1953TermPos : ∀ x ∈ L1953Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1953Ctx) L1953W_le L1953W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1953Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1953Shape pshapes_len)
    L1953Shape hpos hfoldPS L1953Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1953Bank {x : Fin 6 → ℝ} (hx : x ∈ L1953Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1953TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1954 -/

def L1954Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1954Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1954Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1954Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1954Cert : NLICert6 := mkRad2Cert L1954Lo L1954Hi L1954Cq L1954Wq

def L1954W : Fin 6 → PInt := rad2W L1954Cert

theorem L1954W_le : ∀ i, (L1954Cert.wq i).toQ ≤ (L1954W i).toQ := rad2W_le _

theorem L1954W_nonneg : ∀ i, 0 ≤ (L1954Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1954Wq i).toQ := by fin_cases i <;> norm_num [L1954Wq, QR.toQ]
  exact h

theorem L1954Shape : L1954Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1954Hlo : ∀ i, ((L1954Lo i).toQ : ℝ) ≤ ((L1954Cq i).toQ : ℝ) := by
  intro i
  have h : (L1954Lo i).toQ ≤ (L1954Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1954Hhi : ∀ i, ((L1954Cq i).toQ : ℝ) ≤ ((L1954Hi i).toQ : ℝ) := by
  intro i
  have h : (L1954Cq i).toQ ≤ (L1954Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1954Hwlo : ∀ i, ((L1954Cq i).toQ : ℝ) - ((L1954Lo i).toQ : ℝ) ≤ ((L1954Wq i).toQ : ℝ) := by
  intro i
  have h : (L1954Cq i).toQ - (L1954Lo i).toQ ≤ (L1954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1954Hwhi : ∀ i, ((L1954Hi i).toQ : ℝ) - ((L1954Cq i).toQ : ℝ) ≤ ((L1954Wq i).toQ : ℝ) := by
  intro i
  have h : (L1954Hi i).toQ - (L1954Cq i).toQ ≤ (L1954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1954Ctx : NLCtx L1954Cert :=
  mkCtx L1954Cert L1954Hlo L1954Hhi L1954Hwlo L1954Hwhi

/-- **The packed terminal accepts `L1954`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1954Term : pCheckTerm L1954W L1954Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1954TermPos : ∀ x ∈ L1954Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1954Ctx) L1954W_le L1954W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1954Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1954Shape pshapes_len)
    L1954Shape hpos hfoldPS L1954Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1954Bank {x : Fin 6 → ℝ} (hx : x ∈ L1954Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1954TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1955 -/

def L1955Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1955Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1955Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1955Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1955Cert : NLICert6 := mkRad2Cert L1955Lo L1955Hi L1955Cq L1955Wq

def L1955W : Fin 6 → PInt := rad2W L1955Cert

theorem L1955W_le : ∀ i, (L1955Cert.wq i).toQ ≤ (L1955W i).toQ := rad2W_le _

theorem L1955W_nonneg : ∀ i, 0 ≤ (L1955Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1955Wq i).toQ := by fin_cases i <;> norm_num [L1955Wq, QR.toQ]
  exact h

theorem L1955Shape : L1955Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1955Hlo : ∀ i, ((L1955Lo i).toQ : ℝ) ≤ ((L1955Cq i).toQ : ℝ) := by
  intro i
  have h : (L1955Lo i).toQ ≤ (L1955Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1955Hhi : ∀ i, ((L1955Cq i).toQ : ℝ) ≤ ((L1955Hi i).toQ : ℝ) := by
  intro i
  have h : (L1955Cq i).toQ ≤ (L1955Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1955Hwlo : ∀ i, ((L1955Cq i).toQ : ℝ) - ((L1955Lo i).toQ : ℝ) ≤ ((L1955Wq i).toQ : ℝ) := by
  intro i
  have h : (L1955Cq i).toQ - (L1955Lo i).toQ ≤ (L1955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1955Hwhi : ∀ i, ((L1955Hi i).toQ : ℝ) - ((L1955Cq i).toQ : ℝ) ≤ ((L1955Wq i).toQ : ℝ) := by
  intro i
  have h : (L1955Hi i).toQ - (L1955Cq i).toQ ≤ (L1955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1955Ctx : NLCtx L1955Cert :=
  mkCtx L1955Cert L1955Hlo L1955Hhi L1955Hwlo L1955Hwhi

/-- **The packed terminal accepts `L1955`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1955Term : pCheckTerm L1955W L1955Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1955TermPos : ∀ x ∈ L1955Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1955Ctx) L1955W_le L1955W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1955Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1955Shape pshapes_len)
    L1955Shape hpos hfoldPS L1955Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1955Bank {x : Fin 6 → ℝ} (hx : x ∈ L1955Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1955TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1956 -/

def L1956Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1956Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1956Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1956Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1956Cert : NLICert6 := mkRad2Cert L1956Lo L1956Hi L1956Cq L1956Wq

def L1956W : Fin 6 → PInt := rad2W L1956Cert

theorem L1956W_le : ∀ i, (L1956Cert.wq i).toQ ≤ (L1956W i).toQ := rad2W_le _

theorem L1956W_nonneg : ∀ i, 0 ≤ (L1956Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1956Wq i).toQ := by fin_cases i <;> norm_num [L1956Wq, QR.toQ]
  exact h

theorem L1956Shape : L1956Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1956Hlo : ∀ i, ((L1956Lo i).toQ : ℝ) ≤ ((L1956Cq i).toQ : ℝ) := by
  intro i
  have h : (L1956Lo i).toQ ≤ (L1956Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1956Hhi : ∀ i, ((L1956Cq i).toQ : ℝ) ≤ ((L1956Hi i).toQ : ℝ) := by
  intro i
  have h : (L1956Cq i).toQ ≤ (L1956Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1956Hwlo : ∀ i, ((L1956Cq i).toQ : ℝ) - ((L1956Lo i).toQ : ℝ) ≤ ((L1956Wq i).toQ : ℝ) := by
  intro i
  have h : (L1956Cq i).toQ - (L1956Lo i).toQ ≤ (L1956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1956Hwhi : ∀ i, ((L1956Hi i).toQ : ℝ) - ((L1956Cq i).toQ : ℝ) ≤ ((L1956Wq i).toQ : ℝ) := by
  intro i
  have h : (L1956Hi i).toQ - (L1956Cq i).toQ ≤ (L1956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1956Ctx : NLCtx L1956Cert :=
  mkCtx L1956Cert L1956Hlo L1956Hhi L1956Hwlo L1956Hwhi

/-- **The packed terminal accepts `L1956`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1956Term : pCheckTerm L1956W L1956Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1956TermPos : ∀ x ∈ L1956Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1956Ctx) L1956W_le L1956W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1956Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1956Shape pshapes_len)
    L1956Shape hpos hfoldPS L1956Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1956Bank {x : Fin 6 → ℝ} (hx : x ∈ L1956Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1956TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1957 -/

def L1957Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1957Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1957Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1957Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1957Cert : NLICert6 := mkRad2Cert L1957Lo L1957Hi L1957Cq L1957Wq

def L1957W : Fin 6 → PInt := rad2W L1957Cert

theorem L1957W_le : ∀ i, (L1957Cert.wq i).toQ ≤ (L1957W i).toQ := rad2W_le _

theorem L1957W_nonneg : ∀ i, 0 ≤ (L1957Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1957Wq i).toQ := by fin_cases i <;> norm_num [L1957Wq, QR.toQ]
  exact h

theorem L1957Shape : L1957Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1957Hlo : ∀ i, ((L1957Lo i).toQ : ℝ) ≤ ((L1957Cq i).toQ : ℝ) := by
  intro i
  have h : (L1957Lo i).toQ ≤ (L1957Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1957Hhi : ∀ i, ((L1957Cq i).toQ : ℝ) ≤ ((L1957Hi i).toQ : ℝ) := by
  intro i
  have h : (L1957Cq i).toQ ≤ (L1957Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1957Hwlo : ∀ i, ((L1957Cq i).toQ : ℝ) - ((L1957Lo i).toQ : ℝ) ≤ ((L1957Wq i).toQ : ℝ) := by
  intro i
  have h : (L1957Cq i).toQ - (L1957Lo i).toQ ≤ (L1957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1957Hwhi : ∀ i, ((L1957Hi i).toQ : ℝ) - ((L1957Cq i).toQ : ℝ) ≤ ((L1957Wq i).toQ : ℝ) := by
  intro i
  have h : (L1957Hi i).toQ - (L1957Cq i).toQ ≤ (L1957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1957Ctx : NLCtx L1957Cert :=
  mkCtx L1957Cert L1957Hlo L1957Hhi L1957Hwlo L1957Hwhi

/-- **The packed terminal accepts `L1957`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1957Term : pCheckTerm L1957W L1957Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1957TermPos : ∀ x ∈ L1957Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1957Ctx) L1957W_le L1957W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1957Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1957Shape pshapes_len)
    L1957Shape hpos hfoldPS L1957Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1957Bank {x : Fin 6 → ℝ} (hx : x ∈ L1957Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1957TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1958 -/

def L1958Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1958Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1958Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1958Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1958Cert : NLICert6 := mkRad2Cert L1958Lo L1958Hi L1958Cq L1958Wq

def L1958W : Fin 6 → PInt := rad2W L1958Cert

theorem L1958W_le : ∀ i, (L1958Cert.wq i).toQ ≤ (L1958W i).toQ := rad2W_le _

theorem L1958W_nonneg : ∀ i, 0 ≤ (L1958Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1958Wq i).toQ := by fin_cases i <;> norm_num [L1958Wq, QR.toQ]
  exact h

theorem L1958Shape : L1958Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1958Hlo : ∀ i, ((L1958Lo i).toQ : ℝ) ≤ ((L1958Cq i).toQ : ℝ) := by
  intro i
  have h : (L1958Lo i).toQ ≤ (L1958Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1958Hhi : ∀ i, ((L1958Cq i).toQ : ℝ) ≤ ((L1958Hi i).toQ : ℝ) := by
  intro i
  have h : (L1958Cq i).toQ ≤ (L1958Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1958Hwlo : ∀ i, ((L1958Cq i).toQ : ℝ) - ((L1958Lo i).toQ : ℝ) ≤ ((L1958Wq i).toQ : ℝ) := by
  intro i
  have h : (L1958Cq i).toQ - (L1958Lo i).toQ ≤ (L1958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1958Hwhi : ∀ i, ((L1958Hi i).toQ : ℝ) - ((L1958Cq i).toQ : ℝ) ≤ ((L1958Wq i).toQ : ℝ) := by
  intro i
  have h : (L1958Hi i).toQ - (L1958Cq i).toQ ≤ (L1958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1958Ctx : NLCtx L1958Cert :=
  mkCtx L1958Cert L1958Hlo L1958Hhi L1958Hwlo L1958Hwhi

/-- **The packed terminal accepts `L1958`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1958Term : pCheckTerm L1958W L1958Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1958TermPos : ∀ x ∈ L1958Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1958Ctx) L1958W_le L1958W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1958Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1958Shape pshapes_len)
    L1958Shape hpos hfoldPS L1958Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1958Bank {x : Fin 6 → ℝ} (hx : x ∈ L1958Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1958TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1959 -/

def L1959Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1959Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1959Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1959Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1959Cert : NLICert6 := mkRad2Cert L1959Lo L1959Hi L1959Cq L1959Wq

def L1959W : Fin 6 → PInt := rad2W L1959Cert

theorem L1959W_le : ∀ i, (L1959Cert.wq i).toQ ≤ (L1959W i).toQ := rad2W_le _

theorem L1959W_nonneg : ∀ i, 0 ≤ (L1959Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1959Wq i).toQ := by fin_cases i <;> norm_num [L1959Wq, QR.toQ]
  exact h

theorem L1959Shape : L1959Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1959Hlo : ∀ i, ((L1959Lo i).toQ : ℝ) ≤ ((L1959Cq i).toQ : ℝ) := by
  intro i
  have h : (L1959Lo i).toQ ≤ (L1959Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1959Hhi : ∀ i, ((L1959Cq i).toQ : ℝ) ≤ ((L1959Hi i).toQ : ℝ) := by
  intro i
  have h : (L1959Cq i).toQ ≤ (L1959Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1959Hwlo : ∀ i, ((L1959Cq i).toQ : ℝ) - ((L1959Lo i).toQ : ℝ) ≤ ((L1959Wq i).toQ : ℝ) := by
  intro i
  have h : (L1959Cq i).toQ - (L1959Lo i).toQ ≤ (L1959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1959Hwhi : ∀ i, ((L1959Hi i).toQ : ℝ) - ((L1959Cq i).toQ : ℝ) ≤ ((L1959Wq i).toQ : ℝ) := by
  intro i
  have h : (L1959Hi i).toQ - (L1959Cq i).toQ ≤ (L1959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1959Ctx : NLCtx L1959Cert :=
  mkCtx L1959Cert L1959Hlo L1959Hhi L1959Hwlo L1959Hwhi

/-- **The packed terminal accepts `L1959`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1959Term : pCheckTerm L1959W L1959Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1959TermPos : ∀ x ∈ L1959Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1959Ctx) L1959W_le L1959W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1959Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1959Shape pshapes_len)
    L1959Shape hpos hfoldPS L1959Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1959Bank {x : Fin 6 → ℝ} (hx : x ∈ L1959Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1959TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1960 -/

def L1960Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1960Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1960Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1960Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1960Cert : NLICert6 := mkRad2Cert L1960Lo L1960Hi L1960Cq L1960Wq

def L1960W : Fin 6 → PInt := rad2W L1960Cert

theorem L1960W_le : ∀ i, (L1960Cert.wq i).toQ ≤ (L1960W i).toQ := rad2W_le _

theorem L1960W_nonneg : ∀ i, 0 ≤ (L1960Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1960Wq i).toQ := by fin_cases i <;> norm_num [L1960Wq, QR.toQ]
  exact h

theorem L1960Shape : L1960Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1960Hlo : ∀ i, ((L1960Lo i).toQ : ℝ) ≤ ((L1960Cq i).toQ : ℝ) := by
  intro i
  have h : (L1960Lo i).toQ ≤ (L1960Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1960Hhi : ∀ i, ((L1960Cq i).toQ : ℝ) ≤ ((L1960Hi i).toQ : ℝ) := by
  intro i
  have h : (L1960Cq i).toQ ≤ (L1960Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1960Hwlo : ∀ i, ((L1960Cq i).toQ : ℝ) - ((L1960Lo i).toQ : ℝ) ≤ ((L1960Wq i).toQ : ℝ) := by
  intro i
  have h : (L1960Cq i).toQ - (L1960Lo i).toQ ≤ (L1960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1960Hwhi : ∀ i, ((L1960Hi i).toQ : ℝ) - ((L1960Cq i).toQ : ℝ) ≤ ((L1960Wq i).toQ : ℝ) := by
  intro i
  have h : (L1960Hi i).toQ - (L1960Cq i).toQ ≤ (L1960Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1960Ctx : NLCtx L1960Cert :=
  mkCtx L1960Cert L1960Hlo L1960Hhi L1960Hwlo L1960Hwhi

/-- **The packed terminal accepts `L1960`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1960Term : pCheckTerm L1960W L1960Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1960TermPos : ∀ x ∈ L1960Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1960Ctx) L1960W_le L1960W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1960Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1960Shape pshapes_len)
    L1960Shape hpos hfoldPS L1960Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1960Bank {x : Fin 6 → ℝ} (hx : x ∈ L1960Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1960TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1961 -/

def L1961Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1961Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1961Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1961Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1961Cert : NLICert6 := mkRad2Cert L1961Lo L1961Hi L1961Cq L1961Wq

def L1961W : Fin 6 → PInt := rad2W L1961Cert

theorem L1961W_le : ∀ i, (L1961Cert.wq i).toQ ≤ (L1961W i).toQ := rad2W_le _

theorem L1961W_nonneg : ∀ i, 0 ≤ (L1961Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1961Wq i).toQ := by fin_cases i <;> norm_num [L1961Wq, QR.toQ]
  exact h

theorem L1961Shape : L1961Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1961Hlo : ∀ i, ((L1961Lo i).toQ : ℝ) ≤ ((L1961Cq i).toQ : ℝ) := by
  intro i
  have h : (L1961Lo i).toQ ≤ (L1961Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1961Hhi : ∀ i, ((L1961Cq i).toQ : ℝ) ≤ ((L1961Hi i).toQ : ℝ) := by
  intro i
  have h : (L1961Cq i).toQ ≤ (L1961Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1961Hwlo : ∀ i, ((L1961Cq i).toQ : ℝ) - ((L1961Lo i).toQ : ℝ) ≤ ((L1961Wq i).toQ : ℝ) := by
  intro i
  have h : (L1961Cq i).toQ - (L1961Lo i).toQ ≤ (L1961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1961Hwhi : ∀ i, ((L1961Hi i).toQ : ℝ) - ((L1961Cq i).toQ : ℝ) ≤ ((L1961Wq i).toQ : ℝ) := by
  intro i
  have h : (L1961Hi i).toQ - (L1961Cq i).toQ ≤ (L1961Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1961Ctx : NLCtx L1961Cert :=
  mkCtx L1961Cert L1961Hlo L1961Hhi L1961Hwlo L1961Hwhi

/-- **The packed terminal accepts `L1961`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1961Term : pCheckTerm L1961W L1961Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1961TermPos : ∀ x ∈ L1961Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1961Ctx) L1961W_le L1961W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1961Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1961Shape pshapes_len)
    L1961Shape hpos hfoldPS L1961Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1961Bank {x : Fin 6 → ℝ} (hx : x ∈ L1961Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1961TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1962 -/

def L1962Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1962Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1962Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1962Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1962Cert : NLICert6 := mkRad2Cert L1962Lo L1962Hi L1962Cq L1962Wq

def L1962W : Fin 6 → PInt := rad2W L1962Cert

theorem L1962W_le : ∀ i, (L1962Cert.wq i).toQ ≤ (L1962W i).toQ := rad2W_le _

theorem L1962W_nonneg : ∀ i, 0 ≤ (L1962Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1962Wq i).toQ := by fin_cases i <;> norm_num [L1962Wq, QR.toQ]
  exact h

theorem L1962Shape : L1962Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1962Hlo : ∀ i, ((L1962Lo i).toQ : ℝ) ≤ ((L1962Cq i).toQ : ℝ) := by
  intro i
  have h : (L1962Lo i).toQ ≤ (L1962Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1962Hhi : ∀ i, ((L1962Cq i).toQ : ℝ) ≤ ((L1962Hi i).toQ : ℝ) := by
  intro i
  have h : (L1962Cq i).toQ ≤ (L1962Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1962Hwlo : ∀ i, ((L1962Cq i).toQ : ℝ) - ((L1962Lo i).toQ : ℝ) ≤ ((L1962Wq i).toQ : ℝ) := by
  intro i
  have h : (L1962Cq i).toQ - (L1962Lo i).toQ ≤ (L1962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1962Hwhi : ∀ i, ((L1962Hi i).toQ : ℝ) - ((L1962Cq i).toQ : ℝ) ≤ ((L1962Wq i).toQ : ℝ) := by
  intro i
  have h : (L1962Hi i).toQ - (L1962Cq i).toQ ≤ (L1962Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1962Ctx : NLCtx L1962Cert :=
  mkCtx L1962Cert L1962Hlo L1962Hhi L1962Hwlo L1962Hwhi

/-- **The packed terminal accepts `L1962`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1962Term : pCheckTerm L1962W L1962Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1962TermPos : ∀ x ∈ L1962Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1962Ctx) L1962W_le L1962W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1962Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1962Shape pshapes_len)
    L1962Shape hpos hfoldPS L1962Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1962Bank {x : Fin 6 → ℝ} (hx : x ∈ L1962Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1962TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1963 -/

def L1963Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1963Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1963Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1963Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1963Cert : NLICert6 := mkRad2Cert L1963Lo L1963Hi L1963Cq L1963Wq

def L1963W : Fin 6 → PInt := rad2W L1963Cert

theorem L1963W_le : ∀ i, (L1963Cert.wq i).toQ ≤ (L1963W i).toQ := rad2W_le _

theorem L1963W_nonneg : ∀ i, 0 ≤ (L1963Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1963Wq i).toQ := by fin_cases i <;> norm_num [L1963Wq, QR.toQ]
  exact h

theorem L1963Shape : L1963Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1963Hlo : ∀ i, ((L1963Lo i).toQ : ℝ) ≤ ((L1963Cq i).toQ : ℝ) := by
  intro i
  have h : (L1963Lo i).toQ ≤ (L1963Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1963Hhi : ∀ i, ((L1963Cq i).toQ : ℝ) ≤ ((L1963Hi i).toQ : ℝ) := by
  intro i
  have h : (L1963Cq i).toQ ≤ (L1963Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1963Hwlo : ∀ i, ((L1963Cq i).toQ : ℝ) - ((L1963Lo i).toQ : ℝ) ≤ ((L1963Wq i).toQ : ℝ) := by
  intro i
  have h : (L1963Cq i).toQ - (L1963Lo i).toQ ≤ (L1963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1963Hwhi : ∀ i, ((L1963Hi i).toQ : ℝ) - ((L1963Cq i).toQ : ℝ) ≤ ((L1963Wq i).toQ : ℝ) := by
  intro i
  have h : (L1963Hi i).toQ - (L1963Cq i).toQ ≤ (L1963Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1963Ctx : NLCtx L1963Cert :=
  mkCtx L1963Cert L1963Hlo L1963Hhi L1963Hwlo L1963Hwhi

/-- **The packed terminal accepts `L1963`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1963Term : pCheckTerm L1963W L1963Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1963TermPos : ∀ x ∈ L1963Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1963Ctx) L1963W_le L1963W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1963Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1963Shape pshapes_len)
    L1963Shape hpos hfoldPS L1963Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1963Bank {x : Fin 6 → ℝ} (hx : x ∈ L1963Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1963TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1964 -/

def L1964Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1964Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1964Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1964Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1964Cert : NLICert6 := mkRad2Cert L1964Lo L1964Hi L1964Cq L1964Wq

def L1964W : Fin 6 → PInt := rad2W L1964Cert

theorem L1964W_le : ∀ i, (L1964Cert.wq i).toQ ≤ (L1964W i).toQ := rad2W_le _

theorem L1964W_nonneg : ∀ i, 0 ≤ (L1964Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1964Wq i).toQ := by fin_cases i <;> norm_num [L1964Wq, QR.toQ]
  exact h

theorem L1964Shape : L1964Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1964Hlo : ∀ i, ((L1964Lo i).toQ : ℝ) ≤ ((L1964Cq i).toQ : ℝ) := by
  intro i
  have h : (L1964Lo i).toQ ≤ (L1964Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1964Hhi : ∀ i, ((L1964Cq i).toQ : ℝ) ≤ ((L1964Hi i).toQ : ℝ) := by
  intro i
  have h : (L1964Cq i).toQ ≤ (L1964Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1964Hwlo : ∀ i, ((L1964Cq i).toQ : ℝ) - ((L1964Lo i).toQ : ℝ) ≤ ((L1964Wq i).toQ : ℝ) := by
  intro i
  have h : (L1964Cq i).toQ - (L1964Lo i).toQ ≤ (L1964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1964Hwhi : ∀ i, ((L1964Hi i).toQ : ℝ) - ((L1964Cq i).toQ : ℝ) ≤ ((L1964Wq i).toQ : ℝ) := by
  intro i
  have h : (L1964Hi i).toQ - (L1964Cq i).toQ ≤ (L1964Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1964Ctx : NLCtx L1964Cert :=
  mkCtx L1964Cert L1964Hlo L1964Hhi L1964Hwlo L1964Hwhi

/-- **The packed terminal accepts `L1964`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1964Term : pCheckTerm L1964W L1964Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1964TermPos : ∀ x ∈ L1964Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1964Ctx) L1964W_le L1964W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1964Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1964Shape pshapes_len)
    L1964Shape hpos hfoldPS L1964Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1964Bank {x : Fin 6 → ℝ} (hx : x ∈ L1964Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1964TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1965 -/

def L1965Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1965Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1965Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1965Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1965Cert : NLICert6 := mkRad2Cert L1965Lo L1965Hi L1965Cq L1965Wq

def L1965W : Fin 6 → PInt := rad2W L1965Cert

theorem L1965W_le : ∀ i, (L1965Cert.wq i).toQ ≤ (L1965W i).toQ := rad2W_le _

theorem L1965W_nonneg : ∀ i, 0 ≤ (L1965Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1965Wq i).toQ := by fin_cases i <;> norm_num [L1965Wq, QR.toQ]
  exact h

theorem L1965Shape : L1965Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1965Hlo : ∀ i, ((L1965Lo i).toQ : ℝ) ≤ ((L1965Cq i).toQ : ℝ) := by
  intro i
  have h : (L1965Lo i).toQ ≤ (L1965Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1965Hhi : ∀ i, ((L1965Cq i).toQ : ℝ) ≤ ((L1965Hi i).toQ : ℝ) := by
  intro i
  have h : (L1965Cq i).toQ ≤ (L1965Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1965Hwlo : ∀ i, ((L1965Cq i).toQ : ℝ) - ((L1965Lo i).toQ : ℝ) ≤ ((L1965Wq i).toQ : ℝ) := by
  intro i
  have h : (L1965Cq i).toQ - (L1965Lo i).toQ ≤ (L1965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1965Hwhi : ∀ i, ((L1965Hi i).toQ : ℝ) - ((L1965Cq i).toQ : ℝ) ≤ ((L1965Wq i).toQ : ℝ) := by
  intro i
  have h : (L1965Hi i).toQ - (L1965Cq i).toQ ≤ (L1965Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1965Ctx : NLCtx L1965Cert :=
  mkCtx L1965Cert L1965Hlo L1965Hhi L1965Hwlo L1965Hwhi

/-- **The packed terminal accepts `L1965`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1965Term : pCheckTerm L1965W L1965Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1965TermPos : ∀ x ∈ L1965Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1965Ctx) L1965W_le L1965W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1965Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1965Shape pshapes_len)
    L1965Shape hpos hfoldPS L1965Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1965Bank {x : Fin 6 → ℝ} (hx : x ∈ L1965Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1965TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1966 -/

def L1966Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1966Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1966Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1966Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1966Cert : NLICert6 := mkRad2Cert L1966Lo L1966Hi L1966Cq L1966Wq

def L1966W : Fin 6 → PInt := rad2W L1966Cert

theorem L1966W_le : ∀ i, (L1966Cert.wq i).toQ ≤ (L1966W i).toQ := rad2W_le _

theorem L1966W_nonneg : ∀ i, 0 ≤ (L1966Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1966Wq i).toQ := by fin_cases i <;> norm_num [L1966Wq, QR.toQ]
  exact h

theorem L1966Shape : L1966Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1966Hlo : ∀ i, ((L1966Lo i).toQ : ℝ) ≤ ((L1966Cq i).toQ : ℝ) := by
  intro i
  have h : (L1966Lo i).toQ ≤ (L1966Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1966Hhi : ∀ i, ((L1966Cq i).toQ : ℝ) ≤ ((L1966Hi i).toQ : ℝ) := by
  intro i
  have h : (L1966Cq i).toQ ≤ (L1966Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1966Hwlo : ∀ i, ((L1966Cq i).toQ : ℝ) - ((L1966Lo i).toQ : ℝ) ≤ ((L1966Wq i).toQ : ℝ) := by
  intro i
  have h : (L1966Cq i).toQ - (L1966Lo i).toQ ≤ (L1966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1966Hwhi : ∀ i, ((L1966Hi i).toQ : ℝ) - ((L1966Cq i).toQ : ℝ) ≤ ((L1966Wq i).toQ : ℝ) := by
  intro i
  have h : (L1966Hi i).toQ - (L1966Cq i).toQ ≤ (L1966Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1966Ctx : NLCtx L1966Cert :=
  mkCtx L1966Cert L1966Hlo L1966Hhi L1966Hwlo L1966Hwhi

/-- **The packed terminal accepts `L1966`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1966Term : pCheckTerm L1966W L1966Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1966TermPos : ∀ x ∈ L1966Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1966Ctx) L1966W_le L1966W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1966Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1966Shape pshapes_len)
    L1966Shape hpos hfoldPS L1966Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1966Bank {x : Fin 6 → ℝ} (hx : x ∈ L1966Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1966TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1967 -/

def L1967Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1967Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1967Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1967Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1967Cert : NLICert6 := mkRad2Cert L1967Lo L1967Hi L1967Cq L1967Wq

def L1967W : Fin 6 → PInt := rad2W L1967Cert

theorem L1967W_le : ∀ i, (L1967Cert.wq i).toQ ≤ (L1967W i).toQ := rad2W_le _

theorem L1967W_nonneg : ∀ i, 0 ≤ (L1967Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1967Wq i).toQ := by fin_cases i <;> norm_num [L1967Wq, QR.toQ]
  exact h

theorem L1967Shape : L1967Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1967Hlo : ∀ i, ((L1967Lo i).toQ : ℝ) ≤ ((L1967Cq i).toQ : ℝ) := by
  intro i
  have h : (L1967Lo i).toQ ≤ (L1967Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1967Hhi : ∀ i, ((L1967Cq i).toQ : ℝ) ≤ ((L1967Hi i).toQ : ℝ) := by
  intro i
  have h : (L1967Cq i).toQ ≤ (L1967Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1967Hwlo : ∀ i, ((L1967Cq i).toQ : ℝ) - ((L1967Lo i).toQ : ℝ) ≤ ((L1967Wq i).toQ : ℝ) := by
  intro i
  have h : (L1967Cq i).toQ - (L1967Lo i).toQ ≤ (L1967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1967Hwhi : ∀ i, ((L1967Hi i).toQ : ℝ) - ((L1967Cq i).toQ : ℝ) ≤ ((L1967Wq i).toQ : ℝ) := by
  intro i
  have h : (L1967Hi i).toQ - (L1967Cq i).toQ ≤ (L1967Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1967Ctx : NLCtx L1967Cert :=
  mkCtx L1967Cert L1967Hlo L1967Hhi L1967Hwlo L1967Hwhi

/-- **The packed terminal accepts `L1967`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1967Term : pCheckTerm L1967W L1967Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1967TermPos : ∀ x ∈ L1967Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1967Ctx) L1967W_le L1967W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1967Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1967Shape pshapes_len)
    L1967Shape hpos hfoldPS L1967Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1967Bank {x : Fin 6 → ℝ} (hx : x ∈ L1967Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1967TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
