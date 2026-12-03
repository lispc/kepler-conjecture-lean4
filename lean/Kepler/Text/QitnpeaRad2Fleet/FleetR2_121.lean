/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_121 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1936 -/

def L1936Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1936Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1936Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1936Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1936Cert : NLICert6 := mkRad2Cert L1936Lo L1936Hi L1936Cq L1936Wq

def L1936W : Fin 6 → PInt := rad2W L1936Cert

theorem L1936W_le : ∀ i, (L1936Cert.wq i).toQ ≤ (L1936W i).toQ := rad2W_le _

theorem L1936W_nonneg : ∀ i, 0 ≤ (L1936Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1936Wq i).toQ := by fin_cases i <;> norm_num [L1936Wq, QR.toQ]
  exact h

theorem L1936Shape : L1936Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1936Hlo : ∀ i, ((L1936Lo i).toQ : ℝ) ≤ ((L1936Cq i).toQ : ℝ) := by
  intro i
  have h : (L1936Lo i).toQ ≤ (L1936Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1936Hhi : ∀ i, ((L1936Cq i).toQ : ℝ) ≤ ((L1936Hi i).toQ : ℝ) := by
  intro i
  have h : (L1936Cq i).toQ ≤ (L1936Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1936Hwlo : ∀ i, ((L1936Cq i).toQ : ℝ) - ((L1936Lo i).toQ : ℝ) ≤ ((L1936Wq i).toQ : ℝ) := by
  intro i
  have h : (L1936Cq i).toQ - (L1936Lo i).toQ ≤ (L1936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1936Hwhi : ∀ i, ((L1936Hi i).toQ : ℝ) - ((L1936Cq i).toQ : ℝ) ≤ ((L1936Wq i).toQ : ℝ) := by
  intro i
  have h : (L1936Hi i).toQ - (L1936Cq i).toQ ≤ (L1936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1936Ctx : NLCtx L1936Cert :=
  mkCtx L1936Cert L1936Hlo L1936Hhi L1936Hwlo L1936Hwhi

/-- **The packed terminal accepts `L1936`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1936Term : pCheckTerm L1936W L1936Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1936TermPos : ∀ x ∈ L1936Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1936Ctx) L1936W_le L1936W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1936Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1936Shape pshapes_len)
    L1936Shape hpos hfoldPS L1936Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1936Bank {x : Fin 6 → ℝ} (hx : x ∈ L1936Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1936TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1937 -/

def L1937Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1937Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1937Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1937Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1937Cert : NLICert6 := mkRad2Cert L1937Lo L1937Hi L1937Cq L1937Wq

def L1937W : Fin 6 → PInt := rad2W L1937Cert

theorem L1937W_le : ∀ i, (L1937Cert.wq i).toQ ≤ (L1937W i).toQ := rad2W_le _

theorem L1937W_nonneg : ∀ i, 0 ≤ (L1937Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1937Wq i).toQ := by fin_cases i <;> norm_num [L1937Wq, QR.toQ]
  exact h

theorem L1937Shape : L1937Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1937Hlo : ∀ i, ((L1937Lo i).toQ : ℝ) ≤ ((L1937Cq i).toQ : ℝ) := by
  intro i
  have h : (L1937Lo i).toQ ≤ (L1937Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1937Hhi : ∀ i, ((L1937Cq i).toQ : ℝ) ≤ ((L1937Hi i).toQ : ℝ) := by
  intro i
  have h : (L1937Cq i).toQ ≤ (L1937Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1937Hwlo : ∀ i, ((L1937Cq i).toQ : ℝ) - ((L1937Lo i).toQ : ℝ) ≤ ((L1937Wq i).toQ : ℝ) := by
  intro i
  have h : (L1937Cq i).toQ - (L1937Lo i).toQ ≤ (L1937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1937Hwhi : ∀ i, ((L1937Hi i).toQ : ℝ) - ((L1937Cq i).toQ : ℝ) ≤ ((L1937Wq i).toQ : ℝ) := by
  intro i
  have h : (L1937Hi i).toQ - (L1937Cq i).toQ ≤ (L1937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1937Ctx : NLCtx L1937Cert :=
  mkCtx L1937Cert L1937Hlo L1937Hhi L1937Hwlo L1937Hwhi

/-- **The packed terminal accepts `L1937`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1937Term : pCheckTerm L1937W L1937Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1937TermPos : ∀ x ∈ L1937Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1937Ctx) L1937W_le L1937W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1937Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1937Shape pshapes_len)
    L1937Shape hpos hfoldPS L1937Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1937Bank {x : Fin 6 → ℝ} (hx : x ∈ L1937Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1937TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1938 -/

def L1938Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1938Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1938Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1938Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1938Cert : NLICert6 := mkRad2Cert L1938Lo L1938Hi L1938Cq L1938Wq

def L1938W : Fin 6 → PInt := rad2W L1938Cert

theorem L1938W_le : ∀ i, (L1938Cert.wq i).toQ ≤ (L1938W i).toQ := rad2W_le _

theorem L1938W_nonneg : ∀ i, 0 ≤ (L1938Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1938Wq i).toQ := by fin_cases i <;> norm_num [L1938Wq, QR.toQ]
  exact h

theorem L1938Shape : L1938Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1938Hlo : ∀ i, ((L1938Lo i).toQ : ℝ) ≤ ((L1938Cq i).toQ : ℝ) := by
  intro i
  have h : (L1938Lo i).toQ ≤ (L1938Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1938Hhi : ∀ i, ((L1938Cq i).toQ : ℝ) ≤ ((L1938Hi i).toQ : ℝ) := by
  intro i
  have h : (L1938Cq i).toQ ≤ (L1938Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1938Hwlo : ∀ i, ((L1938Cq i).toQ : ℝ) - ((L1938Lo i).toQ : ℝ) ≤ ((L1938Wq i).toQ : ℝ) := by
  intro i
  have h : (L1938Cq i).toQ - (L1938Lo i).toQ ≤ (L1938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1938Hwhi : ∀ i, ((L1938Hi i).toQ : ℝ) - ((L1938Cq i).toQ : ℝ) ≤ ((L1938Wq i).toQ : ℝ) := by
  intro i
  have h : (L1938Hi i).toQ - (L1938Cq i).toQ ≤ (L1938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1938Ctx : NLCtx L1938Cert :=
  mkCtx L1938Cert L1938Hlo L1938Hhi L1938Hwlo L1938Hwhi

/-- **The packed terminal accepts `L1938`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1938Term : pCheckTerm L1938W L1938Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1938TermPos : ∀ x ∈ L1938Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1938Ctx) L1938W_le L1938W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1938Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1938Shape pshapes_len)
    L1938Shape hpos hfoldPS L1938Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1938Bank {x : Fin 6 → ℝ} (hx : x ∈ L1938Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1938TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1939 -/

def L1939Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1939Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1939Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1939Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1939Cert : NLICert6 := mkRad2Cert L1939Lo L1939Hi L1939Cq L1939Wq

def L1939W : Fin 6 → PInt := rad2W L1939Cert

theorem L1939W_le : ∀ i, (L1939Cert.wq i).toQ ≤ (L1939W i).toQ := rad2W_le _

theorem L1939W_nonneg : ∀ i, 0 ≤ (L1939Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1939Wq i).toQ := by fin_cases i <;> norm_num [L1939Wq, QR.toQ]
  exact h

theorem L1939Shape : L1939Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1939Hlo : ∀ i, ((L1939Lo i).toQ : ℝ) ≤ ((L1939Cq i).toQ : ℝ) := by
  intro i
  have h : (L1939Lo i).toQ ≤ (L1939Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1939Hhi : ∀ i, ((L1939Cq i).toQ : ℝ) ≤ ((L1939Hi i).toQ : ℝ) := by
  intro i
  have h : (L1939Cq i).toQ ≤ (L1939Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1939Hwlo : ∀ i, ((L1939Cq i).toQ : ℝ) - ((L1939Lo i).toQ : ℝ) ≤ ((L1939Wq i).toQ : ℝ) := by
  intro i
  have h : (L1939Cq i).toQ - (L1939Lo i).toQ ≤ (L1939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1939Hwhi : ∀ i, ((L1939Hi i).toQ : ℝ) - ((L1939Cq i).toQ : ℝ) ≤ ((L1939Wq i).toQ : ℝ) := by
  intro i
  have h : (L1939Hi i).toQ - (L1939Cq i).toQ ≤ (L1939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1939Ctx : NLCtx L1939Cert :=
  mkCtx L1939Cert L1939Hlo L1939Hhi L1939Hwlo L1939Hwhi

/-- **The packed terminal accepts `L1939`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1939Term : pCheckTerm L1939W L1939Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1939TermPos : ∀ x ∈ L1939Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1939Ctx) L1939W_le L1939W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1939Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1939Shape pshapes_len)
    L1939Shape hpos hfoldPS L1939Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1939Bank {x : Fin 6 → ℝ} (hx : x ∈ L1939Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1939TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1940 -/

def L1940Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1940Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1940Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1940Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1940Cert : NLICert6 := mkRad2Cert L1940Lo L1940Hi L1940Cq L1940Wq

def L1940W : Fin 6 → PInt := rad2W L1940Cert

theorem L1940W_le : ∀ i, (L1940Cert.wq i).toQ ≤ (L1940W i).toQ := rad2W_le _

theorem L1940W_nonneg : ∀ i, 0 ≤ (L1940Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1940Wq i).toQ := by fin_cases i <;> norm_num [L1940Wq, QR.toQ]
  exact h

theorem L1940Shape : L1940Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1940Hlo : ∀ i, ((L1940Lo i).toQ : ℝ) ≤ ((L1940Cq i).toQ : ℝ) := by
  intro i
  have h : (L1940Lo i).toQ ≤ (L1940Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1940Hhi : ∀ i, ((L1940Cq i).toQ : ℝ) ≤ ((L1940Hi i).toQ : ℝ) := by
  intro i
  have h : (L1940Cq i).toQ ≤ (L1940Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1940Hwlo : ∀ i, ((L1940Cq i).toQ : ℝ) - ((L1940Lo i).toQ : ℝ) ≤ ((L1940Wq i).toQ : ℝ) := by
  intro i
  have h : (L1940Cq i).toQ - (L1940Lo i).toQ ≤ (L1940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1940Hwhi : ∀ i, ((L1940Hi i).toQ : ℝ) - ((L1940Cq i).toQ : ℝ) ≤ ((L1940Wq i).toQ : ℝ) := by
  intro i
  have h : (L1940Hi i).toQ - (L1940Cq i).toQ ≤ (L1940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1940Ctx : NLCtx L1940Cert :=
  mkCtx L1940Cert L1940Hlo L1940Hhi L1940Hwlo L1940Hwhi

/-- **The packed terminal accepts `L1940`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1940Term : pCheckTerm L1940W L1940Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1940TermPos : ∀ x ∈ L1940Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1940Ctx) L1940W_le L1940W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1940Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1940Shape pshapes_len)
    L1940Shape hpos hfoldPS L1940Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1940Bank {x : Fin 6 → ℝ} (hx : x ∈ L1940Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1940TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1941 -/

def L1941Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1941Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1941Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1941Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1941Cert : NLICert6 := mkRad2Cert L1941Lo L1941Hi L1941Cq L1941Wq

def L1941W : Fin 6 → PInt := rad2W L1941Cert

theorem L1941W_le : ∀ i, (L1941Cert.wq i).toQ ≤ (L1941W i).toQ := rad2W_le _

theorem L1941W_nonneg : ∀ i, 0 ≤ (L1941Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1941Wq i).toQ := by fin_cases i <;> norm_num [L1941Wq, QR.toQ]
  exact h

theorem L1941Shape : L1941Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1941Hlo : ∀ i, ((L1941Lo i).toQ : ℝ) ≤ ((L1941Cq i).toQ : ℝ) := by
  intro i
  have h : (L1941Lo i).toQ ≤ (L1941Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1941Hhi : ∀ i, ((L1941Cq i).toQ : ℝ) ≤ ((L1941Hi i).toQ : ℝ) := by
  intro i
  have h : (L1941Cq i).toQ ≤ (L1941Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1941Hwlo : ∀ i, ((L1941Cq i).toQ : ℝ) - ((L1941Lo i).toQ : ℝ) ≤ ((L1941Wq i).toQ : ℝ) := by
  intro i
  have h : (L1941Cq i).toQ - (L1941Lo i).toQ ≤ (L1941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1941Hwhi : ∀ i, ((L1941Hi i).toQ : ℝ) - ((L1941Cq i).toQ : ℝ) ≤ ((L1941Wq i).toQ : ℝ) := by
  intro i
  have h : (L1941Hi i).toQ - (L1941Cq i).toQ ≤ (L1941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1941Ctx : NLCtx L1941Cert :=
  mkCtx L1941Cert L1941Hlo L1941Hhi L1941Hwlo L1941Hwhi

/-- **The packed terminal accepts `L1941`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1941Term : pCheckTerm L1941W L1941Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1941TermPos : ∀ x ∈ L1941Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1941Ctx) L1941W_le L1941W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1941Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1941Shape pshapes_len)
    L1941Shape hpos hfoldPS L1941Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1941Bank {x : Fin 6 → ℝ} (hx : x ∈ L1941Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1941TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1942 -/

def L1942Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1942Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1942Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1942Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1942Cert : NLICert6 := mkRad2Cert L1942Lo L1942Hi L1942Cq L1942Wq

def L1942W : Fin 6 → PInt := rad2W L1942Cert

theorem L1942W_le : ∀ i, (L1942Cert.wq i).toQ ≤ (L1942W i).toQ := rad2W_le _

theorem L1942W_nonneg : ∀ i, 0 ≤ (L1942Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1942Wq i).toQ := by fin_cases i <;> norm_num [L1942Wq, QR.toQ]
  exact h

theorem L1942Shape : L1942Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1942Hlo : ∀ i, ((L1942Lo i).toQ : ℝ) ≤ ((L1942Cq i).toQ : ℝ) := by
  intro i
  have h : (L1942Lo i).toQ ≤ (L1942Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1942Hhi : ∀ i, ((L1942Cq i).toQ : ℝ) ≤ ((L1942Hi i).toQ : ℝ) := by
  intro i
  have h : (L1942Cq i).toQ ≤ (L1942Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1942Hwlo : ∀ i, ((L1942Cq i).toQ : ℝ) - ((L1942Lo i).toQ : ℝ) ≤ ((L1942Wq i).toQ : ℝ) := by
  intro i
  have h : (L1942Cq i).toQ - (L1942Lo i).toQ ≤ (L1942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1942Hwhi : ∀ i, ((L1942Hi i).toQ : ℝ) - ((L1942Cq i).toQ : ℝ) ≤ ((L1942Wq i).toQ : ℝ) := by
  intro i
  have h : (L1942Hi i).toQ - (L1942Cq i).toQ ≤ (L1942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1942Ctx : NLCtx L1942Cert :=
  mkCtx L1942Cert L1942Hlo L1942Hhi L1942Hwlo L1942Hwhi

/-- **The packed terminal accepts `L1942`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1942Term : pCheckTerm L1942W L1942Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1942TermPos : ∀ x ∈ L1942Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1942Ctx) L1942W_le L1942W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1942Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1942Shape pshapes_len)
    L1942Shape hpos hfoldPS L1942Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1942Bank {x : Fin 6 → ℝ} (hx : x ∈ L1942Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1942TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1943 -/

def L1943Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1943Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1943Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1943Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1943Cert : NLICert6 := mkRad2Cert L1943Lo L1943Hi L1943Cq L1943Wq

def L1943W : Fin 6 → PInt := rad2W L1943Cert

theorem L1943W_le : ∀ i, (L1943Cert.wq i).toQ ≤ (L1943W i).toQ := rad2W_le _

theorem L1943W_nonneg : ∀ i, 0 ≤ (L1943Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1943Wq i).toQ := by fin_cases i <;> norm_num [L1943Wq, QR.toQ]
  exact h

theorem L1943Shape : L1943Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1943Hlo : ∀ i, ((L1943Lo i).toQ : ℝ) ≤ ((L1943Cq i).toQ : ℝ) := by
  intro i
  have h : (L1943Lo i).toQ ≤ (L1943Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1943Hhi : ∀ i, ((L1943Cq i).toQ : ℝ) ≤ ((L1943Hi i).toQ : ℝ) := by
  intro i
  have h : (L1943Cq i).toQ ≤ (L1943Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1943Hwlo : ∀ i, ((L1943Cq i).toQ : ℝ) - ((L1943Lo i).toQ : ℝ) ≤ ((L1943Wq i).toQ : ℝ) := by
  intro i
  have h : (L1943Cq i).toQ - (L1943Lo i).toQ ≤ (L1943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1943Hwhi : ∀ i, ((L1943Hi i).toQ : ℝ) - ((L1943Cq i).toQ : ℝ) ≤ ((L1943Wq i).toQ : ℝ) := by
  intro i
  have h : (L1943Hi i).toQ - (L1943Cq i).toQ ≤ (L1943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1943Ctx : NLCtx L1943Cert :=
  mkCtx L1943Cert L1943Hlo L1943Hhi L1943Hwlo L1943Hwhi

/-- **The packed terminal accepts `L1943`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1943Term : pCheckTerm L1943W L1943Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1943TermPos : ∀ x ∈ L1943Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1943Ctx) L1943W_le L1943W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1943Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1943Shape pshapes_len)
    L1943Shape hpos hfoldPS L1943Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1943Bank {x : Fin 6 → ℝ} (hx : x ∈ L1943Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1943TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1944 -/

def L1944Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1944Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1944Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1944Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1944Cert : NLICert6 := mkRad2Cert L1944Lo L1944Hi L1944Cq L1944Wq

def L1944W : Fin 6 → PInt := rad2W L1944Cert

theorem L1944W_le : ∀ i, (L1944Cert.wq i).toQ ≤ (L1944W i).toQ := rad2W_le _

theorem L1944W_nonneg : ∀ i, 0 ≤ (L1944Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1944Wq i).toQ := by fin_cases i <;> norm_num [L1944Wq, QR.toQ]
  exact h

theorem L1944Shape : L1944Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1944Hlo : ∀ i, ((L1944Lo i).toQ : ℝ) ≤ ((L1944Cq i).toQ : ℝ) := by
  intro i
  have h : (L1944Lo i).toQ ≤ (L1944Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1944Hhi : ∀ i, ((L1944Cq i).toQ : ℝ) ≤ ((L1944Hi i).toQ : ℝ) := by
  intro i
  have h : (L1944Cq i).toQ ≤ (L1944Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1944Hwlo : ∀ i, ((L1944Cq i).toQ : ℝ) - ((L1944Lo i).toQ : ℝ) ≤ ((L1944Wq i).toQ : ℝ) := by
  intro i
  have h : (L1944Cq i).toQ - (L1944Lo i).toQ ≤ (L1944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1944Hwhi : ∀ i, ((L1944Hi i).toQ : ℝ) - ((L1944Cq i).toQ : ℝ) ≤ ((L1944Wq i).toQ : ℝ) := by
  intro i
  have h : (L1944Hi i).toQ - (L1944Cq i).toQ ≤ (L1944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1944Ctx : NLCtx L1944Cert :=
  mkCtx L1944Cert L1944Hlo L1944Hhi L1944Hwlo L1944Hwhi

/-- **The packed terminal accepts `L1944`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1944Term : pCheckTerm L1944W L1944Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1944TermPos : ∀ x ∈ L1944Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1944Ctx) L1944W_le L1944W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1944Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1944Shape pshapes_len)
    L1944Shape hpos hfoldPS L1944Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1944Bank {x : Fin 6 → ℝ} (hx : x ∈ L1944Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1944TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1945 -/

def L1945Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1945Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1945Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1945Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1945Cert : NLICert6 := mkRad2Cert L1945Lo L1945Hi L1945Cq L1945Wq

def L1945W : Fin 6 → PInt := rad2W L1945Cert

theorem L1945W_le : ∀ i, (L1945Cert.wq i).toQ ≤ (L1945W i).toQ := rad2W_le _

theorem L1945W_nonneg : ∀ i, 0 ≤ (L1945Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1945Wq i).toQ := by fin_cases i <;> norm_num [L1945Wq, QR.toQ]
  exact h

theorem L1945Shape : L1945Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1945Hlo : ∀ i, ((L1945Lo i).toQ : ℝ) ≤ ((L1945Cq i).toQ : ℝ) := by
  intro i
  have h : (L1945Lo i).toQ ≤ (L1945Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1945Hhi : ∀ i, ((L1945Cq i).toQ : ℝ) ≤ ((L1945Hi i).toQ : ℝ) := by
  intro i
  have h : (L1945Cq i).toQ ≤ (L1945Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1945Hwlo : ∀ i, ((L1945Cq i).toQ : ℝ) - ((L1945Lo i).toQ : ℝ) ≤ ((L1945Wq i).toQ : ℝ) := by
  intro i
  have h : (L1945Cq i).toQ - (L1945Lo i).toQ ≤ (L1945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1945Hwhi : ∀ i, ((L1945Hi i).toQ : ℝ) - ((L1945Cq i).toQ : ℝ) ≤ ((L1945Wq i).toQ : ℝ) := by
  intro i
  have h : (L1945Hi i).toQ - (L1945Cq i).toQ ≤ (L1945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1945Ctx : NLCtx L1945Cert :=
  mkCtx L1945Cert L1945Hlo L1945Hhi L1945Hwlo L1945Hwhi

/-- **The packed terminal accepts `L1945`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1945Term : pCheckTerm L1945W L1945Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1945TermPos : ∀ x ∈ L1945Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1945Ctx) L1945W_le L1945W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1945Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1945Shape pshapes_len)
    L1945Shape hpos hfoldPS L1945Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1945Bank {x : Fin 6 → ℝ} (hx : x ∈ L1945Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1945TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1946 -/

def L1946Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1946Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1946Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1946Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1946Cert : NLICert6 := mkRad2Cert L1946Lo L1946Hi L1946Cq L1946Wq

def L1946W : Fin 6 → PInt := rad2W L1946Cert

theorem L1946W_le : ∀ i, (L1946Cert.wq i).toQ ≤ (L1946W i).toQ := rad2W_le _

theorem L1946W_nonneg : ∀ i, 0 ≤ (L1946Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1946Wq i).toQ := by fin_cases i <;> norm_num [L1946Wq, QR.toQ]
  exact h

theorem L1946Shape : L1946Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1946Hlo : ∀ i, ((L1946Lo i).toQ : ℝ) ≤ ((L1946Cq i).toQ : ℝ) := by
  intro i
  have h : (L1946Lo i).toQ ≤ (L1946Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1946Hhi : ∀ i, ((L1946Cq i).toQ : ℝ) ≤ ((L1946Hi i).toQ : ℝ) := by
  intro i
  have h : (L1946Cq i).toQ ≤ (L1946Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1946Hwlo : ∀ i, ((L1946Cq i).toQ : ℝ) - ((L1946Lo i).toQ : ℝ) ≤ ((L1946Wq i).toQ : ℝ) := by
  intro i
  have h : (L1946Cq i).toQ - (L1946Lo i).toQ ≤ (L1946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1946Hwhi : ∀ i, ((L1946Hi i).toQ : ℝ) - ((L1946Cq i).toQ : ℝ) ≤ ((L1946Wq i).toQ : ℝ) := by
  intro i
  have h : (L1946Hi i).toQ - (L1946Cq i).toQ ≤ (L1946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1946Ctx : NLCtx L1946Cert :=
  mkCtx L1946Cert L1946Hlo L1946Hhi L1946Hwlo L1946Hwhi

/-- **The packed terminal accepts `L1946`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1946Term : pCheckTerm L1946W L1946Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1946TermPos : ∀ x ∈ L1946Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1946Ctx) L1946W_le L1946W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1946Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1946Shape pshapes_len)
    L1946Shape hpos hfoldPS L1946Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1946Bank {x : Fin 6 → ℝ} (hx : x ∈ L1946Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1946TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1947 -/

def L1947Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1947Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1947Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1947Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1947Cert : NLICert6 := mkRad2Cert L1947Lo L1947Hi L1947Cq L1947Wq

def L1947W : Fin 6 → PInt := rad2W L1947Cert

theorem L1947W_le : ∀ i, (L1947Cert.wq i).toQ ≤ (L1947W i).toQ := rad2W_le _

theorem L1947W_nonneg : ∀ i, 0 ≤ (L1947Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1947Wq i).toQ := by fin_cases i <;> norm_num [L1947Wq, QR.toQ]
  exact h

theorem L1947Shape : L1947Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1947Hlo : ∀ i, ((L1947Lo i).toQ : ℝ) ≤ ((L1947Cq i).toQ : ℝ) := by
  intro i
  have h : (L1947Lo i).toQ ≤ (L1947Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1947Hhi : ∀ i, ((L1947Cq i).toQ : ℝ) ≤ ((L1947Hi i).toQ : ℝ) := by
  intro i
  have h : (L1947Cq i).toQ ≤ (L1947Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1947Hwlo : ∀ i, ((L1947Cq i).toQ : ℝ) - ((L1947Lo i).toQ : ℝ) ≤ ((L1947Wq i).toQ : ℝ) := by
  intro i
  have h : (L1947Cq i).toQ - (L1947Lo i).toQ ≤ (L1947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1947Hwhi : ∀ i, ((L1947Hi i).toQ : ℝ) - ((L1947Cq i).toQ : ℝ) ≤ ((L1947Wq i).toQ : ℝ) := by
  intro i
  have h : (L1947Hi i).toQ - (L1947Cq i).toQ ≤ (L1947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1947Ctx : NLCtx L1947Cert :=
  mkCtx L1947Cert L1947Hlo L1947Hhi L1947Hwlo L1947Hwhi

/-- **The packed terminal accepts `L1947`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1947Term : pCheckTerm L1947W L1947Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1947TermPos : ∀ x ∈ L1947Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1947Ctx) L1947W_le L1947W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1947Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1947Shape pshapes_len)
    L1947Shape hpos hfoldPS L1947Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1947Bank {x : Fin 6 → ℝ} (hx : x ∈ L1947Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1947TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1948 -/

def L1948Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1948Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1948Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1948Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1948Cert : NLICert6 := mkRad2Cert L1948Lo L1948Hi L1948Cq L1948Wq

def L1948W : Fin 6 → PInt := rad2W L1948Cert

theorem L1948W_le : ∀ i, (L1948Cert.wq i).toQ ≤ (L1948W i).toQ := rad2W_le _

theorem L1948W_nonneg : ∀ i, 0 ≤ (L1948Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1948Wq i).toQ := by fin_cases i <;> norm_num [L1948Wq, QR.toQ]
  exact h

theorem L1948Shape : L1948Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1948Hlo : ∀ i, ((L1948Lo i).toQ : ℝ) ≤ ((L1948Cq i).toQ : ℝ) := by
  intro i
  have h : (L1948Lo i).toQ ≤ (L1948Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1948Hhi : ∀ i, ((L1948Cq i).toQ : ℝ) ≤ ((L1948Hi i).toQ : ℝ) := by
  intro i
  have h : (L1948Cq i).toQ ≤ (L1948Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1948Hwlo : ∀ i, ((L1948Cq i).toQ : ℝ) - ((L1948Lo i).toQ : ℝ) ≤ ((L1948Wq i).toQ : ℝ) := by
  intro i
  have h : (L1948Cq i).toQ - (L1948Lo i).toQ ≤ (L1948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1948Hwhi : ∀ i, ((L1948Hi i).toQ : ℝ) - ((L1948Cq i).toQ : ℝ) ≤ ((L1948Wq i).toQ : ℝ) := by
  intro i
  have h : (L1948Hi i).toQ - (L1948Cq i).toQ ≤ (L1948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1948Ctx : NLCtx L1948Cert :=
  mkCtx L1948Cert L1948Hlo L1948Hhi L1948Hwlo L1948Hwhi

/-- **The packed terminal accepts `L1948`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1948Term : pCheckTerm L1948W L1948Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1948TermPos : ∀ x ∈ L1948Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1948Ctx) L1948W_le L1948W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1948Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1948Shape pshapes_len)
    L1948Shape hpos hfoldPS L1948Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1948Bank {x : Fin 6 → ℝ} (hx : x ∈ L1948Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1948TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1949 -/

def L1949Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1949Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1949Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1949Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1949Cert : NLICert6 := mkRad2Cert L1949Lo L1949Hi L1949Cq L1949Wq

def L1949W : Fin 6 → PInt := rad2W L1949Cert

theorem L1949W_le : ∀ i, (L1949Cert.wq i).toQ ≤ (L1949W i).toQ := rad2W_le _

theorem L1949W_nonneg : ∀ i, 0 ≤ (L1949Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1949Wq i).toQ := by fin_cases i <;> norm_num [L1949Wq, QR.toQ]
  exact h

theorem L1949Shape : L1949Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1949Hlo : ∀ i, ((L1949Lo i).toQ : ℝ) ≤ ((L1949Cq i).toQ : ℝ) := by
  intro i
  have h : (L1949Lo i).toQ ≤ (L1949Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1949Hhi : ∀ i, ((L1949Cq i).toQ : ℝ) ≤ ((L1949Hi i).toQ : ℝ) := by
  intro i
  have h : (L1949Cq i).toQ ≤ (L1949Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1949Hwlo : ∀ i, ((L1949Cq i).toQ : ℝ) - ((L1949Lo i).toQ : ℝ) ≤ ((L1949Wq i).toQ : ℝ) := by
  intro i
  have h : (L1949Cq i).toQ - (L1949Lo i).toQ ≤ (L1949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1949Hwhi : ∀ i, ((L1949Hi i).toQ : ℝ) - ((L1949Cq i).toQ : ℝ) ≤ ((L1949Wq i).toQ : ℝ) := by
  intro i
  have h : (L1949Hi i).toQ - (L1949Cq i).toQ ≤ (L1949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1949Ctx : NLCtx L1949Cert :=
  mkCtx L1949Cert L1949Hlo L1949Hhi L1949Hwlo L1949Hwhi

/-- **The packed terminal accepts `L1949`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1949Term : pCheckTerm L1949W L1949Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1949TermPos : ∀ x ∈ L1949Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1949Ctx) L1949W_le L1949W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1949Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1949Shape pshapes_len)
    L1949Shape hpos hfoldPS L1949Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1949Bank {x : Fin 6 → ℝ} (hx : x ∈ L1949Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1949TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1950 -/

def L1950Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1950Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1950Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1950Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1950Cert : NLICert6 := mkRad2Cert L1950Lo L1950Hi L1950Cq L1950Wq

def L1950W : Fin 6 → PInt := rad2W L1950Cert

theorem L1950W_le : ∀ i, (L1950Cert.wq i).toQ ≤ (L1950W i).toQ := rad2W_le _

theorem L1950W_nonneg : ∀ i, 0 ≤ (L1950Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1950Wq i).toQ := by fin_cases i <;> norm_num [L1950Wq, QR.toQ]
  exact h

theorem L1950Shape : L1950Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1950Hlo : ∀ i, ((L1950Lo i).toQ : ℝ) ≤ ((L1950Cq i).toQ : ℝ) := by
  intro i
  have h : (L1950Lo i).toQ ≤ (L1950Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1950Hhi : ∀ i, ((L1950Cq i).toQ : ℝ) ≤ ((L1950Hi i).toQ : ℝ) := by
  intro i
  have h : (L1950Cq i).toQ ≤ (L1950Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1950Hwlo : ∀ i, ((L1950Cq i).toQ : ℝ) - ((L1950Lo i).toQ : ℝ) ≤ ((L1950Wq i).toQ : ℝ) := by
  intro i
  have h : (L1950Cq i).toQ - (L1950Lo i).toQ ≤ (L1950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1950Hwhi : ∀ i, ((L1950Hi i).toQ : ℝ) - ((L1950Cq i).toQ : ℝ) ≤ ((L1950Wq i).toQ : ℝ) := by
  intro i
  have h : (L1950Hi i).toQ - (L1950Cq i).toQ ≤ (L1950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1950Ctx : NLCtx L1950Cert :=
  mkCtx L1950Cert L1950Hlo L1950Hhi L1950Hwlo L1950Hwhi

/-- **The packed terminal accepts `L1950`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1950Term : pCheckTerm L1950W L1950Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1950TermPos : ∀ x ∈ L1950Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1950Ctx) L1950W_le L1950W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1950Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1950Shape pshapes_len)
    L1950Shape hpos hfoldPS L1950Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1950Bank {x : Fin 6 → ℝ} (hx : x ∈ L1950Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1950TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1951 -/

def L1951Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1951Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1951Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1951Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1951Cert : NLICert6 := mkRad2Cert L1951Lo L1951Hi L1951Cq L1951Wq

def L1951W : Fin 6 → PInt := rad2W L1951Cert

theorem L1951W_le : ∀ i, (L1951Cert.wq i).toQ ≤ (L1951W i).toQ := rad2W_le _

theorem L1951W_nonneg : ∀ i, 0 ≤ (L1951Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1951Wq i).toQ := by fin_cases i <;> norm_num [L1951Wq, QR.toQ]
  exact h

theorem L1951Shape : L1951Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1951Hlo : ∀ i, ((L1951Lo i).toQ : ℝ) ≤ ((L1951Cq i).toQ : ℝ) := by
  intro i
  have h : (L1951Lo i).toQ ≤ (L1951Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1951Hhi : ∀ i, ((L1951Cq i).toQ : ℝ) ≤ ((L1951Hi i).toQ : ℝ) := by
  intro i
  have h : (L1951Cq i).toQ ≤ (L1951Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1951Hwlo : ∀ i, ((L1951Cq i).toQ : ℝ) - ((L1951Lo i).toQ : ℝ) ≤ ((L1951Wq i).toQ : ℝ) := by
  intro i
  have h : (L1951Cq i).toQ - (L1951Lo i).toQ ≤ (L1951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1951Hwhi : ∀ i, ((L1951Hi i).toQ : ℝ) - ((L1951Cq i).toQ : ℝ) ≤ ((L1951Wq i).toQ : ℝ) := by
  intro i
  have h : (L1951Hi i).toQ - (L1951Cq i).toQ ≤ (L1951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1951Ctx : NLCtx L1951Cert :=
  mkCtx L1951Cert L1951Hlo L1951Hhi L1951Hwlo L1951Hwhi

/-- **The packed terminal accepts `L1951`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1951Term : pCheckTerm L1951W L1951Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1951TermPos : ∀ x ∈ L1951Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1951Ctx) L1951W_le L1951W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1951Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1951Shape pshapes_len)
    L1951Shape hpos hfoldPS L1951Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1951Bank {x : Fin 6 → ℝ} (hx : x ∈ L1951Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1951TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
