/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_136 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2176 -/

def L2176Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2176Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2176Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2176Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2176Cert : NLICert6 := mkRad2Cert L2176Lo L2176Hi L2176Cq L2176Wq

def L2176W : Fin 6 → PInt := rad2W L2176Cert

theorem L2176W_le : ∀ i, (L2176Cert.wq i).toQ ≤ (L2176W i).toQ := rad2W_le _

theorem L2176W_nonneg : ∀ i, 0 ≤ (L2176Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2176Wq i).toQ := by fin_cases i <;> norm_num [L2176Wq, QR.toQ]
  exact h

theorem L2176Shape : L2176Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2176Hlo : ∀ i, ((L2176Lo i).toQ : ℝ) ≤ ((L2176Cq i).toQ : ℝ) := by
  intro i
  have h : (L2176Lo i).toQ ≤ (L2176Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2176Hhi : ∀ i, ((L2176Cq i).toQ : ℝ) ≤ ((L2176Hi i).toQ : ℝ) := by
  intro i
  have h : (L2176Cq i).toQ ≤ (L2176Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2176Hwlo : ∀ i, ((L2176Cq i).toQ : ℝ) - ((L2176Lo i).toQ : ℝ) ≤ ((L2176Wq i).toQ : ℝ) := by
  intro i
  have h : (L2176Cq i).toQ - (L2176Lo i).toQ ≤ (L2176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2176Hwhi : ∀ i, ((L2176Hi i).toQ : ℝ) - ((L2176Cq i).toQ : ℝ) ≤ ((L2176Wq i).toQ : ℝ) := by
  intro i
  have h : (L2176Hi i).toQ - (L2176Cq i).toQ ≤ (L2176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2176Ctx : NLCtx L2176Cert :=
  mkCtx L2176Cert L2176Hlo L2176Hhi L2176Hwlo L2176Hwhi

/-- **The packed terminal accepts `L2176`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2176Term : pCheckTerm L2176W L2176Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2176TermPos : ∀ x ∈ L2176Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2176Ctx) L2176W_le L2176W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2176Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2176Shape pshapes_len)
    L2176Shape hpos hfoldPS L2176Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2176Bank {x : Fin 6 → ℝ} (hx : x ∈ L2176Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2176TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2177 -/

def L2177Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2177Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2177Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2177Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2177Cert : NLICert6 := mkRad2Cert L2177Lo L2177Hi L2177Cq L2177Wq

def L2177W : Fin 6 → PInt := rad2W L2177Cert

theorem L2177W_le : ∀ i, (L2177Cert.wq i).toQ ≤ (L2177W i).toQ := rad2W_le _

theorem L2177W_nonneg : ∀ i, 0 ≤ (L2177Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2177Wq i).toQ := by fin_cases i <;> norm_num [L2177Wq, QR.toQ]
  exact h

theorem L2177Shape : L2177Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2177Hlo : ∀ i, ((L2177Lo i).toQ : ℝ) ≤ ((L2177Cq i).toQ : ℝ) := by
  intro i
  have h : (L2177Lo i).toQ ≤ (L2177Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2177Hhi : ∀ i, ((L2177Cq i).toQ : ℝ) ≤ ((L2177Hi i).toQ : ℝ) := by
  intro i
  have h : (L2177Cq i).toQ ≤ (L2177Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2177Hwlo : ∀ i, ((L2177Cq i).toQ : ℝ) - ((L2177Lo i).toQ : ℝ) ≤ ((L2177Wq i).toQ : ℝ) := by
  intro i
  have h : (L2177Cq i).toQ - (L2177Lo i).toQ ≤ (L2177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2177Hwhi : ∀ i, ((L2177Hi i).toQ : ℝ) - ((L2177Cq i).toQ : ℝ) ≤ ((L2177Wq i).toQ : ℝ) := by
  intro i
  have h : (L2177Hi i).toQ - (L2177Cq i).toQ ≤ (L2177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2177Ctx : NLCtx L2177Cert :=
  mkCtx L2177Cert L2177Hlo L2177Hhi L2177Hwlo L2177Hwhi

/-- **The packed terminal accepts `L2177`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2177Term : pCheckTerm L2177W L2177Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2177TermPos : ∀ x ∈ L2177Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2177Ctx) L2177W_le L2177W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2177Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2177Shape pshapes_len)
    L2177Shape hpos hfoldPS L2177Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2177Bank {x : Fin 6 → ℝ} (hx : x ∈ L2177Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2177TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2178 -/

def L2178Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2178Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2178Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2178Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2178Cert : NLICert6 := mkRad2Cert L2178Lo L2178Hi L2178Cq L2178Wq

def L2178W : Fin 6 → PInt := rad2W L2178Cert

theorem L2178W_le : ∀ i, (L2178Cert.wq i).toQ ≤ (L2178W i).toQ := rad2W_le _

theorem L2178W_nonneg : ∀ i, 0 ≤ (L2178Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2178Wq i).toQ := by fin_cases i <;> norm_num [L2178Wq, QR.toQ]
  exact h

theorem L2178Shape : L2178Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2178Hlo : ∀ i, ((L2178Lo i).toQ : ℝ) ≤ ((L2178Cq i).toQ : ℝ) := by
  intro i
  have h : (L2178Lo i).toQ ≤ (L2178Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2178Hhi : ∀ i, ((L2178Cq i).toQ : ℝ) ≤ ((L2178Hi i).toQ : ℝ) := by
  intro i
  have h : (L2178Cq i).toQ ≤ (L2178Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2178Hwlo : ∀ i, ((L2178Cq i).toQ : ℝ) - ((L2178Lo i).toQ : ℝ) ≤ ((L2178Wq i).toQ : ℝ) := by
  intro i
  have h : (L2178Cq i).toQ - (L2178Lo i).toQ ≤ (L2178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2178Hwhi : ∀ i, ((L2178Hi i).toQ : ℝ) - ((L2178Cq i).toQ : ℝ) ≤ ((L2178Wq i).toQ : ℝ) := by
  intro i
  have h : (L2178Hi i).toQ - (L2178Cq i).toQ ≤ (L2178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2178Ctx : NLCtx L2178Cert :=
  mkCtx L2178Cert L2178Hlo L2178Hhi L2178Hwlo L2178Hwhi

/-- **The packed terminal accepts `L2178`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2178Term : pCheckTerm L2178W L2178Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2178TermPos : ∀ x ∈ L2178Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2178Ctx) L2178W_le L2178W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2178Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2178Shape pshapes_len)
    L2178Shape hpos hfoldPS L2178Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2178Bank {x : Fin 6 → ℝ} (hx : x ∈ L2178Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2178TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2179 -/

def L2179Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2179Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2179Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2179Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2179Cert : NLICert6 := mkRad2Cert L2179Lo L2179Hi L2179Cq L2179Wq

def L2179W : Fin 6 → PInt := rad2W L2179Cert

theorem L2179W_le : ∀ i, (L2179Cert.wq i).toQ ≤ (L2179W i).toQ := rad2W_le _

theorem L2179W_nonneg : ∀ i, 0 ≤ (L2179Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2179Wq i).toQ := by fin_cases i <;> norm_num [L2179Wq, QR.toQ]
  exact h

theorem L2179Shape : L2179Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2179Hlo : ∀ i, ((L2179Lo i).toQ : ℝ) ≤ ((L2179Cq i).toQ : ℝ) := by
  intro i
  have h : (L2179Lo i).toQ ≤ (L2179Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2179Hhi : ∀ i, ((L2179Cq i).toQ : ℝ) ≤ ((L2179Hi i).toQ : ℝ) := by
  intro i
  have h : (L2179Cq i).toQ ≤ (L2179Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2179Hwlo : ∀ i, ((L2179Cq i).toQ : ℝ) - ((L2179Lo i).toQ : ℝ) ≤ ((L2179Wq i).toQ : ℝ) := by
  intro i
  have h : (L2179Cq i).toQ - (L2179Lo i).toQ ≤ (L2179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2179Hwhi : ∀ i, ((L2179Hi i).toQ : ℝ) - ((L2179Cq i).toQ : ℝ) ≤ ((L2179Wq i).toQ : ℝ) := by
  intro i
  have h : (L2179Hi i).toQ - (L2179Cq i).toQ ≤ (L2179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2179Ctx : NLCtx L2179Cert :=
  mkCtx L2179Cert L2179Hlo L2179Hhi L2179Hwlo L2179Hwhi

/-- **The packed terminal accepts `L2179`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2179Term : pCheckTerm L2179W L2179Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2179TermPos : ∀ x ∈ L2179Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2179Ctx) L2179W_le L2179W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2179Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2179Shape pshapes_len)
    L2179Shape hpos hfoldPS L2179Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2179Bank {x : Fin 6 → ℝ} (hx : x ∈ L2179Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2179TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2180 -/

def L2180Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2180Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2180Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2180Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2180Cert : NLICert6 := mkRad2Cert L2180Lo L2180Hi L2180Cq L2180Wq

def L2180W : Fin 6 → PInt := rad2W L2180Cert

theorem L2180W_le : ∀ i, (L2180Cert.wq i).toQ ≤ (L2180W i).toQ := rad2W_le _

theorem L2180W_nonneg : ∀ i, 0 ≤ (L2180Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2180Wq i).toQ := by fin_cases i <;> norm_num [L2180Wq, QR.toQ]
  exact h

theorem L2180Shape : L2180Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2180Hlo : ∀ i, ((L2180Lo i).toQ : ℝ) ≤ ((L2180Cq i).toQ : ℝ) := by
  intro i
  have h : (L2180Lo i).toQ ≤ (L2180Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2180Hhi : ∀ i, ((L2180Cq i).toQ : ℝ) ≤ ((L2180Hi i).toQ : ℝ) := by
  intro i
  have h : (L2180Cq i).toQ ≤ (L2180Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2180Hwlo : ∀ i, ((L2180Cq i).toQ : ℝ) - ((L2180Lo i).toQ : ℝ) ≤ ((L2180Wq i).toQ : ℝ) := by
  intro i
  have h : (L2180Cq i).toQ - (L2180Lo i).toQ ≤ (L2180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2180Hwhi : ∀ i, ((L2180Hi i).toQ : ℝ) - ((L2180Cq i).toQ : ℝ) ≤ ((L2180Wq i).toQ : ℝ) := by
  intro i
  have h : (L2180Hi i).toQ - (L2180Cq i).toQ ≤ (L2180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2180Ctx : NLCtx L2180Cert :=
  mkCtx L2180Cert L2180Hlo L2180Hhi L2180Hwlo L2180Hwhi

/-- **The packed terminal accepts `L2180`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2180Term : pCheckTerm L2180W L2180Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2180TermPos : ∀ x ∈ L2180Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2180Ctx) L2180W_le L2180W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2180Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2180Shape pshapes_len)
    L2180Shape hpos hfoldPS L2180Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2180Bank {x : Fin 6 → ℝ} (hx : x ∈ L2180Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2180TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2181 -/

def L2181Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2181Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2181Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2181Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2181Cert : NLICert6 := mkRad2Cert L2181Lo L2181Hi L2181Cq L2181Wq

def L2181W : Fin 6 → PInt := rad2W L2181Cert

theorem L2181W_le : ∀ i, (L2181Cert.wq i).toQ ≤ (L2181W i).toQ := rad2W_le _

theorem L2181W_nonneg : ∀ i, 0 ≤ (L2181Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2181Wq i).toQ := by fin_cases i <;> norm_num [L2181Wq, QR.toQ]
  exact h

theorem L2181Shape : L2181Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2181Hlo : ∀ i, ((L2181Lo i).toQ : ℝ) ≤ ((L2181Cq i).toQ : ℝ) := by
  intro i
  have h : (L2181Lo i).toQ ≤ (L2181Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2181Hhi : ∀ i, ((L2181Cq i).toQ : ℝ) ≤ ((L2181Hi i).toQ : ℝ) := by
  intro i
  have h : (L2181Cq i).toQ ≤ (L2181Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2181Hwlo : ∀ i, ((L2181Cq i).toQ : ℝ) - ((L2181Lo i).toQ : ℝ) ≤ ((L2181Wq i).toQ : ℝ) := by
  intro i
  have h : (L2181Cq i).toQ - (L2181Lo i).toQ ≤ (L2181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2181Hwhi : ∀ i, ((L2181Hi i).toQ : ℝ) - ((L2181Cq i).toQ : ℝ) ≤ ((L2181Wq i).toQ : ℝ) := by
  intro i
  have h : (L2181Hi i).toQ - (L2181Cq i).toQ ≤ (L2181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2181Ctx : NLCtx L2181Cert :=
  mkCtx L2181Cert L2181Hlo L2181Hhi L2181Hwlo L2181Hwhi

/-- **The packed terminal accepts `L2181`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2181Term : pCheckTerm L2181W L2181Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2181TermPos : ∀ x ∈ L2181Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2181Ctx) L2181W_le L2181W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2181Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2181Shape pshapes_len)
    L2181Shape hpos hfoldPS L2181Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2181Bank {x : Fin 6 → ℝ} (hx : x ∈ L2181Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2181TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2182 -/

def L2182Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2182Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2182Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2182Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2182Cert : NLICert6 := mkRad2Cert L2182Lo L2182Hi L2182Cq L2182Wq

def L2182W : Fin 6 → PInt := rad2W L2182Cert

theorem L2182W_le : ∀ i, (L2182Cert.wq i).toQ ≤ (L2182W i).toQ := rad2W_le _

theorem L2182W_nonneg : ∀ i, 0 ≤ (L2182Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2182Wq i).toQ := by fin_cases i <;> norm_num [L2182Wq, QR.toQ]
  exact h

theorem L2182Shape : L2182Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2182Hlo : ∀ i, ((L2182Lo i).toQ : ℝ) ≤ ((L2182Cq i).toQ : ℝ) := by
  intro i
  have h : (L2182Lo i).toQ ≤ (L2182Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2182Hhi : ∀ i, ((L2182Cq i).toQ : ℝ) ≤ ((L2182Hi i).toQ : ℝ) := by
  intro i
  have h : (L2182Cq i).toQ ≤ (L2182Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2182Hwlo : ∀ i, ((L2182Cq i).toQ : ℝ) - ((L2182Lo i).toQ : ℝ) ≤ ((L2182Wq i).toQ : ℝ) := by
  intro i
  have h : (L2182Cq i).toQ - (L2182Lo i).toQ ≤ (L2182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2182Hwhi : ∀ i, ((L2182Hi i).toQ : ℝ) - ((L2182Cq i).toQ : ℝ) ≤ ((L2182Wq i).toQ : ℝ) := by
  intro i
  have h : (L2182Hi i).toQ - (L2182Cq i).toQ ≤ (L2182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2182Ctx : NLCtx L2182Cert :=
  mkCtx L2182Cert L2182Hlo L2182Hhi L2182Hwlo L2182Hwhi

/-- **The packed terminal accepts `L2182`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2182Term : pCheckTerm L2182W L2182Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2182TermPos : ∀ x ∈ L2182Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2182Ctx) L2182W_le L2182W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2182Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2182Shape pshapes_len)
    L2182Shape hpos hfoldPS L2182Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2182Bank {x : Fin 6 → ℝ} (hx : x ∈ L2182Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2182TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2183 -/

def L2183Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2183Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2183Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2183Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2183Cert : NLICert6 := mkRad2Cert L2183Lo L2183Hi L2183Cq L2183Wq

def L2183W : Fin 6 → PInt := rad2W L2183Cert

theorem L2183W_le : ∀ i, (L2183Cert.wq i).toQ ≤ (L2183W i).toQ := rad2W_le _

theorem L2183W_nonneg : ∀ i, 0 ≤ (L2183Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2183Wq i).toQ := by fin_cases i <;> norm_num [L2183Wq, QR.toQ]
  exact h

theorem L2183Shape : L2183Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2183Hlo : ∀ i, ((L2183Lo i).toQ : ℝ) ≤ ((L2183Cq i).toQ : ℝ) := by
  intro i
  have h : (L2183Lo i).toQ ≤ (L2183Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2183Hhi : ∀ i, ((L2183Cq i).toQ : ℝ) ≤ ((L2183Hi i).toQ : ℝ) := by
  intro i
  have h : (L2183Cq i).toQ ≤ (L2183Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2183Hwlo : ∀ i, ((L2183Cq i).toQ : ℝ) - ((L2183Lo i).toQ : ℝ) ≤ ((L2183Wq i).toQ : ℝ) := by
  intro i
  have h : (L2183Cq i).toQ - (L2183Lo i).toQ ≤ (L2183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2183Hwhi : ∀ i, ((L2183Hi i).toQ : ℝ) - ((L2183Cq i).toQ : ℝ) ≤ ((L2183Wq i).toQ : ℝ) := by
  intro i
  have h : (L2183Hi i).toQ - (L2183Cq i).toQ ≤ (L2183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2183Ctx : NLCtx L2183Cert :=
  mkCtx L2183Cert L2183Hlo L2183Hhi L2183Hwlo L2183Hwhi

/-- **The packed terminal accepts `L2183`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2183Term : pCheckTerm L2183W L2183Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2183TermPos : ∀ x ∈ L2183Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2183Ctx) L2183W_le L2183W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2183Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2183Shape pshapes_len)
    L2183Shape hpos hfoldPS L2183Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2183Bank {x : Fin 6 → ℝ} (hx : x ∈ L2183Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2183TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2184 -/

def L2184Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2184Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2184Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2184Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2184Cert : NLICert6 := mkRad2Cert L2184Lo L2184Hi L2184Cq L2184Wq

def L2184W : Fin 6 → PInt := rad2W L2184Cert

theorem L2184W_le : ∀ i, (L2184Cert.wq i).toQ ≤ (L2184W i).toQ := rad2W_le _

theorem L2184W_nonneg : ∀ i, 0 ≤ (L2184Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2184Wq i).toQ := by fin_cases i <;> norm_num [L2184Wq, QR.toQ]
  exact h

theorem L2184Shape : L2184Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2184Hlo : ∀ i, ((L2184Lo i).toQ : ℝ) ≤ ((L2184Cq i).toQ : ℝ) := by
  intro i
  have h : (L2184Lo i).toQ ≤ (L2184Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2184Hhi : ∀ i, ((L2184Cq i).toQ : ℝ) ≤ ((L2184Hi i).toQ : ℝ) := by
  intro i
  have h : (L2184Cq i).toQ ≤ (L2184Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2184Hwlo : ∀ i, ((L2184Cq i).toQ : ℝ) - ((L2184Lo i).toQ : ℝ) ≤ ((L2184Wq i).toQ : ℝ) := by
  intro i
  have h : (L2184Cq i).toQ - (L2184Lo i).toQ ≤ (L2184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2184Hwhi : ∀ i, ((L2184Hi i).toQ : ℝ) - ((L2184Cq i).toQ : ℝ) ≤ ((L2184Wq i).toQ : ℝ) := by
  intro i
  have h : (L2184Hi i).toQ - (L2184Cq i).toQ ≤ (L2184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2184Ctx : NLCtx L2184Cert :=
  mkCtx L2184Cert L2184Hlo L2184Hhi L2184Hwlo L2184Hwhi

/-- **The packed terminal accepts `L2184`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2184Term : pCheckTerm L2184W L2184Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2184TermPos : ∀ x ∈ L2184Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2184Ctx) L2184W_le L2184W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2184Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2184Shape pshapes_len)
    L2184Shape hpos hfoldPS L2184Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2184Bank {x : Fin 6 → ℝ} (hx : x ∈ L2184Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2184TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2185 -/

def L2185Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2185Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2185Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2185Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2185Cert : NLICert6 := mkRad2Cert L2185Lo L2185Hi L2185Cq L2185Wq

def L2185W : Fin 6 → PInt := rad2W L2185Cert

theorem L2185W_le : ∀ i, (L2185Cert.wq i).toQ ≤ (L2185W i).toQ := rad2W_le _

theorem L2185W_nonneg : ∀ i, 0 ≤ (L2185Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2185Wq i).toQ := by fin_cases i <;> norm_num [L2185Wq, QR.toQ]
  exact h

theorem L2185Shape : L2185Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2185Hlo : ∀ i, ((L2185Lo i).toQ : ℝ) ≤ ((L2185Cq i).toQ : ℝ) := by
  intro i
  have h : (L2185Lo i).toQ ≤ (L2185Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2185Hhi : ∀ i, ((L2185Cq i).toQ : ℝ) ≤ ((L2185Hi i).toQ : ℝ) := by
  intro i
  have h : (L2185Cq i).toQ ≤ (L2185Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2185Hwlo : ∀ i, ((L2185Cq i).toQ : ℝ) - ((L2185Lo i).toQ : ℝ) ≤ ((L2185Wq i).toQ : ℝ) := by
  intro i
  have h : (L2185Cq i).toQ - (L2185Lo i).toQ ≤ (L2185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2185Hwhi : ∀ i, ((L2185Hi i).toQ : ℝ) - ((L2185Cq i).toQ : ℝ) ≤ ((L2185Wq i).toQ : ℝ) := by
  intro i
  have h : (L2185Hi i).toQ - (L2185Cq i).toQ ≤ (L2185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2185Ctx : NLCtx L2185Cert :=
  mkCtx L2185Cert L2185Hlo L2185Hhi L2185Hwlo L2185Hwhi

/-- **The packed terminal accepts `L2185`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2185Term : pCheckTerm L2185W L2185Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2185TermPos : ∀ x ∈ L2185Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2185Ctx) L2185W_le L2185W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2185Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2185Shape pshapes_len)
    L2185Shape hpos hfoldPS L2185Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2185Bank {x : Fin 6 → ℝ} (hx : x ∈ L2185Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2185TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2186 -/

def L2186Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2186Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2186Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2186Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2186Cert : NLICert6 := mkRad2Cert L2186Lo L2186Hi L2186Cq L2186Wq

def L2186W : Fin 6 → PInt := rad2W L2186Cert

theorem L2186W_le : ∀ i, (L2186Cert.wq i).toQ ≤ (L2186W i).toQ := rad2W_le _

theorem L2186W_nonneg : ∀ i, 0 ≤ (L2186Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2186Wq i).toQ := by fin_cases i <;> norm_num [L2186Wq, QR.toQ]
  exact h

theorem L2186Shape : L2186Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2186Hlo : ∀ i, ((L2186Lo i).toQ : ℝ) ≤ ((L2186Cq i).toQ : ℝ) := by
  intro i
  have h : (L2186Lo i).toQ ≤ (L2186Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2186Hhi : ∀ i, ((L2186Cq i).toQ : ℝ) ≤ ((L2186Hi i).toQ : ℝ) := by
  intro i
  have h : (L2186Cq i).toQ ≤ (L2186Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2186Hwlo : ∀ i, ((L2186Cq i).toQ : ℝ) - ((L2186Lo i).toQ : ℝ) ≤ ((L2186Wq i).toQ : ℝ) := by
  intro i
  have h : (L2186Cq i).toQ - (L2186Lo i).toQ ≤ (L2186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2186Hwhi : ∀ i, ((L2186Hi i).toQ : ℝ) - ((L2186Cq i).toQ : ℝ) ≤ ((L2186Wq i).toQ : ℝ) := by
  intro i
  have h : (L2186Hi i).toQ - (L2186Cq i).toQ ≤ (L2186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2186Ctx : NLCtx L2186Cert :=
  mkCtx L2186Cert L2186Hlo L2186Hhi L2186Hwlo L2186Hwhi

/-- **The packed terminal accepts `L2186`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2186Term : pCheckTerm L2186W L2186Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2186TermPos : ∀ x ∈ L2186Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2186Ctx) L2186W_le L2186W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2186Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2186Shape pshapes_len)
    L2186Shape hpos hfoldPS L2186Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2186Bank {x : Fin 6 → ℝ} (hx : x ∈ L2186Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2186TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2187 -/

def L2187Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2187Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2187Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2187Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2187Cert : NLICert6 := mkRad2Cert L2187Lo L2187Hi L2187Cq L2187Wq

def L2187W : Fin 6 → PInt := rad2W L2187Cert

theorem L2187W_le : ∀ i, (L2187Cert.wq i).toQ ≤ (L2187W i).toQ := rad2W_le _

theorem L2187W_nonneg : ∀ i, 0 ≤ (L2187Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2187Wq i).toQ := by fin_cases i <;> norm_num [L2187Wq, QR.toQ]
  exact h

theorem L2187Shape : L2187Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2187Hlo : ∀ i, ((L2187Lo i).toQ : ℝ) ≤ ((L2187Cq i).toQ : ℝ) := by
  intro i
  have h : (L2187Lo i).toQ ≤ (L2187Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2187Hhi : ∀ i, ((L2187Cq i).toQ : ℝ) ≤ ((L2187Hi i).toQ : ℝ) := by
  intro i
  have h : (L2187Cq i).toQ ≤ (L2187Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2187Hwlo : ∀ i, ((L2187Cq i).toQ : ℝ) - ((L2187Lo i).toQ : ℝ) ≤ ((L2187Wq i).toQ : ℝ) := by
  intro i
  have h : (L2187Cq i).toQ - (L2187Lo i).toQ ≤ (L2187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2187Hwhi : ∀ i, ((L2187Hi i).toQ : ℝ) - ((L2187Cq i).toQ : ℝ) ≤ ((L2187Wq i).toQ : ℝ) := by
  intro i
  have h : (L2187Hi i).toQ - (L2187Cq i).toQ ≤ (L2187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2187Ctx : NLCtx L2187Cert :=
  mkCtx L2187Cert L2187Hlo L2187Hhi L2187Hwlo L2187Hwhi

/-- **The packed terminal accepts `L2187`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2187Term : pCheckTerm L2187W L2187Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2187TermPos : ∀ x ∈ L2187Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2187Ctx) L2187W_le L2187W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2187Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2187Shape pshapes_len)
    L2187Shape hpos hfoldPS L2187Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2187Bank {x : Fin 6 → ℝ} (hx : x ∈ L2187Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2187TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2188 -/

def L2188Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2188Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2188Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2188Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2188Cert : NLICert6 := mkRad2Cert L2188Lo L2188Hi L2188Cq L2188Wq

def L2188W : Fin 6 → PInt := rad2W L2188Cert

theorem L2188W_le : ∀ i, (L2188Cert.wq i).toQ ≤ (L2188W i).toQ := rad2W_le _

theorem L2188W_nonneg : ∀ i, 0 ≤ (L2188Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2188Wq i).toQ := by fin_cases i <;> norm_num [L2188Wq, QR.toQ]
  exact h

theorem L2188Shape : L2188Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2188Hlo : ∀ i, ((L2188Lo i).toQ : ℝ) ≤ ((L2188Cq i).toQ : ℝ) := by
  intro i
  have h : (L2188Lo i).toQ ≤ (L2188Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2188Hhi : ∀ i, ((L2188Cq i).toQ : ℝ) ≤ ((L2188Hi i).toQ : ℝ) := by
  intro i
  have h : (L2188Cq i).toQ ≤ (L2188Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2188Hwlo : ∀ i, ((L2188Cq i).toQ : ℝ) - ((L2188Lo i).toQ : ℝ) ≤ ((L2188Wq i).toQ : ℝ) := by
  intro i
  have h : (L2188Cq i).toQ - (L2188Lo i).toQ ≤ (L2188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2188Hwhi : ∀ i, ((L2188Hi i).toQ : ℝ) - ((L2188Cq i).toQ : ℝ) ≤ ((L2188Wq i).toQ : ℝ) := by
  intro i
  have h : (L2188Hi i).toQ - (L2188Cq i).toQ ≤ (L2188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2188Ctx : NLCtx L2188Cert :=
  mkCtx L2188Cert L2188Hlo L2188Hhi L2188Hwlo L2188Hwhi

/-- **The packed terminal accepts `L2188`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2188Term : pCheckTerm L2188W L2188Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2188TermPos : ∀ x ∈ L2188Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2188Ctx) L2188W_le L2188W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2188Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2188Shape pshapes_len)
    L2188Shape hpos hfoldPS L2188Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2188Bank {x : Fin 6 → ℝ} (hx : x ∈ L2188Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2188TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2189 -/

def L2189Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2189Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2189Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2189Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2189Cert : NLICert6 := mkRad2Cert L2189Lo L2189Hi L2189Cq L2189Wq

def L2189W : Fin 6 → PInt := rad2W L2189Cert

theorem L2189W_le : ∀ i, (L2189Cert.wq i).toQ ≤ (L2189W i).toQ := rad2W_le _

theorem L2189W_nonneg : ∀ i, 0 ≤ (L2189Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2189Wq i).toQ := by fin_cases i <;> norm_num [L2189Wq, QR.toQ]
  exact h

theorem L2189Shape : L2189Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2189Hlo : ∀ i, ((L2189Lo i).toQ : ℝ) ≤ ((L2189Cq i).toQ : ℝ) := by
  intro i
  have h : (L2189Lo i).toQ ≤ (L2189Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2189Hhi : ∀ i, ((L2189Cq i).toQ : ℝ) ≤ ((L2189Hi i).toQ : ℝ) := by
  intro i
  have h : (L2189Cq i).toQ ≤ (L2189Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2189Hwlo : ∀ i, ((L2189Cq i).toQ : ℝ) - ((L2189Lo i).toQ : ℝ) ≤ ((L2189Wq i).toQ : ℝ) := by
  intro i
  have h : (L2189Cq i).toQ - (L2189Lo i).toQ ≤ (L2189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2189Hwhi : ∀ i, ((L2189Hi i).toQ : ℝ) - ((L2189Cq i).toQ : ℝ) ≤ ((L2189Wq i).toQ : ℝ) := by
  intro i
  have h : (L2189Hi i).toQ - (L2189Cq i).toQ ≤ (L2189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2189Ctx : NLCtx L2189Cert :=
  mkCtx L2189Cert L2189Hlo L2189Hhi L2189Hwlo L2189Hwhi

/-- **The packed terminal accepts `L2189`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2189Term : pCheckTerm L2189W L2189Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2189TermPos : ∀ x ∈ L2189Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2189Ctx) L2189W_le L2189W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2189Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2189Shape pshapes_len)
    L2189Shape hpos hfoldPS L2189Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2189Bank {x : Fin 6 → ℝ} (hx : x ∈ L2189Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2189TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2190 -/

def L2190Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2190Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2190Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2190Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2190Cert : NLICert6 := mkRad2Cert L2190Lo L2190Hi L2190Cq L2190Wq

def L2190W : Fin 6 → PInt := rad2W L2190Cert

theorem L2190W_le : ∀ i, (L2190Cert.wq i).toQ ≤ (L2190W i).toQ := rad2W_le _

theorem L2190W_nonneg : ∀ i, 0 ≤ (L2190Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2190Wq i).toQ := by fin_cases i <;> norm_num [L2190Wq, QR.toQ]
  exact h

theorem L2190Shape : L2190Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2190Hlo : ∀ i, ((L2190Lo i).toQ : ℝ) ≤ ((L2190Cq i).toQ : ℝ) := by
  intro i
  have h : (L2190Lo i).toQ ≤ (L2190Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2190Hhi : ∀ i, ((L2190Cq i).toQ : ℝ) ≤ ((L2190Hi i).toQ : ℝ) := by
  intro i
  have h : (L2190Cq i).toQ ≤ (L2190Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2190Hwlo : ∀ i, ((L2190Cq i).toQ : ℝ) - ((L2190Lo i).toQ : ℝ) ≤ ((L2190Wq i).toQ : ℝ) := by
  intro i
  have h : (L2190Cq i).toQ - (L2190Lo i).toQ ≤ (L2190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2190Hwhi : ∀ i, ((L2190Hi i).toQ : ℝ) - ((L2190Cq i).toQ : ℝ) ≤ ((L2190Wq i).toQ : ℝ) := by
  intro i
  have h : (L2190Hi i).toQ - (L2190Cq i).toQ ≤ (L2190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2190Ctx : NLCtx L2190Cert :=
  mkCtx L2190Cert L2190Hlo L2190Hhi L2190Hwlo L2190Hwhi

/-- **The packed terminal accepts `L2190`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2190Term : pCheckTerm L2190W L2190Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2190TermPos : ∀ x ∈ L2190Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2190Ctx) L2190W_le L2190W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2190Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2190Shape pshapes_len)
    L2190Shape hpos hfoldPS L2190Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2190Bank {x : Fin 6 → ℝ} (hx : x ∈ L2190Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2190TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2191 -/

def L2191Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2191Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2191Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2191Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2191Cert : NLICert6 := mkRad2Cert L2191Lo L2191Hi L2191Cq L2191Wq

def L2191W : Fin 6 → PInt := rad2W L2191Cert

theorem L2191W_le : ∀ i, (L2191Cert.wq i).toQ ≤ (L2191W i).toQ := rad2W_le _

theorem L2191W_nonneg : ∀ i, 0 ≤ (L2191Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2191Wq i).toQ := by fin_cases i <;> norm_num [L2191Wq, QR.toQ]
  exact h

theorem L2191Shape : L2191Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2191Hlo : ∀ i, ((L2191Lo i).toQ : ℝ) ≤ ((L2191Cq i).toQ : ℝ) := by
  intro i
  have h : (L2191Lo i).toQ ≤ (L2191Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2191Hhi : ∀ i, ((L2191Cq i).toQ : ℝ) ≤ ((L2191Hi i).toQ : ℝ) := by
  intro i
  have h : (L2191Cq i).toQ ≤ (L2191Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2191Hwlo : ∀ i, ((L2191Cq i).toQ : ℝ) - ((L2191Lo i).toQ : ℝ) ≤ ((L2191Wq i).toQ : ℝ) := by
  intro i
  have h : (L2191Cq i).toQ - (L2191Lo i).toQ ≤ (L2191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2191Hwhi : ∀ i, ((L2191Hi i).toQ : ℝ) - ((L2191Cq i).toQ : ℝ) ≤ ((L2191Wq i).toQ : ℝ) := by
  intro i
  have h : (L2191Hi i).toQ - (L2191Cq i).toQ ≤ (L2191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2191Ctx : NLCtx L2191Cert :=
  mkCtx L2191Cert L2191Hlo L2191Hhi L2191Hwlo L2191Hwhi

/-- **The packed terminal accepts `L2191`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2191Term : pCheckTerm L2191W L2191Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2191TermPos : ∀ x ∈ L2191Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2191Ctx) L2191W_le L2191W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2191Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2191Shape pshapes_len)
    L2191Shape hpos hfoldPS L2191Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2191Bank {x : Fin 6 → ℝ} (hx : x ∈ L2191Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2191TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
