/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_141 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2256 -/

def L2256Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2256Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2256Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2256Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2256Cert : NLICert6 := mkRad2Cert L2256Lo L2256Hi L2256Cq L2256Wq

def L2256W : Fin 6 → PInt := rad2W L2256Cert

theorem L2256W_le : ∀ i, (L2256Cert.wq i).toQ ≤ (L2256W i).toQ := rad2W_le _

theorem L2256W_nonneg : ∀ i, 0 ≤ (L2256Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2256Wq i).toQ := by fin_cases i <;> norm_num [L2256Wq, QR.toQ]
  exact h

theorem L2256Shape : L2256Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2256Hlo : ∀ i, ((L2256Lo i).toQ : ℝ) ≤ ((L2256Cq i).toQ : ℝ) := by
  intro i
  have h : (L2256Lo i).toQ ≤ (L2256Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2256Hhi : ∀ i, ((L2256Cq i).toQ : ℝ) ≤ ((L2256Hi i).toQ : ℝ) := by
  intro i
  have h : (L2256Cq i).toQ ≤ (L2256Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2256Hwlo : ∀ i, ((L2256Cq i).toQ : ℝ) - ((L2256Lo i).toQ : ℝ) ≤ ((L2256Wq i).toQ : ℝ) := by
  intro i
  have h : (L2256Cq i).toQ - (L2256Lo i).toQ ≤ (L2256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2256Hwhi : ∀ i, ((L2256Hi i).toQ : ℝ) - ((L2256Cq i).toQ : ℝ) ≤ ((L2256Wq i).toQ : ℝ) := by
  intro i
  have h : (L2256Hi i).toQ - (L2256Cq i).toQ ≤ (L2256Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2256Ctx : NLCtx L2256Cert :=
  mkCtx L2256Cert L2256Hlo L2256Hhi L2256Hwlo L2256Hwhi

/-- **The packed terminal accepts `L2256`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2256Term : pCheckTerm L2256W L2256Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2256TermPos : ∀ x ∈ L2256Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2256Ctx) L2256W_le L2256W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2256Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2256Shape pshapes_len)
    L2256Shape hpos hfoldPS L2256Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2256Bank {x : Fin 6 → ℝ} (hx : x ∈ L2256Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2256TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2257 -/

def L2257Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2257Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2257Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2257Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2257Cert : NLICert6 := mkRad2Cert L2257Lo L2257Hi L2257Cq L2257Wq

def L2257W : Fin 6 → PInt := rad2W L2257Cert

theorem L2257W_le : ∀ i, (L2257Cert.wq i).toQ ≤ (L2257W i).toQ := rad2W_le _

theorem L2257W_nonneg : ∀ i, 0 ≤ (L2257Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2257Wq i).toQ := by fin_cases i <;> norm_num [L2257Wq, QR.toQ]
  exact h

theorem L2257Shape : L2257Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2257Hlo : ∀ i, ((L2257Lo i).toQ : ℝ) ≤ ((L2257Cq i).toQ : ℝ) := by
  intro i
  have h : (L2257Lo i).toQ ≤ (L2257Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2257Hhi : ∀ i, ((L2257Cq i).toQ : ℝ) ≤ ((L2257Hi i).toQ : ℝ) := by
  intro i
  have h : (L2257Cq i).toQ ≤ (L2257Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2257Hwlo : ∀ i, ((L2257Cq i).toQ : ℝ) - ((L2257Lo i).toQ : ℝ) ≤ ((L2257Wq i).toQ : ℝ) := by
  intro i
  have h : (L2257Cq i).toQ - (L2257Lo i).toQ ≤ (L2257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2257Hwhi : ∀ i, ((L2257Hi i).toQ : ℝ) - ((L2257Cq i).toQ : ℝ) ≤ ((L2257Wq i).toQ : ℝ) := by
  intro i
  have h : (L2257Hi i).toQ - (L2257Cq i).toQ ≤ (L2257Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2257Ctx : NLCtx L2257Cert :=
  mkCtx L2257Cert L2257Hlo L2257Hhi L2257Hwlo L2257Hwhi

/-- **The packed terminal accepts `L2257`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2257Term : pCheckTerm L2257W L2257Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2257TermPos : ∀ x ∈ L2257Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2257Ctx) L2257W_le L2257W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2257Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2257Shape pshapes_len)
    L2257Shape hpos hfoldPS L2257Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2257Bank {x : Fin 6 → ℝ} (hx : x ∈ L2257Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2257TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2258 -/

def L2258Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2258Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2258Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2258Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2258Cert : NLICert6 := mkRad2Cert L2258Lo L2258Hi L2258Cq L2258Wq

def L2258W : Fin 6 → PInt := rad2W L2258Cert

theorem L2258W_le : ∀ i, (L2258Cert.wq i).toQ ≤ (L2258W i).toQ := rad2W_le _

theorem L2258W_nonneg : ∀ i, 0 ≤ (L2258Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2258Wq i).toQ := by fin_cases i <;> norm_num [L2258Wq, QR.toQ]
  exact h

theorem L2258Shape : L2258Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2258Hlo : ∀ i, ((L2258Lo i).toQ : ℝ) ≤ ((L2258Cq i).toQ : ℝ) := by
  intro i
  have h : (L2258Lo i).toQ ≤ (L2258Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2258Hhi : ∀ i, ((L2258Cq i).toQ : ℝ) ≤ ((L2258Hi i).toQ : ℝ) := by
  intro i
  have h : (L2258Cq i).toQ ≤ (L2258Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2258Hwlo : ∀ i, ((L2258Cq i).toQ : ℝ) - ((L2258Lo i).toQ : ℝ) ≤ ((L2258Wq i).toQ : ℝ) := by
  intro i
  have h : (L2258Cq i).toQ - (L2258Lo i).toQ ≤ (L2258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2258Hwhi : ∀ i, ((L2258Hi i).toQ : ℝ) - ((L2258Cq i).toQ : ℝ) ≤ ((L2258Wq i).toQ : ℝ) := by
  intro i
  have h : (L2258Hi i).toQ - (L2258Cq i).toQ ≤ (L2258Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2258Ctx : NLCtx L2258Cert :=
  mkCtx L2258Cert L2258Hlo L2258Hhi L2258Hwlo L2258Hwhi

/-- **The packed terminal accepts `L2258`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2258Term : pCheckTerm L2258W L2258Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2258TermPos : ∀ x ∈ L2258Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2258Ctx) L2258W_le L2258W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2258Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2258Shape pshapes_len)
    L2258Shape hpos hfoldPS L2258Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2258Bank {x : Fin 6 → ℝ} (hx : x ∈ L2258Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2258TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2259 -/

def L2259Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2259Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2259Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2259Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2259Cert : NLICert6 := mkRad2Cert L2259Lo L2259Hi L2259Cq L2259Wq

def L2259W : Fin 6 → PInt := rad2W L2259Cert

theorem L2259W_le : ∀ i, (L2259Cert.wq i).toQ ≤ (L2259W i).toQ := rad2W_le _

theorem L2259W_nonneg : ∀ i, 0 ≤ (L2259Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2259Wq i).toQ := by fin_cases i <;> norm_num [L2259Wq, QR.toQ]
  exact h

theorem L2259Shape : L2259Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2259Hlo : ∀ i, ((L2259Lo i).toQ : ℝ) ≤ ((L2259Cq i).toQ : ℝ) := by
  intro i
  have h : (L2259Lo i).toQ ≤ (L2259Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2259Hhi : ∀ i, ((L2259Cq i).toQ : ℝ) ≤ ((L2259Hi i).toQ : ℝ) := by
  intro i
  have h : (L2259Cq i).toQ ≤ (L2259Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2259Hwlo : ∀ i, ((L2259Cq i).toQ : ℝ) - ((L2259Lo i).toQ : ℝ) ≤ ((L2259Wq i).toQ : ℝ) := by
  intro i
  have h : (L2259Cq i).toQ - (L2259Lo i).toQ ≤ (L2259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2259Hwhi : ∀ i, ((L2259Hi i).toQ : ℝ) - ((L2259Cq i).toQ : ℝ) ≤ ((L2259Wq i).toQ : ℝ) := by
  intro i
  have h : (L2259Hi i).toQ - (L2259Cq i).toQ ≤ (L2259Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2259Ctx : NLCtx L2259Cert :=
  mkCtx L2259Cert L2259Hlo L2259Hhi L2259Hwlo L2259Hwhi

/-- **The packed terminal accepts `L2259`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2259Term : pCheckTerm L2259W L2259Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2259TermPos : ∀ x ∈ L2259Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2259Ctx) L2259W_le L2259W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2259Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2259Shape pshapes_len)
    L2259Shape hpos hfoldPS L2259Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2259Bank {x : Fin 6 → ℝ} (hx : x ∈ L2259Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2259TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2260 -/

def L2260Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2260Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2260Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2260Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2260Cert : NLICert6 := mkRad2Cert L2260Lo L2260Hi L2260Cq L2260Wq

def L2260W : Fin 6 → PInt := rad2W L2260Cert

theorem L2260W_le : ∀ i, (L2260Cert.wq i).toQ ≤ (L2260W i).toQ := rad2W_le _

theorem L2260W_nonneg : ∀ i, 0 ≤ (L2260Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2260Wq i).toQ := by fin_cases i <;> norm_num [L2260Wq, QR.toQ]
  exact h

theorem L2260Shape : L2260Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2260Hlo : ∀ i, ((L2260Lo i).toQ : ℝ) ≤ ((L2260Cq i).toQ : ℝ) := by
  intro i
  have h : (L2260Lo i).toQ ≤ (L2260Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2260Hhi : ∀ i, ((L2260Cq i).toQ : ℝ) ≤ ((L2260Hi i).toQ : ℝ) := by
  intro i
  have h : (L2260Cq i).toQ ≤ (L2260Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2260Hwlo : ∀ i, ((L2260Cq i).toQ : ℝ) - ((L2260Lo i).toQ : ℝ) ≤ ((L2260Wq i).toQ : ℝ) := by
  intro i
  have h : (L2260Cq i).toQ - (L2260Lo i).toQ ≤ (L2260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2260Hwhi : ∀ i, ((L2260Hi i).toQ : ℝ) - ((L2260Cq i).toQ : ℝ) ≤ ((L2260Wq i).toQ : ℝ) := by
  intro i
  have h : (L2260Hi i).toQ - (L2260Cq i).toQ ≤ (L2260Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2260Ctx : NLCtx L2260Cert :=
  mkCtx L2260Cert L2260Hlo L2260Hhi L2260Hwlo L2260Hwhi

/-- **The packed terminal accepts `L2260`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2260Term : pCheckTerm L2260W L2260Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2260TermPos : ∀ x ∈ L2260Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2260Ctx) L2260W_le L2260W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2260Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2260Shape pshapes_len)
    L2260Shape hpos hfoldPS L2260Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2260Bank {x : Fin 6 → ℝ} (hx : x ∈ L2260Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2260TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2261 -/

def L2261Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2261Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2261Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2261Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2261Cert : NLICert6 := mkRad2Cert L2261Lo L2261Hi L2261Cq L2261Wq

def L2261W : Fin 6 → PInt := rad2W L2261Cert

theorem L2261W_le : ∀ i, (L2261Cert.wq i).toQ ≤ (L2261W i).toQ := rad2W_le _

theorem L2261W_nonneg : ∀ i, 0 ≤ (L2261Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2261Wq i).toQ := by fin_cases i <;> norm_num [L2261Wq, QR.toQ]
  exact h

theorem L2261Shape : L2261Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2261Hlo : ∀ i, ((L2261Lo i).toQ : ℝ) ≤ ((L2261Cq i).toQ : ℝ) := by
  intro i
  have h : (L2261Lo i).toQ ≤ (L2261Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2261Hhi : ∀ i, ((L2261Cq i).toQ : ℝ) ≤ ((L2261Hi i).toQ : ℝ) := by
  intro i
  have h : (L2261Cq i).toQ ≤ (L2261Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2261Hwlo : ∀ i, ((L2261Cq i).toQ : ℝ) - ((L2261Lo i).toQ : ℝ) ≤ ((L2261Wq i).toQ : ℝ) := by
  intro i
  have h : (L2261Cq i).toQ - (L2261Lo i).toQ ≤ (L2261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2261Hwhi : ∀ i, ((L2261Hi i).toQ : ℝ) - ((L2261Cq i).toQ : ℝ) ≤ ((L2261Wq i).toQ : ℝ) := by
  intro i
  have h : (L2261Hi i).toQ - (L2261Cq i).toQ ≤ (L2261Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2261Ctx : NLCtx L2261Cert :=
  mkCtx L2261Cert L2261Hlo L2261Hhi L2261Hwlo L2261Hwhi

/-- **The packed terminal accepts `L2261`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2261Term : pCheckTerm L2261W L2261Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2261TermPos : ∀ x ∈ L2261Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2261Ctx) L2261W_le L2261W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2261Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2261Shape pshapes_len)
    L2261Shape hpos hfoldPS L2261Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2261Bank {x : Fin 6 → ℝ} (hx : x ∈ L2261Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2261TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2262 -/

def L2262Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2262Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2262Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2262Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2262Cert : NLICert6 := mkRad2Cert L2262Lo L2262Hi L2262Cq L2262Wq

def L2262W : Fin 6 → PInt := rad2W L2262Cert

theorem L2262W_le : ∀ i, (L2262Cert.wq i).toQ ≤ (L2262W i).toQ := rad2W_le _

theorem L2262W_nonneg : ∀ i, 0 ≤ (L2262Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2262Wq i).toQ := by fin_cases i <;> norm_num [L2262Wq, QR.toQ]
  exact h

theorem L2262Shape : L2262Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2262Hlo : ∀ i, ((L2262Lo i).toQ : ℝ) ≤ ((L2262Cq i).toQ : ℝ) := by
  intro i
  have h : (L2262Lo i).toQ ≤ (L2262Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2262Hhi : ∀ i, ((L2262Cq i).toQ : ℝ) ≤ ((L2262Hi i).toQ : ℝ) := by
  intro i
  have h : (L2262Cq i).toQ ≤ (L2262Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2262Hwlo : ∀ i, ((L2262Cq i).toQ : ℝ) - ((L2262Lo i).toQ : ℝ) ≤ ((L2262Wq i).toQ : ℝ) := by
  intro i
  have h : (L2262Cq i).toQ - (L2262Lo i).toQ ≤ (L2262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2262Hwhi : ∀ i, ((L2262Hi i).toQ : ℝ) - ((L2262Cq i).toQ : ℝ) ≤ ((L2262Wq i).toQ : ℝ) := by
  intro i
  have h : (L2262Hi i).toQ - (L2262Cq i).toQ ≤ (L2262Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2262Ctx : NLCtx L2262Cert :=
  mkCtx L2262Cert L2262Hlo L2262Hhi L2262Hwlo L2262Hwhi

/-- **The packed terminal accepts `L2262`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2262Term : pCheckTerm L2262W L2262Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2262TermPos : ∀ x ∈ L2262Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2262Ctx) L2262W_le L2262W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2262Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2262Shape pshapes_len)
    L2262Shape hpos hfoldPS L2262Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2262Bank {x : Fin 6 → ℝ} (hx : x ∈ L2262Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2262TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2263 -/

def L2263Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2263Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2263Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2263Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2263Cert : NLICert6 := mkRad2Cert L2263Lo L2263Hi L2263Cq L2263Wq

def L2263W : Fin 6 → PInt := rad2W L2263Cert

theorem L2263W_le : ∀ i, (L2263Cert.wq i).toQ ≤ (L2263W i).toQ := rad2W_le _

theorem L2263W_nonneg : ∀ i, 0 ≤ (L2263Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2263Wq i).toQ := by fin_cases i <;> norm_num [L2263Wq, QR.toQ]
  exact h

theorem L2263Shape : L2263Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2263Hlo : ∀ i, ((L2263Lo i).toQ : ℝ) ≤ ((L2263Cq i).toQ : ℝ) := by
  intro i
  have h : (L2263Lo i).toQ ≤ (L2263Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2263Hhi : ∀ i, ((L2263Cq i).toQ : ℝ) ≤ ((L2263Hi i).toQ : ℝ) := by
  intro i
  have h : (L2263Cq i).toQ ≤ (L2263Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2263Hwlo : ∀ i, ((L2263Cq i).toQ : ℝ) - ((L2263Lo i).toQ : ℝ) ≤ ((L2263Wq i).toQ : ℝ) := by
  intro i
  have h : (L2263Cq i).toQ - (L2263Lo i).toQ ≤ (L2263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2263Hwhi : ∀ i, ((L2263Hi i).toQ : ℝ) - ((L2263Cq i).toQ : ℝ) ≤ ((L2263Wq i).toQ : ℝ) := by
  intro i
  have h : (L2263Hi i).toQ - (L2263Cq i).toQ ≤ (L2263Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2263Ctx : NLCtx L2263Cert :=
  mkCtx L2263Cert L2263Hlo L2263Hhi L2263Hwlo L2263Hwhi

/-- **The packed terminal accepts `L2263`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2263Term : pCheckTerm L2263W L2263Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2263TermPos : ∀ x ∈ L2263Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2263Ctx) L2263W_le L2263W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2263Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2263Shape pshapes_len)
    L2263Shape hpos hfoldPS L2263Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2263Bank {x : Fin 6 → ℝ} (hx : x ∈ L2263Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2263TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2264 -/

def L2264Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2264Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2264Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2264Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2264Cert : NLICert6 := mkRad2Cert L2264Lo L2264Hi L2264Cq L2264Wq

def L2264W : Fin 6 → PInt := rad2W L2264Cert

theorem L2264W_le : ∀ i, (L2264Cert.wq i).toQ ≤ (L2264W i).toQ := rad2W_le _

theorem L2264W_nonneg : ∀ i, 0 ≤ (L2264Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2264Wq i).toQ := by fin_cases i <;> norm_num [L2264Wq, QR.toQ]
  exact h

theorem L2264Shape : L2264Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2264Hlo : ∀ i, ((L2264Lo i).toQ : ℝ) ≤ ((L2264Cq i).toQ : ℝ) := by
  intro i
  have h : (L2264Lo i).toQ ≤ (L2264Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2264Hhi : ∀ i, ((L2264Cq i).toQ : ℝ) ≤ ((L2264Hi i).toQ : ℝ) := by
  intro i
  have h : (L2264Cq i).toQ ≤ (L2264Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2264Hwlo : ∀ i, ((L2264Cq i).toQ : ℝ) - ((L2264Lo i).toQ : ℝ) ≤ ((L2264Wq i).toQ : ℝ) := by
  intro i
  have h : (L2264Cq i).toQ - (L2264Lo i).toQ ≤ (L2264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2264Hwhi : ∀ i, ((L2264Hi i).toQ : ℝ) - ((L2264Cq i).toQ : ℝ) ≤ ((L2264Wq i).toQ : ℝ) := by
  intro i
  have h : (L2264Hi i).toQ - (L2264Cq i).toQ ≤ (L2264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2264Ctx : NLCtx L2264Cert :=
  mkCtx L2264Cert L2264Hlo L2264Hhi L2264Hwlo L2264Hwhi

/-- **The packed terminal accepts `L2264`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2264Term : pCheckTerm L2264W L2264Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2264TermPos : ∀ x ∈ L2264Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2264Ctx) L2264W_le L2264W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2264Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2264Shape pshapes_len)
    L2264Shape hpos hfoldPS L2264Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2264Bank {x : Fin 6 → ℝ} (hx : x ∈ L2264Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2264TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2265 -/

def L2265Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2265Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2265Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2265Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2265Cert : NLICert6 := mkRad2Cert L2265Lo L2265Hi L2265Cq L2265Wq

def L2265W : Fin 6 → PInt := rad2W L2265Cert

theorem L2265W_le : ∀ i, (L2265Cert.wq i).toQ ≤ (L2265W i).toQ := rad2W_le _

theorem L2265W_nonneg : ∀ i, 0 ≤ (L2265Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2265Wq i).toQ := by fin_cases i <;> norm_num [L2265Wq, QR.toQ]
  exact h

theorem L2265Shape : L2265Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2265Hlo : ∀ i, ((L2265Lo i).toQ : ℝ) ≤ ((L2265Cq i).toQ : ℝ) := by
  intro i
  have h : (L2265Lo i).toQ ≤ (L2265Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2265Hhi : ∀ i, ((L2265Cq i).toQ : ℝ) ≤ ((L2265Hi i).toQ : ℝ) := by
  intro i
  have h : (L2265Cq i).toQ ≤ (L2265Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2265Hwlo : ∀ i, ((L2265Cq i).toQ : ℝ) - ((L2265Lo i).toQ : ℝ) ≤ ((L2265Wq i).toQ : ℝ) := by
  intro i
  have h : (L2265Cq i).toQ - (L2265Lo i).toQ ≤ (L2265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2265Hwhi : ∀ i, ((L2265Hi i).toQ : ℝ) - ((L2265Cq i).toQ : ℝ) ≤ ((L2265Wq i).toQ : ℝ) := by
  intro i
  have h : (L2265Hi i).toQ - (L2265Cq i).toQ ≤ (L2265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2265Ctx : NLCtx L2265Cert :=
  mkCtx L2265Cert L2265Hlo L2265Hhi L2265Hwlo L2265Hwhi

/-- **The packed terminal accepts `L2265`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2265Term : pCheckTerm L2265W L2265Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2265TermPos : ∀ x ∈ L2265Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2265Ctx) L2265W_le L2265W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2265Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2265Shape pshapes_len)
    L2265Shape hpos hfoldPS L2265Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2265Bank {x : Fin 6 → ℝ} (hx : x ∈ L2265Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2265TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2266 -/

def L2266Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2266Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2266Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2266Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2266Cert : NLICert6 := mkRad2Cert L2266Lo L2266Hi L2266Cq L2266Wq

def L2266W : Fin 6 → PInt := rad2W L2266Cert

theorem L2266W_le : ∀ i, (L2266Cert.wq i).toQ ≤ (L2266W i).toQ := rad2W_le _

theorem L2266W_nonneg : ∀ i, 0 ≤ (L2266Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2266Wq i).toQ := by fin_cases i <;> norm_num [L2266Wq, QR.toQ]
  exact h

theorem L2266Shape : L2266Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2266Hlo : ∀ i, ((L2266Lo i).toQ : ℝ) ≤ ((L2266Cq i).toQ : ℝ) := by
  intro i
  have h : (L2266Lo i).toQ ≤ (L2266Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2266Hhi : ∀ i, ((L2266Cq i).toQ : ℝ) ≤ ((L2266Hi i).toQ : ℝ) := by
  intro i
  have h : (L2266Cq i).toQ ≤ (L2266Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2266Hwlo : ∀ i, ((L2266Cq i).toQ : ℝ) - ((L2266Lo i).toQ : ℝ) ≤ ((L2266Wq i).toQ : ℝ) := by
  intro i
  have h : (L2266Cq i).toQ - (L2266Lo i).toQ ≤ (L2266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2266Hwhi : ∀ i, ((L2266Hi i).toQ : ℝ) - ((L2266Cq i).toQ : ℝ) ≤ ((L2266Wq i).toQ : ℝ) := by
  intro i
  have h : (L2266Hi i).toQ - (L2266Cq i).toQ ≤ (L2266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2266Ctx : NLCtx L2266Cert :=
  mkCtx L2266Cert L2266Hlo L2266Hhi L2266Hwlo L2266Hwhi

/-- **The packed terminal accepts `L2266`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2266Term : pCheckTerm L2266W L2266Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2266TermPos : ∀ x ∈ L2266Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2266Ctx) L2266W_le L2266W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2266Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2266Shape pshapes_len)
    L2266Shape hpos hfoldPS L2266Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2266Bank {x : Fin 6 → ℝ} (hx : x ∈ L2266Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2266TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2267 -/

def L2267Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2267Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2267Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2267Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2267Cert : NLICert6 := mkRad2Cert L2267Lo L2267Hi L2267Cq L2267Wq

def L2267W : Fin 6 → PInt := rad2W L2267Cert

theorem L2267W_le : ∀ i, (L2267Cert.wq i).toQ ≤ (L2267W i).toQ := rad2W_le _

theorem L2267W_nonneg : ∀ i, 0 ≤ (L2267Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2267Wq i).toQ := by fin_cases i <;> norm_num [L2267Wq, QR.toQ]
  exact h

theorem L2267Shape : L2267Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2267Hlo : ∀ i, ((L2267Lo i).toQ : ℝ) ≤ ((L2267Cq i).toQ : ℝ) := by
  intro i
  have h : (L2267Lo i).toQ ≤ (L2267Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2267Hhi : ∀ i, ((L2267Cq i).toQ : ℝ) ≤ ((L2267Hi i).toQ : ℝ) := by
  intro i
  have h : (L2267Cq i).toQ ≤ (L2267Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2267Hwlo : ∀ i, ((L2267Cq i).toQ : ℝ) - ((L2267Lo i).toQ : ℝ) ≤ ((L2267Wq i).toQ : ℝ) := by
  intro i
  have h : (L2267Cq i).toQ - (L2267Lo i).toQ ≤ (L2267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2267Hwhi : ∀ i, ((L2267Hi i).toQ : ℝ) - ((L2267Cq i).toQ : ℝ) ≤ ((L2267Wq i).toQ : ℝ) := by
  intro i
  have h : (L2267Hi i).toQ - (L2267Cq i).toQ ≤ (L2267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2267Ctx : NLCtx L2267Cert :=
  mkCtx L2267Cert L2267Hlo L2267Hhi L2267Hwlo L2267Hwhi

/-- **The packed terminal accepts `L2267`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2267Term : pCheckTerm L2267W L2267Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2267TermPos : ∀ x ∈ L2267Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2267Ctx) L2267W_le L2267W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2267Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2267Shape pshapes_len)
    L2267Shape hpos hfoldPS L2267Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2267Bank {x : Fin 6 → ℝ} (hx : x ∈ L2267Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2267TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2268 -/

def L2268Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2268Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2268Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2268Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2268Cert : NLICert6 := mkRad2Cert L2268Lo L2268Hi L2268Cq L2268Wq

def L2268W : Fin 6 → PInt := rad2W L2268Cert

theorem L2268W_le : ∀ i, (L2268Cert.wq i).toQ ≤ (L2268W i).toQ := rad2W_le _

theorem L2268W_nonneg : ∀ i, 0 ≤ (L2268Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2268Wq i).toQ := by fin_cases i <;> norm_num [L2268Wq, QR.toQ]
  exact h

theorem L2268Shape : L2268Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2268Hlo : ∀ i, ((L2268Lo i).toQ : ℝ) ≤ ((L2268Cq i).toQ : ℝ) := by
  intro i
  have h : (L2268Lo i).toQ ≤ (L2268Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2268Hhi : ∀ i, ((L2268Cq i).toQ : ℝ) ≤ ((L2268Hi i).toQ : ℝ) := by
  intro i
  have h : (L2268Cq i).toQ ≤ (L2268Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2268Hwlo : ∀ i, ((L2268Cq i).toQ : ℝ) - ((L2268Lo i).toQ : ℝ) ≤ ((L2268Wq i).toQ : ℝ) := by
  intro i
  have h : (L2268Cq i).toQ - (L2268Lo i).toQ ≤ (L2268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2268Hwhi : ∀ i, ((L2268Hi i).toQ : ℝ) - ((L2268Cq i).toQ : ℝ) ≤ ((L2268Wq i).toQ : ℝ) := by
  intro i
  have h : (L2268Hi i).toQ - (L2268Cq i).toQ ≤ (L2268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2268Ctx : NLCtx L2268Cert :=
  mkCtx L2268Cert L2268Hlo L2268Hhi L2268Hwlo L2268Hwhi

/-- **The packed terminal accepts `L2268`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2268Term : pCheckTerm L2268W L2268Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2268TermPos : ∀ x ∈ L2268Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2268Ctx) L2268W_le L2268W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2268Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2268Shape pshapes_len)
    L2268Shape hpos hfoldPS L2268Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2268Bank {x : Fin 6 → ℝ} (hx : x ∈ L2268Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2268TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2269 -/

def L2269Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2269Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2269Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2269Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2269Cert : NLICert6 := mkRad2Cert L2269Lo L2269Hi L2269Cq L2269Wq

def L2269W : Fin 6 → PInt := rad2W L2269Cert

theorem L2269W_le : ∀ i, (L2269Cert.wq i).toQ ≤ (L2269W i).toQ := rad2W_le _

theorem L2269W_nonneg : ∀ i, 0 ≤ (L2269Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2269Wq i).toQ := by fin_cases i <;> norm_num [L2269Wq, QR.toQ]
  exact h

theorem L2269Shape : L2269Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2269Hlo : ∀ i, ((L2269Lo i).toQ : ℝ) ≤ ((L2269Cq i).toQ : ℝ) := by
  intro i
  have h : (L2269Lo i).toQ ≤ (L2269Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2269Hhi : ∀ i, ((L2269Cq i).toQ : ℝ) ≤ ((L2269Hi i).toQ : ℝ) := by
  intro i
  have h : (L2269Cq i).toQ ≤ (L2269Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2269Hwlo : ∀ i, ((L2269Cq i).toQ : ℝ) - ((L2269Lo i).toQ : ℝ) ≤ ((L2269Wq i).toQ : ℝ) := by
  intro i
  have h : (L2269Cq i).toQ - (L2269Lo i).toQ ≤ (L2269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2269Hwhi : ∀ i, ((L2269Hi i).toQ : ℝ) - ((L2269Cq i).toQ : ℝ) ≤ ((L2269Wq i).toQ : ℝ) := by
  intro i
  have h : (L2269Hi i).toQ - (L2269Cq i).toQ ≤ (L2269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2269Ctx : NLCtx L2269Cert :=
  mkCtx L2269Cert L2269Hlo L2269Hhi L2269Hwlo L2269Hwhi

/-- **The packed terminal accepts `L2269`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2269Term : pCheckTerm L2269W L2269Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2269TermPos : ∀ x ∈ L2269Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2269Ctx) L2269W_le L2269W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2269Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2269Shape pshapes_len)
    L2269Shape hpos hfoldPS L2269Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2269Bank {x : Fin 6 → ℝ} (hx : x ∈ L2269Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2269TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2270 -/

def L2270Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2270Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2270Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2270Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2270Cert : NLICert6 := mkRad2Cert L2270Lo L2270Hi L2270Cq L2270Wq

def L2270W : Fin 6 → PInt := rad2W L2270Cert

theorem L2270W_le : ∀ i, (L2270Cert.wq i).toQ ≤ (L2270W i).toQ := rad2W_le _

theorem L2270W_nonneg : ∀ i, 0 ≤ (L2270Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2270Wq i).toQ := by fin_cases i <;> norm_num [L2270Wq, QR.toQ]
  exact h

theorem L2270Shape : L2270Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2270Hlo : ∀ i, ((L2270Lo i).toQ : ℝ) ≤ ((L2270Cq i).toQ : ℝ) := by
  intro i
  have h : (L2270Lo i).toQ ≤ (L2270Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2270Hhi : ∀ i, ((L2270Cq i).toQ : ℝ) ≤ ((L2270Hi i).toQ : ℝ) := by
  intro i
  have h : (L2270Cq i).toQ ≤ (L2270Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2270Hwlo : ∀ i, ((L2270Cq i).toQ : ℝ) - ((L2270Lo i).toQ : ℝ) ≤ ((L2270Wq i).toQ : ℝ) := by
  intro i
  have h : (L2270Cq i).toQ - (L2270Lo i).toQ ≤ (L2270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2270Hwhi : ∀ i, ((L2270Hi i).toQ : ℝ) - ((L2270Cq i).toQ : ℝ) ≤ ((L2270Wq i).toQ : ℝ) := by
  intro i
  have h : (L2270Hi i).toQ - (L2270Cq i).toQ ≤ (L2270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2270Ctx : NLCtx L2270Cert :=
  mkCtx L2270Cert L2270Hlo L2270Hhi L2270Hwlo L2270Hwhi

/-- **The packed terminal accepts `L2270`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2270Term : pCheckTerm L2270W L2270Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2270TermPos : ∀ x ∈ L2270Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2270Ctx) L2270W_le L2270W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2270Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2270Shape pshapes_len)
    L2270Shape hpos hfoldPS L2270Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2270Bank {x : Fin 6 → ℝ} (hx : x ∈ L2270Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2270TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2271 -/

def L2271Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2271Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2271Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2271Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2271Cert : NLICert6 := mkRad2Cert L2271Lo L2271Hi L2271Cq L2271Wq

def L2271W : Fin 6 → PInt := rad2W L2271Cert

theorem L2271W_le : ∀ i, (L2271Cert.wq i).toQ ≤ (L2271W i).toQ := rad2W_le _

theorem L2271W_nonneg : ∀ i, 0 ≤ (L2271Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2271Wq i).toQ := by fin_cases i <;> norm_num [L2271Wq, QR.toQ]
  exact h

theorem L2271Shape : L2271Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2271Hlo : ∀ i, ((L2271Lo i).toQ : ℝ) ≤ ((L2271Cq i).toQ : ℝ) := by
  intro i
  have h : (L2271Lo i).toQ ≤ (L2271Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2271Hhi : ∀ i, ((L2271Cq i).toQ : ℝ) ≤ ((L2271Hi i).toQ : ℝ) := by
  intro i
  have h : (L2271Cq i).toQ ≤ (L2271Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2271Hwlo : ∀ i, ((L2271Cq i).toQ : ℝ) - ((L2271Lo i).toQ : ℝ) ≤ ((L2271Wq i).toQ : ℝ) := by
  intro i
  have h : (L2271Cq i).toQ - (L2271Lo i).toQ ≤ (L2271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2271Hwhi : ∀ i, ((L2271Hi i).toQ : ℝ) - ((L2271Cq i).toQ : ℝ) ≤ ((L2271Wq i).toQ : ℝ) := by
  intro i
  have h : (L2271Hi i).toQ - (L2271Cq i).toQ ≤ (L2271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2271Ctx : NLCtx L2271Cert :=
  mkCtx L2271Cert L2271Hlo L2271Hhi L2271Hwlo L2271Hwhi

/-- **The packed terminal accepts `L2271`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2271Term : pCheckTerm L2271W L2271Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2271TermPos : ∀ x ∈ L2271Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2271Ctx) L2271W_le L2271W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2271Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2271Shape pshapes_len)
    L2271Shape hpos hfoldPS L2271Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2271Bank {x : Fin 6 → ℝ} (hx : x ∈ L2271Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2271TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
