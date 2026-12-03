/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_079 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1264 -/

def L1264Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1264Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1264Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1264Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1264Cert : NLICert6 := mkRad2Cert L1264Lo L1264Hi L1264Cq L1264Wq

def L1264W : Fin 6 → PInt := rad2W L1264Cert

theorem L1264W_le : ∀ i, (L1264Cert.wq i).toQ ≤ (L1264W i).toQ := rad2W_le _

theorem L1264W_nonneg : ∀ i, 0 ≤ (L1264Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1264Wq i).toQ := by fin_cases i <;> norm_num [L1264Wq, QR.toQ]
  exact h

theorem L1264Shape : L1264Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1264Hlo : ∀ i, ((L1264Lo i).toQ : ℝ) ≤ ((L1264Cq i).toQ : ℝ) := by
  intro i
  have h : (L1264Lo i).toQ ≤ (L1264Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1264Hhi : ∀ i, ((L1264Cq i).toQ : ℝ) ≤ ((L1264Hi i).toQ : ℝ) := by
  intro i
  have h : (L1264Cq i).toQ ≤ (L1264Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1264Hwlo : ∀ i, ((L1264Cq i).toQ : ℝ) - ((L1264Lo i).toQ : ℝ) ≤ ((L1264Wq i).toQ : ℝ) := by
  intro i
  have h : (L1264Cq i).toQ - (L1264Lo i).toQ ≤ (L1264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1264Hwhi : ∀ i, ((L1264Hi i).toQ : ℝ) - ((L1264Cq i).toQ : ℝ) ≤ ((L1264Wq i).toQ : ℝ) := by
  intro i
  have h : (L1264Hi i).toQ - (L1264Cq i).toQ ≤ (L1264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1264Ctx : NLCtx L1264Cert :=
  mkCtx L1264Cert L1264Hlo L1264Hhi L1264Hwlo L1264Hwhi

/-- **The packed terminal accepts `L1264`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1264Term : pCheckTerm L1264W L1264Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1264TermPos : ∀ x ∈ L1264Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1264Ctx) L1264W_le L1264W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1264Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1264Shape pshapes_len)
    L1264Shape hpos hfoldPS L1264Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1264Bank {x : Fin 6 → ℝ} (hx : x ∈ L1264Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1264TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1265 -/

def L1265Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1265Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1265Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1265Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1265Cert : NLICert6 := mkRad2Cert L1265Lo L1265Hi L1265Cq L1265Wq

def L1265W : Fin 6 → PInt := rad2W L1265Cert

theorem L1265W_le : ∀ i, (L1265Cert.wq i).toQ ≤ (L1265W i).toQ := rad2W_le _

theorem L1265W_nonneg : ∀ i, 0 ≤ (L1265Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1265Wq i).toQ := by fin_cases i <;> norm_num [L1265Wq, QR.toQ]
  exact h

theorem L1265Shape : L1265Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1265Hlo : ∀ i, ((L1265Lo i).toQ : ℝ) ≤ ((L1265Cq i).toQ : ℝ) := by
  intro i
  have h : (L1265Lo i).toQ ≤ (L1265Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1265Hhi : ∀ i, ((L1265Cq i).toQ : ℝ) ≤ ((L1265Hi i).toQ : ℝ) := by
  intro i
  have h : (L1265Cq i).toQ ≤ (L1265Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1265Hwlo : ∀ i, ((L1265Cq i).toQ : ℝ) - ((L1265Lo i).toQ : ℝ) ≤ ((L1265Wq i).toQ : ℝ) := by
  intro i
  have h : (L1265Cq i).toQ - (L1265Lo i).toQ ≤ (L1265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1265Hwhi : ∀ i, ((L1265Hi i).toQ : ℝ) - ((L1265Cq i).toQ : ℝ) ≤ ((L1265Wq i).toQ : ℝ) := by
  intro i
  have h : (L1265Hi i).toQ - (L1265Cq i).toQ ≤ (L1265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1265Ctx : NLCtx L1265Cert :=
  mkCtx L1265Cert L1265Hlo L1265Hhi L1265Hwlo L1265Hwhi

/-- **The packed terminal accepts `L1265`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1265Term : pCheckTerm L1265W L1265Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1265TermPos : ∀ x ∈ L1265Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1265Ctx) L1265W_le L1265W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1265Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1265Shape pshapes_len)
    L1265Shape hpos hfoldPS L1265Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1265Bank {x : Fin 6 → ℝ} (hx : x ∈ L1265Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1265TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1266 -/

def L1266Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1266Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1266Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1266Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1266Cert : NLICert6 := mkRad2Cert L1266Lo L1266Hi L1266Cq L1266Wq

def L1266W : Fin 6 → PInt := rad2W L1266Cert

theorem L1266W_le : ∀ i, (L1266Cert.wq i).toQ ≤ (L1266W i).toQ := rad2W_le _

theorem L1266W_nonneg : ∀ i, 0 ≤ (L1266Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1266Wq i).toQ := by fin_cases i <;> norm_num [L1266Wq, QR.toQ]
  exact h

theorem L1266Shape : L1266Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1266Hlo : ∀ i, ((L1266Lo i).toQ : ℝ) ≤ ((L1266Cq i).toQ : ℝ) := by
  intro i
  have h : (L1266Lo i).toQ ≤ (L1266Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1266Hhi : ∀ i, ((L1266Cq i).toQ : ℝ) ≤ ((L1266Hi i).toQ : ℝ) := by
  intro i
  have h : (L1266Cq i).toQ ≤ (L1266Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1266Hwlo : ∀ i, ((L1266Cq i).toQ : ℝ) - ((L1266Lo i).toQ : ℝ) ≤ ((L1266Wq i).toQ : ℝ) := by
  intro i
  have h : (L1266Cq i).toQ - (L1266Lo i).toQ ≤ (L1266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1266Hwhi : ∀ i, ((L1266Hi i).toQ : ℝ) - ((L1266Cq i).toQ : ℝ) ≤ ((L1266Wq i).toQ : ℝ) := by
  intro i
  have h : (L1266Hi i).toQ - (L1266Cq i).toQ ≤ (L1266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1266Ctx : NLCtx L1266Cert :=
  mkCtx L1266Cert L1266Hlo L1266Hhi L1266Hwlo L1266Hwhi

/-- **The packed terminal accepts `L1266`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1266Term : pCheckTerm L1266W L1266Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1266TermPos : ∀ x ∈ L1266Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1266Ctx) L1266W_le L1266W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1266Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1266Shape pshapes_len)
    L1266Shape hpos hfoldPS L1266Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1266Bank {x : Fin 6 → ℝ} (hx : x ∈ L1266Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1266TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1267 -/

def L1267Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1267Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1267Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1267Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1267Cert : NLICert6 := mkRad2Cert L1267Lo L1267Hi L1267Cq L1267Wq

def L1267W : Fin 6 → PInt := rad2W L1267Cert

theorem L1267W_le : ∀ i, (L1267Cert.wq i).toQ ≤ (L1267W i).toQ := rad2W_le _

theorem L1267W_nonneg : ∀ i, 0 ≤ (L1267Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1267Wq i).toQ := by fin_cases i <;> norm_num [L1267Wq, QR.toQ]
  exact h

theorem L1267Shape : L1267Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1267Hlo : ∀ i, ((L1267Lo i).toQ : ℝ) ≤ ((L1267Cq i).toQ : ℝ) := by
  intro i
  have h : (L1267Lo i).toQ ≤ (L1267Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1267Hhi : ∀ i, ((L1267Cq i).toQ : ℝ) ≤ ((L1267Hi i).toQ : ℝ) := by
  intro i
  have h : (L1267Cq i).toQ ≤ (L1267Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1267Hwlo : ∀ i, ((L1267Cq i).toQ : ℝ) - ((L1267Lo i).toQ : ℝ) ≤ ((L1267Wq i).toQ : ℝ) := by
  intro i
  have h : (L1267Cq i).toQ - (L1267Lo i).toQ ≤ (L1267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1267Hwhi : ∀ i, ((L1267Hi i).toQ : ℝ) - ((L1267Cq i).toQ : ℝ) ≤ ((L1267Wq i).toQ : ℝ) := by
  intro i
  have h : (L1267Hi i).toQ - (L1267Cq i).toQ ≤ (L1267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1267Ctx : NLCtx L1267Cert :=
  mkCtx L1267Cert L1267Hlo L1267Hhi L1267Hwlo L1267Hwhi

/-- **The packed terminal accepts `L1267`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1267Term : pCheckTerm L1267W L1267Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1267TermPos : ∀ x ∈ L1267Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1267Ctx) L1267W_le L1267W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1267Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1267Shape pshapes_len)
    L1267Shape hpos hfoldPS L1267Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1267Bank {x : Fin 6 → ℝ} (hx : x ∈ L1267Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1267TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1268 -/

def L1268Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1268Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1268Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1268Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1268Cert : NLICert6 := mkRad2Cert L1268Lo L1268Hi L1268Cq L1268Wq

def L1268W : Fin 6 → PInt := rad2W L1268Cert

theorem L1268W_le : ∀ i, (L1268Cert.wq i).toQ ≤ (L1268W i).toQ := rad2W_le _

theorem L1268W_nonneg : ∀ i, 0 ≤ (L1268Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1268Wq i).toQ := by fin_cases i <;> norm_num [L1268Wq, QR.toQ]
  exact h

theorem L1268Shape : L1268Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1268Hlo : ∀ i, ((L1268Lo i).toQ : ℝ) ≤ ((L1268Cq i).toQ : ℝ) := by
  intro i
  have h : (L1268Lo i).toQ ≤ (L1268Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1268Hhi : ∀ i, ((L1268Cq i).toQ : ℝ) ≤ ((L1268Hi i).toQ : ℝ) := by
  intro i
  have h : (L1268Cq i).toQ ≤ (L1268Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1268Hwlo : ∀ i, ((L1268Cq i).toQ : ℝ) - ((L1268Lo i).toQ : ℝ) ≤ ((L1268Wq i).toQ : ℝ) := by
  intro i
  have h : (L1268Cq i).toQ - (L1268Lo i).toQ ≤ (L1268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1268Hwhi : ∀ i, ((L1268Hi i).toQ : ℝ) - ((L1268Cq i).toQ : ℝ) ≤ ((L1268Wq i).toQ : ℝ) := by
  intro i
  have h : (L1268Hi i).toQ - (L1268Cq i).toQ ≤ (L1268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1268Ctx : NLCtx L1268Cert :=
  mkCtx L1268Cert L1268Hlo L1268Hhi L1268Hwlo L1268Hwhi

/-- **The packed terminal accepts `L1268`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1268Term : pCheckTerm L1268W L1268Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1268TermPos : ∀ x ∈ L1268Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1268Ctx) L1268W_le L1268W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1268Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1268Shape pshapes_len)
    L1268Shape hpos hfoldPS L1268Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1268Bank {x : Fin 6 → ℝ} (hx : x ∈ L1268Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1268TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1269 -/

def L1269Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1269Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1269Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1269Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1269Cert : NLICert6 := mkRad2Cert L1269Lo L1269Hi L1269Cq L1269Wq

def L1269W : Fin 6 → PInt := rad2W L1269Cert

theorem L1269W_le : ∀ i, (L1269Cert.wq i).toQ ≤ (L1269W i).toQ := rad2W_le _

theorem L1269W_nonneg : ∀ i, 0 ≤ (L1269Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1269Wq i).toQ := by fin_cases i <;> norm_num [L1269Wq, QR.toQ]
  exact h

theorem L1269Shape : L1269Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1269Hlo : ∀ i, ((L1269Lo i).toQ : ℝ) ≤ ((L1269Cq i).toQ : ℝ) := by
  intro i
  have h : (L1269Lo i).toQ ≤ (L1269Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1269Hhi : ∀ i, ((L1269Cq i).toQ : ℝ) ≤ ((L1269Hi i).toQ : ℝ) := by
  intro i
  have h : (L1269Cq i).toQ ≤ (L1269Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1269Hwlo : ∀ i, ((L1269Cq i).toQ : ℝ) - ((L1269Lo i).toQ : ℝ) ≤ ((L1269Wq i).toQ : ℝ) := by
  intro i
  have h : (L1269Cq i).toQ - (L1269Lo i).toQ ≤ (L1269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1269Hwhi : ∀ i, ((L1269Hi i).toQ : ℝ) - ((L1269Cq i).toQ : ℝ) ≤ ((L1269Wq i).toQ : ℝ) := by
  intro i
  have h : (L1269Hi i).toQ - (L1269Cq i).toQ ≤ (L1269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1269Ctx : NLCtx L1269Cert :=
  mkCtx L1269Cert L1269Hlo L1269Hhi L1269Hwlo L1269Hwhi

/-- **The packed terminal accepts `L1269`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1269Term : pCheckTerm L1269W L1269Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1269TermPos : ∀ x ∈ L1269Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1269Ctx) L1269W_le L1269W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1269Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1269Shape pshapes_len)
    L1269Shape hpos hfoldPS L1269Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1269Bank {x : Fin 6 → ℝ} (hx : x ∈ L1269Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1269TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1270 -/

def L1270Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1270Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1270Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1270Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1270Cert : NLICert6 := mkRad2Cert L1270Lo L1270Hi L1270Cq L1270Wq

def L1270W : Fin 6 → PInt := rad2W L1270Cert

theorem L1270W_le : ∀ i, (L1270Cert.wq i).toQ ≤ (L1270W i).toQ := rad2W_le _

theorem L1270W_nonneg : ∀ i, 0 ≤ (L1270Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1270Wq i).toQ := by fin_cases i <;> norm_num [L1270Wq, QR.toQ]
  exact h

theorem L1270Shape : L1270Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1270Hlo : ∀ i, ((L1270Lo i).toQ : ℝ) ≤ ((L1270Cq i).toQ : ℝ) := by
  intro i
  have h : (L1270Lo i).toQ ≤ (L1270Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1270Hhi : ∀ i, ((L1270Cq i).toQ : ℝ) ≤ ((L1270Hi i).toQ : ℝ) := by
  intro i
  have h : (L1270Cq i).toQ ≤ (L1270Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1270Hwlo : ∀ i, ((L1270Cq i).toQ : ℝ) - ((L1270Lo i).toQ : ℝ) ≤ ((L1270Wq i).toQ : ℝ) := by
  intro i
  have h : (L1270Cq i).toQ - (L1270Lo i).toQ ≤ (L1270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1270Hwhi : ∀ i, ((L1270Hi i).toQ : ℝ) - ((L1270Cq i).toQ : ℝ) ≤ ((L1270Wq i).toQ : ℝ) := by
  intro i
  have h : (L1270Hi i).toQ - (L1270Cq i).toQ ≤ (L1270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1270Ctx : NLCtx L1270Cert :=
  mkCtx L1270Cert L1270Hlo L1270Hhi L1270Hwlo L1270Hwhi

/-- **The packed terminal accepts `L1270`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1270Term : pCheckTerm L1270W L1270Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1270TermPos : ∀ x ∈ L1270Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1270Ctx) L1270W_le L1270W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1270Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1270Shape pshapes_len)
    L1270Shape hpos hfoldPS L1270Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1270Bank {x : Fin 6 → ℝ} (hx : x ∈ L1270Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1270TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1271 -/

def L1271Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1271Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1271Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1271Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1271Cert : NLICert6 := mkRad2Cert L1271Lo L1271Hi L1271Cq L1271Wq

def L1271W : Fin 6 → PInt := rad2W L1271Cert

theorem L1271W_le : ∀ i, (L1271Cert.wq i).toQ ≤ (L1271W i).toQ := rad2W_le _

theorem L1271W_nonneg : ∀ i, 0 ≤ (L1271Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1271Wq i).toQ := by fin_cases i <;> norm_num [L1271Wq, QR.toQ]
  exact h

theorem L1271Shape : L1271Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1271Hlo : ∀ i, ((L1271Lo i).toQ : ℝ) ≤ ((L1271Cq i).toQ : ℝ) := by
  intro i
  have h : (L1271Lo i).toQ ≤ (L1271Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1271Hhi : ∀ i, ((L1271Cq i).toQ : ℝ) ≤ ((L1271Hi i).toQ : ℝ) := by
  intro i
  have h : (L1271Cq i).toQ ≤ (L1271Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1271Hwlo : ∀ i, ((L1271Cq i).toQ : ℝ) - ((L1271Lo i).toQ : ℝ) ≤ ((L1271Wq i).toQ : ℝ) := by
  intro i
  have h : (L1271Cq i).toQ - (L1271Lo i).toQ ≤ (L1271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1271Hwhi : ∀ i, ((L1271Hi i).toQ : ℝ) - ((L1271Cq i).toQ : ℝ) ≤ ((L1271Wq i).toQ : ℝ) := by
  intro i
  have h : (L1271Hi i).toQ - (L1271Cq i).toQ ≤ (L1271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1271Ctx : NLCtx L1271Cert :=
  mkCtx L1271Cert L1271Hlo L1271Hhi L1271Hwlo L1271Hwhi

/-- **The packed terminal accepts `L1271`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1271Term : pCheckTerm L1271W L1271Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1271TermPos : ∀ x ∈ L1271Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1271Ctx) L1271W_le L1271W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1271Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1271Shape pshapes_len)
    L1271Shape hpos hfoldPS L1271Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1271Bank {x : Fin 6 → ℝ} (hx : x ∈ L1271Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1271TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1272 -/

def L1272Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1272Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1272Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1272Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1272Cert : NLICert6 := mkRad2Cert L1272Lo L1272Hi L1272Cq L1272Wq

def L1272W : Fin 6 → PInt := rad2W L1272Cert

theorem L1272W_le : ∀ i, (L1272Cert.wq i).toQ ≤ (L1272W i).toQ := rad2W_le _

theorem L1272W_nonneg : ∀ i, 0 ≤ (L1272Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1272Wq i).toQ := by fin_cases i <;> norm_num [L1272Wq, QR.toQ]
  exact h

theorem L1272Shape : L1272Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1272Hlo : ∀ i, ((L1272Lo i).toQ : ℝ) ≤ ((L1272Cq i).toQ : ℝ) := by
  intro i
  have h : (L1272Lo i).toQ ≤ (L1272Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1272Hhi : ∀ i, ((L1272Cq i).toQ : ℝ) ≤ ((L1272Hi i).toQ : ℝ) := by
  intro i
  have h : (L1272Cq i).toQ ≤ (L1272Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1272Hwlo : ∀ i, ((L1272Cq i).toQ : ℝ) - ((L1272Lo i).toQ : ℝ) ≤ ((L1272Wq i).toQ : ℝ) := by
  intro i
  have h : (L1272Cq i).toQ - (L1272Lo i).toQ ≤ (L1272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1272Hwhi : ∀ i, ((L1272Hi i).toQ : ℝ) - ((L1272Cq i).toQ : ℝ) ≤ ((L1272Wq i).toQ : ℝ) := by
  intro i
  have h : (L1272Hi i).toQ - (L1272Cq i).toQ ≤ (L1272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1272Ctx : NLCtx L1272Cert :=
  mkCtx L1272Cert L1272Hlo L1272Hhi L1272Hwlo L1272Hwhi

/-- **The packed terminal accepts `L1272`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1272Term : pCheckTerm L1272W L1272Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1272TermPos : ∀ x ∈ L1272Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1272Ctx) L1272W_le L1272W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1272Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1272Shape pshapes_len)
    L1272Shape hpos hfoldPS L1272Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1272Bank {x : Fin 6 → ℝ} (hx : x ∈ L1272Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1272TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1273 -/

def L1273Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1273Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1273Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1273Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1273Cert : NLICert6 := mkRad2Cert L1273Lo L1273Hi L1273Cq L1273Wq

def L1273W : Fin 6 → PInt := rad2W L1273Cert

theorem L1273W_le : ∀ i, (L1273Cert.wq i).toQ ≤ (L1273W i).toQ := rad2W_le _

theorem L1273W_nonneg : ∀ i, 0 ≤ (L1273Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1273Wq i).toQ := by fin_cases i <;> norm_num [L1273Wq, QR.toQ]
  exact h

theorem L1273Shape : L1273Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1273Hlo : ∀ i, ((L1273Lo i).toQ : ℝ) ≤ ((L1273Cq i).toQ : ℝ) := by
  intro i
  have h : (L1273Lo i).toQ ≤ (L1273Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1273Hhi : ∀ i, ((L1273Cq i).toQ : ℝ) ≤ ((L1273Hi i).toQ : ℝ) := by
  intro i
  have h : (L1273Cq i).toQ ≤ (L1273Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1273Hwlo : ∀ i, ((L1273Cq i).toQ : ℝ) - ((L1273Lo i).toQ : ℝ) ≤ ((L1273Wq i).toQ : ℝ) := by
  intro i
  have h : (L1273Cq i).toQ - (L1273Lo i).toQ ≤ (L1273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1273Hwhi : ∀ i, ((L1273Hi i).toQ : ℝ) - ((L1273Cq i).toQ : ℝ) ≤ ((L1273Wq i).toQ : ℝ) := by
  intro i
  have h : (L1273Hi i).toQ - (L1273Cq i).toQ ≤ (L1273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1273Ctx : NLCtx L1273Cert :=
  mkCtx L1273Cert L1273Hlo L1273Hhi L1273Hwlo L1273Hwhi

/-- **The packed terminal accepts `L1273`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1273Term : pCheckTerm L1273W L1273Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1273TermPos : ∀ x ∈ L1273Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1273Ctx) L1273W_le L1273W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1273Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1273Shape pshapes_len)
    L1273Shape hpos hfoldPS L1273Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1273Bank {x : Fin 6 → ℝ} (hx : x ∈ L1273Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1273TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1274 -/

def L1274Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1274Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1274Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1274Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1274Cert : NLICert6 := mkRad2Cert L1274Lo L1274Hi L1274Cq L1274Wq

def L1274W : Fin 6 → PInt := rad2W L1274Cert

theorem L1274W_le : ∀ i, (L1274Cert.wq i).toQ ≤ (L1274W i).toQ := rad2W_le _

theorem L1274W_nonneg : ∀ i, 0 ≤ (L1274Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1274Wq i).toQ := by fin_cases i <;> norm_num [L1274Wq, QR.toQ]
  exact h

theorem L1274Shape : L1274Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1274Hlo : ∀ i, ((L1274Lo i).toQ : ℝ) ≤ ((L1274Cq i).toQ : ℝ) := by
  intro i
  have h : (L1274Lo i).toQ ≤ (L1274Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1274Hhi : ∀ i, ((L1274Cq i).toQ : ℝ) ≤ ((L1274Hi i).toQ : ℝ) := by
  intro i
  have h : (L1274Cq i).toQ ≤ (L1274Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1274Hwlo : ∀ i, ((L1274Cq i).toQ : ℝ) - ((L1274Lo i).toQ : ℝ) ≤ ((L1274Wq i).toQ : ℝ) := by
  intro i
  have h : (L1274Cq i).toQ - (L1274Lo i).toQ ≤ (L1274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1274Hwhi : ∀ i, ((L1274Hi i).toQ : ℝ) - ((L1274Cq i).toQ : ℝ) ≤ ((L1274Wq i).toQ : ℝ) := by
  intro i
  have h : (L1274Hi i).toQ - (L1274Cq i).toQ ≤ (L1274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1274Ctx : NLCtx L1274Cert :=
  mkCtx L1274Cert L1274Hlo L1274Hhi L1274Hwlo L1274Hwhi

/-- **The packed terminal accepts `L1274`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1274Term : pCheckTerm L1274W L1274Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1274TermPos : ∀ x ∈ L1274Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1274Ctx) L1274W_le L1274W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1274Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1274Shape pshapes_len)
    L1274Shape hpos hfoldPS L1274Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1274Bank {x : Fin 6 → ℝ} (hx : x ∈ L1274Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1274TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1275 -/

def L1275Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1275Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1275Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1275Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1275Cert : NLICert6 := mkRad2Cert L1275Lo L1275Hi L1275Cq L1275Wq

def L1275W : Fin 6 → PInt := rad2W L1275Cert

theorem L1275W_le : ∀ i, (L1275Cert.wq i).toQ ≤ (L1275W i).toQ := rad2W_le _

theorem L1275W_nonneg : ∀ i, 0 ≤ (L1275Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1275Wq i).toQ := by fin_cases i <;> norm_num [L1275Wq, QR.toQ]
  exact h

theorem L1275Shape : L1275Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1275Hlo : ∀ i, ((L1275Lo i).toQ : ℝ) ≤ ((L1275Cq i).toQ : ℝ) := by
  intro i
  have h : (L1275Lo i).toQ ≤ (L1275Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1275Hhi : ∀ i, ((L1275Cq i).toQ : ℝ) ≤ ((L1275Hi i).toQ : ℝ) := by
  intro i
  have h : (L1275Cq i).toQ ≤ (L1275Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1275Hwlo : ∀ i, ((L1275Cq i).toQ : ℝ) - ((L1275Lo i).toQ : ℝ) ≤ ((L1275Wq i).toQ : ℝ) := by
  intro i
  have h : (L1275Cq i).toQ - (L1275Lo i).toQ ≤ (L1275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1275Hwhi : ∀ i, ((L1275Hi i).toQ : ℝ) - ((L1275Cq i).toQ : ℝ) ≤ ((L1275Wq i).toQ : ℝ) := by
  intro i
  have h : (L1275Hi i).toQ - (L1275Cq i).toQ ≤ (L1275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1275Ctx : NLCtx L1275Cert :=
  mkCtx L1275Cert L1275Hlo L1275Hhi L1275Hwlo L1275Hwhi

/-- **The packed terminal accepts `L1275`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1275Term : pCheckTerm L1275W L1275Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1275TermPos : ∀ x ∈ L1275Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1275Ctx) L1275W_le L1275W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1275Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1275Shape pshapes_len)
    L1275Shape hpos hfoldPS L1275Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1275Bank {x : Fin 6 → ℝ} (hx : x ∈ L1275Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1275TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1276 -/

def L1276Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1276Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1276Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1276Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1276Cert : NLICert6 := mkRad2Cert L1276Lo L1276Hi L1276Cq L1276Wq

def L1276W : Fin 6 → PInt := rad2W L1276Cert

theorem L1276W_le : ∀ i, (L1276Cert.wq i).toQ ≤ (L1276W i).toQ := rad2W_le _

theorem L1276W_nonneg : ∀ i, 0 ≤ (L1276Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1276Wq i).toQ := by fin_cases i <;> norm_num [L1276Wq, QR.toQ]
  exact h

theorem L1276Shape : L1276Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1276Hlo : ∀ i, ((L1276Lo i).toQ : ℝ) ≤ ((L1276Cq i).toQ : ℝ) := by
  intro i
  have h : (L1276Lo i).toQ ≤ (L1276Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1276Hhi : ∀ i, ((L1276Cq i).toQ : ℝ) ≤ ((L1276Hi i).toQ : ℝ) := by
  intro i
  have h : (L1276Cq i).toQ ≤ (L1276Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1276Hwlo : ∀ i, ((L1276Cq i).toQ : ℝ) - ((L1276Lo i).toQ : ℝ) ≤ ((L1276Wq i).toQ : ℝ) := by
  intro i
  have h : (L1276Cq i).toQ - (L1276Lo i).toQ ≤ (L1276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1276Hwhi : ∀ i, ((L1276Hi i).toQ : ℝ) - ((L1276Cq i).toQ : ℝ) ≤ ((L1276Wq i).toQ : ℝ) := by
  intro i
  have h : (L1276Hi i).toQ - (L1276Cq i).toQ ≤ (L1276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1276Ctx : NLCtx L1276Cert :=
  mkCtx L1276Cert L1276Hlo L1276Hhi L1276Hwlo L1276Hwhi

/-- **The packed terminal accepts `L1276`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1276Term : pCheckTerm L1276W L1276Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1276TermPos : ∀ x ∈ L1276Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1276Ctx) L1276W_le L1276W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1276Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1276Shape pshapes_len)
    L1276Shape hpos hfoldPS L1276Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1276Bank {x : Fin 6 → ℝ} (hx : x ∈ L1276Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1276TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1277 -/

def L1277Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1277Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1277Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1277Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1277Cert : NLICert6 := mkRad2Cert L1277Lo L1277Hi L1277Cq L1277Wq

def L1277W : Fin 6 → PInt := rad2W L1277Cert

theorem L1277W_le : ∀ i, (L1277Cert.wq i).toQ ≤ (L1277W i).toQ := rad2W_le _

theorem L1277W_nonneg : ∀ i, 0 ≤ (L1277Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1277Wq i).toQ := by fin_cases i <;> norm_num [L1277Wq, QR.toQ]
  exact h

theorem L1277Shape : L1277Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1277Hlo : ∀ i, ((L1277Lo i).toQ : ℝ) ≤ ((L1277Cq i).toQ : ℝ) := by
  intro i
  have h : (L1277Lo i).toQ ≤ (L1277Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1277Hhi : ∀ i, ((L1277Cq i).toQ : ℝ) ≤ ((L1277Hi i).toQ : ℝ) := by
  intro i
  have h : (L1277Cq i).toQ ≤ (L1277Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1277Hwlo : ∀ i, ((L1277Cq i).toQ : ℝ) - ((L1277Lo i).toQ : ℝ) ≤ ((L1277Wq i).toQ : ℝ) := by
  intro i
  have h : (L1277Cq i).toQ - (L1277Lo i).toQ ≤ (L1277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1277Hwhi : ∀ i, ((L1277Hi i).toQ : ℝ) - ((L1277Cq i).toQ : ℝ) ≤ ((L1277Wq i).toQ : ℝ) := by
  intro i
  have h : (L1277Hi i).toQ - (L1277Cq i).toQ ≤ (L1277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1277Ctx : NLCtx L1277Cert :=
  mkCtx L1277Cert L1277Hlo L1277Hhi L1277Hwlo L1277Hwhi

/-- **The packed terminal accepts `L1277`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1277Term : pCheckTerm L1277W L1277Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1277TermPos : ∀ x ∈ L1277Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1277Ctx) L1277W_le L1277W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1277Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1277Shape pshapes_len)
    L1277Shape hpos hfoldPS L1277Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1277Bank {x : Fin 6 → ℝ} (hx : x ∈ L1277Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1277TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1278 -/

def L1278Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1278Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1278Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1278Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1278Cert : NLICert6 := mkRad2Cert L1278Lo L1278Hi L1278Cq L1278Wq

def L1278W : Fin 6 → PInt := rad2W L1278Cert

theorem L1278W_le : ∀ i, (L1278Cert.wq i).toQ ≤ (L1278W i).toQ := rad2W_le _

theorem L1278W_nonneg : ∀ i, 0 ≤ (L1278Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1278Wq i).toQ := by fin_cases i <;> norm_num [L1278Wq, QR.toQ]
  exact h

theorem L1278Shape : L1278Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1278Hlo : ∀ i, ((L1278Lo i).toQ : ℝ) ≤ ((L1278Cq i).toQ : ℝ) := by
  intro i
  have h : (L1278Lo i).toQ ≤ (L1278Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1278Hhi : ∀ i, ((L1278Cq i).toQ : ℝ) ≤ ((L1278Hi i).toQ : ℝ) := by
  intro i
  have h : (L1278Cq i).toQ ≤ (L1278Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1278Hwlo : ∀ i, ((L1278Cq i).toQ : ℝ) - ((L1278Lo i).toQ : ℝ) ≤ ((L1278Wq i).toQ : ℝ) := by
  intro i
  have h : (L1278Cq i).toQ - (L1278Lo i).toQ ≤ (L1278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1278Hwhi : ∀ i, ((L1278Hi i).toQ : ℝ) - ((L1278Cq i).toQ : ℝ) ≤ ((L1278Wq i).toQ : ℝ) := by
  intro i
  have h : (L1278Hi i).toQ - (L1278Cq i).toQ ≤ (L1278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1278Ctx : NLCtx L1278Cert :=
  mkCtx L1278Cert L1278Hlo L1278Hhi L1278Hwlo L1278Hwhi

/-- **The packed terminal accepts `L1278`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1278Term : pCheckTerm L1278W L1278Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1278TermPos : ∀ x ∈ L1278Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1278Ctx) L1278W_le L1278W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1278Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1278Shape pshapes_len)
    L1278Shape hpos hfoldPS L1278Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1278Bank {x : Fin 6 → ℝ} (hx : x ∈ L1278Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1278TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1279 -/

def L1279Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1279Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1279Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1279Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1279Cert : NLICert6 := mkRad2Cert L1279Lo L1279Hi L1279Cq L1279Wq

def L1279W : Fin 6 → PInt := rad2W L1279Cert

theorem L1279W_le : ∀ i, (L1279Cert.wq i).toQ ≤ (L1279W i).toQ := rad2W_le _

theorem L1279W_nonneg : ∀ i, 0 ≤ (L1279Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1279Wq i).toQ := by fin_cases i <;> norm_num [L1279Wq, QR.toQ]
  exact h

theorem L1279Shape : L1279Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1279Hlo : ∀ i, ((L1279Lo i).toQ : ℝ) ≤ ((L1279Cq i).toQ : ℝ) := by
  intro i
  have h : (L1279Lo i).toQ ≤ (L1279Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1279Hhi : ∀ i, ((L1279Cq i).toQ : ℝ) ≤ ((L1279Hi i).toQ : ℝ) := by
  intro i
  have h : (L1279Cq i).toQ ≤ (L1279Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1279Hwlo : ∀ i, ((L1279Cq i).toQ : ℝ) - ((L1279Lo i).toQ : ℝ) ≤ ((L1279Wq i).toQ : ℝ) := by
  intro i
  have h : (L1279Cq i).toQ - (L1279Lo i).toQ ≤ (L1279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1279Hwhi : ∀ i, ((L1279Hi i).toQ : ℝ) - ((L1279Cq i).toQ : ℝ) ≤ ((L1279Wq i).toQ : ℝ) := by
  intro i
  have h : (L1279Hi i).toQ - (L1279Cq i).toQ ≤ (L1279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1279Ctx : NLCtx L1279Cert :=
  mkCtx L1279Cert L1279Hlo L1279Hhi L1279Hwlo L1279Hwhi

/-- **The packed terminal accepts `L1279`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1279Term : pCheckTerm L1279W L1279Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1279TermPos : ∀ x ∈ L1279Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1279Ctx) L1279W_le L1279W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1279Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1279Shape pshapes_len)
    L1279Shape hpos hfoldPS L1279Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1279Bank {x : Fin 6 → ℝ} (hx : x ∈ L1279Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1279TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
