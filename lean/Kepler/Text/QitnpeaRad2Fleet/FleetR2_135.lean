/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_135 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2160 -/

def L2160Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2160Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2160Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2160Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2160Cert : NLICert6 := mkRad2Cert L2160Lo L2160Hi L2160Cq L2160Wq

def L2160W : Fin 6 → PInt := rad2W L2160Cert

theorem L2160W_le : ∀ i, (L2160Cert.wq i).toQ ≤ (L2160W i).toQ := rad2W_le _

theorem L2160W_nonneg : ∀ i, 0 ≤ (L2160Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2160Wq i).toQ := by fin_cases i <;> norm_num [L2160Wq, QR.toQ]
  exact h

theorem L2160Shape : L2160Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2160Hlo : ∀ i, ((L2160Lo i).toQ : ℝ) ≤ ((L2160Cq i).toQ : ℝ) := by
  intro i
  have h : (L2160Lo i).toQ ≤ (L2160Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2160Hhi : ∀ i, ((L2160Cq i).toQ : ℝ) ≤ ((L2160Hi i).toQ : ℝ) := by
  intro i
  have h : (L2160Cq i).toQ ≤ (L2160Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2160Hwlo : ∀ i, ((L2160Cq i).toQ : ℝ) - ((L2160Lo i).toQ : ℝ) ≤ ((L2160Wq i).toQ : ℝ) := by
  intro i
  have h : (L2160Cq i).toQ - (L2160Lo i).toQ ≤ (L2160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2160Hwhi : ∀ i, ((L2160Hi i).toQ : ℝ) - ((L2160Cq i).toQ : ℝ) ≤ ((L2160Wq i).toQ : ℝ) := by
  intro i
  have h : (L2160Hi i).toQ - (L2160Cq i).toQ ≤ (L2160Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2160Ctx : NLCtx L2160Cert :=
  mkCtx L2160Cert L2160Hlo L2160Hhi L2160Hwlo L2160Hwhi

/-- **The packed terminal accepts `L2160`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2160Term : pCheckTerm L2160W L2160Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2160TermPos : ∀ x ∈ L2160Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2160Ctx) L2160W_le L2160W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2160Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2160Shape pshapes_len)
    L2160Shape hpos hfoldPS L2160Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2160Bank {x : Fin 6 → ℝ} (hx : x ∈ L2160Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2160TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2161 -/

def L2161Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2161Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2161Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2161Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2161Cert : NLICert6 := mkRad2Cert L2161Lo L2161Hi L2161Cq L2161Wq

def L2161W : Fin 6 → PInt := rad2W L2161Cert

theorem L2161W_le : ∀ i, (L2161Cert.wq i).toQ ≤ (L2161W i).toQ := rad2W_le _

theorem L2161W_nonneg : ∀ i, 0 ≤ (L2161Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2161Wq i).toQ := by fin_cases i <;> norm_num [L2161Wq, QR.toQ]
  exact h

theorem L2161Shape : L2161Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2161Hlo : ∀ i, ((L2161Lo i).toQ : ℝ) ≤ ((L2161Cq i).toQ : ℝ) := by
  intro i
  have h : (L2161Lo i).toQ ≤ (L2161Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2161Hhi : ∀ i, ((L2161Cq i).toQ : ℝ) ≤ ((L2161Hi i).toQ : ℝ) := by
  intro i
  have h : (L2161Cq i).toQ ≤ (L2161Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2161Hwlo : ∀ i, ((L2161Cq i).toQ : ℝ) - ((L2161Lo i).toQ : ℝ) ≤ ((L2161Wq i).toQ : ℝ) := by
  intro i
  have h : (L2161Cq i).toQ - (L2161Lo i).toQ ≤ (L2161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2161Hwhi : ∀ i, ((L2161Hi i).toQ : ℝ) - ((L2161Cq i).toQ : ℝ) ≤ ((L2161Wq i).toQ : ℝ) := by
  intro i
  have h : (L2161Hi i).toQ - (L2161Cq i).toQ ≤ (L2161Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2161Ctx : NLCtx L2161Cert :=
  mkCtx L2161Cert L2161Hlo L2161Hhi L2161Hwlo L2161Hwhi

/-- **The packed terminal accepts `L2161`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2161Term : pCheckTerm L2161W L2161Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2161TermPos : ∀ x ∈ L2161Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2161Ctx) L2161W_le L2161W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2161Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2161Shape pshapes_len)
    L2161Shape hpos hfoldPS L2161Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2161Bank {x : Fin 6 → ℝ} (hx : x ∈ L2161Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2161TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2162 -/

def L2162Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2162Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2162Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2162Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2162Cert : NLICert6 := mkRad2Cert L2162Lo L2162Hi L2162Cq L2162Wq

def L2162W : Fin 6 → PInt := rad2W L2162Cert

theorem L2162W_le : ∀ i, (L2162Cert.wq i).toQ ≤ (L2162W i).toQ := rad2W_le _

theorem L2162W_nonneg : ∀ i, 0 ≤ (L2162Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2162Wq i).toQ := by fin_cases i <;> norm_num [L2162Wq, QR.toQ]
  exact h

theorem L2162Shape : L2162Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2162Hlo : ∀ i, ((L2162Lo i).toQ : ℝ) ≤ ((L2162Cq i).toQ : ℝ) := by
  intro i
  have h : (L2162Lo i).toQ ≤ (L2162Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2162Hhi : ∀ i, ((L2162Cq i).toQ : ℝ) ≤ ((L2162Hi i).toQ : ℝ) := by
  intro i
  have h : (L2162Cq i).toQ ≤ (L2162Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2162Hwlo : ∀ i, ((L2162Cq i).toQ : ℝ) - ((L2162Lo i).toQ : ℝ) ≤ ((L2162Wq i).toQ : ℝ) := by
  intro i
  have h : (L2162Cq i).toQ - (L2162Lo i).toQ ≤ (L2162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2162Hwhi : ∀ i, ((L2162Hi i).toQ : ℝ) - ((L2162Cq i).toQ : ℝ) ≤ ((L2162Wq i).toQ : ℝ) := by
  intro i
  have h : (L2162Hi i).toQ - (L2162Cq i).toQ ≤ (L2162Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2162Ctx : NLCtx L2162Cert :=
  mkCtx L2162Cert L2162Hlo L2162Hhi L2162Hwlo L2162Hwhi

/-- **The packed terminal accepts `L2162`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2162Term : pCheckTerm L2162W L2162Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2162TermPos : ∀ x ∈ L2162Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2162Ctx) L2162W_le L2162W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2162Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2162Shape pshapes_len)
    L2162Shape hpos hfoldPS L2162Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2162Bank {x : Fin 6 → ℝ} (hx : x ∈ L2162Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2162TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2163 -/

def L2163Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2163Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2163Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2163Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2163Cert : NLICert6 := mkRad2Cert L2163Lo L2163Hi L2163Cq L2163Wq

def L2163W : Fin 6 → PInt := rad2W L2163Cert

theorem L2163W_le : ∀ i, (L2163Cert.wq i).toQ ≤ (L2163W i).toQ := rad2W_le _

theorem L2163W_nonneg : ∀ i, 0 ≤ (L2163Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2163Wq i).toQ := by fin_cases i <;> norm_num [L2163Wq, QR.toQ]
  exact h

theorem L2163Shape : L2163Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2163Hlo : ∀ i, ((L2163Lo i).toQ : ℝ) ≤ ((L2163Cq i).toQ : ℝ) := by
  intro i
  have h : (L2163Lo i).toQ ≤ (L2163Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2163Hhi : ∀ i, ((L2163Cq i).toQ : ℝ) ≤ ((L2163Hi i).toQ : ℝ) := by
  intro i
  have h : (L2163Cq i).toQ ≤ (L2163Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2163Hwlo : ∀ i, ((L2163Cq i).toQ : ℝ) - ((L2163Lo i).toQ : ℝ) ≤ ((L2163Wq i).toQ : ℝ) := by
  intro i
  have h : (L2163Cq i).toQ - (L2163Lo i).toQ ≤ (L2163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2163Hwhi : ∀ i, ((L2163Hi i).toQ : ℝ) - ((L2163Cq i).toQ : ℝ) ≤ ((L2163Wq i).toQ : ℝ) := by
  intro i
  have h : (L2163Hi i).toQ - (L2163Cq i).toQ ≤ (L2163Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2163Ctx : NLCtx L2163Cert :=
  mkCtx L2163Cert L2163Hlo L2163Hhi L2163Hwlo L2163Hwhi

/-- **The packed terminal accepts `L2163`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2163Term : pCheckTerm L2163W L2163Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2163TermPos : ∀ x ∈ L2163Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2163Ctx) L2163W_le L2163W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2163Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2163Shape pshapes_len)
    L2163Shape hpos hfoldPS L2163Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2163Bank {x : Fin 6 → ℝ} (hx : x ∈ L2163Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2163TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2164 -/

def L2164Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2164Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2164Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2164Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2164Cert : NLICert6 := mkRad2Cert L2164Lo L2164Hi L2164Cq L2164Wq

def L2164W : Fin 6 → PInt := rad2W L2164Cert

theorem L2164W_le : ∀ i, (L2164Cert.wq i).toQ ≤ (L2164W i).toQ := rad2W_le _

theorem L2164W_nonneg : ∀ i, 0 ≤ (L2164Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2164Wq i).toQ := by fin_cases i <;> norm_num [L2164Wq, QR.toQ]
  exact h

theorem L2164Shape : L2164Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2164Hlo : ∀ i, ((L2164Lo i).toQ : ℝ) ≤ ((L2164Cq i).toQ : ℝ) := by
  intro i
  have h : (L2164Lo i).toQ ≤ (L2164Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2164Hhi : ∀ i, ((L2164Cq i).toQ : ℝ) ≤ ((L2164Hi i).toQ : ℝ) := by
  intro i
  have h : (L2164Cq i).toQ ≤ (L2164Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2164Hwlo : ∀ i, ((L2164Cq i).toQ : ℝ) - ((L2164Lo i).toQ : ℝ) ≤ ((L2164Wq i).toQ : ℝ) := by
  intro i
  have h : (L2164Cq i).toQ - (L2164Lo i).toQ ≤ (L2164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2164Hwhi : ∀ i, ((L2164Hi i).toQ : ℝ) - ((L2164Cq i).toQ : ℝ) ≤ ((L2164Wq i).toQ : ℝ) := by
  intro i
  have h : (L2164Hi i).toQ - (L2164Cq i).toQ ≤ (L2164Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2164Ctx : NLCtx L2164Cert :=
  mkCtx L2164Cert L2164Hlo L2164Hhi L2164Hwlo L2164Hwhi

/-- **The packed terminal accepts `L2164`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2164Term : pCheckTerm L2164W L2164Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2164TermPos : ∀ x ∈ L2164Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2164Ctx) L2164W_le L2164W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2164Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2164Shape pshapes_len)
    L2164Shape hpos hfoldPS L2164Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2164Bank {x : Fin 6 → ℝ} (hx : x ∈ L2164Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2164TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2165 -/

def L2165Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2165Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2165Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2165Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2165Cert : NLICert6 := mkRad2Cert L2165Lo L2165Hi L2165Cq L2165Wq

def L2165W : Fin 6 → PInt := rad2W L2165Cert

theorem L2165W_le : ∀ i, (L2165Cert.wq i).toQ ≤ (L2165W i).toQ := rad2W_le _

theorem L2165W_nonneg : ∀ i, 0 ≤ (L2165Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2165Wq i).toQ := by fin_cases i <;> norm_num [L2165Wq, QR.toQ]
  exact h

theorem L2165Shape : L2165Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2165Hlo : ∀ i, ((L2165Lo i).toQ : ℝ) ≤ ((L2165Cq i).toQ : ℝ) := by
  intro i
  have h : (L2165Lo i).toQ ≤ (L2165Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2165Hhi : ∀ i, ((L2165Cq i).toQ : ℝ) ≤ ((L2165Hi i).toQ : ℝ) := by
  intro i
  have h : (L2165Cq i).toQ ≤ (L2165Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2165Hwlo : ∀ i, ((L2165Cq i).toQ : ℝ) - ((L2165Lo i).toQ : ℝ) ≤ ((L2165Wq i).toQ : ℝ) := by
  intro i
  have h : (L2165Cq i).toQ - (L2165Lo i).toQ ≤ (L2165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2165Hwhi : ∀ i, ((L2165Hi i).toQ : ℝ) - ((L2165Cq i).toQ : ℝ) ≤ ((L2165Wq i).toQ : ℝ) := by
  intro i
  have h : (L2165Hi i).toQ - (L2165Cq i).toQ ≤ (L2165Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2165Ctx : NLCtx L2165Cert :=
  mkCtx L2165Cert L2165Hlo L2165Hhi L2165Hwlo L2165Hwhi

/-- **The packed terminal accepts `L2165`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2165Term : pCheckTerm L2165W L2165Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2165TermPos : ∀ x ∈ L2165Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2165Ctx) L2165W_le L2165W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2165Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2165Shape pshapes_len)
    L2165Shape hpos hfoldPS L2165Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2165Bank {x : Fin 6 → ℝ} (hx : x ∈ L2165Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2165TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2166 -/

def L2166Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2166Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2166Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2166Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2166Cert : NLICert6 := mkRad2Cert L2166Lo L2166Hi L2166Cq L2166Wq

def L2166W : Fin 6 → PInt := rad2W L2166Cert

theorem L2166W_le : ∀ i, (L2166Cert.wq i).toQ ≤ (L2166W i).toQ := rad2W_le _

theorem L2166W_nonneg : ∀ i, 0 ≤ (L2166Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2166Wq i).toQ := by fin_cases i <;> norm_num [L2166Wq, QR.toQ]
  exact h

theorem L2166Shape : L2166Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2166Hlo : ∀ i, ((L2166Lo i).toQ : ℝ) ≤ ((L2166Cq i).toQ : ℝ) := by
  intro i
  have h : (L2166Lo i).toQ ≤ (L2166Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2166Hhi : ∀ i, ((L2166Cq i).toQ : ℝ) ≤ ((L2166Hi i).toQ : ℝ) := by
  intro i
  have h : (L2166Cq i).toQ ≤ (L2166Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2166Hwlo : ∀ i, ((L2166Cq i).toQ : ℝ) - ((L2166Lo i).toQ : ℝ) ≤ ((L2166Wq i).toQ : ℝ) := by
  intro i
  have h : (L2166Cq i).toQ - (L2166Lo i).toQ ≤ (L2166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2166Hwhi : ∀ i, ((L2166Hi i).toQ : ℝ) - ((L2166Cq i).toQ : ℝ) ≤ ((L2166Wq i).toQ : ℝ) := by
  intro i
  have h : (L2166Hi i).toQ - (L2166Cq i).toQ ≤ (L2166Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2166Ctx : NLCtx L2166Cert :=
  mkCtx L2166Cert L2166Hlo L2166Hhi L2166Hwlo L2166Hwhi

/-- **The packed terminal accepts `L2166`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2166Term : pCheckTerm L2166W L2166Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2166TermPos : ∀ x ∈ L2166Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2166Ctx) L2166W_le L2166W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2166Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2166Shape pshapes_len)
    L2166Shape hpos hfoldPS L2166Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2166Bank {x : Fin 6 → ℝ} (hx : x ∈ L2166Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2166TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2167 -/

def L2167Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2167Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2167Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2167Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2167Cert : NLICert6 := mkRad2Cert L2167Lo L2167Hi L2167Cq L2167Wq

def L2167W : Fin 6 → PInt := rad2W L2167Cert

theorem L2167W_le : ∀ i, (L2167Cert.wq i).toQ ≤ (L2167W i).toQ := rad2W_le _

theorem L2167W_nonneg : ∀ i, 0 ≤ (L2167Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2167Wq i).toQ := by fin_cases i <;> norm_num [L2167Wq, QR.toQ]
  exact h

theorem L2167Shape : L2167Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2167Hlo : ∀ i, ((L2167Lo i).toQ : ℝ) ≤ ((L2167Cq i).toQ : ℝ) := by
  intro i
  have h : (L2167Lo i).toQ ≤ (L2167Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2167Hhi : ∀ i, ((L2167Cq i).toQ : ℝ) ≤ ((L2167Hi i).toQ : ℝ) := by
  intro i
  have h : (L2167Cq i).toQ ≤ (L2167Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2167Hwlo : ∀ i, ((L2167Cq i).toQ : ℝ) - ((L2167Lo i).toQ : ℝ) ≤ ((L2167Wq i).toQ : ℝ) := by
  intro i
  have h : (L2167Cq i).toQ - (L2167Lo i).toQ ≤ (L2167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2167Hwhi : ∀ i, ((L2167Hi i).toQ : ℝ) - ((L2167Cq i).toQ : ℝ) ≤ ((L2167Wq i).toQ : ℝ) := by
  intro i
  have h : (L2167Hi i).toQ - (L2167Cq i).toQ ≤ (L2167Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2167Ctx : NLCtx L2167Cert :=
  mkCtx L2167Cert L2167Hlo L2167Hhi L2167Hwlo L2167Hwhi

/-- **The packed terminal accepts `L2167`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2167Term : pCheckTerm L2167W L2167Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2167TermPos : ∀ x ∈ L2167Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2167Ctx) L2167W_le L2167W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2167Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2167Shape pshapes_len)
    L2167Shape hpos hfoldPS L2167Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2167Bank {x : Fin 6 → ℝ} (hx : x ∈ L2167Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2167TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2168 -/

def L2168Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2168Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2168Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2168Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2168Cert : NLICert6 := mkRad2Cert L2168Lo L2168Hi L2168Cq L2168Wq

def L2168W : Fin 6 → PInt := rad2W L2168Cert

theorem L2168W_le : ∀ i, (L2168Cert.wq i).toQ ≤ (L2168W i).toQ := rad2W_le _

theorem L2168W_nonneg : ∀ i, 0 ≤ (L2168Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2168Wq i).toQ := by fin_cases i <;> norm_num [L2168Wq, QR.toQ]
  exact h

theorem L2168Shape : L2168Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2168Hlo : ∀ i, ((L2168Lo i).toQ : ℝ) ≤ ((L2168Cq i).toQ : ℝ) := by
  intro i
  have h : (L2168Lo i).toQ ≤ (L2168Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2168Hhi : ∀ i, ((L2168Cq i).toQ : ℝ) ≤ ((L2168Hi i).toQ : ℝ) := by
  intro i
  have h : (L2168Cq i).toQ ≤ (L2168Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2168Hwlo : ∀ i, ((L2168Cq i).toQ : ℝ) - ((L2168Lo i).toQ : ℝ) ≤ ((L2168Wq i).toQ : ℝ) := by
  intro i
  have h : (L2168Cq i).toQ - (L2168Lo i).toQ ≤ (L2168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2168Hwhi : ∀ i, ((L2168Hi i).toQ : ℝ) - ((L2168Cq i).toQ : ℝ) ≤ ((L2168Wq i).toQ : ℝ) := by
  intro i
  have h : (L2168Hi i).toQ - (L2168Cq i).toQ ≤ (L2168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2168Ctx : NLCtx L2168Cert :=
  mkCtx L2168Cert L2168Hlo L2168Hhi L2168Hwlo L2168Hwhi

/-- **The packed terminal accepts `L2168`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2168Term : pCheckTerm L2168W L2168Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2168TermPos : ∀ x ∈ L2168Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2168Ctx) L2168W_le L2168W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2168Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2168Shape pshapes_len)
    L2168Shape hpos hfoldPS L2168Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2168Bank {x : Fin 6 → ℝ} (hx : x ∈ L2168Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2168TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2169 -/

def L2169Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2169Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2169Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2169Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2169Cert : NLICert6 := mkRad2Cert L2169Lo L2169Hi L2169Cq L2169Wq

def L2169W : Fin 6 → PInt := rad2W L2169Cert

theorem L2169W_le : ∀ i, (L2169Cert.wq i).toQ ≤ (L2169W i).toQ := rad2W_le _

theorem L2169W_nonneg : ∀ i, 0 ≤ (L2169Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2169Wq i).toQ := by fin_cases i <;> norm_num [L2169Wq, QR.toQ]
  exact h

theorem L2169Shape : L2169Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2169Hlo : ∀ i, ((L2169Lo i).toQ : ℝ) ≤ ((L2169Cq i).toQ : ℝ) := by
  intro i
  have h : (L2169Lo i).toQ ≤ (L2169Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2169Hhi : ∀ i, ((L2169Cq i).toQ : ℝ) ≤ ((L2169Hi i).toQ : ℝ) := by
  intro i
  have h : (L2169Cq i).toQ ≤ (L2169Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2169Hwlo : ∀ i, ((L2169Cq i).toQ : ℝ) - ((L2169Lo i).toQ : ℝ) ≤ ((L2169Wq i).toQ : ℝ) := by
  intro i
  have h : (L2169Cq i).toQ - (L2169Lo i).toQ ≤ (L2169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2169Hwhi : ∀ i, ((L2169Hi i).toQ : ℝ) - ((L2169Cq i).toQ : ℝ) ≤ ((L2169Wq i).toQ : ℝ) := by
  intro i
  have h : (L2169Hi i).toQ - (L2169Cq i).toQ ≤ (L2169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2169Ctx : NLCtx L2169Cert :=
  mkCtx L2169Cert L2169Hlo L2169Hhi L2169Hwlo L2169Hwhi

/-- **The packed terminal accepts `L2169`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2169Term : pCheckTerm L2169W L2169Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2169TermPos : ∀ x ∈ L2169Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2169Ctx) L2169W_le L2169W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2169Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2169Shape pshapes_len)
    L2169Shape hpos hfoldPS L2169Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2169Bank {x : Fin 6 → ℝ} (hx : x ∈ L2169Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2169TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2170 -/

def L2170Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2170Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2170Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2170Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2170Cert : NLICert6 := mkRad2Cert L2170Lo L2170Hi L2170Cq L2170Wq

def L2170W : Fin 6 → PInt := rad2W L2170Cert

theorem L2170W_le : ∀ i, (L2170Cert.wq i).toQ ≤ (L2170W i).toQ := rad2W_le _

theorem L2170W_nonneg : ∀ i, 0 ≤ (L2170Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2170Wq i).toQ := by fin_cases i <;> norm_num [L2170Wq, QR.toQ]
  exact h

theorem L2170Shape : L2170Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2170Hlo : ∀ i, ((L2170Lo i).toQ : ℝ) ≤ ((L2170Cq i).toQ : ℝ) := by
  intro i
  have h : (L2170Lo i).toQ ≤ (L2170Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2170Hhi : ∀ i, ((L2170Cq i).toQ : ℝ) ≤ ((L2170Hi i).toQ : ℝ) := by
  intro i
  have h : (L2170Cq i).toQ ≤ (L2170Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2170Hwlo : ∀ i, ((L2170Cq i).toQ : ℝ) - ((L2170Lo i).toQ : ℝ) ≤ ((L2170Wq i).toQ : ℝ) := by
  intro i
  have h : (L2170Cq i).toQ - (L2170Lo i).toQ ≤ (L2170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2170Hwhi : ∀ i, ((L2170Hi i).toQ : ℝ) - ((L2170Cq i).toQ : ℝ) ≤ ((L2170Wq i).toQ : ℝ) := by
  intro i
  have h : (L2170Hi i).toQ - (L2170Cq i).toQ ≤ (L2170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2170Ctx : NLCtx L2170Cert :=
  mkCtx L2170Cert L2170Hlo L2170Hhi L2170Hwlo L2170Hwhi

/-- **The packed terminal accepts `L2170`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2170Term : pCheckTerm L2170W L2170Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2170TermPos : ∀ x ∈ L2170Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2170Ctx) L2170W_le L2170W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2170Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2170Shape pshapes_len)
    L2170Shape hpos hfoldPS L2170Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2170Bank {x : Fin 6 → ℝ} (hx : x ∈ L2170Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2170TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2171 -/

def L2171Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2171Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2171Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2171Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2171Cert : NLICert6 := mkRad2Cert L2171Lo L2171Hi L2171Cq L2171Wq

def L2171W : Fin 6 → PInt := rad2W L2171Cert

theorem L2171W_le : ∀ i, (L2171Cert.wq i).toQ ≤ (L2171W i).toQ := rad2W_le _

theorem L2171W_nonneg : ∀ i, 0 ≤ (L2171Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2171Wq i).toQ := by fin_cases i <;> norm_num [L2171Wq, QR.toQ]
  exact h

theorem L2171Shape : L2171Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2171Hlo : ∀ i, ((L2171Lo i).toQ : ℝ) ≤ ((L2171Cq i).toQ : ℝ) := by
  intro i
  have h : (L2171Lo i).toQ ≤ (L2171Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2171Hhi : ∀ i, ((L2171Cq i).toQ : ℝ) ≤ ((L2171Hi i).toQ : ℝ) := by
  intro i
  have h : (L2171Cq i).toQ ≤ (L2171Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2171Hwlo : ∀ i, ((L2171Cq i).toQ : ℝ) - ((L2171Lo i).toQ : ℝ) ≤ ((L2171Wq i).toQ : ℝ) := by
  intro i
  have h : (L2171Cq i).toQ - (L2171Lo i).toQ ≤ (L2171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2171Hwhi : ∀ i, ((L2171Hi i).toQ : ℝ) - ((L2171Cq i).toQ : ℝ) ≤ ((L2171Wq i).toQ : ℝ) := by
  intro i
  have h : (L2171Hi i).toQ - (L2171Cq i).toQ ≤ (L2171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2171Ctx : NLCtx L2171Cert :=
  mkCtx L2171Cert L2171Hlo L2171Hhi L2171Hwlo L2171Hwhi

/-- **The packed terminal accepts `L2171`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2171Term : pCheckTerm L2171W L2171Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2171TermPos : ∀ x ∈ L2171Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2171Ctx) L2171W_le L2171W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2171Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2171Shape pshapes_len)
    L2171Shape hpos hfoldPS L2171Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2171Bank {x : Fin 6 → ℝ} (hx : x ∈ L2171Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2171TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2172 -/

def L2172Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2172Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2172Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2172Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2172Cert : NLICert6 := mkRad2Cert L2172Lo L2172Hi L2172Cq L2172Wq

def L2172W : Fin 6 → PInt := rad2W L2172Cert

theorem L2172W_le : ∀ i, (L2172Cert.wq i).toQ ≤ (L2172W i).toQ := rad2W_le _

theorem L2172W_nonneg : ∀ i, 0 ≤ (L2172Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2172Wq i).toQ := by fin_cases i <;> norm_num [L2172Wq, QR.toQ]
  exact h

theorem L2172Shape : L2172Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2172Hlo : ∀ i, ((L2172Lo i).toQ : ℝ) ≤ ((L2172Cq i).toQ : ℝ) := by
  intro i
  have h : (L2172Lo i).toQ ≤ (L2172Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2172Hhi : ∀ i, ((L2172Cq i).toQ : ℝ) ≤ ((L2172Hi i).toQ : ℝ) := by
  intro i
  have h : (L2172Cq i).toQ ≤ (L2172Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2172Hwlo : ∀ i, ((L2172Cq i).toQ : ℝ) - ((L2172Lo i).toQ : ℝ) ≤ ((L2172Wq i).toQ : ℝ) := by
  intro i
  have h : (L2172Cq i).toQ - (L2172Lo i).toQ ≤ (L2172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2172Hwhi : ∀ i, ((L2172Hi i).toQ : ℝ) - ((L2172Cq i).toQ : ℝ) ≤ ((L2172Wq i).toQ : ℝ) := by
  intro i
  have h : (L2172Hi i).toQ - (L2172Cq i).toQ ≤ (L2172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2172Ctx : NLCtx L2172Cert :=
  mkCtx L2172Cert L2172Hlo L2172Hhi L2172Hwlo L2172Hwhi

/-- **The packed terminal accepts `L2172`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2172Term : pCheckTerm L2172W L2172Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2172TermPos : ∀ x ∈ L2172Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2172Ctx) L2172W_le L2172W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2172Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2172Shape pshapes_len)
    L2172Shape hpos hfoldPS L2172Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2172Bank {x : Fin 6 → ℝ} (hx : x ∈ L2172Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2172TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2173 -/

def L2173Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2173Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2173Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2173Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2173Cert : NLICert6 := mkRad2Cert L2173Lo L2173Hi L2173Cq L2173Wq

def L2173W : Fin 6 → PInt := rad2W L2173Cert

theorem L2173W_le : ∀ i, (L2173Cert.wq i).toQ ≤ (L2173W i).toQ := rad2W_le _

theorem L2173W_nonneg : ∀ i, 0 ≤ (L2173Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2173Wq i).toQ := by fin_cases i <;> norm_num [L2173Wq, QR.toQ]
  exact h

theorem L2173Shape : L2173Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2173Hlo : ∀ i, ((L2173Lo i).toQ : ℝ) ≤ ((L2173Cq i).toQ : ℝ) := by
  intro i
  have h : (L2173Lo i).toQ ≤ (L2173Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2173Hhi : ∀ i, ((L2173Cq i).toQ : ℝ) ≤ ((L2173Hi i).toQ : ℝ) := by
  intro i
  have h : (L2173Cq i).toQ ≤ (L2173Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2173Hwlo : ∀ i, ((L2173Cq i).toQ : ℝ) - ((L2173Lo i).toQ : ℝ) ≤ ((L2173Wq i).toQ : ℝ) := by
  intro i
  have h : (L2173Cq i).toQ - (L2173Lo i).toQ ≤ (L2173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2173Hwhi : ∀ i, ((L2173Hi i).toQ : ℝ) - ((L2173Cq i).toQ : ℝ) ≤ ((L2173Wq i).toQ : ℝ) := by
  intro i
  have h : (L2173Hi i).toQ - (L2173Cq i).toQ ≤ (L2173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2173Ctx : NLCtx L2173Cert :=
  mkCtx L2173Cert L2173Hlo L2173Hhi L2173Hwlo L2173Hwhi

/-- **The packed terminal accepts `L2173`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2173Term : pCheckTerm L2173W L2173Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2173TermPos : ∀ x ∈ L2173Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2173Ctx) L2173W_le L2173W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2173Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2173Shape pshapes_len)
    L2173Shape hpos hfoldPS L2173Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2173Bank {x : Fin 6 → ℝ} (hx : x ∈ L2173Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2173TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2174 -/

def L2174Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2174Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2174Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2174Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2174Cert : NLICert6 := mkRad2Cert L2174Lo L2174Hi L2174Cq L2174Wq

def L2174W : Fin 6 → PInt := rad2W L2174Cert

theorem L2174W_le : ∀ i, (L2174Cert.wq i).toQ ≤ (L2174W i).toQ := rad2W_le _

theorem L2174W_nonneg : ∀ i, 0 ≤ (L2174Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2174Wq i).toQ := by fin_cases i <;> norm_num [L2174Wq, QR.toQ]
  exact h

theorem L2174Shape : L2174Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2174Hlo : ∀ i, ((L2174Lo i).toQ : ℝ) ≤ ((L2174Cq i).toQ : ℝ) := by
  intro i
  have h : (L2174Lo i).toQ ≤ (L2174Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2174Hhi : ∀ i, ((L2174Cq i).toQ : ℝ) ≤ ((L2174Hi i).toQ : ℝ) := by
  intro i
  have h : (L2174Cq i).toQ ≤ (L2174Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2174Hwlo : ∀ i, ((L2174Cq i).toQ : ℝ) - ((L2174Lo i).toQ : ℝ) ≤ ((L2174Wq i).toQ : ℝ) := by
  intro i
  have h : (L2174Cq i).toQ - (L2174Lo i).toQ ≤ (L2174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2174Hwhi : ∀ i, ((L2174Hi i).toQ : ℝ) - ((L2174Cq i).toQ : ℝ) ≤ ((L2174Wq i).toQ : ℝ) := by
  intro i
  have h : (L2174Hi i).toQ - (L2174Cq i).toQ ≤ (L2174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2174Ctx : NLCtx L2174Cert :=
  mkCtx L2174Cert L2174Hlo L2174Hhi L2174Hwlo L2174Hwhi

/-- **The packed terminal accepts `L2174`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2174Term : pCheckTerm L2174W L2174Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2174TermPos : ∀ x ∈ L2174Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2174Ctx) L2174W_le L2174W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2174Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2174Shape pshapes_len)
    L2174Shape hpos hfoldPS L2174Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2174Bank {x : Fin 6 → ℝ} (hx : x ∈ L2174Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2174TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2175 -/

def L2175Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2175Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2175Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2175Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2175Cert : NLICert6 := mkRad2Cert L2175Lo L2175Hi L2175Cq L2175Wq

def L2175W : Fin 6 → PInt := rad2W L2175Cert

theorem L2175W_le : ∀ i, (L2175Cert.wq i).toQ ≤ (L2175W i).toQ := rad2W_le _

theorem L2175W_nonneg : ∀ i, 0 ≤ (L2175Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2175Wq i).toQ := by fin_cases i <;> norm_num [L2175Wq, QR.toQ]
  exact h

theorem L2175Shape : L2175Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2175Hlo : ∀ i, ((L2175Lo i).toQ : ℝ) ≤ ((L2175Cq i).toQ : ℝ) := by
  intro i
  have h : (L2175Lo i).toQ ≤ (L2175Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2175Hhi : ∀ i, ((L2175Cq i).toQ : ℝ) ≤ ((L2175Hi i).toQ : ℝ) := by
  intro i
  have h : (L2175Cq i).toQ ≤ (L2175Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2175Hwlo : ∀ i, ((L2175Cq i).toQ : ℝ) - ((L2175Lo i).toQ : ℝ) ≤ ((L2175Wq i).toQ : ℝ) := by
  intro i
  have h : (L2175Cq i).toQ - (L2175Lo i).toQ ≤ (L2175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2175Hwhi : ∀ i, ((L2175Hi i).toQ : ℝ) - ((L2175Cq i).toQ : ℝ) ≤ ((L2175Wq i).toQ : ℝ) := by
  intro i
  have h : (L2175Hi i).toQ - (L2175Cq i).toQ ≤ (L2175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2175Ctx : NLCtx L2175Cert :=
  mkCtx L2175Cert L2175Hlo L2175Hhi L2175Hwlo L2175Hwhi

/-- **The packed terminal accepts `L2175`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2175Term : pCheckTerm L2175W L2175Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2175TermPos : ∀ x ∈ L2175Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2175Ctx) L2175W_le L2175W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2175Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2175Shape pshapes_len)
    L2175Shape hpos hfoldPS L2175Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2175Bank {x : Fin 6 → ℝ} (hx : x ∈ L2175Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2175TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
