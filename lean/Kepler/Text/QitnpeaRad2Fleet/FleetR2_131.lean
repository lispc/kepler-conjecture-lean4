/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_131 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2096 -/

def L2096Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2096Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2096Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2096Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2096Cert : NLICert6 := mkRad2Cert L2096Lo L2096Hi L2096Cq L2096Wq

def L2096W : Fin 6 → PInt := rad2W L2096Cert

theorem L2096W_le : ∀ i, (L2096Cert.wq i).toQ ≤ (L2096W i).toQ := rad2W_le _

theorem L2096W_nonneg : ∀ i, 0 ≤ (L2096Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2096Wq i).toQ := by fin_cases i <;> norm_num [L2096Wq, QR.toQ]
  exact h

theorem L2096Shape : L2096Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2096Hlo : ∀ i, ((L2096Lo i).toQ : ℝ) ≤ ((L2096Cq i).toQ : ℝ) := by
  intro i
  have h : (L2096Lo i).toQ ≤ (L2096Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2096Hhi : ∀ i, ((L2096Cq i).toQ : ℝ) ≤ ((L2096Hi i).toQ : ℝ) := by
  intro i
  have h : (L2096Cq i).toQ ≤ (L2096Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2096Hwlo : ∀ i, ((L2096Cq i).toQ : ℝ) - ((L2096Lo i).toQ : ℝ) ≤ ((L2096Wq i).toQ : ℝ) := by
  intro i
  have h : (L2096Cq i).toQ - (L2096Lo i).toQ ≤ (L2096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2096Hwhi : ∀ i, ((L2096Hi i).toQ : ℝ) - ((L2096Cq i).toQ : ℝ) ≤ ((L2096Wq i).toQ : ℝ) := by
  intro i
  have h : (L2096Hi i).toQ - (L2096Cq i).toQ ≤ (L2096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2096Ctx : NLCtx L2096Cert :=
  mkCtx L2096Cert L2096Hlo L2096Hhi L2096Hwlo L2096Hwhi

/-- **The packed terminal accepts `L2096`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2096Term : pCheckTerm L2096W L2096Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2096TermPos : ∀ x ∈ L2096Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2096Ctx) L2096W_le L2096W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2096Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2096Shape pshapes_len)
    L2096Shape hpos hfoldPS L2096Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2096Bank {x : Fin 6 → ℝ} (hx : x ∈ L2096Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2096TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2097 -/

def L2097Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2097Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2097Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2097Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2097Cert : NLICert6 := mkRad2Cert L2097Lo L2097Hi L2097Cq L2097Wq

def L2097W : Fin 6 → PInt := rad2W L2097Cert

theorem L2097W_le : ∀ i, (L2097Cert.wq i).toQ ≤ (L2097W i).toQ := rad2W_le _

theorem L2097W_nonneg : ∀ i, 0 ≤ (L2097Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2097Wq i).toQ := by fin_cases i <;> norm_num [L2097Wq, QR.toQ]
  exact h

theorem L2097Shape : L2097Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2097Hlo : ∀ i, ((L2097Lo i).toQ : ℝ) ≤ ((L2097Cq i).toQ : ℝ) := by
  intro i
  have h : (L2097Lo i).toQ ≤ (L2097Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2097Hhi : ∀ i, ((L2097Cq i).toQ : ℝ) ≤ ((L2097Hi i).toQ : ℝ) := by
  intro i
  have h : (L2097Cq i).toQ ≤ (L2097Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2097Hwlo : ∀ i, ((L2097Cq i).toQ : ℝ) - ((L2097Lo i).toQ : ℝ) ≤ ((L2097Wq i).toQ : ℝ) := by
  intro i
  have h : (L2097Cq i).toQ - (L2097Lo i).toQ ≤ (L2097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2097Hwhi : ∀ i, ((L2097Hi i).toQ : ℝ) - ((L2097Cq i).toQ : ℝ) ≤ ((L2097Wq i).toQ : ℝ) := by
  intro i
  have h : (L2097Hi i).toQ - (L2097Cq i).toQ ≤ (L2097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2097Ctx : NLCtx L2097Cert :=
  mkCtx L2097Cert L2097Hlo L2097Hhi L2097Hwlo L2097Hwhi

/-- **The packed terminal accepts `L2097`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2097Term : pCheckTerm L2097W L2097Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2097TermPos : ∀ x ∈ L2097Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2097Ctx) L2097W_le L2097W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2097Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2097Shape pshapes_len)
    L2097Shape hpos hfoldPS L2097Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2097Bank {x : Fin 6 → ℝ} (hx : x ∈ L2097Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2097TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2098 -/

def L2098Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2098Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2098Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2098Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2098Cert : NLICert6 := mkRad2Cert L2098Lo L2098Hi L2098Cq L2098Wq

def L2098W : Fin 6 → PInt := rad2W L2098Cert

theorem L2098W_le : ∀ i, (L2098Cert.wq i).toQ ≤ (L2098W i).toQ := rad2W_le _

theorem L2098W_nonneg : ∀ i, 0 ≤ (L2098Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2098Wq i).toQ := by fin_cases i <;> norm_num [L2098Wq, QR.toQ]
  exact h

theorem L2098Shape : L2098Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2098Hlo : ∀ i, ((L2098Lo i).toQ : ℝ) ≤ ((L2098Cq i).toQ : ℝ) := by
  intro i
  have h : (L2098Lo i).toQ ≤ (L2098Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2098Hhi : ∀ i, ((L2098Cq i).toQ : ℝ) ≤ ((L2098Hi i).toQ : ℝ) := by
  intro i
  have h : (L2098Cq i).toQ ≤ (L2098Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2098Hwlo : ∀ i, ((L2098Cq i).toQ : ℝ) - ((L2098Lo i).toQ : ℝ) ≤ ((L2098Wq i).toQ : ℝ) := by
  intro i
  have h : (L2098Cq i).toQ - (L2098Lo i).toQ ≤ (L2098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2098Hwhi : ∀ i, ((L2098Hi i).toQ : ℝ) - ((L2098Cq i).toQ : ℝ) ≤ ((L2098Wq i).toQ : ℝ) := by
  intro i
  have h : (L2098Hi i).toQ - (L2098Cq i).toQ ≤ (L2098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2098Ctx : NLCtx L2098Cert :=
  mkCtx L2098Cert L2098Hlo L2098Hhi L2098Hwlo L2098Hwhi

/-- **The packed terminal accepts `L2098`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2098Term : pCheckTerm L2098W L2098Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2098TermPos : ∀ x ∈ L2098Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2098Ctx) L2098W_le L2098W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2098Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2098Shape pshapes_len)
    L2098Shape hpos hfoldPS L2098Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2098Bank {x : Fin 6 → ℝ} (hx : x ∈ L2098Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2098TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2099 -/

def L2099Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2099Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2099Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2099Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2099Cert : NLICert6 := mkRad2Cert L2099Lo L2099Hi L2099Cq L2099Wq

def L2099W : Fin 6 → PInt := rad2W L2099Cert

theorem L2099W_le : ∀ i, (L2099Cert.wq i).toQ ≤ (L2099W i).toQ := rad2W_le _

theorem L2099W_nonneg : ∀ i, 0 ≤ (L2099Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2099Wq i).toQ := by fin_cases i <;> norm_num [L2099Wq, QR.toQ]
  exact h

theorem L2099Shape : L2099Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2099Hlo : ∀ i, ((L2099Lo i).toQ : ℝ) ≤ ((L2099Cq i).toQ : ℝ) := by
  intro i
  have h : (L2099Lo i).toQ ≤ (L2099Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2099Hhi : ∀ i, ((L2099Cq i).toQ : ℝ) ≤ ((L2099Hi i).toQ : ℝ) := by
  intro i
  have h : (L2099Cq i).toQ ≤ (L2099Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2099Hwlo : ∀ i, ((L2099Cq i).toQ : ℝ) - ((L2099Lo i).toQ : ℝ) ≤ ((L2099Wq i).toQ : ℝ) := by
  intro i
  have h : (L2099Cq i).toQ - (L2099Lo i).toQ ≤ (L2099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2099Hwhi : ∀ i, ((L2099Hi i).toQ : ℝ) - ((L2099Cq i).toQ : ℝ) ≤ ((L2099Wq i).toQ : ℝ) := by
  intro i
  have h : (L2099Hi i).toQ - (L2099Cq i).toQ ≤ (L2099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2099Ctx : NLCtx L2099Cert :=
  mkCtx L2099Cert L2099Hlo L2099Hhi L2099Hwlo L2099Hwhi

/-- **The packed terminal accepts `L2099`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2099Term : pCheckTerm L2099W L2099Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2099TermPos : ∀ x ∈ L2099Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2099Ctx) L2099W_le L2099W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2099Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2099Shape pshapes_len)
    L2099Shape hpos hfoldPS L2099Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2099Bank {x : Fin 6 → ℝ} (hx : x ∈ L2099Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2099TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2100 -/

def L2100Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2100Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2100Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2100Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2100Cert : NLICert6 := mkRad2Cert L2100Lo L2100Hi L2100Cq L2100Wq

def L2100W : Fin 6 → PInt := rad2W L2100Cert

theorem L2100W_le : ∀ i, (L2100Cert.wq i).toQ ≤ (L2100W i).toQ := rad2W_le _

theorem L2100W_nonneg : ∀ i, 0 ≤ (L2100Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2100Wq i).toQ := by fin_cases i <;> norm_num [L2100Wq, QR.toQ]
  exact h

theorem L2100Shape : L2100Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2100Hlo : ∀ i, ((L2100Lo i).toQ : ℝ) ≤ ((L2100Cq i).toQ : ℝ) := by
  intro i
  have h : (L2100Lo i).toQ ≤ (L2100Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2100Hhi : ∀ i, ((L2100Cq i).toQ : ℝ) ≤ ((L2100Hi i).toQ : ℝ) := by
  intro i
  have h : (L2100Cq i).toQ ≤ (L2100Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2100Hwlo : ∀ i, ((L2100Cq i).toQ : ℝ) - ((L2100Lo i).toQ : ℝ) ≤ ((L2100Wq i).toQ : ℝ) := by
  intro i
  have h : (L2100Cq i).toQ - (L2100Lo i).toQ ≤ (L2100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2100Hwhi : ∀ i, ((L2100Hi i).toQ : ℝ) - ((L2100Cq i).toQ : ℝ) ≤ ((L2100Wq i).toQ : ℝ) := by
  intro i
  have h : (L2100Hi i).toQ - (L2100Cq i).toQ ≤ (L2100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2100Ctx : NLCtx L2100Cert :=
  mkCtx L2100Cert L2100Hlo L2100Hhi L2100Hwlo L2100Hwhi

/-- **The packed terminal accepts `L2100`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2100Term : pCheckTerm L2100W L2100Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2100TermPos : ∀ x ∈ L2100Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2100Ctx) L2100W_le L2100W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2100Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2100Shape pshapes_len)
    L2100Shape hpos hfoldPS L2100Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2100Bank {x : Fin 6 → ℝ} (hx : x ∈ L2100Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2100TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2101 -/

def L2101Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2101Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2101Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2101Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2101Cert : NLICert6 := mkRad2Cert L2101Lo L2101Hi L2101Cq L2101Wq

def L2101W : Fin 6 → PInt := rad2W L2101Cert

theorem L2101W_le : ∀ i, (L2101Cert.wq i).toQ ≤ (L2101W i).toQ := rad2W_le _

theorem L2101W_nonneg : ∀ i, 0 ≤ (L2101Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2101Wq i).toQ := by fin_cases i <;> norm_num [L2101Wq, QR.toQ]
  exact h

theorem L2101Shape : L2101Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2101Hlo : ∀ i, ((L2101Lo i).toQ : ℝ) ≤ ((L2101Cq i).toQ : ℝ) := by
  intro i
  have h : (L2101Lo i).toQ ≤ (L2101Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2101Hhi : ∀ i, ((L2101Cq i).toQ : ℝ) ≤ ((L2101Hi i).toQ : ℝ) := by
  intro i
  have h : (L2101Cq i).toQ ≤ (L2101Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2101Hwlo : ∀ i, ((L2101Cq i).toQ : ℝ) - ((L2101Lo i).toQ : ℝ) ≤ ((L2101Wq i).toQ : ℝ) := by
  intro i
  have h : (L2101Cq i).toQ - (L2101Lo i).toQ ≤ (L2101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2101Hwhi : ∀ i, ((L2101Hi i).toQ : ℝ) - ((L2101Cq i).toQ : ℝ) ≤ ((L2101Wq i).toQ : ℝ) := by
  intro i
  have h : (L2101Hi i).toQ - (L2101Cq i).toQ ≤ (L2101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2101Ctx : NLCtx L2101Cert :=
  mkCtx L2101Cert L2101Hlo L2101Hhi L2101Hwlo L2101Hwhi

/-- **The packed terminal accepts `L2101`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2101Term : pCheckTerm L2101W L2101Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2101TermPos : ∀ x ∈ L2101Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2101Ctx) L2101W_le L2101W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2101Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2101Shape pshapes_len)
    L2101Shape hpos hfoldPS L2101Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2101Bank {x : Fin 6 → ℝ} (hx : x ∈ L2101Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2101TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2102 -/

def L2102Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2102Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2102Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2102Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2102Cert : NLICert6 := mkRad2Cert L2102Lo L2102Hi L2102Cq L2102Wq

def L2102W : Fin 6 → PInt := rad2W L2102Cert

theorem L2102W_le : ∀ i, (L2102Cert.wq i).toQ ≤ (L2102W i).toQ := rad2W_le _

theorem L2102W_nonneg : ∀ i, 0 ≤ (L2102Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2102Wq i).toQ := by fin_cases i <;> norm_num [L2102Wq, QR.toQ]
  exact h

theorem L2102Shape : L2102Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2102Hlo : ∀ i, ((L2102Lo i).toQ : ℝ) ≤ ((L2102Cq i).toQ : ℝ) := by
  intro i
  have h : (L2102Lo i).toQ ≤ (L2102Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2102Hhi : ∀ i, ((L2102Cq i).toQ : ℝ) ≤ ((L2102Hi i).toQ : ℝ) := by
  intro i
  have h : (L2102Cq i).toQ ≤ (L2102Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2102Hwlo : ∀ i, ((L2102Cq i).toQ : ℝ) - ((L2102Lo i).toQ : ℝ) ≤ ((L2102Wq i).toQ : ℝ) := by
  intro i
  have h : (L2102Cq i).toQ - (L2102Lo i).toQ ≤ (L2102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2102Hwhi : ∀ i, ((L2102Hi i).toQ : ℝ) - ((L2102Cq i).toQ : ℝ) ≤ ((L2102Wq i).toQ : ℝ) := by
  intro i
  have h : (L2102Hi i).toQ - (L2102Cq i).toQ ≤ (L2102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2102Ctx : NLCtx L2102Cert :=
  mkCtx L2102Cert L2102Hlo L2102Hhi L2102Hwlo L2102Hwhi

/-- **The packed terminal accepts `L2102`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2102Term : pCheckTerm L2102W L2102Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2102TermPos : ∀ x ∈ L2102Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2102Ctx) L2102W_le L2102W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2102Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2102Shape pshapes_len)
    L2102Shape hpos hfoldPS L2102Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2102Bank {x : Fin 6 → ℝ} (hx : x ∈ L2102Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2102TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2103 -/

def L2103Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2103Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2103Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2103Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2103Cert : NLICert6 := mkRad2Cert L2103Lo L2103Hi L2103Cq L2103Wq

def L2103W : Fin 6 → PInt := rad2W L2103Cert

theorem L2103W_le : ∀ i, (L2103Cert.wq i).toQ ≤ (L2103W i).toQ := rad2W_le _

theorem L2103W_nonneg : ∀ i, 0 ≤ (L2103Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2103Wq i).toQ := by fin_cases i <;> norm_num [L2103Wq, QR.toQ]
  exact h

theorem L2103Shape : L2103Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2103Hlo : ∀ i, ((L2103Lo i).toQ : ℝ) ≤ ((L2103Cq i).toQ : ℝ) := by
  intro i
  have h : (L2103Lo i).toQ ≤ (L2103Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2103Hhi : ∀ i, ((L2103Cq i).toQ : ℝ) ≤ ((L2103Hi i).toQ : ℝ) := by
  intro i
  have h : (L2103Cq i).toQ ≤ (L2103Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2103Hwlo : ∀ i, ((L2103Cq i).toQ : ℝ) - ((L2103Lo i).toQ : ℝ) ≤ ((L2103Wq i).toQ : ℝ) := by
  intro i
  have h : (L2103Cq i).toQ - (L2103Lo i).toQ ≤ (L2103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2103Hwhi : ∀ i, ((L2103Hi i).toQ : ℝ) - ((L2103Cq i).toQ : ℝ) ≤ ((L2103Wq i).toQ : ℝ) := by
  intro i
  have h : (L2103Hi i).toQ - (L2103Cq i).toQ ≤ (L2103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2103Ctx : NLCtx L2103Cert :=
  mkCtx L2103Cert L2103Hlo L2103Hhi L2103Hwlo L2103Hwhi

/-- **The packed terminal accepts `L2103`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2103Term : pCheckTerm L2103W L2103Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2103TermPos : ∀ x ∈ L2103Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2103Ctx) L2103W_le L2103W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2103Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2103Shape pshapes_len)
    L2103Shape hpos hfoldPS L2103Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2103Bank {x : Fin 6 → ℝ} (hx : x ∈ L2103Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2103TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2104 -/

def L2104Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2104Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2104Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2104Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2104Cert : NLICert6 := mkRad2Cert L2104Lo L2104Hi L2104Cq L2104Wq

def L2104W : Fin 6 → PInt := rad2W L2104Cert

theorem L2104W_le : ∀ i, (L2104Cert.wq i).toQ ≤ (L2104W i).toQ := rad2W_le _

theorem L2104W_nonneg : ∀ i, 0 ≤ (L2104Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2104Wq i).toQ := by fin_cases i <;> norm_num [L2104Wq, QR.toQ]
  exact h

theorem L2104Shape : L2104Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2104Hlo : ∀ i, ((L2104Lo i).toQ : ℝ) ≤ ((L2104Cq i).toQ : ℝ) := by
  intro i
  have h : (L2104Lo i).toQ ≤ (L2104Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2104Hhi : ∀ i, ((L2104Cq i).toQ : ℝ) ≤ ((L2104Hi i).toQ : ℝ) := by
  intro i
  have h : (L2104Cq i).toQ ≤ (L2104Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2104Hwlo : ∀ i, ((L2104Cq i).toQ : ℝ) - ((L2104Lo i).toQ : ℝ) ≤ ((L2104Wq i).toQ : ℝ) := by
  intro i
  have h : (L2104Cq i).toQ - (L2104Lo i).toQ ≤ (L2104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2104Hwhi : ∀ i, ((L2104Hi i).toQ : ℝ) - ((L2104Cq i).toQ : ℝ) ≤ ((L2104Wq i).toQ : ℝ) := by
  intro i
  have h : (L2104Hi i).toQ - (L2104Cq i).toQ ≤ (L2104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2104Ctx : NLCtx L2104Cert :=
  mkCtx L2104Cert L2104Hlo L2104Hhi L2104Hwlo L2104Hwhi

/-- **The packed terminal accepts `L2104`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2104Term : pCheckTerm L2104W L2104Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2104TermPos : ∀ x ∈ L2104Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2104Ctx) L2104W_le L2104W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2104Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2104Shape pshapes_len)
    L2104Shape hpos hfoldPS L2104Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2104Bank {x : Fin 6 → ℝ} (hx : x ∈ L2104Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2104TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2105 -/

def L2105Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2105Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2105Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2105Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2105Cert : NLICert6 := mkRad2Cert L2105Lo L2105Hi L2105Cq L2105Wq

def L2105W : Fin 6 → PInt := rad2W L2105Cert

theorem L2105W_le : ∀ i, (L2105Cert.wq i).toQ ≤ (L2105W i).toQ := rad2W_le _

theorem L2105W_nonneg : ∀ i, 0 ≤ (L2105Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2105Wq i).toQ := by fin_cases i <;> norm_num [L2105Wq, QR.toQ]
  exact h

theorem L2105Shape : L2105Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2105Hlo : ∀ i, ((L2105Lo i).toQ : ℝ) ≤ ((L2105Cq i).toQ : ℝ) := by
  intro i
  have h : (L2105Lo i).toQ ≤ (L2105Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2105Hhi : ∀ i, ((L2105Cq i).toQ : ℝ) ≤ ((L2105Hi i).toQ : ℝ) := by
  intro i
  have h : (L2105Cq i).toQ ≤ (L2105Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2105Hwlo : ∀ i, ((L2105Cq i).toQ : ℝ) - ((L2105Lo i).toQ : ℝ) ≤ ((L2105Wq i).toQ : ℝ) := by
  intro i
  have h : (L2105Cq i).toQ - (L2105Lo i).toQ ≤ (L2105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2105Hwhi : ∀ i, ((L2105Hi i).toQ : ℝ) - ((L2105Cq i).toQ : ℝ) ≤ ((L2105Wq i).toQ : ℝ) := by
  intro i
  have h : (L2105Hi i).toQ - (L2105Cq i).toQ ≤ (L2105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2105Ctx : NLCtx L2105Cert :=
  mkCtx L2105Cert L2105Hlo L2105Hhi L2105Hwlo L2105Hwhi

/-- **The packed terminal accepts `L2105`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2105Term : pCheckTerm L2105W L2105Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2105TermPos : ∀ x ∈ L2105Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2105Ctx) L2105W_le L2105W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2105Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2105Shape pshapes_len)
    L2105Shape hpos hfoldPS L2105Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2105Bank {x : Fin 6 → ℝ} (hx : x ∈ L2105Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2105TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2106 -/

def L2106Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2106Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2106Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2106Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2106Cert : NLICert6 := mkRad2Cert L2106Lo L2106Hi L2106Cq L2106Wq

def L2106W : Fin 6 → PInt := rad2W L2106Cert

theorem L2106W_le : ∀ i, (L2106Cert.wq i).toQ ≤ (L2106W i).toQ := rad2W_le _

theorem L2106W_nonneg : ∀ i, 0 ≤ (L2106Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2106Wq i).toQ := by fin_cases i <;> norm_num [L2106Wq, QR.toQ]
  exact h

theorem L2106Shape : L2106Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2106Hlo : ∀ i, ((L2106Lo i).toQ : ℝ) ≤ ((L2106Cq i).toQ : ℝ) := by
  intro i
  have h : (L2106Lo i).toQ ≤ (L2106Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2106Hhi : ∀ i, ((L2106Cq i).toQ : ℝ) ≤ ((L2106Hi i).toQ : ℝ) := by
  intro i
  have h : (L2106Cq i).toQ ≤ (L2106Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2106Hwlo : ∀ i, ((L2106Cq i).toQ : ℝ) - ((L2106Lo i).toQ : ℝ) ≤ ((L2106Wq i).toQ : ℝ) := by
  intro i
  have h : (L2106Cq i).toQ - (L2106Lo i).toQ ≤ (L2106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2106Hwhi : ∀ i, ((L2106Hi i).toQ : ℝ) - ((L2106Cq i).toQ : ℝ) ≤ ((L2106Wq i).toQ : ℝ) := by
  intro i
  have h : (L2106Hi i).toQ - (L2106Cq i).toQ ≤ (L2106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2106Ctx : NLCtx L2106Cert :=
  mkCtx L2106Cert L2106Hlo L2106Hhi L2106Hwlo L2106Hwhi

/-- **The packed terminal accepts `L2106`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2106Term : pCheckTerm L2106W L2106Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2106TermPos : ∀ x ∈ L2106Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2106Ctx) L2106W_le L2106W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2106Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2106Shape pshapes_len)
    L2106Shape hpos hfoldPS L2106Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2106Bank {x : Fin 6 → ℝ} (hx : x ∈ L2106Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2106TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2107 -/

def L2107Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2107Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2107Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2107Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2107Cert : NLICert6 := mkRad2Cert L2107Lo L2107Hi L2107Cq L2107Wq

def L2107W : Fin 6 → PInt := rad2W L2107Cert

theorem L2107W_le : ∀ i, (L2107Cert.wq i).toQ ≤ (L2107W i).toQ := rad2W_le _

theorem L2107W_nonneg : ∀ i, 0 ≤ (L2107Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2107Wq i).toQ := by fin_cases i <;> norm_num [L2107Wq, QR.toQ]
  exact h

theorem L2107Shape : L2107Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2107Hlo : ∀ i, ((L2107Lo i).toQ : ℝ) ≤ ((L2107Cq i).toQ : ℝ) := by
  intro i
  have h : (L2107Lo i).toQ ≤ (L2107Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2107Hhi : ∀ i, ((L2107Cq i).toQ : ℝ) ≤ ((L2107Hi i).toQ : ℝ) := by
  intro i
  have h : (L2107Cq i).toQ ≤ (L2107Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2107Hwlo : ∀ i, ((L2107Cq i).toQ : ℝ) - ((L2107Lo i).toQ : ℝ) ≤ ((L2107Wq i).toQ : ℝ) := by
  intro i
  have h : (L2107Cq i).toQ - (L2107Lo i).toQ ≤ (L2107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2107Hwhi : ∀ i, ((L2107Hi i).toQ : ℝ) - ((L2107Cq i).toQ : ℝ) ≤ ((L2107Wq i).toQ : ℝ) := by
  intro i
  have h : (L2107Hi i).toQ - (L2107Cq i).toQ ≤ (L2107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2107Ctx : NLCtx L2107Cert :=
  mkCtx L2107Cert L2107Hlo L2107Hhi L2107Hwlo L2107Hwhi

/-- **The packed terminal accepts `L2107`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2107Term : pCheckTerm L2107W L2107Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2107TermPos : ∀ x ∈ L2107Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2107Ctx) L2107W_le L2107W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2107Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2107Shape pshapes_len)
    L2107Shape hpos hfoldPS L2107Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2107Bank {x : Fin 6 → ℝ} (hx : x ∈ L2107Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2107TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2108 -/

def L2108Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2108Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2108Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2108Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2108Cert : NLICert6 := mkRad2Cert L2108Lo L2108Hi L2108Cq L2108Wq

def L2108W : Fin 6 → PInt := rad2W L2108Cert

theorem L2108W_le : ∀ i, (L2108Cert.wq i).toQ ≤ (L2108W i).toQ := rad2W_le _

theorem L2108W_nonneg : ∀ i, 0 ≤ (L2108Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2108Wq i).toQ := by fin_cases i <;> norm_num [L2108Wq, QR.toQ]
  exact h

theorem L2108Shape : L2108Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2108Hlo : ∀ i, ((L2108Lo i).toQ : ℝ) ≤ ((L2108Cq i).toQ : ℝ) := by
  intro i
  have h : (L2108Lo i).toQ ≤ (L2108Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2108Hhi : ∀ i, ((L2108Cq i).toQ : ℝ) ≤ ((L2108Hi i).toQ : ℝ) := by
  intro i
  have h : (L2108Cq i).toQ ≤ (L2108Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2108Hwlo : ∀ i, ((L2108Cq i).toQ : ℝ) - ((L2108Lo i).toQ : ℝ) ≤ ((L2108Wq i).toQ : ℝ) := by
  intro i
  have h : (L2108Cq i).toQ - (L2108Lo i).toQ ≤ (L2108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2108Hwhi : ∀ i, ((L2108Hi i).toQ : ℝ) - ((L2108Cq i).toQ : ℝ) ≤ ((L2108Wq i).toQ : ℝ) := by
  intro i
  have h : (L2108Hi i).toQ - (L2108Cq i).toQ ≤ (L2108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2108Ctx : NLCtx L2108Cert :=
  mkCtx L2108Cert L2108Hlo L2108Hhi L2108Hwlo L2108Hwhi

/-- **The packed terminal accepts `L2108`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2108Term : pCheckTerm L2108W L2108Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2108TermPos : ∀ x ∈ L2108Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2108Ctx) L2108W_le L2108W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2108Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2108Shape pshapes_len)
    L2108Shape hpos hfoldPS L2108Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2108Bank {x : Fin 6 → ℝ} (hx : x ∈ L2108Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2108TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2109 -/

def L2109Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2109Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2109Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2109Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2109Cert : NLICert6 := mkRad2Cert L2109Lo L2109Hi L2109Cq L2109Wq

def L2109W : Fin 6 → PInt := rad2W L2109Cert

theorem L2109W_le : ∀ i, (L2109Cert.wq i).toQ ≤ (L2109W i).toQ := rad2W_le _

theorem L2109W_nonneg : ∀ i, 0 ≤ (L2109Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2109Wq i).toQ := by fin_cases i <;> norm_num [L2109Wq, QR.toQ]
  exact h

theorem L2109Shape : L2109Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2109Hlo : ∀ i, ((L2109Lo i).toQ : ℝ) ≤ ((L2109Cq i).toQ : ℝ) := by
  intro i
  have h : (L2109Lo i).toQ ≤ (L2109Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2109Hhi : ∀ i, ((L2109Cq i).toQ : ℝ) ≤ ((L2109Hi i).toQ : ℝ) := by
  intro i
  have h : (L2109Cq i).toQ ≤ (L2109Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2109Hwlo : ∀ i, ((L2109Cq i).toQ : ℝ) - ((L2109Lo i).toQ : ℝ) ≤ ((L2109Wq i).toQ : ℝ) := by
  intro i
  have h : (L2109Cq i).toQ - (L2109Lo i).toQ ≤ (L2109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2109Hwhi : ∀ i, ((L2109Hi i).toQ : ℝ) - ((L2109Cq i).toQ : ℝ) ≤ ((L2109Wq i).toQ : ℝ) := by
  intro i
  have h : (L2109Hi i).toQ - (L2109Cq i).toQ ≤ (L2109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2109Ctx : NLCtx L2109Cert :=
  mkCtx L2109Cert L2109Hlo L2109Hhi L2109Hwlo L2109Hwhi

/-- **The packed terminal accepts `L2109`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2109Term : pCheckTerm L2109W L2109Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2109TermPos : ∀ x ∈ L2109Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2109Ctx) L2109W_le L2109W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2109Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2109Shape pshapes_len)
    L2109Shape hpos hfoldPS L2109Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2109Bank {x : Fin 6 → ℝ} (hx : x ∈ L2109Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2109TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2110 -/

def L2110Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2110Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2110Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2110Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2110Cert : NLICert6 := mkRad2Cert L2110Lo L2110Hi L2110Cq L2110Wq

def L2110W : Fin 6 → PInt := rad2W L2110Cert

theorem L2110W_le : ∀ i, (L2110Cert.wq i).toQ ≤ (L2110W i).toQ := rad2W_le _

theorem L2110W_nonneg : ∀ i, 0 ≤ (L2110Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2110Wq i).toQ := by fin_cases i <;> norm_num [L2110Wq, QR.toQ]
  exact h

theorem L2110Shape : L2110Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2110Hlo : ∀ i, ((L2110Lo i).toQ : ℝ) ≤ ((L2110Cq i).toQ : ℝ) := by
  intro i
  have h : (L2110Lo i).toQ ≤ (L2110Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2110Hhi : ∀ i, ((L2110Cq i).toQ : ℝ) ≤ ((L2110Hi i).toQ : ℝ) := by
  intro i
  have h : (L2110Cq i).toQ ≤ (L2110Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2110Hwlo : ∀ i, ((L2110Cq i).toQ : ℝ) - ((L2110Lo i).toQ : ℝ) ≤ ((L2110Wq i).toQ : ℝ) := by
  intro i
  have h : (L2110Cq i).toQ - (L2110Lo i).toQ ≤ (L2110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2110Hwhi : ∀ i, ((L2110Hi i).toQ : ℝ) - ((L2110Cq i).toQ : ℝ) ≤ ((L2110Wq i).toQ : ℝ) := by
  intro i
  have h : (L2110Hi i).toQ - (L2110Cq i).toQ ≤ (L2110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2110Ctx : NLCtx L2110Cert :=
  mkCtx L2110Cert L2110Hlo L2110Hhi L2110Hwlo L2110Hwhi

/-- **The packed terminal accepts `L2110`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2110Term : pCheckTerm L2110W L2110Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2110TermPos : ∀ x ∈ L2110Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2110Ctx) L2110W_le L2110W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2110Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2110Shape pshapes_len)
    L2110Shape hpos hfoldPS L2110Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2110Bank {x : Fin 6 → ℝ} (hx : x ∈ L2110Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2110TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2111 -/

def L2111Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2111Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2111Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2111Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2111Cert : NLICert6 := mkRad2Cert L2111Lo L2111Hi L2111Cq L2111Wq

def L2111W : Fin 6 → PInt := rad2W L2111Cert

theorem L2111W_le : ∀ i, (L2111Cert.wq i).toQ ≤ (L2111W i).toQ := rad2W_le _

theorem L2111W_nonneg : ∀ i, 0 ≤ (L2111Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2111Wq i).toQ := by fin_cases i <;> norm_num [L2111Wq, QR.toQ]
  exact h

theorem L2111Shape : L2111Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2111Hlo : ∀ i, ((L2111Lo i).toQ : ℝ) ≤ ((L2111Cq i).toQ : ℝ) := by
  intro i
  have h : (L2111Lo i).toQ ≤ (L2111Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2111Hhi : ∀ i, ((L2111Cq i).toQ : ℝ) ≤ ((L2111Hi i).toQ : ℝ) := by
  intro i
  have h : (L2111Cq i).toQ ≤ (L2111Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2111Hwlo : ∀ i, ((L2111Cq i).toQ : ℝ) - ((L2111Lo i).toQ : ℝ) ≤ ((L2111Wq i).toQ : ℝ) := by
  intro i
  have h : (L2111Cq i).toQ - (L2111Lo i).toQ ≤ (L2111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2111Hwhi : ∀ i, ((L2111Hi i).toQ : ℝ) - ((L2111Cq i).toQ : ℝ) ≤ ((L2111Wq i).toQ : ℝ) := by
  intro i
  have h : (L2111Hi i).toQ - (L2111Cq i).toQ ≤ (L2111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2111Ctx : NLCtx L2111Cert :=
  mkCtx L2111Cert L2111Hlo L2111Hhi L2111Hwlo L2111Hwhi

/-- **The packed terminal accepts `L2111`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2111Term : pCheckTerm L2111W L2111Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2111TermPos : ∀ x ∈ L2111Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2111Ctx) L2111W_le L2111W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2111Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2111Shape pshapes_len)
    L2111Shape hpos hfoldPS L2111Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2111Bank {x : Fin 6 → ℝ} (hx : x ∈ L2111Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2111TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
