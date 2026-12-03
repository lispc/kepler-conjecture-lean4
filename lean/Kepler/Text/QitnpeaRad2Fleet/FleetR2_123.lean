/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_123 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1968 -/

def L1968Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1968Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1968Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1968Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1968Cert : NLICert6 := mkRad2Cert L1968Lo L1968Hi L1968Cq L1968Wq

def L1968W : Fin 6 → PInt := rad2W L1968Cert

theorem L1968W_le : ∀ i, (L1968Cert.wq i).toQ ≤ (L1968W i).toQ := rad2W_le _

theorem L1968W_nonneg : ∀ i, 0 ≤ (L1968Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1968Wq i).toQ := by fin_cases i <;> norm_num [L1968Wq, QR.toQ]
  exact h

theorem L1968Shape : L1968Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1968Hlo : ∀ i, ((L1968Lo i).toQ : ℝ) ≤ ((L1968Cq i).toQ : ℝ) := by
  intro i
  have h : (L1968Lo i).toQ ≤ (L1968Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1968Hhi : ∀ i, ((L1968Cq i).toQ : ℝ) ≤ ((L1968Hi i).toQ : ℝ) := by
  intro i
  have h : (L1968Cq i).toQ ≤ (L1968Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1968Hwlo : ∀ i, ((L1968Cq i).toQ : ℝ) - ((L1968Lo i).toQ : ℝ) ≤ ((L1968Wq i).toQ : ℝ) := by
  intro i
  have h : (L1968Cq i).toQ - (L1968Lo i).toQ ≤ (L1968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1968Hwhi : ∀ i, ((L1968Hi i).toQ : ℝ) - ((L1968Cq i).toQ : ℝ) ≤ ((L1968Wq i).toQ : ℝ) := by
  intro i
  have h : (L1968Hi i).toQ - (L1968Cq i).toQ ≤ (L1968Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1968Ctx : NLCtx L1968Cert :=
  mkCtx L1968Cert L1968Hlo L1968Hhi L1968Hwlo L1968Hwhi

/-- **The packed terminal accepts `L1968`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1968Term : pCheckTerm L1968W L1968Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1968TermPos : ∀ x ∈ L1968Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1968Ctx) L1968W_le L1968W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1968Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1968Shape pshapes_len)
    L1968Shape hpos hfoldPS L1968Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1968Bank {x : Fin 6 → ℝ} (hx : x ∈ L1968Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1968TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1969 -/

def L1969Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1969Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1969Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1969Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1969Cert : NLICert6 := mkRad2Cert L1969Lo L1969Hi L1969Cq L1969Wq

def L1969W : Fin 6 → PInt := rad2W L1969Cert

theorem L1969W_le : ∀ i, (L1969Cert.wq i).toQ ≤ (L1969W i).toQ := rad2W_le _

theorem L1969W_nonneg : ∀ i, 0 ≤ (L1969Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1969Wq i).toQ := by fin_cases i <;> norm_num [L1969Wq, QR.toQ]
  exact h

theorem L1969Shape : L1969Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1969Hlo : ∀ i, ((L1969Lo i).toQ : ℝ) ≤ ((L1969Cq i).toQ : ℝ) := by
  intro i
  have h : (L1969Lo i).toQ ≤ (L1969Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1969Hhi : ∀ i, ((L1969Cq i).toQ : ℝ) ≤ ((L1969Hi i).toQ : ℝ) := by
  intro i
  have h : (L1969Cq i).toQ ≤ (L1969Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1969Hwlo : ∀ i, ((L1969Cq i).toQ : ℝ) - ((L1969Lo i).toQ : ℝ) ≤ ((L1969Wq i).toQ : ℝ) := by
  intro i
  have h : (L1969Cq i).toQ - (L1969Lo i).toQ ≤ (L1969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1969Hwhi : ∀ i, ((L1969Hi i).toQ : ℝ) - ((L1969Cq i).toQ : ℝ) ≤ ((L1969Wq i).toQ : ℝ) := by
  intro i
  have h : (L1969Hi i).toQ - (L1969Cq i).toQ ≤ (L1969Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1969Ctx : NLCtx L1969Cert :=
  mkCtx L1969Cert L1969Hlo L1969Hhi L1969Hwlo L1969Hwhi

/-- **The packed terminal accepts `L1969`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1969Term : pCheckTerm L1969W L1969Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1969TermPos : ∀ x ∈ L1969Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1969Ctx) L1969W_le L1969W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1969Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1969Shape pshapes_len)
    L1969Shape hpos hfoldPS L1969Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1969Bank {x : Fin 6 → ℝ} (hx : x ∈ L1969Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1969TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1970 -/

def L1970Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1970Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1970Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1970Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1970Cert : NLICert6 := mkRad2Cert L1970Lo L1970Hi L1970Cq L1970Wq

def L1970W : Fin 6 → PInt := rad2W L1970Cert

theorem L1970W_le : ∀ i, (L1970Cert.wq i).toQ ≤ (L1970W i).toQ := rad2W_le _

theorem L1970W_nonneg : ∀ i, 0 ≤ (L1970Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1970Wq i).toQ := by fin_cases i <;> norm_num [L1970Wq, QR.toQ]
  exact h

theorem L1970Shape : L1970Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1970Hlo : ∀ i, ((L1970Lo i).toQ : ℝ) ≤ ((L1970Cq i).toQ : ℝ) := by
  intro i
  have h : (L1970Lo i).toQ ≤ (L1970Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1970Hhi : ∀ i, ((L1970Cq i).toQ : ℝ) ≤ ((L1970Hi i).toQ : ℝ) := by
  intro i
  have h : (L1970Cq i).toQ ≤ (L1970Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1970Hwlo : ∀ i, ((L1970Cq i).toQ : ℝ) - ((L1970Lo i).toQ : ℝ) ≤ ((L1970Wq i).toQ : ℝ) := by
  intro i
  have h : (L1970Cq i).toQ - (L1970Lo i).toQ ≤ (L1970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1970Hwhi : ∀ i, ((L1970Hi i).toQ : ℝ) - ((L1970Cq i).toQ : ℝ) ≤ ((L1970Wq i).toQ : ℝ) := by
  intro i
  have h : (L1970Hi i).toQ - (L1970Cq i).toQ ≤ (L1970Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1970Ctx : NLCtx L1970Cert :=
  mkCtx L1970Cert L1970Hlo L1970Hhi L1970Hwlo L1970Hwhi

/-- **The packed terminal accepts `L1970`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1970Term : pCheckTerm L1970W L1970Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1970TermPos : ∀ x ∈ L1970Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1970Ctx) L1970W_le L1970W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1970Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1970Shape pshapes_len)
    L1970Shape hpos hfoldPS L1970Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1970Bank {x : Fin 6 → ℝ} (hx : x ∈ L1970Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1970TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1971 -/

def L1971Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1971Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1971Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1971Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1971Cert : NLICert6 := mkRad2Cert L1971Lo L1971Hi L1971Cq L1971Wq

def L1971W : Fin 6 → PInt := rad2W L1971Cert

theorem L1971W_le : ∀ i, (L1971Cert.wq i).toQ ≤ (L1971W i).toQ := rad2W_le _

theorem L1971W_nonneg : ∀ i, 0 ≤ (L1971Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1971Wq i).toQ := by fin_cases i <;> norm_num [L1971Wq, QR.toQ]
  exact h

theorem L1971Shape : L1971Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1971Hlo : ∀ i, ((L1971Lo i).toQ : ℝ) ≤ ((L1971Cq i).toQ : ℝ) := by
  intro i
  have h : (L1971Lo i).toQ ≤ (L1971Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1971Hhi : ∀ i, ((L1971Cq i).toQ : ℝ) ≤ ((L1971Hi i).toQ : ℝ) := by
  intro i
  have h : (L1971Cq i).toQ ≤ (L1971Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1971Hwlo : ∀ i, ((L1971Cq i).toQ : ℝ) - ((L1971Lo i).toQ : ℝ) ≤ ((L1971Wq i).toQ : ℝ) := by
  intro i
  have h : (L1971Cq i).toQ - (L1971Lo i).toQ ≤ (L1971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1971Hwhi : ∀ i, ((L1971Hi i).toQ : ℝ) - ((L1971Cq i).toQ : ℝ) ≤ ((L1971Wq i).toQ : ℝ) := by
  intro i
  have h : (L1971Hi i).toQ - (L1971Cq i).toQ ≤ (L1971Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1971Ctx : NLCtx L1971Cert :=
  mkCtx L1971Cert L1971Hlo L1971Hhi L1971Hwlo L1971Hwhi

/-- **The packed terminal accepts `L1971`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1971Term : pCheckTerm L1971W L1971Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1971TermPos : ∀ x ∈ L1971Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1971Ctx) L1971W_le L1971W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1971Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1971Shape pshapes_len)
    L1971Shape hpos hfoldPS L1971Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1971Bank {x : Fin 6 → ℝ} (hx : x ∈ L1971Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1971TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1972 -/

def L1972Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1972Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1972Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1972Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1972Cert : NLICert6 := mkRad2Cert L1972Lo L1972Hi L1972Cq L1972Wq

def L1972W : Fin 6 → PInt := rad2W L1972Cert

theorem L1972W_le : ∀ i, (L1972Cert.wq i).toQ ≤ (L1972W i).toQ := rad2W_le _

theorem L1972W_nonneg : ∀ i, 0 ≤ (L1972Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1972Wq i).toQ := by fin_cases i <;> norm_num [L1972Wq, QR.toQ]
  exact h

theorem L1972Shape : L1972Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1972Hlo : ∀ i, ((L1972Lo i).toQ : ℝ) ≤ ((L1972Cq i).toQ : ℝ) := by
  intro i
  have h : (L1972Lo i).toQ ≤ (L1972Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1972Hhi : ∀ i, ((L1972Cq i).toQ : ℝ) ≤ ((L1972Hi i).toQ : ℝ) := by
  intro i
  have h : (L1972Cq i).toQ ≤ (L1972Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1972Hwlo : ∀ i, ((L1972Cq i).toQ : ℝ) - ((L1972Lo i).toQ : ℝ) ≤ ((L1972Wq i).toQ : ℝ) := by
  intro i
  have h : (L1972Cq i).toQ - (L1972Lo i).toQ ≤ (L1972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1972Hwhi : ∀ i, ((L1972Hi i).toQ : ℝ) - ((L1972Cq i).toQ : ℝ) ≤ ((L1972Wq i).toQ : ℝ) := by
  intro i
  have h : (L1972Hi i).toQ - (L1972Cq i).toQ ≤ (L1972Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1972Ctx : NLCtx L1972Cert :=
  mkCtx L1972Cert L1972Hlo L1972Hhi L1972Hwlo L1972Hwhi

/-- **The packed terminal accepts `L1972`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1972Term : pCheckTerm L1972W L1972Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1972TermPos : ∀ x ∈ L1972Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1972Ctx) L1972W_le L1972W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1972Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1972Shape pshapes_len)
    L1972Shape hpos hfoldPS L1972Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1972Bank {x : Fin 6 → ℝ} (hx : x ∈ L1972Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1972TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1973 -/

def L1973Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1973Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1973Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1973Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1973Cert : NLICert6 := mkRad2Cert L1973Lo L1973Hi L1973Cq L1973Wq

def L1973W : Fin 6 → PInt := rad2W L1973Cert

theorem L1973W_le : ∀ i, (L1973Cert.wq i).toQ ≤ (L1973W i).toQ := rad2W_le _

theorem L1973W_nonneg : ∀ i, 0 ≤ (L1973Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1973Wq i).toQ := by fin_cases i <;> norm_num [L1973Wq, QR.toQ]
  exact h

theorem L1973Shape : L1973Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1973Hlo : ∀ i, ((L1973Lo i).toQ : ℝ) ≤ ((L1973Cq i).toQ : ℝ) := by
  intro i
  have h : (L1973Lo i).toQ ≤ (L1973Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1973Hhi : ∀ i, ((L1973Cq i).toQ : ℝ) ≤ ((L1973Hi i).toQ : ℝ) := by
  intro i
  have h : (L1973Cq i).toQ ≤ (L1973Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1973Hwlo : ∀ i, ((L1973Cq i).toQ : ℝ) - ((L1973Lo i).toQ : ℝ) ≤ ((L1973Wq i).toQ : ℝ) := by
  intro i
  have h : (L1973Cq i).toQ - (L1973Lo i).toQ ≤ (L1973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1973Hwhi : ∀ i, ((L1973Hi i).toQ : ℝ) - ((L1973Cq i).toQ : ℝ) ≤ ((L1973Wq i).toQ : ℝ) := by
  intro i
  have h : (L1973Hi i).toQ - (L1973Cq i).toQ ≤ (L1973Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1973Ctx : NLCtx L1973Cert :=
  mkCtx L1973Cert L1973Hlo L1973Hhi L1973Hwlo L1973Hwhi

/-- **The packed terminal accepts `L1973`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1973Term : pCheckTerm L1973W L1973Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1973TermPos : ∀ x ∈ L1973Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1973Ctx) L1973W_le L1973W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1973Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1973Shape pshapes_len)
    L1973Shape hpos hfoldPS L1973Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1973Bank {x : Fin 6 → ℝ} (hx : x ∈ L1973Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1973TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1974 -/

def L1974Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1974Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1974Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1974Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1974Cert : NLICert6 := mkRad2Cert L1974Lo L1974Hi L1974Cq L1974Wq

def L1974W : Fin 6 → PInt := rad2W L1974Cert

theorem L1974W_le : ∀ i, (L1974Cert.wq i).toQ ≤ (L1974W i).toQ := rad2W_le _

theorem L1974W_nonneg : ∀ i, 0 ≤ (L1974Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1974Wq i).toQ := by fin_cases i <;> norm_num [L1974Wq, QR.toQ]
  exact h

theorem L1974Shape : L1974Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1974Hlo : ∀ i, ((L1974Lo i).toQ : ℝ) ≤ ((L1974Cq i).toQ : ℝ) := by
  intro i
  have h : (L1974Lo i).toQ ≤ (L1974Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1974Hhi : ∀ i, ((L1974Cq i).toQ : ℝ) ≤ ((L1974Hi i).toQ : ℝ) := by
  intro i
  have h : (L1974Cq i).toQ ≤ (L1974Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1974Hwlo : ∀ i, ((L1974Cq i).toQ : ℝ) - ((L1974Lo i).toQ : ℝ) ≤ ((L1974Wq i).toQ : ℝ) := by
  intro i
  have h : (L1974Cq i).toQ - (L1974Lo i).toQ ≤ (L1974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1974Hwhi : ∀ i, ((L1974Hi i).toQ : ℝ) - ((L1974Cq i).toQ : ℝ) ≤ ((L1974Wq i).toQ : ℝ) := by
  intro i
  have h : (L1974Hi i).toQ - (L1974Cq i).toQ ≤ (L1974Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1974Ctx : NLCtx L1974Cert :=
  mkCtx L1974Cert L1974Hlo L1974Hhi L1974Hwlo L1974Hwhi

/-- **The packed terminal accepts `L1974`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1974Term : pCheckTerm L1974W L1974Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1974TermPos : ∀ x ∈ L1974Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1974Ctx) L1974W_le L1974W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1974Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1974Shape pshapes_len)
    L1974Shape hpos hfoldPS L1974Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1974Bank {x : Fin 6 → ℝ} (hx : x ∈ L1974Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1974TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1975 -/

def L1975Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1975Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1975Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1975Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1975Cert : NLICert6 := mkRad2Cert L1975Lo L1975Hi L1975Cq L1975Wq

def L1975W : Fin 6 → PInt := rad2W L1975Cert

theorem L1975W_le : ∀ i, (L1975Cert.wq i).toQ ≤ (L1975W i).toQ := rad2W_le _

theorem L1975W_nonneg : ∀ i, 0 ≤ (L1975Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1975Wq i).toQ := by fin_cases i <;> norm_num [L1975Wq, QR.toQ]
  exact h

theorem L1975Shape : L1975Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1975Hlo : ∀ i, ((L1975Lo i).toQ : ℝ) ≤ ((L1975Cq i).toQ : ℝ) := by
  intro i
  have h : (L1975Lo i).toQ ≤ (L1975Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1975Hhi : ∀ i, ((L1975Cq i).toQ : ℝ) ≤ ((L1975Hi i).toQ : ℝ) := by
  intro i
  have h : (L1975Cq i).toQ ≤ (L1975Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1975Hwlo : ∀ i, ((L1975Cq i).toQ : ℝ) - ((L1975Lo i).toQ : ℝ) ≤ ((L1975Wq i).toQ : ℝ) := by
  intro i
  have h : (L1975Cq i).toQ - (L1975Lo i).toQ ≤ (L1975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1975Hwhi : ∀ i, ((L1975Hi i).toQ : ℝ) - ((L1975Cq i).toQ : ℝ) ≤ ((L1975Wq i).toQ : ℝ) := by
  intro i
  have h : (L1975Hi i).toQ - (L1975Cq i).toQ ≤ (L1975Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1975Ctx : NLCtx L1975Cert :=
  mkCtx L1975Cert L1975Hlo L1975Hhi L1975Hwlo L1975Hwhi

/-- **The packed terminal accepts `L1975`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1975Term : pCheckTerm L1975W L1975Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1975TermPos : ∀ x ∈ L1975Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1975Ctx) L1975W_le L1975W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1975Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1975Shape pshapes_len)
    L1975Shape hpos hfoldPS L1975Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1975Bank {x : Fin 6 → ℝ} (hx : x ∈ L1975Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1975TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1976 -/

def L1976Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1976Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1976Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1976Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1976Cert : NLICert6 := mkRad2Cert L1976Lo L1976Hi L1976Cq L1976Wq

def L1976W : Fin 6 → PInt := rad2W L1976Cert

theorem L1976W_le : ∀ i, (L1976Cert.wq i).toQ ≤ (L1976W i).toQ := rad2W_le _

theorem L1976W_nonneg : ∀ i, 0 ≤ (L1976Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1976Wq i).toQ := by fin_cases i <;> norm_num [L1976Wq, QR.toQ]
  exact h

theorem L1976Shape : L1976Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1976Hlo : ∀ i, ((L1976Lo i).toQ : ℝ) ≤ ((L1976Cq i).toQ : ℝ) := by
  intro i
  have h : (L1976Lo i).toQ ≤ (L1976Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1976Hhi : ∀ i, ((L1976Cq i).toQ : ℝ) ≤ ((L1976Hi i).toQ : ℝ) := by
  intro i
  have h : (L1976Cq i).toQ ≤ (L1976Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1976Hwlo : ∀ i, ((L1976Cq i).toQ : ℝ) - ((L1976Lo i).toQ : ℝ) ≤ ((L1976Wq i).toQ : ℝ) := by
  intro i
  have h : (L1976Cq i).toQ - (L1976Lo i).toQ ≤ (L1976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1976Hwhi : ∀ i, ((L1976Hi i).toQ : ℝ) - ((L1976Cq i).toQ : ℝ) ≤ ((L1976Wq i).toQ : ℝ) := by
  intro i
  have h : (L1976Hi i).toQ - (L1976Cq i).toQ ≤ (L1976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1976Ctx : NLCtx L1976Cert :=
  mkCtx L1976Cert L1976Hlo L1976Hhi L1976Hwlo L1976Hwhi

/-- **The packed terminal accepts `L1976`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1976Term : pCheckTerm L1976W L1976Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1976TermPos : ∀ x ∈ L1976Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1976Ctx) L1976W_le L1976W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1976Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1976Shape pshapes_len)
    L1976Shape hpos hfoldPS L1976Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1976Bank {x : Fin 6 → ℝ} (hx : x ∈ L1976Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1976TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1977 -/

def L1977Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1977Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1977Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1977Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1977Cert : NLICert6 := mkRad2Cert L1977Lo L1977Hi L1977Cq L1977Wq

def L1977W : Fin 6 → PInt := rad2W L1977Cert

theorem L1977W_le : ∀ i, (L1977Cert.wq i).toQ ≤ (L1977W i).toQ := rad2W_le _

theorem L1977W_nonneg : ∀ i, 0 ≤ (L1977Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1977Wq i).toQ := by fin_cases i <;> norm_num [L1977Wq, QR.toQ]
  exact h

theorem L1977Shape : L1977Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1977Hlo : ∀ i, ((L1977Lo i).toQ : ℝ) ≤ ((L1977Cq i).toQ : ℝ) := by
  intro i
  have h : (L1977Lo i).toQ ≤ (L1977Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1977Hhi : ∀ i, ((L1977Cq i).toQ : ℝ) ≤ ((L1977Hi i).toQ : ℝ) := by
  intro i
  have h : (L1977Cq i).toQ ≤ (L1977Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1977Hwlo : ∀ i, ((L1977Cq i).toQ : ℝ) - ((L1977Lo i).toQ : ℝ) ≤ ((L1977Wq i).toQ : ℝ) := by
  intro i
  have h : (L1977Cq i).toQ - (L1977Lo i).toQ ≤ (L1977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1977Hwhi : ∀ i, ((L1977Hi i).toQ : ℝ) - ((L1977Cq i).toQ : ℝ) ≤ ((L1977Wq i).toQ : ℝ) := by
  intro i
  have h : (L1977Hi i).toQ - (L1977Cq i).toQ ≤ (L1977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1977Ctx : NLCtx L1977Cert :=
  mkCtx L1977Cert L1977Hlo L1977Hhi L1977Hwlo L1977Hwhi

/-- **The packed terminal accepts `L1977`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1977Term : pCheckTerm L1977W L1977Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1977TermPos : ∀ x ∈ L1977Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1977Ctx) L1977W_le L1977W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1977Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1977Shape pshapes_len)
    L1977Shape hpos hfoldPS L1977Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1977Bank {x : Fin 6 → ℝ} (hx : x ∈ L1977Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1977TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1978 -/

def L1978Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1978Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1978Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1978Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1978Cert : NLICert6 := mkRad2Cert L1978Lo L1978Hi L1978Cq L1978Wq

def L1978W : Fin 6 → PInt := rad2W L1978Cert

theorem L1978W_le : ∀ i, (L1978Cert.wq i).toQ ≤ (L1978W i).toQ := rad2W_le _

theorem L1978W_nonneg : ∀ i, 0 ≤ (L1978Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1978Wq i).toQ := by fin_cases i <;> norm_num [L1978Wq, QR.toQ]
  exact h

theorem L1978Shape : L1978Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1978Hlo : ∀ i, ((L1978Lo i).toQ : ℝ) ≤ ((L1978Cq i).toQ : ℝ) := by
  intro i
  have h : (L1978Lo i).toQ ≤ (L1978Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1978Hhi : ∀ i, ((L1978Cq i).toQ : ℝ) ≤ ((L1978Hi i).toQ : ℝ) := by
  intro i
  have h : (L1978Cq i).toQ ≤ (L1978Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1978Hwlo : ∀ i, ((L1978Cq i).toQ : ℝ) - ((L1978Lo i).toQ : ℝ) ≤ ((L1978Wq i).toQ : ℝ) := by
  intro i
  have h : (L1978Cq i).toQ - (L1978Lo i).toQ ≤ (L1978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1978Hwhi : ∀ i, ((L1978Hi i).toQ : ℝ) - ((L1978Cq i).toQ : ℝ) ≤ ((L1978Wq i).toQ : ℝ) := by
  intro i
  have h : (L1978Hi i).toQ - (L1978Cq i).toQ ≤ (L1978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1978Ctx : NLCtx L1978Cert :=
  mkCtx L1978Cert L1978Hlo L1978Hhi L1978Hwlo L1978Hwhi

/-- **The packed terminal accepts `L1978`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1978Term : pCheckTerm L1978W L1978Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1978TermPos : ∀ x ∈ L1978Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1978Ctx) L1978W_le L1978W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1978Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1978Shape pshapes_len)
    L1978Shape hpos hfoldPS L1978Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1978Bank {x : Fin 6 → ℝ} (hx : x ∈ L1978Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1978TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1979 -/

def L1979Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1979Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1979Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1979Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1979Cert : NLICert6 := mkRad2Cert L1979Lo L1979Hi L1979Cq L1979Wq

def L1979W : Fin 6 → PInt := rad2W L1979Cert

theorem L1979W_le : ∀ i, (L1979Cert.wq i).toQ ≤ (L1979W i).toQ := rad2W_le _

theorem L1979W_nonneg : ∀ i, 0 ≤ (L1979Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1979Wq i).toQ := by fin_cases i <;> norm_num [L1979Wq, QR.toQ]
  exact h

theorem L1979Shape : L1979Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1979Hlo : ∀ i, ((L1979Lo i).toQ : ℝ) ≤ ((L1979Cq i).toQ : ℝ) := by
  intro i
  have h : (L1979Lo i).toQ ≤ (L1979Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1979Hhi : ∀ i, ((L1979Cq i).toQ : ℝ) ≤ ((L1979Hi i).toQ : ℝ) := by
  intro i
  have h : (L1979Cq i).toQ ≤ (L1979Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1979Hwlo : ∀ i, ((L1979Cq i).toQ : ℝ) - ((L1979Lo i).toQ : ℝ) ≤ ((L1979Wq i).toQ : ℝ) := by
  intro i
  have h : (L1979Cq i).toQ - (L1979Lo i).toQ ≤ (L1979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1979Hwhi : ∀ i, ((L1979Hi i).toQ : ℝ) - ((L1979Cq i).toQ : ℝ) ≤ ((L1979Wq i).toQ : ℝ) := by
  intro i
  have h : (L1979Hi i).toQ - (L1979Cq i).toQ ≤ (L1979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1979Ctx : NLCtx L1979Cert :=
  mkCtx L1979Cert L1979Hlo L1979Hhi L1979Hwlo L1979Hwhi

/-- **The packed terminal accepts `L1979`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1979Term : pCheckTerm L1979W L1979Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1979TermPos : ∀ x ∈ L1979Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1979Ctx) L1979W_le L1979W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1979Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1979Shape pshapes_len)
    L1979Shape hpos hfoldPS L1979Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1979Bank {x : Fin 6 → ℝ} (hx : x ∈ L1979Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1979TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1980 -/

def L1980Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1980Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1980Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1980Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1980Cert : NLICert6 := mkRad2Cert L1980Lo L1980Hi L1980Cq L1980Wq

def L1980W : Fin 6 → PInt := rad2W L1980Cert

theorem L1980W_le : ∀ i, (L1980Cert.wq i).toQ ≤ (L1980W i).toQ := rad2W_le _

theorem L1980W_nonneg : ∀ i, 0 ≤ (L1980Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1980Wq i).toQ := by fin_cases i <;> norm_num [L1980Wq, QR.toQ]
  exact h

theorem L1980Shape : L1980Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1980Hlo : ∀ i, ((L1980Lo i).toQ : ℝ) ≤ ((L1980Cq i).toQ : ℝ) := by
  intro i
  have h : (L1980Lo i).toQ ≤ (L1980Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1980Hhi : ∀ i, ((L1980Cq i).toQ : ℝ) ≤ ((L1980Hi i).toQ : ℝ) := by
  intro i
  have h : (L1980Cq i).toQ ≤ (L1980Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1980Hwlo : ∀ i, ((L1980Cq i).toQ : ℝ) - ((L1980Lo i).toQ : ℝ) ≤ ((L1980Wq i).toQ : ℝ) := by
  intro i
  have h : (L1980Cq i).toQ - (L1980Lo i).toQ ≤ (L1980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1980Hwhi : ∀ i, ((L1980Hi i).toQ : ℝ) - ((L1980Cq i).toQ : ℝ) ≤ ((L1980Wq i).toQ : ℝ) := by
  intro i
  have h : (L1980Hi i).toQ - (L1980Cq i).toQ ≤ (L1980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1980Ctx : NLCtx L1980Cert :=
  mkCtx L1980Cert L1980Hlo L1980Hhi L1980Hwlo L1980Hwhi

/-- **The packed terminal accepts `L1980`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1980Term : pCheckTerm L1980W L1980Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1980TermPos : ∀ x ∈ L1980Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1980Ctx) L1980W_le L1980W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1980Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1980Shape pshapes_len)
    L1980Shape hpos hfoldPS L1980Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1980Bank {x : Fin 6 → ℝ} (hx : x ∈ L1980Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1980TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1981 -/

def L1981Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1981Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1981Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1981Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1981Cert : NLICert6 := mkRad2Cert L1981Lo L1981Hi L1981Cq L1981Wq

def L1981W : Fin 6 → PInt := rad2W L1981Cert

theorem L1981W_le : ∀ i, (L1981Cert.wq i).toQ ≤ (L1981W i).toQ := rad2W_le _

theorem L1981W_nonneg : ∀ i, 0 ≤ (L1981Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1981Wq i).toQ := by fin_cases i <;> norm_num [L1981Wq, QR.toQ]
  exact h

theorem L1981Shape : L1981Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1981Hlo : ∀ i, ((L1981Lo i).toQ : ℝ) ≤ ((L1981Cq i).toQ : ℝ) := by
  intro i
  have h : (L1981Lo i).toQ ≤ (L1981Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1981Hhi : ∀ i, ((L1981Cq i).toQ : ℝ) ≤ ((L1981Hi i).toQ : ℝ) := by
  intro i
  have h : (L1981Cq i).toQ ≤ (L1981Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1981Hwlo : ∀ i, ((L1981Cq i).toQ : ℝ) - ((L1981Lo i).toQ : ℝ) ≤ ((L1981Wq i).toQ : ℝ) := by
  intro i
  have h : (L1981Cq i).toQ - (L1981Lo i).toQ ≤ (L1981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1981Hwhi : ∀ i, ((L1981Hi i).toQ : ℝ) - ((L1981Cq i).toQ : ℝ) ≤ ((L1981Wq i).toQ : ℝ) := by
  intro i
  have h : (L1981Hi i).toQ - (L1981Cq i).toQ ≤ (L1981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1981Ctx : NLCtx L1981Cert :=
  mkCtx L1981Cert L1981Hlo L1981Hhi L1981Hwlo L1981Hwhi

/-- **The packed terminal accepts `L1981`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1981Term : pCheckTerm L1981W L1981Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1981TermPos : ∀ x ∈ L1981Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1981Ctx) L1981W_le L1981W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1981Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1981Shape pshapes_len)
    L1981Shape hpos hfoldPS L1981Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1981Bank {x : Fin 6 → ℝ} (hx : x ∈ L1981Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1981TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1982 -/

def L1982Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1982Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1982Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1982Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1982Cert : NLICert6 := mkRad2Cert L1982Lo L1982Hi L1982Cq L1982Wq

def L1982W : Fin 6 → PInt := rad2W L1982Cert

theorem L1982W_le : ∀ i, (L1982Cert.wq i).toQ ≤ (L1982W i).toQ := rad2W_le _

theorem L1982W_nonneg : ∀ i, 0 ≤ (L1982Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1982Wq i).toQ := by fin_cases i <;> norm_num [L1982Wq, QR.toQ]
  exact h

theorem L1982Shape : L1982Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1982Hlo : ∀ i, ((L1982Lo i).toQ : ℝ) ≤ ((L1982Cq i).toQ : ℝ) := by
  intro i
  have h : (L1982Lo i).toQ ≤ (L1982Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1982Hhi : ∀ i, ((L1982Cq i).toQ : ℝ) ≤ ((L1982Hi i).toQ : ℝ) := by
  intro i
  have h : (L1982Cq i).toQ ≤ (L1982Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1982Hwlo : ∀ i, ((L1982Cq i).toQ : ℝ) - ((L1982Lo i).toQ : ℝ) ≤ ((L1982Wq i).toQ : ℝ) := by
  intro i
  have h : (L1982Cq i).toQ - (L1982Lo i).toQ ≤ (L1982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1982Hwhi : ∀ i, ((L1982Hi i).toQ : ℝ) - ((L1982Cq i).toQ : ℝ) ≤ ((L1982Wq i).toQ : ℝ) := by
  intro i
  have h : (L1982Hi i).toQ - (L1982Cq i).toQ ≤ (L1982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1982Ctx : NLCtx L1982Cert :=
  mkCtx L1982Cert L1982Hlo L1982Hhi L1982Hwlo L1982Hwhi

/-- **The packed terminal accepts `L1982`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1982Term : pCheckTerm L1982W L1982Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1982TermPos : ∀ x ∈ L1982Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1982Ctx) L1982W_le L1982W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1982Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1982Shape pshapes_len)
    L1982Shape hpos hfoldPS L1982Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1982Bank {x : Fin 6 → ℝ} (hx : x ∈ L1982Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1982TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1983 -/

def L1983Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1983Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1983Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1983Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1983Cert : NLICert6 := mkRad2Cert L1983Lo L1983Hi L1983Cq L1983Wq

def L1983W : Fin 6 → PInt := rad2W L1983Cert

theorem L1983W_le : ∀ i, (L1983Cert.wq i).toQ ≤ (L1983W i).toQ := rad2W_le _

theorem L1983W_nonneg : ∀ i, 0 ≤ (L1983Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1983Wq i).toQ := by fin_cases i <;> norm_num [L1983Wq, QR.toQ]
  exact h

theorem L1983Shape : L1983Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1983Hlo : ∀ i, ((L1983Lo i).toQ : ℝ) ≤ ((L1983Cq i).toQ : ℝ) := by
  intro i
  have h : (L1983Lo i).toQ ≤ (L1983Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1983Hhi : ∀ i, ((L1983Cq i).toQ : ℝ) ≤ ((L1983Hi i).toQ : ℝ) := by
  intro i
  have h : (L1983Cq i).toQ ≤ (L1983Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1983Hwlo : ∀ i, ((L1983Cq i).toQ : ℝ) - ((L1983Lo i).toQ : ℝ) ≤ ((L1983Wq i).toQ : ℝ) := by
  intro i
  have h : (L1983Cq i).toQ - (L1983Lo i).toQ ≤ (L1983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1983Hwhi : ∀ i, ((L1983Hi i).toQ : ℝ) - ((L1983Cq i).toQ : ℝ) ≤ ((L1983Wq i).toQ : ℝ) := by
  intro i
  have h : (L1983Hi i).toQ - (L1983Cq i).toQ ≤ (L1983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1983Ctx : NLCtx L1983Cert :=
  mkCtx L1983Cert L1983Hlo L1983Hhi L1983Hwlo L1983Hwhi

/-- **The packed terminal accepts `L1983`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1983Term : pCheckTerm L1983W L1983Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1983TermPos : ∀ x ∈ L1983Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1983Ctx) L1983W_le L1983W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1983Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1983Shape pshapes_len)
    L1983Shape hpos hfoldPS L1983Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1983Bank {x : Fin 6 → ℝ} (hx : x ∈ L1983Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1983TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
