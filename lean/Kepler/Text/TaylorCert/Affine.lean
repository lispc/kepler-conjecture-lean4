/-
Kepler.Text.TaylorCert.Affine — lane `taylor-cert-checker-w1` (2026-12-02).

**Variant A: the HOL-parity affine leaf certificate (`m_taylor_interval`).**

The polynomial part is *affine* (`f(c) + ∇f(c)·(x−c)`); the Hessian enters only
through the whole-box interval remainder.  This is the object of
`reference/flyspeck/formal_ineqs/taylor/theory/multivariate_taylor.vhl:2411-2417`:

* `m_cell_domain`: `lo_i ≤ c_i ≤ hi_i` and `max(c_i−lo_i, hi_i−c_i) ≤ w_i`;
* `m_lin_approx`: `f(c) ∈ f_int`, `∂_i f(c) ∈ g_int_i` (point enclosures);
* `second_bounded`: `∀x∈[lo,hi], ∂²_{j,i}f(x) ∈ H_int[i,j]` (whole box,
  `:2407-2410`) — carried by `Valid`, never derived by the checker from point
  data;
* pass: `0 < f_int.lo − (Σ_i w_i|g_int_i| + err/2)`,
  `err = Σ_i w_i(w_i|H_int_ii| + 2 Σ_{j<i} w_j|H_int_ji|)` (`dInfl`, `dHalf`).

The checker is data-only.  `H_int` is stored as a full `Fin n → Fin n → QI`
matrix (the landed `Jet` convention) but only the lower triangle is consumed
(`Jet.eL` canonicalises to the symmetric accessor); the upper triangle is dead.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Box
import Kepler.Text.TaylorSecond.NLI6.Jet6
import Kepler.Text.TaylorSecond.NLI6.Sem

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-- Variant A leaf data (HOL `m_taylor_interval` field set, §A of
`taylor-cert-hol-t1-w1/SPEC_NOTE.md`). -/
structure AffineData (n : Nat) where
  /-- Expansion centre `c` (rational, inside the box). -/
  c : Fin n → QR
  /-- Certified half-width `w` (`max(c_i−lo_i, hi_i−c_i) ≤ w_i`). -/
  w : Fin n → QR
  /-- Point enclosure of `f(c)`. -/
  fint : QI
  /-- Point enclosures of `∂_i f(c)`. -/
  gint : Fin n → QI
  /-- Whole-box Hessian enclosures; only `j ≤ i` is consumed (`Jet.eL`). -/
  Hint : Fin n → Fin n → QI
  deriving Repr

namespace AffineData

variable {n : Nat}

/-- The centre as a real point. -/
def cR (d : AffineData n) : Fin n → ℝ := fun i => (d.c i).toQ

/-- The data as the landed `Jet n` (full matrix; `eL` canonicalises). -/
def toJet (d : AffineData n) : Jet n := ⟨d.fint, d.gint, d.Hint⟩

/-- The centre belongs to the box, from the checker's rational comparisons. -/
theorem centerMem {B : Box n} {d : AffineData n}
    (h : ∀ i, (B.lo i).toQ ≤ (d.c i).toQ ∧ (d.c i).toQ ≤ (B.hi i).toQ) :
    d.cR ∈ B.toSet := by
  intro i
  simp only [cR]
  exact ⟨by exact_mod_cast (h i).1, by exact_mod_cast (h i).2⟩

end AffineData

/-- A Variant A leaf certificate. -/
structure CertA (n : Nat) where
  box : Box n
  data : AffineData n
  deriving Repr

/-! ## Boolean helpers -/

/-- Conjunction over `Fin n` (computable). -/
def allFin {n : Nat} (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin p = true ↔ ∀ i, p i = true := by
  simp only [allFin, List.all_eq_true, List.mem_finRange]
  constructor
  · intro h i; exact h i trivial
  · intro h i _; exact h i

/-- `lo_i ≤ c_i ≤ hi_i`. -/
def centerOk {n : Nat} (B : Box n) (d : AffineData n) : Bool :=
  allFin (fun i => (B.lo i).le (d.c i) && (d.c i).le (B.hi i))

theorem centerOk_eq_true {n : Nat} {B : Box n} {d : AffineData n} :
    centerOk B d = true ↔
      ∀ i, (B.lo i).toQ ≤ (d.c i).toQ ∧ (d.c i).toQ ≤ (B.hi i).toQ := by
  simp only [centerOk, allFin_eq_true, Bool.and_eq_true, toQ_le]

/-- `0 ≤ w_i` and `max(c_i−lo_i, hi_i−c_i) ≤ w_i`. -/
def widthOk {n : Nat} (B : Box n) (d : AffineData n) : Bool :=
  allFin (fun i => dZero.le (d.w i) && (B.width d.c i).le (d.w i))

theorem widthOk_eq_true {n : Nat} {B : Box n} {d : AffineData n} :
    widthOk B d = true ↔
      ∀ i, 0 ≤ (d.w i).toQ ∧ (B.width d.c i).toQ ≤ (d.w i).toQ := by
  simp only [widthOk, allFin_eq_true, Bool.and_eq_true, toQ_le, toQ_dZero]

/-- Non-emptiness of the carried intervals (all of `f_int`, `g_int`, and the
read lower-triangle entries of `H_int`). -/
def intervalsOk {n : Nat} (d : AffineData n) : Bool :=
  (d.fint.lo.le d.fint.hi) &&
  allFin (fun i => (d.gint i).lo.le (d.gint i).hi) &&
  allFin (fun i => allFin (fun j =>
    if _ : j ≤ i then (d.Hint i j).lo.le (d.Hint i j).hi else true))

/-- **The Variant A checker**: structural facts plus the pinned HOL slack. -/
def tmCheckA {n : Nat} (cert : CertA n) : Bool :=
  cert.box.check &&
  centerOk cert.box cert.data &&
  widthOk cert.box cert.data &&
  intervalsOk cert.data &&
  dSlackOk cert.data.w (AffineData.toJet cert.data)

/-- **`Valid` for Variant A**: the semantic bridge.  `H_int` is the *whole-box*
Hessian enclosure (HOL `second_bounded`), not a point value.  `c ∈ box` and
`width ≤ w` are checker facts, so they are not repeated here. -/
structure ValidA {n : Nat} (f : (Fin n → ℝ) → ℝ) (B : Box n) (d : AffineData n) : Prop where
  /-- `f(c) ∈ f_int`. -/
  f_mem : d.fint.toQI.mem (f d.cR)
  /-- `∂_i f(c) ∈ g_int_i`. -/
  g_mem : ∀ i, (d.gint i).toQI.mem (partial1 i f d.cR)
  /-- **Whole-box** Hessian inclusion (HOL `second_bounded`). -/
  h_mem : ∀ x ∈ B.toSet, ∀ i j (hij : j ≤ i), (d.Hint i j).toQI.mem (partial2 j i f x)
  /-- `f` is `C²` on the box. -/
  diff2c : ∀ x ∈ B.toSet, ContDiffAt ℝ 2 f x

/-- **`tmCheckA_sound`**: a passing Variant A certificate plus `ValidA` proves
`f > 0` on the box.  The semantic work is the landed HOL Taylor pair
(`pos_of_slackN` over `HOL2JetN`); the new content is the data-to-carrier glue
and the box/width discharge of `hconv`/`hw`. -/
theorem tmCheckA_sound {n : Nat} {f : (Fin n → ℝ) → ℝ} {cert : CertA n}
    (hV : ValidA f cert.box cert.data)
    (hck : tmCheckA cert = true) :
    ∀ x ∈ cert.box.toSet, 0 < f x := by
  -- Decode the data checks.
  unfold tmCheckA at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨hbox, hcenter⟩, hwidth⟩, _hintervals⟩, hslackok⟩ := hck
  have hcenterQ := (centerOk_eq_true).mp hcenter
  have hwidthQ := (widthOk_eq_true).mp hwidth
  have _hboxValid : cert.box.valid := (Box.check_eq_true).mp hbox
  -- Build the landed HOL carrier from the certificate data.
  let X : Jet n := AffineData.toJet cert.data
  let wQ : Fin n → ℚ := fun i => (cert.data.w i).toQ
  let J : HOL2JetN cert.box.toSet cert.data.cR wQ f :=
    { v := cert.data.fint.toQI
      g := fun i => (cert.data.gint i).toQI
      e := fun i j _ => (cert.data.Hint i j).toQI
      hc := AffineData.centerMem hcenterQ
      diff2c := hV.diff2c
      v_mem := hV.f_mem
      g_mem := hV.g_mem
      e_mem := hV.h_mem }
  have ha : JetEqN J X :=
    ⟨rfl, fun i => rfl, fun i j => by
      unfold eLN Jet.eL
      by_cases h : j ≤ i
      · simp [J, X, AffineData.toJet, h]
      · simp [J, X, AffineData.toJet, h]⟩
  have hW : ∀ i, (cert.data.w i).toQ = wQ i := fun i => rfl
  have hslack : 0 < slackN J := slack_of_checkN ha hW hslackok
  -- Box geometry discharges `hconv` and `hw`.
  have hconv : ∀ x ∈ cert.box.toSet, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun i => cert.data.cR i + t * (x i - cert.data.cR i)) ∈ cert.box.toSet :=
    fun x hx => cert.box.convex_combo hx (AffineData.centerMem hcenterQ)
  have hw : ∀ x ∈ cert.box.toSet, ∀ i, |x i - cert.data.cR i| ≤ (wQ i : ℝ) := by
    intro x hx i
    have h1 := cert.box.abs_sub_le_width cert.data.c (x := x) hx i
    have h2 : (cert.box.width cert.data.c i).toQ ≤ (cert.data.w i).toQ :=
      (hwidthQ i).2
    have h3 : ((cert.box.width cert.data.c i).toQ : ℝ)
        ≤ ((cert.data.w i).toQ : ℝ) := by exact_mod_cast h2
    exact le_trans h1 h3
  exact pos_of_slackN J hconv hw hslack

/-! ## Axiom audit -/

#print axioms tmCheckA_sound

end Kepler.Text.TaylorCert
