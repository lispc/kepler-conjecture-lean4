/-
Kepler.Text.TaylorSecond.Hess829.PevS — lane `829-hessian-dag-w1` (2026-12-03),
Phase 2 (polynomial-evaluation specialization, fixed 2⁻²⁵⁶ grid).

Two value-preserving specializations of the atom evaluator, layered on the
Phase-1 shared atom environment:

* **⑤ sign fast path** (`qmulS`): when both interval lower ends are certified
  non-negative (and the intervals well-formed), the four-endpoint product
  collapses to `[lo·lo, hi·hi]`; `qmulS_eq` proves the result **literally
  equal** to `qmul` unconditionally (the guard is re-checked at every call).
* **① degree-aware fuel** (`pevT1S`): tables of formal degree < 3 do not need
  the full fuel-3 Taylor-1 recursion — the extra levels are value-identical
  (`C0lit`/`C1lit`/`C2lit`: the Taylor-1 radius of a constant table is zero,
  so the extra Taylor step is the identity after the outward round; the round
  normalises representations, so the equalities are **literal**).  The fuel
  is selected by decidable structural predicates (`deg0B/1B/2B`) and
  `pevT1S_eq : pevT1S bx p = pevT1 bx p` is unconditional.

Everything else (grid, QR/QI rounding, boxes, guards, certificate data) is
untouched; `checkLeafS` is `checkLeafA` over the specialized environment,
with `checkLeafS_eq` transporting value equality back to Phase 1 (hence to
the baseline checker).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.DagA

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.HOL2 (roundB)
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## toQ-equivalence, rounding congruence, grid identity -/

/-- Endpoint-value equality of intervals. -/
def QEq (A B : QI) : Prop := A.lo.toQ = B.lo.toQ ∧ A.hi.toQ = B.hi.toQ

/-- The grid round is determined by the endpoint values. -/
theorem roundQI_congr {I J : QI} (h : QEq I J) : roundQI I = roundQI J := by
  obtain ⟨hlo, hhi⟩ := h
  have e1 : Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1)
      = Int.ediv (J.lo.n * (roundB : Int)) ((J.lo.d : Int) + 1) := by
    have c1 : ((Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1) : Int) : ℚ)
        = ((Int.ediv (J.lo.n * (roundB : Int)) ((J.lo.d : Int) + 1) : Int) : ℚ) := by
      rw [ediv_grid_lo, ediv_grid_lo]
      have h2 : ((I.lo.n : ℚ) / ((I.lo.d : ℚ) + 1))
          = ((J.lo.n : ℚ) / ((J.lo.d : ℚ) + 1)) := by
        have h3 := hlo
        simp only [QR.toQ] at h3
        push_cast at h3
        exact h3
      rw [h2]
    exact_mod_cast c1
  have e2 : -Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1)
      = -Int.ediv (-(J.hi.n * (roundB : Int))) ((J.hi.d : Int) + 1) := by
    have c2 : ((-Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1) : Int) : ℚ)
        = ((-Int.ediv (-(J.hi.n * (roundB : Int))) ((J.hi.d : Int) + 1) : Int) : ℚ) := by
      rw [ediv_grid_hi, ediv_grid_hi]
      have h2 : ((I.hi.n : ℚ) / ((I.hi.d : ℚ) + 1))
          = ((J.hi.n : ℚ) / ((J.hi.d : ℚ) + 1)) := by
        have h3 := hhi
        simp only [QR.toQ] at h3
        push_cast at h3
        exact h3
      rw [h2]
    exact_mod_cast c2
  simp only [roundQI, e1, e2]

/-- Rounding is the identity on grid-aligned intervals. -/
theorem roundQI_self (I : QI) (hlo : I.lo.d = roundB - 1) (hhi : I.hi.d = roundB - 1) :
    roundQI I = I := by
  have h : roundB - 1 + 1 = roundB := Nat.sub_add_cancel (by norm_num [roundB])
  have hB : ((roundB - 1 : Nat) : Int) + 1 = (roundB : Int) := by
    have h2 : ((roundB - 1 + 1 : Nat) : Int) = (roundB : Int) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have hB0 : (roundB : Int) ≠ 0 := by norm_num [roundB]
  obtain ⟨lo, hi⟩ := I
  have h1 : Int.ediv (lo.n * (roundB : Int)) ((lo.d : Int) + 1) = lo.n := by
    rw [hlo, hB]
    exact Int.mul_ediv_cancel _ hB0
  have h2 : -Int.ediv (-(hi.n * (roundB : Int))) ((hi.d : Int) + 1) = hi.n := by
    rw [hhi, hB, ← neg_mul]
    exact (congrArg Neg.neg (Int.mul_ediv_cancel _ hB0)).trans (neg_neg _)
  have hlo2 : (⟨lo.n, roundB - 1⟩ : QR) = lo := by
    have hlo' : lo.d = roundB - 1 := hlo
    cases lo with
    | mk n d =>
        simp only at hlo'
        rw [← hlo']
  have hhi2 : (⟨hi.n, roundB - 1⟩ : QR) = hi := by
    have hhi' : hi.d = roundB - 1 := hhi
    cases hi with
    | mk n d =>
        simp only at hhi'
        rw [← hhi']
  simp only [roundQI, h1, h2, hlo2, hhi2]

theorem QR_max_self (a : QR) : QR.max a a = a := by
  simp [QR.max]

theorem QR_min_self (a : QR) : QR.min a a = a := by
  simp [QR.min]

theorem qinter_self (A : QI) : qinter A A = A := by
  simp only [qinter, QR_max_self, QR_min_self]

/-- The zero constant has zero endpoints. -/
theorem qconst_zero_toQ :
    (qconst ⟨0, 0⟩ : QI).lo.toQ = 0 ∧ (qconst ⟨0, 0⟩ : QI).hi.toQ = 0 := by
  constructor <;> norm_num [qconst, QI.const, QR.toQ]

/-- The zero constant's `iabs` is zero. -/
theorem qconst_zero_iabs : (qconst ⟨0, 0⟩ : QI).iabs.toQ = 0 := by
  simp only [qconst, QI.const, QI.iabs, toQ_max, toQ_neg]
  norm_num [QR.toQ]

/-- Rounding a zero-valued interval keeps endpoint values zero. -/
theorem roundQI_toQ_of_zero {I : QI} (hlo : I.lo.toQ = 0) (hhi : I.hi.toQ = 0) :
    QEq (roundQI I) I := by
  constructor
  · show ((Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1) : Int) : ℚ)
        / (((roundB - 1 : Nat) : ℚ) + 1) = I.lo.toQ
    rw [ediv_grid_lo]
    have h2 : ((I.lo.n : ℚ) / ((I.lo.d : ℚ) + 1)) = I.lo.toQ := rfl
    rw [h2, hlo]
    norm_num
  · show ((-Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1) : Int) : ℚ)
        / (((roundB - 1 : Nat) : ℚ) + 1) = I.hi.toQ
    rw [ediv_grid_hi]
    have h2 : ((I.hi.n : ℚ) / ((I.hi.d : ℚ) + 1)) = I.hi.toQ := rfl
    rw [h2, hhi]
    norm_num

/-- `iabs` respects endpoint-value equality. -/
theorem qiabs_toQ_congr {A B : QI} (h : QEq A B) : A.iabs.toQ = B.iabs.toQ := by
  obtain ⟨h1, h2⟩ := h
  simp only [QI.iabs, toQ_max, toQ_neg, h1, h2]

/-! ## ⑤ the sign fast path for multiplication -/

/-- Decidable non-negativity of a `QR`. -/
def dNonnegQ (x : QR) : Bool := decide (0 ≤ x.n)

theorem dNonnegQ_sound {x : QR} (h : dNonnegQ x = true) : (0:ℚ) ≤ x.toQ := by
  simp only [dNonnegQ, decide_eq_true_eq] at h
  simp only [QR.toQ]
  apply div_nonneg (by exact_mod_cast h)
  positivity

/-- The four-endpoint product collapses on certified non-negative inputs. -/
theorem QI.mul_nonneg (I J : QI)
    (hI0 : (0:ℚ) ≤ I.lo.toQ) (hJ0 : (0:ℚ) ≤ J.lo.toQ)
    (hI : I.lo.toQ ≤ I.hi.toQ) (hJ : J.lo.toQ ≤ J.hi.toQ) :
    I.mul J = ⟨I.lo.mul J.lo, I.hi.mul J.hi⟩ := by
  have le12 : (I.lo.mul J.lo).le (I.lo.mul J.hi) = true := by
    rw [toQ_le, toQ_mul, toQ_mul]
    exact mul_le_mul_of_nonneg_left hJ hI0
  have le34 : (I.hi.mul J.lo).le (I.hi.mul J.hi) = true := by
    rw [toQ_le, toQ_mul, toQ_mul]
    exact mul_le_mul_of_nonneg_left hJ (le_trans hI0 hI)
  have le13 : (I.lo.mul J.lo).le (I.hi.mul J.lo) = true := by
    rw [toQ_le, toQ_mul, toQ_mul]
    exact mul_le_mul_of_nonneg_right hI hJ0
  have le24 : (I.lo.mul J.hi).le (I.hi.mul J.hi) = true := by
    rw [toQ_le, toQ_mul, toQ_mul]
    exact mul_le_mul_of_nonneg_right hI (le_trans hJ0 hJ)
  simp only [QI.mul, QR.min, QR.max, le12, le34, le13, le24, if_true, if_false,
    reduceIte]

/-- **⑤ sign fast path**: two-endpoint product when both lower ends are
certified non-negative; the full product otherwise. -/
def qmulS (A B : QI) : QI :=
  if dNonnegQ A.lo && dNonnegQ B.lo && A.lo.le A.hi && B.lo.le B.hi then
    roundQI ⟨A.lo.mul B.lo, A.hi.mul B.hi⟩
  else qmul A B

/-- **The fast path is literally the baseline product** (unconditionally —
the guard is re-checked at every call). -/
theorem qmulS_eq (A B : QI) : qmulS A B = qmul A B := by
  unfold qmulS
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA0, hB0⟩, hAle⟩, hBle⟩ := h
    rw [← QI.mul_nonneg A B (dNonnegQ_sound hA0) (dNonnegQ_sound hB0)
      ((toQ_le _ _).mp hAle) ((toQ_le _ _).mp hBle)]
    rfl
  · rfl

/-! ## The specialized scan stack -/

/-- `qpowI` with the fast product. -/
def qpowIS (b : QR) : ℕ → QI
  | 0 => qconst ⟨1, 0⟩
  | e + 1 => qmulS (qpowIS b e) (qconst b)

theorem qpowIS_eq (b : QR) (e : ℕ) : qpowIS b e = qpowI b e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [qpowIS, qpowI, qmulS_eq, ih]

/-- Power brackets with the fast product. -/
def powIVS (bx : QBox) (j : Fin 6) (e : ℕ) : QI :=
  ⟨(qpowIS (bx.lo j) e).lo, (qpowIS (bx.hi j) e).hi⟩

theorem powIVS_eq (bx : QBox) (j : Fin 6) (e : ℕ) : powIVS bx j e = powIV bx j e := by
  rw [powIVS, powIV, qpowIS_eq, qpowIS_eq]

/-- Monomial term with the fast product. -/
def termWithS (pw : Fin 6 → ℕ → QI) (e : Mono6) (c : QR) : QI :=
  qmulS (qmulS (qmulS (qmulS (qmulS (qmulS (qconst c) (pw 0 (e 0))) (pw 1 (e 1)))
    (pw 2 (e 2))) (pw 3 (e 3))) (pw 4 (e 4))) (pw 5 (e 5))

theorem termWithS_eq (pw : Fin 6 → ℕ → QI) (e : Mono6) (c : QR) :
    termWithS pw e c = termWith pw e c := by
  simp only [termWithS, termWith, qmulS_eq]

/-- Table scan with the fast product. -/
def pevWithS (pw : Fin 6 → ℕ → QI) : Poly6 → QI
  | [] => qconst ⟨0, 0⟩
  | t :: tl => qadd (pevWithS pw tl) (termWithS pw t.1 t.2)

theorem pevWithS_eq (pw : Fin 6 → ℕ → QI) (p : Poly6) :
    pevWithS pw p = pevWith pw p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      rw [pevWithS, pevWith, ih, termWithS_eq]

/-- Monomial enclosure, specialized. -/
def pevMonoS (bx : QBox) (p : Poly6) : QI := pevWithS (powIVS bx) p

theorem pevMonoS_eq (bx : QBox) (p : Poly6) : pevMonoS bx p = pevMono bx p := by
  have h : powIVS bx = powIV bx := funext fun j => funext fun e => powIVS_eq bx j e
  rw [pevMonoS, pevMono, h, pevWithS_eq]

/-- Point evaluation, specialized. -/
def pevPointS (bx : QBox) (p : Poly6) : QI := pevWithS (fun j e => qpowIS (bx.c j) e) p

theorem pevPointS_eq (bx : QBox) (p : Poly6) : pevPointS bx p = pevPoint bx p := by
  have h : (fun j e => qpowIS (bx.c j) e) = (fun j e => qpowI (bx.c j) e) :=
    funext fun j => funext fun e => qpowIS_eq _ e
  rw [pevPointS, pevPoint, h, pevWithS_eq]

/-- Taylor-1 recursion, specialized. -/
def pevT1DS : ℕ → QBox → Poly6 → QI
  | 0, bx, p => pevMonoS bx p
  | d + 1, bx, p =>
      let grad : Poly6 → QI := fun q => pevT1DS d bx q
      let rad := t1radG bx grad p
      let pc := pevPointS bx p
      qinter (roundQI ⟨pc.lo.sub rad, pc.hi.add rad⟩) (pevMonoS bx p)

theorem pevT1DS_eq (d : ℕ) (bx : QBox) (p : Poly6) :
    pevT1DS d bx p = pevT1D d bx p := by
  induction d generalizing p with
  | zero => exact pevMonoS_eq bx p
  | succ d ih =>
      have hg : (fun q => pevT1DS d bx q) = (fun q => pevT1D d bx q) :=
        funext fun q => ih q
      rw [pevT1DS, pevT1D, pevMonoS_eq, pevPointS_eq, hg]

/-! ## ① degree collapse -/

/-- All exponents zero (a "constant" table). -/
def deg0B (p : Poly6) : Bool := p.all fun t => monoBeq t.1 (fun _ => 0)

/-- All formal partials are constant. -/
def deg1B (p : Poly6) : Bool := (List.finRange 6).all fun j => deg0B (p.pdiff j)

/-- All formal partials are degree ≤ 1. -/
def deg2B (p : Poly6) : Bool := (List.finRange 6).all fun j => deg1B (p.pdiff j)

theorem deg0B_exps {p : Poly6} (h : deg0B p = true) :
    ∀ t ∈ p, ∀ j, t.1 j = 0 := by
  simp only [deg0B, List.all_eq_true] at h
  intro t ht j
  have h1 := monoBeq_eq (h t ht)
  rw [h1]

theorem deg0B_pdiff_nil {p : Poly6} (h : deg0B p = true) (j : Fin 6) :
    p.pdiff j = [] := by
  simp only [Poly6.pdiff, List.filterMap_eq_nil_iff]
  intro t ht
  have h0 := deg0B_exps h t ht j
  simp [h0]

theorem deg0B_deg1B {p : Poly6} (h : deg0B p = true) : deg1B p = true := by
  simp only [deg1B, List.all_eq_true]
  intro j _
  rw [deg0B_pdiff_nil h j]
  rfl

theorem deg0B_deg2B {p : Poly6} (h : deg0B p = true) : deg2B p = true := by
  simp only [deg2B, List.all_eq_true]
  intro j _
  simp only [deg1B, List.all_eq_true]
  intro k _
  have hnil : p.pdiff j = [] := deg0B_pdiff_nil h j
  rw [hnil]
  rfl

theorem deg1B_deg2B {p : Poly6} (h : deg1B p = true) : deg2B p = true := by
  simp only [deg1B, List.all_eq_true] at h
  simp only [deg2B, List.all_eq_true]
  intro j _
  simp only [deg1B, List.all_eq_true]
  intro k _
  have hnil : (p.pdiff j).pdiff k = [] := by
    simp only [Poly6.pdiff, List.filterMap_eq_nil_iff]
    intro t ht
    have h0 := deg0B_exps (h j (List.mem_finRange j)) t ht k
    simp [h0]
  rw [hnil]
  rfl

/-- The Taylor-1 radius is zero-valued when all gradient enclosures are. -/
theorem rad_toQ_zero (bx : QBox) (grad : Poly6 → QI) (p : Poly6)
    (hg : ∀ j, (grad (p.pdiff j)).iabs.toQ = 0) :
    (t1radG bx grad p).toQ = 0 := by
  simp only [t1radG]
  simp only [toQ_add, toQ_mul]
  rw [hg 0, hg 1, hg 2, hg 3, hg 4, hg 5]
  norm_num [QR.toQ]

/-- `t1radG` respects endpoint-value equality of the gradient enclosures. -/
theorem t1radG_toQ_congr (bx : QBox) (p : Poly6) (grad1 grad2 : Poly6 → QI)
    (h : ∀ j, (grad1 (p.pdiff j)).iabs.toQ = (grad2 (p.pdiff j)).iabs.toQ) :
    (t1radG bx grad1 p).toQ = (t1radG bx grad2 p).toQ := by
  simp only [t1radG]
  simp only [toQ_add, toQ_mul]
  rw [h 0, h 1, h 2, h 3, h 4, h 5]

/-- Constant tables evaluate identically at every point/power family
(only exponent-0 lookups occur, and those agree). -/
theorem pevWithS_deg0 (pw1 pw2 : Fin 6 → ℕ → QI) (h01 : ∀ j, pw1 j 0 = pw2 j 0)
    (p : Poly6) (h0 : deg0B p = true) :
    pevWithS pw1 p = pevWithS pw2 p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      have he : ∀ j, e j = 0 := deg0B_exps h0 (e, c) (by simp)
      have htl : deg0B tl = true := by
        rw [deg0B, List.all_eq_true]
        intro t ht
        exact (List.all_eq_true.mp h0) t (by simp [ht])
      rw [pevWithS, pevWithS, ih htl]
      simp only [termWithS, he 0, he 1, he 2, he 3, he 4, he 5, h01 0, h01 1,
        h01 2, h01 3, h01 4, h01 5]

/-- Non-empty scans end in a rounded add: grid-aligned endpoints. -/
theorem pevWithS_grid (pw : Fin 6 → ℕ → QI) (p : Poly6) (hne : p ≠ []) :
    (pevWithS pw p).lo.d = roundB - 1 ∧ (pevWithS pw p).hi.d = roundB - 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hd tl => exact ⟨rfl, rfl⟩

/-- **C0 (literal)**: a non-empty constant table needs no Taylor step. -/
theorem C0lit (bx : QBox) {p : Poly6} (h0 : deg0B p = true) (hne : p ≠ []) :
    pevT1DS 1 bx p = pevT1DS 0 bx p := by
  have hg : ∀ j, ((fun q => pevT1DS 0 bx q) (p.pdiff j)).iabs.toQ = 0 := by
    intro j
    rw [deg0B_pdiff_nil h0 j]
    exact qconst_zero_iabs
  have hrad : (t1radG bx (fun q => pevT1DS 0 bx q) p).toQ = 0 :=
    rad_toQ_zero bx _ p hg
  have hpc : pevPointS bx p = pevMonoS bx p :=
    pevWithS_deg0 (fun j e => qpowIS (bx.c j) e) (powIVS bx) (fun j => rfl) p h0
  have hq : QEq ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 0 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 0 bx q) p))⟩
      ⟨((pevPointS bx p).lo), ((pevPointS bx p).hi)⟩ := by
    constructor
    · show ((pevPointS bx p).lo.sub _).toQ = _
      rw [toQ_sub, hrad]
      ring
    · show ((pevPointS bx p).hi.add _).toQ = _
      rw [toQ_add, hrad]
      ring
  have hgrid : roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 0 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 0 bx q) p))⟩
      = pevPointS bx p := by
    rw [roundQI_congr hq]
    exact roundQI_self _ (pevWithS_grid _ p hne).1 (pevWithS_grid _ p hne).2
  show qinter (roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 0 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 0 bx q) p))⟩)
      (pevMonoS bx p) = pevMonoS bx p
  rw [hgrid, hpc, qinter_self]

/-- **C0 (value form)**: constant tables (possibly empty) agree up to
endpoint values at fuels 0 and 1. -/
theorem C0Q (bx : QBox) {p : Poly6} (h0 : deg0B p = true) :
    QEq (pevT1DS 1 bx p) (pevT1DS 0 bx p) := by
  cases p with
  | nil =>
      have hz : pevPointS bx ([] : Poly6) = qconst ⟨0, 0⟩ := rfl
      have hm : pevMonoS bx ([] : Poly6) = qconst ⟨0, 0⟩ := rfl
      have hg : ∀ j, ((fun q => pevT1DS 0 bx q) (Poly6.pdiff ([] : Poly6) j)).iabs.toQ
          = 0 := by
        intro j
        exact qconst_zero_iabs
      have hrad : (t1radG bx (fun q => pevT1DS 0 bx q) ([] : Poly6)).toQ = 0 :=
        rad_toQ_zero bx _ _ hg
      show QEq (qinter (roundQI ⟨((pevPointS bx ([] : Poly6)).lo.sub
            (t1radG bx (fun q => pevT1DS 0 bx q) ([] : Poly6))),
          ((pevPointS bx ([] : Poly6)).hi.add
            (t1radG bx (fun q => pevT1DS 0 bx q) ([] : Poly6)))⟩)
          (pevMonoS bx ([] : Poly6))) (pevMonoS bx ([] : Poly6))
      rw [hz, hm]
      have hq : QEq ⟨(qconst ⟨0, 0⟩ : QI).lo.sub
            (t1radG bx (fun q => pevT1DS 0 bx q) ([] : Poly6)),
          (qconst ⟨0, 0⟩ : QI).hi.add
            (t1radG bx (fun q => pevT1DS 0 bx q) ([] : Poly6))⟩
          (qconst ⟨0, 0⟩) := by
        constructor
        · rw [toQ_sub, hrad, sub_zero]
        · rw [toQ_add, hrad, add_zero]
      rw [roundQI_congr hq]
      have hrz := roundQI_toQ_of_zero qconst_zero_toQ.1 qconst_zero_toQ.2
      constructor
      · show (qinter (roundQI (qconst ⟨0, 0⟩)) (qconst ⟨0, 0⟩)).lo.toQ = _
        simp only [qinter]
        rw [toQ_max, hrz.1, qconst_zero_toQ.1]
        norm_num
      · show (qinter (roundQI (qconst ⟨0, 0⟩)) (qconst ⟨0, 0⟩)).hi.toQ = _
        simp only [qinter]
        rw [toQ_min, hrz.2, qconst_zero_toQ.2]
        norm_num
  | cons hd tl =>
      rw [C0lit bx h0 (by simp)]
      exact ⟨rfl, rfl⟩

/-- **C1 (literal)**: degree ≤ 1 tables agree at fuels 1 and 2. -/
theorem C1lit (bx : QBox) {p : Poly6} (h1 : deg1B p = true) :
    pevT1DS 2 bx p = pevT1DS 1 bx p := by
  have h1' : ∀ j, deg0B (p.pdiff j) = true := by
    rw [deg1B, List.all_eq_true] at h1
    intro j
    exact h1 j (List.mem_finRange j)
  have hg : ∀ j, QEq (pevT1DS 1 bx (p.pdiff j)) (pevT1DS 0 bx (p.pdiff j)) :=
    fun j => C0Q bx (h1' j)
  have hrad : (t1radG bx (fun q => pevT1DS 1 bx q) p).toQ
      = (t1radG bx (fun q => pevT1DS 0 bx q) p).toQ :=
    t1radG_toQ_congr bx p _ _ (fun j => qiabs_toQ_congr (hg j))
  have hq : QEq ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 1 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 1 bx q) p))⟩
      ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 0 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 0 bx q) p))⟩ := by
    constructor
    · show _ = ((pevPointS bx p).lo.sub _).toQ
      rw [toQ_sub, toQ_sub, hrad]
    · show _ = ((pevPointS bx p).hi.add _).toQ
      rw [toQ_add, toQ_add, hrad]
  show qinter (roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 1 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 1 bx q) p))⟩)
      (pevMonoS bx p)
      = qinter (roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 0 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 0 bx q) p))⟩)
      (pevMonoS bx p)
  rw [roundQI_congr hq]

/-- **C2 (literal)**: degree ≤ 2 tables agree at fuels 2 and 3. -/
theorem C2lit (bx : QBox) {p : Poly6} (h2 : deg2B p = true) :
    pevT1DS 3 bx p = pevT1DS 2 bx p := by
  have h2' : ∀ j, deg1B (p.pdiff j) = true := by
    rw [deg2B, List.all_eq_true] at h2
    intro j
    exact h2 j (List.mem_finRange j)
  have hg : ∀ j, QEq (pevT1DS 2 bx (p.pdiff j)) (pevT1DS 1 bx (p.pdiff j)) := by
    intro j
    rw [C1lit bx (h2' j)]
    exact ⟨rfl, rfl⟩
  have hrad : (t1radG bx (fun q => pevT1DS 2 bx q) p).toQ
      = (t1radG bx (fun q => pevT1DS 1 bx q) p).toQ :=
    t1radG_toQ_congr bx p _ _ (fun j => qiabs_toQ_congr (hg j))
  have hq : QEq ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 2 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 2 bx q) p))⟩
      ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 1 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 1 bx q) p))⟩ := by
    constructor
    · show _ = ((pevPointS bx p).lo.sub _).toQ
      rw [toQ_sub, toQ_sub, hrad]
    · show _ = ((pevPointS bx p).hi.add _).toQ
      rw [toQ_add, toQ_add, hrad]
  show qinter (roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 2 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 2 bx q) p))⟩)
      (pevMonoS bx p)
      = qinter (roundQI ⟨((pevPointS bx p).lo.sub (t1radG bx (fun q => pevT1DS 1 bx q) p)),
      ((pevPointS bx p).hi.add (t1radG bx (fun q => pevT1DS 1 bx q) p))⟩)
      (pevMonoS bx p)
  rw [roundQI_congr hq]

/-- **① degree-aware atom evaluation**: the fuel is chosen by the decidable
structural degree predicates; empty tables keep the baseline path. -/
def pevT1S (bx : QBox) (p : Poly6) : QI :=
  if p.isEmpty then pevT1D 3 bx p
  else if deg0B p then pevT1DS 0 bx p
  else if deg1B p then pevT1DS 1 bx p
  else if deg2B p then pevT1DS 2 bx p
  else pevT1DS 3 bx p

/-- **The specialized atom evaluator is literally the baseline one.** -/
theorem pevT1S_eq (bx : QBox) (p : Poly6) : pevT1S bx p = pevT1 bx p := by
  have h3 : pevT1 bx p = pevT1DS 3 bx p := (pevT1DS_eq 3 bx p).symm
  unfold pevT1S
  split
  · rfl
  · rename_i hne
    split
    · rename_i h0
      have hne' : p ≠ [] := by
        intro h
        subst h
        exact hne rfl
      rw [h3, C2lit bx (deg0B_deg2B h0), C1lit bx (deg0B_deg1B h0), C0lit bx h0 hne']
    · rename_i h0
      split
      · rename_i h1
        rw [h3, C2lit bx (deg1B_deg2B h1), C1lit bx h1]
      · rename_i h1
        split
        · rename_i h2
          rw [h3, C2lit bx h2]
        · rw [h3]

/-! ## Phase-2 environment and checker -/

/-- The specialized atom environment. -/
def atomEnvOfS (tabs : List Poly6) (bx : QBox) : AtomEnv :=
  tabs.map fun t => (t, pevT1S bx t)

theorem atomEnvOfS_eq (tabs : List Poly6) (bx : QBox) :
    atomEnvOfS tabs bx = atomEnvOf tabs bx := by
  simp only [atomEnvOfS, atomEnvOf]
  apply List.map_congr_left
  intro t _
  exact congrArg (fun v => (t, v)) (pevT1S_eq bx t)

/-- The Phase-2 leaf checker: `checkLeafA` over the specialized environment. -/
def checkLeafS (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI) :
    Option (QI × (Fin 6 → QI) × (Fin 6 → Fin 6 → QI) × QR) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  let A := atomEnvOfS tabsB bx
  let Ap := atomEnvOfS tabsP pt
  let D := hEvalA bx A (.poly deltaT) brs
  let dB0 := hEvalA bx A (.poly (d4T 0)) brs
  let dB1 := hEvalA bx A (.poly (d4T 1)) brs
  let dB2 := hEvalA bx A (.poly (d4T 2)) brs
  let Dc := hEvalA pt Ap (.poly deltaT) brs
  let d40 := hEvalA pt Ap (.poly (d4T 0)) brs
  let d41 := hEvalA pt Ap (.poly (d4T 1)) brs
  let d42 := hEvalA pt Ap (.poly (d4T 2)) brs
  let Rp : Fin 3 → Option QI := fun i => hEval pt (rhoQ i) brs
  let DRp : Fin 3 → Option QI := fun i => hEval pt (drhoQ i) brs
  match guardLayerH D bx brs with
  | none => none
  | some _ =>
    match dihBoxAllH D dB0 dB1 dB2 bx brs with
    | none => none
    | some dhvB =>
      match h2AllA bx A dhvB brs with
      | none => none
      | some H2 =>
        match dihPointAllH Dc d40 d41 d42 bx brs with
        | none => none
        | some dhvC =>
          match g2AllA pt Ap dhvC brs Rp DRp with
          | none => none
          | some g2 =>
            match vEnclH bx brs Dc d40 d41 d42 Rp with
            | none => none
            | some v =>
              if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
              else none

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **Value equality of the Phase-2 checker with the Phase-1 checker.** -/
theorem checkLeafS_eq (bx : QBox) (tabsB tabsP : List Poly6) (brs : List QI) :
    checkLeafS bx tabsB tabsP brs = checkLeafA bx tabsB tabsP brs := by
  unfold checkLeafS checkLeafA
  simp only [atomEnvOfS_eq]
  try rfl

/-- **Soundness of the Phase-2 checker** (transported through both
equalities; statement unchanged). -/
theorem checkLeafS_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (tabsB tabsP : List Poly6) (brs : List QI) (hcov : CoversOk bx tabsB tabsP)
    (v : QI) (g2 : Fin 6 → QI) (H2 : Fin 6 → Fin 6 → QI) (ub : QR)
    (h : checkLeafS bx tabsB tabsP brs = some (v, g2, H2, ub)) :
    ∀ x ∈ bx.set, f2F x < 0 :=
  checkLeafA_sound bx hpos hne tabsB tabsP brs hcov v g2 H2 ub
    (checkLeafS_eq bx tabsB tabsP brs ▸ h)

#print axioms qmulS_eq
#print axioms pevT1S_eq
#print axioms checkLeafS_eq
#print axioms checkLeafS_sound

end Hess829
end Kepler.Text.TaylorSecond
