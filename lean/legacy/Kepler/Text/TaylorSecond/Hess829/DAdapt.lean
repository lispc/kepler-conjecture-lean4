/-
Kepler.Text.TaylorSecond.Hess829.DAdapt — lane `829-dyadic-backend-w1` (2026-12-04).

The adapter layer: Dyadic fast paths for the hot `QI` operations of the 829
M4b checker, in the style of Phase 2's `qmulS` — a decidable guard is
re-checked at every call and the fast path is proven **unconditionally
literally equal** to the baseline operation, so every soundness theorem
above the arithmetic layer transports unchanged.

Guard `dAlignQ` (`d == roundB - 1`, a `Nat.beq` — free in the kernel):
every `roundQI`-produced value is grid-aligned, and the certificate
constants (box corners `2^49`, integer coefficients, centres `2^99`) are
exactly pre-aligned once by `qalign` (value-preserving, kernel-cached per
distinct constant).  Values that are not grid-representable (c1/π/atan
decimal brackets, the exact Taylor radius) take the baseline path.

DESIGN NOTE (measured, `Evidence.md` §1): the first version of this adapter
guarded on `dPow2Q` (`Nat.log2`-based, arbitrary dyadic exponents).  In the
4.32.2 kernel `Nat.log2` on 256-bit numbers costs ~0.7 ms per distinct call
(not effectively accelerated), and the guard + `ofQR` recomputation made
every fast op ~8× SLOWER than the baseline (ProbeEnvF 118 s vs ProbeEnvS
24.7 s).  The aligned-only guard below needs no `log2` in the hot path.

The fast paths execute the Dyadic backend (`Dyad.lean`) at the fixed grid
exponent: exact aligned add, exact product + value `min4`/`max4` (equal
denominators ⇒ `Int` compares), directed grid rounding (`gridFloor`/
`gridCeil` = `Int.ediv` by `2^256`, floor semantics) — no denominator
multiplication, no cross-product comparisons, no large-divisor division.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.Dyad
import Kepler.Text.TaylorSecond.Hess829.PevS

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.HOL2 (roundB)

set_option autoImplicit false

/-! ## The alignment guard and the exact `QR → DY` reading -/

/-- Alignment guard: the offset denominator is `roundB - 1` (value on the
`2^-256` grid).  `Nat.beq` on literals — free in the kernel. -/
def dAlignQ (q : QR) : Bool := q.d == roundB - 1

theorem dAlignQ_spec {q : QR} (h : dAlignQ q = true) : q.d = roundB - 1 := by
  simp only [dAlignQ, beq_iff_eq] at h
  exact h

/-! ## Exact pre-alignment of dyadic constants (rare path; `log2` allowed) -/

/-- Dyadic guard: `d + 1` is a power of two. -/
def dPow2Q (q : QR) : Bool := (2 : Nat) ^ Nat.log2 (q.d + 1) == q.d + 1

/-- The dyadic exponent of a guarded `QR` (`d + 1 = 2^k`). -/
def dExpQ (q : QR) : Nat := Nat.log2 (q.d + 1)

theorem dPow2Q_spec {q : QR} (h : dPow2Q q = true) : q.d + 1 = 2 ^ dExpQ q := by
  simp only [dPow2Q, beq_iff_eq] at h
  exact h.symm

/-- Exact grid alignment of a dyadic-representable constant
(value-preserving; identity on non-dyadic or too-fine values).  Runs once
per distinct constant (kernel-cached). -/
def qalign (q : QR) : QR :=
  if dPow2Q q && decide (dExpQ q ≤ 256) then
    ⟨Int.shiftLeft q.n (256 - dExpQ q), roundB - 1⟩
  else q

theorem qalign_toQ (q : QR) : (qalign q).toQ = q.toQ := by
  unfold qalign
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hk⟩ := h
    have hs := dPow2Q_spec h2
    have hB : (((roundB - 1 : Nat)) : ℚ) + 1 = (roundB : ℚ) := roundQI_dsucc
    have h3 : ((roundB : ℚ)) = (2 : ℚ) ^ (((256 : Nat)) : Int) := by
      have h1 : ((roundB : ℚ)) = (2 : ℚ) ^ (256 : Nat) := by norm_num [roundB]
      rw [h1, zpow_natCast]
    have h4 : ((q.d : ℚ) + 1) = (2 : ℚ) ^ ((dExpQ q : Nat) : Int) := by
      have h1 : ((q.d + 1 : Nat) : ℚ) = (2 : ℚ) ^ (dExpQ q) := by
        rw [hs]
        push_cast
        ring
      have h2 : ((q.d + 1 : Nat) : ℚ) = (q.d : ℚ) + 1 := by push_cast; ring
      rw [← h2, h1, zpow_natCast]
    have h5 : (2 : ℚ) ^ (((256 : Nat)) : Int)
        = 2 ^ ((256 - dExpQ q : Nat) : Int) * 2 ^ ((dExpQ q : Nat) : Int) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 1
      have h6 : (256 : Nat) = (256 - dExpQ q) + dExpQ q := by omega
      exact_mod_cast congrArg (fun n : Nat => (n : Int)) h6
    simp only [QR.toQ]
    rw [hB, h3, DY.cast_shiftLeft, h5,
      mul_comm (2 ^ ((256 - dExpQ q : Nat) : Int)) (2 ^ ((dExpQ q : Nat) : Int)),
      mul_div_mul_right _ _ (ne_of_gt (by positivity : (0 : ℚ) < 2 ^ ((256 - dExpQ q : Nat) : Int))),
      ← h4]
  · rfl

/-- Constant with exact grid alignment (value-preserving). -/
def qconstF (c : QR) : QI := qconst (qalign c)

theorem qconstF_QEq (c : QR) : QEq (qconstF c) (qconst c) :=
  ⟨qalign_toQ c, qalign_toQ c⟩

/-! ## Grid representatives -/

/-- A grid mantissa as a `QR` (offset denominator `roundB - 1`). -/
def qrOfGrid (m : Int) : QR := ⟨m, roundB - 1⟩

theorem toQ_qrOfGrid (m : Int) : (qrOfGrid m).toQ = (m : ℚ) / (roundB : ℚ) := by
  simp only [qrOfGrid, QR.toQ]
  rw [roundQI_dsucc]

/-- Two grid-aligned `QR`s with equal values are equal. -/
theorem QR_eq_of_grid_toQ {a b : QR} (ha : a.d = roundB - 1) (hb : b.d = roundB - 1)
    (h : a.toQ = b.toQ) : a = b := by
  have hB : (((roundB - 1 : Nat)) : ℚ) + 1 = (roundB : ℚ) := roundQI_dsucc
  have hB0 : (roundB : ℚ) ≠ 0 := roundB_ne
  simp only [QR.toQ, ha, hb, hB] at h
  have h2 : (a.n : ℚ) = (b.n : ℚ) := by
    have h3 : ((a.n : ℚ) / (roundB : ℚ)) * (roundB : ℚ)
        = ((b.n : ℚ) / (roundB : ℚ)) * (roundB : ℚ) := by rw [h]
    rwa [div_mul_cancel₀ _ hB0, div_mul_cancel₀ _ hB0] at h3
  have h4 : a.n = b.n := by exact_mod_cast h2
  have h5 : a.d = b.d := by rw [ha, hb]
  cases a with
  | mk an ad =>
    cases b with
    | mk bn bd =>
      simp only [QR.mk.injEq]
      exact ⟨h4, h5⟩

theorem qrOfGrid_d (m : Int) : (qrOfGrid m).d = roundB - 1 := rfl

theorem roundQI_lo_d (I : QI) : (roundQI I).lo.d = roundB - 1 := rfl

theorem roundQI_hi_d (I : QI) : (roundQI I).hi.d = roundB - 1 := rfl

theorem QEq.refl (A : QI) : QEq A A := ⟨rfl, rfl⟩

theorem QEq.of_eq {A B : QI} (h : A = B) : QEq A B :=
  ⟨congrArg (fun X => X.lo.toQ) h, congrArg (fun X => X.hi.toQ) h⟩

/-! ## Congruence: rounded ops depend only on endpoint values -/

theorem qadd_congr {A A' B B' : QI} (hA : QEq A A') (hB : QEq B B') :
    qadd A B = qadd A' B' := by
  apply roundQI_congr
  constructor
  · show (A.lo.add B.lo).toQ = (A'.lo.add B'.lo).toQ
    rw [Wt0Jet.toQ_add, Wt0Jet.toQ_add, hA.1, hB.1]
  · show (A.hi.add B.hi).toQ = (A'.hi.add B'.hi).toQ
    rw [Wt0Jet.toQ_add, Wt0Jet.toQ_add, hA.2, hB.2]

theorem qmul_congr {A A' B B' : QI} (hA : QEq A A') (hB : QEq B B') :
    qmul A B = qmul A' B' := by
  apply roundQI_congr
  constructor
  · show (QR.min (QR.min (A.lo.mul B.lo) (A.lo.mul B.hi))
        (QR.min (A.hi.mul B.lo) (A.hi.mul B.hi))).toQ
        = (QR.min (QR.min (A'.lo.mul B'.lo) (A'.lo.mul B'.hi))
        (QR.min (A'.hi.mul B'.lo) (A'.hi.mul B'.hi))).toQ
    rw [Wt0Jet.toQ_min4, Wt0Jet.toQ_min4]
    simp only [Wt0Jet.toQ_mul, hA.1, hA.2, hB.1, hB.2]
  · show (QR.max (QR.max (A.lo.mul B.lo) (A.lo.mul B.hi))
        (QR.max (A.hi.mul B.lo) (A.hi.mul B.hi))).toQ
        = (QR.max (QR.max (A'.lo.mul B'.lo) (A'.lo.mul B'.hi))
        (QR.max (A'.hi.mul B'.lo) (A'.hi.mul B'.hi))).toQ
    rw [Wt0Jet.toQ_max4, Wt0Jet.toQ_max4]
    simp only [Wt0Jet.toQ_mul, hA.1, hA.2, hB.1, hB.2]

/-! ## The fast operations -/

/-- Fast outward-rounded add: raw-mantissa Dyadic path on grid-aligned
inputs (aligned add is exact: one `Int` add per endpoint), baseline
otherwise. -/
def qaddF (A B : QI) : QI :=
  if dAlignQ A.lo && dAlignQ A.hi && dAlignQ B.lo && dAlignQ B.hi then
    ⟨qrOfGrid (A.lo.n + B.lo.n), qrOfGrid (A.hi.n + B.hi.n)⟩
  else qadd A B

/-- **The fast add is literally the baseline add** (unconditionally — the
guard is re-checked at every call). -/
theorem qaddF_eq (A B : QI) : qaddF A B = qadd A B := by
  unfold qaddF
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hAlo, hAhi⟩, hBlo⟩, hBhi⟩ := h
    have hlo : qrOfGrid (A.lo.n + B.lo.n) = (qadd A B).lo := by
      apply QR_eq_of_grid_toQ (qrOfGrid_d _) (roundQI_lo_d _)
      rw [toQ_qrOfGrid]
      have hR : ((roundQI (A.add B)).lo).toQ
          = ((Int.ediv ((A.add B).lo.n * (roundB : Int))
              (((A.add B).lo.d : Int) + 1) : Int) : ℚ) / (roundB : ℚ) := by
        rw [show (roundQI (A.add B)).lo
            = qrOfGrid (Int.ediv ((A.add B).lo.n * (roundB : Int))
              (((A.add B).lo.d : Int) + 1)) from rfl]
        exact toQ_qrOfGrid _
      rw [hR, ediv_grid_lo]
      have hval : (((A.add B).lo.n : ℚ)) / (((A.add B).lo.d : ℚ) + 1)
          = ((A.lo.n + B.lo.n : Int) : ℚ) / (roundB : ℚ) := by
        have h1 : (((A.add B).lo.n : ℚ)) / (((A.add B).lo.d : ℚ) + 1)
            = A.lo.toQ + B.lo.toQ := Wt0Jet.toQ_add A.lo B.lo
        rw [h1]
        have ha : A.lo.toQ = (A.lo.n : ℚ) / (roundB : ℚ) := by
          simp only [QR.toQ, dAlignQ_spec hAlo, roundQI_dsucc]
        have hb : B.lo.toQ = (B.lo.n : ℚ) / (roundB : ℚ) := by
          simp only [QR.toQ, dAlignQ_spec hBlo, roundQI_dsucc]
        rw [ha, hb, ← add_div]
        push_cast
        ring
      rw [hval, div_mul_cancel₀ _ roundB_ne, Int.floor_intCast]
    have hhi : qrOfGrid (A.hi.n + B.hi.n) = (qadd A B).hi := by
      apply QR_eq_of_grid_toQ (qrOfGrid_d _) (roundQI_hi_d _)
      rw [toQ_qrOfGrid]
      have hR : ((roundQI (A.add B)).hi).toQ
          = ((-Int.ediv (-((A.add B).hi.n * (roundB : Int)))
              (((A.add B).hi.d : Int) + 1) : Int) : ℚ) / (roundB : ℚ) := by
        rw [show (roundQI (A.add B)).hi
            = qrOfGrid (-Int.ediv (-((A.add B).hi.n * (roundB : Int)))
              (((A.add B).hi.d : Int) + 1)) from rfl]
        exact toQ_qrOfGrid _
      rw [hR, ediv_grid_hi]
      have hval : (((A.add B).hi.n : ℚ)) / (((A.add B).hi.d : ℚ) + 1)
          = ((A.hi.n + B.hi.n : Int) : ℚ) / (roundB : ℚ) := by
        have h1 : (((A.add B).hi.n : ℚ)) / (((A.add B).hi.d : ℚ) + 1)
            = A.hi.toQ + B.hi.toQ := Wt0Jet.toQ_add A.hi B.hi
        rw [h1]
        have ha : A.hi.toQ = (A.hi.n : ℚ) / (roundB : ℚ) := by
          simp only [QR.toQ, dAlignQ_spec hAhi, roundQI_dsucc]
        have hb : B.hi.toQ = (B.hi.n : ℚ) / (roundB : ℚ) := by
          simp only [QR.toQ, dAlignQ_spec hBhi, roundQI_dsucc]
        rw [ha, hb, ← add_div]
        push_cast
        ring
      rw [hval]
      have h2 : ((A.hi.n + B.hi.n : Int) : ℚ) / (roundB : ℚ) * (roundB : ℚ)
          = ((A.hi.n + B.hi.n : Int) : ℚ) := div_mul_cancel₀ _ roundB_ne
      rw [h2, Int.ceil_intCast]
    have hself : qadd A B = ⟨(qadd A B).lo, (qadd A B).hi⟩ := rfl
    rw [hself, ← hlo, ← hhi]
  · rfl

/-- Fast outward-rounded sub (via the fast add; `qneg` is exact). -/
def qsubF (A B : QI) : QI := qaddF A (qneg B)

theorem qsubF_eq (A B : QI) : qsubF A B = qsub A B := by
  rw [qsubF, qaddF_eq]
  rfl

private theorem div_le_div_right₀ {a b D : ℚ} (hD : 0 < D) :
    a / D ≤ b / D ↔ a ≤ b := by
  rw [div_le_div_iff₀ hD hD, mul_comm a D, mul_comm b D, mul_le_mul_iff_right₀ hD]

/-- Division by a positive common denominator reflects `min`. -/
theorem min_div_right {p1 p2 D : ℚ} (hD : 0 < D) :
    min (p1 / D) (p2 / D) = min p1 p2 / D := by
  by_cases h : p1 ≤ p2
  · rw [min_eq_left h, min_eq_left ((div_le_div_right₀ hD).mpr h)]
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right (le_of_not_ge (fun hh => h ((div_le_div_right₀ hD).mp hh)))]

/-- Division by a positive common denominator reflects `max`. -/
theorem max_div_right {p1 p2 D : ℚ} (hD : 0 < D) :
    max (p1 / D) (p2 / D) = max p1 p2 / D := by
  by_cases h : p1 ≤ p2
  · rw [max_eq_right h, max_eq_right ((div_le_div_right₀ hD).mpr h)]
  · rw [max_eq_left (le_of_not_ge h),
      max_eq_left (le_of_not_ge (fun hh => h ((div_le_div_right₀ hD).mp hh)))]

/-- Fast outward-rounded mul: raw-mantissa Dyadic path on grid-aligned
inputs (equal denominators ⇒ `Int` compares; directed rounding =
`Int.ediv` by `2^256`, floor semantics), baseline otherwise. -/
def qmulF (A B : QI) : QI :=
  if dAlignQ A.lo && dAlignQ A.hi && dAlignQ B.lo && dAlignQ B.hi then
    ⟨qrOfGrid (Int.ediv (min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
        (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n))) (2 ^ 256)),
     qrOfGrid (-Int.ediv (-(max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
        (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)))) (2 ^ 256))⟩
  else qmul A B

/-- The aligned reading of a product endpoint: `p / roundB^2`. -/
private theorem aligned_mul_toQ {a b : QR} (ha : dAlignQ a = true)
    (hb : dAlignQ b = true) :
    a.toQ * b.toQ = ((a.n * b.n : Int) : ℚ) / ((roundB : ℚ) * (roundB : ℚ)) := by
  have h1 : a.toQ = (a.n : ℚ) / (roundB : ℚ) := by
    simp only [QR.toQ, dAlignQ_spec ha, roundQI_dsucc]
  have h2 : b.toQ = (b.n : ℚ) / (roundB : ℚ) := by
    simp only [QR.toQ, dAlignQ_spec hb, roundQI_dsucc]
  rw [h1, h2, div_mul_div_comm]
  push_cast
  ring

/-- **The fast mul is literally the baseline mul** (unconditionally). -/
theorem qmulF_eq (A B : QI) : qmulF A B = qmul A B := by
  unfold qmulF
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hAlo, hAhi⟩, hBlo⟩, hBhi⟩ := h
    have hD : (0 : ℚ) < (roundB : ℚ) * (roundB : ℚ) := mul_pos HOL2.roundB_pos HOL2.roundB_pos
    have hlo : qrOfGrid (Int.ediv (min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
        (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n))) (2 ^ 256))
        = (qmul A B).lo := by
      apply QR_eq_of_grid_toQ (qrOfGrid_d _) (roundQI_lo_d _)
      rw [toQ_qrOfGrid]
      have hR : ((roundQI (A.mul B)).lo).toQ
          = ((Int.ediv ((A.mul B).lo.n * (roundB : Int))
              (((A.mul B).lo.d : Int) + 1) : Int) : ℚ) / (roundB : ℚ) := by
        rw [show (roundQI (A.mul B)).lo
            = qrOfGrid (Int.ediv ((A.mul B).lo.n * (roundB : Int))
              (((A.mul B).lo.d : Int) + 1)) from rfl]
        exact toQ_qrOfGrid _
      rw [hR, ediv_grid_lo]
      have hval : (((A.mul B).lo.n : ℚ)) / (((A.mul B).lo.d : ℚ) + 1)
          = ((min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ)
            / ((roundB : ℚ) * (roundB : ℚ)) := by
        have h1 : (((A.mul B).lo.n : ℚ)) / (((A.mul B).lo.d : ℚ) + 1)
            = ((A.mul B).lo).toQ := rfl
        rw [h1]
        show (QR.min (QR.min (A.lo.mul B.lo) (A.lo.mul B.hi))
            (QR.min (A.hi.mul B.lo) (A.hi.mul B.hi))).toQ = _
        rw [Wt0Jet.toQ_min4, Wt0Jet.toQ_mul, Wt0Jet.toQ_mul, Wt0Jet.toQ_mul,
          Wt0Jet.toQ_mul, aligned_mul_toQ hAlo hBlo, aligned_mul_toQ hAlo hBhi,
          aligned_mul_toQ hAhi hBlo, aligned_mul_toQ hAhi hBhi,
          min_div_right hD, min_div_right hD, min_div_right hD]
        push_cast
        ring
      rw [hval]
      have hcancel : ((min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ)
            / ((roundB : ℚ) * (roundB : ℚ)) * (roundB : ℚ)
          = ((min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ) / (roundB : ℚ) := by
        rw [← div_div, div_mul_cancel₀ _ roundB_ne]
      rw [hcancel]
      have hfl : ((Int.ediv (min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n))) (2 ^ 256) : Int) : ℚ)
          = ⌊((min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ) / (roundB : ℚ)⌋ := by
        have hcast : (((2 ^ 256 - 1 : Nat)) : Int) + 1 = ((2 : Int) ^ 256) := by
          have h2 : (1 : Nat) ≤ 2 ^ 256 := pow_pos (by norm_num : (0 : Nat) < 2) 256
          have h3 := Nat.sub_add_cancel h2
          have h4 : (((2 ^ 256 - 1 : Nat) : Int) + 1) = (((2 ^ 256 - 1 + 1 : Nat)) : Int) := by
            push_cast
          rw [h4, h3]
          push_cast
        have hspec := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor
          (min (min (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
            (min (A.hi.n * B.lo.n) (A.hi.n * B.hi.n))) (2 ^ 256 - 1)
        rw [hcast] at hspec
        have hden : (((2 ^ 256 - 1 : Nat)) : ℚ) + 1 = (roundB : ℚ) := by
          have h1 : ((2 ^ 256 - 1 : Nat) : ℚ) + 1 = ((2 ^ 256 : Nat) : ℚ) := by
            have h2 : (2 ^ 256 - 1 : Nat) + 1 = 2 ^ 256 :=
              Nat.sub_add_cancel (pow_pos (by norm_num : (0 : Nat) < 2) 256)
            have h3 : ((2 ^ 256 - 1 : Nat) : ℚ) + 1 = (((2 ^ 256 - 1 : Nat) + 1 : Nat) : ℚ) := by
              push_cast
              ring
            rw [h3, h2]
          rw [h1]
          norm_num [roundB]
        rw [hden] at hspec
        exact hspec
      rw [hfl]
    have hhi : qrOfGrid (-Int.ediv (-(max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
        (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)))) (2 ^ 256))
        = (qmul A B).hi := by
      apply QR_eq_of_grid_toQ (qrOfGrid_d _) (roundQI_hi_d _)
      rw [toQ_qrOfGrid]
      have hR : ((roundQI (A.mul B)).hi).toQ
          = ((-Int.ediv (-((A.mul B).hi.n * (roundB : Int)))
              (((A.mul B).hi.d : Int) + 1) : Int) : ℚ) / (roundB : ℚ) := by
        rw [show (roundQI (A.mul B)).hi
            = qrOfGrid (-Int.ediv (-((A.mul B).hi.n * (roundB : Int)))
              (((A.mul B).hi.d : Int) + 1)) from rfl]
        exact toQ_qrOfGrid _
      rw [hR, ediv_grid_hi]
      have hval : (((A.mul B).hi.n : ℚ)) / (((A.mul B).hi.d : ℚ) + 1)
          = ((max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ)
            / ((roundB : ℚ) * (roundB : ℚ)) := by
        have h1 : (((A.mul B).hi.n : ℚ)) / (((A.mul B).hi.d : ℚ) + 1)
            = ((A.mul B).hi).toQ := rfl
        rw [h1]
        show (QR.max (QR.max (A.lo.mul B.lo) (A.lo.mul B.hi))
            (QR.max (A.hi.mul B.lo) (A.hi.mul B.hi))).toQ = _
        rw [Wt0Jet.toQ_max4, Wt0Jet.toQ_mul, Wt0Jet.toQ_mul, Wt0Jet.toQ_mul,
          Wt0Jet.toQ_mul, aligned_mul_toQ hAlo hBlo, aligned_mul_toQ hAlo hBhi,
          aligned_mul_toQ hAhi hBlo, aligned_mul_toQ hAhi hBhi,
          max_div_right hD, max_div_right hD, max_div_right hD]
        push_cast
        ring
      rw [hval]
      have hcancel : ((max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ)
            / ((roundB : ℚ) * (roundB : ℚ)) * (roundB : ℚ)
          = ((max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ) / (roundB : ℚ) := by
        rw [← div_div, div_mul_cancel₀ _ roundB_ne]
      rw [hcancel]
      have hcl : ((-Int.ediv (-(max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)))) (2 ^ 256) : Int) : ℚ)
          = ⌈((max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
              (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)) : Int) : ℚ) / (roundB : ℚ)⌉ := by
        have hcast : (((2 ^ 256 - 1 : Nat)) : Int) + 1 = ((2 : Int) ^ 256) := by
          have h2 : (1 : Nat) ≤ 2 ^ 256 := pow_pos (by norm_num : (0 : Nat) < 2) 256
          have h3 := Nat.sub_add_cancel h2
          have h4 : (((2 ^ 256 - 1 : Nat) : Int) + 1) = (((2 ^ 256 - 1 + 1 : Nat)) : Int) := by
            push_cast
          rw [h4, h3]
          push_cast
        have hspec := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor
          (-(max (max (A.lo.n * B.lo.n) (A.lo.n * B.hi.n))
            (max (A.hi.n * B.lo.n) (A.hi.n * B.hi.n)))) (2 ^ 256 - 1)
        rw [hcast] at hspec
        have hden : (((2 ^ 256 - 1 : Nat)) : ℚ) + 1 = (roundB : ℚ) := by
          have h1 : ((2 ^ 256 - 1 : Nat) : ℚ) + 1 = ((2 ^ 256 : Nat) : ℚ) := by
            have h2 : (2 ^ 256 - 1 : Nat) + 1 = 2 ^ 256 :=
              Nat.sub_add_cancel (pow_pos (by norm_num : (0 : Nat) < 2) 256)
            have h3 : ((2 ^ 256 - 1 : Nat) : ℚ) + 1 = (((2 ^ 256 - 1 : Nat) + 1 : Nat) : ℚ) := by
              push_cast
              ring
            rw [h3, h2]
          rw [h1]
          norm_num [roundB]
        rw [hden] at hspec
        rw [Int.cast_neg, hspec, Int.cast_neg, neg_div, Int.floor_neg, Int.cast_neg,
          neg_neg]
      rw [hcl]
    have hself : qmul A B = ⟨(qmul A B).lo, (qmul A B).hi⟩ := rfl
    rw [hself, ← hlo, ← hhi]
  · rfl

/-- Fast intersection: the endpoint comparisons run on the raw aligned
mantissas; the selected representatives are the original endpoints. -/
def qinterF (A B : QI) : QI :=
  if dAlignQ A.lo && dAlignQ A.hi && dAlignQ B.lo && dAlignQ B.hi then
    ⟨if A.lo.n ≤ B.lo.n then B.lo else A.lo,
     if A.hi.n ≤ B.hi.n then A.hi else B.hi⟩
  else qinter A B

theorem qinterF_eq (A B : QI) : qinterF A B = qinter A B := by
  unfold qinterF
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hAlo, hAhi⟩, hBlo⟩, hBhi⟩ := h
    have key : ∀ a b : QR, dAlignQ a = true → dAlignQ b = true →
        ((a.n ≤ b.n) ↔ (a.le b = true)) := by
      intro a b ha hb
      rw [toQ_le]
      have h1 : a.toQ = (a.n : ℚ) / (roundB : ℚ) := by
        simp only [QR.toQ, dAlignQ_spec ha, roundQI_dsucc]
      have h2 : b.toQ = (b.n : ℚ) / (roundB : ℚ) := by
        simp only [QR.toQ, dAlignQ_spec hb, roundQI_dsucc]
      rw [h1, h2, div_le_div_right₀ HOL2.roundB_pos]
      constructor
      · intro hh
        exact_mod_cast hh
      · intro hh
        exact_mod_cast hh
    have e1 : (if A.lo.n ≤ B.lo.n then B.lo else A.lo) = QR.max A.lo B.lo := by
      by_cases h : A.lo.n ≤ B.lo.n
      · rw [if_pos h]
        simp only [QR.max, if_pos ((key A.lo B.lo hAlo hBlo).mp h)]
      · rw [if_neg h]
        simp only [QR.max, if_neg (fun hh => h ((key A.lo B.lo hAlo hBlo).mpr hh))]
    have e2 : (if A.hi.n ≤ B.hi.n then A.hi else B.hi) = QR.min A.hi B.hi := by
      by_cases h : A.hi.n ≤ B.hi.n
      · rw [if_pos h]
        simp only [QR.min, if_pos ((key A.hi B.hi hAhi hBhi).mp h)]
      · rw [if_neg h]
        simp only [QR.min, if_neg (fun hh => h ((key A.hi B.hi hAhi hBhi).mpr hh))]
    have hR : qinter A B = ⟨QR.max A.lo B.lo, QR.min A.hi B.hi⟩ := rfl
    rw [hR, ← e1, ← e2]
  · rfl

#print axioms qaddF_eq
#print axioms qsubF_eq
#print axioms qmulF_eq
#print axioms qinterF_eq
#print axioms qalign_toQ

end Hess829
end Kepler.Text.TaylorSecond
