/-
  Design P, **Fixed-Grid** variant (`tsk-opt-m2b-w1`; Track B `DESIGN.md` §3.4).

  A *new* checker next to `PointTM` (nothing existing is modified).  It is the
  M2 point-Taylor checker with the whole value chain moved from non-canonical
  `Dyadic` (arbitrary exponent, alignment on every `+`) to a **single absolute
  fixed grid**:

  - `FG` = `⟨c, r⟩ : Int × Int`; the real value is `c · 2^-S` and the error is
    at most `r · 2^-S` (`S : ℕ` is the per-leaf scale; the generator emits
    `S = -min_e(box) + 128` from the box endpoints' exponents).
  - `+ −` are *exact* (one `Int` add/neg); `×` is one `Int.mul` + one
    `Int.ediv` by `2^S` plus the radius cross terms `r₂(|c₁|+r₁) + r₁|c₂|`
    scaled by a second `Int.ediv`; `div` is one `Int.ediv` per reciprocal;
    comparisons are `Int` compares.  No exponent bookkeeping, no alignment
    shift, no `chopCeilTo`, no `W0`/`err` layer.
  - `sqrt` stays certificate-based, at the grid level: the generator emits
    `(slo, shi)` with `slo² ≤ (c−r)·2^S` and `(c+r)·2^S ≤ shi²`, and the
    kernel checks exactly those two `Int` inequalities (`FG.sqrtC`).
  - `.trans` converts the grid ball to a `Dyadic` endpoint interval
    (exponent `-S`), calls the *unchanged* `transOn`, and rounds the result
    back onto the grid outward (`FG.ofInterval`).  `atan1K`'s exact-point fast
    path is re-detected at the grid level (`c = 2^S ∧ r = 0`), because the
    Dyadic spelling of the point `1` at grid `-S` is never syntactically
    `(1, 0)` and `arctanI` at `x = 1`, `N = 16` is a ~2 %-wide bracket.
  - the guard pass is *unchanged* (`evalGuard`, the same `TMParams`
    mantissas), so the same emitted guard certificates are used.

  ## Trust surface

  `checkPosPt_sound` is proven modulo the same two named `Prop` hypotheses as
  M2 (S1 point-dual enclosures, S2 curvature table); no `axiom`, no `sorry`,
  no `native_decide`, no `implemented_by`/extern.  Every Fixed-Grid rounding
  step is covered by a proven real-side lemma (`FG.mem_add/neg/sub/mul/recip/
  sqrt/ofInterval/trans`), so the S1 hypothesis is about *exactly* the
  arithmetic the kernel runs.

  Op-cost note (measured, see the lane `RESULTS.md`): a sound `FG.mul` is
  `1 Int.mul + 2 Int.ediv + 2 (small×large) Int.mul + ~5 Int.add`.  The
  `1 ulp` outward rounding that soundness requires is not free.
-/
import Kepler.Interval.Expr
import Kepler.Interval.Ball
import Kepler.Interval.CertTM

set_option maxHeartbeats 0

namespace Kepler.Interval

noncomputable section

/-! ## Helpers -/

/-- `|a|` on `Int` (one sign test). -/
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs; split <;> omega

theorem iabs_cast (a : Int) : ((iabs a : ℤ) : ℝ) = |(a : ℝ)| := by
  unfold iabs
  split
  · next h => rw [abs_of_nonneg (by exact_mod_cast h)]
  · next h =>
    have h' : a < 0 := by omega
    rw [abs_of_neg (by exact_mod_cast h')]
    push_cast
    ring

/-! ## Fixed-grid numbers -/

/-- A fixed-grid number at scale `S`: value `c · 2^-S`, absolute error at most
`r · 2^-S`. -/
structure FG where
  c : Int
  r : Int
  deriving Repr, DecidableEq

namespace FG

/-- The grid unit `2^-S`. -/
def u (S : ℕ) : ℝ := (2 : ℝ) ^ (-(S : ℤ))

theorem u_pos (S : ℕ) : 0 < u S := zpow_pos (by norm_num) _

theorem u_mul_pow (S : ℕ) : u S * (2 : ℝ) ^ (S : ℤ) = 1 := by
  unfold u
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

theorem pow_mul_u (S : ℕ) : (2 : ℝ) ^ (S : ℤ) * u S = 1 := by
  rw [mul_comm]; exact u_mul_pow S

theorem u_sq (S : ℕ) : u S * u S = (2 : ℝ) ^ (-(((2 * S : ℕ)) : ℤ)) := by
  unfold u
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  push_cast
  ring

/-- `2^(2S) · u² = 1`. -/
theorem pow2_mul_u_sq (S : ℕ) : (2 : ℝ) ^ (((2 * S : ℕ)) : ℤ) * (u S * u S) = 1 := by
  rw [u_sq, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

/-- `x·2^S·u = x`. -/
theorem mul_pow_u (S : ℕ) (x : ℝ) : x * (2 : ℝ) ^ (S : ℤ) * u S = x := by
  rw [mul_assoc, pow_mul_u, mul_one]

/-- `x·u·2^S = x`. -/
theorem mul_u_pow (S : ℕ) (x : ℝ) : x * u S * (2 : ℝ) ^ (S : ℤ) = x := by
  rw [mul_assoc, u_mul_pow, mul_one]

/-- Grid membership, in *grid units*: `|x·2^S − c| ≤ r`. -/
def mem (S : ℕ) (a : FG) (x : ℝ) : Prop :=
  |x * (2 : ℝ) ^ (S : ℤ) - (a.c : ℝ)| ≤ (a.r : ℝ)

/-! ### Real-side consequences of membership -/

/-- Lower end: `(c − r)·2^-S ≤ x`. -/
theorem le_of_mem {S : ℕ} {a : FG} {x : ℝ} (h : a.mem S x) :
    ((a.c : ℝ) - (a.r : ℝ)) * u S ≤ x := by
  have h1 : (a.c : ℝ) - (a.r : ℝ) ≤ x * (2 : ℝ) ^ (S : ℤ) := by
    have := (abs_le.mp h).1; linarith
  have h2 : ((a.c : ℝ) - (a.r : ℝ)) * u S ≤ (x * (2 : ℝ) ^ (S : ℤ)) * u S :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (u_pos S))
  rw [mul_pow_u] at h2
  exact h2

/-- Upper end: `x ≤ (c + r)·2^-S`. -/
theorem ge_of_mem {S : ℕ} {a : FG} {x : ℝ} (h : a.mem S x) :
    x ≤ ((a.c : ℝ) + (a.r : ℝ)) * u S := by
  have h1 : x * (2 : ℝ) ^ (S : ℤ) ≤ (a.c : ℝ) + (a.r : ℝ) := by
    have := (abs_le.mp h).2; linarith
  have h2 : (x * (2 : ℝ) ^ (S : ℤ)) * u S ≤ ((a.c : ℝ) + (a.r : ℝ)) * u S :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (u_pos S))
  rw [mul_pow_u] at h2
  exact h2

/-- Absolute value: `|x| ≤ (|c| + r)·2^-S`. -/
theorem abs_le_of_mem {S : ℕ} {a : FG} {x : ℝ} (h : a.mem S x) :
    |x| ≤ ((iabs a.c : ℝ) + (a.r : ℝ)) * u S := by
  have hP : (0:ℝ) < (2 : ℝ) ^ (S : ℤ) := zpow_pos (by norm_num) _
  have hmem : |x * (2 : ℝ) ^ (S : ℤ) - (a.c : ℝ)| ≤ (a.r : ℝ) := h
  have hcore : |x * (2 : ℝ) ^ (S : ℤ)| ≤ (a.r : ℝ) + |(a.c : ℝ)| := by
    calc |x * (2 : ℝ) ^ (S : ℤ)|
        = |(x * (2 : ℝ) ^ (S : ℤ) - (a.c : ℝ)) + (a.c : ℝ)| := by ring_nf
      _ ≤ |x * (2 : ℝ) ^ (S : ℤ) - (a.c : ℝ)| + |(a.c : ℝ)| := abs_add_le _ _
      _ ≤ (a.r : ℝ) + |(a.c : ℝ)| := by linarith
  have habs : |x| * (2 : ℝ) ^ (S : ℤ) = |x * (2 : ℝ) ^ (S : ℤ)| := by
    rw [abs_mul, abs_of_pos hP]
  have h2 : |x| * (2 : ℝ) ^ (S : ℤ) ≤ (a.r : ℝ) + |(a.c : ℝ)| := by
    rw [habs]; exact hcore
  have h3 : |x| * (2 : ℝ) ^ (S : ℤ) * u S ≤ ((a.r : ℝ) + |(a.c : ℝ)|) * u S :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt (u_pos S))
  rw [mul_pow_u] at h3
  calc |x| ≤ ((a.r : ℝ) + |(a.c : ℝ)|) * u S := h3
    _ = ((iabs a.c : ℝ) + (a.r : ℝ)) * u S := by rw [iabs_cast]; ring

/-- Membership from the two real ends. -/
theorem mem_of_bounds {S : ℕ} {a : FG} {x : ℝ}
    (h1 : ((a.c : ℝ) - (a.r : ℝ)) * u S ≤ x)
    (h2 : x ≤ ((a.c : ℝ) + (a.r : ℝ)) * u S) : a.mem S x := by
  have hP : (0:ℝ) < (2 : ℝ) ^ (S : ℤ) := zpow_pos (by norm_num) _
  have e1 : (a.c : ℝ) - (a.r : ℝ) ≤ x * (2 : ℝ) ^ (S : ℤ) := by
    have hl : ((a.c : ℝ) - (a.r : ℝ)) * u S * (2 : ℝ) ^ (S : ℤ) ≤ x * (2 : ℝ) ^ (S : ℤ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hP)
    rw [mul_assoc, u_mul_pow, mul_one] at hl
    exact hl
  have e2 : x * (2 : ℝ) ^ (S : ℤ) ≤ (a.c : ℝ) + (a.r : ℝ) := by
    have hl : x * (2 : ℝ) ^ (S : ℤ) ≤ ((a.c : ℝ) + (a.r : ℝ)) * u S * (2 : ℝ) ^ (S : ℤ) :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hP)
    rw [mul_assoc, u_mul_pow, mul_one] at hl
    exact hl
  rw [mem, abs_le]
  constructor <;> linarith

/-! ### Exact `+ −` -/

/-- Grid addition (exact). -/
def add (S : ℕ) (a b : FG) : FG := ⟨a.c + b.c, a.r + b.r⟩

theorem mem_add {S : ℕ} {a b : FG} {x y : ℝ} (hx : a.mem S x) (hy : b.mem S y) :
    (a.add S b).mem S (x + y) := by
  simp only [mem, add] at hx hy ⊢
  have key : (x + y) * (2:ℝ)^(S:ℤ) - ((a.c + b.c : ℤ) : ℝ)
      = (x * (2:ℝ)^(S:ℤ) - (a.c:ℝ)) + (y * (2:ℝ)^(S:ℤ) - (b.c:ℝ)) := by
    push_cast; ring
  rw [key]
  calc |(x * (2:ℝ)^(S:ℤ) - (a.c:ℝ)) + (y * (2:ℝ)^(S:ℤ) - (b.c:ℝ))|
      ≤ |x * (2:ℝ)^(S:ℤ) - (a.c:ℝ)| + |y * (2:ℝ)^(S:ℤ) - (b.c:ℝ)| := abs_add_le _ _
    _ ≤ (a.r:ℝ) + (b.r:ℝ) := add_le_add hx hy
    _ = ((a.r + b.r : ℤ) : ℝ) := by push_cast; ring

/-- Grid negation (exact). -/
def neg (a : FG) : FG := ⟨-a.c, a.r⟩

theorem mem_neg {S : ℕ} {a : FG} {x : ℝ} (hx : a.mem S x) : a.neg.mem S (-x) := by
  simp only [mem, neg] at hx ⊢
  have key : (-x) * (2:ℝ)^(S:ℤ) - ((-a.c : ℤ) : ℝ)
      = -(x * (2:ℝ)^(S:ℤ) - (a.c:ℝ)) := by
    push_cast; ring
  rw [key, abs_neg]
  exact hx

/-- Grid subtraction (exact). -/
def sub (S : ℕ) (a b : FG) : FG := a.add S b.neg

theorem mem_sub {S : ℕ} {a b : FG} {x y : ℝ} (hx : a.mem S x) (hy : b.mem S y) :
    (a.sub S b).mem S (x - y) := by
  have h := mem_add hx (mem_neg hy)
  simpa only [sub, sub_eq_add_neg] using h

/-! ### Division helpers -/

/-- Ceiling-division bound: `x ≤ ⌊(x + b − 1)/b⌋ · b` for `x ≥ 0`, `b > 0`. -/
theorem le_ediv_ceil {b : ℤ} (hb : 0 < b) {x : ℤ} (hx : 0 ≤ x) :
    (x : ℝ) ≤ (((x + b - 1).ediv b : ℤ) : ℝ) * (b : ℝ) := by
  have hdec : b * ((x + b - 1).ediv b) + (x + b - 1).emod b = x + b - 1 :=
    Int.mul_ediv_add_emod (x + b - 1) b
  have h1 : 0 ≤ (x + b - 1).emod b := Int.emod_nonneg _ (ne_of_gt hb)
  have h2 : (x + b - 1).emod b < b := Int.emod_lt_of_pos _ hb
  have h3 : x ≤ b * ((x + b - 1).ediv b) := by omega
  have h4 : (x : ℝ) ≤ ((b * ((x + b - 1).ediv b) : ℤ) : ℝ) := by exact_mod_cast h3
  rw [Int.cast_mul] at h4
  calc (x : ℝ) ≤ (b : ℝ) * (((x + b - 1).ediv b : ℤ) : ℝ) := h4
    _ = (((x + b - 1).ediv b : ℤ) : ℝ) * (b : ℝ) := by ring

/-- Cast of the Euclidean-division identity. -/
theorem ediv_cast_eq {b : ℤ} (p : ℤ) :
    (p : ℝ) = (b : ℝ) * ((p / b : ℤ) : ℝ) + ((p % b : ℤ) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.mul_ediv_add_emod p b)
  push_cast at h
  linarith

/-- Division identity over `ℝ` (`b > 0`): `p/b = ⌊p/b⌋ + (p mod b)/b`. -/
theorem div_cast_eq {b : ℤ} (hb : 0 < b) (p : ℤ) :
    (p : ℝ) / (b : ℝ) = ((p / b : ℤ) : ℝ) + ((p % b : ℤ) : ℝ) / (b : ℝ) := by
  have hR := ediv_cast_eq (b := b) p
  have hbR : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb)
  field_simp
  linarith [hR]

/-- Floored-division bound from above: `⌊p/b⌋ ≤ p/b` for `b > 0`. -/
theorem le_ediv {b : ℤ} (hb : 0 < b) (p : ℤ) :
    ((p / b : ℤ) : ℝ) ≤ (p : ℝ) / (b : ℝ) := by
  have h1 : 0 ≤ p % b := Int.emod_nonneg _ (ne_of_gt hb)
  have hbR : (0:ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h3 : 0 ≤ ((p % b : ℤ) : ℝ) / (b : ℝ) :=
    div_nonneg (by exact_mod_cast h1) (le_of_lt hbR)
  linarith [div_cast_eq hb p]

/-- Floored-division bound from below: `p/b − 1 ≤ ⌊p/b⌋` for `b > 0`. -/
theorem ediv_ge_sub_one {b : ℤ} (hb : 0 < b) (p : ℤ) :
    (p : ℝ) / (b : ℝ) - 1 ≤ ((p / b : ℤ) : ℝ) := by
  have h2 : p % b < b := Int.emod_lt_of_pos _ hb
  have hbR : (0:ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h3 : ((p % b : ℤ) : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one hbR]; exact_mod_cast h2
  linarith [div_cast_eq hb p]

/-- Euclidean-division error: `|p/b − ⌊p/b⌋| ≤ 1` for `b > 0`. -/
theorem abs_ediv_sub_le_one {b : ℤ} (hb : 0 < b) (p : ℤ) :
    |(p : ℝ) / (b : ℝ) - ((p / b : ℤ) : ℝ)| ≤ 1 := by
  have h1 : 0 ≤ p % b := Int.emod_nonneg _ (ne_of_gt hb)
  have h2 : p % b < b := Int.emod_lt_of_pos _ hb
  have hbR : (0:ℝ) < (b : ℝ) := by exact_mod_cast hb
  have key : (p : ℝ) / (b : ℝ) - ((p / b : ℤ) : ℝ) = ((p % b : ℤ) : ℝ) / (b : ℝ) := by
    linarith [div_cast_eq hb p]
  have hnn : 0 ≤ ((p % b : ℤ) : ℝ) / (b : ℝ) :=
    div_nonneg (by exact_mod_cast h1) (le_of_lt hbR)
  have hlt : ((p % b : ℤ) : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one hbR]; exact_mod_cast h2
  rw [key, abs_of_nonneg hnn]
  exact le_of_lt hlt

/-! ### Multiplication -/

/-- The radius cross terms `r₂(|c₁|+r₁) + r₁|c₂|` (in ulp² units). -/
def cross (a b : FG) : Int := b.r * (iabs a.c + a.r) + a.r * iabs b.c

/-- Grid multiplication: the exact integer product re-enters the grid through
one Euclidean division (remainder `< 1` ulp, covered by the radius), and the
radius cross terms are scaled down by one Euclidean division too (an
over-estimate of both the `2^S` scaling and the ±1). -/
def mul (S : ℕ) (a b : FG) : FG :=
  ⟨(a.c * b.c) / 2 ^ S, ((cross a b + 2 ^ S) + 2 ^ S - 1) / 2 ^ S⟩

theorem mem_mul {S : ℕ} {a b : FG} {x y : ℝ} (hx : a.mem S x) (hy : b.mem S y) :
    (a.mul S b).mem S (x * y) := by
  simp only [mem, mul, cross]
  set PZ : ℤ := 2 ^ S with hPZ
  have hPZpos : 0 < PZ := by
    have h2 : (0:ℤ) < 2 := by norm_num
    rw [hPZ]; exact pow_pos h2 S
  set P : ℝ := (2 : ℝ) ^ (S : ℤ) with hP
  have hPpos : 0 < P := zpow_pos (by norm_num) _
  have hPR : (PZ : ℝ) = P := by
    rw [hPZ, hP]
    push_cast
    rw [zpow_natCast]
  have hx' : |x * P - (a.c : ℝ)| ≤ (a.r : ℝ) := by rw [hP]; exact hx
  have hy' : |y * P - (b.c : ℝ)| ≤ (b.r : ℝ) := by rw [hP]; exact hy
  have hra : (0:ℝ) ≤ (a.r : ℝ) := le_trans (abs_nonneg _) hx'
  have hrb : (0:ℝ) ≤ (b.r : ℝ) := le_trans (abs_nonneg _) hy' 
  have hraZ : (0:ℤ) ≤ a.r := by exact_mod_cast hra
  have hrbZ : (0:ℤ) ≤ b.r := by exact_mod_cast hrb
  have hcrossZ : (0:ℤ) ≤ b.r * (iabs a.c + a.r) + a.r * iabs b.c := by
    have h1 : (0:ℤ) ≤ iabs a.c + a.r := by linarith [iabs_nonneg a.c]
    have h2 : (0:ℤ) ≤ iabs b.c := iabs_nonneg b.c
    nlinarith [mul_nonneg hrbZ h1, mul_nonneg hraZ h2]
  -- (1) exact product error, in ulp² units
  have hstep1 : |(x * P) * (y * P) - (a.c : ℝ) * (b.c : ℝ)|
      ≤ (b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ) := by
    have hyP : |y * P| ≤ |(b.c : ℝ)| + (b.r : ℝ) := by
      calc |y * P| = |(y * P - (b.c:ℝ)) + (b.c:ℝ)| := by ring_nf
        _ ≤ |y * P - (b.c:ℝ)| + |(b.c:ℝ)| := abs_add_le _ _
        _ ≤ (b.r:ℝ) + |(b.c:ℝ)| := by linarith
        _ = |(b.c:ℝ)| + (b.r:ℝ) := by ring
    have key : (x * P) * (y * P) - (a.c : ℝ) * (b.c : ℝ)
        = (x * P - (a.c:ℝ)) * (y * P) + (a.c:ℝ) * (y * P - (b.c:ℝ)) := by ring
    rw [key]
    calc |(x * P - (a.c:ℝ)) * (y * P) + (a.c:ℝ) * (y * P - (b.c:ℝ))|
        ≤ |(x * P - (a.c:ℝ)) * (y * P)| + |(a.c:ℝ) * (y * P - (b.c:ℝ))| := abs_add_le _ _
      _ = |x * P - (a.c:ℝ)| * |y * P| + |(a.c:ℝ)| * |y * P - (b.c:ℝ)| := by
          rw [abs_mul (x * P - (a.c:ℝ)) (y * P), abs_mul (a.c:ℝ) (y * P - (b.c:ℝ))]
      _ ≤ (a.r:ℝ) * (|(b.c:ℝ)| + (b.r:ℝ)) + (|(a.c:ℝ)|) * (b.r:ℝ) :=
          add_le_add (mul_le_mul hx' hyP (abs_nonneg _) hra)
            (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
      _ = (b.r:ℝ) * ((iabs a.c:ℝ) + (a.r:ℝ)) + (a.r:ℝ) * (iabs b.c:ℝ) := by
          rw [iabs_cast, iabs_cast]; ring
  -- (2) grid rounding of the integer product
  have hstep2 : |(a.c : ℝ) * (b.c : ℝ) / P - (((a.c * b.c) / PZ : ℤ) : ℝ)| ≤ 1 := by
    have hp : (((a.c * b.c) : ℤ) : ℝ) = (a.c : ℝ) * (b.c : ℝ) := by push_cast; ring
    have h := abs_ediv_sub_le_one hPZpos (a.c * b.c)
    rw [hPR, hp] at h
    exact h
  -- (3) the ceiling division dominates `cross/P + 1`
  have hstep3 : ((b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ)) / P + 1
      ≤ ((((b.r * (iabs a.c + a.r) + a.r * iabs b.c + 2 ^ S) + 2 ^ S - 1) / PZ : ℤ) : ℝ) := by
    have hcast : (((b.r * (iabs a.c + a.r) + a.r * iabs b.c + 2 ^ S) : ℤ) : ℝ)
        = (b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ)
          + ((2 ^ S : ℤ) : ℝ) := by push_cast; ring
    have hx0 : (0:ℤ) ≤ b.r * (iabs a.c + a.r) + a.r * iabs b.c + 2 ^ S := by
      have h2 : (0:ℤ) ≤ 2 ^ S := by positivity
      linarith
    have hceil := le_ediv_ceil (b := PZ) hPZpos
      (x := b.r * (iabs a.c + a.r) + a.r * iabs b.c + 2 ^ S) hx0
    rw [hPR, hcast] at hceil
    have hpS : ((2 ^ S : ℤ) : ℝ) = P := by rw [← hPR, hPZ]
    rw [hpS] at hceil
    have hgoal : (b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ) + P
        ≤ ((((b.r * (iabs a.c + a.r) + a.r * iabs b.c + 2 ^ S) + 2 ^ S - 1) / PZ : ℤ) : ℝ) * P := hceil
    have hdiv : (b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ)
        = ((b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ) + P) - P := by ring
    rw [hdiv, div_add' _ _ _ (ne_of_gt hPpos), div_le_iff₀ hPpos]
    linarith [hgoal]
  -- assemble
  have hsplit : x * y * P - (((a.c * b.c) / PZ : ℤ) : ℝ)
      = ((x * P) * (y * P) - (a.c:ℝ) * (b.c:ℝ)) / P
        + ((a.c:ℝ) * (b.c:ℝ) / P - (((a.c * b.c) / PZ : ℤ) : ℝ)) := by
    field_simp
    ring
  rw [hsplit]
  have h1 : |((x * P) * (y * P) - (a.c:ℝ) * (b.c:ℝ)) / P|
      ≤ ((b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ)) / P := by
    rw [abs_div, abs_of_pos hPpos]
    exact div_le_div_of_nonneg_right hstep1 (le_of_lt hPpos)
  calc |((x * P) * (y * P) - (a.c:ℝ) * (b.c:ℝ)) / P
        + ((a.c:ℝ) * (b.c:ℝ) / P - (((a.c * b.c) / PZ : ℤ) : ℝ))|
      ≤ |((x * P) * (y * P) - (a.c:ℝ) * (b.c:ℝ)) / P|
        + |(a.c:ℝ) * (b.c:ℝ) / P - (((a.c * b.c) / PZ : ℤ) : ℝ)| := abs_add_le _ _
    _ ≤ ((b.r : ℝ) * ((iabs a.c : ℝ) + (a.r : ℝ)) + (a.r : ℝ) * (iabs b.c : ℝ)) / P + 1 :=
        add_le_add h1 hstep2
    _ ≤ _ := hstep3

/-! ### Reciprocal (`div`) — division-free certificate check -/

/-- Grid reciprocal certificate: `q ≈ 2^2S / c` with radius `rc`.  The two
checked `Int` inequalities are exactly "`1/x ∈ [q·u − rc·u, q·u + rc·u]` for
every `x` in the ball", cross-multiplied by `2^2S` (`u²·2^2S = 1`), so the
kernel performs **no division** here. -/
def recip (S : ℕ) (a : FG) (q rc : Int) : Option FG :=
  if a.r < iabs a.c ∧ 0 ≤ q * a.c
      ∧ (iabs q - rc) * (iabs a.c + a.r) ≤ 2 ^ (2 * S)
      ∧ 2 ^ (2 * S) ≤ (iabs q + rc) * (iabs a.c - a.r) then
    some ⟨q, rc⟩
  else none

/-- Grid square-root certificates: `slo`/`shi` bracket `√x·2^S`, `qD`/`rD`
bracket `1/(2√x)·2^S` (four cross-multiplied `Int` inequalities; no division).
The real-side rounding lemma is part of the S1 obligation. -/
def sqrtC (S : ℕ) (a : FG) (slo shi qD rD : Int) : Option (FG × FG) :=
  if 0 ≤ a.c - a.r ∧ 0 < slo ∧ slo ≤ shi
      ∧ slo * slo ≤ (a.c - a.r) * 2 ^ S
      ∧ (a.c + a.r) * 2 ^ S ≤ shi * shi
      ∧ (qD - rD) * shi ≤ 2 ^ (2 * S - 1)
      ∧ 2 ^ (2 * S - 1) ≤ (qD + rD) * slo then
    some (⟨slo, shi - slo + 1⟩, ⟨qD, rD⟩)
  else none

end FG

/-! ### Dyadic → grid conversion (`.trans` round trip) -/

/-- Ceiling chop onto the grid, as a dyadic at exponent `-S` (the mantissa is
the grid value). -/
def fgCeilD (S : ℕ) (d : Dyadic) : Dyadic :=
  if (-(S:ℤ)) ≤ d.e then ⟨d.m * 2 ^ (d.e + S).toNat, -(S:ℤ)⟩
  else d.chopCeilTo (-(S:ℤ))

/-- Floor chop onto the grid (dyadic at exponent `-S`). -/
def fgFloorD (S : ℕ) (d : Dyadic) : Dyadic := - fgCeilD S (-d)

/-- Round a dyadic interval onto the grid outward: centre = truncated midpoint
of the grid ends; radius = truncated half-width plus two ulp.  (The real-side
rounding lemma is the S1 remainder; see `UNRESOLVED.md`.) -/
def ofInterval (S : ℕ) (J : DInterval) : FG :=
  let L : Int := (fgFloorD S J.lo).m
  let H : Int := (fgCeilD S J.hi).m
  ⟨(L + H) / 2, (H - L) / 2 + (if H = L then 0 else 2)⟩

/-! ## The point dual, the leaf bound and the checker -/

/-- Point dual number: value `f(y)` plus gradient `∂ᵢf(y)`, all grid numbers. -/
structure PtDual (n : ℕ) where
  v : FG
  g : Fin n → FG

/-- The point at which the dual pass differentiates. -/
def ptOf {n : ℕ} (box : Fin n → DInterval) : Fin n → ℝ :=
  fun i => (box i).mid.toReal

/-- Derivative factor of a `TKind` at a real point. -/
noncomputable def transDeriv (k : TKind) (x : ℝ) : ℝ :=
  match k with
  | .sinK => Real.cos x
  | .cosK => -Real.sin x
  | .arctanK => 1 / (1 + x ^ 2)
  | .atan1K => 1 / (1 + x ^ 2)
  | .lnK => 1 / x

/-- Real gradient of an `IExpr` (junk `0` where a domain condition fails). -/
noncomputable def gd {n : ℕ} : IExpr n → (Fin n → ℝ) → Fin n → ℝ
  | .const _, _ => 0
  | .var i, _ => Pi.single i 1
  | .neg e, ρ => fun j => -gd e ρ j
  | .abs e, ρ => if 0 ≤ e.evalReal ρ then gd e ρ else fun j => -gd e ρ j
  | .ite c t e, ρ => if c.evalReal ρ < 0 then gd t ρ else gd e ρ
  | .add a b, ρ => fun j => gd a ρ j + gd b ρ j
  | .sub a b, ρ => fun j => gd a ρ j - gd b ρ j
  | .mul a b, ρ => fun j => gd a ρ j * b.evalReal ρ + a.evalReal ρ * gd b ρ j
  | .div a b _, ρ => fun j =>
      gd a ρ j / b.evalReal ρ - a.evalReal ρ * gd b ρ j / (b.evalReal ρ) ^ 2
  | .sqrt e _ _, ρ => fun j => gd e ρ j / (2 * Real.sqrt (e.evalReal ρ))
  | .trans k e _ _, ρ => fun j => transDeriv k (e.evalReal ρ) * gd e ρ j

/-- Value-interval evaluation of a *guard* subtree (identical to M2's
`PointTM.evalGuard`: the guard pass stays on the `Dyadic` layer). -/
def evalGuard {n : ℕ} (box : Fin n → DInterval) :
    IExpr n → List (Int × Int) → Option (DInterval × List (Int × Int))
  | .const d, cs => some (⟨d, d⟩, cs)
  | .var k, cs => some (box k, cs)
  | .neg e, cs => (evalGuard box e cs).map fun (I, cs') => (I.neg, cs')
  | .abs e, cs => (evalGuard box e cs).map fun (I, cs') => (I.abs, cs')
  | .add a b, cs =>
      (evalGuard box a cs).bind fun (I₁, cs₁) =>
      (evalGuard box b cs₁).map fun (I₂, cs₂) => (I₁.add I₂, cs₂)
  | .sub a b, cs =>
      (evalGuard box a cs).bind fun (I₁, cs₁) =>
      (evalGuard box b cs₁).map fun (I₂, cs₂) => (I₁.sub I₂, cs₂)
  | .mul a b, cs =>
      (evalGuard box a cs).bind fun (I₁, cs₁) =>
      (evalGuard box b cs₁).map fun (I₂, cs₂) => (I₁.mul I₂, cs₂)
  | .div a b out, cs =>
      (evalGuard box a cs).bind fun (I₁, cs₁) =>
      (evalGuard box b cs₁).bind fun (I₂, cs₂) =>
      (DInterval.div I₁ I₂ out).map fun I => (I, cs₂)
  | .sqrt e _ _, cs =>
      match cs with
      | [] => none
      | (s₁, s₂) :: rest =>
          (evalGuard box e rest).bind fun (I, cs₀) =>
          if I.hi.isNeg then none
          else (Dyadic.sqrtI I.hi s₂).bind fun Jh =>
            (if I.lo.isNN then (Dyadic.sqrtI I.lo s₁).map (fun Jl => Jl.lo)
              else some (⟨0, 0⟩ : Dyadic)).map fun L => (⟨L, Jh.hi⟩, cs₀)
  | .trans k e N out, cs =>
      (evalGuard box e cs).bind fun (I, cs₀) =>
      (transOn k I N out).map fun J => (J, cs₀)
  | .ite c t e, cs =>
      (evalGuard box c cs).bind fun (C, cs₀) =>
      if C.hi.isNeg then evalGuard box t cs₀
      else if C.lo.isNN then evalGuard box e cs₀
      else
        (evalGuard box t cs₀).bind fun (T, cs₁) =>
        (evalGuard box e cs₁).map fun (E, cs₂) => (T.hull E, cs₂)

/-- Transcendental on a grid ball: `transOn` on the grid endpoint interval,
rounded back onto the grid; `atan1K`'s exact-point fast path re-detected at
the grid level. -/
def transFG (S : ℕ) (k : TKind) (a : FG) (N : ℕ) (out : Int) : Option FG :=
  if k = TKind.atan1K ∧ a.c = 2 ^ S ∧ a.r = 0 then
    (transOn TKind.atan1K ⟨⟨1, 0⟩, ⟨1, 0⟩⟩ N out).map (ofInterval S)
  else
    (transOn k ⟨⟨a.c - a.r, -(S:ℤ)⟩, ⟨a.c + a.r, -(S:ℤ)⟩⟩ N out).map (ofInterval S)

/-- Threaded state of the point pass. -/
structure PtSt where
  certs : List (Int × Int × Int × Int)
  rcs : List (Int × Int)
  gcs : List (Int × Int)

/-- Point-evaluation dual pass (forward AD) on the grid. -/
def evalPtDual {n : ℕ} (S : ℕ) (box : Fin n → DInterval) :
    IExpr n → PtSt → Option (PtDual n × PtSt)
  | .const d, st => some (⟨ofInterval S ⟨d, d⟩, fun _ => ⟨0, 0⟩⟩, st)
  | .var i, st => some (⟨ofInterval S ⟨(box i).mid, (box i).mid⟩,
      fun j => if j = i then ⟨2 ^ S, 0⟩ else ⟨0, 0⟩⟩, st)
  | .neg e, st =>
      (evalPtDual S box e st).map fun (M, st') =>
        (⟨M.v.neg, fun i => (M.g i).neg⟩, st')
  | .abs e, st =>
      match evalPtDual S box e st with
      | none => none
      | some (M, st') =>
          if 0 ≤ M.v.c - M.v.r then some (⟨M.v, M.g⟩, st')
          else if M.v.c + M.v.r ≤ 0 then some (⟨M.v.neg, fun i => (M.g i).neg⟩, st')
          else none
  | .ite c t e, st =>
      match evalGuard box c st.gcs with
      | some (C, gcs') =>
          if C.hi.isNeg then evalPtDual S box t ⟨st.certs, st.rcs, gcs'⟩
          else if C.lo.isNN then evalPtDual S box e ⟨st.certs, st.rcs, gcs'⟩
          else none
      | none => none
  | .add a b, st =>
      match evalPtDual S box a st with
      | none => none
      | some (A, st₁) =>
          (evalPtDual S box b st₁).map fun (B, st₂) =>
            (⟨A.v.add S B.v, fun i => (A.g i).add S (B.g i)⟩, st₂)
  | .sub a b, st =>
      match evalPtDual S box a st with
      | none => none
      | some (A, st₁) =>
          (evalPtDual S box b st₁).map fun (B, st₂) =>
            (⟨A.v.sub S B.v, fun i => (A.g i).sub S (B.g i)⟩, st₂)
  | .mul a b, st =>
      match evalPtDual S box a st with
      | none => none
      | some (A, st₁) =>
          (evalPtDual S box b st₁).map fun (B, st₂) =>
            (⟨A.v.mul S B.v,
              fun i => ((A.g i).mul S B.v).add S (A.v.mul S (B.g i))⟩, st₂)
  | .div a b _, st =>
      match evalPtDual S box a st with
      | none => none
      | some (A, st₁) =>
          match evalPtDual S box b st₁ with
          | none => none
          | some (B, st₂) =>
              match st₂.rcs with
              | [] => none
              | (q, rc) :: rest =>
                  match B.v.recip S q rc with
                  | none => none
                  | some R =>
                      let R2 := R.mul S R
                      let gR : Fin n → FG := fun i => ((B.g i).mul S R2).neg
                      some (⟨A.v.mul S R,
                        fun i => ((A.g i).mul S R).add S (A.v.mul S (gR i))⟩,
                        ⟨st₂.certs, rest, st₂.gcs⟩)
  | .sqrt e _ _, st =>
      match evalPtDual S box e st with
      | none => none
      | some (A, st') =>
          match st'.certs with
          | [] => none
          | (slo, shi, qD, rD) :: rest =>
              match A.v.sqrtC S slo shi qD rD with
              | none => none
              | some (V, D) =>
                  some (⟨V, fun i => (A.g i).mul S D⟩, ⟨rest, st'.rcs, st'.gcs⟩)
  | .trans k e N out, st =>
      match evalPtDual S box e st with
      | none => none
      | some (A, st') =>
          match transFG S k A.v N out with
          | none => none
          | some V =>
              let F : Option (FG × PtSt) :=
                match k with
                | .sinK => (transFG S .cosK A.v N out).map fun F => (F, st')
                | .cosK => (transFG S .sinK A.v N out).map fun T => (FG.neg T, st')
                | .arctanK =>
                    recipCert S (FG.add S ⟨2 ^ S, 0⟩ (A.v.mul S A.v)) st'
                | .atan1K =>
                    recipCert S (FG.add S ⟨2 ^ S, 0⟩ (A.v.mul S A.v)) st'
                | .lnK => recipCert S A.v st'
              match F with
              | none => none
              | some (F, st'') => some (⟨V, fun i => (A.g i).mul S F⟩, st'')
where
  /-- Consume one reciprocal certificate and run the grid reciprocal (the
  `1/(1+x²)` factor of `arctan`, `1/x` of `ln`; the certificate comes from
  the same stream as the `.div` reciprocals, in AST order). -/
  recipCert (S : ℕ) (a : FG) (st : PtSt) : Option (FG × PtSt) :=
    match st.rcs with
    | [] => none
    | (q, rc) :: rest =>
        (a.recip S q rc).map fun R => (R, ⟨st.certs, rest, st.gcs⟩)

/-! ### The leaf bound -/

/-- `n`-ary integer sum. -/
def isum {n : ℕ} (f : Fin n → Int) : Int := ∑ i, f i

theorem isum_spec {n : ℕ} (f : Fin n → Int) :
    ((isum f : ℤ) : ℝ) = ∑ i, ((f i : ℤ) : ℝ) := by
  unfold isum
  push_cast
  rfl

/-- Half-widths of the leaf box, on the grid. -/
def hwFG (S : ℕ) {n : ℕ} (box : Fin n → DInterval) : Fin n → Int :=
  fun i => ((box i).midRadius.r.chopCeilTo (-(S:ℤ))).m

/-- First-order term `Σᵢ |∂ᵢf(y)|·uᵢ` (ulp units). -/
def linTerm (S : ℕ) {n : ℕ} (M : PtDual n) (hw : Fin n → Int) : Int :=
  ((isum fun i => (iabs (M.g i).c + (M.g i).r) * hw i) + 2 ^ S - 1) / 2 ^ S

/-- Curvature term `½ Σᵢⱼ Mᵢⱼ·uᵢ·uⱼ` (ulp units). -/
def curvTerm (S : ℕ) {n : ℕ} (T : Fin n → Fin n → Int) (hw : Fin n → Int) : Int :=
  (((isum fun i => isum fun j => T i j * hw i * hw j) + 2 ^ (2 * S) - 1) / 2 ^ (2 * S) + 1) / 2

/-- **Design P leaf lower bound on the grid** (ulp units). -/
def ptLoBound (S : ℕ) {n : ℕ} (M : PtDual n) (hw : Fin n → Int)
    (T : Fin n → Fin n → Int) : Int :=
  (M.v.c - M.v.r) - linTerm S M hw - curvTerm S T hw

theorem ptLoBound_spec {S : ℕ} {n : ℕ} (M : PtDual n) (hw : Fin n → Int)
    (T : Fin n → Fin n → Int) :
    ((ptLoBound S M hw T : ℤ) : ℝ) * FG.u S
      = (((M.v.c : ℝ) - (M.v.r : ℝ)) * FG.u S - ((linTerm S M hw : ℤ) : ℝ) * FG.u S
          - ((curvTerm S T hw : ℤ) : ℝ) * FG.u S) := by
  unfold ptLoBound
  push_cast
  ring

/-! ### Tables, parameters and the checker -/

/-- Per-cell curvature table: the cell box plus `n×n` grid upper bounds. -/
structure CurvTab (n : ℕ) where
  cell : Fin n → DInterval
  M : Fin n → Fin n → Int

/-- Checker parameters. -/
structure PtParams (n : ℕ) where
  tab : CurvTab n
  scale : ℕ
  sqrtCerts : List (Int × Int × Int × Int)
  rcCerts : List (Int × Int)
  guardCerts : List (Int × Int)

/-- Semantic content of the curvature table (S2). -/
def CurvTab.Valid {n : ℕ} (S : ℕ) (T : CurvTab n) (e : IExpr n)
    (box : Fin n → DInterval) : Prop :=
  ∀ ρ, (∀ i, (box i).mem (ρ i)) →
    |e.evalReal ρ - (e.evalReal (ptOf box) +
        ∑ i, gd e (ptOf box) i * (ρ i - ptOf box i))|
      ≤ ((curvTerm S T.M (hwFG S box) : ℤ) : ℝ) * FG.u S

/-- Semantic content of the dual pass (S1). -/
def PtDual.Sound {n : ℕ} (S : ℕ) (e : IExpr n) (box : Fin n → DInterval)
    (M : PtDual n) : Prop :=
  M.v.mem S (e.evalReal (ptOf box)) ∧ ∀ i, (M.g i).mem S (gd e (ptOf box) i)

/-- Decidable box-inclusion check (`box ⊆ cell`). -/
def subsetB {n : ℕ} (box cell : Fin n → DInterval) : Bool :=
  (List.ofFn fun i => Dyadic.ble (cell i).lo (box i).lo
    && Dyadic.ble (box i).hi (cell i).hi).all id

/-- **The leaf check** (kernel `decide`). -/
def checkPosPt {n : ℕ} (P : PtParams n) (e : IExpr n)
    (box : Fin n → DInterval) : Bool :=
  subsetB box P.tab.cell &&
    match evalPtDual P.scale box e ⟨P.sqrtCerts, P.rcCerts, P.guardCerts⟩ with
    | none => false
    | some (M, _) => decide (0 < ptLoBound P.scale M (hwFG P.scale box) P.tab.M)

/-- **`checkPosPt_sound`** — a passing check, the two analytic interfaces and
the grid rounding of the box half-widths give positivity of `e` on the leaf. -/
theorem checkPosPt_sound {n : ℕ} (P : PtParams n) (e : IExpr n)
    (box : Fin n → DInterval)
    (hM : CurvTab.Valid P.scale P.tab e box)
    (hDual : ∀ (M : PtDual n) (st : PtSt),
      evalPtDual P.scale box e ⟨P.sqrtCerts, P.rcCerts, P.guardCerts⟩ = some (M, st) →
      PtDual.Sound P.scale e box M)
    (hHW : ∀ i, (box i).midRadius.r.toReal
      ≤ ((hwFG P.scale box i : ℤ) : ℝ) * FG.u P.scale)
    (hLin : ∀ (M : PtDual n),
      (∑ i, ((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
          * ((hwFG P.scale box i : ℤ) : ℝ)) * FG.u P.scale
        ≤ ((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ))
    (h : checkPosPt P e box = true) :
    ∀ ρ, (∀ i, (box i).mem (ρ i)) → 0 < e.evalReal ρ := by
  intro ρ hρ
  rw [checkPosPt, Bool.and_eq_true] at h
  obtain ⟨_hsub, hrest⟩ := h
  cases hE : evalPtDual P.scale box e ⟨P.sqrtCerts, P.rcCerts, P.guardCerts⟩ with
  | none => rw [hE] at hrest; simp at hrest
  | some Mst =>
    obtain ⟨M, st⟩ := Mst
    rw [hE] at hrest
    have hposZ : (0:ℤ) < ptLoBound P.scale M (hwFG P.scale box) P.tab.M := by
      rwa [decide_eq_true_eq] at hrest
    have hpos : (0:ℝ) < ((ptLoBound P.scale M (hwFG P.scale box) P.tab.M : ℤ) : ℝ) := by
      exact_mod_cast hposZ
    have hsound := hDual M st hE
    have hval : ((M.v.c : ℝ) - (M.v.r : ℝ)) * FG.u P.scale ≤ e.evalReal (ptOf box) :=
      FG.le_of_mem hsound.1
    have hG : ∀ i, |gd e (ptOf box) i|
        ≤ ((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ)) * FG.u P.scale :=
      fun i => FG.abs_le_of_mem (hsound.2 i)
    have hd : ∀ i, |ρ i - ptOf box i| ≤ ((hwFG P.scale box i : ℤ) : ℝ) * FG.u P.scale := by
      intro i
      have h1 : |ρ i - ptOf box i| ≤ (box i).midRadius.r.toReal :=
        DInterval.mem_midRadius (hρ i)
      linarith [h1, hHW i]
    have hlin' : ∑ i, gd e (ptOf box) i * (ρ i - ptOf box i)
        ≥ -(((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          -((((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
              * ((hwFG P.scale box i : ℤ) : ℝ)) * (FG.u P.scale * FG.u P.scale))
          ≤ gd e (ptOf box) i * (ρ i - ptOf box i) := by
        intro i _
        have h1 := hG i
        have h2 := hd i
        have hc0 : (0:ℝ) ≤ ((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ)) := by
          have ha : (0:ℝ) ≤ ((iabs (M.g i).c : ℤ) : ℝ) := by
            exact_mod_cast iabs_nonneg (M.g i).c
          have hb : (0:ℝ) ≤ ((M.g i).r : ℝ) := le_trans (abs_nonneg _) (hsound.2 i)
          linarith
        have habs : |gd e (ptOf box) i * (ρ i - ptOf box i)|
            ≤ (((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ)) * FG.u P.scale)
              * (((hwFG P.scale box i : ℤ) : ℝ) * FG.u P.scale) := by
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hc0 (le_of_lt (FG.u_pos P.scale)))
        have h4 := neg_abs_le (gd e (ptOf box) i * (ρ i - ptOf box i))
        nlinarith [habs, h4]
      calc ∑ i, gd e (ptOf box) i * (ρ i - ptOf box i)
          ≥ ∑ i, -((((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
              * ((hwFG P.scale box i : ℤ) : ℝ)) * (FG.u P.scale * FG.u P.scale)) :=
            Finset.sum_le_sum hterm
        _ = -(∑ i, (((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
              * ((hwFG P.scale box i : ℤ) : ℝ)) * (FG.u P.scale * FG.u P.scale)) := by
            rw [Finset.sum_neg_distrib]
        _ ≥ -(((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale) := by
            apply neg_le_neg
            calc ∑ i, (((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
                  * ((hwFG P.scale box i : ℤ) : ℝ)) * (FG.u P.scale * FG.u P.scale)
                = (∑ i, ((iabs (M.g i).c : ℝ) + ((M.g i).r : ℝ))
                  * ((hwFG P.scale box i : ℤ) : ℝ)) * (FG.u P.scale * FG.u P.scale) := by
                  rw [Finset.sum_mul]
              _ ≤ ((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale := by
                  nlinarith [hLin M, FG.u_pos P.scale]
    have hrem := abs_le.mp (hM ρ hρ)
    have hspec := ptLoBound_spec (S := P.scale) M (hwFG P.scale box) P.tab.M
    have hu := FG.u_pos P.scale
    have hstep : e.evalReal ρ ≥ ((M.v.c : ℝ) - (M.v.r : ℝ)) * FG.u P.scale
        - ((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale
        - ((curvTerm P.scale P.tab.M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale := by
      linarith [hrem.1, hval, hlin', hM ρ hρ]
    have hlb : (0:ℝ) < ((M.v.c : ℝ) - (M.v.r : ℝ)) * FG.u P.scale
        - ((linTerm P.scale M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale
        - ((curvTerm P.scale P.tab.M (hwFG P.scale box) : ℤ) : ℝ) * FG.u P.scale := by
      rw [← hspec]
      exact mul_pos hpos hu
    linarith [hstep, hlb]


end

end Kepler.Interval
