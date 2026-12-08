/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaEtaMono — lane `lp-ixpotpa-w123-w1`, W1.

HOL-faithful K1 monotone dimension reduction for the eta disjuncts of
`bank_IXPOTPA` (`ineq.hl:1265`, disjuncts 5/6; Lean statement
`PackingAuto21/Part01.lean:405-417`), following the construction order in
`t11-ixpotpa-gap-w1/IXPOTPA-GAP-REPORT.md` §S3.3 W1:

* **L-E1** (step monotonicity): on the eta slab the squared eta function
  `etaY a b c ^ 2 = a^2·b^2·c^2 / upsX (a^2) (b^2) (c^2)` is increasing in
  each coordinate.  Core identity (gap report §S3.3 W1):
  `∂(pqr/ups)/∂p = qr·(p² − (q−r)²)/ups²`; realized difference-free as

    p2·ups(p1) − p1·ups(p2) = (p2 − p1)·(p1·p2 − (q−r)·(q−r))

  so the monotone transfer needs no calculus.  Box arithmetic
  `a² ≥ 6.068 > |b² − c²|` (d3 side; F2 of `ixpotpa-arch-w1/SCOUT.md` §2.2).
* **L-E2** (corner/down-set corollary): on any sub-box of the slab the
  minimum of `etaY²` is attained at the low corner, so a corner pass lifts
  to the whole cell (`etaY_sq_mono_corner`).
* **Corner arithmetic** (`etaY_sq_gt_of_corner`): an exact rational corner
  comparison `num > (4489/2500)·ups` closes the leaf (the battery generator
  supplies `hkey` per leaf).

Eta slab (rational supersets of the bank box projections): with the landed
envelopes `2·hminus ∈ [2.4635, 2.46352]` (`NliBanks17.nb17_two_hminus_bounds`)
and `2·hplus = 2.6508` (`Wt1TowerDomain.w1_two_hplus`),
* `y1 ∈ [2.4635, 2.6508]` (`4927/2000`, `6627/2500`),
* `ya, yc ∈ [2, 2.46352]` (`15422/6250`).

Syntax discipline: squared terms are written as literal products (`x * x`)
throughout, so `linarith` sees one atom per product.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; additive module.
-/
import Kepler.Text.IneqClosureDefs

namespace Kepler.Text

set_option maxHeartbeats 4000000

/-- Numeric pins: the slab edges used throughout (exact rationals). -/
example : (2.4635 : ℝ) = 4927 / 2000 := by norm_num
example : (2.6508 : ℝ) = 6627 / 2500 := by norm_num
example : (2.46352 : ℝ) = 15397 / 6250 := by norm_num
example : (1.34 : ℝ) ^ 2 = 4489 / 2500 := by norm_num

/-! ## Generic order helpers -/

theorem sq_le_sq_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hy : 0 ≤ y := le_trans hx hxy
  have e1 : 0 ≤ x + y := by linarith
  have e2 : x - y ≤ 0 := by linarith
  have p : (x + y) * (x - y) ≤ 0 := by nlinarith [e1, e2]
  have e : x * x - y * y = (x + y) * (x - y) := by ring
  linarith

theorem sq_le_sq_of_abs {x K : ℝ} (hx : x ≤ K) (hx' : -K ≤ x) (hK : 0 ≤ K) :
    x * x ≤ K * K := by
  have e1 : 0 ≤ x + K := by linarith
  have e2 : x - K ≤ 0 := by linarith
  have p : (x + K) * (x - K) ≤ 0 := by nlinarith [e1, e2]
  have e : x * x - K * K = (x + K) * (x - K) := by ring
  linarith

/-! ## L-E1 core: `upsX` algebra and positivity -/

/-- Heron factorization: `upsX` at squared lengths is the product of the four
triangle factors.  This is the algebraic identity behind F2. -/
theorem upsX_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := by
  unfold upsX
  ring

/-- `upsX > 0` on the eta slab: the three triangle inequalities hold on the
slab with margin, so all four Heron factors are positive. -/
theorem upsX_pos_slab (a b c : ℝ)
    (ha : (2.4635:ℝ) ≤ a) (ha' : a ≤ 2.6508)
    (hb : (2:ℝ) ≤ b) (hb' : b ≤ 2.46352)
    (hc : (2:ℝ) ≤ c) (hc' : c ≤ 2.46352) :
    (0:ℝ) < upsX (a * a) (b * b) (c * c) := by
  have f1 : (0:ℝ) < a + b + c := by linarith
  have f2 : (0:ℝ) < b + c - a := by linarith
  have f3 : (0:ℝ) < a + c - b := by linarith
  have f4 : (0:ℝ) < a + b - c := by linarith
  rw [upsX_heron]
  exact mul_pos (mul_pos (mul_pos f1 f2) f3) f4

/-- `upsX` is symmetric in its first two arguments. -/
theorem upsX_symm12 (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

/-- `upsX` is symmetric in its last two arguments. -/
theorem upsX_symm23 (p q r : ℝ) : upsX p q r = upsX p r q := by
  unfold upsX; ring

/-- Squared-eta closed form: `etaY² = (p·q)·r / upsX p q r` at squared
lengths. -/
theorem etaY_sq_eq_div (a b c : ℝ) (hups : 0 < upsX (a*a) (b*b) (c*c)) :
    etaY a b c ^ 2
      = (a * a) * (b * b) * (c * c) / upsX (a * a) (b * b) (c * c) := by
  have hn : 0 ≤ (a * a) * (b * b) * (c * c) :=
    mul_nonneg (mul_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) (mul_self_nonneg c)
  have hq : 0 ≤ (a * a) * (b * b) * (c * c) / upsX (a * a) (b * b) (c * c) :=
    div_nonneg hn (le_of_lt hups)
  unfold etaY etaX
  rw [Real.sq_sqrt hq]

/-! ## L-E1: step monotonicity of the fraction form

`f(p,q,r) = (p·q)·r / upsX p q r`, `upsX p q r = -p²-q²-r²+2pq+2pr+2qr`.
Since `p2·ups(p1) − p1·ups(p2) = (p2−p1)·(p1·p2 − (q−r)·(q−r))`, monotonicity
in `p` on `p1 ≤ p2` is exactly `p1·p2 > (q−r)·(q−r)` (given `ups > 0` at both
ends and `q·r > 0`). -/

/-- The difference identity. -/
theorem upsX_pdiff (p1 p2 q r : ℝ) :
    p2 * upsX p1 q r - p1 * upsX p2 q r
      = (p2 - p1) * (p1 * p2 - (q - r) * (q - r)) := by
  unfold upsX
  ring

/-- Step monotonicity in the first (squared-length) coordinate. -/
theorem etaFrac_mono_p (p1 p2 q r : ℝ)
    (hq : 0 < q) (hr : 0 < r)
    (hu1 : 0 < upsX p1 q r) (hu2 : 0 < upsX p2 q r)
    (h12 : p1 ≤ p2)
    (hkey : (q - r) * (q - r) < p1 * p2) :
    p1 * q * r / upsX p1 q r ≤ p2 * q * r / upsX p2 q r := by
  have hqr : 0 ≤ q * r := le_of_lt (mul_pos hq hr)
  have h21 : 0 ≤ p2 - p1 := sub_nonneg.mpr h12
  have hk : 0 ≤ p1 * p2 - (q - r) * (q - r) := sub_nonneg.mpr (le_of_lt hkey)
  have hpos : 0 ≤ q * r * ((p2 - p1) * (p1 * p2 - (q - r) * (q - r))) :=
    mul_nonneg hqr (mul_nonneg h21 hk)
  have hEq : (p2 * q * r) * upsX p1 q r - (p1 * q * r) * upsX p2 q r
      = q * r * ((p2 - p1) * (p1 * p2 - (q - r) * (q - r))) := by
    have hstep : (p2 * q * r) * upsX p1 q r - (p1 * q * r) * upsX p2 q r
        = q * r * (p2 * upsX p1 q r - p1 * upsX p2 q r) := by ring
    rw [hstep, upsX_pdiff]
  have hmain : (p1 * q * r) * upsX p2 q r ≤ (p2 * q * r) * upsX p1 q r := by
    linarith [hEq, hpos]
  exact (div_le_div_iff₀ hu1 hu2).mpr hmain

/-- Step monotonicity in the second coordinate (via `upsX_symm12`). -/
theorem etaFrac_mono_q (q1 q2 p r : ℝ)
    (hp : 0 < p) (hr : 0 < r)
    (hu1 : 0 < upsX p q1 r) (hu2 : 0 < upsX p q2 r)
    (h12 : q1 ≤ q2)
    (hkey : (p - r) * (p - r) < q1 * q2) :
    p * q1 * r / upsX p q1 r ≤ p * q2 * r / upsX p q2 r := by
  have h1 := etaFrac_mono_p q1 q2 p r hp hr
    (hu1 := by rwa [upsX_symm12 q1 p r])
    (hu2 := by rwa [upsX_symm12 q2 p r])
    h12 hkey
  rw [upsX_symm12 q1 p r, upsX_symm12 q2 p r] at h1
  rw [show p * q1 * r = q1 * p * r from by ring,
      show p * q2 * r = q2 * p * r from by ring]
  exact h1

/-- Step monotonicity in the third coordinate (via `upsX_symm23`). -/
theorem etaFrac_mono_r (r1 r2 p q : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (hu1 : 0 < upsX p q r1) (hu2 : 0 < upsX p q r2)
    (h12 : r1 ≤ r2)
    (hkey : (p - q) * (p - q) < r1 * r2) :
    p * q * r1 / upsX p q r1 ≤ p * q * r2 / upsX p q r2 := by
  have h1 := etaFrac_mono_q r1 r2 p q hp hq
    (hu1 := by rwa [upsX_symm23 p r1 q])
    (hu2 := by rwa [upsX_symm23 p r2 q])
    h12 hkey
  rw [upsX_symm23 p r1 q, upsX_symm23 p r2 q] at h1
  rw [show p * q * r1 = p * r1 * q from by ring,
      show p * q * r2 = p * r2 * q from by ring]
  exact h1

/-! ## L-E2: corner transfer on the eta slab

Combined statement used by every battery leaf: if the exact value at the low
corner `(t, b1, c1)` is already above the threshold, the whole cell
`[t, a] × [b1, b2] × [c1, c2]` is above the threshold. -/

theorem etaY_sq_mono_corner (a1 a2 b1 b2 c1 c2 : ℝ)
    (ha : (2.4635:ℝ) ≤ a1) (ha' : a2 ≤ 2.6508)
    (hb : (2:ℝ) ≤ b1) (hb' : b2 ≤ 2.46352)
    (hc : (2:ℝ) ≤ c1) (hc' : c2 ≤ 2.46352)
    (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) (h3 : c1 ≤ c2) :
    etaY a1 b1 c1 ^ 2 ≤ etaY a2 b2 c2 ^ 2 := by
  -- squared-length bounds (product form)
  have lo2 : (2.4635:ℝ) * (2.4635:ℝ) ≤ a1 * a1 := sq_le_sq_of_le (by norm_num) ha
  have sa1 : (2:ℝ) * (2:ℝ) ≤ b1 * b1 := sq_le_sq_of_le (by norm_num) hb
  have sc1 : (2:ℝ) * (2:ℝ) ≤ c1 * c1 := sq_le_sq_of_le (by norm_num) hc
  have sb2 : b2 * b2 ≤ (2.46352:ℝ) * 2.46352 := sq_le_sq_of_le (by linarith) hb'
  have sc2 : c2 * c2 ≤ (2.46352:ℝ) * 2.46352 := sq_le_sq_of_le (by linarith) hc'
  have sa2 : a2 * a2 ≤ (2.6508:ℝ) * 2.6508 := sq_le_sq_of_le (by linarith) ha'
  have b2ge2 : (2:ℝ) ≤ b2 := le_trans hb h2
  have c2ge2 : (2:ℝ) ≤ c2 := le_trans hc h3
  have sb2lo : (2:ℝ) * (2:ℝ) ≤ b2 * b2 := sq_le_sq_of_le (by norm_num) b2ge2
  have sc2lo : (2:ℝ) * (2:ℝ) ≤ c2 * c2 := sq_le_sq_of_le (by norm_num) c2ge2
  have a2lo : (2.4635:ℝ) * (2.4635:ℝ) ≤ a2 * a2 :=
    sq_le_sq_of_le (by norm_num) (le_trans ha h1)
  -- upsX positivity at the four corners visited by the chain
  have u111 : 0 < upsX (a1 * a1) (b1 * b1) (c1 * c1) :=
    upsX_pos_slab a1 b1 c1 ha (le_trans h1 ha') hb (le_trans h2 hb')
      hc (le_trans h3 hc')
  have u211 : 0 < upsX (a2 * a2) (b1 * b1) (c1 * c1) :=
    upsX_pos_slab a2 b1 c1 (le_trans ha h1) ha' hb (le_trans h2 hb')
      hc (le_trans h3 hc')
  have u221 : 0 < upsX (a2 * a2) (b2 * b2) (c1 * c1) :=
    upsX_pos_slab a2 b2 c1 (le_trans ha h1) ha' b2ge2 hb' hc (le_trans h3 hc')
  have u222 : 0 < upsX (a2 * a2) (b2 * b2) (c2 * c2) :=
    upsX_pos_slab a2 b2 c2 (le_trans ha h1) ha' b2ge2 hb' c2ge2 hc'
  -- the three key inequalities |Δ|·|Δ| < product
  -- (p-coordinate): (b1² − c1²)·(b1² − c1²) < a1²·a2²
  have bp : b1 * b1 ≤ (2.46352:ℝ) * 2.46352 :=
    sq_le_sq_of_le (by linarith) (le_trans h2 hb')
  have cp : c1 * c1 ≤ (2.46352:ℝ) * 2.46352 :=
    sq_le_sq_of_le (by linarith) (le_trans h3 hc')
  have Kp : (((2.46352:ℝ) * 2.46352 - 2) * ((2.46352:ℝ) * 2.46352 - 2)
      < (2.4635:ℝ) * 2.4635 * ((2.4635:ℝ) * 2.4635)) := by norm_num
  have keyp : (b1 * b1 - c1 * c1) * (b1 * b1 - c1 * c1)
      < a1 * a1 * (a2 * a2) := by
    have habs : (b1 * b1 - c1 * c1) * (b1 * b1 - c1 * c1)
        ≤ ((2.46352:ℝ) * 2.46352 - 2) * ((2.46352:ℝ) * 2.46352 - 2) := by
      exact sq_le_sq_of_abs (by linarith [bp, sc1])
        (by linarith [sa1, cp]) (by norm_num)
    have hprod : (2.4635:ℝ) * 2.4635 * ((2.4635:ℝ) * 2.4635)
        ≤ a1 * a1 * (a2 * a2) := by
      exact mul_le_mul lo2 a2lo (by norm_num) (by linarith [lo2])
    linarith [habs, hprod, Kp]
  -- (q/r-coordinates): the wide-Y1 key 2.6508² − 2
  have Kq : (((2.6508:ℝ) * 2.6508 - 4) * ((2.6508:ℝ) * 2.6508 - 4)
      < (2:ℝ) * (2:ℝ) * ((2:ℝ) * (2:ℝ))) := by norm_num
  have keyq : ((a2 * a2) - c1 * c1) * ((a2 * a2) - c1 * c1)
      < b1 * b1 * (b2 * b2) := by
    have habs : ((a2 * a2) - c1 * c1) * ((a2 * a2) - c1 * c1)
        ≤ ((2.6508:ℝ) * 2.6508 - 4) * ((2.6508:ℝ) * 2.6508 - 4) := by
      exact sq_le_sq_of_abs (by linarith [sa2, sc1])
        (by linarith [a2lo, cp]) (by norm_num : (0:ℝ) ≤ (2.6508:ℝ) * 2.6508 - 4)
    have hprod : (2:ℝ) * (2:ℝ) * ((2:ℝ) * (2:ℝ)) ≤ b1 * b1 * (b2 * b2) := by
      exact mul_le_mul sa1 sb2lo (by norm_num) (by linarith [sa1])
    linarith [habs, hprod, Kq]
  have keyr : ((a2 * a2) - b2 * b2) * ((a2 * a2) - b2 * b2)
      < c1 * c1 * (c2 * c2) := by
    have habs : ((a2 * a2) - b2 * b2) * ((a2 * a2) - b2 * b2)
        ≤ ((2.6508:ℝ) * 2.6508 - 4) * ((2.6508:ℝ) * 2.6508 - 4) := by
      exact sq_le_sq_of_abs (by linarith [sa2, sb2])
        (by linarith [a2lo, bp]) (by norm_num : (0:ℝ) ≤ (2.6508:ℝ) * 2.6508 - 4)
    have hprod : (2:ℝ) * (2:ℝ) * ((2:ℝ) * (2:ℝ)) ≤ c1 * c1 * (c2 * c2) := by
      exact mul_le_mul sc1 sc2lo (by norm_num) (by linarith [sc1])
    linarith [habs, hprod, Kq]
  -- squared-length step bounds
  have sq1 : a1 * a1 ≤ a2 * a2 := sq_le_sq_of_le (by linarith) h1
  have sq2 : b1 * b1 ≤ b2 * b2 := sq_le_sq_of_le (by linarith) h2
  have sq3 : c1 * c1 ≤ c2 * c2 := sq_le_sq_of_le (by linarith) h3
  -- chain the three steps on the fraction form
  calc etaY a1 b1 c1 ^ 2
      = (a1 * a1) * (b1 * b1) * (c1 * c1) / upsX (a1 * a1) (b1 * b1) (c1 * c1) :=
        etaY_sq_eq_div a1 b1 c1 u111
    _ ≤ (a2 * a2) * (b1 * b1) * (c1 * c1) / upsX (a2 * a2) (b1 * b1) (c1 * c1) :=
        etaFrac_mono_p _ _ _ _ (by linarith) (by linarith) u111 u211 sq1 keyp
    _ ≤ (a2 * a2) * (b2 * b2) * (c1 * c1) / upsX (a2 * a2) (b2 * b2) (c1 * c1) :=
        etaFrac_mono_q _ _ _ _ (by linarith) (by linarith) u211 u221 sq2 keyq
    _ ≤ (a2 * a2) * (b2 * b2) * (c2 * c2) / upsX (a2 * a2) (b2 * b2) (c2 * c2) :=
        etaFrac_mono_r _ _ _ _ (by linarith) (by linarith) u221 u222 sq3 keyr
    _ = etaY a2 b2 c2 ^ 2 := (etaY_sq_eq_div a2 b2 c2 u222).symm

/-- **Corner arithmetic transfer**: given the exact rational comparison at the
corner (`num > (4489/2500)·ups`) plus `ups > 0`, the corner eta² clears the
threshold `1.34²`.  The battery generator proves `hkey` per leaf by
`norm_num`. -/
theorem etaY_sq_gt_of_corner (t b c : ℝ)
    (hb : (2:ℝ) ≤ b) (hc : (2:ℝ) ≤ c)
    (hups : 0 < upsX (t * t) (b * b) (c * c))
    (hkey : ((4489:ℝ)/2500) * upsX (t * t) (b * b) (c * c)
      < (t * t) * (b * b) * (c * c)) :
    etaY t b c ^ 2 > (4489:ℝ)/2500 := by
  rw [etaY_sq_eq_div t b c hups, gt_iff_lt, lt_div_iff₀ hups]
  exact hkey

/-- **Leaf lemma** (the shape emitted by the battery generator): on a cell
`y1 ∈ [t, hi] × [b1, b2] × [c1, c2]` of the slab, a passing low corner
`(t, b1, c1)` forces the eta disjunct on the whole cell. -/
theorem etaY_sq_gt_of_cell (t y1 b1 y2 c1 y6 : ℝ)
    (hslab : (2.4635:ℝ) ≤ t) (hhi : y1 ≤ 2.6508)
    (hb1 : (2:ℝ) ≤ b1) (hb2 : y2 ≤ 2.46352)
    (hc1 : (2:ℝ) ≤ c1) (hc2 : y6 ≤ 2.46352)
    (h1 : t ≤ y1) (h2 : b1 ≤ y2) (h3 : c1 ≤ y6)
    (hcorner : etaY t b1 c1 ^ 2 > (4489:ℝ)/2500) :
    etaY y1 y2 y6 ^ 2 > (4489:ℝ)/2500 :=
  lt_of_lt_of_le hcorner
    (etaY_sq_mono_corner t y1 b1 y2 c1 y6 hslab hhi hb1 hb2 hc1 hc2 h1 h2 h3)

/-- Corner upsX positivity at a battery leaf corner (literal slab bounds). -/
theorem upsX_pos_corner {t b c : ℝ}
    (ht : (2.4635:ℝ) ≤ t) (ht' : t ≤ 2.6508)
    (hb : (2:ℝ) ≤ b) (hb' : b ≤ 2.46352)
    (hc : (2:ℝ) ≤ c) (hc' : c ≤ 2.46352) :
    (0:ℝ) < upsX (t * t) (b * b) (c * c) :=
  upsX_pos_slab t b c ht ht' hb hb' hc hc'

#print axioms upsX_heron
#print axioms upsX_pos_slab
#print axioms upsX_symm12
#print axioms upsX_symm23
#print axioms etaY_sq_eq_div
#print axioms upsX_pdiff
#print axioms etaFrac_mono_p
#print axioms etaFrac_mono_q
#print axioms etaFrac_mono_r
#print axioms etaY_sq_mono_corner
#print axioms etaY_sq_gt_of_corner
#print axioms etaY_sq_gt_of_cell
#print axioms upsX_pos_corner


end Kepler.Text
