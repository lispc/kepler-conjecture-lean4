/-
Kepler.Nli.Kernels.Qitnpea.QitnpeaTablePoly — QITNPEA corner table, part 2/4:
the interval layer over `SphereKit` / `PackingAuto20` / `PackingAuto2`.

Part 2 of the probe sample (`T2_poly.lean`): constants as dyadic intervals at
`2^-80`, the `deltaX`/`deltaX4` polynomials over intervals, `lmfun` over an
interval, and one `dihY` slot with its guard `Bool`.

Provenance: verbatim body of `T2_poly.lean`, lane `nli-corner-table-w1`;
namespace `QITNPEATable` and every statement byte-identical.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Kernels.Qitnpea.QitnpeaTableCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

namespace QITNPEATable

open Kepler.Interval
open Kepler.Text

/-! ## 4. Constants as dyadic intervals at scale `2^-80` -/

/-- `π ∈ [3.14159265, 3.14159266]`. -/
def PI_I : DInterval := ⟨qLo 314159265 100000000, qHi 314159266 100000000⟩
/-- `π/2`. -/
def PI2_I : DInterval := DInterval.mul PI_I ⟨⟨1, -1⟩, ⟨1, -1⟩⟩
/-- `h0 = 1.26`. -/
def H0_I : DInterval := ⟨qLo 63 50, qHi 63 50⟩
/-- `2·h0 = 2.52` (the `lmfun` kink). -/
def TWO_H0_I : DInterval := ⟨qLo 63 25, qHi 63 25⟩
/-- `1/(h0-1) = 50/13`. -/
def INV0_I : DInterval := ⟨qLo 50 13, qHi 50 13⟩
/-- `mm1 ∈ [1.0120808, 1.0120809]`. -/
def MM1_I : DInterval := ⟨qLo 10120808 10000000, qHi 10120809 10000000⟩
/-- `mm2 ∈ [0.02541450, 0.02541451]`. -/
def MM2_I : DInterval := ⟨qLo 2541450 100000000, qHi 2541451 100000000⟩
/-- `4`. -/
def FOUR_I : DInterval := ⟨⟨4, 0⟩, ⟨4, 0⟩⟩
/-- `2`. -/
def TWO_I : DInterval := ⟨⟨2, 0⟩, ⟨2, 0⟩⟩
/-- `8`. -/
def EIGHT_I : DInterval := ⟨⟨8, 0⟩, ⟨8, 0⟩⟩
/-- `12`. -/
def TWELVE_I : DInterval := ⟨⟨12, 0⟩, ⟨12, 0⟩⟩
/-- `1/2`. -/
def HALF_I : DInterval := ⟨⟨1, -1⟩, ⟨1, -1⟩⟩
/-- The zero interval. -/
def ZERO_I : DInterval := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

theorem HALF_I_mem : HALF_I.mem (1 / 2) := by
  constructor <;> norm_num [HALF_I, DInterval.mem, Dyadic.toReal_def]

/-- **External input 1 of 3**: the landed `π` bracket
(`Kepler/Text/Gamma4Val.lean:33`, `g4v_pi_bounds_d8`, standard three).  The
probe could not import the landed module; on 4.32.2 it imports cleanly
(`ORCH_ERRATA.md` section 2) and `QitnpeaTable.cornerLB_two_closed` discharges
this hypothesis. -/
def PiBracket : Prop := (3.14159265 : ℝ) < Real.pi ∧ Real.pi < 3.14159266

/-- **External input 2 of 3**: the landed `mm1` bracket
(`Kepler/Text/Gamma4Val.lean:289`, `g4v_mm1_bounds`). -/
def Mm1Bracket : Prop := (1.0120808 : ℝ) ≤ mm1 ∧ mm1 ≤ (1.0120809 : ℝ)

/-- **External input 3 of 3**: the landed `mm2` bracket
(`Kepler/Text/Gamma4Val.lean:312`, `g4v_mm2_bounds`). -/
def Mm2Bracket : Prop := (0.02541450 : ℝ) ≤ mm2 ∧ mm2 ≤ (0.02541451 : ℝ)

theorem PI_I_mem (hb : PiBracket) : PI_I.mem Real.pi := by
  have h1 := qLo_le (n := 314159265) (d := 100000000) (by norm_num)
  have h2 := qHi_ge (n := 314159266) (d := 100000000) (by norm_num)
  have hb1 : (3.14159265 : ℝ) < Real.pi := hb.1
  have hb2 : Real.pi < (3.14159266 : ℝ) := hb.2
  have e1 : ((314159265 : ℝ) / 100000000) = 3.14159265 := by norm_num
  have e2 : ((314159266 : ℝ) / 100000000) = 3.14159266 := by norm_num
  constructor
  · show (qLo 314159265 100000000).toReal ≤ Real.pi
    linarith
  · show Real.pi ≤ (qHi 314159266 100000000).toReal
    linarith

theorem PI2_I_mem (hb : PiBracket) : PI2_I.mem (Real.pi / 2) := by
  have h := DInterval.mem_mul (PI_I_mem hb) HALF_I_mem
  have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rwa [e] at h

theorem H0_I_mem : H0_I.mem (63 / 50 : ℝ) :=
  ⟨qLo_le (by norm_num), qHi_ge (by norm_num)⟩

theorem TWO_H0_I_mem : TWO_H0_I.mem (63 / 25 : ℝ) :=
  ⟨qLo_le (by norm_num), qHi_ge (by norm_num)⟩

theorem INV0_I_mem : INV0_I.mem (50 / 13 : ℝ) :=
  ⟨qLo_le (by norm_num), qHi_ge (by norm_num)⟩

theorem MM1_I_mem (hb : Mm1Bracket) : MM1_I.mem mm1 := by
  have h1 := qLo_le (n := 10120808) (d := 10000000) (by norm_num)
  have h2 := qHi_ge (n := 10120809) (d := 10000000) (by norm_num)
  have hb1 : (1.0120808 : ℝ) ≤ mm1 := hb.1
  have hb2 : mm1 ≤ (1.0120809 : ℝ) := hb.2
  have e1 : ((10120808 : ℝ) / 10000000) = 1.0120808 := by norm_num
  have e2 : ((10120809 : ℝ) / 10000000) = 1.0120809 := by norm_num
  constructor
  · show (qLo 10120808 10000000).toReal ≤ mm1
    linarith
  · show mm1 ≤ (qHi 10120809 10000000).toReal
    linarith

theorem MM2_I_mem (hb : Mm2Bracket) : MM2_I.mem mm2 := by
  have h1 := qLo_le (n := 2541450) (d := 100000000) (by norm_num)
  have h2 := qHi_ge (n := 2541451) (d := 100000000) (by norm_num)
  have hb1 : (0.02541450 : ℝ) ≤ mm2 := hb.1
  have hb2 : mm2 ≤ (0.02541451 : ℝ) := hb.2
  have e1 : ((2541450 : ℝ) / 100000000) = 0.02541450 := by norm_num
  have e2 : ((2541451 : ℝ) / 100000000) = 0.02541451 := by norm_num
  constructor
  · show (qLo 2541450 100000000).toReal ≤ mm2
    linarith
  · show mm2 ≤ (qHi 2541451 100000000).toReal
    linarith

/-! ## 5. The `deltaX` / `deltaX4` polynomials over intervals -/

/-- `-x1 + x2 + x3 - x4 + x5 + x6`. -/
def lin1 (x1 x2 x3 x4 x5 x6 : DInterval) : DInterval :=
  ((((x1.neg.add x2).add x3).sub x4).add x5).add x6

/-- `x1 - x2 + x3 + x4 - x5 + x6`. -/
def lin2 (x1 x2 x3 x4 x5 x6 : DInterval) : DInterval :=
  ((((x1.sub x2).add x3).add x4).sub x5).add x6

/-- `x1 + x2 - x3 + x4 + x5 - x6`. -/
def lin3 (x1 x2 x3 x4 x5 x6 : DInterval) : DInterval :=
  ((((x1.add x2).sub x3).add x4).add x5).sub x6

theorem lin1_mem {x1 x2 x3 x4 x5 x6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : x1.mem a1) (h2 : x2.mem a2) (h3 : x3.mem a3) (h4 : x4.mem a4)
    (h5 : x5.mem a5) (h6 : x6.mem a6) :
    (lin1 x1 x2 x3 x4 x5 x6).mem (-a1 + a2 + a3 - a4 + a5 + a6) := by
  unfold lin1
  exact DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_sub (DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_neg h1) h2) h3) h4) h5) h6

theorem lin2_mem {x1 x2 x3 x4 x5 x6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : x1.mem a1) (h2 : x2.mem a2) (h3 : x3.mem a3) (h4 : x4.mem a4)
    (h5 : x5.mem a5) (h6 : x6.mem a6) :
    (lin2 x1 x2 x3 x4 x5 x6).mem (a1 - a2 + a3 + a4 - a5 + a6) := by
  unfold lin2
  exact DInterval.mem_add
    (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add
      (DInterval.mem_sub h1 h2) h3) h4) h5) h6

theorem lin3_mem {x1 x2 x3 x4 x5 x6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : x1.mem a1) (h2 : x2.mem a2) (h3 : x3.mem a3) (h4 : x4.mem a4)
    (h5 : x5.mem a5) (h6 : x6.mem a6) :
    (lin3 x1 x2 x3 x4 x5 x6).mem (a1 + a2 - a3 + a4 + a5 - a6) := by
  unfold lin3
  exact DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add
    (DInterval.mem_sub (DInterval.mem_add h1 h2) h3) h4) h5) h6

/-- `deltaX` over intervals (body mirrored term for term). -/
def deltaI (x1 x2 x3 x4 x5 x6 : DInterval) : DInterval :=
  let t1 := DInterval.mul (DInterval.mul x1 x4) (lin1 x1 x2 x3 x4 x5 x6)
  let t2 := DInterval.mul (DInterval.mul x2 x5) (lin2 x1 x2 x3 x4 x5 x6)
  let t3 := DInterval.mul (DInterval.mul x3 x6) (lin3 x1 x2 x3 x4 x5 x6)
  let v1 := DInterval.mul (DInterval.mul x2 x3) x4
  let v2 := DInterval.mul (DInterval.mul x1 x3) x5
  let v3 := DInterval.mul (DInterval.mul x1 x2) x6
  let v4 := DInterval.mul (DInterval.mul x4 x5) x6
  DInterval.sub (DInterval.sub (DInterval.sub (DInterval.sub
    (DInterval.add (DInterval.add t1 t2) t3) v1) v2) v3) v4

theorem deltaI_mem {x1 x2 x3 x4 x5 x6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : x1.mem a1) (h2 : x2.mem a2) (h3 : x3.mem a3) (h4 : x4.mem a4)
    (h5 : x5.mem a5) (h6 : x6.mem a6) :
    (deltaI x1 x2 x3 x4 x5 x6).mem (deltaX a1 a2 a3 a4 a5 a6) := by
  have ht1 : (DInterval.mul (DInterval.mul x1 x4) (lin1 x1 x2 x3 x4 x5 x6)).mem
      (a1 * a4 * (-a1 + a2 + a3 - a4 + a5 + a6)) :=
    DInterval.mem_mul (DInterval.mem_mul h1 h4) (lin1_mem h1 h2 h3 h4 h5 h6)
  have ht2 : (DInterval.mul (DInterval.mul x2 x5) (lin2 x1 x2 x3 x4 x5 x6)).mem
      (a2 * a5 * (a1 - a2 + a3 + a4 - a5 + a6)) :=
    DInterval.mem_mul (DInterval.mem_mul h2 h5) (lin2_mem h1 h2 h3 h4 h5 h6)
  have ht3 : (DInterval.mul (DInterval.mul x3 x6) (lin3 x1 x2 x3 x4 x5 x6)).mem
      (a3 * a6 * (a1 + a2 - a3 + a4 + a5 - a6)) :=
    DInterval.mem_mul (DInterval.mem_mul h3 h6) (lin3_mem h1 h2 h3 h4 h5 h6)
  have hv1 : (DInterval.mul (DInterval.mul x2 x3) x4).mem (a2 * a3 * a4) :=
    DInterval.mem_mul (DInterval.mem_mul h2 h3) h4
  have hv2 : (DInterval.mul (DInterval.mul x1 x3) x5).mem (a1 * a3 * a5) :=
    DInterval.mem_mul (DInterval.mem_mul h1 h3) h5
  have hv3 : (DInterval.mul (DInterval.mul x1 x2) x6).mem (a1 * a2 * a6) :=
    DInterval.mem_mul (DInterval.mem_mul h1 h2) h6
  have hv4 : (DInterval.mul (DInterval.mul x4 x5) x6).mem (a4 * a5 * a6) :=
    DInterval.mem_mul (DInterval.mem_mul h4 h5) h6
  have hu1 := DInterval.mem_add ht1 ht2
  have hu2 := DInterval.mem_add hu1 ht3
  have hw1 := DInterval.mem_sub hu2 hv1
  have hw2 := DInterval.mem_sub hw1 hv2
  have hw3 := DInterval.mem_sub hw2 hv3
  unfold deltaI deltaX
  exact DInterval.mem_sub hw3 hv4

/-- `deltaX4` over intervals (body mirrored term for term). -/
def deltaX4I (x1 x2 x3 x4 x5 x6 : DInterval) : DInterval :=
  DInterval.add
    (DInterval.sub (DInterval.add (DInterval.add
      (DInterval.sub (DInterval.neg (DInterval.mul x2 x3))
        (DInterval.mul x1 x4)) (DInterval.mul x2 x5))
      (DInterval.mul x3 x6)) (DInterval.mul x5 x6))
    (DInterval.mul x1 (lin1 x1 x2 x3 x4 x5 x6))

theorem deltaX4I_mem {x1 x2 x3 x4 x5 x6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : x1.mem a1) (h2 : x2.mem a2) (h3 : x3.mem a3) (h4 : x4.mem a4)
    (h5 : x5.mem a5) (h6 : x6.mem a6) :
    (deltaX4I x1 x2 x3 x4 x5 x6).mem (deltaX4 a1 a2 a3 a4 a5 a6) := by
  have hb1 : (DInterval.neg (DInterval.mul x2 x3)).mem (-(a2 * a3)) :=
    DInterval.mem_neg (DInterval.mem_mul h2 h3)
  have hb2 := DInterval.mem_sub hb1 (DInterval.mem_mul h1 h4)
  have hb3 := DInterval.mem_add hb2 (DInterval.mem_mul h2 h5)
  have hb4 := DInterval.mem_add hb3 (DInterval.mem_mul h3 h6)
  have hb5 := DInterval.mem_sub hb4 (DInterval.mem_mul h5 h6)
  have hb6 := DInterval.mem_add hb5 (DInterval.mem_mul h1 (lin1_mem h1 h2 h3 h4 h5 h6))
  unfold deltaX4I deltaX4
  rw [show (-a2 * a3 - a1 * a4 + a2 * a5 + a3 * a6 - a5 * a6 +
        a1 * (-a1 + a2 + a3 - a4 + a5 + a6))
      = (-(a2 * a3) - a1 * a4 + a2 * a5 + a3 * a6 - a5 * a6 +
        a1 * (-a1 + a2 + a3 - a4 + a5 + a6)) by ring]
  exact hb6

/-! ## 6. `lmfun` over an interval -/

/-- `lmfun` over an interval: `(h0 - y/2)/(h0 - 1)` where the whole interval is
at or below the kink, `0` above it, and the hull when the kink is straddled
(the two branches agree at the kink, so the hull is sound and stays tight). -/
def lmfunAt (y : DInterval) : DInterval :=
  let lin : DInterval := DInterval.mul (DInterval.sub H0_I (DInterval.mul y HALF_I)) INV0_I
  if Kepler.Interval.Dyadic.ble y.hi (TWO_H0_I).lo then lin
  else if Kepler.Interval.Dyadic.blt (TWO_H0_I).hi y.lo then ZERO_I
  else DInterval.hull lin ZERO_I

theorem lmfunAt_mem {y : DInterval} {a : ℝ} (hy : y.mem a) :
    (lmfunAt y).mem (lmfun (a * (1 / 2))) := by
  have hh0 : h0 = 63 / 50 := by unfold h0; norm_num
  have hh1 : h0 - 1 = 13 / 50 := by unfold h0; norm_num
  have hmul : (DInterval.mul y HALF_I).mem (a * (1/2)) := DInterval.mem_mul hy HALF_I_mem
  have hlin0 : (DInterval.mul (DInterval.sub H0_I (DInterval.mul y HALF_I)) INV0_I).mem
      ((63/50 - a * (1/2)) / (13/50)) := by
    have h1 := DInterval.mem_mul (DInterval.mem_sub H0_I_mem hmul) INV0_I_mem
    have e : (63/50 - a * (1/2)) * (50/13) = (63/50 - a * (1/2)) / (13/50) := by
      rw [div_eq_mul_inv]
      congr 1
      norm_num
    rwa [e] at h1
  have hlin : (DInterval.mul (DInterval.sub H0_I (DInterval.mul y HALF_I)) INV0_I).mem
      ((h0 - a * (1/2)) / (h0 - 1)) := by
    rw [hh0]
    have hden : (63/50 - 1 : ℝ) = 13/50 := by norm_num
    rw [hden]
    exact hlin0
  obtain ⟨hal, hau⟩ := hy
  have earg : lmfun (a * (1 / 2)) = if a * (1/2) ≤ h0 then (h0 - a * (1/2)) / (h0 - 1) else 0 :=
    rfl
  rw [earg]
  unfold lmfunAt
  split
  · next hb =>
    have hble : a ≤ 63 / 25 :=
      le_trans hau (le_trans (Kepler.Interval.Dyadic.ble_toReal hb) TWO_H0_I_mem.1)
    have h2 : a * (1/2) ≤ h0 := by rw [hh0]; linarith
    rw [if_pos h2]
    exact hlin
  · split
    · next hb =>
      have hb' := Kepler.Interval.Dyadic.blt_toReal hb
      have hgt : 63 / 25 < a :=
        lt_of_lt_of_le (lt_of_le_of_lt TWO_H0_I_mem.2 hb') hal
      have h2 : ¬ (a * (1/2) ≤ h0) := by rw [hh0]; linarith
      rw [if_neg h2]
      exact ⟨by norm_num [ZERO_I, DInterval.mem, Dyadic.toReal_def],
             by norm_num [ZERO_I, DInterval.mem, Dyadic.toReal_def]⟩
    · by_cases h2 : a * (1/2) ≤ h0
      · rw [if_pos h2]
        exact DInterval.mem_hull_left hlin
      · rw [if_neg h2]
        exact DInterval.mem_hull_right ⟨by norm_num [ZERO_I, DInterval.mem, Dyadic.toReal_def],
          by norm_num [ZERO_I, DInterval.mem, Dyadic.toReal_def]⟩

/-! ## 7. `dihY` over intervals: the atan2 branch, with the guard in the `Bool` -/

/-- The square-root bit budget: radicands are mantissas at exponents down to
`2^-560`, so this is ample headroom. -/
def SQB : ℕ := 400

/-- One dihedral slot over intervals.  The second component is the `Bool`
guard bundle: `(I, true)` means `I` encloses `dihY a1 … a6`; `(I, false)`
carries no information (always sound, possibly incomplete). -/
def dihYAt (y1 y2 y3 y4 y5 y6 : DInterval) (N : ℕ) (OUT : ℤ) : DInterval × Bool :=
  let x1 := DInterval.mul y1 y1
  let x2 := DInterval.mul y2 y2
  let x3 := DInterval.mul y3 y3
  let x4 := DInterval.mul y4 y4
  let x5 := DInterval.mul y5 y5
  let x6 := DInterval.mul y6 y6
  let Δ := deltaI x1 x2 x3 x4 x5 x6
  let d := DInterval.neg (deltaX4I x1 x2 x3 x4 x5 x6)
  match sqrtDI SQB (DInterval.mul (DInterval.mul FOUR_I x1) Δ) with
  | none => (ZERO_I, false)
  | some s =>
    if Kepler.Interval.Dyadic.blt (DInterval.abs d).hi s.lo then
      match DInterval.div d s OUT with
      | none => (ZERO_I, false)
      | some u =>
        match Kepler.Interval.arctanI u N OUT with
        | none => (ZERO_I, false)
        | some a => (DInterval.add PI2_I a, true)
    else (ZERO_I, false)

theorem dihYAt_sound {y1 y2 y3 y4 y5 y6 : DInterval} {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : y1.mem a1) (h2 : y2.mem a2) (h3 : y3.mem a3) (h4 : y4.mem a4)
    (h5 : y5.mem a5) (h6 : y6.mem a6) {N : ℕ} {OUT : ℤ} (hbpi : PiBracket)
    (hg : (dihYAt y1 y2 y3 y4 y5 y6 N OUT).2 = true) :
    (dihYAt y1 y2 y3 y4 y5 y6 N OUT).1.mem (dihY a1 a2 a3 a4 a5 a6) := by
  have hx1 := DInterval.mem_mul h1 h1
  have hx2 := DInterval.mem_mul h2 h2
  have hx3 := DInterval.mem_mul h3 h3
  have hx4 := DInterval.mem_mul h4 h4
  have hx5 := DInterval.mem_mul h5 h5
  have hx6 := DInterval.mem_mul h6 h6
  have hΔ := deltaI_mem hx1 hx2 hx3 hx4 hx5 hx6
  have hd := DInterval.mem_neg (deltaX4I_mem hx1 hx2 hx3 hx4 hx5 hx6)
  have hfour : (FOUR_I).mem (4:ℝ) := by
    constructor <;> norm_num [FOUR_I, DInterval.mem, Dyadic.toReal_def]
  have hrad : (DInterval.mul (DInterval.mul FOUR_I (DInterval.mul y1 y1))
      (deltaI (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3)
        (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))).mem
      (4 * (a1 * a1) *
        (deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))) :=
    DInterval.mem_mul (DInterval.mem_mul hfour hx1) hΔ
  unfold dihYAt at hg ⊢
  dsimp only at hg ⊢
  by_cases hsN : sqrtDI SQB (DInterval.mul (DInterval.mul FOUR_I (DInterval.mul y1 y1)) (deltaI (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) = none
  · rw [hsN] at hg
    simp at hg
  · obtain ⟨s, hs⟩ : ∃ s, sqrtDI SQB (DInterval.mul (DInterval.mul FOUR_I (DInterval.mul y1 y1)) (deltaI (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) = some s := by
      cases h : sqrtDI SQB (DInterval.mul (DInterval.mul FOUR_I (DInterval.mul y1 y1)) (deltaI (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) with
      | none => exact absurd h hsN
      | some s => exact ⟨s, rfl⟩
    rw [hs] at hg ⊢
    try dsimp only at hg ⊢
    have hs' := sqrtDI_mem hs hrad
    by_cases hbl : Kepler.Interval.Dyadic.blt (DInterval.abs (DInterval.neg (deltaX4I (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6)))).hi s.lo
    · rw [if_pos hbl] at hg ⊢
      try dsimp only at hg ⊢
      by_cases huN : DInterval.div (DInterval.neg (deltaX4I (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) s OUT = none
      · rw [huN] at hg
        simp at hg
      · obtain ⟨u, hu⟩ : ∃ u, DInterval.div (DInterval.neg (deltaX4I (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) s OUT = some u := by
          cases h : DInterval.div (DInterval.neg (deltaX4I (DInterval.mul y1 y1) (DInterval.mul y2 y2) (DInterval.mul y3 y3) (DInterval.mul y4 y4) (DInterval.mul y5 y5) (DInterval.mul y6 y6))) s OUT with
          | none => exact absurd h huN
          | some u => exact ⟨u, rfl⟩
        rw [hu] at hg ⊢
        try dsimp only at hg ⊢
        by_cases haN : Kepler.Interval.arctanI u N OUT = none
        · rw [haN] at hg
          simp at hg
        · obtain ⟨a, ha⟩ : ∃ a, Kepler.Interval.arctanI u N OUT = some a := by
            cases h : Kepler.Interval.arctanI u N OUT with
            | none => exact absurd h haN
            | some a => exact ⟨a, rfl⟩
          rw [ha] at hg ⊢
          try dsimp only at hg ⊢
          have hbr : |(-(deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)))|
              < Real.sqrt (4 * (a1 * a1) *
                  (deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))) := by
            have hab := DInterval.mem_abs hd
            exact lt_of_lt_of_le
              (lt_of_le_of_lt hab.2 (Kepler.Interval.Dyadic.blt_toReal hbl)) hs'.1
          have hu' := DInterval.div_sound hu hd hs'
          have ha' := Kepler.Interval.arctanI_sound hu' ha
          have hsum := DInterval.mem_add (PI2_I_mem hbpi) ha'
          have e : Real.pi / 2 + Real.arctan
              ((-(deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6))) /
                Real.sqrt (4 * (a1 * a1) *
                  (deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6)))) =
              dihY a1 a2 a3 a4 a5 a6 := by
            unfold dihY dihXf atn2
            rw [if_pos hbr]
          rwa [e] at hsum
    · rw [if_neg hbl] at hg
      simp at hg

/-! ## 8. Row assembly: `gamma4fgcy` at a table row -/

/-- A table row is six integers `c` meaning the corner coordinate `c / 10^4`. -/
def rowItv (r : List ℤ) (i : ℕ) : DInterval := qI (r.getD i 0) 10000

/-- The corner coordinate of a row, as a real. -/
noncomputable def rowPt (r : List ℤ) (i : ℕ) : ℝ := (r.getD i 0 : ℝ) / 10000

theorem rowItv_mem (r : List ℤ) (i : ℕ) : (rowItv r i).mem (rowPt r i) :=
  qI_mem (by norm_num)

/-- `gamma4fgcy` at a row's corner. -/
noncomputable def rowG4 (r : List ℤ) : ℝ :=
  gamma4fgcy (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3) (rowPt r 4) (rowPt r 5) lmfun

theorem TWELVE_I_mem : TWELVE_I.mem (12 : ℝ) := by
  constructor <;> norm_num [TWELVE_I, DInterval.mem, Dyadic.toReal_def]

/-- The four-`solY` sum interval (mirrors `vol4f`'s first bracket). -/
def solSumI (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : DInterval) : DInterval :=
  DInterval.add (DInterval.add (DInterval.add
    (DInterval.sub (DInterval.add (DInterval.add d1 d2) d3) PI_I)
    (DInterval.sub (DInterval.add (DInterval.add d4 d5) d6) PI_I))
    (DInterval.sub (DInterval.add (DInterval.add d7 d8) d9) PI_I))
    (DInterval.sub (DInterval.add (DInterval.add d10 d11) d12) PI_I)

theorem solSumI_mem {d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : DInterval}
    {a1 a2 a3 a4 a5 a6 : ℝ} (hbpi : PiBracket)
    (h1 : d1.mem (dihY a1 a2 a3 a4 a5 a6))
    (h2 : d2.mem (dihY a2 a3 a1 a5 a6 a4))
    (h3 : d3.mem (dihY a3 a1 a2 a6 a4 a5))
    (h4 : d4.mem (dihY a1 a5 a6 a4 a2 a3))
    (h5 : d5.mem (dihY a5 a6 a1 a2 a3 a4))
    (h6 : d6.mem (dihY a6 a1 a5 a3 a4 a2))
    (h7 : d7.mem (dihY a4 a5 a3 a1 a2 a6))
    (h8 : d8.mem (dihY a5 a3 a4 a2 a6 a1))
    (h9 : d9.mem (dihY a3 a4 a5 a6 a1 a2))
    (h10 : d10.mem (dihY a4 a2 a6 a1 a5 a3))
    (h11 : d11.mem (dihY a2 a6 a4 a5 a3 a1))
    (h12 : d12.mem (dihY a6 a4 a2 a3 a1 a5)) :
    (solSumI d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12).mem
      (solY a1 a2 a3 a4 a5 a6 + solY a1 a5 a6 a4 a2 a3 +
       solY a4 a5 a3 a1 a2 a6 + solY a4 a2 a6 a1 a5 a3) := by
  have hp := PI2_I_mem hbpi
  have hp' : PI_I.mem Real.pi := PI_I_mem hbpi
  have hA : (DInterval.sub (DInterval.add (DInterval.add d1 d2) d3) PI_I).mem
      (solY a1 a2 a3 a4 a5 a6) := by
    have h := DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add h1 h2) h3) hp'
    have e : ((dihY a1 a2 a3 a4 a5 a6 + dihY a2 a3 a1 a5 a6 a4) +
        dihY a3 a1 a2 a6 a4 a5) - Real.pi = solY a1 a2 a3 a4 a5 a6 := rfl
    rwa [e] at h
  have hB : (DInterval.sub (DInterval.add (DInterval.add d4 d5) d6) PI_I).mem
      (solY a1 a5 a6 a4 a2 a3) := by
    have h := DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add h4 h5) h6) hp'
    have e : ((dihY a1 a5 a6 a4 a2 a3 + dihY a5 a6 a1 a2 a3 a4) +
        dihY a6 a1 a5 a3 a4 a2) - Real.pi = solY a1 a5 a6 a4 a2 a3 := rfl
    rwa [e] at h
  have hC : (DInterval.sub (DInterval.add (DInterval.add d7 d8) d9) PI_I).mem
      (solY a4 a5 a3 a1 a2 a6) := by
    have h := DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add h7 h8) h9) hp'
    have e : ((dihY a4 a5 a3 a1 a2 a6 + dihY a5 a3 a4 a2 a6 a1) +
        dihY a3 a4 a5 a6 a1 a2) - Real.pi = solY a4 a5 a3 a1 a2 a6 := rfl
    rwa [e] at h
  have hD : (DInterval.sub (DInterval.add (DInterval.add d10 d11) d12) PI_I).mem
      (solY a4 a2 a6 a1 a5 a3) := by
    have h := DInterval.mem_sub (DInterval.mem_add (DInterval.mem_add h10 h11) h12) hp'
    have e : ((dihY a4 a2 a6 a1 a5 a3 + dihY a2 a6 a4 a5 a3 a1) +
        dihY a6 a4 a2 a3 a1 a5) - Real.pi = solY a4 a2 a6 a1 a5 a3 := rfl
    rwa [e] at h
  exact DInterval.mem_add (DInterval.mem_add (DInterval.mem_add hA hB) hC) hD

/-- The six `lmfun · dihY` terms (mirrors `vol4f`'s second bracket). -/
def dSumI (l1 l2 l3 l4 l5 l6 e1 e2 e3 e4 e5 e6 : DInterval) : DInterval :=
  DInterval.add (DInterval.add (DInterval.add (DInterval.add (DInterval.add
    (DInterval.mul l1 e1) (DInterval.mul l2 e2)) (DInterval.mul l3 e3))
    (DInterval.mul l4 e4)) (DInterval.mul l5 e5)) (DInterval.mul l6 e6)

theorem dSumI_mem {l1 l2 l3 l4 l5 l6 e1 e2 e3 e4 e5 e6 : DInterval}
    {a1 a2 a3 a4 a5 a6 : ℝ}
    (h1 : l1.mem (lmfun ((a1) * (1/2)))) (h2 : l2.mem (lmfun ((a2) * (1/2))))
    (h3 : l3.mem (lmfun ((a3) * (1/2)))) (h4 : l4.mem (lmfun ((a4) * (1/2))))
    (h5 : l5.mem (lmfun ((a5) * (1/2)))) (h6 : l6.mem (lmfun ((a6) * (1/2))))
    (g1 : e1.mem (dihY a1 a2 a3 a4 a5 a6))
    (g2 : e2.mem (dihY a2 a3 a1 a5 a6 a4))
    (g3 : e3.mem (dihY a3 a1 a2 a6 a4 a5))
    (g4 : e4.mem (dihY a4 a3 a5 a1 a6 a2))
    (g5 : e5.mem (dihY a5 a1 a6 a2 a4 a3))
    (g6 : e6.mem (dihY a6 a1 a5 a3 a4 a2)) :
    (dSumI l1 l2 l3 l4 l5 l6 e1 e2 e3 e4 e5 e6).mem
      (lmfun (a1/2) * dihY a1 a2 a3 a4 a5 a6 +
       lmfun (a2/2) * dihY a2 a3 a1 a5 a6 a4 +
       lmfun (a3/2) * dihY a3 a1 a2 a6 a4 a5 +
       lmfun (a4/2) * dihY a4 a3 a5 a1 a6 a2 +
       lmfun (a5/2) * dihY a5 a1 a6 a2 a4 a3 +
       lmfun (a6/2) * dihY a6 a1 a5 a3 a4 a2) := by
  have k1 := DInterval.mem_mul h1 g1
  have k2 := DInterval.mem_mul h2 g2
  have k3 := DInterval.mem_mul h3 g3
  have k4 := DInterval.mem_mul h4 g4
  have k5 := DInterval.mem_mul h5 g5
  have k6 := DInterval.mem_mul h6 g6
  have e1' : lmfun (a1 * (1/2)) = lmfun (a1/2) := by ring_nf
  have e2' : lmfun (a2 * (1/2)) = lmfun (a2/2) := by ring_nf
  have e3' : lmfun (a3 * (1/2)) = lmfun (a3/2) := by ring_nf
  have e4' : lmfun (a4 * (1/2)) = lmfun (a4/2) := by ring_nf
  have e5' : lmfun (a5 * (1/2)) = lmfun (a5/2) := by ring_nf
  have e6' : lmfun (a6 * (1/2)) = lmfun (a6/2) := by ring_nf
  rw [e1'] at k1; rw [e2'] at k2; rw [e3'] at k3
  rw [e4'] at k4; rw [e5'] at k5; rw [e6'] at k6
  exact DInterval.mem_add (DInterval.mem_add (DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_add k1 k2) k3) k4) k5) k6

/-- The `volY` lower end of a row, with its guard. -/
def volYLo (r : List ℤ) (OUT : ℤ) : Dy × Bool :=
  let x1 := DInterval.mul (rowItv r 0) (rowItv r 0)
  let x2 := DInterval.mul (rowItv r 1) (rowItv r 1)
  let x3 := DInterval.mul (rowItv r 2) (rowItv r 2)
  let x4 := DInterval.mul (rowItv r 3) (rowItv r 3)
  let x5 := DInterval.mul (rowItv r 4) (rowItv r 4)
  let x6 := DInterval.mul (rowItv r 5) (rowItv r 5)
  let vOpt := sqrtDI SQB (deltaI x1 x2 x3 x4 x5 x6)
  let volOpt := DInterval.div (vOpt.getD ZERO_I) TWELVE_I OUT
  ((volOpt.getD ZERO_I).lo, vOpt.isSome && volOpt.isSome)

theorem volYLo_le (r : List ℤ) {OUT : ℤ}
    (hg : (volYLo r OUT).2 = true) :
    (volYLo r OUT).1.toReal ≤ volY (rowPt r 0) (rowPt r 1) (rowPt r 2)
      (rowPt r 3) (rowPt r 4) (rowPt r 5) := by
  have h1 := rowItv_mem r 0
  have h2 := rowItv_mem r 1
  have h3 := rowItv_mem r 2
  have h4 := rowItv_mem r 3
  have h5 := rowItv_mem r 4
  have h6 := rowItv_mem r 5
  have hΔ := deltaI_mem (DInterval.mem_mul h1 h1) (DInterval.mem_mul h2 h2)
    (DInterval.mem_mul h3 h3) (DInterval.mem_mul h4 h4)
    (DInterval.mem_mul h5 h5) (DInterval.mem_mul h6 h6)
  unfold volYLo at hg ⊢
  dsimp only at hg ⊢
  by_cases hvN : sqrtDI SQB (deltaI (DInterval.mul (rowItv r 0) (rowItv r 0))
      (DInterval.mul (rowItv r 1) (rowItv r 1)) (DInterval.mul (rowItv r 2) (rowItv r 2))
      (DInterval.mul (rowItv r 3) (rowItv r 3)) (DInterval.mul (rowItv r 4) (rowItv r 4))
      (DInterval.mul (rowItv r 5) (rowItv r 5))) = none
  · rw [hvN] at hg
    simp at hg
  · obtain ⟨v, hv⟩ : ∃ v, sqrtDI SQB (deltaI (DInterval.mul (rowItv r 0) (rowItv r 0))
        (DInterval.mul (rowItv r 1) (rowItv r 1)) (DInterval.mul (rowItv r 2) (rowItv r 2))
        (DInterval.mul (rowItv r 3) (rowItv r 3)) (DInterval.mul (rowItv r 4) (rowItv r 4))
        (DInterval.mul (rowItv r 5) (rowItv r 5))) = some v := by
      cases h : sqrtDI SQB (deltaI (DInterval.mul (rowItv r 0) (rowItv r 0))
          (DInterval.mul (rowItv r 1) (rowItv r 1)) (DInterval.mul (rowItv r 2) (rowItv r 2))
          (DInterval.mul (rowItv r 3) (rowItv r 3)) (DInterval.mul (rowItv r 4) (rowItv r 4))
          (DInterval.mul (rowItv r 5) (rowItv r 5))) with
      | none => exact absurd h hvN
      | some v => exact ⟨v, rfl⟩
    rw [hv] at hg ⊢
    simp only [Option.getD_some] at hg ⊢
    try dsimp only at hg ⊢
    have hv' := sqrtDI_mem hv hΔ
    by_cases hwN : DInterval.div v TWELVE_I OUT = none
    · rw [hwN] at hg
      simp at hg
    · obtain ⟨w, hw⟩ : ∃ w, DInterval.div v TWELVE_I OUT = some w := by
        cases h : DInterval.div v TWELVE_I OUT with
        | none => exact absurd h hwN
        | some w => exact ⟨w, rfl⟩
      rw [hw] at hg ⊢
      simp only [Option.getD_some] at hg ⊢
      try dsimp only at hg ⊢
      have hw' := (DInterval.div_sound hw hv' TWELVE_I_mem).1
      have e : volY (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3) (rowPt r 4) (rowPt r 5)
          = Real.sqrt (deltaX (rowPt r 0 * rowPt r 0) (rowPt r 1 * rowPt r 1)
              (rowPt r 2 * rowPt r 2) (rowPt r 3 * rowPt r 3) (rowPt r 4 * rowPt r 4)
              (rowPt r 5 * rowPt r 5)) / 12 := rfl
      rw [e]
      exact hw'

/-- The coefficient intervals `A = 2·mm1/π`, `B = 8·mm2/π`, with their guard. -/
def abI (OUT : ℤ) : (DInterval × DInterval) × Bool :=
  let aO := DInterval.div (DInterval.mul TWO_I MM1_I) PI_I OUT
  let bO := DInterval.div (DInterval.mul EIGHT_I MM2_I) PI_I OUT
  ((aO.getD ZERO_I, bO.getD ZERO_I), aO.isSome && bO.isSome)

theorem abI_fst_le {OUT : ℤ} (hbpi : PiBracket) (hm1 : Mm1Bracket)
    (hg : (abI OUT).2 = true) :
    ((abI OUT).1.1).hi.toReal ≥ 2 * mm1 / Real.pi := by
  have h2 : (TWO_I).mem (2 : ℝ) := by
    constructor <;> norm_num [TWO_I, DInterval.mem, Dyadic.toReal_def]
  have hm : (DInterval.mul TWO_I MM1_I).mem (2 * mm1) := DInterval.mem_mul h2 (MM1_I_mem hm1)
  unfold abI at hg ⊢
  dsimp only at hg ⊢
  by_cases hN : DInterval.div (DInterval.mul TWO_I MM1_I) PI_I OUT = none
  · rw [hN] at hg; simp at hg
  · obtain ⟨a, ha⟩ : ∃ a, DInterval.div (DInterval.mul TWO_I MM1_I) PI_I OUT = some a := by
      cases h : DInterval.div (DInterval.mul TWO_I MM1_I) PI_I OUT with
      | none => exact absurd h hN
      | some a => exact ⟨a, rfl⟩
    rw [ha] at hg ⊢
    simp only [Option.getD_some] at hg ⊢
    try dsimp only at hg ⊢
    exact (DInterval.div_sound ha hm (PI_I_mem hbpi)).2

theorem abI_snd_le {OUT : ℤ} (hbpi : PiBracket) (hm2 : Mm2Bracket)
    (hg : (abI OUT).2 = true) :
    ((abI OUT).1.2).lo.toReal ≤ 8 * mm2 / Real.pi := by
  have h8 : (EIGHT_I).mem (8 : ℝ) := by
    constructor <;> norm_num [EIGHT_I, DInterval.mem, Dyadic.toReal_def]
  have hm : (DInterval.mul EIGHT_I MM2_I).mem (8 * mm2) := DInterval.mem_mul h8 (MM2_I_mem hm2)
  unfold abI at hg ⊢
  dsimp only at hg ⊢
  by_cases hN : DInterval.div (DInterval.mul EIGHT_I MM2_I) PI_I OUT = none
  · rw [hN] at hg; simp at hg
  · obtain ⟨b, hb⟩ : ∃ b, DInterval.div (DInterval.mul EIGHT_I MM2_I) PI_I OUT = some b := by
      cases h : DInterval.div (DInterval.mul EIGHT_I MM2_I) PI_I OUT with
      | none => exact absurd h hN
      | some b => exact ⟨b, rfl⟩
    rw [hb] at hg ⊢
    simp only [Option.getD_some] at hg ⊢
    try dsimp only at hg ⊢
    exact (DInterval.div_sound hb hm (PI_I_mem hbpi)).1

end QITNPEATable
