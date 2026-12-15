/-
  Kepler.Text.Local.PentHexDirect.CertCore56

  Zero-Mathlib FlatCore (`Flat56`) DAG Builders & Concrete Adapters for ALL FOUR
  5-gon & 6-gon `JEJTVGB` Contracts (`std5`, `pent_diag`, `pent_pro`, `std6`)!

  Imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCore` (ZERO Mathlib, ZERO `LocalAuto*`).
  Zero `sorry`, zero `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Exact rational constructor `n / d` (`d ≥ 1`, `QR` stores denominator minus 1). -/
def mkQ (n : Int) (d : Nat) : QR := ⟨n, d - 1⟩

/-! ## 1. Tag Guards -/

/-- Ear / 1B-quad dihedral tag guard: `t0 ∈ {0, 2}`, `t1 ∈ {0, 1}`, `t2 ∈ {0, 1}`. -/
def tagsOkEar56 (sig : Nat) : Bool :=
  (sig % 4 == 0 || sig % 4 == 2) && ((sig / 4) % 4 ≤ 1) && ((sig / 16) % 4 ≤ 1)

/-- 5-gon mid dihedral tag guard: `t0 ∈ {0, 1}`, `t1 = 0`, `t2 = 0`. -/
def tagsOkMid5 (sig : Nat) : Bool := sig ≤ 1

/-- Plain `arctan` tag guard (`t0 = t1 = t2 = 0`): ZERO shift-range preconditions! -/
def tagsOkZero (sig : Nat) : Bool := sig == 0

/-! ## 2. Generic Zero-Mathlib DAG Builders -/

/-- Zero-`atan`, zero-`sqrt` DAG for
`num1(0.5*rho(y0)+cDih, 0.5*rho(y1)-cDih, 0.5*rho(y2)-cDih, u, v, w)`. -/
def mkLagrangeNum1Nodes (cDih : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  let bu := xrrBlock 1 2 3 24                  -- 24..30, u = 30
  let bv := xrrBlock 0 2 4 31                  -- 31..37, v = 37
  let bw := xrrBlock 0 1 5 38                  -- 38..44, w = 44
  let br1 := rhoBlock 0 45                     -- 45..47, r1 = 47
  let br2 := rhoBlock 1 48                     -- 48..50, r2 = 50
  let br3 := rhoBlock 2 51                     -- 51..53, r3 = 53
  let be : List (NNode 6) := [
    mkc (mkQ 1 2),                             -- 54: 1/2
    mkc cDih,                                  -- 55: cDih
    mk2 4 47 54,                               -- 56: 0.5*rho1
    mk2 2 56 55,                               -- 57: e1 = 0.5*rho1 + cDih
    mk2 4 50 54,                               -- 58: 0.5*rho2
    mk2 3 58 55,                               -- 59: e2 = 0.5*rho2 - cDih
    mk2 4 53 54,                               -- 60: 0.5*rho3
    mk2 3 60 55                                -- 61: e3 = 0.5*rho3 - cDih
  ]
  let body : List (NNode 6) := [
    mkc (mkQ 8 1),                             -- 62: 8
    mkc (mkQ 16 1),                            -- 63: 16
    mk2 3 63 30,                               -- 64: 16 - u
    mk2 3 62 37,                               -- 65: 8 - v
    mk2 3 62 44,                               -- 66: 8 - w
    mk2 4 64 57,                               -- 67: (16 - u)*e1
    mk2 4 65 59,                               -- 68: (8 - v)*e2
    mk2 4 66 61,                               -- 69: (8 - w)*e3
    mk2 3 67 68,                               -- 70
    mk2 3 70 69,                               -- 71
    mk2 4 30 71,                               -- 72: u * (...)
    mk2 3 37 44,                               -- 73: v - w
    mk2 3 59 61,                               -- 74: e2 - e3
    mk2 4 73 74,                               -- 75: (v - w)*(e2 - e3)
    mk2 4 75 62,                               -- 76: 8*(v - w)*(e2 - e3)
    mk2 3 72 76,                               -- 77: inner
    mk2 4 77 16                                -- 78: num1
  ]
  p0 ++ bu ++ bv ++ bw ++ br1 ++ br2 ++ br3 ++ be ++ body

/-- Euler-factored DAG for `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
def mkLagrangeTaumNodes (cDih r1 c0 : QR) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50
  let bSol : List (NNode 6) := [
    mk2 4 1 2,                                 -- 51: y1*y2
    mk2 4 0 51,                                -- 52: y0*y1*y2
    mk2 4 52 14,                               -- 53: 2*y0*y1*y2
    mk2 4 0 25,                                -- 54: y0*a1
    mk2 4 1 29,                                -- 55: y1*a2
    mk2 2 54 55,                               -- 56: y0*a1 + y1*a2
    mk2 4 2 33,                                -- 57: y2*a3
    mk2 2 56 57,                               -- 58: y0*a1 + y1*a2 + y2*a3
    mk2 2 53 58,                               -- 59: 2*eulerA
    mk2 5 59 0,                                -- 60: inv(2*eulerA)
    mk2 4 45 60,                               -- 61: sqrtD * inv(2*eulerA)
    mk2 11 61 0,                               -- 62: atan(...)
    mk2 4 62 14                                -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  let bTail : List (NNode 6) := [
    mkc (mkQ 1 2),                             -- b+0: 1/2
    mkc cDih,                                  -- b+1: cDih
    mk2 3 b (b+1),                             -- b+2: 1/2 - cDih
    mk2 4 (b+1) 14,                            -- b+3: 2*cDih
    mk2 3 0 14,                                -- b+4: y0 - 2
    mk2 4 (b+4) 22,                            -- b+5: (y0 - 2)*rhoSlope
    mk2 4 (b+5) b,                             -- b+6: 0.5*(y0 - 2)*rhoSlope
    mk2 2 (b+6) (b+3),                         -- b+7: 0.5*w0 + 2*cDih
    mk2 3 1 14,                                -- b+8: y1 - 2
    mk2 4 (b+8) 22,                            -- b+9: w1
    mk2 4 (b+9) b,                             -- b+10: 0.5*w1
    mk2 3 2 14,                                -- b+11: y2 - 2
    mk2 4 (b+11) 22,                           -- b+12: w2
    mk2 4 (b+12) b,                            -- b+13: 0.5*w2
    mk2 4 63 (b+2),                            -- b+14: sol * (0.5 - cDih)
    mk2 4 idx0 (b+7),                          -- b+15: dih0 * (0.5*w0 + 2*cDih)
    mk2 4 idx1 (b+10),                         -- b+16: dih1 * 0.5*w1
    mk2 4 idx2 (b+13),                         -- b+17: dih2 * 0.5*w2
    mk2 2 (b+15) (b+16),                       -- b+18
    mk2 2 (b+18) (b+17),                       -- b+19
    mk2 2 (b+14) (b+19),                       -- b+20: main
    mk2 4 20 b,                                -- b+21: sol0 * 0.5
    mk2 4 19 (b+1),                            -- b+22: pi * cDih
    mk2 3 (b+20) (b+21),                       -- b+23
    mk2 3 (b+23) (b+22),                       -- b+24
    mkc c0,                                    -- b+25: c0
    mk2 2 (b+24) (b+25),                       -- b+26
    mk2 4 0 14,                                -- b+27: y0 * 2
    mk2 2 1 2,                                 -- b+28: y1 + y2
    mk2 3 (b+27) (b+28),                       -- b+29: 2*y0 - (y1 + y2)
    mkc r1,                                    -- b+30: r1
    mk2 4 (b+29) (b+30),                       -- b+31: r1*(2*y0 - y1 - y2)
    mk2 2 (b+26) (b+31)                        -- b+32: final result
  ]
  p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail

/-- Pure linear DAG (25 fixed nodes, zero `sqrt`, zero `atan`):
`c0 + cy0*y0 + cy1*y1 + cy2*y2 + cy3*y3 + cy4*y4 + cy5*y5`. -/
def mkLinearNodes56 (c0 c1 c2 c3 c4 c5 c6 : QR) : List (NNode 6) := [
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0, -- 0..5: y0..y5
  mkc c0,                                                           -- 6: c0
  mkc c1, mk2 4 7 0, mk2 2 6 8,                                     -- 7..9: + c1*y0
  mkc c2, mk2 4 10 1, mk2 2 9 11,                                   -- 10..12: + c2*y1
  mkc c3, mk2 4 13 2, mk2 2 12 14,                                  -- 13..15: + c3*y2
  mkc c4, mk2 4 16 3, mk2 2 15 17,                                  -- 16..18: + c4*y3
  mkc c5, mk2 4 19 4, mk2 2 18 20,                                  -- 19..21: + c5*y4
  mkc c6, mk2 4 22 5, mk2 2 21 23                                   -- 22..24: + c6*y5
]

/-- Pure-polynomial dihedral-ratio DAG (zero `sqrt`, zero `atan`):
`deltaX4(x0..x5)^2 - 4 * rSq * x0 * deltaX(x0..x5)`. -/
def mkDihRatioPolyNodes (rSq : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23: 6..11 = x0..x5
  let body : List (NNode 6) := [
    mk2 2 7 8, mk2 3 24 6, mk2 3 25 9, mk2 2 10 11, mk2 2 26 27,     -- 24..28: s1 = -x0+x1+x2-x3+x4+x5
    mk2 3 6 7, mk2 2 29 8, mk2 2 30 9, mk2 3 31 10, mk2 2 32 11,     -- 29..33: s2 = x0-x1+x2+x3-x4+x5
    mk2 2 6 7, mk2 3 34 8, mk2 2 35 9, mk2 2 36 10, mk2 3 37 11,     -- 34..38: s3 = x0+x1-x2+x3+x4-x5
    mk2 4 6 9, mk2 4 39 28,                                          -- 39..40: x0*x3*s1
    mk2 4 7 10, mk2 4 41 33,                                         -- 41..42: x1*x4*s2
    mk2 4 8 11, mk2 4 43 38,                                         -- 43..44: x2*x5*s3
    mk2 2 40 42, mk2 2 45 44,                                        -- 45..46: pos
    mk2 4 7 8, mk2 4 47 9,                                           -- 47..48: x1*x2*x3
    mk2 4 6 8, mk2 4 49 10,                                          -- 49..50: x0*x2*x4
    mk2 4 6 7, mk2 4 51 11,                                          -- 51..52: x0*x1*x5
    mk2 4 10 11, mk2 4 9 53,                                         -- 53..54: x3*x4*x5
    mk2 2 48 50, mk2 2 52 54, mk2 2 55 56,                           -- 55..57: neg
    mk2 3 46 57,                                                     -- 58: deltaX
    mk2 4 6 28, mk2 3 59 39, mk2 3 60 47, mk2 2 61 41, mk2 2 62 43, mk2 3 63 53, -- 59..64: deltaX4
    mk2 4 64 64,                                                     -- 65: deltaX4^2
    mkc rSq, mk2 4 66 16, mk2 4 67 6, mk2 4 68 58,                   -- 66..69: 4*rSq*x0*deltaX
    mk2 3 65 69                                                      -- 70: deltaX4^2 - 4*rSq*x0*deltaX
  ]
  p0 ++ body

/-- Shared 3D linear-curve `deltaX` prefix (nodes `0..65`):
- `d3 = d3_0 + s3_0*y0 + s3_1*(y1+y2)`, `X3 = d3^2` (nodes 31, 32)
- `d4 = d4_0 + s4*(y0+y2)`,             `X4 = d4^2` (nodes 37, 38)
- `d5 = d5_0 + s5*(y0+y1)`,             `X5 = d5^2` (nodes 43, 44)
- Euler-Gram `deltaX(x0, x1, x2, X3, X4, X5)` at node `65`. -/
def lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  let bSides : List (NNode 6) := [
    mkc d3_0, mkc s3_0, mk2 4 25 0, mk2 2 24 26,                     -- 24..27: d3_0 + s3_0*y0
    mkc s3_1, mk2 2 1 2, mk2 4 28 29, mk2 2 27 30, mk2 4 31 31,      -- 28..32: d3 = 31, X3 = 32
    mkc d4_0, mkc s4, mk2 2 0 2, mk2 4 34 35, mk2 2 33 36, mk2 4 37 37, -- 33..38: d4 = 37, X4 = 38
    mkc d5_0, mkc s5, mk2 2 0 1, mk2 4 40 41, mk2 2 39 42, mk2 4 43 43  -- 39..44: d5 = 43, X5 = 44
  ]
  let bDelta : List (NNode 6) := [
    mk2 2 7 8, mk2 3 45 32, mk2 4 46 46, mk2 4 6 47,                 -- 45..48: a1=46, x0*a1^2=48
    mk2 2 6 8, mk2 3 49 38, mk2 4 50 50, mk2 4 7 51,                 -- 49..52: a2=50, x1*a2^2=52
    mk2 2 6 7, mk2 3 53 44, mk2 4 54 54, mk2 4 8 55,                 -- 53..56: a3=54, x2*a3^2=56
    mk2 4 6 16, mk2 4 7 8, mk2 4 57 58,                              -- 57..59: 4*x0*x1*x2
    mk2 4 46 50, mk2 4 60 54, mk2 2 59 61,                           -- 60..62: 4*x0*x1*x2 + a1*a2*a3
    mk2 2 48 52, mk2 2 63 56,                                        -- 63..64: sum x_i*a_i^2
    mk2 3 62 64                                                      -- 65: deltaX
  ]
  p0 ++ bSides ++ bDelta

/-- Pure-polynomial 3D linear-curve `deltaY` DAG (68 fixed nodes, zero `sqrt`, zero `atan`):
if `neg = false` computes `deltaY(...) - cThr`, else `cThr - deltaY(...)`. -/
def mkLin3DDeltaNodes (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : QR) (neg : Bool) : List (NNode 6) :=
  lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 ++ [
    mkc cThr,                                                        -- 66: cThr
    if neg then mk2 3 66 65 else mk2 3 65 66                         -- 67: ±(deltaX - cThr)
  ]

/-- Dihedral block for `mkLin3DDirectTaumNodes`:
uses `x` indices `(6, 7, 8, 32, 38, 44)`, `S = 70`, `2*sqrtD = 71`. -/
def lin3DDihBlock (k : Nat) (tag : Nat) (base : Nat) : List (NNode 6) :=
  let (yIdx, x1, x2, x3, x4, x5, x6) :=
    match k with
    | 0 => (0, 6, 7, 8, 32, 38, 44)
    | 1 => (1, 7, 8, 6, 38, 44, 32)
    | _ => (2, 8, 6, 7, 44, 32, 38)
  let core : List (NNode 6) := [
    mk2 3 x5 x3,                       -- base+0: x5 - x3
    mk2 3 x2 x6,                       -- base+1: x2 - x6
    mk2 4 base (base+1),               -- base+2: (x5 - x3)*(x2 - x6)
    mk2 4 x1 14,                       -- base+3: 2*x1
    mk2 3 70 (base+3),                 -- base+4: S - 2*x1
    mk2 4 x4 15,                       -- base+5: 3*x4
    mk2 3 (base+4) (base+5),           -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),                 -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),           -- base+8: deltaX4_k
    mk2 3 12 (base+8),                 -- base+9: -deltaX4_k
    mk2 4 yIdx 71,                     -- base+10: y_k * (2*sqrtD)
    mk2 5 (base+10) 0,                 -- base+11: inv(2*y_k*sqrtD)
    mk2 4 (base+9) (base+11)           -- base+12: t = -deltaX4_k / (2*y_k*sqrtD)
  ]
  let tail : List (NNode 6) :=
    if tag == 0 then [
      mk2 11 (base+12) 0,              -- base+13: atan(t)
      mk2 2 17 (base+13)               -- base+14: pi/2 + atan(t)
    ] else if tag == 1 then [
      mk2 2 (base+12) 13,              -- base+13: t + 1
      mk2 3 13 (base+12),              -- base+14: 1 - t
      mk2 5 (base+14) 0,               -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15),       -- base+16: (t + 1)/(1 - t)
      mk2 11 (base+16) 0,              -- base+17: atan(...)
      mk2 2 18 (base+17)               -- base+18: pi/4 + atan(...)
    ] else [
      mk2 3 (base+12) 13,              -- base+13: t - 1
      mk2 2 (base+12) 13,              -- base+14: t + 1
      mk2 5 (base+14) 0,               -- base+15: inv(t + 1)
      mk2 4 (base+13) (base+15),       -- base+16: (t - 1)/(t + 1)
      mk2 11 (base+16) 0,              -- base+17: atan(...)
      mk2 4 15 18,                     -- base+18: 3*(pi/4)
      mk2 2 (base+18) (base+17)        -- base+19: 3*pi/4 + atan(...)
    ]
  core ++ tail

/-- Unified pole-free 3D direct-`taum` DAG (covers ALL `5T1_Ear1`, `5T1_Ear2`, `6T1_Ear`, `6T1_Mid`):
`taum(y0, y1, y2, d3, d4, d5) + c0 + cy0*y0 + cy1*y1 + cy2*y2 + c3*d3`. -/
def mkLin3DDirectTaumNodes
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : QR)
    (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let pre := lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5  -- 0..65 (d3=31, X3=32, X4=38, X5=44, deltaX=65)
  let bS : List (NNode 6) := [
    mks 65 s0 s1 s2 s3,                -- 66: sqrtD
    mk2 2 45 6,                        -- 67: x0 + x1 + x2
    mk2 2 32 38,                       -- 68: X3 + X4
    mk2 2 68 44,                       -- 69: X3 + X4 + X5
    mk2 2 67 69,                       -- 70: S
    mk2 4 66 14                        -- 71: 2*sqrtD
  ]
  let b0 := 72
  let d0 := lin3DDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lin3DDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lin3DDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let br := b2 + d2.length
  let r0 := rhoBlock 0 br;      let ir0 := br + 2
  let r1 := rhoBlock 1 (br+3);  let ir1 := br + 5
  let r2 := rhoBlock 2 (br+6);  let ir2 := br + 8
  let bt := br + 9
  let bTail : List (NNode 6) := [
    mk2 4 ir0 idx0,                    -- bt+0: rho0 * dih0
    mk2 4 ir1 idx1,                    -- bt+1: rho1 * dih1
    mk2 4 ir2 idx2,                    -- bt+2: rho2 * dih2
    mk2 2 bt (bt+1),                   -- bt+3
    mk2 2 (bt+3) (bt+2),               -- bt+4: sum rho*dih
    mk2 2 19 20,                       -- bt+5: pi + sol0
    mk2 3 (bt+4) (bt+5),               -- bt+6: taum
    mkc c0,                            -- bt+7: c0
    mk2 2 (bt+6) (bt+7),               -- bt+8: taum + c0
    mkc cy0, mk2 4 (bt+9) 0, mk2 2 (bt+8) (bt+10),   -- bt+9..11: + cy0*y0
    mkc cy1, mk2 4 (bt+12) 1, mk2 2 (bt+11) (bt+13), -- bt+12..14: + cy1*y1
    mkc cy2, mk2 4 (bt+15) 2, mk2 2 (bt+14) (bt+16), -- bt+15..17: + cy2*y2
    mkc c3, mk2 4 (bt+18) 31, mk2 2 (bt+17) (bt+19)  -- bt+18..20: + c3*d3
  ]
  pre ++ bS ++ d0 ++ d1 ++ d2 ++ r0 ++ r1 ++ r2 ++ bTail

/-! ## 3. Concrete Adapters for All 4 Contracts (`std5`, `pent_diag`, `pent_pro`, `std6`) -/

-- Shared derivatives & polynomial certs
def mkPhDy5 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 1 false (mkQ 0 1)

def mkPhDy4 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 0 false (mkQ 0 1)

def mkPhLagNum1 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLagrangeNum1Nodes (mkQ 11 80)

def mkPh5T1AzRatio (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkDihRatioPolyNodes (mkQ 1369 40000)

def mkPh5T1MidDihRatio (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkDihRatioPolyNodes (mkQ 62001 250000)

/-- Generic linear-guard adapter. -/
def mkPhLinear (c0 c1 c2 c3 c4 c5 c6 : QR) (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6

/-- Generic `mkLin3DDeltaNodes` adapter. -/
def mkPhLin3DDelta (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : QR) (neg : Bool)
    (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg

/-- Generic `mkLin3DDirectTaumNodes` adapter with `tagsOkEar56`. -/
def mkPhEarLin3Taum (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : QR)
    (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1)
          c0 cy0 cy1 cy2 c3 tags s0 s1 s2 s3
    | _ => []
  else []

-- 1A adapters
def mkPhEulerEar (c0 : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        mkEulerTaumNodes (mkQ 0 1) c0
          (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)) tags s0 s1 s2 s3
    | _ => []
  else []

def mkPhEulerMid5 (c0 : QR) (cy : Fin 6 → QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkMid5 tags then
    match sqrts with
    | [s0, s1, s2, s3] => mkEulerTaumNodes (mkQ 0 1) c0 cy tags s0 s1 s2 s3
    | _ => []
  else []

def mkPh1AEar     := mkPhEulerEar (mkQ (-103) 1000)
def mkPh1AEarDiag := mkPhEulerEar (mkQ (-1135) 10000)
def mkPh1AMid     := mkPhEulerMid5 (mkQ (-2759) 10000) (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))
def mkPh1AMidDiag := mkPhEulerMid5 (mkQ (-43) 100)     (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))
def mkPh1AMidPro  := mkPhEulerMid5 (mkQ (-44) 100)     (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))

-- 1B Lagrange adapters (`cDih = 11/80, r1 = -2/25`)
def mkPhLag (c0 : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] => mkLagrangeTaumNodes (mkQ 11 80) (mkQ (-2) 25) c0 tags s0 s1 s2 s3
    | _ => []
  else []

def mkPh1BQStd     := mkPhLag (mkQ (-105) 1000)
def mkPh1BQCut     := mkPhLag (mkQ (-1285) 10000)
def mkPh1BQCutDiag := mkPhLag (mkQ (-1465) 10000)
def mkPh1BQProCut  := mkPhLag (mkQ (-152) 1000)

-- 6T1_Mid 5-bucket specification: `(ear_lb, d0 - 4*sl, sl)` for buckets 0..4
def bk6Spec (b : Nat) : QR × QR × QR :=
  match b with
  | 0 => (mkQ 40 1000,   mkQ 301 100, mkQ 0 1)    -- 3.01
  | 1 => (mkQ (-175) 1000, mkQ 142 100, mkQ 42 100) -- 3.10 + 0.42*(s) = 1.42 + 0.42*(a+b)
  | 2 => (mkQ (-345) 1000, mkQ 154 100, mkQ 42 100) -- 3.22 + 0.42*(s) = 1.54 + 0.42*(a+b)
  | 3 => (mkQ (-472) 1000, mkQ 165 100, mkQ 42 100) -- 3.33 + 0.42*(s) = 1.65 + 0.42*(a+b)
  | _ => (mkQ (-552) 1000, mkQ 173 100, mkQ 42 100) -- 3.41 + 0.42*(s) = 1.73 + 0.42*(a+b)

/-- Unified 6T1_Mid adapter for bucket triple `(b0, b1, b2)` with `tagsOkZero` (`tags = 0`). -/
def mkPh6T1Mid (b0 b1 b2 : Nat) (cGoal : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkZero tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        let (_, d3_0, s3_1) := bk6Spec b0
        let (_, d4_0, s4)   := bk6Spec b1
        let (_, d5_0, s5)   := bk6Spec b2
        mkLin3DDirectTaumNodes d3_0 (mkQ 0 1) s3_1 d4_0 s4 d5_0 s5
          cGoal (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) 0 s0 s1 s2 s3
    | _ => []
  else []

end Kepler.Text.Local.PentHexDirect
