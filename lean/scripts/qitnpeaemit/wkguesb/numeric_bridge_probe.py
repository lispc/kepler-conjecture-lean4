#!/usr/bin/env python3
"""Numeric probe: relation between the azure prep x-form F(x) and
-gamma4fgcy(y, lmfun) at y in the WKGUESB bank box (x = y^2).

Checks:
  1. Gram identity (definitional): sum of 4 sol_y = 2*sum dih_y - 4*pi
  2. -gamma4(y) == -volY - 8*mm1 + sum_i gchi(y_i)*dihY_i   (gcy==gchi on box)
  3. F(y^2) vs -gamma4(y): which side is larger, at interior points
     (per-slot: C-slots {1,4} vs gchi-slots {2,3,5,6})
"""
import math

PI = math.pi
SOL0 = 3 * math.acos(1/3) - PI
MM1 = SOL0 * math.sqrt(8) / (4*PI - 20*SOL0)
MM2 = (6*SOL0 - PI) * math.sqrt(2) / (6*(4*PI - 20*SOL0))
H0 = 1.26

def lmfun(t):
    return (H0 - t) / (H0 - 1) if t <= H0 else 0.0

def gchi(y):
    return 4*MM1/PI - 504*(MM2/PI)/13 + 200*y*(MM2/PI)/13

def gcy(y):
    return 4*MM1/PI - (8*MM2/PI)*lmfun(y/2)

def delta(x1, x2, x3, x4, x5, x6):
    return (x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6)
            + x3*x6*(x1+x2-x3+x4+x5-x6) - x2*x3*x4 - x1*x3*x5 - x1*x2*x6
            - x4*x5*x6)

def delta4(x1, x2, x3, x4, x5, x6):
    return (-x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6
            + x1*(-x1+x2+x3-x4+x5+x6))

def dih_x(x):
    """HOL dih_x: pi/2 + atn2(sqrt(4*x1*delta), -delta4) along edge 1."""
    x1, x2, x3, x4, x5, x6 = x
    d = delta(*x); d4 = delta4(*x)
    return PI/2 + math.atan2(math.sqrt(4*x1*d), -d4)

# dihedral slots (edge i), permutations from sphere.hl
def dih_slot(i, x):
    rots = {
        1: (0,1,2,3,4,5),
        2: (1,0,3,4,2,5),   # dih2_x = dih_x x2 x1 x3 x5 x4 x6
        3: (2,0,1,5,3,4),   # dih3_x = dih_x x3 x1 x2 x6 x4 x5
        4: None,            # below (rotate1 4)
        5: None,
        6: None,
    }
    if i == 4:
        # dih4_x x1..x6 = dih_x x4 x3 x5 x1 x6 x2  (guess from rotation family;
        # instead derive: edge 4 dihedral = dih_x with x4 first:
        # permutation (3,2,4,0,5,1)? We verify numerically vs dih_y(y4,...) form.
        pass
    if rots[i] is not None:
        return dih_x(tuple(x[k] for k in rots[i]))
    raise NotImplementedError

# For slots 4,5,6 use the y-space perm forms applied on x = y^2:
# vol4f perms: f(y4/2)*dihY(y4,y3,y5,y1,y6,y2) -> dih with args ordered
# (y4,y3,y5,y1,y6,y2); first arg y4 -> edge 4.
def dih_slot_y(i, y):
    perms = {
        1: (0,1,2,3,4,5),
        2: (1,2,0,4,5,3),   # dihY y2 y3 y1 y5 y6 y4
        3: (2,0,1,5,3,4),   # dihY y3 y1 y2 y6 y4 y5
        4: (3,2,4,0,5,1),   # dihY y4 y3 y5 y1 y6 y2
        5: (4,0,5,1,3,2),   # dihY y5 y1 y6 y2 y4 y3
        6: (5,0,4,2,3,1),   # dihY y6 y1 y5 y3 y4 y2
    }
    p = perms[i]
    xs = tuple(y[j]*y[j] for j in p)
    return dih_x(xs)

def sol_y_perm(y, p):
    """sol_y with vol4f's permutation applied: sol_y(a,b,c,d,e,f) =
    dih_y(a..f) + dih_y(b,c,a,e,f,d) + dih_y(c,a,b,f,d,e) - pi (in x-space)."""
    xs = tuple(y[j]*y[j] for j in p)
    a = dih_x(xs)
    b = dih_x(tuple(xs[k] for k in (1,2,0,4,5,3)))
    c = dih_x(tuple(xs[k] for k in (2,0,1,5,3,4)))
    return a + b + c - PI

VOL4F_PERMS = [
    (0,1,2,3,4,5),
    (0,4,5,3,1,2),
    (3,4,2,0,1,5),
    (3,1,5,0,4,2),
]

def gamma4fgcy(y):
    volY = math.sqrt(delta(*(v*v for v in y))) / 12
    solsum = sum(sol_y_perm(y, p) for p in VOL4F_PERMS)
    dihterm = 0.0
    for i in range(1, 7):
        dihterm += lmfun(y[i-1]/2) * dih_slot_y(i, y)
    vol4f = (2*MM1/PI)*solsum - (8*MM2/PI)*dihterm
    return volY - vol4f

def neg_gamma4_expanded(y):
    """-gamma4 via the Gram-expanded form."""
    volY = math.sqrt(delta(*(v*v for v in y))) / 12
    s = 0.0
    for i in range(1, 7):
        s += gchi(y[i-1]) * dih_slot_y(i, y)
    return -volY - 8*MM1 + s

def F_prep(y):
    """azure prep x-form at x = y^2 (unit6 = 1)."""
    x = tuple(v*v for v in y)
    volx = math.sqrt(delta(*x)) / 12
    C = 4*PI*(SOL0/PI)*math.sqrt(8)/(4*PI - 20*SOL0)/PI   # 4*mm1/pi
    T8 = 8*PI*(SOL0/PI)*math.sqrt(8)*(-(1/(4*PI - 20*SOL0)))  # -8*mm1
    d1 = dih_slot_y(1, y); d4 = dih_slot_y(4, y)
    s = C*(d1 + d4) + T8
    for i in (2, 3, 5, 6):
        s += gchi(y[i-1]) * dih_slot_y(i, y)
    return -volx + s

pts = [
    (2.70, 2.20, 2.10, 2.60, 2.05, 2.05),
    (2.80, 2.40, 2.30, 2.75, 2.10, 2.10),
    (2.66, 2.10, 2.02, 2.70, 2.40, 2.35),
    (2.75, 2.50, 2.45, 2.66, 2.03, 2.03),
    (2.83, 2.20, 2.15, 2.82, 2.48, 2.44),
]

print(f"mm1 = {MM1:.12f}  mm2 = {MM2:.12f}")
for y in pts:
    x = tuple(v*v for v in y)
    d = delta(*x)
    g = gamma4fgcy(y)
    ng = neg_gamma4_expanded(y)
    F = F_prep(y)
    # Gram identity check: sum solY vs 2*sum dih - 4pi
    solsum = sum(sol_y_perm(y, p) for p in VOL4F_PERMS)
    dihsum = sum(dih_slot_y(i, y) for i in range(1, 7))
    gram_err = solsum - (2*dihsum - 4*PI)
    print(f"y={y}")
    print(f"  delta={d:.6f}  gamma4={g:.12f}  -gamma4={-g:.12f}")
    print(f"  neg_gamma4_expanded={ng:.12f}  (diff to -gamma4: {ng+g:.2e})")
    print(f"  F_prep(x)={F:.12f}   F - (-gamma4) = {F+g:.3e}")
    print(f"  Gram err={gram_err:.2e}   gchi==gcy maxdiff="
          f"{max(abs(gchi(v)-gcy(v)) for v in y):.2e}")
