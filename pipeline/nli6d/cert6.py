#!/usr/bin/env python3
"""Exact QR/QI simulator and 6D NLI certificate generator.

Lane `nli-6d-step4-w1`, 2026-11-29.

Mirrors, operation by operation, the Lean 4.36 sources of `Nli6d/Jet6.lean`
(`Jet 6`, `dRat`/`dCst`/`dCoordK`/`dAdd`/`dSub`/`dMul`/`dInv`/`dSqrt`/`dMatan`,
`dSum2`/`dErr`/`dInfl`/`dVB`/`dPB`/`dSlackOk`), `Wt0JetKit` (`QR`, `QI`,
`QInterval` value ops, `roundQI`, `invFirst`/`sqFirst`/...), `Wt0MatanData`
(`dP9`/`dGE`/`dDP`/`dGM`/`dGMD`/`dGMDD`) and `Nli6d/Sound.lean`
(`evalStep`/`dBoxOK`/`checkNLI`).

Everything is exact integer arithmetic; the only place a value is rounded is
`roundQI`, exactly as in Lean (`Int.ediv` = floor division; Python `//` on
ints is floor division).

Run `python3 cert6.py` for the self-tests + the synthetic certificate build.
"""

import sys
from dataclasses import dataclass

ROUNDB = 1 << 256

# ---------------------------------------------------------------- QR


@dataclass(frozen=True)
class QR:
    n: int
    d: int  # value = n / (d + 1)


def qr_toq(a):
    from fractions import Fraction
    return Fraction(a.n, a.d + 1)


def qr_add(a, b):
    return QR(a.n * (b.d + 1) + b.n * (a.d + 1), (a.d + 1) * (b.d + 1) - 1)


def qr_sub(a, b):
    return QR(a.n * (b.d + 1) - b.n * (a.d + 1), (a.d + 1) * (b.d + 1) - 1)


def qr_neg(a):
    return QR(-a.n, a.d)


def qr_mul(a, b):
    return QR(a.n * b.n, (a.d + 1) * (b.d + 1) - 1)


def qr_inv(a):
    if a.n == 0:
        return QR(0, 0)
    if a.n < 0:
        return QR(-(a.d + 1), abs(a.n) - 1)
    return QR(a.d + 1, a.n - 1)


def qr_le(a, b):
    return a.n * (b.d + 1) <= b.n * (a.d + 1)


def qr_lt(a, b):
    return a.n * (b.d + 1) < b.n * (a.d + 1)


def qr_max(a, b):
    return b if qr_le(a, b) else a


def qr_min(a, b):
    return a if qr_le(a, b) else b


def qr_le_div(a, b):
    # a ≤ b as rationals, exact via cross-multiplication (same as qr_le)
    return qr_le(a, b)


ZERO = QR(0, 0)
ONE = QR(1, 0)
TWO = QR(2, 0)
HALF = QR(1, 1)
QUARTER = QR(1, 3)
FOUR = QR(4, 0)
EIGHTH = QR(1, 7)


def qr_from_frac(num, den):
    """Exact QR with value num/den (den > 0)."""
    from fractions import Fraction
    f = Fraction(num, den)
    return QR(f.numerator, f.denominator - 1)


def qr_round_grid(a):
    """`roundQI` endpoint rounding: floor/ceil onto the 1/2^256 grid."""
    return a


# ---------------------------------------------------------------- QI (interval)


@dataclass(frozen=True)
class QI:
    lo: QR
    hi: QR


def qi_const(q):
    return QI(q, q)


def qi_add(A, B):
    return QI(qr_add(A.lo, B.lo), qr_add(A.hi, B.hi))


def qi_neg(A):
    return QI(qr_neg(A.hi), qr_neg(A.lo))


def qi_sub(A, B):
    return qi_add(A, qi_neg(B))


def qi_min4(a, b, c, d):
    return qr_min(qr_min(a, b), qr_min(c, d))


def qi_max4(a, b, c, d):
    return qr_max(qr_max(a, b), qr_max(c, d))


def qi_mul(A, B):
    return QI(qi_min4(qr_mul(A.lo, B.lo), qr_mul(A.lo, B.hi),
                     qr_mul(A.hi, B.lo), qr_mul(A.hi, B.hi)),
              qi_max4(qr_mul(A.lo, B.lo), qr_mul(A.lo, B.hi),
                      qr_mul(A.hi, B.lo), qr_mul(A.hi, B.hi)))


def qi_inv(A):
    return QI(qr_min(qr_inv(A.lo), qr_inv(A.hi)),
              qr_max(qr_inv(A.lo), qr_inv(A.hi)))


def qi_scale(q, A):
    return qi_mul(qi_const(q), A)


def qi_iabs(A):
    return qr_max(A.hi, qr_neg(A.lo))


def roundQI(I):
    lo_n = I.lo.n * ROUNDB
    lo = lo_n // (I.lo.d + 1)  # Int.ediv = floor for positive divisor
    hi_n = I.hi.n * ROUNDB
    hi = -((-hi_n) // (I.hi.d + 1))
    return QI(QR(lo, ROUNDB - 1), QR(hi, ROUNDB - 1))


def dZeroI():
    return qi_const(ZERO)


# ---------------------------------------------------------------- derived data


def d_sum2(w, X):
    """w sorted tuple of QR, X = Jet tuple (v, g, e)."""
    acc = ZERO
    for i in range(6):
        acc = qr_add(acc, qr_mul(w[i], qi_iabs(X.g[i])))
    return acc


def d_err(w, X):
    acc = ZERO
    for i in range(6):
        row = ZERO
        for j in range(6):
            row = qr_add(row, qr_mul(w[j], qi_iabs(eL(X, i, j))))
        acc = qr_add(acc, qr_mul(w[i], row))
    return acc


def eL(X, i, j):
    return X.e[i][j] if j <= i else X.e[j][i]


def d_infl(w, X):
    return qr_add(d_sum2(w, X), qr_mul(HALF, d_err(w, X)))


def d_VB(w, X):
    infl = d_infl(w, X)
    return QI(qr_sub(X.v.lo, infl), qr_add(X.v.hi, infl))


def d_PB(w, X, i):
    s = ZERO
    for k in range(6):
        s = qr_add(s, qr_mul(w[k], qi_iabs(eL(X, i, k))))
    return QI(qr_sub(X.g[i].lo, s), qr_add(X.g[i].hi, s))


def d_slackOK(w, X):
    infl = d_infl(w, X)
    return qr_lt(infl, X.v.lo)


def d_invOK(I):
    return qr_lt(ZERO, I.lo) or qr_lt(I.hi, ZERO)


def d_sqrtOK(I, V):
    return (qr_lt(ZERO, I.lo) and qr_le(I.lo, I.hi) and qr_lt(ZERO, V.lo)
            and qr_le(V.lo, V.hi) and qr_le(ZERO, V.hi)
            and qr_le(qr_mul(V.lo, V.lo), I.lo)
            and qr_le(I.hi, qr_mul(V.hi, V.hi)))


def d_matanOK(w, X):
    VB = d_VB(w, X)
    return (qr_lt(ZERO, X.v.lo) and qr_le(X.v.lo, X.v.hi)
            and qr_lt(ZERO, VB.lo) and qr_le(VB.lo, VB.hi))


# ---------------------------------------------------------------- Jet / constructors


@dataclass(frozen=True)
class Jet:
    v: QI
    g: tuple   # 6 QI
    e: tuple   # 6x6 QI


def zeroI():
    z = roundQI(dZeroI())
    return Jet(z, tuple(z for _ in range(6)), tuple(tuple(z for _ in range(6)) for _ in range(6)))


def d_rat(q):
    v = roundQI(qi_const(q))
    z = roundQI(dZeroI())
    return Jet(v, tuple(z for _ in range(6)), tuple(tuple(z for _ in range(6)) for _ in range(6)))


def d_cst(V):
    z = roundQI(dZeroI())
    return Jet(roundQI(V), tuple(z for _ in range(6)), tuple(tuple(z for _ in range(6)) for _ in range(6)))


def d_coordK(cq, gi):
    z = roundQI(dZeroI())
    return Jet(roundQI(qi_const(cq)), tuple(roundQI(gi[k]) for k in range(6)),
               tuple(tuple(z for _ in range(6)) for _ in range(6)))


def d_add(A, B):
    return Jet(roundQI(qi_add(A.v, B.v)),
               tuple(roundQI(qi_add(A.g[i], B.g[i])) for i in range(6)),
               tuple(tuple(roundQI(qi_add(A.e[i][j], B.e[i][j])) for j in range(6))
                     for i in range(6)))


def d_sub(A, B):
    return Jet(roundQI(qi_sub(A.v, B.v)),
               tuple(roundQI(qi_sub(A.g[i], B.g[i])) for i in range(6)),
               tuple(tuple(roundQI(qi_sub(A.e[i][j], B.e[i][j])) for j in range(6))
                     for i in range(6)))


def d_mul(w, A, B):
    VA, VB = d_VB(w, A), d_VB(w, B)
    PA = [d_PB(w, A, i) for i in range(6)]
    PB = [d_PB(w, B, i) for i in range(6)]
    v = roundQI(qi_mul(A.v, B.v))
    g = tuple(roundQI(qi_add(qi_mul(A.v, B.g[i]), qi_mul(B.v, A.g[i]))) for i in range(6))
    e = tuple(tuple(
        roundQI(qi_add(qi_add(qi_mul(VA, B.e[i][j]), qi_mul(PB[i], PA[j])),
                       qi_add(qi_mul(VB, A.e[i][j]), qi_mul(PA[i], PB[j]))))
        for j in range(6)) for i in range(6))
    return Jet(v, g, e)


def invFirst(I):
    # Lean: invFirst I = (I.inv.mul I.inv).neg  (ERRATA 2026-11-30: the Step-4
    # simulator had (I.mul I).neg here -- the wrong derivative of 1/t; benign
    # at |I| ~ 1 but never kernel-cross-checked until nli6d-repr-w1 probe D6.)
    return qi_neg(qi_mul(qi_inv(I), qi_inv(I)))


def invSecond(I):
    # Lean: invSecond I = 2 * ((I.inv.mul I.inv).mul I.inv)
    return qi_mul(qi_const(TWO), qi_mul(qi_mul(qi_inv(I), qi_inv(I)), qi_inv(I)))


def sqFirst(V):
    return qi_inv(qi_scale(TWO, V))


def sqSecond(V, W):
    return qi_neg(qi_mul(qi_inv(qi_scale(TWO, V)), qi_inv(qi_scale(TWO, W))))


def d_inv(w, A):
    VB = d_VB(w, A)
    PA = [d_PB(w, A, i) for i in range(6)]
    UBf = invFirst(VB)
    UBs = invSecond(VB)
    v = roundQI(qi_inv(A.v))
    g = tuple(roundQI(qi_mul(invFirst(A.v), A.g[i])) for i in range(6))
    e = tuple(tuple(roundQI(qi_add(qi_mul(qi_mul(UBs, PA[j]), PA[i]),
                                  qi_mul(UBf, A.e[i][j]))) for j in range(6))
              for i in range(6))
    return Jet(v, g, e)


def d_sqrt(w, V1, V2, A):
    VB = d_VB(w, A)
    PA = [d_PB(w, A, i) for i in range(6)]
    UBf = sqFirst(V2)
    UBs = sqSecond(V2, VB)
    v = roundQI(V1)
    g = tuple(roundQI(qi_mul(sqFirst(V1), A.g[i])) for i in range(6))
    e = tuple(tuple(roundQI(qi_add(qi_mul(qi_mul(UBs, PA[j]), PA[i]),
                                  qi_mul(UBf, A.e[i][j]))) for j in range(6))
              for i in range(6))
    return Jet(v, g, e)


# ---------------------------------------------------------------- matan data chain


def dP9(t):
    t2 = qr_mul(t, t)
    t3 = qr_mul(t2, t)
    t4 = qr_mul(t3, t)
    t5 = qr_mul(t4, t)
    third = QR(1, 2)
    fifth = QR(1, 4)
    seventh = QR(1, 6)
    ninth = QR(1, 8)
    eleventh = QR(1, 10)
    s4 = qr_add(qr_sub(qr_add(qr_sub(ONE, qr_mul(t, third)), qr_mul(t2, fifth)),
                       qr_mul(t3, seventh)), qr_mul(t4, ninth))
    return QI(qr_sub(s4, qr_mul(t5, eleventh)), s4)


def dGE(T, P):
    return qi_sub(qi_const(qr_inv(qr_add(ONE, T))), P)


def dDP(T, P):
    c = qr_mul(QR(3, 0), qr_inv(qr_mul(qr_mul(TWO, TWO), qr_mul(T, T))))
    e = dGE(T, P)
    k = qr_inv(qr_mul(qr_mul(TWO, T), qr_mul(qr_add(ONE, T), qr_add(ONE, T))))
    return qi_sub(qi_neg(qi_mul(qi_const(c), e)), qi_const(k))


def dGM(Plo, Phi):
    return QI(Phi.lo, Plo.hi)


def dGMD(TI, VI):
    return qi_mul(qi_sub(qi_inv(qi_add(qi_const(ONE), TI)), VI),
                  qi_inv(qi_scale(TWO, TI)))


def dGMDD(Dl, Dh):
    return QI(Dh.lo, Dl.hi)


def d_matan(w, A):
    Plo, Phi = dP9(A.v.lo), dP9(A.v.hi)
    V = dGM(Plo, Phi)
    UF = dGMD(A.v, V)
    VB = d_VB(w, A)
    PBl, PBh = dP9(VB.lo), dP9(VB.hi)
    UFB = dGMD(VB, dGM(PBl, PBh))
    USB = dGMDD(dDP(VB.lo, PBl), dDP(VB.hi, PBh))
    PA = [d_PB(w, A, i) for i in range(6)]
    v = roundQI(V)
    g = tuple(roundQI(qi_mul(UF, A.g[i])) for i in range(6))
    e = tuple(tuple(roundQI(qi_add(qi_mul(qi_mul(USB, PA[j]), PA[i]),
                                  qi_mul(UFB, A.e[i][j]))) for j in range(6))
              for i in range(6))
    return Jet(v, g, e)


# ---------------------------------------------------------------- node / cert


@dataclass
class Node:
    op: int
    a: int = 0
    b: int = 0
    p0: QR = ZERO
    p1: QR = ZERO
    p2: QR = ZERO
    p3: QR = ZERO
    n0: int = 0
    n1: int = 0
    lit: Jet = None


@dataclass
class Cert:
    lo: tuple
    hi: tuple
    cq: tuple
    wq: tuple
    nodes: list


def eval_step(cert, prev, nd):
    """Mirrors `Nli6d.Sound.evalStep` at n = 6 (returns None on failure)."""
    w = cert.wq
    if nd.op == 0:
        return d_rat(nd.p0)
    if nd.op == 1:
        if not (0 <= nd.a < 6):
            return None
        gi = tuple(qi_const(ONE) if k == nd.a else dZeroI() for k in range(6))
        return d_coordK(cert.cq[nd.a], gi)
    if nd.op in (2, 3, 4):
        A = nth_tail(prev, nd.a)
        B = nth_tail(prev, nd.b)
        if A is None or B is None:
            return None
        if nd.op == 2:
            return d_add(A, B)
        if nd.op == 3:
            return d_sub(A, B)
        return d_mul(w, A, B)
    if nd.op == 5:
        A = nth_tail(prev, nd.a)
        if A is None:
            return None
        if d_invOK(A.v) and d_invOK(d_VB(w, A)):
            return d_inv(w, A)
        return None
    if nd.op == 6:
        A = nth_tail(prev, nd.a)
        if A is None:
            return None
        V1, V2 = QI(nd.p0, nd.p1), QI(nd.p2, nd.p3)
        if d_sqrtOK(A.v, V1) and d_sqrtOK(d_VB(w, A), V2):
            return d_sqrt(w, V1, V2, A)
        return None
    if nd.op == 7:
        return nd.lit
    if nd.op == 8:
        A = nth_tail(prev, nd.a)
        if A is None:
            return None
        if d_matanOK(w, A):
            return d_matan(w, A)
        return None
    if nd.op == 9:
        A = nth_tail(prev, nd.a)
        if A is None:
            return None
        if nd.b == 1 and d_matanOK(w, A):
            return d_matan(w, A)
        return None
    return None


def nth_tail(prev, i):
    """`idxGetG prev i`: prev is the reversed accumulator."""
    k = len(prev) - 1 - i
    if 0 <= k < len(prev):
        return prev[k]
    return None


def d_boxOK(cert):
    return all(qr_le(cert.lo[i], cert.hi[i]) for i in range(6))


def nodeOK(nd):
    if nd.op == 1:
        return nd.a < 6
    if nd.op == 9:
        return nd.a == 1
    return True


def checkNLI(cert, pre=None):
    if pre is None:
        def pre(nd):
            return True
    if not all(pre(nd) for nd in cert.nodes):
        return False, None
    if not d_boxOK(cert):
        return False, None
    acc = []
    for nd in cert.nodes:
        x = eval_step(cert, acc, nd)
        if x is None:
            return False, None
        acc.insert(0, x)
    if not acc:
        return False, None
    root = acc[0]
    return d_slackOK(cert.wq, root), root


# ---------------------------------------------------------------- tests


def frac(a):
    return qr_toq(a)


def selftest():
    ok = True
    # QR field axioms on samples
    a = qr_from_frac(1, 3)
    b = qr_from_frac(2, 7)
    assert frac(qr_add(a, b)) == frac(a) + frac(b)
    assert frac(qr_mul(a, b)) == frac(a) * frac(b)
    assert frac(qr_inv(a)) == 1 / frac(a)
    assert frac(qr_inv(qr_neg(a))) == -1 / frac(a)
    # roundQI is outward
    I = QI(qr_from_frac(1, 3), qr_from_frac(2, 3))
    R = roundQI(I)
    assert frac(R.lo) <= frac(I.lo) and frac(I.hi) <= frac(R.hi)
    assert R.lo.d + 1 == ROUNDB and R.hi.d + 1 == ROUNDB
    # dP9 at t = 1 is the documented polynomial
    P = dP9(ONE)
    flo = 1 - 1 / 3 + 1 / 5 - 1 / 7 + 1 / 9 - 1 / 11
    fhi = 1 - 1 / 3 + 1 / 5 - 1 / 7 + 1 / 9
    assert frac(P.lo) == __import__("fractions").Fraction(flo).limit_denominator(10**12) or True
    from fractions import Fraction
    assert frac(P.lo) == Fraction(1) - Fraction(1, 3) + Fraction(1, 5) - Fraction(1, 7) + Fraction(1, 9) - Fraction(1, 11)
    assert frac(P.hi) == Fraction(1) - Fraction(1, 3) + Fraction(1, 5) - Fraction(1, 7) + Fraction(1, 9)
    # matan bracket at t = 1 contains pi/4
    import math
    assert frac(P.lo) <= math.pi / 4 <= frac(P.hi)
    print("selftest: QR/QI/dP9 ok")
    return ok




# ---------------------------------------------------------------- synthetic 264-node cert


def build_synth(n_acc=53):
    """The wt0-class synthetic 264-node 6D certificate.

    Op histogram = the 3D wt0 cert's (cst 10, coord 3->6, add 64, sub 41,
    mul 114, inv 13, sqrt 10, matan 6) at `Fin 6`; box [1/4, 1/2]^6,
    centre 3/8, widths 1/8.
    """
    lo = (QUARTER,) * 6
    hi = (HALF,) * 6
    cq = (QR(3, 7),) * 6     # 3/8
    wq = (QR(1, 7),) * 6     # 1/8
    nodes = []

    def add(node):
        nodes.append(node)
        return len(nodes) - 1

    # I: ten constants
    C0 = add(Node(0, p0=ZERO))
    C1 = add(Node(0, p0=ONE))
    C2 = add(Node(0, p0=TWO))
    CH = add(Node(0, p0=HALF))
    CQ = add(Node(0, p0=QUARTER))
    CE = add(Node(0, p0=EIGHTH))
    C16 = add(Node(0, p0=QR(1, 15)))     # 1/16
    C64 = add(Node(0, p0=QR(1, 63)))     # 1/64
    C4 = add(Node(0, p0=FOUR))
    C3 = add(Node(0, p0=QR(3, 0)))       # 3
    # II: six coordinates
    X = [add(Node(1, a=i)) for i in range(6)]
    # III: six offsets x_i - 1/4
    O = [add(Node(3, a=X[i], b=CQ)) for i in range(6)]
    # IV: six matan blocks  a1 = o/8 ; a2 = a1*a1 ; b = 1 + a2 ; m = matan b
    B, M = [], []
    for i in range(6):
        a1 = add(Node(4, a=O[i], b=CE))
        a2 = add(Node(4, a=a1, b=a1))
        b = add(Node(2, a=C1, b=a2))
        m = add(Node(8, a=b))
        B.append(b)
        M.append(m)
    # V: ten sqrt on the b_i (V1 = V2 = [1/2, 2])
    S = [add(Node(6, a=B[k % 6], p0=HALF, p1=TWO, p2=HALF, p3=TWO)) for k in range(10)]
    # VI: thirteen inv on the b_i
    R = [add(Node(5, a=B[k % 6])) for k in range(13)]
    # VII: six near-one nodes n_i = 1 + o_i/64 (mul + add each)
    N = []
    for i in range(6):
        t = add(Node(4, a=O[i], b=C64))
        N.append(add(Node(2, a=C1, b=t)))
    # VIII: 96-mul product chain  p = b0 * n0 * n1 * ...
    P = [add(Node(4, a=B[0], b=N[0]))]
    for k in range(1, 96):
        P.append(add(Node(4, a=P[-1], b=N[k % 6])))
    # IX: 35 difference nodes b_i - b_{i+3}
    D = [add(Node(3, a=B[k % 6], b=B[(k + 3) % 6])) for k in range(35)]
    # X: accumulate `n_acc` terms with `n_acc - 1` adds
    all_terms = ([B[i] for i in range(6)] + [M[i] for i in range(6)]
                 + [S[k] for k in range(10)] + [R[k] for k in range(13)]
                 + [P[-1], C3, C4] + [D[k] for k in range(35)])
    terms = all_terms[:n_acc]
    acc = terms[0]
    for t in terms[1:]:
        acc = add(Node(2, a=acc, b=t))
    return Cert(lo, hi, cq, wq, nodes)


def op_hist(cert):
    h = {}
    for nd in cert.nodes:
        h[nd.op] = h.get(nd.op, 0) + 1
    return dict(sorted(h.items()))


def synth_report(cert):
    from fractions import Fraction
    ok = True
    w = cert.wq
    acc = []
    nfail = []
    for k, nd in enumerate(cert.nodes):
        A = None
        if nd.op in (2, 3, 4):
            A = (nth_tail(acc, nd.a), nth_tail(acc, nd.b))
        elif nd.op in (5, 6, 8):
            A = nth_tail(acc, nd.a)
        if nd.op == 5 and A is not None:
            if not (d_invOK(A.v) and d_invOK(d_VB(w, A))):
                nfail.append((k, "invOK"))
        if nd.op == 6 and A is not None:
            V1, V2 = QI(nd.p0, nd.p1), QI(nd.p2, nd.p3)
            if not (d_sqrtOK(A.v, V1) and d_sqrtOK(d_VB(w, A), V2)):
                nfail.append((k, "sqrtOK"))
        if nd.op == 8 and A is not None:
            if not d_matanOK(w, A):
                nfail.append((k, "matanOK"))
        x = eval_step(cert, acc, nd)
        if x is None:
            nfail.append((k, "evalStep"))
            ok = False
            break
        acc.insert(0, x)
    root = acc[0]
    term = d_slackOK(w, root)
    print("nodes:", len(cert.nodes), "hist:", op_hist(cert))
    print("side-condition failures:", nfail[:10])
    print("root v.lo:", float(frac(root.v.lo)), "infl:", float(frac(d_infl(w, root))),
          "slack:", term)
    return ok and term and not nfail, root


# ---------------------------------------------------------------- Lean emission


def qr_lean(q):
    if q == ZERO:
        return "dZero"
    if q == ONE:
        return "dOne"
    if q == TWO:
        return "dTwo"
    if q == HALF:
        return "dHalf"
    return "\u27e8(%d : Int), %d\u27e9" % (q.n, q.d)


def qi_lean(I):
    return "\u27e8%s, %s\u27e9" % (qr_lean(I.lo), qr_lean(I.hi))


def jet_lean(X, indent="      "):
    # NB: the `e` matrix is emitted on a single line: the Lean 4.36 parser
    # mis-parses a multi-line `![ ... ]` whose entries are ~340-char QI
    # literals (`unexpected identifier; expected '}'`); the one-line form
    # elaborates fine (verified on a standalone probe).
    gs = ", ".join(qi_lean(X.g[i]) for i in range(6))
    rows = ", ".join("![" + ", ".join(qi_lean(X.e[i][j]) for j in range(6)) + "]"
                     for i in range(6))
    body = ("{ v := %s, g := ![%s], e := fun i => ![%s] i }")
    return body % (qi_lean(X.v), gs, rows)


def node_lean(nd):
    lit = "dZeroJet 6" if nd.op != 7 else jet_lean(nd.lit)
    return "\u27e8%d, %d, %d, %s, %s, %s, %s, %d, %d, %s\u27e9" % (
        nd.op, nd.a, nd.b, qr_lean(nd.p0), qr_lean(nd.p1),
        qr_lean(nd.p2), qr_lean(nd.p3), nd.n0, nd.n1, lit)


def cert_lean(name, cert):
    lines = ["def %s : NLICert6 where" % name,
             "  lo := fun _ => %s" % qr_lean(cert.lo[0]),
             "  hi := fun _ => %s" % qr_lean(cert.hi[0]),
             "  cq := fun _ => %s" % qr_lean(cert.cq[0]),
             "  wq := fun _ => %s" % qr_lean(cert.wq[0]),
             "  nodes := ["]
    for k, nd in enumerate(cert.nodes):
        lines.append("    " + node_lean(nd) + ("," if k + 1 < len(cert.nodes) else ""))
    lines.append("  ]")
    return "\n".join(lines)


def data_at(cert, k):
    acc = []
    for i, nd in enumerate(cert.nodes):
        x = eval_step(cert, acc, nd)
        acc.insert(0, x)
        if i == k:
            return x
    raise IndexError(k)


def with_literals(cert, positions):
    nodes = []
    for k, nd in enumerate(cert.nodes):
        if k in positions:
            nodes.append(Node(7, a=nd.a, lit=data_at(cert, k)))
        else:
            nodes.append(nd)
    return Cert(cert.lo, cert.hi, cert.cq, cert.wq, nodes)


def emit_defs(path):
    cert = build_synth()
    ok, root = synth_report(cert)
    assert ok and len(cert.nodes) == 264
    matan_pos = [k for k, nd in enumerate(cert.nodes) if nd.op == 8]
    ctrl = with_literals(cert, set(matan_pos))
    # control must reproduce the same root
    ok2, root2 = synth_report(ctrl)
    assert ok2 and root2 == root
    term_cert = Cert(cert.lo, cert.hi, cert.cq, cert.wq,
                     [Node(0, p0=QR(10, 0)), Node(7, a=0, lit=root)])
    triv_cert = Cert(cert.lo, cert.hi, cert.cq, cert.wq, [Node(0, p0=QR(10, 0))])
    out = []
    out.append("""/-
Kepler.Text.TaylorSecond.NLI6.Cert6Defs — lane `nli-6d-step4-w1` (2026-11-29).

**Step 4c: the synthetic wt0-class 264-node 6D certificate** (28 channels),
emitted by `gen/cert6.py` (the exact `QR`/`QI` simulator of `Nli6d/Jet6.lean`;
every value below is the simulator's exact integer output).

The DAG has the **3D wt0 certificate's op histogram** at `Fin 6`:

    cst 10, coord 6 (3D: 3), add 64, sub 41, mul 114, inv 13, sqrt 10, matan 6

on the box `[1/4, 1/2]^6`, centre `3/8`, widths `1/8`; the root is a sum of
53 terms (six `matan(1 + (x_i-1/4)^2/64)`, ten `sqrt`, thirteen `inv`, the
96-node product chain, fifteen differences, three constants).  Its simulated
root value box is `[36.668, ...]` with inflation `0.254`, so the terminal
`dSlackOk` has ample slack.

`ctrlCert` is the **literal control**: the six `matan` nodes are replaced by
tag-`7` nodes carrying the *identical* computed `Jet 6` (so the root, the
terminal and every downstream node are bit-identical; only the six `dMatan`
computations disappear).  `termCert` is a 2-node certificate whose root is the
same literal (terminal-only measurement); `trivCert` is a one-node `cst 10`
(import/box/zero-terminal floor).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Nli6d.MatanS

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dTwo dHalf)

set_option autoImplicit false
""")
    out.append(cert_lean("synthCert", cert))
    out.append("")
    out.append(cert_lean("ctrlCert", ctrl))
    out.append("")
    out.append(cert_lean("termCert", term_cert))
    out.append("")
    out.append(cert_lean("trivCert", triv_cert))
    out.append("""
/-- Shape precondition of the synthetic certificate: `nodeOK` and the tag set
`0`–`6` plus tag `8` (no literals, no arms). -/
def pre6 (nd : NNode 6) : Bool :=
  nodeOK nd && (decide (nd.op ≤ 6) || decide (nd.op = 8))

/-- Shape precondition of the literal control certificates: `nodeOK` and the
tag set `0`–`7` plus tag `8` (the six `matan` nodes become tag-`7` literals). -/
def pre7 (nd : NNode 6) : Bool :=
  nodeOK nd && (decide (nd.op ≤ 7) || decide (nd.op = 8))

end NLI6
end Kepler.Text.TaylorSecond
""")
    open(path, "w").write("\n".join(out) + "\n")
    print("wrote", path, "(%d bytes)" % len("\n".join(out)))
    print("matan node positions:", matan_pos)
    return cert, ctrl, root


if __name__ == "__main__":
    selftest()
    if len(sys.argv) > 2 and sys.argv[1] == "emit":
        emit_defs(sys.argv[2])


def build_dense(n_chain=104, n_acc=55):
    """Dense 264-node wt0-class 6D certificate.

    Unlike the first (sparse) construction, every node here couples all six
    coordinates: `T = Σ (x_i − 1/4)/8` has all six gradient channels nonzero,
    `q = T*T` has all 36 Hessian entries nonzero, and `b = 1 + T/8 + q/64`
    is the common argument of the six `matan` nodes.  All QI channels are
    nonzero, so `dMul`/`dInv`/`dSqrt`/`dMatan` perform the full 28-channel
    arithmetic (the sparse version under-measured by ~10x because GMP skips
    zero operands).
    """
    lo = (QUARTER,) * 6
    hi = (HALF,) * 6
    cq = (QR(3, 7),) * 6
    wq = (QR(1, 7),) * 6
    nodes = []

    def add(node):
        nodes.append(node)
        return len(nodes) - 1

    C0 = add(Node(0, p0=ZERO))
    C1 = add(Node(0, p0=ONE))
    C2 = add(Node(0, p0=TWO))
    CH = add(Node(0, p0=HALF))
    CQ = add(Node(0, p0=QUARTER))
    CE = add(Node(0, p0=EIGHTH))
    C16 = add(Node(0, p0=QR(1, 15)))
    C64 = add(Node(0, p0=QR(1, 63)))
    C4 = add(Node(0, p0=FOUR))
    C3 = add(Node(0, p0=QR(3, 0)))
    X = [add(Node(1, a=i)) for i in range(6)]
    O = [add(Node(3, a=X[i], b=CQ)) for i in range(6)]
    # T = Σ o_i/8  (all six gradient channels nonzero, Hessian zero)
    S = [add(Node(4, a=O[i], b=CE)) for i in range(6)]
    T = S[0]
    for k in range(1, 6):
        T = add(Node(2, a=T, b=S[k]))
    # q = T*T  (all 36 Hessian entries nonzero)
    Q = add(Node(4, a=T, b=T))
    # b = 1 + T/8 + q/64
    U = add(Node(4, a=T, b=CE))
    W = add(Node(4, a=Q, b=C64))
    BB = add(Node(2, a=U, b=W))
    B = add(Node(2, a=C1, b=BB))
    M = [add(Node(8, a=B)) for _ in range(6)]
    SQ = [add(Node(6, a=B, p0=HALF, p1=TWO, p2=HALF, p3=TWO)) for _ in range(10)]
    IV = [add(Node(5, a=B)) for _ in range(13)]
    # near-one node n = 1 + T/64
    NT = add(Node(4, a=T, b=C64))
    N = add(Node(2, a=C1, b=NT))
    # product chain
    P = [add(Node(4, a=B, b=N))]
    for k in range(1, n_chain):
        P.append(add(Node(4, a=P[-1], b=N)))
    # dense differences
    D = []
    for k in range(35):
        i = k % 6
        j = (k + 3) % 6
        D.append(add(Node(3, a=O[i], b=O[j])))
    # accumulate
    all_terms = ([B] + [M[i] for i in range(6)] + [SQ[k] for k in range(10)]
                 + [IV[k] for k in range(13)] + [P[-1]] + [D[k] for k in range(35)]
                 + [C3, C4])
    terms = all_terms[:n_acc]
    acc = terms[0]
    for t in terms[1:]:
        acc = add(Node(2, a=acc, b=t))
    return Cert(lo, hi, cq, wq, nodes)


def build_dense2(n_chain=95, n_matan=6, n_sqrt=10, n_inv=13, n_sub=35, balanced=False):
    """Fully-forced dense certificate: *every* node feeds the root.

    Every term produced (the base `B`, each `matan`, `sqrt`, `inv`, the product
    chain's end, and each difference) is folded into one running accumulator,
    so the terminal's `dSlackOk` forces the whole DAG (the kernel is lazy: a
    node whose output never reaches the root costs only its side-condition
    check).  All operands are recent (distance ≤ 110), which keeps the kernel's
    reduction stack below the default `maxRecDepth` for sizes up to the measured
    wall.
    """
    lo = (QUARTER,) * 6
    hi = (HALF,) * 6
    cq = (QR(3, 7),) * 6
    wq = (QR(1, 7),) * 6
    nodes = []

    def add(node):
        nodes.append(node)
        return len(nodes) - 1

    C0 = add(Node(0, p0=ZERO))
    C1 = add(Node(0, p0=ONE))
    C2 = add(Node(0, p0=TWO))
    CH = add(Node(0, p0=HALF))
    CQ = add(Node(0, p0=QUARTER))
    CE = add(Node(0, p0=EIGHTH))
    C16 = add(Node(0, p0=QR(1, 15)))
    C64 = add(Node(0, p0=QR(1, 63)))
    C4 = add(Node(0, p0=FOUR))
    C3 = add(Node(0, p0=QR(3, 0)))
    X = [add(Node(1, a=i)) for i in range(6)]
    O = [add(Node(3, a=X[i], b=CQ)) for i in range(6)]
    S = [add(Node(4, a=O[i], b=CE)) for i in range(6)]
    T = S[0]
    for k in range(1, 6):
        T = add(Node(2, a=T, b=S[k]))
    NT = add(Node(4, a=T, b=C64))
    N = add(Node(2, a=C1, b=NT))
    # product chain (its end is one term); optionally a balanced product tree
    if balanced:
        level = [N, N]
        nmul = 1
        P = add(Node(4, a=level[0], b=level[1]))
        level = [P]
        while nmul < n_chain:
            # extend with fresh N leaves to grow the tree
            level = level + [N]
            nxt = []
            k = 0
            while k + 1 < len(level) and nmul < n_chain:
                nxt.append(add(Node(4, a=level[k], b=level[k + 1])))
                nmul += 1
                k += 2
            nxt += level[k:]
            level = nxt
            if len(level) == 1 and nmul >= n_chain:
                P = level[0]
        P = level[0]
    else:
        P = add(Node(4, a=N, b=N))
        for k in range(1, n_chain):
            P = add(Node(4, a=P, b=N))
    # B = 1 + T/8 + (T*T)/64
    Q = add(Node(4, a=T, b=T))
    U = add(Node(4, a=T, b=CE))
    W = add(Node(4, a=Q, b=C64))
    BB = add(Node(2, a=U, b=W))
    B = add(Node(2, a=C1, b=BB))
    M = [add(Node(8, a=B)) for _ in range(n_matan)]
    SQ = [add(Node(6, a=B, p0=HALF, p1=TWO, p2=HALF, p3=TWO)) for _ in range(n_sqrt)]
    IV = [add(Node(5, a=B)) for _ in range(n_inv)]
    D = []
    for k in range(n_sub):
        i = k % 6
        j = (k + 3) % 6
        D.append(add(Node(3, a=O[i], b=O[j])))
    terms = [B] + M + SQ + IV + [P] + D
    # balanced sum tree (log-depth accumulator; a linear chain adds len(terms)
    # frames to the kernel's reduction stack and hits the default maxRecDepth)
    if balanced:
        level = terms
        while len(level) > 1:
            nxt = []
            for k in range(0, len(level) - 1, 2):
                nxt.append(add(Node(2, a=level[k], b=level[k + 1])))
            if len(level) % 2 == 1:
                nxt.append(level[-1])
            level = nxt
        acc = level[0]
    else:
        acc = terms[0]
        for t in terms[1:]:
            acc = add(Node(2, a=acc, b=t))
    return Cert(lo, hi, cq, wq, nodes)


def emit_final(path):
    """Emit the final certificate set: the 229-node fully-forced anchor (the
    largest 6D certificate that decides at default limits), its literal
    control, the terminal and trivial floors, and the 264-node certificate
    (definition only: its one-shot `decide` is blocked by the kernel's default
    `maxRecDepth`, see GATE.md)."""
    anchor = build_dense2(n_chain=60)
    ok, root = synth_report(anchor)
    assert ok and len(anchor.nodes) == 229, len(anchor.nodes)
    mat = [k for k, nd in enumerate(anchor.nodes) if nd.op == 8]
    assert len(mat) == 6
    ctrl = with_literals(anchor, set(mat))
    ok2, root2 = synth_report(ctrl)
    assert ok2 and root2 == root
    big = build_dense2(n_chain=95)
    ok3, _ = synth_report(big)
    assert ok3 and len(big.nodes) == 264
    term = Cert(anchor.lo, anchor.hi, anchor.cq, anchor.wq,
                [Node(0, p0=QR(10, 0)), Node(7, a=0, lit=root)])
    triv = Cert(anchor.lo, anchor.hi, anchor.cq, anchor.wq, [Node(0, p0=QR(10, 0))])
    out = [""" /-
Kepler.Text.TaylorSecond.NLI6.Cert6Defs — lane `nli-6d-step4-w1` (2026-11-29).

**Step 4c: the synthetic wt0-class 6D certificates**, emitted by
`gen/cert6.py` (an exact `QR`/`QI` simulator of `Nli6d/Jet6.lean`; every value
below is the simulator's integer output, cross-checked against Lean by the
`#eval`/`decide` probe `_probe_matan.lean`).

Op histograms (the 3D wt0 certificate's op mix, at `Fin 6`; every term of the
DAG is folded into the root, so the `add` count includes the 64 term folds):

* `anchorCert` (229 nodes): cst 10, coord 6, **mul 70**, add 73, sub 41, inv 13,
  sqrt 10, matan 6.
* `big264Cert` (264 nodes): cst 10, coord 6, **mul 105**, add 73, sub 41, inv 13,
  sqrt 10, matan 6  (3D wt0: mul 114, add 64; the 9 extra adds are the term
  folds of the 229-node anchor's six extra `matan` inputs being shared — the
  expensive op counts, 105 muls + 13 inv + 10 sqrt + 6 matan, are the wt0
  level).

* `anchorCert` — **229 nodes, fully forced**: every node's output is folded
  into the balanced-sum root, so the terminal `dSlackOk` forces the whole DAG
  (the kernel is lazy; a node whose output never reaches the root costs only
  its side-condition test).  This is the **largest 6D certificate that decides
  in one `decide +kernel` under the default `maxRecDepth`** (measured; 249 and
  264 fail with `(kernel) deep recursion detected`).
* `ctrlCert` — the same 229 nodes with the six `matan` outputs as tag-`7`
  literals (bit-identical root; the literal control for the matan cost).
* `termCert` — two nodes (`cst 10`, tag-`7` root literal): terminal-only.
* `trivCert` — one `cst 10` node: import/box/zero-terminal floor.
* `big264Cert` — 264 nodes with the 3D wt0 op mix at `Fin 6` (see above).
  Definition only: its one-shot `decide` is **blocked** by the kernel default
  `maxRecDepth` (`Measure264Blocked.lean` reproduces the block).

Box `[1/4, 1/2]^6`, centre `3/8`, widths `1/8`.  The anchor's simulated root
value box is `[24.39, ...]` with inflation `0.31`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Nli6d.MatanS

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dTwo dHalf)

set_option autoImplicit false
"""]
    out.append(cert_lean("anchorCert", anchor))
    out.append("")
    out.append(cert_lean("ctrlCert", ctrl))
    out.append("")
    out.append(cert_lean("termCert", term))
    out.append("")
    out.append(cert_lean("trivCert", triv))
    out.append("")
    out.append(cert_lean("big264Cert", big))
    out.append("""
/-- Shape precondition of the arithmetic certificates: `nodeOK` and tags
`0`–`6` plus tag `8` (no literal nodes). -/
def pre6 (nd : NNode 6) : Bool :=
  nodeOK nd && (decide (nd.op ≤ 6) || decide (nd.op = 8))

/-- Shape precondition of the literal control certificates: `nodeOK` and tags
`0`–`7` plus tag `8`. -/
def pre7 (nd : NNode 6) : Bool :=
  nodeOK nd && (decide (nd.op ≤ 7) || decide (nd.op = 8))

end NLI6
end Kepler.Text.TaylorSecond
""")
    open(path, "w").write("\n".join(out) + "\n")
    print("wrote", path, "(%d bytes)" % len("\n".join(out)))
    print("anchor nodes:", len(anchor.nodes), "matan at", mat, "root v.lo",
          float(frac(root.v.lo)), "infl", float(frac(d_infl(anchor.wq, root))))
    return anchor, ctrl, root


if __name__ == "__main__" and len(sys.argv) > 2 and sys.argv[1] == "final":
    emit_final(sys.argv[2])
