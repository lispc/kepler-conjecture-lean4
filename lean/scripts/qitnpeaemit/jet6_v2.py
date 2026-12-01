"""jet6 v2 — exact-rational mirror of the Fin-6 HOL2 jet with KIT SEMANTICS.

Difference from v1 (`src/jet6.py`, the emitter of `QITNPEA13031_N13`):

  * EVERY node's v/g/e channel is passed through `round_out`, because the kit
    constructors hRat6/hCoord6/hCst6/hNeg6/hAdd6/hSub6/hMul6/hComp6 all end
    with `roundOut` on all channels (v1 skipped the base and comp nodes, which
    is exactly the +326/-338 per 2^256 unsoundness D found in `hev`).
  * `atn` unary box: value/first/second are `round_out`ed and the value uses
    the kit's branch logic `atnValueLo/atnValueHi` (atanLoQ/atanHiQ by sign).
  * `sqrt` value box: exact integer `isqrt` on the ROUNDED input
    (`V.lo^2 <= I.lo`, `I.hi <= V.hi^2`), not float sqrt (D's instability).
  * `inv` unary box: exact rational, no rounding (kit invUnaryBox).
  * VBq6/PBq6 are exposed UNROUNDED (the kit's literal rational values) since
    the mul/comp formulas consume them unrounded.

Everything else mirrors `Kepler.Text.TaylorSecond.QitnpeaKit6`
(`lean/Kepler/Text/TaylorSecond/QitnpeaKit6.lean`, SHA256 `e0ef47d0…`)
definition-for-definition.
"""

import json
import math
import os
import sys
_HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction

sys.path.insert(0, _HERE)
import expr as E

Z = Fraction(0)
B = 1 << 256
DEC = 10 ** 12
DEC2 = DEC * DEC


def Q(x):
    return x if isinstance(x, Fraction) else Fraction(x)


def rfloor(x):
    """floor(x * B) / B."""
    y = Q(x) * B
    return Fraction(y.numerator // y.denominator, B)


def rceil(x):
    y = Q(x) * B
    return Fraction(-((-y.numerator) // y.denominator), B)


def round_out(iv):
    return IV(rfloor(iv.lo), rceil(iv.hi))


def z_of(x):
    """integer z with x = z / B (asserts exact grid alignment)."""
    y = Q(x) * B
    assert y.denominator == 1, (x, y)
    return y.numerator


class IV:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        self.lo = Q(lo)
        self.hi = Q(hi)

    def add(self, o):
        return IV(self.lo + o.lo, self.hi + o.hi)

    def neg(self):
        return IV(-self.hi, -self.lo)

    def sub(self, o):
        return self.add(o.neg())

    def mul(self, o):
        cs = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(cs), max(cs))

    def inv(self):
        return IV(min(Z + 1 / self.lo, Z + 1 / self.hi),
                  max(Z + 1 / self.lo, Z + 1 / self.hi))

    def scale(self, k):
        return IV.const(Q(k)).mul(self)

    @staticmethod
    def const(q):
        return IV(q, q)

    def iabs(self):
        return max(self.hi, -self.lo)

    def __repr__(self):
        return f'[{float(self.lo):.12g},{float(self.hi):.12g}]'


def atan_lo(s):
    """atanLo (19th-order lower truncation), rational argument."""
    s = Q(s)
    r = Z
    for k in range(10):
        t = s ** (2 * k + 1) / (2 * k + 1)
        r = r + t if k % 2 == 0 else r - t
    return r


def atan_hi(s):
    """atanHi (17th-order upper truncation), rational argument."""
    s = Q(s)
    r = Z
    for k in range(9):
        t = s ** (2 * k + 1) / (2 * k + 1)
        r = r + t if k % 2 == 0 else r - t
    return r


def isqrt_floor(t):
    """largest k with k^2 <= t (t : Fraction >= 0); exact."""
    assert t >= 0, t
    n, d = t.numerator, t.denominator
    k = math.isqrt(n // d)
    # tighten (n//d may be below t): k^2 <= n/d <= t; make sure k+1 is too big
    while (k + 1) * (k + 1) <= t:
        k += 1
    return k


def isqrt_ceil(t):
    """smallest k with k^2 >= t (t : Fraction >= 0); exact."""
    assert t >= 0, t
    k = isqrt_floor(t)
    while k * k < t:
        k += 1
    return k


# ---------------------------------------------------------------- constants
CONST_LIT = json.load(open(os.path.join(_HERE, 'data', 'const_literals.json')))


def _cl(name):
    return IV(Fraction(CONST_LIT[name][0]), Fraction(CONST_LIT[name][1]))


PI_V = IV(Fraction(314159265358979323846, 10 ** 20), Fraction(314159265358979323847, 10 ** 20))
SQRT2_V = IV(Fraction(14142135623730950, 10 ** 16), Fraction(14142135623730952, 10 ** 16))
SQRT8_V = IV(Fraction(28284271247461900, 10 ** 16), Fraction(28284271247461902, 10 ** 16))
INV_SQRT8_V = IV(Z + 1 / SQRT8_V.hi, Z + 1 / SQRT8_V.lo)
ATN_ISQRT8_V = IV(atan_lo(INV_SQRT8_V.lo), atan_hi(INV_SQRT8_V.hi))
SOL0_V = _cl('SOL0')
CONST1_V = _cl('CONST1')
TAU0_V = _cl('TAU0')
MM1_V = _cl('MM1')
MM2_V = _cl('MM2')
INV_PI_V = IV(Z + 1 / PI_V.hi, Z + 1 / PI_V.lo)
KDEN_V = PI_V.scale(4).add(PI_V.mul(CONST1_V.neg()).scale(20))
K_V = KDEN_V.inv()

REGISTRY = {'pi': PI_V, 'sqrt2': SQRT2_V, 'sqrt8': SQRT8_V, 'inv_sqrt8': INV_SQRT8_V,
            'sol0': SOL0_V, 'inv_pi': INV_PI_V, 'const1': CONST1_V, 'tau0': TAU0_V,
            'mm1': MM1_V, 'mm2': MM2_V, 'kden': KDEN_V, 'k': K_V}


class Jet:
    __slots__ = ('v', 'g', 'e', 'kind', 'meta')

    def __init__(self, v, g, e, kind='', meta=None):
        self.v = v
        self.g = g
        self.e = e          # dict (i,j) with i>=j -> IV
        self.kind = kind
        self.meta = meta if meta is not None else {}


class Ctx:
    def __init__(self, lo, hi, y, w):
        self.lo = [Q(x) for x in lo]
        self.hi = [Q(x) for x in hi]
        self.y = [Q(x) for x in y]
        self.w = [Q(x) for x in w]
        self.stats = {'sqrt': 0, 'inv': 0, 'atn': 0}

    def eL(self, J, i, j):
        return J.e[(i, j)] if j <= i else J.e[(j, i)]

    def sum2q(self, J):
        return sum((self.w[i] * J.g[i].iabs() for i in range(6)), Z)

    def errq(self, J):
        tot = Z
        for k in range(6):
            inner = self.w[k] * self.eL(J, k, k).iabs()
            inner += sum((2 * self.w[l] * self.eL(J, k, l).iabs() for l in range(k)), Z)
            tot += self.w[k] * inner
        return tot

    def VB(self, J):
        half = self.sum2q(J) + self.errq(J) / 2
        return IV(J.v.lo - half, J.v.hi + half)

    def PB(self, J, i):
        s = sum((self.w[k] * self.eL(J, i, k).iabs() for k in range(6)), Z)
        return IV(J.g[i].lo - s, J.g[i].hi + s)


ZERO = IV.const(0)


def zero_channels():
    return [IV.const(0) for _ in range(6)], {(i, j): IV.const(0) for i in range(6) for j in range(i + 1)}


# ---------------------------------------------------------------- base jets
def j_rat(ctx, q):
    g, e = zero_channels()
    return Jet(round_out(IV.const(Q(q))), g, e, 'rat', {'q': Q(q)})


def j_cst_named(ctx, V, name):
    g, e = zero_channels()
    return Jet(round_out(V), g, e, 'cst_named', {'name': name, 'V': V})


def j_coord(ctx, i):
    g = [round_out(IV.const(1 if k == i else 0)) for k in range(6)]
    _, e = zero_channels()
    e = {k: round_out(v) for k, v in e.items()}
    return Jet(round_out(IV.const(ctx.y[i])), g, e, 'coord', {'i': i})


def j_neg(ctx, A):
    return Jet(round_out(A.v.neg()),
               [round_out(g.neg()) for g in A.g],
               {k: round_out(v.neg()) for k, v in A.e.items()}, 'neg')


def j_add(ctx, A, B):
    return Jet(round_out(A.v.add(B.v)),
               [round_out(A.g[i].add(B.g[i])) for i in range(6)],
               {k: round_out(A.e[k].add(B.e[k])) for k in A.e}, 'add')


def j_sub(ctx, A, B):
    return Jet(round_out(A.v.sub(B.v)),
               [round_out(A.g[i].sub(B.g[i])) for i in range(6)],
               {k: round_out(A.e[k].sub(B.e[k])) for k in A.e}, 'sub')


def j_mul(ctx, A, B):
    VB_a, VB_b = ctx.VB(A), ctx.VB(B)
    g = [round_out(A.v.mul(B.g[i]).add(B.v.mul(A.g[i]))) for i in range(6)]
    e = {}
    for i in range(6):
        for j in range(i + 1):
            ex = VB_a.mul(B.e[(i, j)]).add(ctx.PB(B, i).mul(ctx.PB(A, j))).add(
                VB_b.mul(A.e[(i, j)]).add(ctx.PB(A, i).mul(ctx.PB(B, j))))
            e[(i, j)] = round_out(ex)
    return Jet(round_out(A.v.mul(B.v)), g, e, 'mul')


# ---------------------------------------------------------------- unary boxes
def inv_box(I):
    """kit invUnaryBox: value/first/second are exact rationals (no rounding)."""
    iv = I.inv()
    first = iv.mul(iv).neg()
    second = iv.mul(iv).mul(iv).scale(2)
    return {'value': iv, 'first': first, 'second': second}


def sqrt_box(I):
    """value: exact isqrt outer box of the (rounded) input I; first/second exact."""
    klo = isqrt_floor(I.lo * DEC2)
    khi = isqrt_ceil(I.hi * DEC2)
    V = IV(Fraction(klo, DEC), Fraction(khi, DEC))
    assert V.lo * V.lo <= I.lo, ('sqrt lo unsound', I)
    assert I.hi <= V.hi * V.hi, ('sqrt hi unsound', I)
    first = V.scale(2).inv()
    second = V.scale(2).inv().mul(I.scale(2).inv()).neg()
    return {'value': V, 'first': first, 'second': second}


class SqrtCrossZero(AssertionError):
    """Guard: a sqrt unary-box input interval is not strictly positive.

    Raised by `j_sqrt` when the value-channel lower end `Ic.lo` or the
    grid-rounded inflated-box lower end `Ib.lo` is <= 0 (or too close to 0
    for the 2^-256 value grid to give a positive outer box).  The kit
    `sqrtUnaryBox` requires `0 < I.lo` on both channels, and no sound C2
    box of sqrt exists over a zero-crossing interval (the first channel
    1/(2*sqrt(t)) is unbounded at 0), so the only sound caller action is
    to subdivide the cell until the guard discharges.  Subclasses
    AssertionError so existing harnesses keep treating it as an ordinary
    build failure.
    """


class InvCrossZero(AssertionError):
    """Guard: an inv unary-box input interval crosses 0.

    The kit `invUnaryBox` requires `0 < I.lo or I.hi < 0`; the plain
    rational `IV.inv` would otherwise silently produce a sign-swapped,
    unsound interval (and raise ZeroDivisionError on an exact 0 endpoint).
    """


def atn_box(I):
    """kit atnUnaryBox: branch logic of atnValueLo/atnValueHi + roundOut."""
    a, b = I.lo, I.hi
    vlo = atan_hi(a) if a <= 0 else atan_lo(a)
    vhi = atan_lo(b) if b <= 0 else atan_hi(b)
    value = round_out(IV(vlo, vhi))
    # `first` is computed by the kit from the interval itself; the r2/R2/R
    # parameters feed `second` only.  Tight sound parameters:
    #   r2 = 0 if the interval straddles 0 else min(a^2, b^2)
    #   R2 = max(a^2, b^2),  R = max(|a|, |b|)  (asserted <= 1)
    inner2 = Z if (a <= 0 and 0 <= b) else min(a * a, b * b)
    R2 = max(a * a, b * b)
    first = round_out(IV(Z + 1 / (1 + R2), Z + 1 / (1 + inner2)))
    R = max(abs(a), abs(b))
    assert R <= 1, ('atn |t| > 1', I, R)
    r2 = inner2
    bnd = 2 * R / ((1 + R * R) * (1 + r2))
    second = round_out(IV(-bnd, bnd))
    return {'value': value, 'first': first, 'second': second,
            'r2': r2, 'R2': R2, 'R': R}


def j_comp(ctx, A, U, UB, kind):
    g = [round_out(U['first'].mul(A.g[i])) for i in range(6)]
    e = {}
    for i in range(6):
        for j in range(i + 1):
            ex = UB['second'].mul(ctx.PB(A, j)).mul(ctx.PB(A, i)).add(
                UB['first'].mul(A.e[(i, j)]))
            e[(i, j)] = round_out(ex)
    return Jet(round_out(U['value']), g, e, kind,
               {'U': U, 'UB': UB, 'Ic': A.v, 'Ib': round_out(ctx.VB(A))})


def j_sqrt(ctx, A):
    ctx.stats['sqrt'] += 1
    Ic = A.v
    Ib = round_out(ctx.VB(A))
    if Ic.lo * DEC2 < 1:
        raise SqrtCrossZero(f'sqrt value channel not strictly positive: Ic={Ic} Ib={Ib}')
    if Ib.lo * DEC2 < 1:
        raise SqrtCrossZero(f'sqrt VB channel not strictly positive: Ic={Ic} Ib={Ib}')
    return j_comp(ctx, A, sqrt_box(Ic), sqrt_box(Ib), 'sqrt')


def j_inv(ctx, A):
    ctx.stats['inv'] += 1
    Ic = A.v
    Ib = round_out(ctx.VB(A))
    if not (Ic.lo > 0 or Ic.hi < 0):
        raise InvCrossZero(f'inv value channel crosses 0: Ic={Ic} Ib={Ib}')
    if not (Ib.lo > 0 or Ib.hi < 0):
        raise InvCrossZero(f'inv VB channel crosses 0: Ic={Ic} Ib={Ib}')
    return j_comp(ctx, A, inv_box(Ic), inv_box(Ib), 'inv')


HALF_PI_LO = PI_V.lo / 2
HALF_PI_HI = PI_V.hi / 2


def atn_pt_lo(q):
    """kit atnPtLo: range-reduced pointwise lower arctan enclosure (all of Q)."""
    q = Q(q)
    if q >= 1:
        return HALF_PI_LO - atan_hi(1 / q)
    if q >= 0:
        return atan_lo(q)
    if q >= -1:
        return atan_hi(q)
    return atan_lo(-1 / q) - HALF_PI_HI


def atn_pt_hi(q):
    """kit atnPtHi: range-reduced pointwise upper arctan enclosure (all of Q)."""
    q = Q(q)
    if q >= 1:
        return HALF_PI_HI - atan_lo(1 / q)
    if q >= 0:
        return atan_hi(q)
    if q >= -1:
        return atan_lo(q)
    return atan_hi(-1 / q) - HALF_PI_LO


def atn_wide_b(r2, R):
    """kit atnWideB: wide second-channel bound."""
    if R <= 1:
        return min(2 * R / ((1 + R * R) * (1 + r2)), Fraction(13, 20))
    return min(Z + 1 / (1 + r2), Fraction(13, 20))


def atn_box_wide(I):
    """kit atnUnaryBoxWide: no |t| <= 1 restriction (range-reduced value)."""
    a, b = I.lo, I.hi
    value = round_out(IV(atn_pt_lo(a), atn_pt_hi(b)))
    inner2 = Z if (a <= 0 and 0 <= b) else min(a * a, b * b)
    R2 = max(a * a, b * b)
    first = round_out(IV(Z + 1 / (1 + R2), Z + 1 / (1 + inner2)))
    R = max(abs(a), abs(b))
    bnd = atn_wide_b(inner2, R)
    second = round_out(IV(-bnd, bnd))
    return {'value': value, 'first': first, 'second': second,
            'r2': inner2, 'R2': R2, 'R': R, 'wide': True}


def j_atn(ctx, A):
    ctx.stats['atn'] += 1
    Ic = A.v
    Ib = round_out(ctx.VB(A))
    uc = atn_box(Ic) if max(abs(Ic.lo), abs(Ic.hi)) <= 1 else atn_box_wide(Ic)
    ub = atn_box(Ib) if max(abs(Ib.lo), abs(Ib.hi)) <= 1 else atn_box_wide(Ib)
    return j_comp(ctx, A, uc, ub, 'atn')


# ---------------------------------------------------------------- const folding
def is_pi_inv(tm):
    return tm[0] == 'mul' and tm[1] == ('num', 1) and tm[2] == ('inv', ('pi',))


def const_enc(tm):
    op = tm[0]
    if op == 'pi':
        return PI_V
    if op == 'num' or op == 'dec':
        return IV.const(Fraction(tm[1], tm[2]) if op == 'dec' else Fraction(tm[1]))
    if op == 'sqrt' and tm[1] == ('num', 2):
        return SQRT2_V
    if op == 'sqrt' and tm[1] == ('num', 8):
        return SQRT8_V
    if op == 'neg':
        return const_enc(tm[1]).neg()
    if op == 'add':
        return const_enc(tm[1]).add(const_enc(tm[2]))
    if op == 'sub':
        return const_enc(tm[1]).sub(const_enc(tm[2]))
    if op == 'mul':
        return const_enc(tm[1]).mul(const_enc(tm[2]))
    if op == 'inv':
        return const_enc(tm[1]).inv()
    if is_pi_inv(tm):
        return INV_PI_V
    if op == 'acs' and tm[1] == ('mul', ('num', 1), ('inv', ('num', 3))):
        return PI_V.scale(Fraction(1, 2)).sub(ATN_ISQRT8_V)
    raise ValueError(f'const_enc: unmatched {tm[0]}')


def has_var(tm):
    op = tm[0]
    if op == 'var':
        return True
    if op in ('num', 'dec', 'pi', 'named'):
        return False
    if op in ('pow', 'neg', 'sqrt', 'inv', 'atn', 'acs', 'matan'):
        return has_var(tm[1])
    if op in ('add', 'sub', 'mul'):
        return has_var(tm[1]) or has_var(tm[2])
    raise ValueError(op)


def rat_of(tm):
    if tm[0] == 'num':
        return Fraction(tm[1])
    if tm[0] == 'dec':
        return Fraction(tm[1], tm[2])
    raise ValueError(tm)


IDENT = {id(E.SOL0): ('sol0', SOL0_V), id(E.CONST1): ('const1', CONST1_V),
         id(E.TAU0): ('tau0', TAU0_V), id(E.MM1): ('mm1', MM1_V),
         id(E.MM2): ('mm2', MM2_V)}


class Builder:
    def __init__(self, ctx):
        self.ctx = ctx
        self.memo = {}

    def build(self, tm):
        j = self.memo.get(id(tm))
        if j is not None:
            return j
        if not has_var(tm):
            name_v = IDENT.get(id(tm))
            if name_v is not None:
                j = j_cst_named(self.ctx, name_v[1], name_v[0])
            elif tm == ('pi',):
                j = j_cst_named(self.ctx, PI_V, 'pi')
            elif tm == ('sqrt', ('num', 2)):
                j = j_cst_named(self.ctx, SQRT2_V, 'sqrt2')
            elif tm == ('sqrt', ('num', 8)):
                j = j_cst_named(self.ctx, SQRT8_V, 'sqrt8')
            elif tm[0] in ('num', 'dec'):
                j = j_rat(self.ctx, rat_of(tm))
            else:
                j = self._build_var(tm)
        else:
            j = self._build_var(tm)
        self.memo[id(tm)] = j
        return j

    def _build_var(self, tm):
        ctx = self.ctx
        op = tm[0]

        def rec(sub, mk):
            j = self.build(sub)
            out = mk(j)
            out.meta['children'] = (j,)
            return out

        def rec2(t1, t2, mk):
            ja = self.build(t1)
            jb = self.build(t2)
            out = mk(ja, jb)
            out.meta['children'] = (ja, jb)
            return out

        if op == 'pi':
            return j_cst_named(ctx, PI_V, 'pi')
        if op == 'var':
            return j_coord(ctx, tm[1] - 1)
        if op == 'neg':
            return rec(tm[1], lambda j: j_neg(ctx, j))
        if op == 'add':
            return rec2(tm[1], tm[2], lambda a, b: j_add(ctx, a, b))
        if op == 'sub':
            return rec2(tm[1], tm[2], lambda a, b: j_sub(ctx, a, b))
        if op == 'mul':
            return rec2(tm[1], tm[2], lambda a, b: j_mul(ctx, a, b))
        if op == 'pow':
            k = tm[2]
            base = self.build(tm[1])
            r = base
            for _ in range(k - 1):
                r = j_mul(ctx, r, base)
            r.meta['children'] = (r, base)
            return r
        if op == 'sqrt':
            return rec(tm[1], lambda j: j_sqrt(ctx, j))
        if op == 'inv':
            return rec(tm[1], lambda j: j_inv(ctx, j))
        if op == 'atn':
            return rec(tm[1], lambda j: j_atn(ctx, j))
        raise ValueError(op)


def slack(ctx, J):
    return J.v.lo - (ctx.sum2q(J) + ctx.errq(J) / 2)


def load_leaf():
    leaf = json.load(open(os.path.join(_HERE, 'data', 'first_pass_leaf.json')))
    box = leaf['box']
    lo = [Fraction(b['rat']) for b in box['lo']]
    hi = [Fraction(b['rat']) for b in box['hi']]
    y = [Fraction(b['rat']) for b in box['y']]
    w = [Fraction(b['rat']) for b in box['w']]
    ctx = Ctx(lo, hi, y, w)
    bld = Builder(ctx)
    Jf1 = bld.build(E.F1)
    return ctx, bld, Jf1


def main():
    ctx, bld, Jf1 = load_leaf()
    order = list(bld.memo.values())
    from collections import Counter
    print('nodes', len(order), dict(Counter(j.kind for j in order)))
    print('stats', ctx.stats)
    print('f1.v', Jf1.v)
    print('VB(f1)', ctx.VB(Jf1))
    Jneg = j_neg(ctx, Jf1)
    print('slack(v2 kit)', float(slack(ctx, Jneg)))
    print('slack exact', slack(ctx, Jneg))
    # atn input signs
    for n, j in enumerate(order, 1):
        if j.kind == 'atn':
            print('atn', n, 'Ic', j.meta['Ic'], '<=0 lo?', j.meta['Ic'].lo <= 0)


if __name__ == '__main__':
    main()
