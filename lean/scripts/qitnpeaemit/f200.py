"""Faithful replica of HOL Light flyspeck informal arithmetic (azure/formal_ineqs-nat).

ifloat = (sign, mantissa, exponent), value = (-1)^sign * mantissa * 200^(exponent - 50)
Transcribed from:
  informal/informal_nat.hl   (lo_nat/hi_nat/hi_lt_nat/denormalize)
  informal/informal_float.hl (all float ops incl. outward rounding)
  informal/informal_interval.hl (interval ops)
  informal/informal_atn.hl   (atn/acs/asn + pi approximations)
  informal/informal_matan.hl (matan)

Every function mirrors the OCaml source control-flow exactly so that rounding
is bit-identical.  Exceptions (Underflow etc.) raise F200Error, matching the
OCaml `failwith` behaviour consumed by the verifier's try/with.
"""

BASE = 200
MIN_EXP = 50


class F200Error(Exception):
    pass


# ----------------------------------------------------------------------
# naturals (informal_nat.hl)
# ----------------------------------------------------------------------

def _normalize(m, e):
    """normalize_nat: m = n * base^e, e >= 0 maximized. m,e ints, m>=0."""
    if m == 0:
        return 0, 0
    while True:
        q, r = divmod(m, BASE)
        if r > 0:
            return m, e
        m, e = q, e + 1


def denormalize(m, e):
    return m * (BASE ** e)


def lo_nat(pp, m):
    """(n, e) s.t. n * base^e <= m, n < base^pp (largest such)."""
    if m == 0:
        return 0, 0
    maxv = BASE ** pp
    e = 0
    while m >= maxv:
        m //= BASE
        e += 1
    n, e2 = _normalize(m, 0)
    return n, e + e2


def hi_nat(pp, m):
    """(n, e) s.t. m <= n * base^e, n < base^pp (smallest such)."""
    if pp <= 0:
        raise F200Error("hi_nat: pp <= 0")
    if m == 0:
        return 0, 0
    maxv = BASE ** pp
    e = 0
    while m >= maxv:
        q, r = divmod(m, BASE)
        m = q if r == 0 else q + 1
        e += 1
    n, e2 = _normalize(m, 0)
    return n, e + e2


def hi_lt_nat(pp, m):
    return hi_nat(pp, m + 1)


# ----------------------------------------------------------------------
# floats (informal_float.hl); stored as (sign:bool, n:int>=0, e:int)
# value = (-1)^sign * n * 200^(e - MIN_EXP)
# ----------------------------------------------------------------------

def mk_float(s, n, e):
    return (bool(s), int(n), int(e))


def float_const(n):
    """mk_num_float / mk_small_num_float: exact integer (or 0)."""
    if n < 0:
        return (True, -n, MIN_EXP)
    return (False, n, MIN_EXP)


F0 = (False, 0, MIN_EXP)
F1 = (False, 1, MIN_EXP)
F2 = (False, 2, MIN_EXP)
F3 = (False, 3, MIN_EXP)
F4 = (False, 4, MIN_EXP)


def sign_float(f):
    return f[0]


def eq0_float(f):
    return f[1] == 0


def gt0_float(f):
    return (not f[0]) and f[1] > 0


def lt0_float(f):
    return f[0] and f[1] > 0


def le0_float(f):
    return f[0] or f[1] == 0


def ge0_float(f):
    return (not f[0]) or f[1] == 0


def neg_float(f):
    return (not f[0], f[1], f[2])


def abs_float(f):
    return (False, f[1], f[2])


def eq_float(a, b):
    return a == b


def lo_float(pp, f):
    s, n, e = f
    if s:
        n1, e1 = hi_nat(pp, n)
    else:
        n1, e1 = lo_nat(pp, n)
    return (s, n1, e + e1)


def hi_float(pp, f):
    s, n, e = f
    if s:
        n1, e1 = lo_nat(pp, n)
    else:
        n1, e1 = hi_nat(pp, n)
    return (s, n1, e + e1)


def _num_exp_add(n1, e1, n2, e2):
    if e1 <= e2:
        return n1 + denormalize(n2, e2 - e1), e1
    else:
        return n2 + denormalize(n1, e1 - e2), e2


def _num_exp_sub(n1, e1, n2, e2):
    """returns ((n,e), flag): flag True iff (n1,e1) >= (n2,e2); (n,e) = abs diff."""
    if e2 <= e1:
        a = denormalize(n1, e1 - e2)
        d = a - n2
        if d >= 0:
            return (d, e2), True
        return (-d, e2), False
    else:
        b = denormalize(n2, e2 - e1)
        d = n1 - b
        if d >= 0:
            return (d, e1), True
        return (-d, e1), False


def _num_exp_le(n1, e1, n2, e2):
    if e1 <= e2:
        return n1 <= denormalize(n2, e2 - e1)
    return denormalize(n1, e1 - e2) <= n2


def _num_exp_lt(n1, e1, n2, e2):
    if e1 <= e2:
        return n1 < denormalize(n2, e2 - e1)
    return denormalize(n1, e1 - e2) < n2


def lt_float(a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if not s1:
        if s2:
            return False
        return _num_exp_lt(n1, e1, n2, e2)
    else:
        if s2:
            return _num_exp_lt(n2, e2, n1, e1)
        else:
            if n1 == 0:
                return n2 > 0
            return True


def le_float(a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if s1:
        if s2:
            return _num_exp_le(n2, e2, n1, e1)
        return True
    else:
        if not s2:
            return _num_exp_le(n1, e1, n2, e2)
        else:
            if n2 == 0:
                return n1 == 0
            return False


def min_float(a, b):
    return a if le_float(a, b) else b


def max_float(a, b):
    return b if le_float(a, b) else a


def _badd(s1, s2):
    return (not s1) != (not s2)  # xor


def mul_float_eq(a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    s = _badd(s1, s2)
    n = n1 * n2
    e = e1 + e2 - MIN_EXP
    if e < 0:
        raise F200Error("mul_float_eq: underflow")
    return (s, n, e)


def mul_float_lo(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if n1 == 0 or n2 == 0:
        return F0
    s = _badd(s1, s2)
    n_ = n1 * n2
    if s1 == s2:
        n, e_ = lo_nat(pp, n_)
    else:
        n, e_ = hi_nat(pp, n_)
    e = e1 + e2 + e_ - MIN_EXP
    if e < 0:
        raise F200Error("mul_float_lo: underflow")
    return (s, n, e)


def mul_float_hi(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if n1 == 0 or n2 == 0:
        return F0
    s = _badd(s1, s2)
    n_ = n1 * n2
    if s1 == s2:
        n, e_ = hi_nat(pp, n_)
    else:
        n, e_ = lo_nat(pp, n_)
    e = e1 + e2 + e_ - MIN_EXP
    if e < 0:
        raise F200Error("mul_float_hi: underflow")
    return (s, n, e)


def div_float_lo(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if n1 == 0:
        return F0
    s = _badd(s1, s2)
    k = 2 * pp
    nn1 = denormalize(n1, k)
    n_ = nn1 // n2
    if s1 == s2:
        n, e_ = lo_nat(pp, n_)
    else:
        n, e_ = hi_lt_nat(pp, n_)
    e = MIN_EXP + e_ + e1 - e2 - k
    if e < 0:
        raise F200Error("div_float_lo: underflow")
    return (s, n, e)


def div_float_hi(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if n1 == 0:
        return F0
    s = _badd(s1, s2)
    k = 2 * pp
    nn1 = denormalize(n1, k)
    n_ = nn1 // n2
    if s1 == s2:
        n, e_ = hi_lt_nat(pp, n_)
    else:
        n, e_ = lo_nat(pp, n_)
    e = MIN_EXP + e_ + e1 - e2 - k
    if e < 0:
        raise F200Error("div_float_hi: underflow")
    return (s, n, e)


def inv_float_lo(pp, x):
    return div_float_lo(pp, F1, x)


def inv_float_hi(pp, x):
    return div_float_hi(pp, F1, x)


def add_float_lo(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if s1 == s2:
        n_, e_ = _num_exp_add(n1, e1, n2, e2)
        if s1:
            n, e__ = hi_nat(pp, n_)
        else:
            n, e__ = lo_nat(pp, n_)
        return (s1, n, e_ + e__)
    else:
        if s1:
            (n_, e_), flag = _num_exp_sub(n2, e2, n1, e1)
            if flag:
                n, e__ = lo_nat(pp, n_)
                return (False, n, e_ + e__)
            else:
                n, e__ = hi_nat(pp, n_)
                return (True, n, e_ + e__)
        else:
            (n_, e_), flag = _num_exp_sub(n1, e1, n2, e2)
            if flag:
                n, e__ = lo_nat(pp, n_)
                return (False, n, e_ + e__)
            else:
                n, e__ = hi_nat(pp, n_)
                return (True, n, e_ + e__)


def add_float_hi(pp, a, b):
    s1, n1, e1 = a
    s2, n2, e2 = b
    if s1 == s2:
        n_, e_ = _num_exp_add(n1, e1, n2, e2)
        if s1:
            n, e__ = lo_nat(pp, n_)
        else:
            n, e__ = hi_nat(pp, n_)
        return (s1, n, e_ + e__)
    else:
        if s1:
            (n_, e_), flag = _num_exp_sub(n2, e2, n1, e1)
            if flag:
                n, e__ = hi_nat(pp, n_)
                return (False, n, e_ + e__)
            else:
                n, e__ = lo_nat(pp, n_)
                return (True, n, e_ + e__)
        else:
            (n_, e_), flag = _num_exp_sub(n1, e1, n2, e2)
            if flag:
                n, e__ = hi_nat(pp, n_)
                return (False, n, e_ + e__)
            else:
                n, e__ = lo_nat(pp, n_)
                return (True, n, e_ + e__)


def sub_float_lo(pp, a, b):
    return add_float_lo(pp, a, neg_float(b))


def sub_float_hi(pp, a, b):
    return add_float_hi(pp, a, neg_float(b))


def _isqrt(n):
    if n < 0:
        raise F200Error("isqrt negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x if x * x <= n else x - 1
        x = y


def sqrt_float_lo(pp, f):
    s, n1, e1 = f
    if s:
        raise F200Error("sqrt_float_lo: negative argument")
    if e1 & 1 == 1:
        return sqrt_float_lo(pp, (s, denormalize(n1, 1), e1 - 1))
    p2 = pp * 2
    f1p = denormalize(n1, p2)
    f1 = _isqrt(f1p)
    n, e_ = lo_nat(pp, f1)
    e = ((e1 + MIN_EXP) >> 1) + e_ - pp
    if e < 0:
        raise F200Error("sqrt_float_lo: underflow")
    return (s, n, e)


def sqrt_float_hi(pp, f):
    s, n1, e1 = f
    if s:
        raise F200Error("sqrt_float_hi: negative argument")
    if e1 & 1 == 1:
        return sqrt_float_hi(pp, (s, denormalize(n1, 1), e1 - 1))
    p2 = pp * 2
    x = denormalize(n1, p2)
    f1p = _isqrt(x)
    if f1p * f1p == x:
        cand = f1p
    else:
        cand = f1p + 1
    n, e_ = hi_nat(pp, cand)
    e = ((e1 + MIN_EXP) >> 1) + e_ - pp
    if e < 0:
        raise F200Error("sqrt_float_hi: underflow")
    return (s, n, e)


def _pow_pos_hi(pp, n, x):
    if n == 0:
        return F1
    if n == 1:
        return x
    if n == 2:
        return mul_float_hi(pp, x, x)
    if n & 1 == 0:
        t = _pow_pos_hi(pp, n >> 1, x)
        return mul_float_hi(pp, t, t)
    else:
        t = _pow_pos_hi(pp, n - 1, x)
        return mul_float_hi(pp, x, t)


def _pow_pos_lo(pp, n, x):
    if n == 0:
        return F1
    if n == 1:
        return x
    if n == 2:
        return mul_float_lo(pp, x, x)
    if n & 1 == 0:
        t = _pow_pos_lo(pp, n >> 1, x)
        return mul_float_lo(pp, t, t)
    else:
        t = _pow_pos_lo(pp, n - 1, x)
        return mul_float_lo(pp, x, t)


def pow_float_hi(pp, n, x):
    if n == 0:
        return F1
    if n == 1:
        return x
    if n == 2:
        return mul_float_hi(pp, x, x)
    assert n > 2
    if not x[0]:
        return _pow_pos_hi(pp, n, x)
    else:
        xp = abs_float(x)
        if n & 1 == 0:
            return _pow_pos_hi(pp, n, xp)
        else:
            return neg_float(_pow_pos_lo(pp, n, xp))


def pow_float_lo(pp, n, x):
    if n == 0:
        return F1
    if n == 1:
        return x
    if n == 2:
        return mul_float_lo(pp, x, x)
    assert n > 2
    if not x[0]:
        return _pow_pos_lo(pp, n, x)
    else:
        xp = abs_float(x)
        if n & 1 == 0:
            return _pow_pos_lo(pp, n, xp)
        else:
            return neg_float(_pow_pos_hi(pp, n, xp))


def to_rational(f):
    from fractions import Fraction
    s, n, e = f
    v = Fraction(n) * (Fraction(BASE) ** (e - MIN_EXP))
    return -v if s else v


def show(f):
    from fractions import Fraction
    v = to_rational(f)
    return f"{'-' if f[0] else ''}{f[1]}*200^{f[2]-MIN_EXP} ({float(v):.17g})"


# ----------------------------------------------------------------------
# intervals (informal_interval.hl)
# ----------------------------------------------------------------------

def mk_interval(lo, hi):
    if lt_float(hi, lo):
        raise F200Error("mk_interval: hi < lo")
    return (lo, hi)


def num_interval(n):
    f = float_const(n)
    return (f, f)


def small_num_interval(n):
    return num_interval(n)


ZERO_I = num_interval(0)
ONE_I = num_interval(1)
TWO_I = num_interval(2)


def neg_interval(i):
    lo, hi = i
    return (neg_float(hi), neg_float(lo))


def iabs_interval(i):
    lo, hi = i
    return max_float(hi, neg_float(lo))


def abs_interval(i):
    return (iabs_interval(i), iabs_interval(i))


def round_interval(pp, i):
    lo, hi = i
    return (lo_float(pp, lo), hi_float(pp, hi))


def add_interval(pp, a, b):
    return (add_float_lo(pp, a[0], b[0]), add_float_hi(pp, a[1], b[1]))


def sub_interval(pp, a, b):
    return (sub_float_lo(pp, a[0], b[1]), sub_float_hi(pp, a[1], b[0]))


def sqrt_interval(pp, i):
    lo, hi = i
    if lo[0]:
        raise F200Error("sqrt_interval: negative lower bound")
    return (sqrt_float_lo(pp, lo), sqrt_float_hi(pp, hi))


def mul_interval(pp, a, b):
    l_lo, l_hi = a
    r_lo, r_hi = b
    s1, s2 = l_lo[0], l_hi[0]
    s3, s4 = r_lo[0], r_hi[0]
    if s1 != s2 and not s1:
        return ZERO_I
    if s3 != s4 and not s3:
        return ZERO_I
    if s1 != s2 and s3 != s4:
        lo1 = mul_float_lo(pp, l_lo, r_hi)
        lo2 = mul_float_lo(pp, l_hi, r_lo)
        hi1 = mul_float_hi(pp, l_lo, r_lo)
        hi2 = mul_float_hi(pp, l_hi, r_hi)
        return (min_float(lo1, lo2), max_float(hi1, hi2))
    else:
        if s1 != s2:
            if not s3:
                lo1, lo2, hi1, hi2 = l_lo, r_hi, l_hi, r_hi
            else:
                lo1, lo2, hi1, hi2 = l_hi, r_lo, l_lo, r_lo
        else:
            if s3 != s4:
                if not s1:
                    lo1, lo2, hi1, hi2 = l_hi, r_lo, l_hi, r_hi
                else:
                    lo1, lo2, hi1, hi2 = l_lo, r_hi, l_lo, r_lo
            else:
                if not s1:
                    if not s3:
                        lo1, lo2, hi1, hi2 = l_lo, r_lo, l_hi, r_hi
                    else:
                        lo1, lo2, hi1, hi2 = l_hi, r_lo, l_lo, r_hi
                else:
                    if not s3:
                        lo1, lo2, hi1, hi2 = l_lo, r_hi, l_hi, r_lo
                    else:
                        lo1, lo2, hi1, hi2 = l_hi, r_hi, l_lo, r_lo
        return (mul_float_lo(pp, lo1, lo2), mul_float_hi(pp, hi1, hi2))


def div_interval(pp, a, b):
    l_lo, l_hi = a
    r_lo, r_hi = b
    s1, s2 = l_lo[0], l_hi[0]
    s3, s4 = r_lo[0], r_hi[0]
    if s1 != s2 and not s1:
        return ZERO_I
    if s3 != s4:
        raise F200Error("div_interval: division by an interval containing 0")
    if s1 == s2:
        if not s1:
            if not s3:
                lo1, lo2, hi1, hi2 = l_lo, r_hi, l_hi, r_lo
            else:
                lo1, lo2, hi1, hi2 = l_hi, r_hi, l_lo, r_lo
        else:
            if not s3:
                lo1, lo2, hi1, hi2 = l_lo, r_lo, l_hi, r_hi
            else:
                lo1, lo2, hi1, hi2 = l_hi, r_lo, l_lo, r_hi
    else:
        if not s3:
            lo1, lo2, hi1, hi2 = l_lo, r_lo, l_hi, r_lo
        else:
            lo1, lo2, hi1, hi2 = l_hi, r_hi, l_lo, r_hi
    return (div_float_lo(pp, lo1, lo2), div_float_hi(pp, hi1, hi2))


def inv_interval(pp, i):
    return div_interval(pp, ONE_I, i)


def pow_interval(pp, n, i):
    def rec(k):
        if k <= 0:
            return ONE_I
        if k == 1:
            return i
        i2 = rec(k - 1)
        return mul_interval(pp, i, i2)
    return rec(n)


def le_interval(x, i):
    return le_float(x, i[0])


def compare_interval(x, i):
    if le_float(x, i[0]):
        return -1
    if le_float(i[1], x):
        return 1
    return 0


# ----------------------------------------------------------------------
# atn / acs / asn / pi  (informal_atn.hl, informal_matan.hl)
# ----------------------------------------------------------------------

def _poly_f_interval(pp, coeffs, x):
    """coeffs[0] + x*(coeffs[1] + x*(...)) ; right-nested."""
    if not coeffs:
        raise F200Error("poly_f_interval: empty")
    first = coeffs[0]
    if len(coeffs) == 1:
        return first
    r = _poly_f_interval(pp, coeffs[1:], x)
    return add_interval(pp, first, mul_interval(pp, x, r))


def _poly_f_odd_interval(pp, coeffs, x):
    xx = mul_interval(pp, x, x)
    even = _poly_f_interval(pp, coeffs, xx)
    return mul_interval(pp, x, even)


def _halfatn_interval(pp, x):
    xx = mul_interval(pp, x, x)
    one_xx = add_interval(pp, ONE_I, xx)
    s = sqrt_interval(pp, one_xx)
    one_s = add_interval(pp, s, ONE_I)
    return div_interval(pp, x, one_s)


def _halfatn4_interval(pp, x):
    return _halfatn_interval(pp, _halfatn_interval(pp, _halfatn_interval(pp, _halfatn_interval(pp, x))))


def _atn_sum_interval(pp, coeffs, x):
    h4 = _halfatn4_interval(pp, x)
    poly = _poly_f_odd_interval(pp, coeffs, h4)
    return mul_interval(pp, small_num_interval(16), poly)


def _atn0_interval(pp, coeffs, eps, x):
    s = _atn_sum_interval(pp, coeffs, x)
    a, b = s
    d = eps[0]
    hi = add_float_hi(pp, b, d)
    lo = sub_float_lo(pp, a, d)
    return mk_interval(lo, hi)


def _compute_eps1(pp, n):
    pw = pow_interval(pp, 6 * n + 5, TWO_I)
    return inv_interval(pp, pw)


def _mk_atn_co_table(pp, n):
    out = []
    for k in range(n + 1):
        s = ONE_I if (k & 1) == 0 else neg_interval(ONE_I)
        r = small_num_interval(2 * k + 1)
        out.append(div_interval(pp, s, r))
    return out


def _n_of_p(pp):
    import math
    x = ((pp + 1) * math.log(BASE) / math.log(2.0) - 5.0) / 6.0
    n = int(math.ceil(x))
    return n if n >= 1 else 1


ATN_CO_ARRAY = [_mk_atn_co_table(i + 1, _n_of_p(i)) for i in range(21)]
EPS1_ARRAY = [_compute_eps1(i + 1, _n_of_p(i)) for i in range(21)]


def atn_interval(pp, x):
    return _atn0_interval(pp, ATN_CO_ARRAY[pp], EPS1_ARRAY[pp], x)


_PI_FLOAT = None
_PI2_FLOAT = None
PI_APPROX = None
PI2_APPROX = None


def _init_pi():
    global _PI_FLOAT, _PI2_FLOAT, PI_APPROX, PI2_APPROX
    if _PI_FLOAT is not None:
        return
    pp = 20
    x = ONE_I
    r1 = atn_interval(pp, x)
    r2 = mul_interval(pp, small_num_interval(4), r1)
    float_pi = r2
    float_pi2 = div_interval(pp, float_pi, TWO_I)
    pi_int0 = small_num_interval(0)
    PI_APPROX = [pi_int0] + [round_interval(i, float_pi) for i in range(1, 19)]
    PI2_APPROX = [pi_int0] + [round_interval(i, float_pi2) for i in range(1, 19)]
    _PI_FLOAT = float_pi
    _PI2_FLOAT = float_pi2


_init_pi()


def pi_approx(pp):
    _init_pi()
    return PI_APPROX[pp]


def acs_interval(pp, x):
    _init_pi()
    int1 = sub_interval(pp, ONE_I, mul_interval(pp, x, x))
    int2 = div_interval(pp, x, sqrt_interval(pp, int1))
    acs_int = _atn0_interval(pp, ATN_CO_ARRAY[pp], EPS1_ARRAY[pp], int2)
    return sub_interval(pp, PI2_APPROX[pp + 1], acs_int)


def asn_interval(pp, x):
    int1 = sub_interval(pp, ONE_I, mul_interval(pp, x, x))
    int2 = div_interval(pp, x, sqrt_interval(pp, int1))
    return _atn0_interval(pp, ATN_CO_ARRAY[pp], EPS1_ARRAY[pp], int2)


# matan (informal_matan.hl)

def _mk_float_interval_decimal(pp, num, den):
    """decimal #num/den with integer num, den (HOL DECIMAL num den)."""
    n_int = num_interval(num)
    d_int = num_interval(den)
    return div_interval(pp, n_int, d_int)


INTERVAL_NEG_02 = neg_interval(_mk_float_interval_decimal(10, 2, 10))
INTERVAL_09 = _mk_float_interval_decimal(10, 9, 10)
INTERVAL_1e8 = _mk_float_interval_decimal(10, 1, 100000000)
FLOAT_1e8 = INTERVAL_1e8[0]


def matan_interval(pp, x):
    fseven = float_const(7)
    fone = F1
    lo, hi = x
    flag = le_float(lo, FLOAT_1e8)
    if flag:
        u = iabs_interval(x)
        if not le_interval(u, INTERVAL_09):
            raise F200Error("matan_interval: the argument is out of range")
        s = add_interval(pp,
                         sub_interval(pp, ONE_I, div_interval(pp, x, small_num_interval(3))),
                         div_interval(pp, mul_interval(pp, x, x), small_num_interval(5)))
        u3 = mul_float_hi(pp, u, mul_float_hi(pp, u, u))
        r1 = sub_float_lo(pp, fone, u)
        r2 = mul_float_lo(pp, fseven, r1)
        err = div_float_hi(pp, u3, r2)
        a, b = s
        low = sub_float_lo(pp, a, err)
        high = add_float_hi(pp, b, err)
        return mk_interval(low, high)
    else:
        r = sqrt_interval(pp, x)
        r2 = atn_interval(pp, r)
        return div_interval(pp, r2, r)


def dmatan_interval(pp, x):
    fone = F1
    ftwo = F2
    lo, hi = x
    if le_float(lo, FLOAT_1e8):
        u = iabs_interval(x)
        if not le_interval(u, INTERVAL_09):
            raise F200Error("dmatan_interval: the argument is out of range")
        s = sub_interval(pp,
                         mul_interval(pp, TWO_I, div_interval(pp, x, small_num_interval(5))),
                         div_interval(pp, ONE_I, small_num_interval(3)))
        u2 = mul_float_hi(pp, u, u)
        r1 = sub_float_lo(pp, fone, u)
        r2 = mul_float_lo(pp, ftwo, r1)
        err = div_float_hi(pp, u2, r2)
        a, b = s
        low = sub_float_lo(pp, a, err)
        high = add_float_hi(pp, b, err)
        return mk_interval(low, high)
    else:
        r = sqrt_interval(pp, x)
        two_x = mul_interval(pp, TWO_I, x)
        s1 = inv_interval(pp, mul_interval(pp, two_x, add_interval(pp, x, ONE_I)))
        s2 = div_interval(pp, atn_interval(pp, r), mul_interval(pp, two_x, r))
        return sub_interval(pp, s1, s2)


DDM_V = _mk_float_interval_decimal(20, 65, 100)
DDM_VS = [small_num_interval(1)] + [round_interval(i, DDM_V) for i in range(1, 20)]


def ddmatan_interval(pp, x):
    lo, _hi = x
    flag = le_float(INTERVAL_NEG_02[1], lo)
    if not flag:
        raise F200Error("ddmatan_interval: the argument is out of range")
    v = DDM_VS[pp]
    b = v[1]
    return (neg_float(b), b)


# named-constant table (interval_constants): filled by register_constant.
CONSTANT_TABLE = {}


def register_constant(name, lo_r, hi_r, pp=20):
    """add_constant_interval: interval at precision 20, then round per-pp."""
    base = (lo_r, hi_r)
    arr = [round_interval(1 if i == 0 else i, base) for i in range(20)]
    CONSTANT_TABLE[name] = arr
