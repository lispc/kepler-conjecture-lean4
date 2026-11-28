"""Expression AST, flyspeck unfolding, poly normalization (REAL_POLY_CONV shape),
symbolic partial derivatives, interval-fun construction, and CSE
(find_and_replace_all) — replica of azure formal_ineqs informal path.

AST node forms:
  ('add',a,b) ('sub',a,b) ('mul',a,b) ('neg',a) ('pow',a,k)
  ('sqrt',a) ('inv',a) ('atn',a) ('acs',a) ('matan',a)
  ('var',i) 1-based ; ('num',int) ; ('dec',num,den) ; ('pi',)
Interval funs (post eval_constants):
  ('ref',i) ('var',i) ('const',iv) ('powf',k,f) ('unf',op,f) ('binf',op,f,g)
"""

from fractions import Fraction
import f200 as F

# ----------------------------------------------------------------------
# structural variable order: OCaml polymorphic compare on HOL numerals.
# Numeral term: 0 -> Const "ZERO"; n even -> Comb(Const BIT0, t(n/2));
#               n odd  -> Comb(Const BIT1, t((n-1)/2))
# Const vs Comb: Const < Comb.  Const: string compare.  Comb(a,b): a then b.
# ----------------------------------------------------------------------

_ZERO = (0,)
_BIT0 = 1
_BIT1 = 2
_COMB = 3


def _numeral_tm(n):
    if n == 0:
        return _ZERO
    if n % 2 == 0:
        return (_COMB, _BIT0, _numeral_tm(n // 2))
    return (_COMB, _BIT1, _numeral_tm((n - 1) // 2))


_NUMERAL_TM_CACHE = {}


def numeral_tm(n):
    t = _NUMERAL_TM_CACHE.get(n)
    if t is None:
        t = _numeral_tm(n)
        _NUMERAL_TM_CACHE[n] = t
    return t


def _ocaml_cmp(a, b):
    """polymorphic compare on our numeral-term encoding: -1/0/1."""
    if a == b:
        return 0
    ka = a[0]
    kb = b[0]
    if ka != kb:
        return -1 if ka < kb else 1
    # both Const (0) handled by ==; both Comb:
    c = _ocaml_cmp(a[1], b[1])
    if c != 0:
        return c
    return _ocaml_cmp(a[2], b[2])


# structural ascending order of var indices 1..6 by numeral term compare
STRUCT_ORDER = sorted(range(1, 7), key=lambda i: (0, numeral_tm(i)))
STRUCT_RANK = {v: r for r, v in enumerate(STRUCT_ORDER)}


def variable_order(x, y):
    """HOL variable_order = OCaml (<) on terms x$i vs x$j -> structural on i,j."""
    return STRUCT_RANK[x] < STRUCT_RANK[y]


# ----------------------------------------------------------------------
# AST constructors (shared subterms)
# ----------------------------------------------------------------------

def V(i):
    return ('var', i)


def N(n):
    return ('num', n)


def D(n, d):
    return ('dec', n, d)


def _mk(op, *args):
    return (op,) + args


# ----------------------------------------------------------------------
# flyspeck definitions (azure/flyspeck-nat/definitions.hl), unfolded with
# real_div rewritten to mul+inv.  All in x1..x6 (1-based var indices).
# ----------------------------------------------------------------------

def delta(args):
    x1, x2, x3, x4, x5, x6 = args

    def s(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('add', r, t)
        return r

    def m(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('mul', r, t)
        return r

    return s(
        m(x1, x4, s(('neg', x1), x2, x3, ('neg', x4), x5, x6)),
        m(x2, x5, s(x1, ('neg', x2), x3, x4, ('neg', x5), x6)),
        m(x3, x6, s(x1, x2, ('neg', x3), x4, x5, ('neg', x6))),
        ('neg', m(x2, x3, x4)),
        ('neg', m(x1, x3, x5)),
        ('neg', m(x1, x2, x6)),
        ('neg', m(x4, x5, x6)),
    )


def delta4(args):
    x1, x2, x3, x4, x5, x6 = args

    def s(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('add', r, t)
        return r

    def m(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('mul', r, t)
        return r

    return s(
        ('neg', m(x2, x3)),
        ('neg', m(x1, x4)),
        m(x2, x5),
        m(x3, x6),
        ('neg', m(x5, x6)),
        m(x1, s(('neg', x1), x2, x3, ('neg', x4), x5, x6)),
    )


def rho(args):
    x1, x2, x3, x4, x5, x6 = args

    def s(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('add', r, t)
        return r

    def m(*ts):
        r = ts[0]
        for t in ts[1:]:
            r = ('mul', r, t)
        return r

    return s(
        ('neg', m(x1, x1, x4, x4)),
        ('neg', m(x2, x2, x5, x5)),
        ('neg', m(x3, x3, x6, x6)),
        m(N(2), x1, x2, x4, x5),
        m(N(2), x1, x3, x4, x6),
        m(N(2), x2, x3, x5, x6),
    )


XS = (V(1), V(2), V(3), V(4), V(5), V(6))
DELTA = delta(XS)
RHO = rho(XS)

# rotations of definitions.hl:50-59
ROT2 = (XS[1], XS[2], XS[0], XS[4], XS[5], XS[3])
ROT3 = (XS[2], XS[0], XS[1], XS[5], XS[3], XS[4])
ROT4 = (XS[3], XS[1], XS[5], XS[0], XS[4], XS[2])
ROT5 = (XS[4], XS[2], XS[3], XS[1], XS[5], XS[0])
ROT6 = (XS[5], XS[0], XS[4], XS[2], XS[3], XS[1])
D4_1 = delta4(XS)
D4_2 = delta4(ROT2)
D4_3 = delta4(ROT3)
D4_4 = delta4(ROT4)
D4_5 = delta4(ROT5)
D4_6 = delta4(ROT6)

# constants (folded by eval_constants at pp0)
PI = ('pi',)
SOL0 = ('sub', ('mul', N(3), ('acs', ('mul', N(1), ('inv', N(3))))), PI)
CONST1 = ('mul', SOL0, ('inv', PI))
SQRT8 = ('sqrt', N(8))
MM1 = ('mul', ('mul', SOL0, SQRT8), ('inv', ('sub', ('mul', N(4), PI), ('mul', N(20), SOL0))))
TAU0 = ('sub', ('mul', N(4), PI), ('mul', N(20), SOL0))
MM2 = ('mul', ('mul', ('sub', ('mul', N(6), SOL0), PI), ('sqrt', N(2))), ('inv', ('mul', N(6), TAU0)))

# K = &1 / (&4*pi + &20*pi*--const1)  (real_div -> * inv)
KDEN = ('add', ('mul', N(4), PI), ('mul', N(20), ('mul', PI, ('neg', CONST1))))
K = ('mul', N(1), ('inv', KDEN))
INV2 = ('mul', N(1), ('inv', D(2, 1)))          # &1 / #2.0
NEG_INV2 = ('neg', INV2)                        # --(&1 / #2.0)
PI_INV = ('mul', N(1), ('inv', PI))             # &1 / pi


def gchi(y):
    mmp = ('mul', MM2, PI_INV)  # mm2/pi
    return ('add',
            ('sub',
             ('mul', ('mul', N(4), MM1), PI_INV),
             ('mul', ('mul', N(504), mmp), ('inv', N(13)))),
            ('mul', ('mul', ('mul', N(200), y), mmp), ('inv', N(13))))


def dih(d4, xi):
    """pi/2 + atn((--d4)/sqrt(&4*xi*delta)) with real_div -> * inv."""
    arg = ('mul', ('neg', d4), ('inv', ('sqrt', ('mul', ('mul', N(4), xi), DELTA))))
    return ('add', ('mul', PI, ('inv', N(2))), ('atn', arg))


DIH1 = dih(D4_1, V(1))
DIH2 = dih(D4_2, V(2))
DIH3 = dih(D4_3, V(3))
DIH4 = dih(D4_4, V(4))
DIH5 = dih(D4_5, V(5))
DIH6 = dih(D4_6, V(6))

VOL = ('mul', ('sqrt', DELTA), ('inv', N(12)))
RAD2 = ('mul', RHO, ('inv', ('mul', DELTA, N(4))))

T1 = ('mul', N(1), D(57, 10000))                      # unit6 * #0.0057
T2 = ('mul', VOL, NEG_INV2)
T3 = ('mul', ('mul', ('mul', ('mul', ('mul', ('mul', N(1), N(8)), PI), CONST1), SQRT8), K), NEG_INV2)
T4 = ('mul', ('mul', gchi(('sqrt', V(1))), DIH1), INV2)
T5 = ('mul', ('mul', gchi(('sqrt', V(2))), DIH2), INV2)
T6 = ('mul', ('mul', gchi(('sqrt', V(3))), DIH3), INV2)
T7 = ('mul', ('mul', ('mul', ('mul', ('mul', ('mul', DIH4, N(4)), PI), CONST1), SQRT8), K),
      ('mul', PI_INV, INV2))
T8 = ('mul', ('mul', gchi(('sqrt', V(5))), DIH5), INV2)
T9 = ('mul', ('mul', gchi(('sqrt', V(6))), DIH6), INV2)

def _chain_add(ts):
    r = ts[0]
    for t in ts[1:]:
        r = ('add', r, t)
    return r


F1 = _chain_add([T1, T2, T3, T4, T5, T6, T7, T8, T9])
F2 = ('add', ('mul', N(1), N(2)), ('mul', RAD2, ('neg', N(1))))


def is_poly(tm):
    op = tm[0]
    if op in ('num', 'dec', 'var', 'pi'):
        # constant with no free variables (pi is a named constant) -> poly
        return True
    if op in ('add', 'sub', 'mul'):
        return is_poly(tm[1]) and is_poly(tm[2])
    if op == 'neg':
        return is_poly(tm[1])
    if op == 'pow':
        return is_poly(tm[1])
    return False


# ----------------------------------------------------------------------
# polynomial canonicalization matching HOL REAL_POLY_CONV output shape
# ----------------------------------------------------------------------

def _mono_key(ve):
    v, e = ve
    if v == 'pi':
        return (-1, 0)
    return (STRUCT_RANK[v], 0)


def _poly_of(tm):
    """convert poly AST to dict {monomial: Fraction coeff};
    monomial = tuple of (var, exp) sorted with 'pi' (alien const) first;
    vars in STRUCT ascending order."""
    op = tm[0]
    if op == 'num':
        return {(): Fraction(tm[1])}
    if op == 'dec':
        return {(): Fraction(tm[1], tm[2])}
    if op == 'pi':
        return {(('pi', 1),): Fraction(1)}
    if op == 'var':
        return {((tm[1], 1),): Fraction(1)}
    if op == 'neg':
        return {m: -c for m, c in _poly_of(tm[1]).items()}
    if op in ('add', 'sub'):
        a = _poly_of(tm[1])
        b = _poly_of(tm[2])
        sgn = 1 if op == 'add' else -1
        out = dict(a)
        for m, c in b.items():
            out[m] = out.get(m, Fraction(0)) + sgn * c
        return {m: c for m, c in out.items() if c != 0}
    if op == 'mul':
        a = _poly_of(tm[1])
        b = _poly_of(tm[2])
        out = {}
        for m1, c1 in a.items():
            for m2, c2 in b.items():
                d = {}
                for v, e in m1:
                    d[v] = d.get(v, 0) + e
                for v, e in m2:
                    d[v] = d.get(v, 0) + e
                mono = tuple(sorted(((v, e) for v, e in d.items() if e > 0),
                                    key=_mono_key))
                out[mono] = out.get(mono, Fraction(0)) + c1 * c2
        return {m: c for m, c in out.items() if c != 0}
    if op == 'pow':
        base = _poly_of(tm[1])
        k = tm[2]
        out = {(): Fraction(1)}
        for _ in range(k):
            nxt = {}
            for m1, c1 in out.items():
                for m2, c2 in base.items():
                    d = {}
                    for v, e in m1:
                        d[v] = d.get(v, 0) + e
                    for v, e in m2:
                        d[v] = d.get(v, 0) + e
                    mono = tuple(sorted(((v, e) for v, e in d.items() if e > 0),
                                        key=_mono_key))
                    nxt[mono] = nxt.get(mono, Fraction(0)) + c1 * c2
            out = nxt
        return {m: c for m, c in out.items() if c != 0}
    raise ValueError(f"not a poly node: {op}")


def _morder(m1, m2):
    """morder of monomials (as in normalizer.ml): deg desc, then lexorder.
    m = tuple of (var,exp), 'pi' sorts before x$i (OCaml Const < Var).
    Returns -1/0/1; the sum is rendered in DESCENDING morder."""
    deg1 = sum(e for _, e in m1)
    deg2 = sum(e for _, e in m2)
    if deg1 < deg2:
        return -1
    if deg1 > deg2:
        return 1
    for (x1, n1), (x2, n2) in zip(m1, m2):
        r1 = _mono_key((x1, n1))[0]
        r2 = _mono_key((x2, n2))[0]
        if r1 < r2:
            return 1
        if r1 > r2:
            return -1
        if n1 < n2:
            return -1
        if n2 < n1:
            return 1
    if len(m1) < len(m2):
        return 1
    if len(m1) > len(m2):
        return -1
    return 0


def _render_monomial(mono, coeff):
    """AST for coeff * monomial in HOL shape: left-assoc mul, coeff first,
    vars ascending structural, exponents>=2 as pow."""
    if not mono:
        return _render_coeff(coeff)
    factors = []
    if coeff != 1:
        factors.append(_render_coeff(coeff))
    for v, e in mono:
        if v == 'pi':
            if e != 1:
                raise ValueError("pi power > 1 cannot occur")
            factors.append(('pi',))
        elif e == 1:
            factors.append(V(v))
        else:
            factors.append(('pow', V(v), e))
    if not factors:
        return N(1)
    r = factors[0]
    for fct in factors[1:]:
        r = ('mul', r, fct)
    return r


def _render_coeff(c):
    if c >= 0:
        return ('num', int(c))
    return ('neg', ('num', int(-c)))


def poly_normalize(tm):
    """REAL_POLY_CONV shape: canonical sum, descending morder, right-assoc."""
    p = _poly_of(tm)
    if not p:
        return N(0)
    monos = sorted(p.items(), key=lambda kv: _CmpKey(kv[0]))
    terms = [_render_monomial(m, c) for m, c in monos]
    if len(terms) == 1:
        return terms[0]
    r = terms[-1]
    for t in reversed(terms[:-1]):
        r = ('add', t, r)
    return r


class _CmpKey:
    """sort key: descending morder (python sorted ascending => invert)."""

    def __init__(self, mono):
        self.mono = mono

    def __lt__(self, other):
        return _morder(self.mono, other.mono) > 0


# ----------------------------------------------------------------------
# symbolic partial derivatives (raw shapes are fine; we normalize after)
# ----------------------------------------------------------------------

def diff_raw(tm, i):
    op = tm[0]
    if op in ('num', 'dec', 'pi'):
        return N(0)
    if op == 'var':
        return N(1 if tm[1] == i else 0)
    if op == 'neg':
        return ('neg', diff_raw(tm[1], i))
    if op == 'add':
        return ('add', diff_raw(tm[1], i), diff_raw(tm[2], i))
    if op == 'sub':
        return ('sub', diff_raw(tm[1], i), diff_raw(tm[2], i))
    if op == 'mul':
        return ('add', ('mul', diff_raw(tm[1], i), tm[2]),
                ('mul', tm[1], diff_raw(tm[2], i)))
    if op == 'pow':
        k = tm[2]
        if k == 1:
            return diff_raw(tm[1], i)
        return ('mul', ('mul', N(k), ('pow', tm[1], k - 1)), diff_raw(tm[1], i))
    raise ValueError(f"diff_raw: non-poly node {op}")


def gen_partial_poly(tm, i):
    """gen_partial_poly: normalize( diff(raw) )."""
    return poly_normalize(diff_raw(tm, i))


# ----------------------------------------------------------------------
# interval functions: build (build_interval_fun) + eval_constants
# ----------------------------------------------------------------------

NAMED_CONST_EPS = {}


def build_ifun(tm):
    op = tm[0]
    if op == 'num':
        return ('const', F.num_interval(tm[1]))
    if op == 'dec':
        return ('dec', (tm[1], tm[2]))
    if op == 'pi':
        return ('named', 'pi')
    if op == 'named':
        return ('named', tm[1])
    if op == 'var':
        return ('var', tm[1])
    if op == 'pow':
        return ('powf', tm[2], build_ifun(tm[1]))
    if op in ('sqrt', 'inv', 'atn', 'acs', 'matan', 'neg'):
        return ('unf', op, build_ifun(tm[1]))
    if op in ('add', 'sub', 'mul'):
        return ('binf', op, build_ifun(tm[1]), build_ifun(tm[2]))
    raise ValueError(op)


def eval_constants(pp0, f):
    op = f[0]
    if op == 'dec':
        n, d = f[1]
        return ('const', F.div_interval(pp0, F.num_interval(n), F.num_interval(d)))
    if op == 'named':
        return ('const', F.CONSTANT_TABLE[f[1]][pp0])
    if op == 'const' or op == 'var' or op == 'ref':
        return f
    if op == 'powf':
        f1 = eval_constants(pp0, f[2])
        if f1[0] == 'const':
            return ('const', F.pow_interval(pp0, f[1], f1[1]))
        return ('powf', f[1], f1)
    if op == 'unf':
        f1 = eval_constants(pp0, f[2])
        if f1[0] == 'const':
            return ('const', _unary_interval(pp0, f[1], f1[1]))
        return ('unf', f[1], f1)
    if op == 'binf':
        f1 = eval_constants(pp0, f[2])
        f2 = eval_constants(pp0, f[3])
        if f1[0] == 'const' and f2[0] == 'const':
            return ('const', _binary_interval(pp0, f[1], f1[1], f2[1]))
        return ('binf', f[1], f1, f2)
    raise ValueError(op)


def _unary_interval(pp, op, iv):
    if op == 'neg':
        return F.neg_interval(iv)
    if op == 'inv':
        return F.inv_interval(pp, iv)
    if op == 'sqrt':
        return F.sqrt_interval(pp, iv)
    if op == 'atn':
        return F.atn_interval(pp, iv)
    if op == 'acs':
        return F.acs_interval(pp, iv)
    if op == 'matan':
        return F.matan_interval(pp, iv)
    raise ValueError(op)


def _binary_interval(pp, op, a, b):
    if op == 'add':
        return F.add_interval(pp, a, b)
    if op == 'sub':
        return F.sub_interval(pp, a, b)
    if op == 'mul':
        return F.mul_interval(pp, a, b)
    raise ValueError(op)


# ----------------------------------------------------------------------
# CSE: find_and_replace_all  (informal_eval_interval.hl:192-248)
# ----------------------------------------------------------------------

def eq_ifun(a, b):
    if a[0] != b[0]:
        return False
    op = a[0]
    if op in ('ref', 'var'):
        return a[1] == b[1]
    if op == 'const':
        return a[1] == b[1]
    if op == 'dec':
        return a[1] == b[1]
    if op == 'named':
        return a[1] == b[1]
    if op == 'powf':
        return a[1] == b[1] and eq_ifun(a[2], b[2])
    if op == 'unf':
        return a[1] == b[1] and eq_ifun(a[2], b[2])
    if op == 'binf':
        return a[1] == b[1] and eq_ifun(a[2], b[2]) and eq_ifun(a[3], b[3])
    raise ValueError(op)


def is_leaf_fun(f):
    return f[0] in ('ref', 'var', 'const', 'dec', 'named')


def replace_subexpr(expr, idx, f_list):
    def replace(f):
        if eq_ifun(f, expr):
            return 1, ('ref', idx)
        op = f[0]
        if op == 'powf':
            c, f1 = replace(f[2])
            return c, ('powf', f[1], f1)
        if op == 'unf':
            c, f1 = replace(f[2])
            return c, ('unf', f[1], f1)
        if op == 'binf':
            c1, f1 = replace(f[2])
            c2, f2 = replace(f[3])
            return c1 + c2, ('binf', f[1], f1, f2)
        return 0, f
    cs, fs = zip(*[replace(f) for f in f_list]) if f_list else ([], [])
    return sum(cs), list(fs)


def _find_and_replace(f, i, f_list):
    if is_leaf_fun(f):
        return f, (0, f_list)
    op = f[0]
    if op == 'powf':
        expr, (c, fs) = _find_and_replace(f[2], i, f_list)
    elif op == 'unf':
        expr, (c, fs) = _find_and_replace(f[2], i, f_list)
    elif op == 'binf':
        expr, (c1, fs) = _find_and_replace(f[2], i, f_list)
        if c1 > 1:
            c = c1
        else:
            expr, (c, fs) = _find_and_replace(f[3], i, fs)
    else:
        return f, (0, f_list)
    if c > 1:
        return expr, (c, fs)
    rc, rfs = replace_subexpr(f, i, f_list)
    return f, (rc, rfs)


def find_and_replace_all_legacy(f_list, acc, cse_on=True):
    """returns (fs, refs).  cse_on=False is the ablation: identity."""
    if not cse_on:
        return list(f_list), list(acc)
    acc = list(acc)

    def iterate(fs, acc):
        i = len(acc)
        expr, (c, fs2) = _find_and_replace(fs[0], i, fs)
        if c > 1:
            return iterate(fs2, acc + [expr])
        # OCaml: else-branch returns the ORIGINAL fs (replacements discarded)
        return fs, acc

    def iterate_all(f_list, ref_acc, f_acc):
        if not f_list:
            return f_acc, ref_acc
        fs2, acc2 = iterate(f_list, ref_acc)
        return iterate_all(fs2[1:], acc2, f_acc + [fs2[0]])

    return iterate_all(list(f_list), acc, [])


# ----------------------------------------------------------------------
# SAFE-CSE (this lane's only change; qitnpea-safe-cse-leaf-w1)
#
# Legacy find_and_replace_all has a cascade quirk (documented in the
# previous lane's Evidence.md §3/§4): replace_subexpr is applied to every
# candidate during exploration and the resulting re-pointings of
# SINGLY-occurring nodes survive into a later genuine commit of the same
# round, so a ref can be re-pointed at a different subexpression (delta's
# f became r3 + neg(r3*x6) with r3 = x4*x5).  Value semantics is broken.
#
# Safe rule: a candidate subexpression is replaced by ref i iff its TRUE
# structural occurrence count across the whole current function list is
# >= 2 (confirmed by eq_ifun).  Singly-occurring nodes are never replaced
# and never re-pointed.  Every committed ref therefore denotes exactly the
# subexpression it replaces, which is evaluated once and shared — a
# semantics-preserving representation change (bit-exact equal values).
# Candidate scan order = post-order (children before parent, left first),
# matching the legacy exploration order; on every commit the scan restarts
# on the updated function list.
# ----------------------------------------------------------------------

CSE_MODE = 'legacy'  # 'legacy' (bit-exact replica, KNOWN UNSOUND) | 'safe'


def set_cse_mode(mode):
    global CSE_MODE
    assert mode in ('legacy', 'safe')
    CSE_MODE = mode


def count_occurrences(expr, f_list):
    """structural occurrence count of expr in f_list (top-down, non-overlapping,
    same traversal/replace semantics as replace_subexpr)."""

    def count(f):
        if eq_ifun(f, expr):
            return 1
        op = f[0]
        if op in ('powf', 'unf'):
            return count(f[2])
        if op == 'binf':
            return count(f[2]) + count(f[3])
        return 0

    return sum(count(f) for f in f_list)


def _postorder_candidates(f):
    """non-leaf subterms of f, post-order (children first, left before right)."""
    out = []

    def walk(g):
        op = g[0]
        if op in ('powf', 'unf'):
            walk(g[2])
        elif op == 'binf':
            walk(g[2])
            walk(g[3])
        else:
            return
        out.append(g)

    walk(f)
    return out


def find_and_replace_all_safe(f_list, acc):
    """SAFE-CSE: only genuinely repeated (count >= 2) subexpressions are
    replaced; singly-occurring nodes are never re-pointed."""

    def iterate(fs, acc):
        for cand in _postorder_candidates(fs[0]):
            if count_occurrences(cand, fs) >= 2:
                i = len(acc)
                c, fs2 = replace_subexpr(cand, i, fs)
                if c < 2:  # defensive; cannot happen by the count above
                    raise AssertionError("safe CSE: commit count dropped")
                return iterate(fs2, acc + [cand])
        return fs, acc

    def iterate_all(f_list, ref_acc, f_acc):
        if not f_list:
            return f_acc, ref_acc
        fs2, acc2 = iterate(f_list, ref_acc)
        return iterate_all(fs2[1:], acc2, f_acc + [fs2[0]])

    return iterate_all(list(f_list), list(acc), [])


def find_and_replace_all(f_list, acc, cse_on=True):
    """dispatch: cse_on=False -> identity ablation; else CSE_MODE."""
    if not cse_on:
        return list(f_list), list(acc)
    if CSE_MODE == 'safe':
        return find_and_replace_all_safe(f_list, acc)
    return find_and_replace_all_legacy(f_list, acc, cse_on=True)


# ----------------------------------------------------------------------
# interval-fun evaluation with cost counters
# ----------------------------------------------------------------------

COST = {'node': 0, 'unf': 0, 'binf': 0, 'powf': 0, 'ref': 0, 'leaf': 0}


def reset_cost():
    for k in COST:
        COST[k] = 0


def eval_ifun(pp, f, vars, refs):
    """eval_interval_fun pp ifun vars refs"""
    op = f[0]
    if op == 'ref':
        COST['node'] += 1
        COST['ref'] += 1
        return refs[f[1]]
    if op == 'var':
        COST['node'] += 1
        COST['leaf'] += 1
        return vars[f[1] - 1]
    if op == 'const':
        COST['node'] += 1
        COST['leaf'] += 1
        return f[1]
    if op == 'dec':
        COST['node'] += 1
        COST['leaf'] += 1
        n, d = f[1]
        return F.div_interval(pp, F.num_interval(n), F.num_interval(d))
    if op == 'named':
        COST['node'] += 1
        COST['leaf'] += 1
        return F.CONSTANT_TABLE[f[1]][pp]
    if op == 'powf':
        COST['node'] += 1
        COST['powf'] += 1
        return F.pow_interval(pp, f[1], eval_ifun(pp, f[2], vars, refs))
    if op == 'unf':
        COST['node'] += 1
        COST['unf'] += 1
        return _unary_interval(pp, f[1], eval_ifun(pp, f[2], vars, refs))
    if op == 'binf':
        COST['node'] += 1
        COST['binf'] += 1
        return _binary_interval(pp, f[1], eval_ifun(pp, f[2], vars, refs),
                                eval_ifun(pp, f[3], vars, refs))
    raise ValueError(op)


def eval_ifun_list(pp, fs_refs, vars):
    """eval_interval_fun_list pp (f_list, refs) vars"""
    f_list, refs = fs_refs
    vals = []
    for r in refs:
        vals.append(eval_ifun(pp, r, vars, vals))
    return [eval_ifun(pp, f, vars, vals) for f in f_list]


def ifun_size(f):
    op = f[0]
    if op in ('ref', 'var', 'const', 'dec', 'named'):
        return 1
    if op == 'powf':
        return 1 + ifun_size(f[2])
    if op == 'unf':
        return 1 + ifun_size(f[2])
    if op == 'binf':
        return 1 + ifun_size(f[2]) + ifun_size(f[3])
    raise ValueError(op)
