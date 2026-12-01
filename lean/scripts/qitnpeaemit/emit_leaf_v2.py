"""Emitter v2 — re-emits one leaf (case 13031 / N13) from the kit-semantics
mirror `jet6_v2`.

Design (all four D-lane blockers addressed):

  * literals in `qB z` shape: `z / 2^256` IS the kit `roundOut` value — a sound
    outer bound, never narrower than the kit interval;
  * every channel literal proved per node by `floor_div_eq_of` /
    `ceil_div_eq_of` + `norm_num` (never `rfl` on `Rat.floor`/`Rat.mul`);
  * `hw6` in the branch-bound template (`neg_le_neg` / `sub_le_sub_right`);
  * unary boxes recomputed on the ROUNDED inputs (sqrt by exact integer isqrt,
    atn by the kit's `atnValueLo`/`atnValueHi` branch logic + `roundOut`);
  * `VBq6`/`PBq6` literals are shared per node, so mul/comp e-channels only
    rewrite a handful of already-literal subterms.

usage:
  python3 -I emit_leaf_v2.py --smoke     # synthetic shape test
  python3 -I emit_leaf_v2.py [--limit N] [--out FILE]
"""

import os
import sys
_HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction

sys.path.insert(0, _HERE)
import jet6_v2 as J

B = J.B
# Canonical kit (landed `3f8442149`): the in-repo Lean module source.  The old
# `kit/QitnpeaKit6.lean` byte-copy was deleted by `qitnpea-kit-asset-w1`; this
# path is resolved from `_HERE`, so it works from any cwd.
_REPO_ROOT = os.path.normpath(os.path.join(_HERE, '..', '..', '..'))
KIT = os.path.join(_REPO_ROOT, 'lean', 'Kepler', 'Text', 'TaylorSecond',
                   'QitnpeaKit6.lean')
DEC_TXT = '1000000000000'


# ----------------------------------------------------------------- literals
def qlit(x):
    x = Fraction(x)
    if x.denominator == 1:
        return f'({x.numerator} : ℚ)'
    return f'(({x.numerator} : ℚ) / {x.denominator})'


def zB(x):
    y = Fraction(x) * B
    assert y.denominator == 1, ('not on the 2^-256 grid', x)
    return y.numerator


def qBlit(x):
    z = zB(x)
    return f'qB ({z})' if z < 0 else f'qB {z}'


def ivqB(iv):
    return f'⟨{qBlit(iv.lo)}, {qBlit(iv.hi)}⟩'


def ivq(iv):
    return f'⟨{qlit(iv.lo)}, {qlit(iv.hi)}⟩'


def frac(x):
    """Exact reduced fraction of a rational, as a Lean ℚ term."""
    x = Fraction(x)
    if x.denominator == 1:
        return f'({x.numerator} : ℚ)'
    return f'(({x.numerator} : ℚ) / {x.denominator})'


def rc(x):
    """A rational literal as a REAL term, with the `: ℚ` ascription made
    explicit (otherwise Lean pushes the coercion inside products/divisions)."""
    return f'(({qlit(x)} : ℚ) : ℝ)'


# ------------------------------------------------------- kit constant tables
def _split_top(s):
    d = 0
    for i, ch in enumerate(s):
        if ch in '([':
            d += 1
        elif ch in ')]':
            d -= 1
        elif ch == ',' and d == 0:
            return s[:i], s[i + 1:]
    raise ValueError(s)


def _strip_outer(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')') and _balanced(s[1:-1]):
        s = s[1:-1].strip()
    return s


def _parse_q_component(s):
    s = _strip_outer(s)
    # split at the top-level '/'
    d = 0
    cut = None
    for i, ch in enumerate(s):
        if ch in '([':
            d += 1
        elif ch in ')]':
            d -= 1
        elif ch == '/' and d == 0:
            cut = i
    def ev(t):
        t = _strip_outer(t).replace(' : ℚ', '').replace(' ', '')
        if '^' in t:
            b, e = t.split('^')
            return int(b) ** int(e)
        return int(t)
    if cut is None:
        return Fraction(ev(s), 1)
    return Fraction(ev(s[:cut]), ev(s[cut + 1:]))


def _balanced(s):
    d = 0
    for ch in s:
        if ch in '([':
            d += 1
        elif ch in ')]':
            d -= 1
            if d < 0:
                return False
    return d == 0


def extract_mem(thm):
    txt = open(KIT).read()
    i = txt.index(f'theorem {thm} : QInterval.mem')
    j = txt.index('⟨', i)
    depth = 0
    for k in range(j, len(txt)):
        if txt[k] == '⟨':
            depth += 1
        elif txt[k] == '⟩':
            depth -= 1
            if depth == 0:
                break
    inner = txt[j + 1:k]
    a, b = _split_top(inner)
    return a.strip(), b.strip()


CONST_META = {
    'pi': ('Real.pi', 'pi_mem'),
    'sqrt2': ('Real.sqrt 2', 'sqrt2_mem'),
    'sqrt8': ('Real.sqrt 8', 'sqrt8_mem'),
    'sol0': ('sol0r', 'sol0r_mem'),
    'const1': ('const1r', 'const1r_mem'),
    'tau0': ('tau0r', 'tau0r_memE'),
    'mm1': ('mm1r', 'mm1r_mem'),
    'mm2': ('mm2r', 'mm2r_mem'),
}
CONST = {}
for _nm, (_real, _thm) in CONST_META.items():
    _a, _b = extract_mem(_thm)
    vlo = vhi = None
    try:
        vlo, vhi = _parse_q_component(_a), _parse_q_component(_b)
    except Exception:
        pass
    CONST[_nm] = {'real': _real, 'mem': _thm, 'vtext': f'⟨{_a}, {_b}⟩',
                  'lo': vlo, 'hi': vhi}
for _nm, _v in J.REGISTRY.items():
    if _nm in CONST and CONST[_nm]['lo'] is not None:
        assert CONST[_nm]['lo'] == _v.lo and CONST[_nm]['hi'] == _v.hi, _nm


# ------------------------------------------------------------ proof fragments
PLUMBING = r'''/-- Extensionality for `QInterval` literals. -/
theorem QI_eq_of (a b : QInterval) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all

/-- A 2^-256 grid endpoint as an integer numerator over `roundB`. -/
def qB (z : ℤ) : ℚ := (z : ℚ) / (roundB : ℚ)

theorem floor_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) ≤ q) (h2 : q < (z : ℚ) + 1) :
    q.floor = z := by
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, Rat.floor_lt_iff]; push_cast; exact h2
  · exact Rat.le_floor_iff.mpr h1

theorem ceil_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) - 1 < q) (h2 : q ≤ (z : ℚ)) :
    q.ceil = z := by
  apply le_antisymm
  · exact Rat.ceil_le_iff.mpr h2
  · rw [← Int.sub_one_lt_iff, Rat.lt_ceil_iff]; push_cast; exact h1

theorem floor_div_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) ≤ q) (h2 : q < (z : ℚ) + 1) :
    ((q.floor : ℤ) : ℚ) / (roundB : ℚ) = qB z := by
  unfold qB; rw [floor_eq_of h1 h2]

theorem ceil_div_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) - 1 < q) (h2 : q ≤ (z : ℚ)) :
    ((q.ceil : ℤ) : ℚ) / (roundB : ℚ) = qB z := by
  unfold qB; rw [ceil_eq_of h1 h2]

/-- `roundOut` is idempotent (grid endpoints are integers over `roundB`). -/
theorem roundOut_idem (I : QInterval) : roundOut (roundOut I) = roundOut I := by
  apply QI_eq_of
  · show Rat.floor ((Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ)) * (roundB : ℚ)) / (roundB : ℚ)
      = Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ)
    rw [div_mul_cancel₀ _ (ne_of_gt roundB_pos), Rat.floor_intCast]
  · show Rat.ceil ((Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)) * (roundB : ℚ)) / (roundB : ℚ)
      = Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)
    rw [div_mul_cancel₀ _ (ne_of_gt roundB_pos), Rat.ceil_intCast]
'''

FLOOR_TAIL = '''  apply QI_eq_of
  · apply floor_div_eq_of <;> norm_num [roundB, qB]
  · apply ceil_div_eq_of <;> norm_num [roundB, qB]'''


def sqrt_hvmem(Ic, V):
    """Soundness of the sqrt value box on the rounded input; numeric facts in ℚ,
    transferred by `exact_mod_cast` (the `: ℚ` ascription keeps `Rat.cast`
    outside the division)."""
    za, zb = zB(Ic.lo), zB(Ic.hi)
    VLq, VHq = frac(V.lo), frac(V.hi)
    VLr, VHr = rc(V.lo), rc(V.hi)
    out = []
    out.append('(by')
    out.append('      intro t ht')
    out.append('      constructor')
    out.append(f'      · change {VLr} ≤ Real.sqrt t')
    out.append(f'        have h1 : {VLr} ^ 2 ≤ (qB {za} : ℝ) := by')
    out.append(f'          exact_mod_cast (show ({VLq}) ^ 2 ≤ (qB {za}) from by norm_num [qB, roundB])')
    out.append(f'        have h2 : (qB {za} : ℝ) ≤ t := ht.1')
    out.append(f'        have h0 : (0 : ℝ) ≤ {VLr} := by norm_num')
    out.append(f'        rw [show {VLr} = Real.sqrt ({VLr} ^ 2) from (Real.sqrt_sq h0).symm]')
    out.append('        exact Real.sqrt_le_sqrt (le_trans h1 h2)')
    out.append(f'      · change Real.sqrt t ≤ {VHr}')
    out.append(f'        have h1 : (qB {zb} : ℝ) ≤ {VHr} ^ 2 := by')
    out.append(f'          exact_mod_cast (show (qB {zb}) ≤ ({VHq}) ^ 2 from by norm_num [qB, roundB])')
    out.append(f'        have h0 : (0 : ℝ) ≤ {VHr} := by norm_num')
    out.append(f'        calc Real.sqrt t ≤ Real.sqrt (qB {zb} : ℝ) := Real.sqrt_le_sqrt ht.2')
    out.append(f'          _ ≤ Real.sqrt ({VHr} ^ 2) := Real.sqrt_le_sqrt h1')
    out.append(f'          _ = {VHr} := Real.sqrt_sq h0)')
    return '\n'.join(out)

def atn_sides(Ic):
    """atn side conditions with the TIGHT sound parameters
    r2 = 0 (straddling) else min(a^2,b^2),  R2 = max(a^2,b^2),  R = max(|a|,|b|).
    Numeric facts are proved in ℚ and transferred by `exact_mod_cast`"""
    a, b = Ic.lo, Ic.hi
    za, zb = zB(a), zB(b)
    r2 = J.Z if (a <= 0 and 0 <= b) else min(a * a, b * b)
    R2 = max(a * a, b * b)
    R = max(abs(a), abs(b))
    assert R <= 1, ('atn |t| > 1', Ic)
    r2q, R2q, Rq = qlit(r2), qlit(R2), qlit(R)
    r2r, R2r, Rr = rc(r2), rc(R2), rc(R)
    QA, QB = f'({qBlit(a)})', f'({qBlit(b)})'
    QB_A, QB_B = qBlit(a), qBlit(b)
    minrw = None
    if a <= 0 and 0 <= b:
        lo_special = 'rfl0'
    else:
        if a * a <= b * b:
            minrw = (f'rw [min_eq_left (by exact_mod_cast (show ({QA}) ^ 2 ≤ ({QB}) ^ 2 from by norm_num [qB, roundB]))]',
                      f'exact_mod_cast (show ({QA}) ^ 2 = ({r2q}) from by norm_num [qB, roundB])')
        else:
            minrw = (f'rw [min_eq_right (by exact_mod_cast (show ({QB}) ^ 2 ≤ ({QA}) ^ 2 from by norm_num [qB, roundB]))]',
                      f'exact_mod_cast (show ({QB}) ^ 2 = ({r2q}) from by norm_num [qB, roundB])')
    if R2 == b * b:
        maxrw = (f'rw [max_eq_right (by exact_mod_cast (show ({QA}) ^ 2 ≤ ({QB}) ^ 2 from by norm_num [qB, roundB]))]',
                  f'exact_mod_cast (show ({QB}) ^ 2 = ({R2q}) from by norm_num [qB, roundB])')
    else:
        maxrw = (f'rw [max_eq_left (by exact_mod_cast (show ({QB}) ^ 2 ≤ ({QA}) ^ 2 from by norm_num [qB, roundB]))]',
                  f'exact_mod_cast (show ({QA}) ^ 2 = ({R2q}) from by norm_num [qB, roundB])')
    # sqLo
    lo_if = 'if_pos' if (a <= 0 and 0 <= b) else 'if_neg'
    if lo_if == 'if_pos':
        lo_tail = ['          norm_num']
    else:
        lo_tail = [f'          {minrw[0]}', f'          {minrw[1]}']
    sqlo_lines = [
        '(by',
        '        intro s hs',
        '        have h := (sq_mem_Icc hs.1 hs.2).1',
        f'        change (sqLo ({QB_A} : ℝ) ({QB_B} : ℝ)) ≤ s ^ 2 at h',
        f'        rw [show sqLo ({QB_A} : ℝ) ({QB_B} : ℝ) = {r2r} by',
        '          unfold sqLo',
        f'          rw [{lo_if} (by norm_num [qB, roundB])]',
    ] + lo_tail + [
        '          ] at h',
        '        exact h)',
    ]
    sqlo = '\n'.join(sqlo_lines)
    # sqHi
    sqhi_lines = [
        '(by',
        '        intro s hs',
        '        have h := (sq_mem_Icc hs.1 hs.2).2',
        f'        change s ^ 2 ≤ (sqHi ({QB_A} : ℝ) ({QB_B} : ℝ)) at h',
        f'        rw [show sqHi ({QB_A} : ℝ) ({QB_B} : ℝ) = {R2r} by',
        '          unfold sqHi',
        f'          {maxrw[0]}',
        f'          {maxrw[1]}] at h',
        '        exact h)',
    ]
    sqhi = '\n'.join(sqhi_lines)
    hR = (f'(by\n        intro s hs\n'
          f'        have h1 := abs_le_max_abs_abs\' hs.1 hs.2\n'
          f'        have h2 : max |({QB_A} : ℝ)| |({QB_B} : ℝ)| ≤ {Rr} := by\n'
          f'          exact_mod_cast (show max (abs ({QA})) (abs ({QB})) ≤ ({Rq}) from by norm_num [qB, roundB])\n'
          f'        exact le_trans h1 h2)')
    return sqlo, sqhi, r2, R2, R, hR

def atn_sides_wide(Ic):
    """Wide-variant side conditions (atnUnaryBoxWide): identical parameter
    derivation as atn_sides, no `R <= 1` assertion."""
    a, b = Ic.lo, Ic.hi
    za, zb = zB(a), zB(b)
    r2 = J.Z if (a <= 0 and 0 <= b) else min(a * a, b * b)
    R2 = max(a * a, b * b)
    R = max(abs(a), abs(b))
    r2q, R2q, Rq = qlit(r2), qlit(R2), qlit(R)
    r2r, R2r, Rr = rc(r2), rc(R2), rc(R)
    QA, QB = f'({qBlit(a)})', f'({qBlit(b)})'
    QB_A, QB_B = qBlit(a), qBlit(b)
    if a <= 0 and 0 <= b:
        lo_if = 'if_pos'
        lo_tail = ['          norm_num']
    else:
        lo_if = 'if_neg'
        if a * a <= b * b:
            minrw = (f'rw [min_eq_left (by exact_mod_cast (show ({QA}) ^ 2 ≤ ({QB}) ^ 2 from by norm_num [qB, roundB]))]',
                      f'exact_mod_cast (show ({QA}) ^ 2 = ({r2q}) from by norm_num [qB, roundB])')
        else:
            minrw = (f'rw [min_eq_right (by exact_mod_cast (show ({QB}) ^ 2 ≤ ({QA}) ^ 2 from by norm_num [qB, roundB]))]',
                      f'exact_mod_cast (show ({QB}) ^ 2 = ({r2q}) from by norm_num [qB, roundB])')
        lo_tail = [f'          {minrw[0]}', f'          {minrw[1]}']
    sqlo_lines = [
        '(by',
        '        intro s hs',
        '        have h := (sq_mem_Icc hs.1 hs.2).1',
        f'        change (sqLo ({QB_A} : ℝ) ({QB_B} : ℝ)) ≤ s ^ 2 at h',
        f'        rw [show sqLo ({QB_A} : ℝ) ({QB_B} : ℝ) = {r2r} by',
        '          unfold sqLo',
        f'          rw [{lo_if} (by norm_num [qB, roundB])]',
    ] + lo_tail + [
        '          ] at h',
        '        exact h)',
    ]
    sqlo = '\n'.join(sqlo_lines)
    if R2 == b * b:
        maxrw = (f'rw [max_eq_right (by exact_mod_cast (show ({QA}) ^ 2 ≤ ({QB}) ^ 2 from by norm_num [qB, roundB]))]',
                  f'exact_mod_cast (show ({QB}) ^ 2 = ({R2q}) from by norm_num [qB, roundB])')
    else:
        maxrw = (f'rw [max_eq_left (by exact_mod_cast (show ({QB}) ^ 2 ≤ ({QA}) ^ 2 from by norm_num [qB, roundB]))]',
                  f'exact_mod_cast (show ({QA}) ^ 2 = ({R2q}) from by norm_num [qB, roundB])')
    sqhi_lines = [
        '(by',
        '        intro s hs',
        '        have h := (sq_mem_Icc hs.1 hs.2).2',
        f'        change s ^ 2 ≤ (sqHi ({QB_A} : ℝ) ({QB_B} : ℝ)) at h',
        f'        rw [show sqHi ({QB_A} : ℝ) ({QB_B} : ℝ) = {R2r} by',
        '          unfold sqHi',
        f'          {maxrw[0]}',
        f'          {maxrw[1]}] at h',
        '        exact h)',
    ]
    sqhi = '\n'.join(sqhi_lines)
    hR = (f'(by\n        intro s hs\n'
          f'        have h1 := abs_le_max_abs_abs\' hs.1 hs.2\n'
          f'        have h2 : max |({QB_A} : ℝ)| |({QB_B} : ℝ)| ≤ {Rr} := by\n'
          f'          exact_mod_cast (show max (abs ({QA})) (abs ({QB})) ≤ ({Rq}) from by norm_num [qB, roundB])\n'
          f'        exact le_trans h1 h2)')
    return sqlo, sqhi, r2, R2, R, hR


# ------------------------------------------------------------------- emitter
class Emitter:
    def __init__(self, ctx, order):
        self.ctx = ctx
        self.order = order
        self.n = len(order)
        self.idx = {id(j): i for i, j in enumerate(order)}
        self.lines = []

    def jn(self, jet):
        return f'j{self.idx[id(jet)] + 1}'

    def fn(self, jet):
        return f'fn{self.idx[id(jet)] + 1}'

    def lem(self, jet, key):
        return f'j{self.idx[id(jet)] + 1}_{key}'

    def n_of(self, jet):
        return self.idx[id(jet)] + 1

    # ------------------------------------------------ real function exprs
    def fexpr(self, jet):
        k = jet.kind
        if k == 'rat':
            return f'fun _ => {rc(jet.meta["q"])}'
        if k == 'cst_named':
            return f'fun _ => {CONST[jet.meta["name"]]["real"]}'
        if k == 'coord':
            return f'fun x => x {jet.meta["i"]}'
        ch = jet.meta['children']
        a = ch[0]
        b = ch[1] if len(ch) > 1 else None
        fa, fb = self.fn(a), (self.fn(b) if b is not None else None)
        if k == 'neg':
            return f'fun x => -({fa} x)'
        if k == 'add':
            return f'fun x => {fa} x + {fb} x'
        if k == 'sub':
            return f'fun x => {fa} x - {fb} x'
        if k == 'mul':
            return f'fun x => {fa} x * {fb} x'
        if k == 'sqrt':
            return f'fun x => Real.sqrt ({fa} x)'
        if k == 'inv':
            return f'fun x => ({fa} x)⁻¹'
        if k == 'atn':
            return f'fun x => Real.arctan ({fa} x)'
        raise ValueError(k)

    # ------------------------------------------------ `show` shapes
    def v_show(self, jet):
        k = jet.kind
        if k == 'rat':
            return f'roundOut (QInterval.const {qlit(jet.meta["q"])})'
        if k == 'cst_named':
            return f'roundOut {CONST[jet.meta["name"]]["vtext"]}'
        if k == 'coord':
            return f'roundOut (QInterval.const (cQ {jet.meta["i"]}))'
        ch = jet.meta['children']
        a = self.jn(ch[0])
        if k == 'neg':
            return f'roundOut (({a}).v.neg)'
        b = self.jn(ch[1]) if len(ch) > 1 else None
        if k == 'add':
            return f'roundOut (({a}).v.add ({b}).v)'
        if k == 'sub':
            return f'roundOut (({a}).v.sub ({b}).v)'
        if k == 'mul':
            return f'roundOut (({a}).v.mul ({b}).v)'
        if k in ('sqrt', 'inv', 'atn'):
            return f'roundOut (u{self.n_of(jet)}c.value)'
        raise ValueError(k)

    def g_show(self, jet, i):
        k = jet.kind
        if k in ('rat', 'cst_named'):
            return 'roundOut (QInterval.const 0)'
        if k == 'coord':
            return (f'roundOut (if ({i} : Fin 6) = ({jet.meta["i"]} : Fin 6) then '
                    f'QInterval.const 1 else QInterval.const 0)')
        ch = jet.meta['children']
        a = self.jn(ch[0])
        if k == 'neg':
            return f'roundOut (({a}).g {i}).neg'
        b = self.jn(ch[1]) if len(ch) > 1 else None
        if k == 'add':
            return f'roundOut ((({a}).g {i}).add (({b}).g {i}))'
        if k == 'sub':
            return f'roundOut ((({a}).g {i}).sub (({b}).g {i}))'
        if k == 'mul':
            return (f'roundOut ((({a}).v.mul (({b}).g {i})).add '
                    f'(({b}).v.mul (({a}).g {i})))')
        if k in ('sqrt', 'inv', 'atn'):
            return f'roundOut (u{self.n_of(jet)}c.first.mul (({a}).g {i}))'
        raise ValueError(k)

    def e_show(self, jet, i, j, h='h'):
        k = jet.kind
        if k in ('rat', 'cst_named', 'coord'):
            return 'roundOut (QInterval.const 0)'
        ch = jet.meta['children']
        a = self.jn(ch[0])
        if k == 'neg':
            return f'roundOut ((({a}).e {i} {j} {h}).neg)'
        b = self.jn(ch[1]) if len(ch) > 1 else None
        if k in ('add', 'sub'):
            op = 'add' if k == 'add' else 'sub'
            return (f'roundOut ((({a}).e {i} {j} {h}).{op} '
                    f'(({b}).e {i} {j} {h}))')
        if k == 'mul':
            return (f'roundOut ((((VBq6 {a}).mul ({b}.e {i} {j} {h})).add '
                    f'((PBq6 {b} {i}).mul (PBq6 {a} {j}))).add '
                    f'(((VBq6 {b}).mul ({a}.e {i} {j} {h})).add '
                    f'((PBq6 {a} {i}).mul (PBq6 {b} {j}))))')
        if k in ('sqrt', 'inv', 'atn'):
            n = self.n_of(jet)
            return (f'roundOut (((u{n}b.second.mul (PBq6 {a} {j})).mul (PBq6 {a} {i})).add '
                    f'(u{n}b.first.mul ({a}.e {i} {j} {h})))')
        raise ValueError(k)

    def vb_show(self, jet):
        J_ = self.jn(jet)
        return (f'(⟨({J_}.v).lo - (sum2q6 {J_} + errq6 {J_} / 2), '
                f'({J_}.v).hi + (sum2q6 {J_} + errq6 {J_} / 2)⟩ : QInterval)')

    def pb_show(self, jet, i):
        J_ = self.jn(jet)
        s = f'(∑ k, (wQ k) * (eL6 {J_} {i} k).iabs)'
        return f'(⟨({J_}.g {i}).lo - {s}, ({J_}.g {i}).hi + {s}⟩ : QInterval)'

    # ------------------------------------------------ rewrite sets
    def child_lems(self, jet, key):
        k = jet.kind
        ch = jet.meta.get('children', ())
        L = self.lem
        out = []
        if key == 'v':
            if k == 'coord':
                out.append(f'cQv{jet.meta["i"]}')
            elif k in ('neg', 'sqrt', 'inv', 'atn'):
                out.append(L(ch[0], 'v'))
            elif k in ('add', 'sub', 'mul'):
                out += [L(ch[0], 'v'), L(ch[1], 'v')]
        elif key[0] == 'g':
            i = int(key[1:])
            if k == 'coord':
                pass
            elif k == 'neg':
                out.append(L(ch[0], f'g{i}'))
            elif k in ('add', 'sub'):
                out += [L(ch[0], f'g{i}'), L(ch[1], f'g{i}')]
            elif k == 'mul':
                out += [L(ch[0], 'v'), L(ch[1], f'g{i}'), L(ch[1], 'v'), L(ch[0], f'g{i}')]
            elif k in ('sqrt', 'inv', 'atn'):
                out += [f'u{self.n_of(jet)}c_flit', L(ch[0], f'g{i}')]
        elif key[0] == 'e':
            i, j = int(key[1]), int(key[2])
            if k == 'neg':
                out.append(L(ch[0], key))
            elif k in ('add', 'sub'):
                out += [L(ch[0], key), L(ch[1], key)]
            elif k == 'mul':
                out += [L(ch[0], 'VB'), L(ch[1], key), L(ch[1], f'PB{i}'), L(ch[0], f'PB{j}'),
                        L(ch[1], 'VB'), L(ch[0], key), L(ch[0], f'PB{i}'), L(ch[1], f'PB{j}')]
            elif k in ('sqrt', 'inv', 'atn'):
                n = self.n_of(jet)
                out += [f'u{n}b_slit', L(ch[0], f'PB{j}'), L(ch[0], f'PB{i}'),
                        f'u{n}b_flit', L(ch[0], key)]
        return out

    def op_unfold(self, jet):
        k = jet.kind
        return {
            'rat': ['roundOut', 'QInterval.const'],
            'cst_named': ['roundOut', 'QInterval.const'],
            'coord': ['roundOut', 'QInterval.const'],
            'neg': ['roundOut', 'QInterval.neg'],
            'add': ['roundOut', 'QInterval.add'],
            'sub': ['roundOut', 'QInterval.sub', 'QInterval.add', 'QInterval.neg'],
            'mul': ['roundOut', 'QInterval.mul', 'QInterval.add'],
            'sqrt': ['roundOut', 'QInterval.mul', 'QInterval.add'],
            'inv': ['roundOut', 'QInterval.mul', 'QInterval.add'],
            'atn': ['roundOut', 'QInterval.mul', 'QInterval.add'],
        }[k]

    # ------------------------------------------------ emission
    def emit(self, i0=0, i1=None, header=True, prev=None):
        L = self.lines
        ctx = self.ctx
        imp = 'Kepler.Text.TaylorSecond.QitnpeaKit6' if prev is None else prev
        L.append(f'import {imp}')
        L.append('')
        L.append('set_option maxHeartbeats 4000000')
        L.append('')
        L.append('namespace Kepler.Text.TaylorSecond')
        L.append('namespace Q6N13V2')
        L.append('')
        L.append('open Kepler.Text')
        L.append('open HOL26')
        L.append('')
        if not header:
            for i in range(i0, min(i1 if i1 is not None else self.n, self.n)):
                self.emit_node(i)
            return L
        L.append(PLUMBING)
        L.append(f'def IQ : Fin 6 → QInterval := ![{", ".join(ivq(J.IV(ctx.lo[i], ctx.hi[i])) for i in range(6))}]')
        L.append('def loQ : Fin 6 → ℚ := ![' + ', '.join(qlit(x) for x in ctx.lo) + ']')
        L.append('def hiQ : Fin 6 → ℚ := ![' + ', '.join(qlit(x) for x in ctx.hi) + ']')
        L.append('def cQ : Fin 6 → ℚ := ![' + ', '.join(qlit(x) for x in ctx.y) + ']')
        for _k in range(6):
            L.append(f'theorem cQv{_k} : cQ {_k} = {qlit(ctx.y[_k])} := rfl')
        L.append('def wQ : Fin 6 → ℚ := ![' + ', '.join(qlit(x) for x in ctx.w) + ']')
        for _k in range(6):
            L.append(f'theorem wQv{_k} : wQ {_k} = {qlit(ctx.w[_k])} := rfl')
        L.append('def lo : Fin 6 → ℝ := fun i => ((loQ i : ℚ) : ℝ)')
        L.append('def hi : Fin 6 → ℝ := fun i => ((hiQ i : ℚ) : ℝ)')
        L.append('def c : Fin 6 → ℝ := fun i => ((cQ i : ℚ) : ℝ)')
        L.append('def w : Fin 6 → ℝ := fun i => ((wQ i : ℚ) : ℝ)')
        L.append('def D : Set (Fin 6 → ℝ) := Box lo hi')
        L.append('')
        L.append('lemma hc_def : c = fun i => ((cQ i : ℚ) : ℝ) := rfl')
        L.append('')
        L.append('''lemma hc_mem : c ∈ D := by
  intro i
  fin_cases i <;>
    simp only [D, Box, Set.mem_setOf_eq, Set.mem_Icc, lo, hi, loQ, hiQ, c, cQ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_fin_one] <;>
    constructor <;> norm_num''')
        L.append('')
        L.append('''lemma hcc : ∀ i, loQ i ≤ cQ i ∧ cQ i ≤ hiQ i := by
  intro i
  fin_cases i <;>
    simp only [loQ, cQ, hiQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    constructor <;> norm_num''')
        L.append('')
        L.append('lemma hseg : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,'
                 ' (fun i => c i + t * (x i - c i)) ∈ D := q6Box_seg rfl rfl rfl hcc')
        L.append('')
        L.append('lemma hw6 : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ) := by')
        L.append('  intro x hx i')
        L.append('  fin_cases i')
        for i in range(6):
            W, LLO, CCI, CCH = rc(ctx.w[i]), rc(ctx.lo[i]), rc(ctx.y[i]), rc(ctx.hi[i])
            L.append(f'  · have h := hx {i}')
            L.append(f'    have hwle : {CCI} - {LLO} ≤ {W} := by norm_num')
            L.append(f'    have hwge : {CCH} - {CCI} ≤ {W} := by norm_num')
            L.append(f'    show |x {i} - {CCI}| ≤ {W}')
            L.append('    rw [abs_le]')
            L.append('    constructor')
            L.append(f'    · calc -{W} ≤ -({CCI} - {LLO}) := neg_le_neg hwle')
            L.append(f'        _ = {LLO} - {CCI} := by ring')
            L.append(f'        _ ≤ x {i} - {CCI} := sub_le_sub_right h.1 {CCI}')
            L.append(f'    · exact le_trans (sub_le_sub_right h.2 {CCI}) hwge')
        L.append('')
        for i in range(i0, min(i1 if i1 is not None else self.n, self.n)):
            self.emit_node(i)
        return L

    def emit_node(self, i):
        jet = self.order[i]
        L = self.lines
        k = jet.kind
        jn, fn = self.jn(jet), self.fn(jet)
        L.append(f'noncomputable def {fn} : (Fin 6 → ℝ) → ℝ := {self.fexpr(jet)}')
        ch = jet.meta.get('children', ())
        if k == 'rat':
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := '
                     f'hRat6 {qlit(jet.meta["q"])} D c wQ hc_mem')
        elif k == 'cst_named':
            nm = jet.meta['name']
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := '
                     f'hCst6 ({CONST[nm]["real"]}) {CONST[nm]["vtext"]} {CONST[nm]["mem"]} D c wQ hc_mem')
        elif k == 'coord':
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := '
                     f'hCoord6 {jet.meta["i"]} cQ D hc_def hc_mem')
        elif k == 'neg':
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := hNeg6 {self.jn(ch[0])}')
        elif k in ('add', 'sub'):
            comb = 'hAdd6' if k == 'add' else 'hSub6'
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := '
                     f'{comb} {self.jn(ch[0])} {self.jn(ch[1])}')
        elif k == 'mul':
            L.append(f'noncomputable def {jn} : HOL2Jet6 D c wQ {fn} := '
                     f'hMul6 {self.jn(ch[0])} {self.jn(ch[1])} hseg hw6')
        elif k in ('sqrt', 'inv', 'atn'):
            self.emit_unary(jet)
        else:
            raise ValueError(k)
        L.append('')
        self.emit_channels(jet)
        if i != self.n - 1:
            self.emit_vbpb(jet)
        L.append('')

    def emit_unary(self, jet):
        L = self.lines
        n = self.n_of(jet)
        child = jet.meta['children'][0]
        A = self.jn(child)
        Ic, Ib = jet.meta['Ic'], jet.meta['Ib']
        for tag, I, box in (('c', Ic, jet.meta['U']), ('b', Ib, jet.meta['UB'])):
            iv = ivqB(I)
            if jet.kind == 'sqrt':
                V = box['value']
                L.append(f'noncomputable def u{n}{tag} : UnaryBox Real.sqrt ({iv}) :=')
                L.append(f'  sqrtUnaryBox ({iv}) '
                         f'⟨{frac(V.lo)}, {frac(V.hi)}⟩ '
                         f'(by norm_num [qB, roundB]) (by norm_num) (by norm_num [qB, roundB]) '
                         f'(by norm_num)')
                L.append(f'    {sqrt_hvmem(I, V)}')
            elif jet.kind == 'inv':
                sign = 'Or.inl (by norm_num [qB, roundB])' if I.lo > 0 else 'Or.inr (by norm_num [qB, roundB])'
                L.append(f'noncomputable def u{n}{tag} : UnaryBox (fun t : ℝ => t⁻¹) ({iv}) :=')
                L.append(f'  invUnaryBox ({iv}) ({sign})')
            else:
                if max(abs(I.lo), abs(I.hi)) > 1:
                    hr2, hR2, r2, R2, R, hR = atn_sides_wide(I)
                    L.append(f'noncomputable def u{n}{tag} : UnaryBox Real.arctan ({iv}) :=')
                    L.append(f'  atnUnaryBoxWide ({iv}) {qlit(r2)} {qlit(R2)} {qlit(R)}')
                    L.append(f'    {hr2}')
                    L.append(f'    {hR2}')
                    L.append(f'    (by norm_num)')
                    L.append(f'    {hR}')
                else:
                    hr2, hR2, r2, R2, R, hR = atn_sides(I)
                    L.append(f'noncomputable def u{n}{tag} : UnaryBox Real.arctan ({iv}) :=')
                    L.append(f'  atnUnaryBox ({iv}) {qlit(r2)} {qlit(R2)} {qlit(R)}')
                    L.append(f'    {hr2}')
                    L.append(f'    {hR2}')
                    L.append(f'    (by norm_num)')
                    L.append(f'    {hR}')
                    L.append(f'    (by norm_num)')
        self.emit_box_lits(jet)
        u = 'Real.sqrt' if jet.kind == 'sqrt' else ('Real.arctan' if jet.kind == 'atn' else '(fun t => t⁻¹)')
        L.append(f'noncomputable def j{n} : HOL2Jet6 D c wQ fn{n} :=')
        L.append(f'  hComp6 {u} {A}')
        L.append(f'    (fun x hx => by rw [{self.lem(child, "v")}] at hx; exact hx)')
        L.append(f'    u{n}c')
        L.append(f'    (fun x hx => by rw [← {self.lem(child, "VBr")}]; exact mem_roundOut hx)')
        L.append(f'    u{n}b')
        L.append(f'    hseg hw6')

    def emit_box_lits(self, jet):
        """Per comp node: literal lemmas for the box fields the channels use."""
        L = self.lines
        n = self.n_of(jet)
        Ic, Ib = jet.meta['Ic'], jet.meta['Ib']
        U, UB = jet.meta['U'], jet.meta['UB']
        kind = jet.kind

        def vfrac(iv):
            return f'⟨{frac(iv.lo)}, {frac(iv.hi)}⟩'

        def scale2(iv, decimal=False):
            itv = vfrac(iv) if decimal else f'⟨{qBlit(iv.lo)}, {qBlit(iv.hi)}⟩'
            return f'(QInterval.scale 2 {itv})'

        FLOOR = ['  apply QI_eq_of', '  · apply floor_div_eq_of <;> norm_num [roundB, qB]',
                 '  · apply ceil_div_eq_of <;> norm_num [roundB, qB]']
        NRM = ['  apply QI_eq_of <;> norm_num [qB, roundB]']
        for tag, I, box in (('c', Ic, U), ('b', Ib, UB)):
            if kind == 'sqrt':
                V = box['value']
                # value: V is already our literal; roundOut of it
                L.append(f'lemma u{n}{tag}_vlit : roundOut u{n}{tag}.value = {ivqB(J.round_out(V))} := by')
                L.append(f'  show roundOut {vfrac(V)} = {ivqB(J.round_out(V))}')
                L.append('  simp only [roundOut]')
                L += FLOOR
                L.append('')
                # first: (scale 2 V).inv
                L.append(f'lemma u{n}{tag}_flit : u{n}{tag}.first = {ivq(box["first"])} := by')
                L.append(f'  show {scale2(V, decimal=True)}.inv = {ivq(box["first"])}')
                L.append('  simp only [QInterval.scale, QInterval.const, QInterval.mul, QInterval.inv]')
                L += NRM
                L.append('')
                if tag == 'b':
                    L.append(f'lemma u{n}{tag}_slit : u{n}{tag}.second = {ivq(box["second"])} := by')
                    L.append(f'  show ({scale2(V, decimal=True)}.inv.mul {scale2(I)}.inv).neg = {ivq(box["second"])}')
                    L.append('  simp only [QInterval.scale, QInterval.const, QInterval.mul, QInterval.inv, QInterval.neg]')
                    L += NRM
                    L.append('')
            elif kind == 'inv':
                IL = f'(QInterval.inv ⟨{qBlit(I.lo)}, {qBlit(I.hi)}⟩)'
                L.append(f'lemma u{n}{tag}_vlit : roundOut u{n}{tag}.value = {ivqB(J.round_out(box["value"]))} := by')
                L.append(f'  show roundOut {IL} = {ivqB(J.round_out(box["value"]))}')
                L.append('  simp only [QInterval.inv, roundOut]')
                L += FLOOR
                L.append('')
                L.append(f'lemma u{n}{tag}_flit : u{n}{tag}.first = {ivq(box["first"])} := by')
                L.append(f'  show ({IL}.mul {IL}).neg = {ivq(box["first"])}')
                L.append('  simp only [QInterval.inv, QInterval.mul, QInterval.neg]')
                L += NRM
                L.append('')
                if tag == 'b':
                    L.append(f'lemma u{n}{tag}_slit : u{n}{tag}.second = {ivq(box["second"])} := by')
                    L.append(f'  show QInterval.scale 2 (({IL}.mul {IL}).mul {IL}) = {ivq(box["second"])}')
                    L.append('  simp only [QInterval.scale, QInterval.const, QInterval.inv, QInterval.mul]')
                    L += NRM
                    L.append('')
            else:  # atn
                ILq, IHb = qBlit(I.lo), qBlit(I.hi)
                is_wide = max(abs(I.lo), abs(I.hi)) > 1
                r2q = qlit(box['r2'])
                R2q = qlit(box['R2'])
                Rq = qlit(box['R'])
                if is_wide:
                    vlo, vhi = J.atn_pt_lo(I.lo), J.atn_pt_hi(I.hi)
                    NRMARG = 'roundB, qB, atanHiQ, atanLoQ, qHalfPiLo, qHalfPiHi'

                    def pt_rw(q):
                        out = []
                        if q >= 1:
                            out.append('if_pos (by norm_num [qB, roundB])')
                        else:
                            out.append('if_neg (by norm_num [qB, roundB])')
                            if q >= 0:
                                out.append('if_pos (by norm_num [qB, roundB])')
                            else:
                                out.append('if_neg (by norm_num [qB, roundB])')
                                if q >= -1:
                                    out.append('if_pos (by norm_num [qB, roundB])')
                                else:
                                    out.append('if_neg (by norm_num [qB, roundB])')
                        return ', '.join(out)

                    vlo_s, vhi_s = frac(vlo), frac(vhi)
                    L.append(f'lemma u{n}{tag}_vlit : roundOut u{n}{tag}.value = {ivqB(J.round_out(box["value"]))} := by')
                    L.append(f'  show roundOut (roundOut ⟨atnValueLoWide ⟨{ILq}, {IHb}⟩, atnValueHiWide ⟨{ILq}, {IHb}⟩⟩) = {ivqB(J.round_out(box["value"]))}')
                    L.append('  simp only [roundOut_idem]')
                    L.append(f'  rw [show atnValueLoWide ⟨{ILq}, {IHb}⟩ = ({vlo_s} : ℚ) from by')
                    L.append('        simp only [atnValueLoWide, atnPtLo]')
                    L.append(f'        rw [{pt_rw(I.lo)}]')
                    L.append(f'        norm_num [qB, {NRMARG}],')
                    L.append(f'      show atnValueHiWide ⟨{ILq}, {IHb}⟩ = ({vhi_s} : ℚ) from by')
                    L.append('        simp only [atnValueHiWide, atnPtHi]')
                    L.append(f'        rw [{pt_rw(I.hi)}]')
                    L.append(f'        norm_num [qB, {NRMARG}]]')
                    L.append('  simp only [roundOut]')
                    L.append('  apply QI_eq_of')
                    L.append(f'  · apply floor_div_eq_of <;> norm_num [{NRMARG}]')
                    L.append(f'  · apply ceil_div_eq_of <;> norm_num [{NRMARG}]')
                    L.append('')
                else:
                    lo_eq = ('atanHiQ' if I.lo <= 0 else 'atanLoQ', 'pos' if I.lo <= 0 else 'neg')
                    hi_eq = ('atanLoQ' if I.hi <= 0 else 'atanHiQ', 'pos' if I.hi <= 0 else 'neg')
                    L.append(f'lemma u{n}{tag}_vlit : roundOut u{n}{tag}.value = {ivqB(J.round_out(box["value"]))} := by')
                    L.append(f'  show roundOut (roundOut ⟨atnValueLo ⟨{ILq}, {IHb}⟩, atnValueHi ⟨{ILq}, {IHb}⟩⟩) = {ivqB(J.round_out(box["value"]))}')
                    L.append('  simp only [roundOut_idem]')
                    loIf = 'if_pos' if lo_eq[1] == 'pos' else 'if_neg'
                    hiIf = 'if_pos' if hi_eq[1] == 'pos' else 'if_neg'
                    L.append(f'  rw [show atnValueLo ⟨{ILq}, {IHb}⟩ = {lo_eq[0]} ({ILq}) from by')
                    L.append(f'        simp only [atnValueLo]; rw [{loIf} (by norm_num [qB, roundB])],')
                    L.append(f'      show atnValueHi ⟨{ILq}, {IHb}⟩ = {hi_eq[0]} ({IHb}) from by')
                    L.append(f'        simp only [atnValueHi]; rw [{hiIf} (by norm_num [qB, roundB])]]')
                    L.append('  simp only [roundOut]')
                    L.append('  apply QI_eq_of')
                    L.append('  · apply floor_div_eq_of <;> norm_num [roundB, qB, atanHiQ, atanLoQ]')
                    L.append('  · apply ceil_div_eq_of <;> norm_num [roundB, qB, atanHiQ, atanLoQ]')
                    L.append('')
                cond = 'if_pos' if (I.lo <= 0 and 0 <= I.hi) else 'if_neg'
                L.append(f'lemma u{n}{tag}_flit : u{n}{tag}.first = {ivqB(box["first"])} := by')
                L.append(f'  show roundOut ⟨(1 + max (({ILq}) ^ 2) (({IHb}) ^ 2))⁻¹, '
                         f'(1 + (if ({ILq}) ≤ 0 ∧ 0 ≤ ({IHb}) then 0 else min (({ILq}) ^ 2) (({IHb}) ^ 2)))⁻¹⟩ '
                         f'= {ivqB(box["first"])}')
                L.append(f'  rw [{cond} (by norm_num [qB, roundB])]')
                L.append('  simp only [roundOut]')
                L += FLOOR
                L.append('')
                if tag == 'b':
                    if is_wide:
                        A = J.atn_wide_b(box['r2'], box['R'])
                        Bq = frac(A)
                        condB = 'if_pos' if box['R'] <= 1 else 'if_neg'
                        if box['R'] <= 1:
                            lside = J.Q(2 * box['R'] / ((1 + box['R'] * box['R']) * (1 + box['r2'])))
                        else:
                            lside = J.Z + 1 / (1 + box['r2'])
                        rside = J.Fraction(13, 20)
                        mineq = 'min_eq_left' if lside <= rside else 'min_eq_right'
                        L.append(f'lemma u{n}{tag}_slit : u{n}{tag}.second = {ivqB(box["second"])} := by')
                        L.append(f'  show roundOut ⟨-atnWideB ({r2q}) ({Rq}), atnWideB ({r2q}) ({Rq})⟩ = {ivqB(box["second"])}')
                        L.append(f'  rw [show atnWideB ({r2q}) ({Rq}) = ({Bq} : ℚ) from by')
                        L.append(f'        unfold atnWideB; rw [{condB} (by norm_num [qB, roundB])]')
                        L.append(f'        rw [{mineq} (by norm_num [qB, roundB])]')
                        L.append('        norm_num [qB, roundB]]')
                        L.append('  simp only [roundOut]')
                        L += FLOOR
                        L.append('')
                    else:
                        L.append(f'lemma u{n}{tag}_slit : u{n}{tag}.second = {ivqB(box["second"])} := by')
                        L.append(f'  show roundOut ⟨-(2 * ({Rq}) / ((1 + ({Rq}) ^ 2) * (1 + ({r2q})))), '
                                 f'2 * ({Rq}) / ((1 + ({Rq}) ^ 2) * (1 + ({r2q})))⟩ = {ivqB(box["second"])}')
                        L.append('  simp only [roundOut]')
                        L += FLOOR
                        L.append('')

    def emit_channels(self, jet):
        L = self.lines
        jn = self.jn(jet)
        op = self.op_unfold(jet)
        # v
        if jet.kind in ('sqrt', 'inv', 'atn'):
            L.append(f'lemma {jn}_v : {jn}.v = {ivqB(jet.v)} := u{self.n_of(jet)}c_vlit')
            L.append('')
        else:
            self.lit_lemma(f'{jn}_v', f'{jn}.v', self.v_show(jet), self.child_lems(jet, 'v'),
                           jet.v, op)
        for gi in range(6):
            pre = None
            if jet.kind == 'coord':
                pre = 'if_pos rfl' if gi == jet.meta['i'] else 'if_neg (by decide)'
            self.lit_lemma(f'{jn}_g{gi}', f'{jn}.g {gi}', self.g_show(jet, gi),
                           self.child_lems(jet, f'g{gi}'), jet.g[gi], op, pre=pre)
        for a in range(6):
            for b in range(a + 1):
                self.lit_lemma(f'{jn}_e{a}{b}', f'{jn}.e {a} {b} h',
                               self.e_show(jet, a, b), self.child_lems(jet, f'e{a}{b}'),
                               jet.e[(a, b)], op, htype=f'({b} : Fin 6) ≤ {a}')
        # eL wrappers: canonical (b <= a) first, then the flips via eL6_comm
        for a in range(6):
            for b in range(a + 1):
                L.append(f'lemma {jn}_eL{a}{b} : eL6 {jn} {a} {b} = {ivqB(jet.e[(a, b)])} := by')
                L.append(f'  rw [show eL6 {jn} {a} {b} = {jn}.e {a} {b} (by decide) from by')
                L.append(f'    simp only [eL6]; rw [dif_pos (by decide)]]')
                L.append(f'  exact {jn}_e{a}{b} _')
        for a in range(6):
            for b in range(a + 1, 6):
                L.append(f'lemma {jn}_eL{a}{b} : eL6 {jn} {a} {b} = {ivqB(jet.e[(b, a)])} := by')
                L.append(f'  rw [eL6_comm {jn} {a} {b}]')
                L.append(f'  exact {jn}_eL{b}{a}')
        L.append('')

    def lit_lemma(self, name, lhs, body, rw, iv, op, htype=None, pre=None):
        L = self.lines
        hyp = f' (h : {htype})' if htype else ''
        L.append(f'lemma {name}{hyp} : {lhs} = {ivqB(iv)} := by')
        L.append(f'  show {body} = {ivqB(iv)}')
        if pre:
            L.append(f'  rw [{pre}]')
        if rw:
            L.append('  simp only [' + ', '.join(rw) + ']')
        L.append('  simp only [' + ', '.join(op) + ']')
        L.append(FLOOR_TAIL)
        L.append('')

    def emit_vbpb(self, jet):
        L = self.lines
        jn = self.jn(jet)
        vb = self.ctx.VB(jet)
        wq = ', '.join(f'wQv{k}' for k in range(6))
        L.append(f'lemma {jn}_VB : VBq6 {jn} = {ivq(vb)} := by')
        L.append(f'  show {self.vb_show(jet)} = {ivq(vb)}')
        L.append(f'  simp only [sum2q6, errq6, QInterval.iabs, Fin.sum_univ_six, {wq}, '
                 + ', '.join([f'{jn}_v'] + [f'{jn}_g{k}' for k in range(6)]
                             + [f'{jn}_eL{a}{b}' for a in range(6) for b in range(a + 1)]) + ']')
        L.append('  apply QI_eq_of <;> norm_num [qB, roundB]')
        L.append('')
        for pi in range(6):
            iv = self.ctx.PB(jet, pi)
            L.append(f'lemma {jn}_PB{pi} : PBq6 {jn} {pi} = {ivq(iv)} := by')
            L.append(f'  show {self.pb_show(jet, pi)} = {ivq(iv)}')
            L.append(f'  simp only [QInterval.iabs, Fin.sum_univ_six, {wq}, '
                     + ', '.join([f'{jn}_g{pi}'] + [f'{jn}_eL{pi}{k}' for k in range(6)]) + ']')
            L.append('  apply QI_eq_of <;> norm_num [qB, roundB]')
            L.append('')
        L.append(f'lemma {jn}_VBr : roundOut (VBq6 {jn}) = {ivqB(J.round_out(vb))} := by')
        L.append(f'  rw [{jn}_VB]')
        L.append('  simp only [roundOut]')
        L.append(FLOOR_TAIL)
        L.append('')


def build_smoke():
    ctx, bld, Jf1 = J.load_leaf()
    nj = []

    def push(j):
        nj.append(j)
        return j
    def kid(j, *cs):
        j.meta['children'] = cs
        return j
    j1 = push(J.j_rat(ctx, Fraction(1, 10)))
    j2 = push(J.j_coord(ctx, 0))
    j3 = push(kid(J.j_mul(ctx, j1, j2), j1, j2))
    j4 = push(kid(J.j_add(ctx, j3, j1), j3, j1))
    j5 = push(kid(J.j_neg(ctx, j4), j4))
    j6 = push(kid(J.j_sub(ctx, j1, j2), j1, j2))
    j7 = push(kid(J.j_sqrt(ctx, j4), j4))
    j8 = push(kid(J.j_atn(ctx, j4), j4))
    j9 = push(kid(J.j_inv(ctx, j4), j4))
    j10 = push(kid(J.j_mul(ctx, j7, j8), j7, j8))
    j11 = push(kid(J.j_add(ctx, j10, j9), j10, j9))
    j12 = push(kid(J.j_mul(ctx, j11, j6), j11, j6))
    print('smoke nodes', len(nj), [j.kind for j in nj])
    return ctx, nj


def main():
    args = sys.argv[1:]
    smoke = '--smoke' in args
    limit = int(args[args.index('--limit') + 1]) if '--limit' in args else None
    out = (os.path.join(_HERE, 'out', 'SmokeV2.lean') if smoke
           else os.path.join(_HERE, 'out', 'QITNPEA13031_N13_V2.lean'))
    if '--out' in args:
        out = args[args.index('--out') + 1]
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    if smoke:
        ctx, order = build_smoke()
    else:
        ctx, bld, Jf1 = J.load_leaf()
        order = list(bld.memo.values())
        rootj = J.j_neg(ctx, Jf1)
        rootj.meta['children'] = (Jf1,)
        order = order + [rootj]
        print('nodes', len(order))
    if limit is not None:
        order = order[:limit]
    nparts = int(args[args.index('--nparts') + 1]) if '--nparts' in args else 1
    part = int(args[args.index('--part') + 1]) if '--part' in args else 1
    em = Emitter(ctx, order)
    if nparts > 1 and not smoke:
        total = len(order)
        step = (total + nparts - 1) // nparts
        i0 = (part - 1) * step
        i1 = min(part * step, total)
        prev = None if part == 1 else f'Kepler.Text.TaylorSecond.Q6N13V2_P{part - 1}'
        lines = em.emit(i0=i0, i1=i1, header=(part == 1), prev=prev)
        out = os.path.join(_HERE, 'out', f'Q6N13V2_P{part}.lean')
        if part != nparts:
            lines.append('')
            lines.append('end Q6N13V2')
            lines.append('end Kepler.Text.TaylorSecond')
            with open(out, 'w') as fh:
                fh.write('\n'.join(lines) + '\n')
            print('emitted', out, len(lines), 'lines; nodes', i0 + 1, '..', i1)
            return
        order = order  # final part continues below with leafJet/slack/theorem
    else:
        lines = em.emit()
    L = lines
    if not smoke and (limit is None):
        ctx2, bld2, Jf12 = J.load_leaf()
        rootidx = len(order) - 1
        Jroot = order[rootidx - 1]
        s = J.slack(ctx2, order[rootidx])
        L.append(f'noncomputable def leafJet : HOL2Jet6 D c wQ (fun x => -{em.fn(Jroot)} x) := {em.jn(order[rootidx])}')
        L.append('')
        L.append(f'lemma leafJet_slackQ : (leafJet.v).lo - (sum2q6 leafJet + errq6 leafJet / 2) = {qlit(s)} := by')
        L.append(f'  show ({em.jn(order[rootidx])}.v).lo - (sum2q6 {em.jn(order[rootidx])} + '
                 f'errq6 {em.jn(order[rootidx])} / 2) = {qlit(s)}')
        L.append(f'  simp only [sum2q6, errq6, QInterval.iabs, Fin.sum_univ_six, '
                 + ', '.join(f'wQv{k}' for k in range(6)) + ', '
                 + ', '.join([f'{em.jn(order[rootidx])}_v']
                             + [f'{em.jn(order[rootidx])}_g{k}' for k in range(6)]
                             + [f'{em.jn(order[rootidx])}_eL{a}{b}' for a in range(6) for b in range(a + 1)]) + ']')
        L.append('  norm_num [qB, roundB]')
        L.append('')
        L.append('lemma hslack : 0 < slack6 leafJet := by')
        L.append('  have hq : (0 : ℚ) < (leafJet.v).lo - (sum2q6 leafJet + errq6 leafJet / 2) := by')
        L.append('    rw [leafJet_slackQ]; norm_num')
        L.append('  simp only [slack6]')
        L.append('  exact_mod_cast hq')
        L.append('')
        L.append(f'theorem case13031_n13_pass_v2 : ∀ x ∈ D, {em.fn(Jroot)} x < 0 := by')
        L.append('  intro x hx')
        L.append('  have h := pos_of_slack6 leafJet hseg hw6 hslack x hx')
        L.append(f'  change 0 < -{em.fn(Jroot)} x at h')
        L.append('  linarith')
        L.append('')
        L.append('#print axioms case13031_n13_pass_v2')
    elif smoke:
        rootidx = len(order) - 1
        rootj = order[rootidx]
        s = J.slack(ctx, rootj)
        L.append(f'lemma smoke_slack : slack6 {em.jn(rootj)} = ({qlit(s)} : ℝ) := by')
        L.append(f'  have hq : ({em.jn(rootj)}.v).lo - (sum2q6 {em.jn(rootj)} + '
                 f'errq6 {em.jn(rootj)} / 2) = {qlit(s)} := by')
        L.append(f'    show ({em.jn(rootj)}.v).lo - (sum2q6 {em.jn(rootj)} + '
                 f'errq6 {em.jn(rootj)} / 2) = {qlit(s)}')
        L.append(f'    simp only [sum2q6, errq6, QInterval.iabs, Fin.sum_univ_six, '
                 + ', '.join(f'wQv{k}' for k in range(6)) + ', '
                 + ', '.join([f'{em.jn(rootj)}_v']
                             + [f'{em.jn(rootj)}_g{k}' for k in range(6)]
                             + [f'{em.jn(rootj)}_eL{a}{b}' for a in range(6) for b in range(a + 1)]) + ']')
        L.append('    norm_num [qB, roundB]')
        L.append('  simp only [slack6]')
        L.append('  exact_mod_cast hq')
        L.append('')
        L.append('#print axioms smoke_slack')
    L.append('')
    L.append('end Q6N13V2')
    L.append('end Kepler.Text.TaylorSecond')
    with open(out, 'w') as fh:
        fh.write('\n'.join(lines) + '\n')
    print('emitted', out, len(lines), 'lines')


if __name__ == '__main__':
    main()
