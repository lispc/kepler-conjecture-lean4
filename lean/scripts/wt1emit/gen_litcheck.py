#!/usr/bin/env python3
"""gen_litcheck.py — emit one wt1 D1 leaf in the `Wt1LitCheck` form
(lane `wt1-litcheck-rollout-w1`, 2026-12-03).

Two forms, same `D` / `fTop` / `Top_pos` / `fTop_eq_*` declaration types as the
landed leaf:

* `--form B` (default): the per-leaf literal proofs become checker data
  (`ConstData`/`ArmData`/`NegArmData`/`MatanData2`/`DltData`) plus
  `decide +kernel` checks; the box-independent node lists and the 13 constant
  jets come from the tracked `Kepler.Text.TaylorCert.Wt1SharedDag` and the leaf
  keeps box data + literal data + `LitEnv` instantiations (~880 lines);
* `--form A`: the same data, but the node lists and constants are emitted into
  the leaf (~1,290 lines; the pilot's form, kept for A/B comparison).

The 221-box Phase 0 audit (`AUDIT.tsv`) found 60 negative `lkB` endpoints in 8
leaves and no zero endpoints; `Endpoint`/`NegArmData` cover the former, and a
zero endpoint is rejected loudly (it has no instance).

No `axiom` / `sorry` / `admit` / `native_decide` is ever emitted.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_m9 as G          # noqa: E402
import dcrep as R           # noqa: E402
import node_table as T      # noqa: E402

CONST_ORDER = ['SI', 'PI', 'MM1', 'MM2', 'C2', 'C4', 'C8', 'CN2', 'CH', 'CH0', 'CH0i',
               'C008', 'C112']
ARG_NAMES = ['TA', 'TB', 'TC', 'GA', 'GB', 'GC']
CONST_SRC = {
    'SI': ('sqrt2', 'Real.sqrt 2'),
    'PI': ('pi', 'Real.pi'),
    'MM1': ('mm1', 'Kepler.Text.mm1'),
    'MM2': ('mm2', 'Kepler.Text.mm2'),
    'C2': ('int', '((2 : ℤ) : ℝ)'),
    'C4': ('int', '((4 : ℤ) : ℝ)'),
    'C8': ('int', '((8 : ℤ) : ℝ)'),
    'CN2': ('int', '(((-2 : ℤ)) : ℝ)'),
    'CH': ('rat', '((1 : ℕ) / (2 : ℕ) : ℝ)'),
    'CH0': ('rat', '((63 : ℕ) / (50 : ℕ) : ℝ)'),
    'CH0i': ('rat', '((50 : ℕ) / (13 : ℕ) : ℝ)'),
    'C008': ('rat', '((1 : ℕ) / (125 : ℕ) : ℝ)'),
    'C112': ('rat', '((1 : ℕ) / (12 : ℕ) : ℝ)'),
}


def dcl(t):
    return G.dcl(t)


def ri(n):
    return G.ri(n)


def dcjet_lit(v, parts):
    return ('⟨%s, fun i => match i with\n  | 0 => %s\n  | 1 => %s\n  | 2 => %s⟩'
            % (dcl(v), dcl(parts[0]), dcl(parts[1]), dcl(parts[2])))


def e_const(name, D):
    return ('  ⟨0, 0, 0, some (⟨J%s, f%s, J%s_mem %s⟩ : T2Lit %s)⟩'
            % (name, name, name, D, D))


def e_coord(a):
    return '  ⟨1, %d, 0, none⟩' % a


def e_bin(tag, ia, ib):
    return '  ⟨%d, %d, %d, none⟩' % (tag, ia, ib)


def e_inv(ia):
    return '  ⟨5, %d, 0, none⟩' % ia


def e_lit(jname, fname, memname, D):
    return '  ⟨0, 0, 0, some (⟨%s, %s, %s⟩ : T2Lit %s)⟩' % (jname, fname, memname, D)


def list_def(name, D, lines):
    body = ',\n'.join(lines)
    return 'noncomputable def %s : List (T2Node %s) := [\n%s\n]\n' % (name, D, body)


def build_entries(nodes, pass_tag):
    D = 'D' if pass_tag == 'B' else 'Dpt'
    entries = []
    idx = {}
    for c in CONST_ORDER:
        idx[c] = len(entries)
        entries.append((c, e_const(c, D)))
    for n in nodes:
        name, kind, a, b = n
        if kind in ('constI', 'constDC', 'constQ'):
            continue
        if kind == 'coord':
            idx[name] = len(entries)
            entries.append((name, e_coord(a)))
            continue
        if name == 'Dlt':
            if pass_tag == 'B':
                ia, ib = idx[a], idx[b]
                idx['DltN'] = len(entries)
                entries.append(('DltN', e_bin(3, ia, ib)))
                idx['Dlt'] = len(entries)
                entries.append(('Dlt', e_lit('JDlt', 'fDlt', 'JDlt_mem', D)))
            else:
                ia, ib = idx[a], idx[b]
                idx[name] = len(entries)
                entries.append((name, e_bin(3, ia, ib)))
            continue
        if kind == 'matan':
            idx[name] = len(entries)
            entries.append((name, e_lit('J%s_%s' % (name, pass_tag), 'f%s' % name,
                                        'J%s_%s_mem' % (name, pass_tag), D)))
            continue
        if kind == 'mul':
            idx[name] = len(entries)
            entries.append((name, e_bin(4, idx[a], idx[b])))
        elif kind == 'add':
            idx[name] = len(entries)
            entries.append((name, e_bin(2, idx[a], idx[b])))
        elif kind == 'sub':
            idx[name] = len(entries)
            entries.append((name, e_bin(3, idx[a], idx[b])))
        elif kind == 'inv':
            idx[name] = len(entries)
            entries.append((name, e_inv(idx[a])))
        else:
            raise SystemExit('unknown kind %r %r' % (name, kind))
    return entries, idx


# ---------------------------------------------------------------- LitCheck data
def sqrt_data(pt):
    clamped = R.dClamp0(pt)
    K = (clamped[0] + 201) // 2
    d = 2 * K - clamped[0]
    nlo = max(clamped[1], 0) << d
    nhi = max(clamped[2], 0) << d
    S = R.dSqrt(pt)
    rlo, rhin = S[1], S[2]
    return dict(A=pt, K=K, rlo=rlo, rhi=rhin - 1, nlo=nlo, nhi=nhi, out=S)


DUMMY_SQRT = dict(A=R.dInt(0), K=0, rlo=0, rhi=0, nlo=0, nhi=0, out=R.dInt(0))


def sqrt_lit(d):
    return ('{ A := %s, K := %s, rlo := %d, rhi := %d, nlo := %d, nhi := %d }'
            % (dcl(d['A']), ri(d['K']), d['rlo'], d['rhi'], d['nlo'], d['nhi']))


def arm_lit(kind, pt, Mv, S, Si):
    return ('{ kind := .%s, A := %s, Mv := %s, S := %s, Si := %s }'
            % (kind, dcl(pt), dcl(Mv), sqrt_lit(S), sqrt_lit(Si)))


def neg_lit(pt, p, Mv):
    ql, qh = p['ql'], p['qh']
    return ('{ A := %s, qn := %d, qd := %d, rn := %d, rd := %d, Mv := %s }'
            % (dcl(pt), ql.numerator, ql.denominator,
               qh.numerator, qh.denominator, dcl(Mv)))


def endpoint_def(pl_ep, pt, Mv, suf):
    """Return (def-line, name, kind) for one `Endpoint` (`.pos` / `.neg`)."""
    name = 'ed_%s' % suf
    if pl_ep['kind'] == 'pos':
        kind = {'d9': 'd9', 'wp': 'wp', 'u9': 'u9', 'mir': 'mir'}[pl_ep['arm']]
        S = sqrt_data(pt)
        Si = sqrt_data(R.dInv(pt)) if kind == 'mir' else DUMMY_SQRT
        line = 'def %s : Endpoint := .pos %s\n' % (name, arm_lit(kind, pt, Mv, S, Si))
        return line, name, kind
    if pl_ep['kind'] == 'neg':
        line = 'def %s : Endpoint := .neg %s\n' % (name, neg_lit(pt, pl_ep, Mv))
        return line, name, 'lkB'
    raise SystemExit('zero endpoint not covered by the 221 audit: %r' % (pl_ep,))


def matan_block(out, name, argname, pass_tag, plan, A, lit, part):
    pname = '%s_%s' % (name, pass_tag)
    D = 'D' if pass_tag == 'B' else 'Dpt'
    fname = 'f%s' % name
    lo_line, lo_name, _ = endpoint_def(plan['lo'], G.pt_lo(A), plan['MvLo'], pname + '_lo')
    hi_line, hi_name, _ = endpoint_def(plan['hi'], G.pt_hi(A), plan['MvHi'], pname + '_hi')
    out.append(lo_line)
    out.append(hi_line)
    hull = {'pos': 'pos', 'neg': 'neg', 'cross': 'cross'}[plan['arm']]
    out.append('def md_%s : MatanData2 := { A := %s, MvLo := %s, MvHi := %s, H := %s, lo := %s, hi := %s, hull := .%s }\n'
               % (pname, dcl(A), dcl(plan['MvLo']), dcl(plan['MvHi']), dcl(plan['H']),
                  lo_name, hi_name, hull))
    out.append('theorem md_%s_ok : matanCheck2 md_%s = true := by decide +kernel\n'
               % (pname, pname))
    jargs = '%s_lit_%s' % (argname, pass_tag)
    out.append('noncomputable def J%s : DCJet := matanHull %s %s %s %s\n'
               % (pname, jargs, dcl(plan['MvLo']), dcl(plan['MvHi']), dcl(plan['H'])))
    out.append('theorem J%s_mem : JetMem J%s %s %s :=\n'
               '  matanCheck2_sound md_%s md_%s_ok (h%s_%s) (by decide)\n'
               % (pname, pname, fname, D, pname, pname, pass_tag, argname))




HELPER_NOTE = '''
/-- Extract the `JetMem` of a prefix fold whose root function is pinned by `rfl`. -/
-- (now the shared `Wt1LitCheck.jetMem_of_run`)
'''


def emit_prefix(out, pass_tag, argname, Dexpr, corelist, k, lit, part, fname):
    defname = '%s_lit_%s' % (argname, pass_tag)
    out.append('noncomputable def %s : DCJet := %s\n'
               % (defname, dcjet_lit(lit[argname], part[argname])))
    out.append('theorem run%s_%s : t2RunIs (⟨B%s, %s.take %d⟩ : T2Pass %s) %s = true := by\n'
               '  decide +kernel\n'
               % (pass_tag, argname, 'box' if pass_tag == 'B' else 'pt', corelist, k,
                  Dexpr, defname))
    out.append('theorem h%s_%s : JetMem %s %s %s :=\n'
               '  jetMem_of_run %s hbox%s run%s_%s (by rfl)\n'
               % (pass_tag, argname, defname, fname, Dexpr,
                  'Bbox' if pass_tag == 'B' else 'Bpt',
                  pass_tag, pass_tag, argname))


const_src_for = {
    'SI': ('.sqrt2', 'SIbr'),
    'PI': ('.pi', 'PIbr'),
    'MM1': ('.mm1', 'MM1br'),
    'MM2': ('.mm2', 'MM2br'),
    'C2': ('.int 2', 'dInt 2'),
    'C4': ('.int 4', 'dInt 4'),
    'C8': ('.int 8', 'dInt 8'),
    'CN2': ('.int (-2)', 'dInt (-2)'),
    'CH': ('.ratN 1 2', 'dDiv (dInt 1) (dInt 2)'),
    'CH0': ('.ratN 63 50', 'dDiv (dInt 63) (dInt 50)'),
    'CH0i': ('.ratN 50 13', 'dDiv (dInt 50) (dInt 13)'),
    'C008': ('.ratN 1 125', 'dDiv (dInt 1) (dInt 125)'),
    'C112': ('.ratN 1 12', 'dDiv (dInt 1) (dInt 12)'),
}


JDEF = {
    'SI': 'constDC SIbr (Real.sqrt 2)',
    'PI': 'constDC PIbr (Real.pi)',
    'MM1': 'constDC MM1br (mm1)',
    'MM2': 'constDC MM2br (mm2)',
    'C2': 'DCJetKit.const (2 : ℤ)',
    'C4': 'DCJetKit.const (4 : ℤ)',
    'C8': 'DCJetKit.const (8 : ℤ)',
    'CN2': 'constDC (dInt (-2 : ℤ)) (-2 : ℝ)',
    'CH': 'constDC (dDiv (dInt 1) (dInt 2)) (1 / 2 : ℝ)',
    'CH0': 'constDC (dDiv (dInt 63) (dInt 50)) (63 / 50 : ℝ)',
    'CH0i': 'constDC (dDiv (dInt 50) (dInt 13)) (50 / 13 : ℝ)',
    'C008': 'constDC (dDiv (dInt 1) (dInt 125)) (1 / 125 : ℝ)',
    'C112': 'constDC (dDiv (dInt 1) (dInt 12)) (1 / 12 : ℝ)',
}


def env_def(tag, D, nodes):
    names = [n[0] for n in nodes if n[1] == 'matan']
    lines = []
    if tag == 'B':
        lines.append('  dlt := dltLitB')
        suf = 'b'
        struct = 'LitEnvB'
        name = 'litEnvB'
    else:
        suf = 'p'
        struct = 'LitEnvP'
        name = 'litEnvP'
    for nm in names:
        arg = {'MtA': 'TA', 'MtB': 'TB', 'MtC': 'TC',
               'MgA': 'GA', 'MgB': 'GB', 'MgC': 'GC'}[nm]
        jn = 'J%s_%s' % (nm, tag)
        lines.append('  %s%s := ⟨%s, fun x => matan (f%s x), %s_mem⟩'
                     % (nm, suf, jn, arg, jn))
    return ('noncomputable def %s : Kepler.Text.TaylorCert.Wt1SharedDag.%s %s :=\n  { %s }\n'
            % (name, struct, D, '\n    '.join(lines)))


def emit_consts(out, litconst):
    out.append('\n/-! ## 2. The shared constant jets (LitCheck data) -/\n')
    for name in CONST_ORDER:
        V = litconst[name]
        src, Vexpr = const_src_for[name]
        out.append('def J%s : DCJet := %s\n' % (name, JDEF[name]))
        out.append('def c%s : ConstData := { V := %s, src := %s }\n'
                   % (name, dcl(V), src))
        out.append('theorem c%s_ok : constCheck c%s = true := by decide\n' % (name, name))
        out.append('theorem J%s_mem (E : Set (Fin 3 → ℝ)) : JetMem J%s f%s E :=\n'
                   '  constCheck_sound\' c%s c%s_ok f%s (by funext x; simp [c%s, f%s, ConstSrc.toFun, ConstSrc.val]) E\n'
                   % (name, name, name, name, name, name, name, name))


def render(rec, form='A'):
    mns = 'Zero' if rec['mode'] == 'zero' else 'One'
    nodes = G.nodes_for(rec['mode'])
    box = G.box_data(rec)
    litconst = G.leaf_lits(box, 'I')
    nlo, nhi, lo200, hi200 = G.dlt_corner(box)
    dlt_lit = (200, lo200, hi200)
    litB, partB, plansB = G.compute(nodes, litconst, dlt_lit)
    litDltN = R.dSub(litB['DltA'], litB['X4X5X6'])
    partDltN = [R.dAdd(partB['DltA'][i], R.dNeg(partB['X4X5X6'][i])) for i in range(3)]
    litP, partP, plansP = G.compute(nodes, G.leaf_lits(box, 'P'))

    out = []
    G.emit_header(out, rec)
    # imports: the LitCheck layer + the two landed leaves it does not pull in
    if form == 'A':
        out[0] = (out[0]
                  .replace('''import Kepler.Text.TaylorSecond.DCJet
import Kepler.Text.TaylorSecond.LeafKit
import Kepler.Text.TaylorSecond.DCSqrtLit
import Kepler.Text.TaylorSecond.DltCornerWide
import Kepler.Text.TaylorSecond.DCMatanMono
import Kepler.Text.TaylorSecond.MatanC1
import Kepler.Text.TaylorSecond.W1aFJet
import Kepler.Nli.Banks.Cell3.NliBanks21
''', '''import Kepler.Text.TaylorCert.Wt1LitCheck
import Kepler.Text.TaylorSecond.W1aFJet
''')
                  .replace('open scoped Topology ContDiff\n',
                           'open scoped Topology ContDiff\n'
                           'open Kepler.Text.TaylorCert.Wt1LitCheck\n'
                           'open Kepler.Text.TaylorCert.DcT2\n'))
    else:
        out[0] = (out[0]
                  .replace('''import Kepler.Text.TaylorSecond.DCJet
import Kepler.Text.TaylorSecond.LeafKit
import Kepler.Text.TaylorSecond.DCSqrtLit
import Kepler.Text.TaylorSecond.DltCornerWide
import Kepler.Text.TaylorSecond.DCMatanMono
import Kepler.Text.TaylorSecond.MatanC1
import Kepler.Text.TaylorSecond.W1aFJet
import Kepler.Nli.Banks.Cell3.NliBanks21
''', '''import Kepler.Text.TaylorCert.Wt1SharedDag
import Kepler.Text.TaylorSecond.W1aFJet
''')
                  .replace('open scoped Topology ContDiff\n',
                           'open scoped Topology ContDiff\n'
                           'open Kepler.Text.TaylorCert.Wt1LitCheck\n'
                           'open Kepler.Text.TaylorCert.DcT2\n'
                           'open Kepler.Text.TaylorCert.Wt1SharedDag\n'))
    # the three bracket constants (the LitCheck proves their membership)
    out.append('''
/-- `MM1` bracket, outward on `2^-200` from `lk_mm1_mem`. -/
def MM1br : DC := ⟨(200 : ℤ), (%s : ℤ), (%s : ℤ)⟩

/-- `MM2` bracket, outward on `2^-200` from `lk_mm2_mem`. -/
def MM2br : DC := ⟨(200 : ℤ), (%s : ℤ), (%s : ℤ)⟩
''' % (ri(G.fl(G.F(10120808, 10 ** 7))), ri(G.ce(G.F(10120809, 10 ** 7))),
          ri(G.fl(G.F(2541450, 10 ** 8))), ri(G.ce(G.F(2541451, 10 ** 8)))))
    G.emit_fdefs(out, nodes)
    G.emit_bridge(out, rec['mode'])
    if form == 'A':
        emit_consts(out, litconst)

    # ================= box pass =================
    out.append('\n/-! ## 3. Box pass — the T2 certificate -/\n')
    out.append('def Bbox : Fin 3 → DC := fun i => match i with | 0 => I4 | 1 => I5 | 2 => I6\n')
    out.append('def KW : ℤ := 201\n')
    out.append('''theorem hboxB : ∀ x ∈ D, ∀ i, (Bbox i).mem (x i) := by
  intro x hx i
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2
''')
    # Dlt data
    (lo4, hi4), (lo5, hi5), (lo6, hi6) = box
    out.append('''
/-! ### 3b. The `Dlt` corner (`LitCheck`) -/

def DltCorner : DC := ⟨(200 : ℤ), (%s : ℤ), (%s : ℤ)⟩
def dltLo : Fin 3 → ℤ
  | 0 => (%s : ℤ)
  | 1 => (%s : ℤ)
  | 2 => (%s : ℤ)
def dltHi : Fin 3 → ℤ
  | 0 => (%s : ℤ)
  | 1 => (%s : ℤ)
  | 2 => (%s : ℤ)
def dltData : DltData := { V := DltCorner, lo := dltLo, hi := dltHi }
theorem dltData_ok : dltCheck dltData = true := by decide +kernel

theorem fDlt_eq_delta (y : Fin 3 → ℝ) :
    fDlt y = deltaX (y 0 * y 0) 2 (y 1 * y 1) 2 (y 2 * y 2) 2 := by
  simp only [fDlt, fDltA, fCN2S2, fC4S1, fS2, fS2a, fX4sq, fX5sq, fX6sq,
    fS1, fS1a, fX4X5, fX4X6, fX5X6, fX4X5X6, fX4, fX5, fX6, fY4, fY5, fY6, fCN2, fC4]
  unfold deltaX
  ring

theorem DltCorner_mem : ∀ x ∈ D, DltCorner.mem (fDlt x) := by
  intro x hx
  have hx' : x ∈ dltData.box := by
    simpa only [DltData.box, dltData, dltLo, dltHi, D, I4, I5, I6] using hx
  have h := dltCheck_sound dltData dltData_ok x hx'
  rwa [show deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 = fDlt x
    from (fDlt_eq_delta x).symm] at h
''' % (ri(lo200), ri(hi200), ri(lo4), ri(lo5), ri(lo6), ri(hi4), ri(hi5), ri(hi6)))

    entriesB, idxB = build_entries(nodes, 'B')
    namesB = [n for n, _ in entriesB]
    iDltN = namesB.index('DltN')
    iLastArg = max(idxB[a] for a in ARG_NAMES)
    pre_lines = [l for _, l in entriesB[:iDltN + 1]]
    core_lines = [l for _, l in entriesB[:iLastArg + 1]]
    out.append('/-! ### 3a. The node list, staged so each literal proof can use the\n'
               '`JetMem` of its own argument prefix. -/\n')
    if form == 'A':
        out.append(list_def('nodesPreB', 'D', pre_lines))
    else:
        out.append('noncomputable def nodesPreB : List (T2Node D) := Kepler.Text.TaylorCert.Wt1SharedDag.' + mns + '.nodesPreB D\n')
    out.append('noncomputable def DltN_lit : DCJet := %s\n'
               % dcjet_lit(litDltN, partDltN))
    out.append('theorem runB_DltN : t2RunIs (⟨Bbox, nodesPreB⟩ : T2Pass D) DltN_lit = true := by\n'
               '  decide +kernel\n')
    out.append('theorem hB_DltN : JetMem DltN_lit fDlt D :=\n'
               '  jetMem_of_run Bbox hboxB runB_DltN (by rfl)\n')
    out.append('noncomputable def JDlt : DCJet := ⟨DltCorner, DltN_lit.part⟩\n')
    out.append('''theorem JDlt_mem : JetMem JDlt fDlt D := by
  refine ⟨hB_DltN.1, ?_, ?_⟩
  · simpa [JDlt] using DltCorner_mem
  · intro x hx i
    simpa [JDlt] using hB_DltN.2.2 x hx i
''')
    mid_lines = [l for _, l in entriesB[iDltN + 1:iLastArg + 1]]
    if form == 'A':
        out.append('noncomputable def nodesCoreB : List (T2Node D) := nodesPreB ++ [\n%s\n]\n'
                   % ',\n'.join(mid_lines))
    else:
        out.append('def dltLitB : T2Lit D := ⟨JDlt, fDlt, JDlt_mem⟩\n')
        out.append('noncomputable def nodesCoreB : List (T2Node D) := Kepler.Text.TaylorCert.Wt1SharedDag.' + mns + '.nodesCoreB D dltLitB\n')
    for a in ARG_NAMES:
        emit_prefix(out, 'B', a, 'D', 'nodesCoreB', idxB[a] + 1, litB, partB, 'f%s' % a)
    for n in nodes:
        if n[1] == 'matan':
            matan_block(out, n[0], n[2], 'B', plansB[n[0]], litB[n[2]], litB, partB)
    tail_lines = [l for _, l in entriesB[iLastArg + 1:]]
    if form == 'A':
        out.append('noncomputable def nodesB : List (T2Node D) := nodesCoreB ++ [\n%s\n]\n'
                   % ',\n'.join(tail_lines))
    else:
        out.append(env_def('B', 'D', nodes))
        out.append('noncomputable def nodesB : List (T2Node D) := Kepler.Text.TaylorCert.Wt1SharedDag.' + mns + '.nodesB D litEnvB\n')
    out.append('noncomputable def rootB : DCJet := %s\n'
               % dcjet_lit(litB['Top'], partB['Top']))
    out.append('theorem runB : t2RunIs (⟨Bbox, nodesB⟩ : T2Pass D) rootB = true := by\n'
               '  decide +kernel\n')
    out.append('theorem hB_root : JetMem rootB fTop D :=\n'
               '  jetMem_of_run Bbox hboxB runB (by rfl)\n')

    # ================= point pass =================
    out.append('\n/-! ## 4. Point pass — the T2 certificate -/\n')
    for i in range(3):
        out.append('def P%d : DC := ⟨(201 : ℤ), ((%s) + (%s)), ((%s) + (%s))⟩'
                   % (i + 4, ri(box[i][0]), ri(box[i][1]), ri(box[i][0]), ri(box[i][1])))
        out.append('theorem P%d_mem : P%d.mem (c %d) := by' % (i + 4, i + 4, i))
        out.append('  have h : c%d = (((%s) : ℝ) + ((%s) : ℝ)) * (2 : ℝ) ^ (-(201 : ℤ)) := by'
                   % (i, ri(box[i][0]), ri(box[i][1])))
        out.append('    simp only [c%d, s2]' % i)
        out.append('  change (((%s) + (%s) : ℤ) : ℝ) * (2 : ℝ) ^ (-(201 : ℤ)) ≤ c%d ∧'
                   % (ri(box[i][0]), ri(box[i][1]), i))
        out.append('    c%d ≤ (((%s) + (%s) : ℤ) : ℝ) * (2 : ℝ) ^ (-(201 : ℤ))'
                   % (i, ri(box[i][0]), ri(box[i][1])))
        out.append('  rw [h]; constructor <;> norm_num\n')
    out.append('def Bpt : Fin 3 → DC := fun i => match i with | 0 => P4 | 1 => P5 | 2 => P6\n')
    out.append('''theorem hboxP : ∀ x ∈ Dpt, ∀ i, (Bpt i).mem (x i) := by
  intro x hx i
  rw [show x = c from hx]
  fin_cases i
  · exact P4_mem
  · exact P5_mem
  · exact P6_mem
''')
    entriesP, idxP = build_entries(nodes, 'P')
    namesP = [n for n, _ in entriesP]
    iLastArgP = max(idxP[a] for a in ARG_NAMES)
    coreP = [l for _, l in entriesP[:iLastArgP + 1]]
    if form == 'A':
        out.append(list_def('nodesCoreP', 'Dpt', coreP))
    else:
        out.append('noncomputable def nodesCoreP : List (T2Node Dpt) := Kepler.Text.TaylorCert.Wt1SharedDag.' + mns + '.nodesCoreP Dpt\n')
    for a in ARG_NAMES:
        emit_prefix(out, 'P', a, 'Dpt', 'nodesCoreP', idxP[a] + 1, litP, partP, 'f%s' % a)
    for n in nodes:
        if n[1] == 'matan':
            matan_block(out, n[0], n[2], 'P', plansP[n[0]], litP[n[2]], litP, partP)
    tailP = [l for _, l in entriesP[iLastArgP + 1:]]
    if form == 'A':
        out.append('noncomputable def nodesP : List (T2Node Dpt) := nodesCoreP ++ [\n%s\n]\n'
                   % ',\n'.join(tailP))
    else:
        out.append(env_def('P', 'Dpt', nodes))
        out.append('noncomputable def nodesP : List (T2Node Dpt) := Kepler.Text.TaylorCert.Wt1SharedDag.' + mns + '.nodesP Dpt litEnvP\n')
    out.append('noncomputable def rootP : DCJet := %s\n'
               % dcjet_lit(litP['Top'], partP['Top']))
    out.append('theorem runP : t2RunIs (⟨Bpt, nodesP⟩ : T2Pass Dpt) rootP = true := by\n'
               '  decide +kernel\n')
    out.append('theorem hP_root : JetMem rootP fTop Dpt :=\n'
               '  jetMem_of_run Bpt hboxP runP (by rfl)\n')

    # ================= terminal =================
    out.append(f'''
/-! ## 5. The T2 terminal -/

def wz : Fin 3 → ℤ := fun i => match i with | 0 => wz0 | 1 => wz1 | 2 => wz2

def KZ : ℤ := 1024

theorem kP : rootP.value.k ≤ KZ := by decide
theorem k0 : (rootB.part 0).k ≤ KZ - KW := by decide
theorem k1 : (rootB.part 1).k ≤ KZ - KW := by decide
theorem k2 : (rootB.part 2).k ≤ KZ - KW := by decide

theorem slack : 0 < t2SlackZ rootP.value (rootB.part 0) (rootB.part 1)
    (rootB.part 2) wz0 wz1 wz2 KW KZ := by
  decide +kernel

theorem wrep0 : w 0 = ((wz0 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w0, wz0, KW, s2]
theorem wrep1 : w 1 = ((wz1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w1, wz1, KW, s2]
theorem wrep2 : w 2 = ((wz2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(KW : ℤ)) := by
  norm_num [w, w2, wz2, KW, s2]

theorem Top_pos : ∀ x ∈ D, 0 < fTop x := by
  exact t2Terminal_sound (f := fTop) (D := D) (c := c) (w := w)
    (rP := rootP) (rB := rootB) (wz := wz) (KW := KW) (KZ := KZ)
    c_mem seg_mem hB_root.1 w_abs (hP_root.2.1 c rfl) hB_root.2.2
    wrep0 wrep1 wrep2 kP k0 k1 k2 slack

#print axioms c_mem
#print axioms seg_mem
#print axioms w_abs
#print axioms DltCorner_mem
#print axioms JDlt_mem
#print axioms Top_pos
#print axioms {G.BRIDGE.get('name', 'fTop_eq_w1F3Z')}

end
end {rec['id']}
end Kepler.Text.TaylorSecond
''')
    return '\n'.join(out) + '\n'


def main(argv):
    ident = None
    outp = None
    form = 'B'
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--id':
            ident = argv[i + 1]; i += 2
        elif a == '--out':
            outp = argv[i + 1]; i += 2
        elif a == '--form':
            form = argv[i + 1]; i += 2
        else:
            raise SystemExit('unknown arg %r' % a)
    boxes = G.load_boxes()
    rec = G.find_box(boxes, ident=ident)
    text = render(rec, form=form)
    if outp:
        with open(outp, 'w') as fh:
            fh.write(text)
        print('wrote %s  %d lines  mode=%s  form=%s'
              % (outp, text.count('\n'), rec['mode'], form))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
