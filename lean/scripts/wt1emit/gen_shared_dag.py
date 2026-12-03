#!/usr/bin/env python3
"""gen_shared_dag.py — emit `Kepler/Text/TaylorCert/Wt1SharedDag.lean`, the
box-independent part of the wt1 `LitCheck` leaves (lane wt1-litcheck-rollout-w1,
Phase 1b).

Contains, for the two tree modes (`zero` = 156 leaves, `one` = 65 leaves):

* the 149 slot-function defs that the node list's literal entries depend on
  (`fPos` / `fFirstPos` / `fTop` are mode-dependent and stay in the leaf);
* the 13 shared constant jets (`J*`, their `ConstData`, `constCheck` proof and
  `JetMem` for every `E`);
* `LitEnv` — the leaf-dependent `T2Lit`s (Dlt + 12 matan: box/point);
* the five staged node lists per mode (`nodesPreB`, `nodesCoreB`, `nodesB`,
  `nodesCoreP`, `nodesP`) as functions of `D` and the `LitEnv`.

The generators are untrusted: every literal is re-checked by the kernel in the
leaf (`decide +kernel`) and every `JetMem` comes from a landed/theorem-carrying
`LitEnv` field.  No `axiom` / `sorry` / `admit` / `native_decide`.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_m9 as G          # noqa: E402
import dcrep as R           # noqa: E402


def dcl(t):
    return G.dcl(t)


CONST_ORDER = ['SI', 'PI', 'MM1', 'MM2', 'C2', 'C4', 'C8', 'CN2', 'CH', 'CH0', 'CH0i',
               'C008', 'C112']
CONST_SRC = {
    'SI': '.sqrt2', 'PI': '.pi', 'MM1': '.mm1', 'MM2': '.mm2',
    'C2': '.int 2', 'C4': '.int 4', 'C8': '.int 8', 'CN2': '.int (-2)',
    'CH': '.ratN 1 2', 'CH0': '.ratN 63 50', 'CH0i': '.ratN 50 13',
    'C008': '.ratN 1 125', 'C112': '.ratN 1 12',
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
MATAN = ['MtA', 'MtB', 'MtC', 'MgA', 'MgB', 'MgC']
ARG = {'MtA': 'TA', 'MtB': 'TB', 'MtC': 'TC', 'MgA': 'GA', 'MgB': 'GB', 'MgC': 'GC'}


def e_const(name, D):
    return ('  ⟨0, 0, 0, some (⟨J%s, f%s, J%s_mem %s⟩ : T2Lit %s)⟩'
            % (name, name, name, D, D))


def e_coord(a):
    return '  ⟨1, %d, 0, none⟩' % a


def e_bin(tag, ia, ib):
    return '  ⟨%d, %d, %d, none⟩' % (tag, ia, ib)


def e_inv(ia):
    return '  ⟨5, %d, 0, none⟩' % ia


def e_lit(expr, D):
    return '  ⟨0, 0, 0, some %s⟩' % expr


def build(nodes, pass_tag, D='D'):
    """[(name, line, kind)] — the same entry order as the A generator."""

    entries = []
    idx = {}
    for c in CONST_ORDER:
        idx[c] = len(entries)
        entries.append((c, e_const(c, D), 'const'))
    for n in nodes:
        name, kind, a, b = n
        if kind in ('constI', 'constDC', 'constQ'):
            continue
        if kind == 'coord':
            idx[name] = len(entries)
            entries.append((name, e_coord(a), 'coord'))
            continue
        if name == 'Dlt':
            if pass_tag == 'B':
                ia, ib = idx[a], idx[b]
                idx['DltN'] = len(entries)
                entries.append(('DltN', e_bin(3, ia, ib), 'op'))
                idx['Dlt'] = len(entries)
                entries.append(('Dlt', e_lit('dl', D), 'leaf'))
            else:
                ia, ib = idx[a], idx[b]
                idx[name] = len(entries)
                entries.append((name, e_bin(3, ia, ib), 'op'))
            continue
        if kind == 'matan':
            idx[name] = len(entries)
            suf = 'b' if pass_tag == 'B' else 'p'
            entries.append((name, e_lit('E.%s%s' % (name, suf), D), 'leaf'))
            continue
        if kind == 'mul':
            idx[name] = len(entries)
            entries.append((name, e_bin(4, idx[a], idx[b]), 'op'))
        elif kind == 'add':
            idx[name] = len(entries)
            entries.append((name, e_bin(2, idx[a], idx[b]), 'op'))
        elif kind == 'sub':
            idx[name] = len(entries)
            entries.append((name, e_bin(3, idx[a], idx[b]), 'op'))
        elif kind == 'inv':
            idx[name] = len(entries)
            entries.append((name, e_inv(idx[a]), 'op'))
        else:
            raise SystemExit('unknown kind %r %r' % (name, kind))
    return entries, idx


def mode_blocks(out, nodes, mname):
    """Emit the five staged node lists of one mode in namespace `mname`."""
    nB, iB = build(nodes, 'B', 'D')
    nP, iP = build(nodes, 'P', 'D')
    namesB = [n for n, _, _ in nB]
    iDltN = namesB.index('DltN')
    ARGS = ['TA', 'TB', 'TC', 'GA', 'GB', 'GC']
    iLastArg = max(iB[a] for a in ARGS)
    out.append('namespace %s\n' % mname)
    out.append('noncomputable def nodesPreB (D : Set (Fin 3 → ℝ)) : List (T2Node D) := [\n%s\n]\n'
               % ',\n'.join(l for _, l, _ in nB[:iDltN + 1]))
    mid = [l for _, l, _ in nB[iDltN + 1:iLastArg + 1]]
    out.append('noncomputable def nodesCoreB (D : Set (Fin 3 → ℝ)) (dl : T2Lit D) :\n'
               '    List (T2Node D) := nodesPreB D ++ [\n%s\n]\n' % ',\n'.join(mid))
    tail = [l for _, l, _ in nB[iLastArg + 1:]]
    out.append('noncomputable def nodesB (D : Set (Fin 3 → ℝ)) (E : LitEnvB D) :\n'
               '    List (T2Node D) := nodesCoreB D E.dlt ++ [\n%s\n]\n' % ',\n'.join(tail))
    namesP = [n for n, _, _ in nP]
    iLastArgP = max(iP[a] for a in ARGS)
    coreP = [l for _, l, _ in nP[:iLastArgP + 1]]
    out.append('noncomputable def nodesCoreP (D : Set (Fin 3 → ℝ)) :\n'
               '    List (T2Node D) := [\n%s\n]\n' % ',\n'.join(coreP))
    tailP = [l for _, l, _ in nP[iLastArgP + 1:]]
    out.append('noncomputable def nodesP (D : Set (Fin 3 → ℝ)) (E : LitEnvP D) :\n'
               '    List (T2Node D) := nodesCoreP D ++ [\n%s\n]\n' % ',\n'.join(tailP))
    out.append('end %s\n' % mname)


def render():
    boxes = G.load_boxes()
    zero = G.nodes_for('zero')
    one = G.nodes_for('one')
    out = []
    out.append('''/-
`Kepler.Text.TaylorCert.Wt1SharedDag` — lane `wt1-litcheck-rollout-w1`
(2026-12-03), Phase 1b (B layer).

The **box-independent** half of the 221 `Wt1DC_*.lean` leaves:

* the 149 slot functions the literal-bearing nodes depend on (`fPos`,
  `fFirstPos`, `fTop` are mode-dependent and stay leaf-local);
* the 13 shared constant jets (`J*`, `ConstData`, `constCheck` proof, `JetMem`);
* `LitEnv` — the 13 leaf-supplied `T2Lit`s (`Dlt` + 12 `matan`, box and point
  passes);
* the five staged node lists per mode (`Zero` = 156 leaves, `One` = 65 leaves),
  parameterised over `D` and `LitEnv`.

This is a pure addition: `Wt1LitCheck` is untouched, and every leaf still states
and proves its own `D`, `fTop`, `Top_pos`, `fTop_eq_*`.  The node lists carry
the same `T2Node` indices as the per-leaf A form, so the leaf's `t2RunIs`
checks are the same kernel computations.

Generated by `gen_shared_dag.py` (untrusted); the kernel re-checks every
literal through the leaf's `decide +kernel`.  No `axiom` / `sorry` / `admit` /
`native_decide`.
-/
import Kepler.Text.TaylorCert.Wt1LitCheck
import Kepler.Text.TaylorSecond.W1aFJet

set_option maxHeartbeats 8000000
set_option maxRecDepth 2000000
set_option exponentiation.threshold 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Kepler.Text.TaylorCert
namespace Wt1SharedDag

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.DCKit
open Kepler.Text.TaylorSecond.DCJetKit
open Kepler.Text.TaylorSecond.DCMatan
open Kepler.Text.TaylorCert.DcT2
open Kepler.Text.TaylorCert.Wt1LitCheck

noncomputable section
''')
    # --- the 149 mode-independent slot functions ---
    keep = [n for n in zero if n[0] not in ('Pos', 'FirstPos', 'Top')]
    seen = set()
    out.append('/-! ## 1. The slot functions (mode-independent part) -/\n')
    for n in keep:
        if n[0] in seen:
            continue
        seen.add(n[0])
        out.append('def f%s : (Fin 3 → ℝ) → ℝ := %s' % (n[0], G.fbody(n)))
    out.append('')
    # --- the shared constants ---
    out.append('''/-! ## 2. The 13 shared constant jets -/

/-- `constDC` — a constant jet with a prescribed `DC` bracket. -/
def constDC (V : DC) (v : ℝ) : DCJet := ⟨V, fun _ => dInt 0⟩

theorem constDC_mem (V : DC) (v : ℝ) (h : V.mem v) (E : Set (Fin 3 → ℝ)) :
    JetMem (constDC V v) (fun _ : Fin 3 → ℝ => v) E := by
  refine ⟨fun _ _ => contDiffAt_const, fun _ _ => h, fun x _ i => ?_⟩
  have h0 : partial1 i (fun _ : Fin 3 → ℝ => v) x = 0 := by simp [partial1]
  rw [h0]
  simpa [constDC] using dInt_mem 0

/-- `√2` bracket, outward on `2^-60` (from the landed pilot). -/
def SIbr : DC := ⟨(60 : ℤ), (1630477228166597776 : ℤ), (1630477228166597777 : ℤ)⟩

theorem SIbr_mem : SIbr.mem (Real.sqrt 2) := by
  refine ⟨?_, ?_⟩
  · show (((1630477228166597776 : ℤ)) : ℝ) * (2 : ℝ) ^ (-(60 : ℤ)) ≤ Real.sqrt 2
    rw [Real.le_sqrt (by norm_num)] <;> norm_num
  · show Real.sqrt 2 ≤ (((1630477228166597777 : ℤ)) : ℝ) * (2 : ℝ) ^ (-(60 : ℤ))
    rw [Real.sqrt_le_left (by norm_num)] <;> norm_num
''')
    litconst = G.leaf_lits(G.box_data(boxes[0]), 'I')
    out.append('/-- `MM1` bracket, outward on `2^-200` from `lk_mm1_mem`. -/\n'
               'def MM1br : DC := ⟨(200 : ℤ), (%s : ℤ), (%s : ℤ)⟩\n'
               % (G.ri(G.fl(G.F(10120808, 10 ** 7))), G.ri(G.ce(G.F(10120809, 10 ** 7)))))
    out.append('/-- `MM2` bracket, outward on `2^-200` from `lk_mm2_mem`. -/\n'
               'def MM2br : DC := ⟨(200 : ℤ), (%s : ℤ), (%s : ℤ)⟩\n'
               % (G.ri(G.fl(G.F(2541450, 10 ** 8))), G.ri(G.ce(G.F(2541451, 10 ** 8)))))
    for name in CONST_ORDER:
        V = litconst[name]
        out.append('def J%s : DCJet := %s' % (name, JDEF[name]))
        out.append('def c%s : ConstData := { V := %s, src := %s }'
                   % (name, dcl(V), CONST_SRC[name]))
        out.append('theorem c%s_ok : constCheck c%s = true := by decide' % (name, name))
        out.append('theorem J%s_mem (E : Set (Fin 3 → ℝ)) : JetMem J%s f%s E :=\n'
                   '  constCheck_sound\' c%s c%s_ok f%s (by funext x; simp [c%s, f%s, ConstSrc.toFun, ConstSrc.val]) E\n'
                   % (name, name, name, name, name, name, name, name))
    # --- LitEnv ---
    out.append('''/-! ## 3. The leaf-supplied literal environment -/

/-- The box-pass literals a leaf supplies: `Dlt` and the six `matan` nodes. -/
structure LitEnvB (D : Set (Fin 3 → ℝ)) where
  dlt : T2Lit D
  MtAb : T2Lit D
  MtBb : T2Lit D
  MtCb : T2Lit D
  MgAb : T2Lit D
  MgBb : T2Lit D
  MgCb : T2Lit D

/-- The point-pass literals a leaf supplies: the six `matan` nodes. -/
structure LitEnvP (D : Set (Fin 3 → ℝ)) where
  MtAp : T2Lit D
  MtBp : T2Lit D
  MtCp : T2Lit D
  MgAp : T2Lit D
  MgBp : T2Lit D
  MgCp : T2Lit D
''')
    # --- node lists ---
    out.append('/-! ## 4. The staged node lists (per mode) -/\n')
    mode_blocks(out, zero, 'Zero')
    mode_blocks(out, one, 'One')
    out.append('''
end

end Wt1SharedDag
end Kepler.Text.TaylorCert
''')
    return '\n'.join(out) + '\n'


def main(outp):
    text = render()
    open(outp, 'w').write(text)
    print('wrote %s  %d lines' % (outp, text.count('\n')))


if __name__ == '__main__':
    main(sys.argv[1])
