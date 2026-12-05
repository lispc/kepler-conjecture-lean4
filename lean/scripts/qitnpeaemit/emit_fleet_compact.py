#!/usr/bin/env python3
"""emit_fleet_compact.py — regenerate the two QITNPEA fleets in compact form.

Lane `qitnpea-fleet-compact-w1` (2026-12-05). Statements, trust and public
names are unchanged; only the per-leaf proof plumbing is shared:

* Rad2Fleet: per leaf only `Lo/Hi/Cq/Wq`, `Cert` (`mkRad2Cert`), `Ctx`
  (`mkCtxOf`, one `boxOkB` kernel check) and `Bank` (`rad2LeafBank`, one
  `pCheckTerm` kernel check + the shared `rad2Shape` decide) are emitted.
  `W/W_le/W_nonneg/Shape/Hlo/Hhi/Hwlo/Hwhi/Term/TermPos` are gone (the shared
  lemmas `rad2Shape`, `mkCtxOf`, `rad2LeafBank` in `QitnpeaRad2Common` carry
  them).
* TermFleet: per leaf only `Lo/Hi/Cq/Wq`, `Cert` (`mkG4Cert` over the shared
  408-line node table `g4Pre0..g4Pre7` + the leaf's 7 tag-6 constants),
  `Ctx` (`mkCtxOf`) and `TermBank` (`g4LeafBank`; `Shape/Vocab/NodesPos/
  Hlo..Hwhi/Term` are gone, `g4Shape` is shared).

usage: emit_fleet_compact.py <orig-root> <out-root> [--only RAD2|TERM]
  <orig-root> contains `Kepler/Text/QitnpeaRad2Fleet/` and
  `Kepler/Text/QitnpeaTermFleet/` as extracted from the pre-compaction commit:

    git archive 85f2a96de \
      lean/Kepler/Text/QitnpeaRad2Fleet lean/Kepler/Text/QitnpeaTermFleet \
      | tar -x -C /tmp/qitnpea-orig
    python3 lean/scripts/qitnpeaemit/emit_fleet_compact.py /tmp/qitnpea-orig/lean /tmp/qitnpea-out

  (the parser expects the pre-compaction inline-node `Cert` blocks; the
  compact output is the product, not an input).  Deterministic: same input ->
  same bytes.
"""
import os, re, sys

# 0-based line indexes inside a 413-line g4 node list that differ per leaf.
G4_DIFF_IDX = [48, 83, 107, 127, 173, 198, 226]
G4_NODE_OP = 6

RAD2_HEADER = '''/-
Kepler.Text.QitnpeaRad2Fleet.{name} — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03);
compact re-emission by lane `qitnpea-fleet-compact-w1` (2026-12-05).

rad2 cover leaves (bank form) over the shared 92-node DAG: each leaf's packed
terminal `pCheckTerm W Cert 0 = true` (one kernel decision) and its `yOfX rad2X > 2`
bank theorem on the leaf box.  Leaf data and statements are unchanged; the
per-leaf `W/W_le/W_nonneg/Shape/Hlo..Hwhi/Term/TermPos` plumbing lives in the
shared prelude (`rad2Shape` / `mkCtxOf` / `rad2LeafBank`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.QitnpeaRad2Fleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

'''

RAD2_LEAF = '''
/-! ## {name} -/
def {name}Lo : Fin 6 → QR := {lo}
def {name}Hi : Fin 6 → QR := {hi}
def {name}Cq : Fin 6 → QR := {cq}
def {name}Wq : Fin 6 → QR := {wq}

def {name}Cert : NLICert6 := mkRad2Cert {name}Lo {name}Hi {name}Cq {name}Wq

noncomputable def {name}Ctx : NLCtx {name}Cert := mkCtxOf {name}Cert (by decide +kernel)

theorem {name}Bank {{x : Fin 6 → ℝ}} (hx : x ∈ {name}Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 :=
  rad2LeafBank {name}Lo {name}Hi {name}Cq {name}Wq {name}Ctx (by decide +kernel) (by decide +kernel) x hx
'''

TERM_HEADER = '''/-
Kepler.Text.QitnpeaTermFleet.{name} — lane `qitnpea-packed-terminal-w1` (2026-12-03);
compact re-emission by lane `qitnpea-fleet-compact-w1` (2026-12-05).

Re-emitted tag-10 g4 leaves with the **shared prelude** (`QitnpeaTermKit` /
`QitnpeaTermSound`), so that all fleet modules can be imported together.
Leaf data is verbatim from the landed tag-10 fleet; per leaf the packed
terminal `pCheckTermH W Cert (57/5000) = true` (one kernel decision) and the
leaf's local bank form are recorded.  The 413-line node table is shared and
each leaf emits only its 7 tag-6 constant nodes; `Shape/Vocab/NodesPos/
Hlo..Hwhi/Term` live in the shared builder (`g4Shape` / `mkCtxOf` / `g4LeafBank`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaG4Common

namespace Kepler.Text.QitnpeaTermFleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2 (mkCtxOf)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

'''

TERM_LEAF = '''
/-! ## {name} -/
def {name}Lo : Fin 6 → QR := {lo}
def {name}Hi : Fin 6 → QR := {hi}
def {name}Cq : Fin 6 → QR := {cq}
def {name}Wq : Fin 6 → QR := {wq}

{cdefs}

def {name}Cert : NLICert6 :=
  mkG4Cert {name}Lo {name}Hi {name}Cq {name}Wq {name}C0 {name}C1 {name}C2 {name}C3 {name}C4 {name}C5 {name}C6

noncomputable def {name}Ctx : NLCtx {name}Cert := mkCtxOf {name}Cert (by decide +kernel)

theorem {name}TermBank {{x : Fin 6 → ℝ}} (hx : x ∈ {name}Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  g4LeafBank {name}Lo {name}Hi {name}Cq {name}Wq {name}C0 {name}C1 {name}C2 {name}C3 {name}C4 {name}C5 {name}C6 {name}Ctx (by decide +kernel) (by decide +kernel) x hx hs
'''


def parse_leaves(path):
    txt = open(path).read()
    leaves = []
    for m in re.finditer(r'^def ([LR]\d{4})(Lo|Hi|Cq|Wq) : Fin 6 → QR := (.*)$', txt, re.M):
        name, kind, body = m.group(1), m.group(2), m.group(3)
        if leaves and leaves[-1][0] == name:
            leaves[-1][1][kind] = body.strip()
        else:
            leaves.append((name, {kind: body.strip()}))
    return leaves


def parse_term_nodes(path):
    txt = open(path).read()
    out = {}
    for m in re.finditer(r'^def ([LR]\d{4})Cert : NLICert6 where\n(.*?)^  \]\n', txt, re.M | re.S):
        name = m.group(1)
        nm = re.search(r'nodes := \[\n(.*)$', m.group(2), re.S)
        out[name] = [ln.strip().rstrip(',') for ln in nm.group(1).rstrip('\n').split('\n')]
    return out


QR_RE = re.compile(r'⟨\((-?\d+) : Int\), (\d+)⟩')


def varying_consts(line):
    cs = QR_RE.findall(line)
    assert len(cs) == 4, line
    return ['⟨(%s : Int), %s⟩' % (a, b) for a, b in cs]


def node_prefix(line):
    """Return (op, a, b, n0, n1, lit) tokens around the constants."""
    m = re.match(r'^⟨\s*(\d+),\s*(\d+),\s*(\d+),\s*⟨.*⟩,\s*⟨.*⟩,\s*⟨.*⟩,\s*⟨.*⟩,\s*(\d+),\s*(\d+),\s*(.*?)⟩,?$', line)
    assert m, line
    return m.group(1), m.group(2), m.group(3), m.group(4), m.group(5), m.group(6)


def emit_g4_common(chunks, consts_base, outpath):
    """chunks: list of 8 chunk string lists; consts_base: list of 7 [4 QR strings]."""
    assert len(chunks) == 8 and len(consts_base) == 7
    head = '''/-
Kepler.Text.TaylorCert.QitnpeaG4Common — lane `qitnpea-fleet-compact-w1` (2026-12-05).

**Shared g4 node table and leaf plumbing.**  The 413-node tag-10 table is fixed
up to the seven tag-`6` constant nodes (line indexes 48/83/107/127/173/198/226,
0-based), so the eight invariant chunks are named once and each leaf passes its
seven 4-tuples of `QR` constants.  `g4Shape` is the leaf-independent shape
alignment (`nodeShape` ignores the constants of a tag-`6` node), `mkCtxOf` is
the one-`boxOkB`-check context builder, and `g4LeafBank` is the generic bank.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaTermHybrid
import Kepler.Text.TaylorCert.QAL0000Leaf
import Kepler.Text.TaylorCert.QitnpeaRad2Common

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign
open Kepler.Text.QitnpeaRad2 (boxOkB boxOkB_spec BoxOk mkCtxOf rad2W rad2W_le rad2LeafBank)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- A tag-`6` node (constant rational) of the g4 DAG. -/
def g4Node6 (a b : Nat) (p0 p1 p2 p3 : QR) : NNode 6 :=
  ⟨6, a, b, p0, p1, p2, p3, 0, 0, dZeroJet 6⟩

/-- The four rational constants of one tag-`6` node. -/
structure G4C where
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR

'''
    body = [head]
    for k, chunk in enumerate(chunks):
        body.append('/-- Invariant nodes %d of the 413-line g4 table. -/\ndef g4Pre%d : List (NNode 6) := [' % (k, k))
        for j, ln in enumerate(chunk):
            body.append('  ' + ln + (',' if j + 1 < len(chunk) else ''))
        body.append(']\n')
    body.append('/-- The 413-node g4 table: eight invariant chunks around the seven\nper-leaf tag-`6` constant nodes. -/')
    body.append('def g4Nodes (c0 c1 c2 c3 c4 c5 c6 : G4C) : List (NNode 6) :=')
    parts = []
    for k in range(8):
        parts.append('g4Pre%d' % k)
        if k < 7:
            parts.append('[g4Node6 %d 0 c%d.p0 c%d.p1 c%d.p2 c%d.p3]' % (
                [47, 82, 106, 126, 172, 197, 225][k], k, k, k, k))
    for i, p in enumerate(parts):
        body.append(('  ' if i == 0 else '    ') + p + (' ++' if i + 1 < len(parts) else ''))
    body.append('')
    # Base constants (the L0000 leaf) and the shared shape theorem.
    body.append('/-- The `L0000` constants, used as the shape witnesses. -/')
    for k in range(7):
        c = consts_base[k]
        body.append('def g4C%d : G4C := ⟨%s, %s, %s, %s⟩' % (k, c[0], c[1], c[2], c[3]))
    body.append('')
    body.append('/-- The base table (shape witness). -/')
    body.append('def g4NodesBase : List (NNode 6) := g4Nodes g4C0 g4C1 g4C2 g4C3 g4C4 g4C5 g4C6')
    body.append('')
    body.append('/-- **One shape decision for the whole fleet**: the builder never changes\n`nodeShape` (a tag-`6` node has shape `⟨6, a, 0, dZero⟩` for every constant). -/')
    body.append('theorem g4Node6_shape (a b : Nat) (p0 p1 p2 p3 : QR) :')
    body.append('    nodeShape (g4Node6 a b p0 p1 p2 p3) = ⟨6, a, b, dZero⟩ := rfl')
    body.append('')
    body.append('theorem g4Nodes_map_shape (c0 c1 c2 c3 c4 c5 c6 : G4C) :')
    body.append('    (g4Nodes c0 c1 c2 c3 c4 c5 c6).map nodeShape = g4NodesBase.map nodeShape := by')
    body.append('  simp only [g4Nodes, g4NodesBase, List.map_append, List.map_cons, List.map_nil,\n    g4Node6_shape]')
    body.append('')
    body.append('theorem g4ShapeBase : g4NodesBase.map nodeShape = pshapes.map PShape6.src := by')
    body.append('  decide +kernel')
    body.append('')
    body.append('theorem g4Shape (c0 c1 c2 c3 c4 c5 c6 : G4C) :')
    body.append('    (g4Nodes c0 c1 c2 c3 c4 c5 c6).map nodeShape = pshapes.map PShape6.src :=')
    body.append('  (g4Nodes_map_shape c0 c1 c2 c3 c4 c5 c6).trans g4ShapeBase')
    body.append('')
    body.append('/-- **The g4 certificate**: the per-leaf box, centre, widths and the seven\nconstant nodes over the shared table. -/')
    body.append('def mkG4Cert (lo hi cq wq : Fin 6 → QR) (c0 c1 c2 c3 c4 c5 c6 : G4C) :\n    NLICert 6 where')
    body.append('  lo := lo')
    body.append('  hi := hi')
    body.append('  cq := cq')
    body.append('  wq := wq')
    body.append('  nodes := g4Nodes c0 c1 c2 c3 c4 c5 c6')
    body.append('')
    body.append('/-- **The g4 leaf bank from one box check and one packed terminal check**. -/')
    body.append('theorem g4LeafBank (lo hi cq wq : Fin 6 → QR) (c0 c1 c2 c3 c4 c5 c6 : G4C)')
    body.append('    (ctx : NLCtx (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))')
    body.append('    (hok : boxOkB lo hi cq wq = true)')
    body.append('    (hcheck : pCheckTermH (rad2W (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))')
    body.append('      (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) ((57 : ℚ) / 5000) = true)')
    body.append('    (x : Fin 6 → ℝ) (hx : x ∈ ctx.D) (hs : stmtBox x) :')
    body.append('    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=')
    body.append('  pCheckTermH_bank (cert := mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) (ctx := ctx)')
    body.append('    (wp := rad2W (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6))')
    body.append('    (fun i => rad2W_le (mkG4Cert lo hi cq wq c0 c1 c2 c3 c4 c5 c6) i)')
    body.append('    (boxOkB_spec hok).wq_nonneg')
    body.append('    (vocab_of_shape (g4Shape c0 c1 c2 c3 c4 c5 c6) posShapes_ops)')
    body.append('    (nodesPos_of_shape (g4Shape c0 c1 c2 c3 c4 c5 c6) posShapes_len)')
    body.append('    (g4Shape c0 c1 c2 c3 c4 c5 c6) hpos hfoldPS hcheck hx hs')
    body.append('')
    body.append('end QitnpeaTerm')
    body.append('end Kepler.Text.TaylorCert')
    body.append('')
    os.makedirs(os.path.dirname(outpath), exist_ok=True)
    open(outpath, 'w').write('\n'.join(body) + '\n')


def emit_fleets(orig, out, only=None):
    # ---------------- TermFleet ----------------
    term_dir = os.path.join(orig, 'Kepler/Text/QitnpeaTermFleet')
    term_files = sorted(f for f in os.listdir(term_dir) if f.endswith('.lean'))
    term_leaves, term_nodes = [], {}
    for f in term_files:
        p = os.path.join(term_dir, f)
        term_leaves.extend(parse_leaves(p))
        term_nodes.update(parse_term_nodes(p))
    names = [n for n, d in term_leaves]
    base_name = 'L0000'
    assert base_name in term_nodes, (
        'no inline-node `L0000Cert` found: input must be the pre-compaction '
        'sources (commit 85f2a96de), not already-compact output')
    base = term_nodes[base_name]
    assert len(base) == 413
    # verify the shared-line structure across all 513 leaves and collect constants
    chunks_idx = [(-1, G4_DIFF_IDX[0])] + list(zip(G4_DIFF_IDX, G4_DIFF_IDX[1:])) + [(G4_DIFF_IDX[-1], len(base))]
    chunks = []
    for lo, hi in chunks_idx:
        if lo == -1:
            idxs = range(0, hi)
        elif hi == len(base):
            idxs = range(lo + 1, hi)
        else:
            idxs = range(lo + 1, hi)
        chunks.append([base[i] for i in idxs])
    consts = {}
    prefixes = {}
    for nm in names:
        lines = term_nodes[nm]
        assert len(lines) == 413, nm
        cl = []
        for i in G4_DIFF_IDX:
            op, a, b, n0, n1, lit = node_prefix(lines[i])
            assert op == str(G4_NODE_OP), (nm, i, op)
            assert (n0, n1, lit) == ('0', '0', 'dZeroJet 6'), (nm, i, n0, n1, lit)
            key = (a, b)
            prefixes.setdefault(i, set()).add(key)
            cl.append(varying_consts(lines[i]))
        consts[nm] = cl
    for i in G4_DIFF_IDX:
        assert len(prefixes[i]) == 1, (i, prefixes[i])
    consts_base = consts[base_name]
    # exact textual reconstruction check (comma-less node texts)
    a_list = [47, 82, 106, 126, 172, 197, 225]
    for nm in names:
        rebuilt = []
        for k, chunk in enumerate(chunks):
            rebuilt.extend(chunk)
            if k < 7:
                c = consts[nm][k]
                rebuilt.append('⟨ %d, %d, 0, %s, %s, %s, %s, 0, 0, dZeroJet 6⟩' % (
                    G4_NODE_OP, a_list[k], c[0], c[1], c[2], c[3]))
        assert rebuilt == term_nodes[nm], nm
    # emit G4 common
    if only in (None, 'RAD2', 'TERM'):
        emit_g4_common(chunks, consts_base, os.path.join(out, 'Kepler/Text/TaylorCert/QitnpeaG4Common.lean'))
    # group term leaves back into modules (16 per module, source order preserved)
    if only in (None, 'TERM'):
        tdir = os.path.join(out, 'Kepler/Text/QitnpeaTermFleet')
        os.makedirs(tdir, exist_ok=True)
        # rebuild module membership from the original file partition
        mod_leaves = {}
        for f in term_files:
            p = os.path.join(term_dir, f)
            mod = f[:-5]
            mod_leaves[mod] = [n for n, _ in parse_leaves(p)]
        for mod in sorted(mod_leaves):
            body = [TERM_HEADER.format(name=mod)]
            for nm in mod_leaves[mod]:
                c = consts[nm]
                cdefs = '\n'.join(
                    'def %sC%d : G4C := ⟨%s, %s, %s, %s⟩' % (nm, k, c[k][0], c[k][1], c[k][2], c[k][3])
                    for k in range(7))
                d = dict((n, dd) for n, dd in term_leaves)[nm]
                body.append(TERM_LEAF.format(name=nm, lo=d['Lo'], hi=d['Hi'], cq=d['Cq'],
                                             wq=d['Wq'], cdefs=cdefs))
            body.append('\nend Kepler.Text.QitnpeaTermFleet\n')
            open(os.path.join(tdir, mod + '.lean'), 'w').write(''.join(body))
    # ---------------- Rad2Fleet ----------------
    if only in (None, 'RAD2'):
        rdir = os.path.join(orig, 'Kepler/Text/QitnpeaRad2Fleet')
        rfiles = sorted(f for f in os.listdir(rdir) if f.endswith('.lean'))
        odir = os.path.join(out, 'Kepler/Text/QitnpeaRad2Fleet')
        os.makedirs(odir, exist_ok=True)
        for f in rfiles:
            p = os.path.join(rdir, f)
            leaves = parse_leaves(p)
            body = [RAD2_HEADER.format(name=f[:-5])]
            for nm, d in leaves:
                body.append(RAD2_LEAF.format(name=nm, lo=d['Lo'], hi=d['Hi'],
                                             cq=d['Cq'], wq=d['Wq']))
            body.append('\nend Kepler.Text.QitnpeaRad2Fleet\n')
            open(os.path.join(odir, f), 'w').write(''.join(body))


def main():
    orig, out = sys.argv[1], sys.argv[2]
    only = None
    if len(sys.argv) > 3:
        assert sys.argv[3] in ('RAD2', 'TERM')
        only = sys.argv[3]
    emit_fleets(orig, out, only)
    print('emitted to', out)


if __name__ == '__main__':
    main()
