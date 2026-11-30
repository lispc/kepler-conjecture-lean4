#!/usr/bin/env python3
"""Emit the Phase-0 budget-probe data for lane `nli6d-repr-w1`.

Uses the Step-4 exact simulator (`gen/cert6.py`) to rebuild `big264Cert`
(n_chain=95) and emit:

  * single-cell literals:  cellO0, cellO3 (nodes 16/19), cellB (134),
    cellM0 (135 = one matan output), outSqrt (141), outInv (151),
    outSub (160), outSum (199);
  * accumulator literals (full prefix, chunked): acc135 (cells 0..134),
    acc199 (cells 0..198);
  * segment top-cell literals: out135140 [135,141), out141150 [141,151),
    out151163 [151,164) from acc135; out164173 [164,174), out199 (single),
    out199206 [199,207), out199209 [199,210) from acc199.

usage: budget6.py <out.lean>
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert6 as C  # noqa: E402

CHUNK = 10


def acc_after(cert, k):
    acc = []
    for nd in cert.nodes[:k]:
        x = C.eval_step(cert, acc, nd)
        assert x is not None, "evalStep failed at %s" % (nd,)
        acc.insert(0, x)
    return acc


DENB = 2 ** 256 - 1


def qi_lean_b(I):
    assert I.lo.d == DENB and I.hi.d == DENB, (I.lo.d, I.hi.d)
    return "qiB (%d) (%d)" % (I.lo.n, I.hi.n)


def jet_lean_b(X):
    gs = ", ".join(qi_lean_b(X.g[i]) for i in range(6))
    rows = ", ".join("![" + ", ".join(qi_lean_b(X.e[i][j]) for j in range(6)) + "]"
                     for i in range(6))
    return "{ v := %s, g := ![%s], e := fun i => ![%s] i }" % (qi_lean_b(X.v), gs, rows)


def list_lit(js):
    body = ",\n    ".join(jet_lean_b(j) for j in js)
    return "[\n    " + body + "\n  ]"


def chunked_acc(js, tag):
    """Chunked literal list; returns (defs, final_concat_expr)."""
    names = []
    defs = []
    for k in range(0, len(js), CHUNK):
        part = js[k:k + CHUNK]
        name = "%s%s" % (tag, chr(ord('a') + k // CHUNK))
        names.append(name)
        defs.append("def %s : List (Jet 6) :=\n  %s\n" % (name, list_lit(part)))
    return defs, " ++ ".join(names)


def main():
    path = sys.argv[1]
    cert = C.build_dense2(n_chain=95)
    ok, _root = C.synth_report(cert)
    assert ok
    n = len(cert.nodes)
    assert n == 264
    full = acc_after(cert, n)          # cells 263..0
    acc135 = acc_after(cert, 135)      # cells 134..0
    acc199 = acc_after(cert, 199)      # cells 198..0
    # single cells: acc list has cell i at index (len-1-i); cells >= len come
    # from a longer accumulator (head = the newest cell).
    def cell(acc, k, length):
        assert k < length, (k, length)
        return acc[length - 1 - k]
    cellO0 = cell(acc135, 16, 135)
    cellO3 = cell(acc135, 19, 135)
    cellB = cell(acc135, 134, 135)
    cellM0 = acc_after(cert, 136)[0]      # cell 135 (first matan output)
    outSqrt = acc_after(cert, 142)[0]     # cell 141 (first sqrt output)
    outInv = acc_after(cert, 152)[0]      # cell 151 (first inv output)
    outSub = cell(acc199, 164, 199)      # cell 164 = D[0] = O[0] - O[3]
    outSum = acc_after(cert, 200)[0]      # cell 199 (first sum add output)
    # segment outs: from acc@k, fold [k..m), top cells = acc_after(m).take(m-k)
    out135140 = acc_after(cert, 141)[:6]
    out141150 = acc_after(cert, 151)[:10]
    out151163 = acc_after(cert, 164)[:13]
    out164173 = acc_after(cert, 174)[:10]
    out199 = acc_after(cert, 200)[:1]
    out199206 = acc_after(cert, 207)[:8]
    out199209 = acc_after(cert, 210)[:11]
    defs = []
    for nm, js in [("cellO0", [cellO0]), ("cellO3", [cellO3]),
                   ("cellB", [cellB]), ("cellM0", [cellM0]),
                   ("outSqrt264", [outSqrt]), ("outInv264", [outInv]),
                   ("outSub264", [outSub]), ("outSum264", [outSum])]:
        defs.append("/-- Single cell %s. -/\ndef %s : Jet 6 :=\n  %s\n"
                    % (nm, nm, jet_lean_b(js[0])))
    for nm, js in [("out135140", out135140), ("out141150", out141150),
                   ("out151163", out151163), ("out164173", out164173),
                   ("out199", out199), ("out199206", out199206),
                   ("out199209", out199209)]:
        defs.append("/-- Top cells of segment (%d cells). -/\ndef %s : List (Jet 6) :=\n  %s\n"
                    % (len(js), nm, list_lit(js)))
    d135, e135 = chunked_acc(acc135, "a135")
    d199, e199 = chunked_acc(acc199, "a199")
    defs += d135
    defs.append("/-- The literal accumulator after node 134 (%d cells). -/\n"
                "def acc135 : List (Jet 6) :=\n  %s\n" % (len(acc135), e135))
    defs += d199
    defs.append("/-- The literal accumulator after node 198 (%d cells). -/\n"
                "def acc199 : List (Jet 6) :=\n  %s\n" % (len(acc199), e199))
    head = """import Nli6d.SegKit
import Nli6d.Cert6Defs

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-- The grid denominator every `roundQI` endpoint carries: `2^256 - 1`. -/
def denB : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935

/-- A grid-rounded `QR` endpoint. -/
def qrB (n : Int) : QR := \u27e8n, denB\u27e9

/-- A grid-rounded `QI` (both endpoints on the grid). -/
def qiB (a b : Int) : QI := \u27e8qrB a, qrB b\u27e9

"""
    tail = """
#print axioms jetListEqB_eq

end NLI6
end Kepler.Text.TaylorSecond
"""
    with open(path, "w") as f:
        f.write(head + "\n" + "\n".join(defs) + tail)
    print("wrote", path, "acc135", len(acc135), "acc199", len(acc199))


if __name__ == "__main__":
    main()
