#!/usr/bin/env python3
"""Emit the accumulator-chain segment data (lane `nli6d-repr-w1`).

For one certificate (big264Cert or anchorCert) emits:

  * `segK_i : List (NNode 6)`  — the segment node lists (take/drop exprs);
  * `outsK_i : List (Jet 6)`   — the literal top cells of segment i
                                 (= acc after the segment, take seg length);
  * `segsK / outsK`            — the aggregate lists for `checkNLI6Acc`;
  * `rootK : Jet 6`            — the certified root (head of the final acc).

The fixed segmentation (every cell compared exactly once, ~10-45 cells per
segment; the sizes are the Phase-0 probe-proven ones):

  big264: [0,45) [45,90) [90,130) [130,135) [135,141) [141,151) [151,164)
          [164,174) [174,184) [184,194) [194,199) [199,210) [210,221)
          [221,232) [232,243) [243,254) [254,264)
  anchor229: [0,45) [45,95) [95,100) [100,106) [106,116) [116,129)
          [129,139) [139,149) [149,159) [159,164) [164,175) [175,186)
          [186,197) [197,208) [208,219) [219,229)

usage: acc6.py <big264|anchor229> <out.lean>
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert6 as C  # noqa: E402

CHUNK = 10

CUTS = {
    "big264": [0, 45, 90, 130, 135, 141, 151, 164, 174, 184, 194, 199,
               210, 221, 232, 243, 254, 264],
    "anchor229": [0, 45, 95, 100, 106, 116, 129, 139, 149, 159, 164,
                  175, 186, 197, 208, 219, 229],
}

DENB = 2 ** 256 - 1


def acc_after(cert, k):
    acc = []
    for nd in cert.nodes[:k]:
        x = C.eval_step(cert, acc, nd)
        assert x is not None, "evalStep failed at %s" % (nd,)
        acc.insert(0, x)
    return acc


def qi_lean_b(I):
    assert I.lo.d == DENB and I.hi.d == DENB, (I.lo.d, I.hi.d)
    return "Acc.qiB (%d) (%d)" % (I.lo.n, I.hi.n)


def jet_lean_b(X):
    gs = ", ".join(qi_lean_b(X.g[i]) for i in range(6))
    rows = ", ".join("![" + ", ".join(qi_lean_b(X.e[i][j]) for j in range(6)) + "]"
                     for i in range(6))
    return "{ v := %s, g := ![%s], e := fun i => ![%s] i }" % (qi_lean_b(X.v), gs, rows)


def list_lit(js):
    body = ",\n    ".join(jet_lean_b(j) for j in js)
    return "[\n    " + body + "\n  ]"


def chunked(js, tag):
    names = []
    defs = []
    for k in range(0, len(js), CHUNK):
        part = js[k:k + CHUNK]
        name = "%s%s" % (tag, chr(ord('a') + k // CHUNK))
        names.append(name)
        defs.append("def %s : List (Jet 6) :=\n  %s\n" % (name, list_lit(part)))
    return defs, " ++ ".join(names)


def main():
    which, path = sys.argv[1], sys.argv[2]
    nchain = {"big264": 95, "anchor229": 60}[which]
    certname = {"big264": "big264Cert", "anchor229": "anchorCert"}[which]
    tag = {"big264": "264", "anchor229": "229"}[which]
    cuts = CUTS[which]
    cert = C.build_dense2(n_chain=nchain)
    ok, _root = C.synth_report(cert)
    assert ok
    n = len(cert.nodes)
    assert cuts[0] == 0 and cuts[-1] == n, (cuts, n)
    segs = []
    for i in range(len(cuts) - 1):
        a, b = cuts[i], cuts[i + 1]
        if a == 0:
            segs.append("%s.nodes.take %d" % (certname, b))
        else:
            segs.append("(%s.nodes.drop %d).take %d" % (certname, a, b - a))
    defs = []
    seg_defs = []
    out_defs = []
    out_names = []
    for i in range(len(cuts) - 1):
        a, b = cuts[i], cuts[i + 1]
        sdef = "def seg%s_%d : List (NNode 6) := %s\n" % (tag, i, segs[i])
        seg_defs.append(sdef)
        outs = acc_after(cert, b)[:b - a]
        cdefs, cexpr = chunked(outs, "o%s_%d" % (tag, i))
        out_defs += cdefs
        out_defs.append("def outs%s_%d : List (Jet 6) :=\n  %s\n" % (tag, i, cexpr))
        out_names.append("outs%s_%d" % (tag, i))
    root = acc_after(cert, n)[0]
    defs.append(
        "/-- Segments (%d) of `%s` at cuts %s. -/\n"
        "def segs%s : List (List (NNode 6)) :=\n  [%s]\n"
        % (len(segs), certname, cuts, tag, ",\n   ".join("seg%s_%d" % (tag, i)
                                                         for i in range(len(segs)))))
    defs.append(
        "/-- The literal top cells of every segment. -/\n"
        "def outs%s : List (List (Jet 6)) :=\n  [%s]\n"
        % (tag, ",\n   ".join(out_names)))
    defs.append(
        "/-- The certified root: head of the final accumulator (%d nodes). -/\n"
        "def root%s : Jet 6 :=\n  %s\n" % (n, tag, jet_lean_b(root)))
    head = """import Nli6d.AccDataCommon

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

"""
    tail = """
#print axioms checkNLI6Acc_sound
#print axioms checkNLI6AccRoot_sound

end NLI6
end Kepler.Text.TaylorSecond
"""
    with open(path, "w") as f:
        f.write(head + "\n" + "\n".join(seg_defs) + "\n" + "\n".join(out_defs)
                + "\n" + "\n".join(defs) + tail)
    print("wrote", path, "segs", len(segs), "nodes", n)


if __name__ == "__main__":
    main()
