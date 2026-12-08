#!/usr/bin/env python3
"""emit_nc.py — U2 negative controls (lane lp-u2-treex-assembly-w1).

Emits three negative-control sources (compiled in-lane only; sources+logs
go to the lane artifact tar, NOT into the git patch — WO-2 protocol):

  NC1  tree-literal flip: one face token of `u2tree_229367313231` flipped
       ([0, 3, 4, 5] -> [0, 3, 4, 6]) + the W6Data tie — the tie `rfl` must
       fail (rc=1): the emitted tree is byte-bound to the landed W6Data.
  NC2  record-count flip: `u2cnt_229367313231` claim 13 -> 14 — the `rfl`
       must fail (rc=1): the count is tied to the M-05 manifest registry.
  NC3  wrong-id pin: an `LpTerminalPin "<hid>_t<ti>"` is type-indexed; the
       demo leaf keyed to the OTHER record's pin must be a type error (rc=1).
"""
import sys

PilotNS = "Kepler.LP.U2Asm.NC1"  # each NC copy re-namespaced to avoid clashes

FLIP_FROM = ".split ⟨.quad, [0, 3, 4, 5]⟩ [.terminal"
FLIP_TO = ".split ⟨.quad, [0, 3, 4, 6]⟩ [.terminal"


def main(outdir, pilot_path):
    import os
    os.makedirs(outdir, exist_ok=True)
    src = open(pilot_path).read()

    # ---- NC1: tree flip + tie ----
    nc1 = src.replace("namespace Kepler.LP.U2Asm.P0000", f"namespace {PilotNS}")
    assert FLIP_FROM in nc1, "flip anchor not found"
    nc1 = nc1.replace(FLIP_FROM, FLIP_TO)
    nc1 = nc1.replace(f"end {PilotNS}", f"""theorem u2tie_nc1 :
    (Kepler.Text.LP.W6Data.Shard00.data.getD 0
        ⟨"", .terminal ⟨.p3, false, [], [], []⟩⟩).rootCase
      = u2tree_229367313231 := rfl

end {PilotNS}""")
    nc1 = nc1.replace("import LpU2Asm", "import LpU2Asm\nimport Kepler.Text.LP.W6Data.Shard00")
    nc1 = ("/- NC1 — negative control: tree-literal flip ([0,3,4,5] -> [0,3,4,6] on\n"
           f"the first quad node of 229367313231) + landed-W6Data tie. EXPECT rc=1\n"
           "(the `rfl` tie proves the flip broke the byte-level anchor). -/\n" + nc1)
    open(os.path.join(outdir, "U2NC1.lean"), "w").write(nc1)

    # ---- NC2: count flip ----
    nc2 = src.replace("namespace Kepler.LP.U2Asm.P0000", "namespace Kepler.LP.U2Asm.NC2")
    old = "theorem u2cnt_229367313231 : u2tree_229367313231.countTerminals = 13 := rfl"
    assert old in nc2, "cnt anchor not found"
    nc2 = nc2.replace(old,
        "theorem u2cnt_229367313231 : u2tree_229367313231.countTerminals = 14 := rfl")
    nc2 = ("/- NC2 — negative control: terminal-count claim flipped (13 -> 14).\n"
           "EXPECT rc=1 (`rfl` on `countTerminals` rejects the wrong registry tie). -/\n" + nc2)
    open(os.path.join(outdir, "U2NC2.lean"), "w").write(nc2)

    # ---- NC3: wrong-id pin (type error) ----
    nc3 = '''/- NC3 — negative control: `LpTerminalPin` is type-indexed by the record id
(`idCanonical` decide + graph/ti pinning); keying the demo leaf to the OTHER
record's pin must be a type error.  EXPECT rc=1
(type mismatch: `LpTerminalPin "229367313231_t0000"` vs `"204880136538_t0000"`). -/
import LpTermBBound
import Kepler.LP.M05.T229367313231t0000

namespace Kepler.LP.U2Asm.NC3

open Kepler.Text.LP

def badPin : Kepler.Text.LP.LpTerminalPin "204880136538_t0000" :=
  Kepler.LP.M05.T229367313231t0000.pin

end Kepler.LP.U2Asm.NC3
'''
    open(os.path.join(outdir, "U2NC3.lean"), "w").write(nc3)
    print("wrote NC1/NC2/NC3 into", outdir)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
