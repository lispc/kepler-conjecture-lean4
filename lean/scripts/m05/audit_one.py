#!/usr/bin/env python3
"""audit_one.py — Python-side re-check of one emitted pin module's data.

Parses the three packed Nat literals from the generated module, decodes them
with the same LSB-first layout as `LpPackedCheck`/`PinKit`, rebuilds the LPCM
and the dual vector, and independently verifies every `checkDualCMTF` conjunct
(D>0, lengths, coverage, column wf, Y>=0, b^T Y <= G, D*c_j <= sum a*Y_i).

Usage: audit_one.py <module.lean>
"""
import re
import sys


def unzig(u):
    return u // 2 if u % 2 == 0 else -(u // 2) - 1


def decode(path):
    s = open(path).read()
    def nat(name):
        m = re.search(r"def " + name + r" : Nat := 0x([0-9a-f]+)", s)
        return int(m.group(1), 16)
    Wc = int(re.search(r"def Wc : Nat := (\d+)", s).group(1))
    Wr = int(re.search(r"def Wr : Nat := (\d+)", s).group(1))
    Wm = int(re.search(r"def Wm : Nat := (\d+)", s).group(1))
    lnS = int(re.search(r"def lnStart : Nat := (\d+)", s).group(1))
    lnL = int(re.search(r"def lnLen : Nat := (\d+)", s).group(1))
    D = int(re.search(r"def D : Nat := (\d+)", s).group(1))
    G = int(re.search(r"def G : Int := (\d+)", s).group(1))
    d = int(re.search(r"def d : Nat := (\d+)", s).group(1))
    pc, pb, pm = nat("packedC"), nat("packedB"), nat("packedM")
    nr = pc % 65536
    nc = (pc // 65536) % 65536
    s2 = pc // 65536 // 65536
    cols = []
    for j in range(nc):
        cnt = s2 % 65536
        s2 //= 65536
        col = []
        for _ in range(cnt):
            r = s2 % 65536
            s2 //= 65536
            a = unzig(s2 % Wc)
            s2 //= Wc
            col.append((r, a))
        cols.append((1 if lnS <= j < lnS + lnL else 0, col))
    pb2 = pb // 65536
    rhs = []
    for _ in range(nr):
        rhs.append(unzig(pb2 % Wr))
        pb2 //= Wr
    pm2 = pm // 65536
    Y = []
    for _ in range(nr):
        Y.append(pm2 % Wm)
        pm2 //= Wm
    assert pc % 65536 == nr and pb % 65536 == nr and pm % 65536 == nr
    assert s2 == 0 and pb2 == 0 and pm2 == 0, "trailing payload bits"
    return dict(nr=nr, nc=nc, cols=cols, rhs=rhs, Y=Y, D=D, G=G, d=d)


def check(a):
    ok = {}
    ok["D>0"] = a["D"] > 0
    ok["len"] = len(a["Y"]) == len(a["rhs"])
    ok["coverage"] = len(a["rhs"]) <= 2 ** a["d"]
    ok["wf"] = all(all(c[i][0] < c[i + 1][0] for i in range(len(c) - 1))
                   and all(r < a["nr"] for r, _ in c) for _, c in a["cols"])
    ok["Y>=0"] = all(y >= 0 for y in a["Y"])
    ok["bY<=G"] = sum(b * y for b, y in zip(a["rhs"], a["Y"])) <= a["G"]
    ok["G<12D"] = a["G"] < 12 * a["D"]
    ok["cols"] = all(a["D"] * c <= sum(x * a["Y"][r] for r, x in col)
                     for c, col in a["cols"])
    return ok


def main():
    a = decode(sys.argv[1])
    ok = check(a)
    bad = [k for k, v in ok.items() if not v]
    print(f"nrows={a['nr']} ncols={a['nc']} D={a['D']} G={a['G']} d={a['d']}")
    print("all conjunctions:", "PASS" if not bad else f"FAIL {bad}")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
