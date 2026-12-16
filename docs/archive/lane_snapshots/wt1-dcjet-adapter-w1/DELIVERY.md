# DELIVERY — lane `wt1-dcjet-adapter-w1`

**User 2026-12-03「1 3 4 都发」; base HEAD `0d9a03f94`; ≤1 Lean; 4.32.2; main repo tracked
zero changes; snapshot 0 symlinks.**

## Verdict (one paragraph)

**GO for the adapter + pilot, with a measured cost win.**  A pure-addition T2-shaped
certificate layer (`DcT2`: 522 lines) turns the landed `W1DC15873` 6,139-line `DCJet` leaf into
a 428-line, 352-KB-olean certificate; the kernel recomputes the leaf's own 88 structural nodes
per pass in exact `DC` arithmetic and the result proves the **verbatim landed statement**
`∀ x ∈ D, 0 < fTop x` at standard three (no `sorryAx`).  The pilot compiles in **24.98 s /
8.00 GB** against the landed leaf's **30.7 s / 7.3 GB** (mean of the 221-leaf batch), i.e.
**0.81× wall / 1.10× RSS**, with **0.070× source lines / 0.065× olean**.  `pjWfB` is **not
assumed and not used at all** — the packed route is bypassed entirely.  The remaining escape
hatches are 19 jet literals per pass (12 constants + the `DltCorner` corner bracket + 6 `matan`
arm brackets), each justified by the leaf's own `_mem` theorem, which is exactly the "smart
bracket" class that a data-only checker cannot replay (documented below).

## What was built

1. **`lean/Kepler/Text/TaylorCert/DcT2.lean` (new, 522 lines)** — the T2 adapter core:
   * `T2Lit D` (jet literal + `JetMem … D`), `T2Node D` (tags `0` literal, `1` coord,
     `2`/`3`/`4` add/sub/mul, `5` reciprocal), `T2Pass D` (coordinate brackets + node list);
   * `t2Rule` (untrusted recompute, the **same terms** as the landed `DCJetKit` ops),
     `Fold2`, `t2Run`, `dcEq`/`jetEq`/`t2RunIs` (decidable equality — there is no
     `DecidableEq DC` instance and `DCKit` was not touched);
   * `t2SlackZ` / `t2Slack_sound` — the integer terminal slack at scale `2^KZ` and its real
     soundness (the `dcSlack` pattern, generalized);
   * `t2Sem` (the `JetMem`-carrying semantic step; its jet *is* the rule's output),
     `t2Step_sound`, `Fold2_sound`, `t2Run_sound` (checker pass ⇒ semantic fold with the same
     jets and `JetMem`), `rootFun` (the fold's root function, pinned by `rfl` in the pilot);
   * `t2Terminal_sound` — brackets + integer slack ⇒ `0 < f x` on the box, by `dcT2_pos`.
2. **`lean/Kepler/Text/TaylorCert/DcT2W1DC15873.lean` (new, 428 lines, generated)** — the pilot:
   the leaf's two 107-node DAGs (box + point) in file order, the two `decide +kernel` fold
   checks against the leaf's own roots (`Box.JTop`, `Pt.JTop`), the four scale guards, the
   fresh terminal-slack decision, the width representation, and
   `Top_pos_via_T2 : ∀ x ∈ D, 0 < fTop x`.
3. **`lean/Kepler/Text/TaylorCert/DcT2Neg.lean` (new, 74 lines)** — six kernel-rejected
   corruptions (coordinate out of range, wrong `mul` slots, wrong `matan` arm bracket, forged
   terminal slack, forged value scale, forged width scale).
4. **`lean/Kepler/Text/TaylorCert/StmtCheck.lean` (new, 22 lines)** — the statement/axiom
   witness (`#check` both `Top_pos` and `Top_pos_via_T2`, `#print axioms` both).

## `pjWfB`: eliminated, not assumed

The packed route (`Packed.PackedRule`) delegates tags `8`/`9`/`11` to the kit's `evalStep` and
then gates the re-packed output with the runtime Bool test `pjWfB` (interval validity).
This lane takes **the other path**: the `matan` arms are `T2Lit` nodes whose value bracket *and*
`dMatanD` derivative slot are covered by the leaf's own `JetMem` theorem
(`Box.JMtA_mem` = `matan9_mem` ∘ `matanWith_mem` ∘ `dMatanD_mem`; `Box.JMgA_mem` =
`matanMir_mem` ∘ `dMatanTight_mem`).  Consequences:

* `pjWfB`, `Packed.*`, `ValidA`, `h_mem` do **not** occur in any delivered file (grep-clean;
  only doc-comment mentions);
* no `Nat.sqrt` / `dSqrt` term ever reaches the kernel (the `dMatanTight` inner bracket and its
  `dSqrt (dInv A)` guard live inside the leaf's literal proofs, not in `t2Rule`);
* what the checker *does* re-verify: 88 structural nodes per pass (55 `mul`, 16 `add`, 7 `sub`,
  7 `inv`, 3 `coord`) recomputed from the leaves and compared **exactly** (`jetEq`) with the
  leaf's root jet, plus the terminal slack sign.

**Remaining assumptions (all real proofs, no axioms):**

1. the 19 jet literals per pass carry the leaf's `_mem` theorems (12 constants, 1 `DltCorner`,
   6 `matan` arms);
2. the leaf's box geometry (`c_mem`, `seg_mem`, `w_abs`), the width representation
   `w i = wz i · 2^-201`, and `Bbox`/`Bpt` membership.

Why the 19 literals are irreducible for a data-only checker: `DltCorner` is a *corner* bound
(`NliBanks21` monotonicity) that no local interval rule implies, and the mirror arm's value
contains `dSqrt`, which does not reduce in the kernel.  A minimal further closure path would
make the `dMatan9` nodes structural (their value *is* computable): re-add the `JTA/JGA` jet
subtrees and one `matan9` tag; that lowers the literal count by 3/pass but raises the node
count by ≈30/pass and the sqrt/mirror literals (3/pass) stay.

## Acceptance

* Every new theorem: `#print axioms` = `[propext, Classical.choice, Quot.sound]` (two lemmas
  are `[propext]`), **zero `sorryAx`**; see `Evidence.md` §2/§5 and `logs/`.
* Pilot statement is the landed statement: `#check` prints the same type
  `∀ x ∈ D, 0 < fTop x` for `W1DC15873.Top_pos` and `Top_pos_via_T2`.
* 6 negative controls are kernel-rejected (`= false` / `¬`), no `sorryAx`.
* Main repo tracked files untouched (`git status --short` empty for tracked paths); the patch
  contains **only new files** under `lean/Kepler/Text/TaylorCert/`.

## Reproduce

```bash
# lane pool: hardlink mirror of the 4.32.2 pool (copy-style, no symlinks)
POOL=$(cat leanpath.txt)         # colon list from `lake env printenv LEAN_PATH` at 0d9a03f94
mkdir -p /tmp/wt1-dcjet-adapter-w1/root
for D in $(echo $POOL | tr ':' ' '); do
  rsync -a --include='*/' --include='*.olean*' --include='*.ir' --include='*.ilean' \
        --exclude='*' --link-dest="$D" "$D/" /tmp/wt1-dcjet-adapter-w1/root/
done
LEAN=~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean
LEAN_PATH=/tmp/wt1-dcjet-adapter-w1/root $LEAN -o …/DcT2.olean                 Kepler/Text/TaylorCert/DcT2.lean
LEAN_PATH=/tmp/wt1-dcjet-adapter-w1/root $LEAN -o …/DcT2W1DC15873.olean       Kepler/Text/TaylorCert/DcT2W1DC15873.lean
LEAN_PATH=/tmp/wt1-dcjet-adapter-w1/root $LEAN -o …/DcT2Neg.olean             Kepler/Text/TaylorCert/DcT2Neg.lean
LEAN_PATH=/tmp/wt1-dcjet-adapter-w1/root $LEAN                                 Kepler/Text/TaylorCert/StmtCheck.lean
```

`tools/emit_pilot.py` regenerates the pilot node lists from
`lean/Kepler/Text/TaylorSecond/W1DC15873.lean` (parse → liveness → emit); `tools/emit_probe.py`
emits the prefix probes (20/40/60/80/107).

## Files

```
patch.diff                                   # 4 new files, a/lean/... b/lean/...
lean/Kepler/Text/TaylorCert/DcT2.lean
lean/Kepler/Text/TaylorCert/DcT2W1DC15873.lean
lean/Kepler/Text/TaylorCert/DcT2Neg.lean
lean/Kepler/Text/TaylorCert/StmtCheck.lean
emit_pilot.py  emit_probe.py  gen_pilot.py  parse_leaf.py
logs/final_compile.log  logs/stmtcheck.log
Evidence.md  DELIVERY.md  SHA256SUMS
```
