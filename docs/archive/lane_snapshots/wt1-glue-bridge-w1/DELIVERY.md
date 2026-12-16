# DELIVERY — wt1-glue-bridge-w1

* `patch.diff` — 2 new files, 1785 insertions, `git apply --check` = CHECK_OK
  (`a/lean/Kepler/Text/TaylorSecond/{W1aFJet,W1DCBridge}.lean`).
* `M8B-REPORT.md` — verification + bridges + numbers + per-box template.
* `lean/...` — the two source files as compiled.
* `logs/` — every compile/probe log (`w1afjet-compile`, `w1afjet-b-compile`,
  `w1dcbridge-compile`, `ProbeBase/ProbeA1/ProbeBisect/ProbeChain/ProbeD/ProbeOne*`).
* `scripts-num/` — exact-rational numeric model of the kink sliver and `dihC`.
* `out/` — oleans produced in-lane (also re-injected into repo `.lake`, gitignored).

Headline: W1aFJet RC=0 / standard three; zero bridge `rfl` FAILS (one negative
numeral cast in `fCN2`) → 25-lemma chain; **`∀ x ∈ D, w1F3 x = fTop x` is FALSE**
(box 15873 straddles the kink: `I4.lo = 2.52 − 0.52·2^-200`, `2·h0 = 63/25`) —
delivered the true zero-mode form, the exact decomposition, and the one-mode identity.
