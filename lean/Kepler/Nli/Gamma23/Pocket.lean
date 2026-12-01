/-
Kepler.Nli.Gamma23.Pocket — the **corrected TXQTPVC pocket leaf** and its
reduction to twelve rational `dihXf` enclosures (lane `gamma23-solidangle-w1`).

## ERRATA on `txqtpvc-6d-w1`'s `txqtpvcPocket`

`Kepler/Nli/Txqtpvc/Gate.lean:36-41` states `txqtpvcPocket` as the
**unconditional** inequality

  `3·0.0057 < yOfX (gamma23Full8X (h0cut y1)) y1 … y6`
  on `y1 ∈ [2.4635, 2.6508] × [2,2.4]⁴ × [2.79, √8]`.

That statement is **false**: at the rational point
`y = (2.60, 2.40, 2.38, 2.79, 2.40, 2.39)` the mirror (`gen/mirror.py`,
`gen/cert_g1.py`) gives `γ23 = 0.012284 < 0.0171` (the dihedral there is
`1.5716`, outside the bank window, which is why the *bank* still holds at that
point — but the pocket `Prop` overclaims).  The leaf has to carry the bank's
own "dih window" datum `1.946 ≤ dih ≤ 2.089`; this file's `pocketG23` does.

## What is proved here

* `pocketYOfX_eq` — the **explicit 12-`dihXf` normal form** of
  `yOfX (gamma23Full8X m)` (two 3-cells × six dihedrals + the `0.008`
  correction), the exact object any pocket proof has to bound.
* `pocket_g23_of_data` — the assembly: *twelve* rational `dihXf` enclosures,
  two `D6` lower bounds, the window datum, and the positivity of `mm1/mm2`
  imply the corrected leaf **if** the resulting arithmetic inequality holds.
* `pocketG23` — the corrected leaf as an explicit `Prop`.

## The quantitative obstruction (see `DELIVERY.md` §3)

The assembly is *sound* but its data cannot be supplied tightly enough by
**independent per-dihedral enclosures on the pocket box**: with the exact
per-dihedral extremes over the box the assembled lower bound is ≈ `−2.08`,
whereas the leaf needs `+0.0171` — the independent-enclosure loss (≈ `2.09`)
is ~50× the leaf's true margin (≈ `0.04`, `gen/leaf_g1.py`).  Closing the leaf
therefore needs either a joint (non-independent) certificate or a much finer
branch decomposition; that is the precise remainder reported in `DELIVERY.md`.

## ERRATA (2026-12-01, comment-only; lane `repo-hygiene-exec-w1`)

The figures in the previous section (assembled lower bound ≈ `−2.08`,
loss ~50×, leaf margin ≈ `0.04`) are a lane-side docstring draft.  They disagree
with the lane DELIVERY (−4.18 / ≈310× / 0.0135), and the margin was revised
again by `gamma23-quartic-w1`'s ERRATA ×4 (leaf margin actually ≤ `0.0024`;
per-slot monotonicity actually holds; the `m = 0` twin theorem covers the
contradictory-hypotheses slice; Gate-box corner `D6 < 0`).  Authoritative
numbers live in pq §1 (rows `gamma23-solidangle-w1` and `gamma23-quartic-w1`);
this docstring is historical.  `DELIVERY.md` is not in-repo — see
`~/c17_backup/lane_snapshots/gamma23-solidangle-w1/DELIVERY.md`.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Gamma23.Cell3
import Kepler.Text.PackingAuto21.Part01

set_option maxHeartbeats 1000000

namespace Kepler.Nli.Gamma23

open Kepler.Text

/-! ## 1. The explicit normal form of the pocket expression -/

/-- **`yOfX (gamma23Full8X m)` in terms of twelve `dihXf` values.**
Cell `126` uses `(U,V,W) = (y1²,y2²,y6²)`, cell `135` uses
`(U,V,W) = (y1²,y3²,y5²)`; `m` is the `h0cut` multiplier. -/
theorem pocketYOfX_eq (m y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma23Full8X m) y1 y2 y3 y4 y5 y6
      = (Real.sqrt (D6 (y1 * y1) (y2 * y2) (y6 * y6)) / 12 + 6 * mm1
          - (4 * mm1 / Real.pi)
              * (dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2
                + dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2
                + dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2)
          - (2 * mm1 / Real.pi)
              * (dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2
                + dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2
                + dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2)
          + (8 * mm2 / Real.pi)
              * (lfun (Real.sqrt (y1 * y1) / 2) * m * dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2
                + lfun (Real.sqrt (y2 * y2) / 2) * dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2
                + lfun (Real.sqrt (y6 * y6) / 2) * dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2))
        + (Real.sqrt (D6 (y1 * y1) (y3 * y3) (y5 * y5)) / 12 + 6 * mm1
          - (4 * mm1 / Real.pi)
              * (dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2
                + dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2
                + dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2)
          - (2 * mm1 / Real.pi)
              * (dihXf 2 (y1 * y1) (y3 * y3) (y5 * y5) 2 2
                + dihXf 2 (y3 * y3) (y5 * y5) (y1 * y1) 2 2
                + dihXf 2 (y5 * y5) (y1 * y1) (y3 * y3) 2 2)
          + (8 * mm2 / Real.pi)
              * (lfun (Real.sqrt (y1 * y1) / 2) * m * dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2
                + lfun (Real.sqrt (y3 * y3) / 2) * dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2
                + lfun (Real.sqrt (y5 * y5) / 2) * dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2))
        + (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
            - (dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6)
              + dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2)) * 0.008 := by
  simp only [yOfX, gamma23X_eq]
  rw [gamma3X_000_eq m (y1 * y1) (y2 * y2) (y6 * y6),
    gamma3X_000_eq m (y1 * y1) (y3 * y3) (y5 * y5)]

/-! ## 2. The corrected pocket leaf -/

/-- The **corrected** pocket: the `txqtpvc-6d-w1` `Gate.lean` box *with* the
bank's dihedral window `1.946 ≤ dih ≤ 2.089` (the "disjuncts 3 and 4 are
false" datum).  Machine evidence (`DELIVERY.md` §2): on this set
`γ23 ≥ 0.039`, i.e. the threshold `3·0.0057 = 0.0171` has a margin ≈ `0.022`;
without the window the same box contains `γ23 = 0.0123 < 0.0171`. -/
def pocketG23 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.4635 ≤ y1 → y1 ≤ 2.6508 →
    2 ≤ y2 → y2 ≤ 2.4 → 2 ≤ y3 → y3 ≤ 2.4 →
    2.79 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2.4 →
    2 ≤ y6 → y6 ≤ 2.4 →
    1.946 ≤ dihY y1 y2 y3 y4 y5 y6 → dihY y1 y2 y3 y4 y5 y6 ≤ 2.089 →
    3 * 0.0057 < yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6

/-- The corrected pocket implies the bank's **first disjunct** on the same
box (the disjunction only needs `γ23 > 3·0.0057`). -/
theorem pocket_disjunct_of_pocketG23 (h : pocketG23) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.4635 ≤ y1 → y1 ≤ 2.6508 →
      2 ≤ y2 → y2 ≤ 2.4 → 2 ≤ y3 → y3 ≤ 2.4 →
      2.79 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2.4 →
      2 ≤ y6 → y6 ≤ 2.4 →
      1.946 ≤ dihY y1 y2 y3 y4 y5 y6 → dihY y1 y2 y3 y4 y5 y6 ≤ 2.089 →
      (3 * 0.0057 < yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
        ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 < 2
        ∨ dihY y1 y2 y3 y4 y5 y6 > 2.089
        ∨ dihY y1 y2 y3 y4 y5 y6 < 1.946
        ∨ etaY y1 y2 y6 ^ 2 > 1.34 ^ 2
        ∨ etaY y1 y3 y5 ^ 2 > 1.34 ^ 2) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2
  exact Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hw1 hw2)

/-! ## 3. The conditional assembly -/

/-- **Pocket leaf from twelve `dihXf` enclosures.**  The data:

* `d126lo`, `d135lo` — lower bounds on the two `D6` quartics (`> 0` needed);
* for each cell, the three **edge** dihedral enclosures (`lo ≤ dih ≤ hi`) and
  the three **spoke** dihedral enclosures;
* the `lfun` lower bounds `lU/lV/lW ≥ 0` (and `m ≥ 0`, `mm1, mm2 ≥ 0`);
* the window datum `1.946 ≤ dih` and the two "regularized" dihedral upper
  bounds `hi126, hi135`;
* `hL` — the resulting *arithmetic* inequality (the only non-interval input).

Then the pocket threshold `3·0.0057` is met. -/
theorem pocket_g23_of_data (m y1 y2 y3 y4 y5 y6 : ℝ)
    (hmm1 : 0 ≤ mm1) (hmm2 : 0 ≤ mm2) (hm : 0 ≤ m) (hpi : 0 < Real.pi)
    (d126lo d135lo : ℝ) (h126lo0 : 0 ≤ d126lo) (h135lo0 : 0 ≤ d135lo)
    (hD126 : d126lo ≤ D6 (y1 * y1) (y2 * y2) (y6 * y6))
    (hD135 : d135lo ≤ D6 (y1 * y1) (y3 * y3) (y5 * y5))
    (loA hiA loB hiB loC hiC loa1 hia1 loa2 hia2 loa3 hia3 : ℝ)
    (hAlo : loA ≤ dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2)
    (hAhi : dihXf (y1 * y1) 2 (y6 * y6) 2 (y2 * y2) 2 ≤ hiA)
    (hBlo : loB ≤ dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2)
    (hBhi : dihXf (y2 * y2) 2 (y1 * y1) 2 (y6 * y6) 2 ≤ hiB)
    (hClo : loC ≤ dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2)
    (hChi : dihXf (y6 * y6) 2 (y2 * y2) 2 (y1 * y1) 2 ≤ hiC)
    (ha1lo : loa1 ≤ dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2)
    (ha1hi : dihXf 2 (y1 * y1) (y2 * y2) (y6 * y6) 2 2 ≤ hia1)
    (ha2lo : loa2 ≤ dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2)
    (ha2hi : dihXf 2 (y2 * y2) (y6 * y6) (y1 * y1) 2 2 ≤ hia2)
    (ha3lo : loa3 ≤ dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2)
    (ha3hi : dihXf 2 (y6 * y6) (y1 * y1) (y2 * y2) 2 2 ≤ hia3)
    (lU lV lW : ℝ) (hlU : lU ≤ lfun (Real.sqrt (y1 * y1) / 2))
    (hlV : lV ≤ lfun (Real.sqrt (y2 * y2) / 2))
    (hlW : lW ≤ lfun (Real.sqrt (y6 * y6) / 2))
    (hU0 : 0 ≤ lU) (hV0 : 0 ≤ lV) (hW0 : 0 ≤ lW)
    (hAlo0 : 0 ≤ loA) (hBlo0 : 0 ≤ loB) (hClo0 : 0 ≤ loC)
    (loA' hiA' loB' hiB' loC' hiC' loa1' hia1' loa2' hia2' loa3' hia3' : ℝ)
    (hAlo' : loA' ≤ dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2)
    (hAhi' : dihXf (y1 * y1) 2 (y5 * y5) 2 (y3 * y3) 2 ≤ hiA')
    (hBlo' : loB' ≤ dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2)
    (hBhi' : dihXf (y3 * y3) 2 (y1 * y1) 2 (y5 * y5) 2 ≤ hiB')
    (hClo' : loC' ≤ dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2)
    (hChi' : dihXf (y5 * y5) 2 (y3 * y3) 2 (y1 * y1) 2 ≤ hiC')
    (ha1lo' : loa1' ≤ dihXf 2 (y1 * y1) (y3 * y3) (y5 * y5) 2 2)
    (ha1hi' : dihXf 2 (y1 * y1) (y3 * y3) (y5 * y5) 2 2 ≤ hia1')
    (ha2lo' : loa2' ≤ dihXf 2 (y3 * y3) (y5 * y5) (y1 * y1) 2 2)
    (ha2hi' : dihXf 2 (y3 * y3) (y5 * y5) (y1 * y1) 2 2 ≤ hia2')
    (ha3lo' : loa3' ≤ dihXf 2 (y5 * y5) (y1 * y1) (y3 * y3) 2 2)
    (ha3hi' : dihXf 2 (y5 * y5) (y1 * y1) (y3 * y3) 2 2 ≤ hia3')
    (lU' lV' lW' : ℝ) (hlU' : lU' ≤ lfun (Real.sqrt (y1 * y1) / 2))
    (hlV' : lV' ≤ lfun (Real.sqrt (y3 * y3) / 2))
    (hlW' : lW' ≤ lfun (Real.sqrt (y5 * y5) / 2))
    (hU0' : 0 ≤ lU') (hV0' : 0 ≤ lV') (hW0' : 0 ≤ lW')
    (hAlo0' : 0 ≤ loA') (hBlo0' : 0 ≤ loB') (hClo0' : 0 ≤ loC')
    (hwin1 : 1.946 ≤ dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hi126 hi135 : ℝ)
    (h126 : dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) ≤ hi126)
    (h135 : dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 ≤ hi135)
    (hL : 3 * 0.0057 <
      (Real.sqrt d126lo / 12 + 6 * mm1
          - (4 * mm1 / Real.pi) * (hiA + hiB + hiC)
          - (2 * mm1 / Real.pi) * (hia1 + hia2 + hia3)
          + (8 * mm2 / Real.pi) * (m * (lU * loA) + lV * loB + lW * loC))
        + (Real.sqrt d135lo / 12 + 6 * mm1
          - (4 * mm1 / Real.pi) * (hiA' + hiB' + hiC')
          - (2 * mm1 / Real.pi) * (hia1' + hia2' + hia3')
          + (8 * mm2 / Real.pi) * (m * (lU' * loA') + lV' * loB' + lW' * loC'))
        + 0.008 * (1.946 - hi126 - hi135)) :
    3 * 0.0057 < yOfX (gamma23Full8X m) y1 y2 y3 y4 y5 y6 := by
  show 3 * 0.0057 < gamma23Full8X m (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
    (y5 * y5) (y6 * y6)
  have h1 := gamma3X_000_lb (m := m) (U := y1 * y1) (V := y2 * y2) (W := y6 * y6)
    (dlo := d126lo) (hiA := hiA) (loA := loA) (hiB := hiB) (loB := loB)
    (hiC := hiC) (loC := loC) (hia1 := hia1) (loa1 := loa1) (hia2 := hia2)
    (loa2 := loa2) (hia3 := hia3) (loa3 := loa3) (lU := lU) (lV := lV) (lW := lW)
    hm hmm1 hmm2 hpi h126lo0 hD126 hAlo hAhi hBlo hBhi hClo hChi ha1lo ha1hi
    ha2lo ha2hi ha3lo ha3hi hlU hlV hlW hU0 hV0 hW0 hAlo0 hBlo0 hClo0
  have h2 := gamma3X_000_lb (m := m) (U := y1 * y1) (V := y3 * y3) (W := y5 * y5)
    (dlo := d135lo) (hiA := hiA') (loA := loA') (hiB := hiB') (loB := loB')
    (hiC := hiC') (loC := loC') (hia1 := hia1') (loa1 := loa1') (hia2 := hia2')
    (loa2 := loa2') (hia3 := hia3') (loa3 := loa3') (lU := lU') (lV := lV') (lW := lW')
    hm hmm1 hmm2 hpi h135lo0 hD135 hAlo' hAhi' hBlo' hBhi' hClo' hChi' ha1lo' ha1hi'
    ha2lo' ha2hi' ha3lo' ha3hi' hlU' hlV' hlW' hU0' hV0' hW0' hAlo0' hBlo0' hClo0'
  have h3 := gamma23X_lb (m := m) (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
    (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    h1 h2 hwin1 h126 h135
  linarith

/-! ## 4. Axiom audit -/

#print axioms Kepler.Nli.Gamma23.pocketYOfX_eq
#print axioms Kepler.Nli.Gamma23.pocketG23
#print axioms Kepler.Nli.Gamma23.pocket_disjunct_of_pocketG23
#print axioms Kepler.Nli.Gamma23.pocket_g23_of_data

end Kepler.Nli.Gamma23
