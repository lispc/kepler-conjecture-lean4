/-
Kepler.Nli.Kernels.Qitnpea.QitnpeaTable — QITNPEA corner table, part 4/4:
**the first instance of the generic corner-table API**.

Part 4 of the probe sample (`T4_table.lean`, lane `qitnpea-table-probe-w1`):
the two-row sample table of `nliRestQITNPEA1_*` and its single kernel
`decide`.  Here the *reusable* half of that sample is factored out into
`Kepler.Nli.CornerTable` (`RowCert`, `checkRows`, `checkTable`,
`checkRows_sound`, `cornerLB_two`), and this module is the instance:

* `certA` / `certB` — the two `Kepler.Nli.RowCert`s.  `check` is the row's
  guard bundle plus threshold comparison in `ℤ`/`Dyadic`; `sound` is
  `checkRow_sound`, hence `rowComp_sound` (the QITNPEA-specific row lemma);
* `checkRows` — the sample's own two-row `Bool` (kept verbatim);
* `checkRows_sound` — now *derived* from the generic `Kepler.Nli.cornerLB_two`
  instead of being re-proved row by row (statement unchanged);
* `checkRows_decide : checkRows = true := by decide` — **the single kernel
  decision** (two corners, 14 `dihY` slots each).  Axioms: `[propext]` — the
  table `Bool` is built from the `decide`-based primitives `Dyadic.ble` /
  `blt`, whose `Int`-comparison `Decidable` proof components carry `propext`
  (probe: `Dyadic.ble`/`blt` reductions are exactly `[propext]`).  The
  reduction itself is pure kernel: no `native_decide`, no
  `Classical.choice`, no `Quot.sound`;
* `cornerLB_two` — both corners, discharged end to end (statement unchanged);
* `cornerLB_two_closed` — the same with **no external input**: the three
  brackets `PiBracket` / `Mm1Bracket` / `Mm2Bracket` are discharged by the
  landed `Kepler.Text.gamma4-val` lemmas (`ORCH_ERRATA.md` section 2 of the
  probe snapshot upgraded the acceptance to this form);
* `checkRows_eq_checkTable` / `checkTable_decide` — the instance's `Bool`
  *is* the generic heterogeneous `checkTable`, so ox3q1h / ZTG can either keep
  their own two-row `Bool` (as here) or use `checkTable` directly.

Provenance: statements, names and numerals of the five sample items are kept
byte-identical (`tblA`, `tblB`, `checkRow`, `checkRows`, `checkRow_sound`,
`checkRows_sound`, `checkRows_decide`, `cornerLB_two`); only the proofs of
`checkRows_sound` (rerouted through the generic API) and the new
`certA`/`certB`/`cornerLB_two_closed`/`checkTable*` items are new.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Kernels.Qitnpea.QitnpeaTableRow
import Kepler.Nli.Core.CornerTable
import Kepler.Text.Gamma4Val

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

namespace QITNPEATable

open Kepler.Interval
open Kepler.Text

/-! ## 10. The table and the single kernel decision -/

/-- Row A: the corner `(2.52, 2, 2.4635, 2.6508, 2, 2)` (census at `10^-4`),
the corner-battery argmin of `nliRestQITNPEA1_1_2`. -/
def tblA : List ℤ := [25200, 20000, 24635, 26508, 20000, 20000]

/-- Row B: the corner `(2.52, 2, 2.6508, 2, 2, 2)`, the corner-battery argmin
of `nliRestQITNPEA1_2_0`. -/
def tblB : List ℤ := [25200, 20000, 26508, 20000, 20000, 20000]

/-- One table row's check: the guard bundle **and** the threshold comparison,
both in `ℤ`/`Dyadic` arithmetic, hence one kernel `decide`. -/
def checkRow (thrN thrD : ℤ) (r : List ℤ) : Bool :=
  let x := rowComp r TN OUT
  x.2 && Kepler.Interval.Dyadic.blt (qHi thrN thrD) x.1

/-- The whole sample table: one `Bool`. -/
def checkRows : Bool :=
  checkRow 114 10000 tblA && checkRow 57 10000 tblB

/-- Reflection of one row: a passing check yields the strict rational
lower bound. -/
theorem checkRow_sound (thrN thrD : ℤ) (r : List ℤ) (hd : 0 < thrD)
    (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket)
    (h : checkRow thrN thrD r = true) :
    (thrN : ℝ) / thrD < rowG4 r := by
  unfold checkRow at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hg4 := rowComp_sound r hbpi hm1 hm2 h1
  have hlt := Kepler.Interval.Dyadic.blt_toReal h2
  have hle := qHi_ge (n := thrN) (d := thrD) hd
  linarith

/-! ### The instance certificates (the generic-API wiring) -/

/-- Corner A as a generic `Kepler.Nli.RowCert`: threshold `114/10000`,
value `gamma4fgcy` at the row, soundness from `checkRow_sound` (hence
`rowComp_sound`). -/
noncomputable def certA (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    Kepler.Nli.RowCert where
  check := checkRow 114 10000
  val := rowG4
  bound := 114 / 10000
  sound := fun r h => checkRow_sound 114 10000 r (by norm_num) hbpi hm1 hm2 h

/-- Corner B as a generic `Kepler.Nli.RowCert`: threshold `57/10000`. -/
noncomputable def certB (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    Kepler.Nli.RowCert where
  check := checkRow 57 10000
  val := rowG4
  bound := 57 / 10000
  sound := fun r h => checkRow_sound 57 10000 r (by norm_num) hbpi hm1 hm2 h

/-- **The reflection lemma of the table**: one `Bool` decision gives both
corners' γ4 lower bounds.  (Proof rerouted through the generic
`Kepler.Nli.cornerLB_two`; statement byte-identical to the sample.) -/
theorem checkRows_sound (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket)
    (h : checkRows = true) :
    (114 : ℝ) / 10000 < rowG4 tblA ∧ (57 : ℝ) / 10000 < rowG4 tblB := by
  have h' : (certA hbpi hm1 hm2).check tblA && (certB hbpi hm1 hm2).check tblB = true := by
    simpa [checkRows, certA, certB] using h
  simpa [certA, certB] using
    Kepler.Nli.cornerLB_two (certA hbpi hm1 hm2) (certB hbpi hm1 hm2) tblA tblB h'

/-- **The single kernel decision.**  Two corners, 14 `dihY` slots each, one
`decide`. -/
theorem checkRows_decide : checkRows = true := by decide

/-- Both corners of the sample table, discharged end to end. -/
theorem cornerLB_two (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    (114 : ℝ) / 10000 < rowG4 tblA ∧ (57 : ℝ) / 10000 < rowG4 tblB :=
  checkRows_sound hbpi hm1 hm2 checkRows_decide

/-- **Both corners with no external input.**  The three bracket hypotheses are
the landed `Kepler.Text.gamma4-val` lemmas' consumer forms
(`ORCH_ERRATA.md` section 2 of the probe snapshot). -/
theorem cornerLB_two_closed :
    (114 : ℝ) / 10000 < rowG4 tblA ∧ (57 : ℝ) / 10000 < rowG4 tblB :=
  cornerLB_two ⟨Kepler.Text.g4v_pi_bounds_d8.1, Kepler.Text.g4v_pi_bounds_d8.2⟩
    Kepler.Text.g4v_mm1_bounds Kepler.Text.g4v_mm2_bounds

/-! ### The instance seen through the generic heterogeneous table -/

/-- The instance's own two-row `Bool` **is** the generic table of the two
certificates (definitional, up to the list's trailing `&& true`). -/
theorem checkRows_eq_checkTable (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    checkRows = Kepler.Nli.checkTable
      [(certA hbpi hm1 hm2, tblA), (certB hbpi hm1 hm2, tblB)] := by
  simp [checkRows, Kepler.Nli.checkTable, certA, certB]

/-- The generic heterogeneous table of the two corners passes: the
generic-API form of `checkRows_decide` (no second kernel decision; derived by
rewriting the definitional bridge). -/
theorem checkTable_decide (hbpi : PiBracket) (hm1 : Mm1Bracket) (hm2 : Mm2Bracket) :
    Kepler.Nli.checkTable [(certA hbpi hm1 hm2, tblA), (certB hbpi hm1 hm2, tblB)] = true := by
  rw [← checkRows_eq_checkTable hbpi hm1 hm2]
  exact checkRows_decide

#print axioms checkRows_decide
#print axioms cornerLB_two
#print axioms cornerLB_two_closed
#print axioms rowComp_sound
#print axioms dihYAt_sound
#print axioms sqrtD_sound
#print axioms Kepler.Nli.cornerLB_two
#print axioms Kepler.Nli.checkRows_decide

end QITNPEATable
