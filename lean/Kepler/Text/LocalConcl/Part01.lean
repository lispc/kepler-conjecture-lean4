/-
  Part 1/3 of `Kepler.Text.LocalConcl`, split verbatim from
  `Kepler/Text/LocalConcl.lean` @ HEAD 004237b6 (module refactor lane refactor-c1b).
  No statement, definition or proof body was edited; only file layout.
-/
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto11
import Kepler.Text.LocalAuto8
import Kepler.Text.LocalAuto12
import Kepler.Text.LocalAuto13
import Kepler.Text.LocalAuto14
import Kepler.Text.LocalAuto15
import Kepler.Text.LocalAuto16
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto18
import Kepler.Text.LocalAuto19
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto21
import Kepler.Text.LocalAuto22
import Kepler.Text.LocalAuto23
import Kepler.Text.LocalAuto24
import Kepler.Text.LocalAuto25
import Kepler.Text.LocalAuto26
import Kepler.Text.LocalAuto27
import Kepler.Text.LocalAuto28
import Kepler.Text.LocalAuto29
import Kepler.Text.LocalAuto30
import Kepler.Text.LocalAuto31
import Kepler.Text.LocalAuto32
import Kepler.Text.LocalAuto33
import Kepler.Text.LocalAuto34
import Kepler.Text.LocalAuto35
import Kepler.Text.LocalAuto36
import Kepler.Text.LocalAuto37
import Kepler.Text.LocalAuto38
import Kepler.Text.VasMasterKit
import Kepler.Text.VasTuaKit
import Kepler.Text.YebwjngKit
import Mathlib

namespace Kepler.Text

set_option maxHeartbeats 5000000

open Kepler.Geom Set Classical

/-! ### LA19 materialization capstone (lane lv1112-w1, 2026-11-04, after the leftover-mat-scout-2 workorder LV12):
the 110 public top-level LocalAuto19 clean theorem exits (scout seeds_clean.txt LA19 group; the 32 sorried
`terminal_pent_tau*` / `taud_minimizer_*` / `terminal_hex_*_reduction` / `OWZLKVY4_p19` family exits are NOT included --
their debt is the terminal nonlinear DB line (OWZLKVY4_p19 LocalAuto19:445 NEEDS-DB: the nonlinear database
`taud ≤ taum` conjugation; W6a/§5-M1 family) per the scout verdict table), of which 110 are statable from LocalConcl
and are re-exposed as ONE conjunction below; 0 exits are dropped per the no-forcing rule (each drop named in the theorem
docstring).
Self-contained section: pure insertion, zero new imports (LA19 already imported at :490), zero proof obligations
(body = the exit assembly itself), own `#print axioms` probe (the shared la34 footer untouched).
The scoped heartbeat raise mirrors the file-level `set_option maxHeartbeats` above: a 110-conjunct statement exceeds
even the file budget during statement elaboration (lv910 measured the 71-conjunct PA4 case against the 200000 default).
-/

set_option maxHeartbeats 50000000 in

/-- LA19 materialization capstone (scout lane leftover-mat-scout-2
workorder LV12, implementation lane lv1112-w1, 2026-11-04).  The
110 public top-level Kepler.Text.LocalAuto19 theorem exits unreachable from every
e2e root (scout probe1/probe2: GROUP_VS_CONE fresh sorried-0, standard-three
axiom face on the axprobe sample); 110 of them are statable from
LocalConcl and are re-exposed as ONE conjunction.
Implemented here: 110 of the 110.
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its Kepler.Text.LocalAuto19 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the first depth-0 `:=` by the generator gen_items.py,
bracket-balance guarded); compiler-generated equation/aux lemmas have no
source statement anywhere, so their conjunct is the `#check @name` printer
dump verbatim and each passes a per-item sigtest (the `⟨...⟩` assembly below
must unify it definitionally with the constant's type; printer dumps with
proof-term elision `...` are dropped per the lv12-w1 t_eqlemma_microtest
evidence, each drop named above).  Semantic identity of every conjunct is
re-verified by that assembly (each element must have exactly its conjunct's
type); the per-conjunct comments carry each exit's Kepler.Text.LocalAuto19 declaration
line and file-local docstring HOL anchor.  Conjunct order: the scout
seed-list order (probe1 SEED list).  Body = the assembly of the exit
constants -- zero new proof obligations, zero new imports. -/
theorem la19_wire_capstone_w1 :
    -- 1. Kepler.Text.OPEN_REAL_INTERVAL_SING_p19 (Kepler.Text.LocalAuto19:455; HOL `OPEN_REAL_INTERVAL_SING`)
    (∀ (a b c : ℝ),
    Set.Ioo a b ≠ {c}
    ) ∧
    -- 2. Kepler.Text.REAL_WLOG_AAB_SIMPLEX_p19 (Kepler.Text.LocalAuto19:1574; HOL `REAL_WLOG_AAB_SIMPLEX`)
    (∀ {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
          (hswap : ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 = P y3 y2 y1 y6 y5 y4)
          (hord : ∀ y1 y2 y3 y4 y5 y6, y4 ≤ y6 → P y1 y2 y3 y4 y5 y6),
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6
    ) ∧
    -- 3. Kepler.Text.REAL_WLOG_ABB_SIMPLEX_p19 (Kepler.Text.LocalAuto19:1585; HOL `REAL_WLOG_ABB_SIMPLEX`)
    (∀ {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
          (hswap : ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 = P y1 y3 y2 y4 y6 y5)
          (hord : ∀ y1 y2 y3 y4 y5 y6, y6 ≤ y5 → P y1 y2 y3 y4 y5 y6),
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6
    ) ∧
    -- 4. Kepler.Text.REAL_WLOG_S3_SIMPLEX_p19 (Kepler.Text.LocalAuto19:1544; HOL `REAL_WLOG_S3_SIMPLEX`)
    (∀ {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
          (hcyc : ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 = P y3 y1 y2 y6 y4 y5)
          (hswap : ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 = P y2 y1 y3 y5 y4 y6)
          (hord : ∀ y1 y2 y3 y4 y5 y6, y4 ≤ y6 → y6 ≤ y5 → P y1 y2 y3 y4 y5 y6),
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6
    ) ∧
    -- 5. Kepler.Text.abcOfQuadratic_p19_quad (Kepler.Text.LocalAuto19:1014; no HOL anchor line in file docstring)
    (∀ (A B C : ℝ),
    abcOfQuadratic_p19 (fun t => A * t * t + B * t + C) = (A, B, C)
    ) ∧
    -- 6. Kepler.Text.continuous_preimage_closed_p19 (Kepler.Text.LocalAuto19:777; HOL `continuous_preimage_closed`)
    (∀ {f : ℝ → ℝ} {s t : Set ℝ}
          (hs : IsClosed s) (ht : IsClosed t) (hc : ContinuousOn f s),
    IsClosed {x | x ∈ s ∧ f x ∈ t}
    ) ∧
    -- 7. Kepler.Text.continuous_preimage_open_p19 (Kepler.Text.LocalAuto19:788; HOL `continuous_preimage_open`)
    (∀ {f : ℝ → ℝ} {s t : Set ℝ}
          (hs : IsOpen s) (ht : IsOpen t) (hc : ContinuousOn f s),
    IsOpen {x | x ∈ s ∧ f x ∈ t}
    ) ∧
    -- 8. Kepler.Text.delta126x_p19.eq_1 (Kepler.Text.LocalAuto19:135; compiler-generated equation/aux lemma (parent def `delta126x_p19` at Kepler.Text.LocalAuto19:135; no source statement; sigtest = assembly elaboration))
    (∀ (s3 s4 s5 x1 x2 x3 x4 x5 x6 : ℝ),
          delta126x_p19 s3 s4 s5 x1 x2 x3 x4 x5 x6 = deltaX x1 x2 s3 s4 s5 x6
    ) ∧
    -- 9. Kepler.Text.delta135x_p19.eq_1 (Kepler.Text.LocalAuto19:141; compiler-generated equation/aux lemma (parent def `delta135x_p19` at Kepler.Text.LocalAuto19:141; no source statement; sigtest = assembly elaboration))
    (∀ (s2 s4 s6 x1 x2 x3 x4 x5 x6 : ℝ),
          delta135x_p19 s2 s4 s6 x1 x2 x3 x4 x5 x6 = deltaX x1 s2 x3 s4 x5 s6
    ) ∧
    -- 10. Kepler.Text.delta234x_p19.eq_1 (Kepler.Text.LocalAuto19:138; compiler-generated equation/aux lemma (parent def `delta234x_p19` at Kepler.Text.LocalAuto19:138; no source statement; sigtest = assembly elaboration))
    (∀ (s1 s5 s6 x1 x2 x3 x4 x5 x6 : ℝ),
          delta234x_p19 s1 s5 s6 x1 x2 x3 x4 x5 x6 = deltaX s1 x2 x3 x4 s5 s6
    ) ∧
    -- 11. Kepler.Text.deltaX_perm_p19 (Kepler.Text.LocalAuto19:1351; no HOL anchor line in file docstring)
    (∀ (a b c d e f : ℝ),
    deltaX a b c d e f = deltaX c a b f d e
    ) ∧
    -- 12. Kepler.Text.deltaX_swap_p19 (Kepler.Text.LocalAuto19:1478; no HOL anchor line in file docstring)
    (∀ (a b c d e f : ℝ),
    deltaX a b c d e f = deltaX a c b d f e
    ) ∧
    -- 13. Kepler.Text.deltaX_vert12_p19 (Kepler.Text.LocalAuto19:1369; no HOL anchor line in file docstring)
    (∀ (a b c d e f : ℝ),
    deltaX a b c d e f = deltaX b a c e d f
    ) ∧
    -- 14. Kepler.Text.deltaY_hasDerivAt_p19 (Kepler.Text.LocalAuto19:474; no HOL anchor line in file docstring)
    (∀ (t y2 y3 y4 y5 y6 : ℝ),
    HasDerivAt (fun q => deltaY q y2 y3 y4 y5 y6)
          (2 * t * deltaX1_p19 (t * t) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) t
    ) ∧
    -- 15. Kepler.Text.delta_diff_p19 (Kepler.Text.LocalAuto19:1006; HOL `delta_diff`)
    (∀ (x1 z1 x2 x3 x4 x5 x6 : ℝ),
    deltaX x1 x2 x3 x4 x5 x6
          = deltaX z1 x2 x3 x4 x5 x6 + deltaX1_p19 x1 x2 x3 x4 x5 x6 * (x1 - z1)
            + x4 * (x1 - z1) ^ 2
    ) ∧
    -- 16. Kepler.Text.delta_y_continuous_p19 (Kepler.Text.LocalAuto19:751; HOL `delta_y_continuous`)
    (∀ (y2 y3 y4 y5 y6 : ℝ),
    ContinuousOn (fun q => deltaY q y2 y3 y4 y5 y6) Set.univ
    ) ∧
    -- 17. Kepler.Text.delta_y_sym_cases2_p19 (Kepler.Text.LocalAuto19:1276; HOL `delta_y_sym_cases2`)
    (∀ (y1 y2 y3 y4 y5 y6 a : ℝ),
    deltaY a y3 y1 y5 2 2 = deltaY a y1 y3 y5 2 2 ∧
          deltaY a y3 y2 y4 2 2 = deltaY a y2 y3 y4 2 2 ∧
          deltaY a y2 y1 y6 2 2 = deltaY a y1 y2 y6 2 2
    ) ∧
    -- 18. Kepler.Text.deriv_form_taud_p19 (Kepler.Text.LocalAuto19:517; HOL `deriv_form_taud`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ)
          (hd : 0 < deltaY y1 y2 y3 y4 y5 y6),
    derivedForm (0 < deltaY y1 y2 y3 y4 y5 y6)
          (fun q => taudP19 q y2 y3 y4 y5 y6)
          ((-0.07 * deltaY y1 y2 y3 y4 y5 y6 +
              muY_p19 y1 y2 y3 * (yOfX deltaX1_p19 y1 y2 y3 y4 y5 y6 * y1) +
              (sol0 / (2 * h0 - 2)) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) /
            Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))
          y1 Set.univ
    ) ∧
    -- 19. Kepler.Text.derived_form_F_p19 (Kepler.Text.LocalAuto19:470; HOL `derived_form_F`)
    (∀ (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ),
    derivedForm False f f' x s
    ) ∧
    -- 20. Kepler.Text.derived_form_delta_y_p19 (Kepler.Text.LocalAuto19:508; HOL `derived_form_delta_y`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
    derivedForm True (fun q => deltaY q y2 y3 y4 y5 y6)
          (yOfX deltaX1_p19 y1 y2 y3 y4 y5 y6 * 2 * y1) y1 Set.univ
    ) ∧
    -- 21. Kepler.Text.derived_form_taud_ALT_p19 (Kepler.Text.LocalAuto19:570; HOL `derived_form_taud_ALT`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ)
          (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3),
    derivedForm (0 < deltaY y1 y2 y3 y4 y5 y6 ∧ 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3)
          (fun q => taudP19 q y2 y3 y4 y5 y6)
          (yOfX taudD1numX_p19 y1 y2 y3 y4 y5 y6 /
            Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))
          y1 Set.univ
    ) ∧
    -- 22. Kepler.Text.derived_form_taud_D3_p19 (Kepler.Text.LocalAuto19:629; HOL `derived_form_taud_D3`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
    ∃ f' : ℝ, derivedForm (0 < deltaY y1 y2 y3 y4 y5 y6 ∧ 0 < y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3)
          (fun q => yOfX taudD2numX_p19 q y2 y3 y4 y5 y6 /
            Real.sqrt (deltaY q y2 y3 y4 y5 y6) ^ 3)
          f' y1 Set.univ
    ) ∧
    -- 23. Kepler.Text.edge2_flatD_sym_p19 (Kepler.Text.LocalAuto19:1293; HOL `edge2_flatD_sym`)
    (∀ (d y1 y2 y3 a : ℝ),
    edge2FlatDX1_p19 d y1 y2 y3 a a = edge2FlatDX1_p19 d y2 y1 y3 a a
    ) ∧
    -- 24. Kepler.Text.edge2_flatD_x1_delta_lemma2_p19 (Kepler.Text.LocalAuto19:1028; HOL `edge2_flatD_x1_delta_lemma2`)
    (∀ (d x1 x2 x3 x4 x5 x6 : ℝ)
          (hd : deltaX x1 x2 x3 x4 x5 x6 = d) (hx4 : 0 < x4)
          (hΔ : deltaX1_p19 x1 x2 x3 x4 x5 x6 < 0),
    edge2FlatDX1_p19 d x2 x3 x4 x5 x6 = x1
    ) ∧
    -- 25. Kepler.Text.edge2_flatD_x1_sym_cases_p19 (Kepler.Text.LocalAuto19:1305; HOL `edge2_flatD_x1_sym_cases`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
    edge2FlatDX1_p19 0 (y3 * y3) (y2 * y2) (y4 * y4) (2 * 2) (2 * 2)
            = edge2FlatDX1_p19 0 (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) ∧
          edge2FlatDX1_p19 0 (y3 * y3) (y1 * y1) (y5 * y5) (2 * 2) (2 * 2)
            = edge2FlatDX1_p19 0 (y1 * y1) (y3 * y3) (y5 * y5) (2 * 2) (2 * 2) ∧
          edge2FlatDX1_p19 0 (y2 * y2) (y1 * y1) (y6 * y6) (2 * 2) (2 * 2)
            = edge2FlatDX1_p19 0 (y1 * y1) (y2 * y2) (y6 * y6) (2 * 2) (2 * 2)
    ) ∧
    -- 26. Kepler.Text.eulerA_x_sym_cases_p19 (Kepler.Text.LocalAuto19:1326; HOL `eulerA_x_sym_cases`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
    yOfX eulerAx_p19 y2 y1 y3 y5 y4 y6 = yOfX eulerAx_p19 y1 y2 y3 y4 y5 y6 ∧
          yOfX eulerAx_p19 y3 y1 y2 y6 y4 y5 = yOfX eulerAx_p19 y1 y2 y3 y4 y5 y6 ∧
          yOfX eulerAx_p19 y3 y2 y1 y6 y5 y4 = yOfX eulerAx_p19 y1 y2 y3 y4 y5 y6 ∧
          yOfX eulerAx_p19 y1 y3 y2 y4 y6 y5 = yOfX eulerAx_p19 y1 y2 y3 y4 y5 y6
    ) ∧
    -- 27. Kepler.Text.flatTerm2_126x_p19.eq_1 (Kepler.Text.LocalAuto19:193; compiler-generated equation/aux lemma (parent def `flatTerm2_126x_p19` at Kepler.Text.LocalAuto19:193; no source statement; sigtest = assembly elaboration))
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
          flatTerm2_126x_p19 d a b x1 x2 x3 x4 x5 x6 = flatTerm_p19 √(edge2FlatDX1_p19 d x1 x2 x6 a b)
    ) ∧
    -- 28. Kepler.Text.flatTerm2_135x_p19.eq_1 (Kepler.Text.LocalAuto19:198; compiler-generated equation/aux lemma (parent def `flatTerm2_135x_p19` at Kepler.Text.LocalAuto19:198; no source statement; sigtest = assembly elaboration))
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
          flatTerm2_135x_p19 d a b x1 x2 x3 x4 x5 x6 = flatTerm_p19 √(edge2FlatDX1_p19 d x1 x3 x5 a b)
    ) ∧
    -- 29. Kepler.Text.flatTerm2_234x_p19.eq_1 (Kepler.Text.LocalAuto19:203; compiler-generated equation/aux lemma (parent def `flatTerm2_234x_p19` at Kepler.Text.LocalAuto19:203; no source statement; sigtest = assembly elaboration))
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
          flatTerm2_234x_p19 d a b x1 x2 x3 x4 x5 x6 = flatTerm_p19 √(edge2FlatDX1_p19 d x2 x3 x4 a b)
    ) ∧
    -- 30. Kepler.Text.flatTerm_p19.eq_1 (Kepler.Text.LocalAuto19:116; compiler-generated equation/aux lemma (parent def `flatTerm_p19` at Kepler.Text.LocalAuto19:116; no source statement; sigtest = assembly elaboration))
    (∀ (y : ℝ), flatTerm_p19 y = sol0 * (y - 2 * h0) / (2 * h0 - 2)
    ) ∧
    -- 31. Kepler.Text.flat_term_2_p19 (Kepler.Text.LocalAuto19:889; HOL `flat_term_2`)
    (flatTerm_p19 2 = -sol0
    ) ∧
    -- 32. Kepler.Text.flat_term_2h0_p19 (Kepler.Text.LocalAuto19:897; HOL `flat_term_2h0`)
    (flatTerm_p19 (2 * h0) = 0
    ) ∧
    -- 33. Kepler.Text.flat_term_neg_p19 (Kepler.Text.LocalAuto19:382; HOL `flat_term_neg`)
    (∀ (y : ℝ) (hy : y ≤ 2 * h0),
    flatTerm_p19 y ≤ 0
    ) ∧
    -- 34. Kepler.Text.flat_term_sol0_p19 (Kepler.Text.LocalAuto19:903; HOL `flat_term_sol0`)
    (∀ (y : ℝ) (hy : 2 ≤ y),
    -sol0 ≤ flatTerm_p19 y
    ) ∧
    -- 35. Kepler.Text.h0_num_p19 (Kepler.Text.LocalAuto19:336; no HOL anchor line in file docstring)
    (h0 = 1.26 ∧ 2 * h0 = 2.52 ∧ 2 * h0 - 2 = 0.52
    ) ∧
    -- 36. Kepler.Text.ineq_sym_s2_aab_p19 (Kepler.Text.LocalAuto19:1450; HOL `ineq_sym_s2_aab`)
    (∀ {y4 y6 : ℝ} {p : List (ℝ × ℝ × ℝ)} {r : Prop}
          (hp : ineqP19 p (r ∨ y6 < y4)) (hord : y4 ≤ y6),
    ineqP19 p r
    ) ∧
    -- 37. Kepler.Text.ineq_sym_s2_abb_p19 (Kepler.Text.LocalAuto19:1464; HOL `ineq_sym_s2_abb`)
    (∀ {y5 y6 : ℝ} {p : List (ℝ × ℝ × ℝ)} {r : Prop}
          (hp : ineqP19 p (r ∨ y5 < y6)) (hord : y6 ≤ y5),
    ineqP19 p r
    ) ∧
    -- 38. Kepler.Text.ineq_sym_s3_p19 (Kepler.Text.LocalAuto19:1434; HOL `ineq_sym_s3`)
    (∀ {y4 y5 y6 : ℝ} {p : List (ℝ × ℝ × ℝ)} {r : Prop}
          (hp : ineqP19 p (r ∨ y6 < y4 ∨ y5 < y6)) (hord : y4 ≤ y6 ∧ y6 ≤ y5),
    ineqP19 p r
    ) ∧
    -- 39. Kepler.Text.mu6X_p19.eq_1 (Kepler.Text.LocalAuto19:113; compiler-generated equation/aux lemma (parent def `mu6X_p19` at Kepler.Text.LocalAuto19:113; no source statement; sigtest = assembly elaboration))
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ), mu6X_p19 x1 x2 x3 x4 x5 x6 = muY_p19 √x1 √x2 √x3
    ) ∧
    -- 40. Kepler.Text.muY_p19.eq_1 (Kepler.Text.LocalAuto19:108; compiler-generated equation/aux lemma (parent def `muY_p19` at Kepler.Text.LocalAuto19:108; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 : ℝ), muY_p19 y1 y2 y3 = 12e-3 + 7e-2 * (2.52 - y1) + 1e-2 * (2.52 * 2 - y2 - y3)
    ) ∧
    -- 41. Kepler.Text.mu_y_ft_combine_p19 (Kepler.Text.LocalAuto19:388; HOL `mu_y_ft_combine`)
    (∀ (y y2 y3 sd : ℝ),
    muY_p19 y y2 y3 * sd + flatTerm_p19 y
          = muY_p19 (2 * h0) y2 y3 * sd +
            (1 - (2 * h0 - 2) * 0.07 * sd / sol0) * flatTerm_p19 y
    ) ∧
    -- 42. Kepler.Text.mu_y_sym_cases_p19 (Kepler.Text.LocalAuto19:1340; HOL `mu_y_sym_cases`)
    (∀ (y1 y2 y3 : ℝ),
    muY_p19 2 (Real.sqrt (y2 * y2)) (Real.sqrt (y1 * y1))
            = muY_p19 2 (Real.sqrt (y1 * y1)) (Real.sqrt (y2 * y2)) ∧
          muY_p19 2 (Real.sqrt (y3 * y3)) (Real.sqrt (y2 * y2))
            = muY_p19 2 (Real.sqrt (y2 * y2)) (Real.sqrt (y3 * y3)) ∧
          muY_p19 2 (Real.sqrt (y3 * y3)) (Real.sqrt (y1 * y1))
            = muY_p19 2 (Real.sqrt (y1 * y1)) (Real.sqrt (y3 * y3))
    ) ∧
    -- 43. Kepler.Text.mu_y_sym_p19 (Kepler.Text.LocalAuto19:1336; HOL `mu_y_sym`)
    (∀ (y1 y2 y3 : ℝ),
    muY_p19 y1 y2 y3 = muY_p19 y1 y3 y2
    ) ∧
    -- 44. Kepler.Text.mud126xV1_p19.eq_1 (Kepler.Text.LocalAuto19:154; compiler-generated equation/aux lemma (parent def `mud126xV1_p19` at Kepler.Text.LocalAuto19:154; no source statement; sigtest = assembly elaboration))
    (∀ (a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mud126xV1_p19 a b c x1 x2 x3 x4 x5 x6 = muY_p19 a √x1 √x2 * √(delta126x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)
    ) ∧
    -- 45. Kepler.Text.mud135xV1_p19.eq_1 (Kepler.Text.LocalAuto19:160; compiler-generated equation/aux lemma (parent def `mud135xV1_p19` at Kepler.Text.LocalAuto19:160; no source statement; sigtest = assembly elaboration))
    (∀ (a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mud135xV1_p19 a b c x1 x2 x3 x4 x5 x6 = muY_p19 a √x1 √x3 * √(delta135x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)
    ) ∧
    -- 46. Kepler.Text.mud234xV1_p19.eq_1 (Kepler.Text.LocalAuto19:166; compiler-generated equation/aux lemma (parent def `mud234xV1_p19` at Kepler.Text.LocalAuto19:166; no source statement; sigtest = assembly elaboration))
    (∀ (a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mud234xV1_p19 a b c x1 x2 x3 x4 x5 x6 = muY_p19 a √x2 √x3 * √(delta234x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)
    ) ∧
    -- 47. Kepler.Text.mudLs126x_p19.eq_1 (Kepler.Text.LocalAuto19:172; compiler-generated equation/aux lemma (parent def `mudLs126x_p19` at Kepler.Text.LocalAuto19:172; no source statement; sigtest = assembly elaboration))
    (∀ (d1s d2s a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mudLs126x_p19 d1s d2s a b c x1 x2 x3 x4 x5 x6 =
            mu6X_p19 (a * a) x1 x2 0 0 0 *
              (1 / (d1s + d2s) * (delta126x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)
    ) ∧
    -- 48. Kepler.Text.mudLs135x_p19.eq_1 (Kepler.Text.LocalAuto19:179; compiler-generated equation/aux lemma (parent def `mudLs135x_p19` at Kepler.Text.LocalAuto19:179; no source statement; sigtest = assembly elaboration))
    (∀ (d1s d2s a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mudLs135x_p19 d1s d2s a b c x1 x2 x3 x4 x5 x6 =
            mu6X_p19 (a * a) x1 x3 0 0 0 *
              (1 / (d1s + d2s) * (delta135x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)
    ) ∧
    -- 49. Kepler.Text.mudLs234x_p19.eq_1 (Kepler.Text.LocalAuto19:186; compiler-generated equation/aux lemma (parent def `mudLs234x_p19` at Kepler.Text.LocalAuto19:186; no source statement; sigtest = assembly elaboration))
    (∀ (d1s d2s a b c x1 x2 x3 x4 x5 x6 : ℝ),
          mudLs234x_p19 d1s d2s a b c x1 x2 x3 x4 x5 x6 =
            mu6X_p19 (a * a) x2 x3 0 0 0 *
              (1 / (d1s + d2s) * (delta234x_p19 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)
    ) ∧
    -- 50. Kepler.Text.mud_126_135_p19 (Kepler.Text.LocalAuto19:879; HOL `mud_126_135`)
    (∀ (y1 y2 y3 y4 y5 y6 y3' y4' y5' : ℝ),
    mud126xV1_p19 y3' y4' y5' y1 y2 y3 y4 y5 y6
          = mud135xV1_p19 y3' y4' y5' y1 y3 y2 y4 y6 y5
    ) ∧
    -- 51. Kepler.Text.nonfunctional_flat_term2_126_p19 (Kepler.Text.LocalAuto19:1380; HOL `nonfunctional_flat_term2_126`)
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
    flatTerm2_126x_p19 d a b x1 x2 x3 x4 x5 x6
          = flatTerm_p19 (Real.sqrt (edge2FlatDX1_p19 d x1 x2 x6 a b))
    ) ∧
    -- 52. Kepler.Text.nonfunctional_flat_term2_135_p19 (Kepler.Text.LocalAuto19:1390; HOL `nonfunctional_flat_term2_135`)
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
    flatTerm2_135x_p19 d a b x1 x2 x3 x4 x5 x6
          = flatTerm_p19 (Real.sqrt (edge2FlatDX1_p19 d x1 x3 x5 a b))
    ) ∧
    -- 53. Kepler.Text.nonfunctional_flat_term2_234_p19 (Kepler.Text.LocalAuto19:1385; HOL `nonfunctional_flat_term2_234`)
    (∀ (d a b x1 x2 x3 x4 x5 x6 : ℝ),
    flatTerm2_234x_p19 d a b x1 x2 x3 x4 x5 x6
          = flatTerm_p19 (Real.sqrt (edge2FlatDX1_p19 d x2 x3 x4 a b))
    ) ∧
    -- 54. Kepler.Text.nonfunctional_mu6_x_y_p19 (Kepler.Text.LocalAuto19:427; HOL `nonfunctional_mu6_x_y`)
    (∀ (x1 x2 x3 a b c : ℝ),
    mu6X_p19 x1 x2 x3 a b c = muY_p19 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)
    ) ∧
    -- 55. Kepler.Text.nonfunctional_mudLs_126_p19 (Kepler.Text.LocalAuto19:1395; HOL `nonfunctional_mudLs_126`)
    (∀ (y1 y2 x3 x4 x5 y6 : ℝ),
    mudLs126x_p19 4 10 2 2 2 (y1 * y1) (y2 * y2) x3 x4 x5 (y6 * y6)
          = muY_p19 2 (Real.sqrt (y1 * y1)) (Real.sqrt (y2 * y2))
              * (1 / 14 * (deltaY 2 y1 y2 y6 2 2 - 16) + 4)
    ) ∧
    -- 56. Kepler.Text.nonfunctional_mudLs_135_p19 (Kepler.Text.LocalAuto19:1420; HOL `nonfunctional_mudLs_135`)
    (∀ (y1 x2 y3 x4 y5 x6 : ℝ),
    mudLs135x_p19 4 10 2 2 2 (y1 * y1) x2 (y3 * y3) x4 (y5 * y5) x6
          = muY_p19 2 (Real.sqrt (y1 * y1)) (Real.sqrt (y3 * y3))
              * (1 / 14 * (deltaY 2 y1 y3 y5 2 2 - 16) + 4)
    ) ∧
    -- 57. Kepler.Text.nonfunctional_mudLs_234_p19 (Kepler.Text.LocalAuto19:1409; HOL `nonfunctional_mudLs_234`)
    (∀ (x1 y2 y3 y4 x5 x6 : ℝ),
    mudLs234x_p19 4 10 2 2 2 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6
          = muY_p19 2 (Real.sqrt (y2 * y2)) (Real.sqrt (y3 * y3))
              * (1 / 14 * (deltaY 2 y2 y3 y4 2 2 - 16) + 4)
    ) ∧
    -- 58. Kepler.Text.nonfunctional_mud_126_p19 (Kepler.Text.LocalAuto19:1355; HOL `nonfunctional_mud_126`)
    (∀ (a b c y1 y2 y3 y4 y5 y6 : ℝ),
    yOfX (mud126xV1_p19 a b c) y1 y2 y3 y4 y5 y6
          = muY_p19 a (Real.sqrt (y1 * y1)) (Real.sqrt (y2 * y2))
              * Real.sqrt (deltaY a y1 y2 y6 b c)
    ) ∧
    -- 59. Kepler.Text.nonfunctional_mud_135_p19 (Kepler.Text.LocalAuto19:1373; HOL `nonfunctional_mud_135`)
    (∀ (a b c y1 y2 y3 y4 y5 y6 : ℝ),
    yOfX (mud135xV1_p19 a b c) y1 y2 y3 y4 y5 y6
          = muY_p19 a (Real.sqrt (y1 * y1)) (Real.sqrt (y3 * y3))
              * Real.sqrt (deltaY a y1 y3 y5 b c)
    ) ∧
    -- 60. Kepler.Text.nonfunctional_mud_234_p19 (Kepler.Text.LocalAuto19:1362; HOL `nonfunctional_mud_234`)
    (∀ (a b c y1 y2 y3 y4 y5 y6 : ℝ),
    yOfX (mud234xV1_p19 a b c) y1 y2 y3 y4 y5 y6
          = muY_p19 a (Real.sqrt (y2 * y2)) (Real.sqrt (y3 * y3))
              * Real.sqrt (deltaY a y2 y3 y4 b c)
    ) ∧
    -- 61. Kepler.Text.quadratic_root_imp_discr_nn_p19 (Kepler.Text.LocalAuto19:974; HOL `quadratic_root_imp_discr_nn`)
    (∀ (a b c x : ℝ)
          (h : a * x ^ 2 + b * x + c = 0),
    0 ≤ b * b - 4 * a * c
    ) ∧
    -- 62. Kepler.Text.quadratic_root_minus_works_p19 (Kepler.Text.LocalAuto19:958; HOL `quadratic_root_minus_works`)
    (∀ (a b c : ℝ) (ha : a ≠ 0)
          (hd : 0 ≤ b * b - 4 * a * c),
    a * (-(b + Real.sqrt (b * b - 4 * a * c)) / (2 * a)) ^ 2
          + b * (-(b + Real.sqrt (b * b - 4 * a * c)) / (2 * a)) + c = 0
    ) ∧
    -- 63. Kepler.Text.quadratic_root_plus_eq_p19 (Kepler.Text.LocalAuto19:982; HOL `quadratic_root_plus_eq`)
    (∀ (a b c m x : ℝ) (ha : 0 < a) (hm : m ≤ x)
          (h : a * x ^ 2 + b * x + c = 0)
          (hdisj : 0 < 2 * m * a + b ∨ (2 * m * a + b) ^ 2 < b * b - 4 * a * c),
    quadraticRootPlus a b c = x
    ) ∧
    -- 64. Kepler.Text.r755C126_p19.eq_1 (Kepler.Text.LocalAuto19:275; compiler-generated equation/aux lemma (parent def `r755C126_p19` at Kepler.Text.LocalAuto19:275; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C126_p19 0 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y2 y6 2 2 < 0 ∨ deltaY 2.52 y1 y2 y6 2 2 > 0)
    ) ∧
    -- 65. Kepler.Text.r755C126_p19.eq_2 (Kepler.Text.LocalAuto19:275; compiler-generated equation/aux lemma (parent def `r755C126_p19` at Kepler.Text.LocalAuto19:275; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C126_p19 1 y1 y2 y3 y4 y5 y6 = False
    ) ∧
    -- 66. Kepler.Text.r755C126_p19.eq_3 (Kepler.Text.LocalAuto19:275; compiler-generated equation/aux lemma (parent def `r755C126_p19` at Kepler.Text.LocalAuto19:275; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C126_p19 2 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y2 y6 2 2 < 100)
    ) ∧
    -- 67. Kepler.Text.r755C126_p19.eq_4 (Kepler.Text.LocalAuto19:275; compiler-generated equation/aux lemma (parent def `r755C126_p19` at Kepler.Text.LocalAuto19:275; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C126_p19 3 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y2 y6 2 2 < 16 ∨ deltaY 2 y1 y2 y6 2 2 > 100)
    ) ∧
    -- 68. Kepler.Text.r755C126_p19.eq_5 (Kepler.Text.LocalAuto19:275; compiler-generated equation/aux lemma (parent def `r755C126_p19` at Kepler.Text.LocalAuto19:275; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) →
            (i = 1 → False) →
              (i = 2 → False) →
                (i = 3 → False) → r755C126_p19 i y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y2 y6 2 2 < 0 ∨ deltaY 2 y1 y2 y6 2 2 > 16)
    ) ∧
    -- 69. Kepler.Text.r755C126_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1517; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755C126_p19 i y1 y3 y2 y4 y6 y5 = r755C135_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 70. Kepler.Text.r755C135_p19.eq_1 (Kepler.Text.LocalAuto19:284; compiler-generated equation/aux lemma (parent def `r755C135_p19` at Kepler.Text.LocalAuto19:284; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C135_p19 0 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y3 y5 2 2 < 0 ∨ deltaY 2.52 y1 y3 y5 2 2 > 0)
    ) ∧
    -- 71. Kepler.Text.r755C135_p19.eq_2 (Kepler.Text.LocalAuto19:284; compiler-generated equation/aux lemma (parent def `r755C135_p19` at Kepler.Text.LocalAuto19:284; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C135_p19 1 y1 y2 y3 y4 y5 y6 = False
    ) ∧
    -- 72. Kepler.Text.r755C135_p19.eq_3 (Kepler.Text.LocalAuto19:284; compiler-generated equation/aux lemma (parent def `r755C135_p19` at Kepler.Text.LocalAuto19:284; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C135_p19 2 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y3 y5 2 2 < 100)
    ) ∧
    -- 73. Kepler.Text.r755C135_p19.eq_4 (Kepler.Text.LocalAuto19:284; compiler-generated equation/aux lemma (parent def `r755C135_p19` at Kepler.Text.LocalAuto19:284; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C135_p19 3 y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y3 y5 2 2 < 16 ∨ deltaY 2 y1 y3 y5 2 2 > 100)
    ) ∧
    -- 74. Kepler.Text.r755C135_p19.eq_5 (Kepler.Text.LocalAuto19:284; compiler-generated equation/aux lemma (parent def `r755C135_p19` at Kepler.Text.LocalAuto19:284; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) →
            (i = 1 → False) →
              (i = 2 → False) →
                (i = 3 → False) → r755C135_p19 i y1 y2 y3 y4 y5 y6 = (deltaY 2 y1 y3 y5 2 2 < 0 ∨ deltaY 2 y1 y3 y5 2 2 > 16)
    ) ∧
    -- 75. Kepler.Text.r755C135_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1521; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755C135_p19 i y1 y3 y2 y4 y6 y5 = r755C126_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 76. Kepler.Text.r755C234_p19.eq_1 (Kepler.Text.LocalAuto19:266; compiler-generated equation/aux lemma (parent def `r755C234_p19` at Kepler.Text.LocalAuto19:266; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C234_p19 0 y1 y2 y3 y4 y5 y6 = (deltaY 2 y2 y3 y4 2 2 < 0 ∨ deltaY 2.52 y2 y3 y4 2 2 > 0)
    ) ∧
    -- 77. Kepler.Text.r755C234_p19.eq_2 (Kepler.Text.LocalAuto19:266; compiler-generated equation/aux lemma (parent def `r755C234_p19` at Kepler.Text.LocalAuto19:266; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C234_p19 1 y1 y2 y3 y4 y5 y6 = False
    ) ∧
    -- 78. Kepler.Text.r755C234_p19.eq_3 (Kepler.Text.LocalAuto19:266; compiler-generated equation/aux lemma (parent def `r755C234_p19` at Kepler.Text.LocalAuto19:266; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755C234_p19 2 y1 y2 y3 y4 y5 y6 = (deltaY 2 y2 y3 y4 2 2 < 100)
    ) ∧
    -- 79. Kepler.Text.r755C234_p19.eq_4 (Kepler.Text.LocalAuto19:266; compiler-generated equation/aux lemma (parent def `r755C234_p19` at Kepler.Text.LocalAuto19:266; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755C234_p19 3 y1 y2 y3 y4 y5 y6 = (deltaY 2 y2 y3 y4 2 2 < 16 ∨ deltaY 2 y2 y3 y4 2 2 > 100)
    ) ∧
    -- 80. Kepler.Text.r755C234_p19.eq_5 (Kepler.Text.LocalAuto19:266; compiler-generated equation/aux lemma (parent def `r755C234_p19` at Kepler.Text.LocalAuto19:266; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) →
            (i = 1 → False) →
              (i = 2 → False) →
                (i = 3 → False) → r755C234_p19 i y1 y2 y3 y4 y5 y6 = (deltaY 2 y2 y3 y4 2 2 < 0 ∨ deltaY 2 y2 y3 y4 2 2 > 16)
    ) ∧
    -- 81. Kepler.Text.r755C234_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1510; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755C234_p19 i y1 y3 y2 y4 y6 y5 = r755C234_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 82. Kepler.Text.r755D126_p19.eq_1 (Kepler.Text.LocalAuto19:247; compiler-generated equation/aux lemma (parent def `r755D126_p19` at Kepler.Text.LocalAuto19:247; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D126_p19 0 y1 y2 y3 y4 y5 y6 = yOfX (flatTerm2_126x_p19 0 4 4) y1 y2 y3 y4 y5 y6
    ) ∧
    -- 83. Kepler.Text.r755D126_p19.eq_2 (Kepler.Text.LocalAuto19:247; compiler-generated equation/aux lemma (parent def `r755D126_p19` at Kepler.Text.LocalAuto19:247; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755D126_p19 1 y1 y2 y3 y4 y5 y6 = 0
    ) ∧
    -- 84. Kepler.Text.r755D126_p19.eq_3 (Kepler.Text.LocalAuto19:247; compiler-generated equation/aux lemma (parent def `r755D126_p19` at Kepler.Text.LocalAuto19:247; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D126_p19 2 y1 y2 y3 y4 y5 y6 = yOfX (mud126xV1_p19 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 85. Kepler.Text.r755D126_p19.eq_4 (Kepler.Text.LocalAuto19:247; compiler-generated equation/aux lemma (parent def `r755D126_p19` at Kepler.Text.LocalAuto19:247; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D126_p19 3 y1 y2 y3 y4 y5 y6 = yOfX (mudLs126x_p19 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 86. Kepler.Text.r755D126_p19.eq_5 (Kepler.Text.LocalAuto19:247; compiler-generated equation/aux lemma (parent def `r755D126_p19` at Kepler.Text.LocalAuto19:247; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) → (i = 1 → False) → (i = 2 → False) → (i = 3 → False) → r755D126_p19 i y1 y2 y3 y4 y5 y6 = 0 - sol0
    ) ∧
    -- 87. Kepler.Text.r755D126_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1492; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755D126_p19 i y1 y3 y2 y4 y6 y5 = r755D135_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 88. Kepler.Text.r755D135_p19.eq_1 (Kepler.Text.LocalAuto19:256; compiler-generated equation/aux lemma (parent def `r755D135_p19` at Kepler.Text.LocalAuto19:256; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D135_p19 0 y1 y2 y3 y4 y5 y6 = yOfX (flatTerm2_135x_p19 0 4 4) y1 y2 y3 y4 y5 y6
    ) ∧
    -- 89. Kepler.Text.r755D135_p19.eq_2 (Kepler.Text.LocalAuto19:256; compiler-generated equation/aux lemma (parent def `r755D135_p19` at Kepler.Text.LocalAuto19:256; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755D135_p19 1 y1 y2 y3 y4 y5 y6 = 0
    ) ∧
    -- 90. Kepler.Text.r755D135_p19.eq_3 (Kepler.Text.LocalAuto19:256; compiler-generated equation/aux lemma (parent def `r755D135_p19` at Kepler.Text.LocalAuto19:256; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D135_p19 2 y1 y2 y3 y4 y5 y6 = yOfX (mud135xV1_p19 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 91. Kepler.Text.r755D135_p19.eq_4 (Kepler.Text.LocalAuto19:256; compiler-generated equation/aux lemma (parent def `r755D135_p19` at Kepler.Text.LocalAuto19:256; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D135_p19 3 y1 y2 y3 y4 y5 y6 = yOfX (mudLs135x_p19 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 92. Kepler.Text.r755D135_p19.eq_5 (Kepler.Text.LocalAuto19:256; compiler-generated equation/aux lemma (parent def `r755D135_p19` at Kepler.Text.LocalAuto19:256; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) → (i = 1 → False) → (i = 2 → False) → (i = 3 → False) → r755D135_p19 i y1 y2 y3 y4 y5 y6 = 0 - sol0
    ) ∧
    -- 93. Kepler.Text.r755D135_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1501; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755D135_p19 i y1 y3 y2 y4 y6 y5 = r755D126_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 94. Kepler.Text.r755D234_p19.eq_1 (Kepler.Text.LocalAuto19:238; compiler-generated equation/aux lemma (parent def `r755D234_p19` at Kepler.Text.LocalAuto19:238; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D234_p19 0 y1 y2 y3 y4 y5 y6 = yOfX (flatTerm2_234x_p19 0 4 4) y1 y2 y3 y4 y5 y6
    ) ∧
    -- 95. Kepler.Text.r755D234_p19.eq_2 (Kepler.Text.LocalAuto19:238; compiler-generated equation/aux lemma (parent def `r755D234_p19` at Kepler.Text.LocalAuto19:238; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ), r755D234_p19 1 y1 y2 y3 y4 y5 y6 = 0
    ) ∧
    -- 96. Kepler.Text.r755D234_p19.eq_3 (Kepler.Text.LocalAuto19:238; compiler-generated equation/aux lemma (parent def `r755D234_p19` at Kepler.Text.LocalAuto19:238; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D234_p19 2 y1 y2 y3 y4 y5 y6 = yOfX (mud234xV1_p19 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 97. Kepler.Text.r755D234_p19.eq_4 (Kepler.Text.LocalAuto19:238; compiler-generated equation/aux lemma (parent def `r755D234_p19` at Kepler.Text.LocalAuto19:238; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          r755D234_p19 3 y1 y2 y3 y4 y5 y6 = yOfX (mudLs234x_p19 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
    ) ∧
    -- 98. Kepler.Text.r755D234_p19.eq_5 (Kepler.Text.LocalAuto19:238; compiler-generated equation/aux lemma (parent def `r755D234_p19` at Kepler.Text.LocalAuto19:238; no source statement; sigtest = assembly elaboration))
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
          (i = 0 → False) → (i = 1 → False) → (i = 2 → False) → (i = 3 → False) → r755D234_p19 i y1 y2 y3 y4 y5 y6 = 0 - sol0
    ) ∧
    -- 99. Kepler.Text.r755D234_shuffle_ikj_p19 (Kepler.Text.LocalAuto19:1483; no HOL anchor line in file docstring)
    (∀ (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ),
    r755D234_p19 i y1 y3 y2 y4 y6 y5 = r755D234_p19 i y1 y2 y3 y4 y5 y6
    ) ∧
    -- 100. Kepler.Text.sol0Pos_p19 (Kepler.Text.LocalAuto19:318; HOL `Flyspeck_constants.bounds`)
    (0 < sol0
    ) ∧
    -- 101. Kepler.Text.sqrt20_p19 (Kepler.Text.LocalAuto19:1169; HOL `sqrt20`)
    (4.47 ≤ Real.sqrt 20
    ) ∧
    -- 102. Kepler.Text.sqrt_secant_approx_p19 (Kepler.Text.LocalAuto19:343; HOL `sqrt_secant_approx`)
    (∀ {x1 x2 x : ℝ} (ha : 0 ≤ x1) (hb : x1 ≤ x) (hc : x ≤ x2),
    (1 / (Real.sqrt x1 + Real.sqrt x2)) * (x - x1) + Real.sqrt x1 ≤ Real.sqrt x
    ) ∧
    -- 103. Kepler.Text.taudP19.eq_1 (Kepler.Text.LocalAuto19:122; compiler-generated equation/aux lemma (parent def `taudP19` at Kepler.Text.LocalAuto19:122; no source statement; sigtest = assembly elaboration))
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ),
          taudP19 y1 y2 y3 y4 y5 y6 = flatTerm_p19 y1 + √(deltaY y1 y2 y3 y4 y5 y6) * muY_p19 y1 y2 y3
    ) ∧
    -- 104. Kepler.Text.taud_053_p19 (Kepler.Text.LocalAuto19:937; HOL `taud_053`)
    (∀ (y2 y3 y4 y5 y6 : ℝ)
          (hy2 : y2 ≤ 2 * h0) (hy3 : y3 ≤ 2 * h0)
          (hd : 20 ≤ deltaY (2 * h0) y2 y3 y4 y5 y6),
    0.053 ≤ taudP19 (2 * h0) y2 y3 y4 y5 y6
    ) ∧
    -- 105. Kepler.Text.taud_2h0_p19 (Kepler.Text.LocalAuto19:922; HOL `taud_2h0`)
    (∀ (y2 y3 y4 y5 y6 : ℝ)
          (hd : 0 ≤ deltaY (2 * h0) y2 y3 y4 y5 y6)
          (hy2 : y2 ≤ 2 * h0) (hy3 : y3 ≤ 2 * h0),
    0 ≤ taudP19 (2 * h0) y2 y3 y4 y5 y6
    ) ∧
    -- 106. Kepler.Text.taud_continuous_p19 (Kepler.Text.LocalAuto19:756; HOL `taud_continuous`)
    (∀ (y2 y3 y4 y5 y6 : ℝ),
    ContinuousOn (fun q => taudP19 q y2 y3 y4 y5 y6)
          {q | 0 ≤ deltaY q y2 y3 y4 y5 y6}
    ) ∧
    -- 107. Kepler.Text.taud_ge_flat_term_p19 (Kepler.Text.LocalAuto19:1157; HOL `taud_ge_flat_term`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ)
          (h1 : y1 ≤ 2 * h0) (h2 : y2 ≤ 2 * h0) (h3 : y3 ≤ 2 * h0)
          (hd : 0 ≤ deltaY y1 y2 y3 y4 y5 y6),
    flatTerm_p19 y1 ≤ taudP19 y1 y2 y3 y4 y5 y6
    ) ∧
    -- 108. Kepler.Text.taud_minimizer_p19 (Kepler.Text.LocalAuto19:797; HOL `taud_minimizer`)
    (∀ (a b d y2 y3 y4 y5 y6 : ℝ)
          (hd : 0 ≤ d)
          (hne : (Set.Icc a b ∩ {q : ℝ | d ≤ deltaY q y2 y3 y4 y5 y6}) ≠ ∅),
    ∃ z1 ∈ Set.Icc a b ∩ {q : ℝ | d ≤ deltaY q y2 y3 y4 y5 y6},
          ∀ y1 ∈ Set.Icc a b ∩ {q : ℝ | d ≤ deltaY q y2 y3 y4 y5 y6},
            taudP19 z1 y2 y3 y4 y5 y6 ≤ taudP19 y1 y2 y3 y4 y5 y6
    ) ∧
    -- 109. Kepler.Text.taud_mud_126_x_p19 (Kepler.Text.LocalAuto19:848; HOL `taud_mud_126_x`)
    (∀ (y3 y4 y5 y1 y2 y3' y4' y5' y6 : ℝ) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2),
    yOfX (mud126xV1_p19 y3 y4 y5) y1 y2 y3' y4' y5' y6
          = taudP19 y3 y1 y2 y6 y4 y5 - flatTerm_p19 y3
    ) ∧
    -- 110. Kepler.Text.taud_mud_135_x_p19 (Kepler.Text.LocalAuto19:863; HOL `taud_mud_135_x`)
    (∀ (y2 y4 y6 y1 y2' y3 y4' y5 y6' : ℝ) (h1 : 0 ≤ y1) (h3 : 0 ≤ y3),
    yOfX (mud135xV1_p19 y2 y4 y6) y1 y2' y3 y4' y5 y6'
          = taudP19 y2 y1 y3 y5 y4 y6 - flatTerm_p19 y2
    ) :=
⟨_root_.Kepler.Text.OPEN_REAL_INTERVAL_SING_p19, _root_.Kepler.Text.REAL_WLOG_AAB_SIMPLEX_p19,
      _root_.Kepler.Text.REAL_WLOG_ABB_SIMPLEX_p19, _root_.Kepler.Text.REAL_WLOG_S3_SIMPLEX_p19,
      _root_.Kepler.Text.abcOfQuadratic_p19_quad,
      _root_.Kepler.Text.continuous_preimage_closed_p19,
      _root_.Kepler.Text.continuous_preimage_open_p19, _root_.Kepler.Text.delta126x_p19.eq_1,
      _root_.Kepler.Text.delta135x_p19.eq_1, _root_.Kepler.Text.delta234x_p19.eq_1,
      _root_.Kepler.Text.deltaX_perm_p19, _root_.Kepler.Text.deltaX_swap_p19,
      _root_.Kepler.Text.deltaX_vert12_p19, _root_.Kepler.Text.deltaY_hasDerivAt_p19,
      _root_.Kepler.Text.delta_diff_p19, _root_.Kepler.Text.delta_y_continuous_p19,
      _root_.Kepler.Text.delta_y_sym_cases2_p19, _root_.Kepler.Text.deriv_form_taud_p19,
      _root_.Kepler.Text.derived_form_F_p19, _root_.Kepler.Text.derived_form_delta_y_p19,
      _root_.Kepler.Text.derived_form_taud_ALT_p19, _root_.Kepler.Text.derived_form_taud_D3_p19,
      _root_.Kepler.Text.edge2_flatD_sym_p19, _root_.Kepler.Text.edge2_flatD_x1_delta_lemma2_p19,
      _root_.Kepler.Text.edge2_flatD_x1_sym_cases_p19, _root_.Kepler.Text.eulerA_x_sym_cases_p19,
      _root_.Kepler.Text.flatTerm2_126x_p19.eq_1, _root_.Kepler.Text.flatTerm2_135x_p19.eq_1,
      _root_.Kepler.Text.flatTerm2_234x_p19.eq_1, _root_.Kepler.Text.flatTerm_p19.eq_1,
      _root_.Kepler.Text.flat_term_2_p19, _root_.Kepler.Text.flat_term_2h0_p19,
      _root_.Kepler.Text.flat_term_neg_p19, _root_.Kepler.Text.flat_term_sol0_p19,
      _root_.Kepler.Text.h0_num_p19, _root_.Kepler.Text.ineq_sym_s2_aab_p19,
      _root_.Kepler.Text.ineq_sym_s2_abb_p19, _root_.Kepler.Text.ineq_sym_s3_p19,
      _root_.Kepler.Text.mu6X_p19.eq_1, _root_.Kepler.Text.muY_p19.eq_1,
      _root_.Kepler.Text.mu_y_ft_combine_p19, _root_.Kepler.Text.mu_y_sym_cases_p19,
      _root_.Kepler.Text.mu_y_sym_p19, _root_.Kepler.Text.mud126xV1_p19.eq_1,
      _root_.Kepler.Text.mud135xV1_p19.eq_1, _root_.Kepler.Text.mud234xV1_p19.eq_1,
      _root_.Kepler.Text.mudLs126x_p19.eq_1, _root_.Kepler.Text.mudLs135x_p19.eq_1,
      _root_.Kepler.Text.mudLs234x_p19.eq_1, _root_.Kepler.Text.mud_126_135_p19,
      _root_.Kepler.Text.nonfunctional_flat_term2_126_p19,
      _root_.Kepler.Text.nonfunctional_flat_term2_135_p19,
      _root_.Kepler.Text.nonfunctional_flat_term2_234_p19,
      _root_.Kepler.Text.nonfunctional_mu6_x_y_p19,
      _root_.Kepler.Text.nonfunctional_mudLs_126_p19,
      _root_.Kepler.Text.nonfunctional_mudLs_135_p19,
      _root_.Kepler.Text.nonfunctional_mudLs_234_p19,
      _root_.Kepler.Text.nonfunctional_mud_126_p19, _root_.Kepler.Text.nonfunctional_mud_135_p19,
      _root_.Kepler.Text.nonfunctional_mud_234_p19,
      _root_.Kepler.Text.quadratic_root_imp_discr_nn_p19,
      _root_.Kepler.Text.quadratic_root_minus_works_p19,
      _root_.Kepler.Text.quadratic_root_plus_eq_p19, _root_.Kepler.Text.r755C126_p19.eq_1,
      _root_.Kepler.Text.r755C126_p19.eq_2, _root_.Kepler.Text.r755C126_p19.eq_3,
      _root_.Kepler.Text.r755C126_p19.eq_4, _root_.Kepler.Text.r755C126_p19.eq_5,
      _root_.Kepler.Text.r755C126_shuffle_ikj_p19, _root_.Kepler.Text.r755C135_p19.eq_1,
      _root_.Kepler.Text.r755C135_p19.eq_2, _root_.Kepler.Text.r755C135_p19.eq_3,
      _root_.Kepler.Text.r755C135_p19.eq_4, _root_.Kepler.Text.r755C135_p19.eq_5,
      _root_.Kepler.Text.r755C135_shuffle_ikj_p19, _root_.Kepler.Text.r755C234_p19.eq_1,
      _root_.Kepler.Text.r755C234_p19.eq_2, _root_.Kepler.Text.r755C234_p19.eq_3,
      _root_.Kepler.Text.r755C234_p19.eq_4, _root_.Kepler.Text.r755C234_p19.eq_5,
      _root_.Kepler.Text.r755C234_shuffle_ikj_p19, _root_.Kepler.Text.r755D126_p19.eq_1,
      _root_.Kepler.Text.r755D126_p19.eq_2, _root_.Kepler.Text.r755D126_p19.eq_3,
      _root_.Kepler.Text.r755D126_p19.eq_4, _root_.Kepler.Text.r755D126_p19.eq_5,
      _root_.Kepler.Text.r755D126_shuffle_ikj_p19, _root_.Kepler.Text.r755D135_p19.eq_1,
      _root_.Kepler.Text.r755D135_p19.eq_2, _root_.Kepler.Text.r755D135_p19.eq_3,
      _root_.Kepler.Text.r755D135_p19.eq_4, _root_.Kepler.Text.r755D135_p19.eq_5,
      _root_.Kepler.Text.r755D135_shuffle_ikj_p19, _root_.Kepler.Text.r755D234_p19.eq_1,
      _root_.Kepler.Text.r755D234_p19.eq_2, _root_.Kepler.Text.r755D234_p19.eq_3,
      _root_.Kepler.Text.r755D234_p19.eq_4, _root_.Kepler.Text.r755D234_p19.eq_5,
      _root_.Kepler.Text.r755D234_shuffle_ikj_p19, _root_.Kepler.Text.sol0Pos_p19,
      _root_.Kepler.Text.sqrt20_p19, _root_.Kepler.Text.sqrt_secant_approx_p19,
      _root_.Kepler.Text.taudP19.eq_1, _root_.Kepler.Text.taud_053_p19,
      _root_.Kepler.Text.taud_2h0_p19, @_root_.Kepler.Text.taud_continuous_p19,
      _root_.Kepler.Text.taud_ge_flat_term_p19, _root_.Kepler.Text.taud_minimizer_p19,
      _root_.Kepler.Text.taud_mud_126_x_p19, _root_.Kepler.Text.taud_mud_135_x_p19⟩

-- Self-check.  Ground truth = `#print axioms`, not prose: expect exactly the standard three
-- [propext, Classical.choice, Quot.sound] and NO sorryAx (the scout group closure is sorried-0).
#print axioms la19_wire_capstone_w1

/-! ### LA5 materialization capstone (lane lv1314-w1, 2026-11-04, after the leftover-mat-scout-2 workorder LV13):
the 78 public top-level LocalAuto5 clean theorem exits (scout seeds_clean.txt LA5 group -- all 78 clean, GO pure, the file carries zero code sorries;
0 sorried family exits excluded), of which 78 are statable from LocalConcl and are re-exposed as ONE conjunction below; 0 exits are dropped per the no-forcing rule (each drop named in the theorem docstring).
Self-contained section: pure insertion, zero new imports (LA5 already visible transitively: LocalConcl:494 imports LocalAuto23, LocalAuto23:111 imports LocalAuto9, LocalAuto9:105 imports LocalAuto5), zero proof obligations
(body = the exit assembly itself), own `#print axioms` probe (the lv1112 la19 section above and the shared la34 footer below are untouched -- hunk-level disjoint).
The scoped heartbeat raise mirrors the lv1112 la19 section in this file: a conjunction statement of this size exceeds the default budget during statement elaboration
(lv910 measured the 71-conjunct PA4 case against the 200000 default; pa21 capstone uses 50000000).
-/

open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- LA5 materialization capstone (scout lane leftover-mat-scout-2
workorder LV13, implementation lane lv1314-w1, 2026-11-04).  The
78 public top-level Kepler.Text.LocalAuto5 theorem exits unreachable from every
e2e root (scout probe1/probe2: GROUP_VS_CONE fresh sorried-0, standard-three
axiom face on the axprobe sample); 78 of them are statable from
LocalConcl and are re-exposed as ONE conjunction.
Implemented here: 78 of the 78.
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its Kepler.Text.LocalAuto5 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the first depth-0 `:=` by the generator gen_items.py,
bracket-balance guarded); compiler-generated equation/aux lemmas have no
source statement anywhere, so their conjunct is the `#check @name` printer
dump verbatim and each passes a per-item sigtest (the `⟨...⟩` assembly below
must unify it definitionally with the constant's type; printer dumps with
proof-term elision `...` are dropped per the lv12-w1 t_eqlemma_microtest
evidence, each drop named above).  Semantic identity of every conjunct is
re-verified by that assembly (each element must have exactly its conjunct's
type); the per-conjunct comments carry each exit's Kepler.Text.LocalAuto5 declaration
line and file-local docstring HOL anchor.  Conjunct order: the scout
seed-list order (probe1 SEED list).  Body = the assembly of the exit
constants -- zero new proof obligations, zero new imports.  The scoped
`open ... in` prefix before the heartbeat raise (if any) reproduces the
source file's own open context for the verbatim conjunct texts --
mechanically computed as the source-file open tokens missing from the
host's; scoped to this one theorem, zero effect elsewhere in the host.
Elements @-prefixed by strict-implicit rule (c) (conclusion-head strict-implicit
binder trap, implicit-lambda feature; see gen_items.py AT_FORCE): Kepler.Text.Affsign_convex.  -/
theorem la5_wire_capstone_w1 :
    -- 1. Kepler.Geom.affLe.eq_1 (Kepler.Text.LocalAuto5:0; compiler-generated equation/aux lemma (parent def `affLe` at Geom.Aff:48; no source statement; sigtest = assembly elaboration))
    (∀ (s t : Set V3), affLe s t = {v | Affsign (fun x => x ≤ 0) s t v}
    ) ∧
    -- 2. Kepler.Text.AFF_GE_EQ (Kepler.Text.LocalAuto5:4991; HOL `AFF_GE_EQ`)
    (∀ {x a b : V3} {t : ℝ} (ht : 0 < t) (heq : a - x = t • (b - x)),
    affGe ({x} : Set V3) ({a} : Set V3) = affGe ({x} : Set V3) ({b} : Set V3)
    ) ∧
    -- 3. Kepler.Text.AFF_GE_MONO_TRANS (Kepler.Text.LocalAuto5:6984; HOL `AFF_GE_MONO_TRANS`)
    (∀ {S X Y : Set V3} (hsub : S ⊆ X),
    affGe (X \ S) (Y ∪ S) ⊆ affGe X Y
    ) ∧
    -- 4. Kepler.Text.AFF_GT_AFF_LT_INTERPRET (Kepler.Text.LocalAuto5:5340; HOL `AFF_GT_AFF_LT_INTERPRET`)
    (∀ {x u v w : V3} (hdis1 : Disjoint ({x} : Set V3) ({v, w} : Set V3))
          (hdis2 : Disjoint ({x} : Set V3) ({u} : Set V3)),
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧
          aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
          ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩
            affLt ({x} : Set V3) ({u} : Set V3)
    ) ∧
    -- 5. Kepler.Text.AFF_GT_AFF_LT_INTERPRET2 (Kepler.Text.LocalAuto5:5368; HOL `AFF_GT_AFF_LT_INTERPRET2`)
    (∀ {x u v w : V3}
          (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3)),
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧
          aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
          ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩
            affLt ({x} : Set V3) ({u} : Set V3)
    ) ∧
    -- 6. Kepler.Text.AFF_GT_LT_INTER_SYM (Kepler.Text.LocalAuto5:5393; HOL `AFF_GT_LT_INTER_SYM`)
    (∀ {x u v w : V3}
          (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3))
          (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
            affLt ({x} : Set V3) ({u} : Set V3) = ∅)),
    ¬ (affGt ({x} : Set V3) ({u, v} : Set V3) ∩
          affLt ({x} : Set V3) ({w} : Set V3) = ∅)
    ) ∧
    -- 7. Kepler.Text.AFF_GT_LT_INTER_SYM._abel_1_1 (Kepler.Text.LocalAuto5:5393; compiler-generated equation/aux lemma (parent def `AFF_GT_LT_INTER_SYM` at Kepler.Text.LocalAuto5:5393; no source statement; sigtest = assembly elaboration))
    (∀ {x w : V3}, x - (w - x) - x = -(w - x)
    ) ∧
    -- 8. Kepler.Text.AFF_GT_MONO (Kepler.Text.LocalAuto5:7748; HOL `AFF_GT_MONO`)
    (∀ {X Y S : Set V3} (hS : S ⊆ Y),
    affGt X Y ⊆ affGt (X ∪ S) (Y \ S)
    ) ∧
    -- 9. Kepler.Text.AFF_GT_MONO_TRANS (Kepler.Text.LocalAuto5:7006; no HOL anchor line in file docstring)
    (∀ {S X Y : Set V3} (hsub : S ⊆ X),
    affGt (X \ S) (Y ∪ S) ⊆ affGt X Y
    ) ∧
    -- 10. Kepler.Text.AFF_GT_SUB_AFF_UNION (Kepler.Text.LocalAuto5:7766; HOL `AFF_GT_SUB_AFF_UNION`)
    (∀ (X Y : Set V3),
    affGt X Y ⊆ (affineSpan ℝ (X ∪ Y) : Set V3)
    ) ∧
    -- 11. Kepler.Text.AFF_XX_CASES (Kepler.Text.LocalAuto5:5029; HOL `AFF_XX_CASES`)
    (∀ (x : V3),
    affLt ({x} : Set V3) ({x} : Set V3) = (∅ : Set V3) ∧
          affLe ({x} : Set V3) ({x} : Set V3) = ∅ ∧
          affGt ({x} : Set V3) ({x} : Set V3) = ({x} : Set V3)
    ) ∧
    -- 12. Kepler.Text.AZIM_PI_CONVEX_WEDGE (Kepler.Text.LocalAuto5:6140; HOL `AZIM_PI_CONVEX_WEDGE`)
    (∀ {u v w ww : V3} (h : azim u v w ww = Real.pi),
    Convex ℝ (wedgeGe_p2 u v w ww)
    ) ∧
    -- 13. Kepler.Text.AZIM_PI_WEDGE_GE_CROSS_DOT (Kepler.Text.LocalAuto5:6058; HOL `AZIM_PI_WEDGE_GE_CROSS_DOT`)
    (∀ {u v w ww : V3} (h : azim u v w ww = Real.pi),
    wedgeGe_p2 u v w ww = {x : V3 |
          0 ≤ ((WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
            ((w - u : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (x - u))}
    ) ∧
    -- 14. Kepler.Text.AZIM_PI_WEDGE_GE_SIN (Kepler.Text.LocalAuto5:6026; HOL `AZIM_PI_WEDGE_GE_SIN`)
    (∀ {u v w ww : V3} (h : azim u v w ww = Real.pi),
    wedgeGe_p2 u v w ww = {x : V3 | 0 ≤ Real.sin (azim u v w x)}
    ) ∧
    -- 15. Kepler.Text.AZIM_SPEC_DEGENERATE (Kepler.Text.LocalAuto5:6216; HOL `AZIM_SPEC_DEGENERATE`)
    (∀ (v0 v1 w1 : V3),
    azim v0 v1 w1 v0 = 0 ∧ azim v0 v1 w1 v1 = 0
    ) ∧
    -- 16. Kepler.Text.Affsign_convex (Kepler.Text.LocalAuto5:101; HOL `aff_ge`)
    (∀ {s t : Set V3},
    Convex ℝ {v : V3 | Affsign (fun x : ℝ => 0 ≤ x) s t v}
    ) ∧
    -- 17. Kepler.Text.CARD_IMAGE_INJ2 (Kepler.Text.LocalAuto5:3010; HOL `CARD_IMAGE_INJ2`)
    (∀ {α β : Type*} {f : α → β} {A : Set α} {B : Set β}
          (h : Set.InjOn f A) (hfin : A.Finite),
    (Set.image f A).ncard = A.ncard
    ) ∧
    -- 18. Kepler.Text.CARD_RECUSIVE_EQ (Kepler.Text.LocalAuto5:5610; HOL `CARD_RECUSIVE_EQ`)
    (∀ {α : Type*} (f : α → α) (x : α) {k : ℕ} (hk : 0 < k),
    ({f^[n] x | n < k} : Set α).ncard = k ↔
          ({f^[n] x | n < k - 1} : Set α).ncard = k - 1 ∧
            ∀ i : ℕ, i < k - 1 → f^[i] x ≠ f^[k - 1] x
    ) ∧
    -- 19. Kepler.Text.COLLINEAR_ONCE_VEC_0 (Kepler.Text.LocalAuto5:1596; HOL `COLLINEAR_ONCE_VEC_0`)
    (∀ {x : V3} (hx : x ≠ 0) (y : V3),
    Collinear ℝ ({0, x, y} : Set V3) ↔ ∃ t : ℝ, y = t • x
    ) ∧
    -- 20. Kepler.Text.COLL_IFF_COLL_CROSS (Kepler.Text.LocalAuto5:7296; HOL `COLL_IFF_COLL_CROSS`)
    (∀ {v w : V3},
    Collinear ℝ ({0, v, w} : Set V3) ↔
          Collinear ℝ ({0, v, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
            ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3)
    ) ∧
    -- 21. Kepler.Text.CONDS_FOR_INTER_AFF_CONV0 (Kepler.Text.LocalAuto5:4870; HOL `CONDS_FOR_INTER_AFF_CONV0`)
    (∀ {x v w u t : V3} {t1 t2 t3 t1' t2' ss : ℝ}
          (ht2 : 0 < t2) (ht3 : 0 < t3) (h1 : t1 + t2 + t3 = ss)
          (h2 : t = t1 • x + t2 • v + t3 • w) (h3 : t1' + t2' = ss)
          (h4 : t = t1' • x + t2' • u),
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3)
    ) ∧
    -- 22. Kepler.Text.CONDS_IN_CONV2 (Kepler.Text.LocalAuto5:6225; HOL `CONDS_IN_CONV2`)
    (∀ {v w : V3} {t2 t3 : ℝ} (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3)
          (hne : ¬(t2 = 0 ∧ t3 = 0)),
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3)
    ) ∧
    -- 23. Kepler.Text.CONV0_SUBSET_AFF_GT (Kepler.Text.LocalAuto5:7729; HOL `CONV0_SUBSET_AFF_GT`)
    (∀ {S SS : Set V3} (hS : S.Finite),
    conv0_p2 SS ⊆ (affGt S SS : Set V3)
    ) ∧
    -- 24. Kepler.Text.CONVEX_WEDGE_LE_PI (Kepler.Text.LocalAuto5:6182; HOL `CONVEX_WEDGE_LE_PI`)
    (∀ {v0 v1 w1 w2 : V3} (h : azim v0 v1 w1 w2 ≤ Real.pi)
          (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
          (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)),
    Convex ℝ (wedgeGe_p2 v0 v1 w1 w2)
    ) ∧
    -- 25. Kepler.Text.CONV_SUBSET_AFF_GE (Kepler.Text.LocalAuto5:7713; HOL `CONV_SUBSET_AFF_GE`)
    (∀ {S SS : Set V3} (hS : S.Finite) (hSS : SS.Finite),
    convexHull ℝ SS ⊆ (affGe S SS : Set V3)
    ) ∧
    -- 26. Kepler.Text.DET_CROSS (Kepler.Text.LocalAuto5:511; HOL `DET_CROSS`)
    (∀ (x y z : V3),
    Matrix.det (Matrix.of fun i j => (![x, y, z] : Fin 3 → V3) i j) =
          (crossProduct ((x : V3) : Fin 3 → ℝ) ((y : V3) : Fin 3 → ℝ))
            ⬝ᵥ ((z : V3) : Fin 3 → ℝ)
    ) ∧
    -- 27. Kepler.Text.DISJOINT_IMP_Z_IN_AFF_GT (Kepler.Text.LocalAuto5:7232; HOL `DISJOINT_IMP_Z_IN_AFF_GT`)
    (∀ {x y z : V3}
          (h : Disjoint ({x, y} : Set V3) ({z} : Set V3)),
    z ∈ affGt ({x, y} : Set V3) ({z} : Set V3)
    ) ∧
    -- 28. Kepler.Text.EMPTY_NOT_EXISTS_IN (Kepler.Text.LocalAuto5:6745; HOL `EMPTY_NOT_EXISTS_IN`)
    (∀ {α : Type*} (a : Set α),
    a = ∅ ↔ ¬ ∃ x, x ∈ a
    ) ∧
    -- 29. Kepler.Text.EXISTS_IN (Kepler.Text.LocalAuto5:5386; HOL `EXISTS_IN`)
    (∀ {α : Type*} (a : Set α),
    a ≠ ∅ ↔ ∃ x, x ∈ a
    ) ∧
    -- 30. Kepler.Text.FAN_IN_E_DIFF (Kepler.Text.LocalAuto5:1015; HOL `FAN_IN_E_DIFF`)
    (∀ {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E),
    ∀ x y : V3, ({x, y} : Set V3) ∈ E →
          (x, y) ≠ (y, x)
    ) ∧
    -- 31. Kepler.Text.FAN_SINGLETON_V_DARTS (Kepler.Text.LocalAuto5:234; HOL `FAN_SINGLETON_V_DARTS`)
    (∀ {v : V3} (hfan : FAN 0 V E) (hV : V = {v}),
    dartsOfHyp_p2 E V = ({(v, v)} : Set (V3 × V3))
    ) ∧
    -- 32. Kepler.Text.FINITE_CARD1_IMP_SINGLETON (Kepler.Text.LocalAuto5:9093; HOL `FINITE_CARD1_IMP_SINGLETON`)
    (∀ {α : Type*} {S : Set α} (hS : S.Finite)
          (h1 : S.ncard = 1),
    ∃ x, S = {x}
    ) ∧
    -- 33. Kepler.Text.FINTE_OF_N_FIRST_ELMS2 (Kepler.Text.LocalAuto5:1050; HOL `FINTE_OF_N_FIRST_ELMS2`)
    (∀ {α : Type*} (f : α → α) (x : α) (i : ℕ),
    ({f^[n] x | n < i} : Set α).Finite
    ) ∧
    -- 34. Kepler.Text.FIRST_EQ0_LAST_LT_PI (Kepler.Text.LocalAuto5:9149; HOL `FIRST_EQ0_LAST_LT_PI`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : convexLocalFan_p2 V E FF) {v0 : V3} (hv0 : v0 ∈ V)
          {k : ℕ} (hk : V.ncard = k) {vv : ℕ → V3} (hvv : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v0 = vv i)
          {bta : ℕ → ℝ} (hbta : ∀ i : ℕ, azim 0 v0 (vv 1) (vv i) = bta i),
    bta 1 = 0 ∧ bta (k - 1) ≤ Real.pi
    ) ∧
    -- 35. Kepler.Text.FIRST_IN_AFF (Kepler.Text.LocalAuto5:7046; HOL `FIRST_IN_AFF`)
    (∀ (a : V3) (S : Set V3),
    a ∈ (affineSpan ℝ (insert a S) : Set V3)
    ) ∧
    -- 36. Kepler.Text.FOR_AFF_GT_NOT_INTERSECTION2 (Kepler.Text.LocalAuto5:8457; HOL `FOR_AFF_GT_NOT_INTERSECTION2`)
    (∀ {x y u v : V3} {a1 b1 t : ℝ}
          (h : a1 • x + b1 • y + t • u = v) (ht : 0 < t) (hs : a1 + b1 + t = 1),
    u = ((0 - a1) / t) • x + ((0 - b1) / t) • y + (1 / t) • v ∧
          (0 - a1) / t + (0 - b1) / t + 1 / t = 1 ∧ 0 < 1 / t
    ) ∧
    -- 37. Kepler.Text.HYP_MAPS_INVERABLE (Kepler.Text.LocalAuto5:3143; HOL `HYP_MAPS_INVERSABLE`)
    (∀ {α : Type*} [DecidableEq α] (H : Hypermap α),
    H.faceMap.symm.trans H.faceMap = Equiv.refl α ∧
          H.nodeMap.symm.trans H.nodeMap = Equiv.refl α ∧
          H.edgeMap.symm.trans H.edgeMap = Equiv.refl α ∧
          H.faceMap.trans H.faceMap.symm = Equiv.refl α ∧
          H.nodeMap.trans H.nodeMap.symm = Equiv.refl α ∧
          H.edgeMap.trans H.edgeMap.symm = Equiv.refl α
    ) ∧
    -- 38. Kepler.Text.INTERSECTION_LEMMA (Kepler.Text.LocalAuto5:4696; HOL `INTERSECTION_LEMMA`)
    (∀ {x z u v w : V3} (hxz : z ≠ x)
          (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
          (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
            affLt ({x} : Set V3) ({u} : Set V3) = ∅))
          (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)),
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
          t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩
            conv0_p2 ({a, b} : Set V3))
    ) ∧
    -- 39. Kepler.Text.INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0 (Kepler.Text.LocalAuto5:4893; HOL `INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0`)
    (∀ {x v w u t : V3}
          (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : u ≠ x)
          (ht : t ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)),
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3)
    ) ∧
    -- 40. Kepler.Text.INTER_EQ_EM_EXPAND (Kepler.Text.LocalAuto5:5130; HOL `INTER_EQ_EM_EXPAND`)
    (∀ {α : Type*} (A B : Set α),
    A ∩ B = ∅ ↔ ¬ ∃ x, x ∈ A ∧ x ∈ B
    ) ∧
    -- 41. Kepler.Text.IN_CONV0_AFF_SUBSET (Kepler.Text.LocalAuto5:4855; HOL `IN_CONV0_AFF_SUBSET`)
    (∀ {a b x y t : V3} (ht : t ∈ ((affineSpan ℝ ({a, b} : Set V3) :
          Set V3) ∩ conv0_p2 ({x, y} : Set V3))) (hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3)),
    (affineSpan ℝ ({x, y} : Set V3) : Set V3) ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3)
    ) ∧
    -- 42. Kepler.Text.IN_CONV0_IMP_COLL_IFF (Kepler.Text.LocalAuto5:7389; HOL `IN_CONV0_IMP_COLL_IFF`)
    (∀ {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)),
    Collinear ℝ ({a, x, v} : Set V3) ↔ Collinear ℝ ({a, b, v} : Set V3)
    ) ∧
    -- 43. Kepler.Text.IN_WEDGE_IMP_AZIM_LE (Kepler.Text.LocalAuto5:3084; HOL `IN_WEDGE_IMP_AZIM_LE`)
    (∀ {v0 v1 w1 w2 x y : V3} (hy : y ∈ wedgeGe_p2 v0 v1 w1 w2)
          (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
          (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
          (hy2 : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
          (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3)),
    azim v0 v1 x y ≤ azim v0 v1 w1 w2
    ) ∧
    -- 44. Kepler.Text.ITER_CARD_MINUS1_EQ_IVS_RN1 (Kepler.Text.LocalAuto5:9120; HOL `ITER_CARD_MINUS1_EQ_IVS_RN1`)
    (∀ (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V),
    (rhoNode1_p2 FF)^[V.ncard - 1] v = ivsRhoNode1_p2 FF v
    ) ∧
    -- 45. Kepler.Text.LEMMA_SUBSET_ORBIT_MAP (Kepler.Text.LocalAuto5:5673; HOL `LEMMA_SUBSET_ORBIT_MAP`)
    (∀ {α : Type*} (p : α → α) (x : α) (n : ℕ),
    {p^[i] x | i ≤ n} ⊆ orbitF_p2 p x
    ) ∧
    -- 46. Kepler.Text.LEMMA_SUBSET_ORBIT_MAP_LT (Kepler.Text.LocalAuto5:5680; HOL `LEMMA_SUBSET_ORBIT_MAP_LT`)
    (∀ {α : Type*} (p : α → α) (x : α) (n : ℕ),
    {p^[i] x | i < n} ⊆ orbitF_p2 p x
    ) ∧
    -- 47. Kepler.Text.LE_CARDV_IMP_CARD_DETERED (Kepler.Text.LocalAuto5:5655; HOL `LE_CARDV_IMP_CARD_DETERED`)
    (∀ {α : Type*} {f : α → α} {V : Set α}
          (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V),
    ∀ l : ℕ, l ≤ V.ncard → ({f^[n] v | n < l} : Set α).ncard = l
    ) ∧
    -- 48. Kepler.Text.LOCAL_FAN_IN_FF_IN_ORD_PAIRS2 (Kepler.Text.LocalAuto5:6429; HOL `LOCAL_FAN_IN_FF_IN_ORD_PAIRS2`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF) {x y : V3 × V3}
          (hx : x ∈ FF) (hy : y ∈ FF),
    ({x.1, x.2} : Set V3) ∈ E ∧ ({y.1, y.2} : Set V3) ∈ E
    ) ∧
    -- 49. Kepler.Text.LOCAL_FAN_NOT_SING_FF (Kepler.Text.LocalAuto5:844; HOL `LOCAL_FAN_NOT_SING_FF`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF),
    ¬ ∃ x : V3 × V3, FF = {x}
    ) ∧
    -- 50. Kepler.Text.LOCAL_FAN_NOT_V_SING (Kepler.Text.LocalAuto5:834; HOL `LOCAL_FAN_NOT_V_SING`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF),
    ¬ ∃ v : V3, V = {v}
    ) ∧
    -- 51. Kepler.Text.LOFA_IMAGE_RHO_NODE_IDE (Kepler.Text.LocalAuto5:3099; HOL `LOFA_IMAGE_RHO_NODE_IDE`)
    (∀ (h : localFan_p2 V E FF),
    Set.image (rhoNode1_p2 FF) V = V
    ) ∧
    -- 52. Kepler.Text.LOFA_IMP_NOT_INCLUDE_VEC0 (Kepler.Text.LocalAuto5:6212; HOL `LOFA_IMP_NOT_INCLUDE_VEC0`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF),
    ¬((0:V3) ∈ V)
    ) ∧
    -- 53. Kepler.Text.LOFA_V_NOT_EMP (Kepler.Text.LocalAuto5:9109; HOL `LOFA_V_NOT_EMP`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF),
    V ≠ ∅
    ) ∧
    -- 54. Kepler.Text.LOOP_MAP_IMP_DIFF_FIRST_ELMS (Kepler.Text.LocalAuto5:2999; HOL `LOOP_MAP_IMP_DIFF_FIRST_ELMS`)
    (∀ {α : Type*} {f : α → α} {V : Set α}
          (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) {k l : ℕ}
          (hk : k < V.ncard) (hl : l < k),
    f^[k] v ≠ f^[l] v
    ) ∧
    -- 55. Kepler.Text.MOST_EXPAND_IN_WEDGE_GE (Kepler.Text.LocalAuto5:3519; HOL `MOST_EXPAND_IN_WEDGE_GE`)
    (∀ {v0 v1 w1 w2 x y : V3}
          (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
          (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3))
          (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
          (hy : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
          (hyw : y ∈ wedgeGe_p2 v0 v1 w1 w2)
          (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
          (heq : azim v0 v1 x y = azim v0 v1 w1 w2),
    azim v0 v1 w1 x = 0 ∧ azim v0 v1 y w2 = 0
    ) ∧
    -- 56. Kepler.Text.NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2 (Kepler.Text.LocalAuto5:8513; HOL `NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2`)
    (∀ (h : convexLocalFan_p2 V E FF)
          (hl : lunar_p2 v w V E),
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧
          ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3))
    ) ∧
    -- 57. Kepler.Text.NOT_COLL_IMP_COPL (Kepler.Text.LocalAuto5:7263; HOL `NOT_COLL_IMP_COPL`)
    (∀ {v w : V3} (h : ¬ Collinear ℝ ({0, v, w} : Set V3)),
    ¬ Coplanar ({0, v, w, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3)
    ) ∧
    -- 58. Kepler.Text.NOT_INTER_EQ_EM_IMP_AFF_SUBSET (Kepler.Text.LocalAuto5:5145; HOL `NOT_INTER_EQ_EM_IMP_AFF_SUBSET`)
    (∀ {x u v w x' : V3}
          (hx' : x' ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)),
    (affineSpan ℝ ({x, u} : Set V3) : Set V3) ⊆ affineSpan ℝ ({x, v, w} : Set V3)
    ) ∧
    -- 59. Kepler.Text.NOT_X_IN_AFF_X_A (Kepler.Text.LocalAuto5:5091; HOL `NOT_X_IN_AFF_X_A`)
    (∀ (x a : V3),
    x ∉ affLt ({x} : Set V3) ({a} : Set V3)
    ) ∧
    -- 60. Kepler.Text.ORTHONORMAL_CYCLIC (Kepler.Text.LocalAuto5:209; HOL `ORTHONORMAL_CYCLIC`)
    (∀ {x y : V3} {U : Set V3} (hxy : ¬(x = y))
          (hfin : U.Finite)
          (hdot : ∀ u1 ∈ U, ∀ u2 ∈ U, (u1 - u2) ⬝ᵥ (x - y) = 0)
          (hinter : U ∩ affineSpan ℝ ({x, y} : Set V3) = ∅),
    cyclicSet_p3 U x y
    ) ∧
    -- 61. Kepler.Text.PGSQVBL (Kepler.Text.LocalAuto5:6334; HOL `PGSQVBL`, HOL `Topology.th1`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {x : V3 × V3} (h : convexLocalFan_p2 V E FF) {v w : V3} (hvw : {v, w} ⊆ V)
          (hx : x ∈ FF),
    affGe ({0} : Set V3) ({v, w} : Set V3) ⊆ wedgeInFanGe_p2 x E
    ) ∧
    -- 62. Kepler.Text.PLANE_AFFINE_HUL_INTER_P (Kepler.Text.LocalAuto5:1070; HOL `PLANE_AFFINE_HUL_INTER_P`)
    (∀ {P : Set V3} {x y z : V3} (hP : plane_p2 P)
          (hsub : ({x, y, z} : Set V3) ⊆ P),
    ((affineSpan ℝ ({x, (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) : V3) + x} : Set V3) : Set V3) ∩ P) = {x}
    ) ∧
    -- 63. Kepler.Text.PRESERABLE_AFF_GE_SUBSET (Kepler.Text.LocalAuto5:4983; HOL `PRESERABLE_AFF_GE_SUBSET`)
    (∀ {x a b : V3} (ha : a ∈ affGe ({x} : Set V3) ({b} : Set V3)),
    affGe ({x} : Set V3) ({a} : Set V3) ⊆ affGe ({x} : Set V3) ({b} : Set V3)
    ) ∧
    -- 64. Kepler.Text.REAL_LT_DIV_NEG (Kepler.Text.LocalAuto5:4101; HOL `REAL_LT_DIV_NEG`)
    (∀ {a b : ℝ} (ha : a < 0) (hb : b < 0),
    0 < a / b
    ) ∧
    -- 65. Kepler.Text.SELF_CYCLIC_IMP_FINITE (Kepler.Text.LocalAuto5:3299; HOL `SELF_CYCLIC_IMP_FINITE`)
    (∀ {α : Type*} (f : α → α) (V : Set α)
          (h : ∀ x ∈ V, V = orbitF_p2 f x),
    V.Finite
    ) ∧
    -- 66. Kepler.Text.SIN_SUB_PERIODIC (Kepler.Text.LocalAuto5:5702; HOL `SIN_SUB_PERIODIC`)
    (∀ (x : ℝ),
    Real.sin x = -Real.sin (x - Real.pi)
    ) ∧
    -- 67. Kepler.Text.SUBSET_AFF2_IMP_COLL (Kepler.Text.LocalAuto5:4907; HOL `SUBSET_AFF2_IMP_COLL`)
    (∀ {S : Set V3} {a b : V3}
          (h : S ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3)),
    Collinear ℝ S
    ) ∧
    -- 68. Kepler.Text.SURJ_IMP_FINITE (Kepler.Text.LocalAuto5:9101; HOL `SURJ_IMP_FINITE`)
    (∀ {α β : Type*} (f : α → β) {A : Set α} {B : Set β}
          (hsurj : ∀ b ∈ B, ∃ a ∈ A, f a = b) (hA : A.Finite),
    B.Finite
    ) ∧
    -- 69. Kepler.Text.USEFULL_THHM (Kepler.Text.LocalAuto5:8391; HOL `USEFULL_THHM`)
    (∀ {b c z w : V3} (h1 : z ∈ affineSpan ℝ ({b, c} : Set V3))
          (h2 : z ∈ affGt ({b, c} : Set V3) ({w} : Set V3)),
    w ∈ affineSpan ℝ ({b, c} : Set V3)
    ) ∧
    -- 70. Kepler.Text.USEFULL_THHM._abel_1_1 (Kepler.Text.LocalAuto5:8391; compiler-generated equation/aux lemma (parent def `USEFULL_THHM` at Kepler.Text.LocalAuto5:8391; no source statement; sigtest = assembly elaboration))
    (∀ {b c w : V3} (gx gy gw : ℝ),
          w = (gx / gw) • b + (gy / gw) • c + w + -((gx / gw) • b) + -((gy / gw) • c)
    ) ∧
    -- 71. Kepler.Text.WEDGE_GE_AZIM_LE (Kepler.Text.LocalAuto5:3075; HOL `WEDGE_GE_AZIM_LE`)
    (∀ (x v0 v1 w1 w2 : V3),
    x ∈ wedgeGe_p2 v0 v1 w1 w2 ↔ azim v0 v1 w1 x ≤ azim v0 v1 w1 w2
    ) ∧
    -- 72. Kepler.Text.azim_in_fan2 (Kepler.Text.LocalAuto5:6202; HOL `azim_in_fan2`)
    (∀ (x : V3 × V3) (E : Set (Set V3)),
    azimInFan_p2 x E =
          if 1 < (EE_p2 x.1 E).ncard then
            azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
          else 2 * Real.pi
    ) ∧
    -- 73. Kepler.Text.ffOfHyp_p2.eq_1 (Kepler.Text.LocalAuto5:0; compiler-generated equation/aux lemma (parent def `ffOfHyp_p2` at Text.LocalAuto2:169; no source statement; sigtest = assembly elaboration))
    (∀ (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3),
          ffOfHyp_p2 x V E d = if d ∈ dartsOfHyp_p2 E V then (d.2, ivsAzimCycle_p2 (EE_p2 d.2 E) x d.2 d.1) else d
    ) ∧
    -- 74. Kepler.Text.ivsRhoNode1_p2.eq_1 (Kepler.Text.LocalAuto5:0; compiler-generated equation/aux lemma (parent def `ivsRhoNode1_p2` at Text.LocalAuto2:215; no source statement; sigtest = assembly elaboration))
    (∀ (FF : Set (V3 × V3)) (v : V3), ivsRhoNode1_p2 FF v = epsilon fun a => (a, v) ∈ FF
    ) ∧
    -- 75. Kepler.Text.lemma_in_orbit_iter (Kepler.Text.LocalAuto5:5697; HOL `lemma_in_orbit_iter`)
    (∀ {α : Type*} (p : α → α) (x : α) (i : ℕ),
    p^[i] x ∈ orbitF_p2 p x
    ) ∧
    -- 76. Kepler.Text.nnOfHyp_p2.eq_1 (Kepler.Text.LocalAuto5:0; compiler-generated equation/aux lemma (parent def `nnOfHyp_p2` at Text.LocalAuto2:160; no source statement; sigtest = assembly elaboration))
    (∀ (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3),
          nnOfHyp_p2 x V E d = if d ∈ dartsOfHyp_p2 E V then (d.1, azimCycle_p2 (EE_p2 d.1 E) x d.1 d.2) else d
    ) ∧
    -- 77. Kepler.Text.rhoNode1_p2.eq_1 (Kepler.Text.LocalAuto5:0; compiler-generated equation/aux lemma (parent def `rhoNode1_p2` at Text.LocalAuto2:210; no source statement; sigtest = assembly elaboration))
    (∀ (FF : Set (V3 × V3)) (v : V3), rhoNode1_p2 FF v = epsilon fun w => (v, w) ∈ FF
    ) ∧
    -- 78. Kepler.Text.wedge_in_fan_ge2 (Kepler.Text.LocalAuto5:6192; HOL `wedge_in_fan_ge2`)
    (∀ (x : V3 × V3) (E : Set (Set V3)),
    wedgeInFanGe_p2 x E =
          if 1 < (EE_p2 x.1 E).ncard then
            wedgeGe_p2 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
          else {y : V3 | True}
    ) :=
⟨_root_.Kepler.Geom.affLe.eq_1, _root_.Kepler.Text.AFF_GE_EQ,
      @_root_.Kepler.Text.AFF_GE_MONO_TRANS, _root_.Kepler.Text.AFF_GT_AFF_LT_INTERPRET,
      _root_.Kepler.Text.AFF_GT_AFF_LT_INTERPRET2, _root_.Kepler.Text.AFF_GT_LT_INTER_SYM,
      _root_.Kepler.Text.AFF_GT_LT_INTER_SYM._abel_1_1, @_root_.Kepler.Text.AFF_GT_MONO,
      @_root_.Kepler.Text.AFF_GT_MONO_TRANS, @_root_.Kepler.Text.AFF_GT_SUB_AFF_UNION,
      _root_.Kepler.Text.AFF_XX_CASES, _root_.Kepler.Text.AZIM_PI_CONVEX_WEDGE,
      _root_.Kepler.Text.AZIM_PI_WEDGE_GE_CROSS_DOT, _root_.Kepler.Text.AZIM_PI_WEDGE_GE_SIN,
      _root_.Kepler.Text.AZIM_SPEC_DEGENERATE, @_root_.Kepler.Text.Affsign_convex,
      @_root_.Kepler.Text.CARD_IMAGE_INJ2, _root_.Kepler.Text.CARD_RECUSIVE_EQ,
      _root_.Kepler.Text.COLLINEAR_ONCE_VEC_0, _root_.Kepler.Text.COLL_IFF_COLL_CROSS,
      _root_.Kepler.Text.CONDS_FOR_INTER_AFF_CONV0, _root_.Kepler.Text.CONDS_IN_CONV2,
      @_root_.Kepler.Text.CONV0_SUBSET_AFF_GT, _root_.Kepler.Text.CONVEX_WEDGE_LE_PI,
      @_root_.Kepler.Text.CONV_SUBSET_AFF_GE, _root_.Kepler.Text.DET_CROSS,
      _root_.Kepler.Text.DISJOINT_IMP_Z_IN_AFF_GT, _root_.Kepler.Text.EMPTY_NOT_EXISTS_IN,
      _root_.Kepler.Text.EXISTS_IN, _root_.Kepler.Text.FAN_IN_E_DIFF,
      _root_.Kepler.Text.FAN_SINGLETON_V_DARTS, _root_.Kepler.Text.FINITE_CARD1_IMP_SINGLETON,
      _root_.Kepler.Text.FINTE_OF_N_FIRST_ELMS2, _root_.Kepler.Text.FIRST_EQ0_LAST_LT_PI,
      _root_.Kepler.Text.FIRST_IN_AFF, _root_.Kepler.Text.FOR_AFF_GT_NOT_INTERSECTION2,
      _root_.Kepler.Text.HYP_MAPS_INVERABLE, @_root_.Kepler.Text.INTERSECTION_LEMMA,
      _root_.Kepler.Text.INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0,
      _root_.Kepler.Text.INTER_EQ_EM_EXPAND, @_root_.Kepler.Text.IN_CONV0_AFF_SUBSET,
      _root_.Kepler.Text.IN_CONV0_IMP_COLL_IFF, _root_.Kepler.Text.IN_WEDGE_IMP_AZIM_LE,
      _root_.Kepler.Text.ITER_CARD_MINUS1_EQ_IVS_RN1, @_root_.Kepler.Text.LEMMA_SUBSET_ORBIT_MAP,
      @_root_.Kepler.Text.LEMMA_SUBSET_ORBIT_MAP_LT,
      _root_.Kepler.Text.LE_CARDV_IMP_CARD_DETERED,
      _root_.Kepler.Text.LOCAL_FAN_IN_FF_IN_ORD_PAIRS2, _root_.Kepler.Text.LOCAL_FAN_NOT_SING_FF,
      _root_.Kepler.Text.LOCAL_FAN_NOT_V_SING, _root_.Kepler.Text.LOFA_IMAGE_RHO_NODE_IDE,
      _root_.Kepler.Text.LOFA_IMP_NOT_INCLUDE_VEC0, _root_.Kepler.Text.LOFA_V_NOT_EMP,
      _root_.Kepler.Text.LOOP_MAP_IMP_DIFF_FIRST_ELMS,
      _root_.Kepler.Text.MOST_EXPAND_IN_WEDGE_GE,
      _root_.Kepler.Text.NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2,
      _root_.Kepler.Text.NOT_COLL_IMP_COPL, @_root_.Kepler.Text.NOT_INTER_EQ_EM_IMP_AFF_SUBSET,
      _root_.Kepler.Text.NOT_X_IN_AFF_X_A, _root_.Kepler.Text.ORTHONORMAL_CYCLIC,
      @_root_.Kepler.Text.PGSQVBL, _root_.Kepler.Text.PLANE_AFFINE_HUL_INTER_P,
      @_root_.Kepler.Text.PRESERABLE_AFF_GE_SUBSET, _root_.Kepler.Text.REAL_LT_DIV_NEG,
      _root_.Kepler.Text.SELF_CYCLIC_IMP_FINITE, _root_.Kepler.Text.SIN_SUB_PERIODIC,
      _root_.Kepler.Text.SUBSET_AFF2_IMP_COLL, _root_.Kepler.Text.SURJ_IMP_FINITE,
      _root_.Kepler.Text.USEFULL_THHM, _root_.Kepler.Text.USEFULL_THHM._abel_1_1,
      _root_.Kepler.Text.WEDGE_GE_AZIM_LE, _root_.Kepler.Text.azim_in_fan2,
      _root_.Kepler.Text.ffOfHyp_p2.eq_1, _root_.Kepler.Text.ivsRhoNode1_p2.eq_1,
      _root_.Kepler.Text.lemma_in_orbit_iter, _root_.Kepler.Text.nnOfHyp_p2.eq_1,
      _root_.Kepler.Text.rhoNode1_p2.eq_1, @_root_.Kepler.Text.wedge_in_fan_ge2⟩

-- Self-check.  Ground truth = `#print axioms`, not prose: expect exactly the standard three
-- [propext, Classical.choice, Quot.sound] and NO sorryAx (the scout group closure is sorried-0).
#print axioms la5_wire_capstone_w1

/-! ### LA28 materialization capstone (lane lv15-la28-w1, 2026-11-04, after the leftover-mat-scout-2 workorder LV15):
the 42 public top-level LocalAuto28 clean theorem exits (scout probe1.out LA28 group: 108 top public thms, of which 66 are sorried -- DEFORMATION_AZIM_* /
DEFORMATION_DIST_LE_* families, NUXCOEA_p28, IMJXPHRv2_p28 and the remaining giant/registry debts -- excluded at seed construction per the workorder, full
point-named list in logs/gen_report.txt), of which 42 are statable from LocalConcl and are re-exposed as ONE conjunction below; 0 exits are
dropped per the no-forcing rule (each drop named in the theorem docstring).
Self-contained section: pure insertion, zero new imports (LA28 already visible transitively: LocalConcl:499 imports LocalAuto28), zero proof obligations
(body = the exit assembly itself), own `#print axioms` probe (the lv1112 la19 section and the lv1314-w1 la5 section above, and the Shims section below, are untouched -- hunk-level disjoint).
The scoped heartbeat raise mirrors the la5 materialization section above: a conjunction statement of this size exceeds the default 200000 budget during statement elaboration.
-/

set_option maxHeartbeats 50000000 in

/-- LA28 materialization capstone (scout lane leftover-mat-scout-2
workorder LV15, implementation lane lv15-la28-w1, 2026-11-04).  The
Kepler.Text.LocalAuto28 file carries 108 public top-level theorem exits; 66 of them are
sorried (DEFORMATION_AZIM_* / DEFORMATION_DIST_LE_* families, NUXCOEA_p28,
IMJXPHRv2_p28 and the remaining giant/registry debts -- outside the seed set
by the workorder, full point-named list in logs/gen_report.txt), and the
remaining 42 are the sorried-0 clean exits.  Those 42 are
re-exposed here as ONE conjunction (all statable from LocalConcl).
Implemented here: 42 of the 42.
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its Kepler.Text.LocalAuto28 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the first depth-0 `:=` by the generator gen_items.py,
bracket-balance guarded); compiler-generated equation/aux lemmas have no
source statement anywhere, so their conjunct is the `#check @name` printer
dump verbatim and each passes a per-item sigtest (the `⟨...⟩` assembly below
must unify it definitionally with the constant's type; printer dumps with
proof-term elision `...` are dropped per the lv12-w1 t_eqlemma_microtest
evidence, each drop named above).  Semantic identity of every conjunct is
re-verified by that assembly (each element must have exactly its conjunct's
type); the per-conjunct comments carry each exit's Kepler.Text.LocalAuto28 declaration
line and file-local docstring HOL anchor.  Conjunct order: the scout
seed-list order (probe1 SEED list).  Body = the assembly of the exit
constants -- zero new proof obligations, zero new imports.  The scoped
`open ... in` prefix before the heartbeat raise (if any) reproduces the
source file's own open context for the verbatim conjunct texts --
mechanically computed as the source-file open tokens missing from the
host's; scoped to this one theorem, zero effect elsewhere in the host.
-/
theorem la28_capstone_w1 :
    -- 1. Kepler.Text.CHANGE_A_SCS_MODL_p28 (Kepler.Text.LocalAuto28:217; HOL `CHANGE_A_SCS_MODL`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
          (hj : j % s.k = j1 % s.k),
    s.a j l = s.a j1 l
    ) ∧
    -- 2. Kepler.Text.CHANGE_A_SCS_MODR_p28 (Kepler.Text.LocalAuto28:222; HOL `CHANGE_A_SCS_MODR`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
          (hj : j % s.k = j1 % s.k),
    s.a l j = s.a l j1
    ) ∧
    -- 3. Kepler.Text.CHANGE_A_SCS_MOD_p28 (Kepler.Text.LocalAuto28:227; HOL `CHANGE_A_SCS_MOD`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l l1 : ℕ)
          (hj : j % s.k = j1 % s.k) (hl : l % s.k = l1 % s.k),
    s.a l j = s.a l1 j1
    ) ∧
    -- 4. Kepler.Text.CHANGE_B_SCS_MODL_p28 (Kepler.Text.LocalAuto28:232; HOL `CHANGE_B_SCS_MODL`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
          (hj : j % s.k = j1 % s.k),
    s.b j l = s.b j1 l
    ) ∧
    -- 5. Kepler.Text.CHANGE_B_SCS_MODR_p28 (Kepler.Text.LocalAuto28:237; HOL `CHANGE_B_SCS_MODR`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l : ℕ)
          (hj : j % s.k = j1 % s.k),
    s.b l j = s.b l j1
    ) ∧
    -- 6. Kepler.Text.CHANGE_B_SCS_MOD_p28 (Kepler.Text.LocalAuto28:242; HOL `CHANGE_B_SCS_MOD`)
    (∀ (s : ScsV39) (hs : isScsV39 s) (j j1 l l1 : ℕ)
          (hj : j % s.k = j1 % s.k) (hl : l % s.k = l1 % s.k),
    s.b l j = s.b l1 j1
    ) ∧
    -- 7. Kepler.Text.CHANGE_W_IN_BBS_MOD_IS_SCS_p28 (Kepler.Text.LocalAuto28:252; HOL `CHANGE_W_IN_BBS_MOD_IS_SCS`)
    (∀ (s : ScsV39) (w : ℕ → V3) (j j1 : ℕ)
          (hs : isScsV39 s) (hbb : BBsV39 s w) (hj : j % s.k = j1 % s.k),
    w j = w j1
    ) ∧
    -- 8. Kepler.Text.CHANGE_W_IN_BBS_MOD_LE3_p28 (Kepler.Text.LocalAuto28:247; HOL `CHANGE_W_IN_BBS_MOD_LE3`)
    (∀ (s : ScsV39) (w : ℕ → V3) (j j1 : ℕ)
          (hk : 3 ≤ s.k) (hbb : BBsV39 s w) (hj : j % s.k = j1 % s.k),
    w j = w j1
    ) ∧
    -- 9. Kepler.Text.COLLINEAR_EQ_SUB_NEG_p28 (Kepler.Text.LocalAuto28:288; HOL `COLLINEAR_EQ_SUB_NEG`)
    (∀ (v1 v2 : V3),
    Collinear ℝ ({0, -v1, v2 - v1} : Set V3) ↔ Collinear ℝ ({0, v1, v2} : Set V3)
    ) ∧
    -- 10. Kepler.Text.DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28 (Kepler.Text.LocalAuto28:764; HOL `DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS`)
    (∀ (v1 v2 : V3) (x1 x2 x5 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5) (hnorm : ‖v2‖ = 2)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1),
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (v2 - v1) t + v1 ∈ ballAnnulus
    ) ∧
    -- 11. Kepler.Text.DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28._abel_1_1 (Kepler.Text.LocalAuto28:764; compiler-generated equation/aux lemma (parent declaration `DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28` at Kepler.Text.LocalAuto28:764; no source statement; sigtest = assembly elaboration))
    (∀ (v1 v2 : V3), -v1 - (v2 - v1) = -v2
    ) ∧
    -- 12. Kepler.Text.EQ_SUC_K_SUB3_p28 (Kepler.Text.LocalAuto28:117; HOL `EQ_SUC_K_SUB3`)
    (∀ {k l i : ℕ} (h : l % k = (i + 1) % k) (hk : 3 < k),
    (l + k - 1) % k = i % k
    ) ∧
    -- 13. Kepler.Text.EQ_SUC_K_SUB_p28 (Kepler.Text.LocalAuto28:93; HOL `EQ_SUC_K_SUB`)
    (∀ {k l i : ℕ} (h : l % k = (i + 1) % k) (hk : 1 < k),
    (l + k - 1) % k = i % k
    ) ∧
    -- 14. Kepler.Text.EXISTS_SMALL_LE_CONST_ADD_p28 (Kepler.Text.LocalAuto28:808; HOL `EXISTS_SMALL_LE_CONST_ADD`)
    (∀ (v1 v2 w : V3) (x1 x2 x5 c a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hlt : c < dist v2 w),
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          c < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w
    ) ∧
    -- 15. Kepler.Text.EXISTS_SMALL_LE_CONST_ADD_p28._abel_1_1 (Kepler.Text.LocalAuto28:808; compiler-generated equation/aux lemma (parent declaration `EXISTS_SMALL_LE_CONST_ADD_p28` at Kepler.Text.LocalAuto28:808; no source statement; sigtest = assembly elaboration))
    (∀ (v1 v2 : V3), -v1 - (v2 - v1) = -v2
    ) ∧
    -- 16. Kepler.Text.EXISTS_SMALL_LT_CONST_ADD_p28 (Kepler.Text.LocalAuto28:863; HOL `EXISTS_SMALL_LT_CONST_ADD`)
    (∀ (v1 v2 w : V3) (x1 x2 x5 c a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hlt : dist v2 w < c),
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w < c
    ) ∧
    -- 17. Kepler.Text.EXISTS_SMALL_LT_CONST_ADD_p28._abel_1_1 (Kepler.Text.LocalAuto28:863; compiler-generated equation/aux lemma (parent declaration `EXISTS_SMALL_LT_CONST_ADD_p28` at Kepler.Text.LocalAuto28:863; no source statement; sigtest = assembly elaboration))
    (∀ (v1 v2 : V3), -v1 - (v2 - v1) = -v2
    ) ∧
    -- 18. Kepler.Text.EXPAND_PERIODIC_p28 (Kepler.Text.LocalAuto28:257; HOL `EXPAND_PERIODIC`)
    (∀ (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w),
    w (l + s.k) = w l
    ) ∧
    -- 19. Kepler.Text.EYYPQDW_CONTINUOUS_LIFT_DIST_ADD_p28 (Kepler.Text.LocalAuto28:385; HOL `EYYPQDW_CONTINUOUS_LIFT_DIST_ADD`)
    (∀ (v1 v2 w v : V3)
          (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5),
    ContinuousAt (fun y => dist (v3DeforV1_p17 a v1 v2 x1 x2 x5 x6 y + w) v) x3
    ) ∧
    -- 20. Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28 (Kepler.Text.LocalAuto28:967; HOL `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE`)
    (∀ (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (haff : v2 ∈ affGt {0} {v1, w}),
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) v1 < dist v2 v1
    ) ∧
    -- 21. Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28._abel_1_1 (Kepler.Text.LocalAuto28:967; compiler-generated equation/aux lemma (parent declaration `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28` at Kepler.Text.LocalAuto28:967; no source statement; sigtest = assembly elaboration))
    (∀ (v1 v2 : V3), -v1 - (v2 - v1) = -v2
    ) ∧
    -- 22. Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28._abel_1_2 (Kepler.Text.LocalAuto28:967; compiler-generated equation/aux lemma (parent declaration `EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28` at Kepler.Text.LocalAuto28:967; no source statement; sigtest = assembly elaboration))
    (∀ (v1 v2 : V3) (x1 x2 x5 t : ℝ),
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 - v1 =
            v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t)
    ) ∧
    -- 23. Kepler.Text.E_DEFORMATION_V3_DEFOR_V5_p28 (Kepler.Text.LocalAuto28:354; HOL `E_DEFORMATION_V3_DEFOR_V5`)
    (∀ (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3),
    Set.range (fun i => {v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
            v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1}) =
          (fun S => (fun v => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) '' S) ''
            Set.range (fun i : ℕ => {w i, w (i + 1)})
    ) ∧
    -- 24. Kepler.Text.FUN_V3_DEFOR_V5_p28 (Kepler.Text.LocalAuto28:337; HOL `FUN_V3_DEFOR_V5`)
    (∀ (a x1 x5 x2 : ℝ) (v1 w v : V3),
    v3DeforV5_p28 a x1 x5 x2 v1 w v = fun t => v3DeforV5_p28 a x1 x5 x2 v1 w v t
    ) ∧
    -- 25. Kepler.Text.F_DEFORMATION_V3_DEFOR_V5_p28 (Kepler.Text.LocalAuto28:369; HOL `F_DEFORMATION_V3_DEFOR_V5`)
    (∀ (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3),
    Set.range (fun i => (v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1,
            v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w (i + 1) - v1) t + v1)) =
          (fun uv => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 t,
            v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 t)) ''
            Set.range (fun i : ℕ => (w i, w (i + 1)))
    ) ∧
    -- 26. Kepler.Text.MIN_LEAST_p28 (Kepler.Text.LocalAuto28:306; HOL `MIN_LEAST`)
    (∀ (X : Set ℕ) (c : ℕ) (hc : c ∈ X),
    minNum X ∈ X ∧ minNum X ≤ c
    ) ∧
    -- 27. Kepler.Text.NORM_LE_2_IN_MMS_p28 (Kepler.Text.LocalAuto28:202; HOL `NORM_LE_2_IN_MMS`)
    (∀ (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : w ∈ MMsV39 s),
    2 ≤ ‖w l‖
    ) ∧
    -- 28. Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_SYM_p28 (Kepler.Text.LocalAuto28:1251; HOL `V3_DEFOR_EQ_IN_FF_MK_SYM`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
          (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
          (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
          (het : -e < t)
          (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
            v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
          (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
    ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (a', v2) ∈ FF
    ) ∧
    -- 29. Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_p28 (Kepler.Text.LocalAuto28:1176; HOL `V3_DEFOR_EQ_IN_FF_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
          (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
          (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
          (het : -e < t)
          (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
            v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
          (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
    ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (v2, a') ∈ FF
    ) ∧
    -- 30. Kepler.Text.V_DEFORMATION_V3_DEFOR_V5_p28 (Kepler.Text.LocalAuto28:342; HOL `V_DEFORMATION_V3_DEFOR_V5`)
    (∀ (w : ℕ → V3) (x1 x5 x2 t : ℝ) (v1 v2 : V3),
    Set.range (fun i => v3DeforV4_p28 (-1) x1 x5 x2 (-v1) (v2 - v1) (w i - v1) t + v1) =
          (fun v => v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) '' Set.range w
    ) ∧
    -- 31. Kepler.Text.WL_IN_BALL_ANNULUS_p28 (Kepler.Text.LocalAuto28:179; HOL `WL_IN_BALL_ANNULUS`)
    (∀ (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w),
    w l ∈ ballAnnulus
    ) ∧
    -- 32. Kepler.Text.WL_IN_FF_p28 (Kepler.Text.LocalAuto28:175; HOL `WL_IN_FF`)
    (∀ (w : ℕ → V3) (l : ℕ),
    (w l, w (l + 1)) ∈ Set.range (fun i : ℕ => (w i, w (i + 1)))
    ) ∧
    -- 33. Kepler.Text.WL_IN_V_p28 (Kepler.Text.LocalAuto28:172; HOL `WL_IN_V`)
    (∀ (w : ℕ → V3) (l : ℕ),
    w l ∈ Set.range w
    ) ∧
    -- 34. Kepler.Text.W_IN_BB_FUN_EQ_p28 (Kepler.Text.LocalAuto28:317; HOL `W_IN_BB_FUN_EQ`)
    (∀ (s : ScsV39) (w : ℕ → V3) (x y : ℕ) (hs : isScsV39 s)
          (hbb : BBsV39 s w) (h : w x = w y),
    x % s.k = y % s.k
    ) ∧
    -- 35. Kepler.Text.collinear_origin_pair_p28 (Kepler.Text.LocalAuto28:262; no HOL anchor line in file docstring)
    (∀ (a b : V3),
    Collinear ℝ ({0, a, b} : Set V3) ↔
          ∃ v : V3, (∃ r : ℝ, a = r • v) ∧ ∃ r : ℝ, b = r • v
    ) ∧
    -- 36. Kepler.Text.deformedFF_p28.eq_1 (Kepler.Text.LocalAuto28:399; compiler-generated equation/aux lemma (parent declaration `deformedFF_p28` at Kepler.Text.LocalAuto28:399; no source statement; sigtest = assembly elaboration))
    (∀ (x1 x5 x2 : ℝ) (v1 v2 : V3) (t : ℝ) (FF : Set (V3 × V3)),
          deformedFF_p28 x1 x5 x2 v1 v2 t FF =
            (fun uv => (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.1 t, v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 uv.2 t)) '' FF
    ) ∧
    -- 37. Kepler.Text.minNum.eq_1 (Kepler.Text.LocalAuto28:0; compiler-generated equation/aux lemma (parent declaration `minNum` at Text.LocalAuto1:662; no source statement; sigtest = assembly elaboration))
    (∀ (S : Set ℕ), minNum S = epsilon fun n => n ∈ S ∧ ∀ m ∈ S, n ≤ m
    ) ∧
    -- 38. Kepler.Text.modPeriodic2_first_p28 (Kepler.Text.LocalAuto28:207; no HOL anchor line in file docstring)
    (∀ {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ} (hk : 0 < k)
          (hper : Periodic2 f k) {j j1 l : ℕ} (hj : j % k = j1 % k),
    f j l = f j1 l
    ) ∧
    -- 39. Kepler.Text.modPeriodic2_second_p28 (Kepler.Text.LocalAuto28:212; no HOL anchor line in file docstring)
    (∀ {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ} (hk : 0 < k)
          (hper : Periodic2 f k) {j j1 l : ℕ} (hj : j % k = j1 % k),
    f l j = f l j1
    ) ∧
    -- 40. Kepler.Text.modPeriodic_p28 (Kepler.Text.LocalAuto28:122; no HOL anchor line in file docstring)
    (∀ {α : Sort u} {f : ℕ → α} {k : ℕ} (hk : 0 < k)
          (hper : ∀ i, f (i + k) = f i) {j j1 : ℕ} (hj : j % k = j1 % k),
    f j = f j1
    ) ∧
    -- 41. Kepler.Text.v3DeforV4_p28.eq_1 (Kepler.Text.LocalAuto28:78; compiler-generated equation/aux lemma (parent declaration `v3DeforV4_p28` at Kepler.Text.LocalAuto28:78; no source statement; sigtest = assembly elaboration))
    (∀ (a x1 x2 x6 : ℝ) (v1 w v : V3) (t : ℝ),
          v3DeforV4_p28 a x1 x2 x6 v1 w v t = if v = w then v3DeforV1_p17 a v1 w x1 x2 x6 x6 (x2 - t) else v
    ) ∧
    -- 42. Kepler.Text.v3DeforV5_p28.eq_1 (Kepler.Text.LocalAuto28:83; compiler-generated equation/aux lemma (parent declaration `v3DeforV5_p28` at Kepler.Text.LocalAuto28:83; no source statement; sigtest = assembly elaboration))
    (∀ (a x1 x5 x2 : ℝ) (v1 v2 v : V3) (t : ℝ),
          v3DeforV5_p28 a x1 x5 x2 v1 v2 v t = v3DeforV4_p28 a x1 x5 x2 (-v1) (v2 - v1) (v - v1) t + v1
    ) :=
⟨_root_.Kepler.Text.CHANGE_A_SCS_MODL_p28, _root_.Kepler.Text.CHANGE_A_SCS_MODR_p28,
      _root_.Kepler.Text.CHANGE_A_SCS_MOD_p28, _root_.Kepler.Text.CHANGE_B_SCS_MODL_p28,
      _root_.Kepler.Text.CHANGE_B_SCS_MODR_p28, _root_.Kepler.Text.CHANGE_B_SCS_MOD_p28,
      _root_.Kepler.Text.CHANGE_W_IN_BBS_MOD_IS_SCS_p28,
      _root_.Kepler.Text.CHANGE_W_IN_BBS_MOD_LE3_p28,
      _root_.Kepler.Text.COLLINEAR_EQ_SUB_NEG_p28,
      _root_.Kepler.Text.DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28,
      _root_.Kepler.Text.DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28._abel_1_1,
      _root_.Kepler.Text.EQ_SUC_K_SUB3_p28, _root_.Kepler.Text.EQ_SUC_K_SUB_p28,
      _root_.Kepler.Text.EXISTS_SMALL_LE_CONST_ADD_p28,
      _root_.Kepler.Text.EXISTS_SMALL_LE_CONST_ADD_p28._abel_1_1,
      _root_.Kepler.Text.EXISTS_SMALL_LT_CONST_ADD_p28,
      _root_.Kepler.Text.EXISTS_SMALL_LT_CONST_ADD_p28._abel_1_1,
      _root_.Kepler.Text.EXPAND_PERIODIC_p28,
      _root_.Kepler.Text.EYYPQDW_CONTINUOUS_LIFT_DIST_ADD_p28,
      _root_.Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28,
      _root_.Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28._abel_1_1,
      _root_.Kepler.Text.EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28._abel_1_2,
      _root_.Kepler.Text.E_DEFORMATION_V3_DEFOR_V5_p28, _root_.Kepler.Text.FUN_V3_DEFOR_V5_p28,
      _root_.Kepler.Text.F_DEFORMATION_V3_DEFOR_V5_p28, _root_.Kepler.Text.MIN_LEAST_p28,
      _root_.Kepler.Text.NORM_LE_2_IN_MMS_p28, _root_.Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_SYM_p28,
      _root_.Kepler.Text.V3_DEFOR_EQ_IN_FF_MK_p28,
      _root_.Kepler.Text.V_DEFORMATION_V3_DEFOR_V5_p28,
      _root_.Kepler.Text.WL_IN_BALL_ANNULUS_p28, _root_.Kepler.Text.WL_IN_FF_p28,
      _root_.Kepler.Text.WL_IN_V_p28, _root_.Kepler.Text.W_IN_BB_FUN_EQ_p28,
      _root_.Kepler.Text.collinear_origin_pair_p28, _root_.Kepler.Text.deformedFF_p28.eq_1,
      _root_.Kepler.Text.minNum.eq_1, _root_.Kepler.Text.modPeriodic2_first_p28,
      _root_.Kepler.Text.modPeriodic2_second_p28, _root_.Kepler.Text.modPeriodic_p28,
      _root_.Kepler.Text.v3DeforV4_p28.eq_1, _root_.Kepler.Text.v3DeforV5_p28.eq_1⟩

-- Self-check.  Ground truth = `#print axioms`, not prose: expect exactly the standard three
-- [propext, Classical.choice, Quot.sound] and no debt axiom (the scout group closure is sorried-0).
#print axioms la28_capstone_w1

/-! ## Shims (explicit bridging lemmas, documented in the ledger) -/

/-- Bridge for `cross3` continuity (LocalAuto17's helper of the same shape is
private): `cross3 u w` is the Mathlib `crossProduct` (a `LinearMap` in `w`)
read back into `V3`. -/
private theorem continuousAt_cross3_right_lc (u v : V3) :
    ContinuousAt (fun w : V3 => cross3 u w) v := by
  refine Continuous.continuousAt ?_
  have h1 : Continuous fun w : V3 => (w : Fin 3 → ℝ) :=
    PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 => ℝ)
  have h2 : Continuous fun w : V3 =>
      (WithLp.toLp 2 (crossProduct (u : Fin 3 → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ) : V3) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp
      ((LinearMap.continuous_of_finiteDimensional
        (crossProduct (u : Fin 3 → ℝ))).comp h1)
  simpa only [cross3] using h2

/-- Bridge for the target-set permutations of the LocalAuto33 arrow twins:
`scsArrowV39` is invariant under replacement of the target set by an equal
one. -/
private theorem arrowSetRight {S1 S2 T : Set ScsV39} (h : scsArrowV39 S1 S2)
    (he : S2 = T) : scsArrowV39 S1 T := by
  rw [← he]; exact h

/-- Bridge `mkSimplex1` (LocalAuto1) and `mkSimplex1_p11` (LocalAuto11):
post the 2026-09-17 `deltaX5` dedup both bodies are term-identical —
LocalAuto1's `mkSimplex1` resolves `d`/`d5`/`d4` against the canonical
`SphereKit` defs and its `cross3` is definitionally the `toLp`/`crossProduct`
read-back that `mkSimplex1_p11` spells out. -/
private theorem mkSimplex1_eq_p11 (v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ) :
    mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 =
      mkSimplex1_p11 v0 v1 v2 x1 x2 x3 x4 x5 x6 := rfl

/-- Bridge for `EYYPQDW2`: continuity of the `mk_planar2` `x3`-slice's
`sqrt` factor. `upsX x1 · x5` is a polynomial in the middle slot and the
denominator `upsX x1 x2 x6` is a constant (rendered as a product by the
inverse to stay junk-safe when it is `0`); `Real.sqrt` is continuous
everywhere under the junk-value convention. Note no `s = ±1` sign input is
needed — `s` is a constant scalar of the slice. -/
private theorem continuousAt_sqrt_upsX_mid {x1 x3 x5 : ℝ} :
    ContinuousAt
      (fun q : ℝ => Real.sqrt (upsX x1 q x5 / upsX x1 x2 x6)) x3 := by
  have hup : Continuous fun q : ℝ => upsX x1 q x5 := by
    simp only [upsX]; continuity
  simp only [div_eq_mul_inv]
  exact Real.continuous_sqrt.continuousAt.comp
    (hup.continuousAt.mul continuousAt_const)

/- 2026-11-12: the former `mnt11_anchor : main_nonlinear_terminal_v11 := sorry`
   is gone.  The nine terminal-bank wires (`RRCWNSJ`, `JCYFMRP`, `TFITSKC`,
   `HIJQAHA`, `ARDBZYE`, `FYSSVEV`, `NWDGKXH`, `YOBIMPP`, `MIQMCSN`) now take
   `(hmn : main_nonlinear_terminal_v11)` as an explicit hypothesis; their
   consumers (`localconcl_wire_capstone_w1`/`w2`, `JEJTVGB_p16_discharged`)
   already have that hypothesis in scope and pass it down.  Cone sorry −1,
   zero new proof debt. -/

/- 2026-11-06: the former `p21_anchor : mainNonlinearTerminalV11_p21 := sorry`
   is gone.  After the `p21-anchor` DEF-FIX charter, `LocalAuto21` defines
   `mainNonlinearTerminalV11_p21 : Prop := main_nonlinear_terminal_v11`, so the
   wires' own `_hmn : main_nonlinear_terminal_v11` **is** the twin's hypothesis
   (definitional unfolding, no bridge needed).  `CUXVZOZ_discharged` and
   `CJBDXXN_discharged` below now pass `_hmn` directly. -/

/-! ## Discharges -/

/-- `LocalAuto1.YXIONXL1_concl` discharged by the proved LocalAuto12 twin
(verbatim twin). -/
theorem YXIONXL1_discharged :
    ∀ (s t : ScsV39), isScsV39 s → transferV39 s t → scsArrowV39 {s} {t} :=
  @YXIONXL1

/-- `LocalAuto1.EYYPQDW3_concl` discharged through the LocalAuto17 kit.
`EYYPQDW3_p17` would need an extra `s = 1 ∨ s = -1` antecedent (which its own
continuity kernel never uses): `mk_planar2` is affine-plus-cross3 in its `v2`
slot with an `s`-scalar that is *constant* in `v2`, so the continuity holds
for every `s` — re-derived here from the proved representation lemma. -/
theorem EYYPQDW3_discharged :
    ∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) v2 := by
  intro v0 v1 v2 x1 x2 x3 x5 x6 s _h1 _h2 _h3 _h5 _h6 _hnc _hx1 _hx2 _hx6 _hups
  rw [MK_PLANAR_V3_DEFOR_V2_FUN_p17 v0 v1 x1 x2 x3 x5 x6 s]
  simp only [v3DeforV2_p17]
  have hc : ContinuousAt
      (fun w : V3 => cross3 (v1 - v0) (cross3 (v1 - v0) (w - v0))) v2 :=
    (continuousAt_cross3_right_lc _ _).comp
      ((continuousAt_cross3_right_lc _ _).comp
        (continuousAt_id.sub continuousAt_const))
  refine ContinuousAt.add ?_ continuousAt_const
  refine ContinuousAt.add continuousAt_const ?_
  exact hc.const_smul (s / x1 * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6))

/-- `LocalAuto1.GSXRFWM_concl` discharged by the proved LocalAuto33 twin
(verbatim twin; modulo the wave's own sorried `GSXRFWM1_p33` input). -/
theorem GSXRFWM_discharged :
    ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → s.k = 4 → v ∈ MMsV39 s →
      scsGeneric v :=
  GSXRFWM_p33

/-- `LocalAuto1.AUEAHEH_concl` discharged by the proved LocalAuto33 twin
(verbatim; modulo the wave's sorried slice identity `SCS_4I1_SLICE_02_p33`). -/
theorem AUEAHEH_discharged :
    scsArrowV39 {scsStabDiagV39 scs4I1 0 2} {scs3M1} :=
  AUEAHEH_p33

/-- `LocalAuto1.ZNLLLDL_concl` discharged by the proved LocalAuto33 twin
(verbatim; modulo the wave's sorried `BB_4I3_IMP_4T4_p33` input). -/
theorem ZNLLLDL_discharged :
    scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scs4T4} :=
  ZNLLLDL_p33

/-- `LocalAuto1.VQFYMZY_concl` discharged by the LocalAuto33 twin modulo the
set-permutation shim (`{scs4M6', scs4T4} = {scs4T4, scs4M6'}`). -/
theorem VQFYMZY_discharged :
    scsArrowV39 {scs4I3} {scs4T4, scs4M6'} :=
  arrowSetRight VQFYMZY_p33 (by ext t; simp; tauto)

/-- `LocalAuto1.BNAWVNH_concl` discharged by the LocalAuto33 twin modulo the
set-permutation shim (`{scs4M6', scs3M1, scs3T4} = {scs3M1, scs3T4, scs4M6'}`). -/
theorem BNAWVNH_discharged :
    scsArrowV39 {scs4M2} {scs3M1, scs3T4, scs4M6'} :=
  arrowSetRight BNAWVNH_p33 (by ext t; simp; tauto)

/-- `LocalAuto1.RAWZDIB_concl` discharged by the LocalAuto33 twin modulo the
set-permutation shim (`{scs4M6', scs3T1, scs3T6'} = {scs3T1, scs3T6', scs4M6'}`). -/
theorem RAWZDIB_discharged :
    scsArrowV39 {scs4M3'} {scs3T1, scs3T6', scs4M6'} :=
  arrowSetRight RAWZDIB_p33 (by ext t; simp; tauto)

/-- `LocalAuto1.MFKLVDK_concl` discharged by the LocalAuto33 twin modulo the
set-permutation shim
(`{scs4M7, scs3T3, scs3M1, scs3T4} = {scs3M1, scs3T4, scs3T3, scs4M7}`). -/
theorem MFKLVDK_discharged :
    scsArrowV39 {scs4M4'} {scs3M1, scs3T4, scs3T3, scs4M7} :=
  arrowSetRight MFKLVDK_p33 (by ext t; simp; tauto)

/-- `LocalAuto1.RYPDIXT_concl` discharged by the LocalAuto33 twin modulo the
set-permutation shim (`{scs4M8, scs3T4} = {scs3T4, scs4M8}`). -/
theorem RYPDIXT_discharged :
    scsArrowV39 {scs4M5'} {scs3T4, scs4M8} :=
  arrowSetRight RYPDIXT_p33 (by ext t; simp; tauto)

/-- `LocalAuto1.YXIONXL3_concl` discharged by the LocalAuto12 twin
(`YXIONXL3`, now PROVED in-file via `PROP_EQU_IS_SCS` + `TRANS_MMS_SUBSET`;
verbatim twin). -/
theorem YXIONXL3_discharged : ∀ (s : ScsV39) (i : ℕ), isScsV39 s →
    scsArrowV39 {s} {scsPropEquV39 s i} :=
  @YXIONXL3

/-- `LocalAuto1.EYYPQDW_concl` discharged by the LocalAuto17 master
`EYYPQDW_p17` (fill wave 2026-09-19, via the proved Cayley-norm identities);
verbatim twin. -/
theorem EYYPQDW_discharged :
    ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 → s = 1 ∨ s = -1 →
      v3 = mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 s →
      Coplanar ({v0, v1, v2, v3} : Set V3) ∧
      x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧
      ∃ t : ℝ, 0 < t ∧ t • cross3 (v3 - v0) (v1 - v0) = s • cross3 (v1 - v0) (v2 - v0) :=
  @EYYPQDW_p17

/-- `LocalAuto1.EYYPQDW2_concl` discharged through the LocalAuto17 kit with a
sign-elimination shim. `EYYPQDW2_p17` needs an extra `s = 1 ∨ s = -1`
antecedent (absent from the registry concl); but `s` is a *constant* scalar
of the `x3`-slice, so the continuity holds for every `s` — re-derived here
from `MK_PLANAR_V3_DEFOR_V1_FUN_p17` + `continuousAt_sqrt_upsX_mid` (which
only consumes the registry hypothesis `0 < upsX x1 x3 x5`). -/
theorem EYYPQDW2_discharged :
    ∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) x3 := by
  intro v0 v1 v2 x1 x2 x3 x5 x6 s h1 _ _ _ _ _ _ _ _ _
  have hcore : ContinuousAt
      (fun x3 : ℝ => v3DeforV1_p17 s (v1 - v0) (v2 - v0) x1 x2 x5 x6 x3 + v0) x3 := by
    unfold v3DeforV1_p17
    refine ContinuousAt.add ?_ continuousAt_const
    have hq : Continuous fun q : ℝ => x1 + q - x5 := by continuity
    have hA : ContinuousAt
        (fun q : ℝ => ((x1 + q - x5) / (2 * x1)) • (v1 - v0 : V3)) x3 :=
      (hq.continuousAt.div
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ) * x1) x3)
        (by linarith : (2 : ℝ) * x1 ≠ 0)).smul
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (v1 - v0 : V3)) x3)
    have hB : ContinuousAt (fun q : ℝ =>
        ((s / x1) * Real.sqrt (upsX x1 q x5 / upsX x1 x2 x6)) •
          cross3 (v1 - v0) (cross3 (v1 - v0) (v2 - v0))) x3 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => s / x1) x3).mul
        continuousAt_sqrt_upsX_mid |>.smul
        (continuousAt_const : ContinuousAt (fun _ : ℝ =>
          cross3 (v1 - v0) (cross3 (v1 - v0) (v2 - v0))) x3)
    exact hA.add hB
  exact ContinuousAt.congr hcore
    (Filter.Eventually.of_forall fun q =>
      congrFun (MK_PLANAR_V3_DEFOR_V1_FUN_p17 v0 v1 v2 x1 x2 x5 x6 s).symm q)

/-- `LocalAuto1.unadorned_MMs_concl` discharged by the proved LocalAuto27
twin `unadorned_MMs_p27` (definitional: for an unadorned system the
str/lo/hi guards are `False`-vacuous; verbatim twin). -/
theorem unadorned_MMs_discharged :
    ∀ s : ScsV39, unadornedV39 s → MMsV39 s = BBprime2V39 s :=
  @unadorned_MMs_p27

/-- `LocalAuto1.HXHYTIJ_concl` discharged by the proved LocalAuto27 twin
`HXHYTIJ_p27` (verbatim twin). -/
theorem HXHYTIJ_discharged : ∀ (s : ScsV39) (vv ww : ℕ → V3), isScsV39 s →
    vv ∈ BBprime2V39 s → BBsV39 s ww →
    taustarV39 s vv < taustarV39 s ww ∨ BBindexV39 s vv ≤ BBindexV39 s ww :=
  @HXHYTIJ_p27

/-- `LocalAuto1.PQCSXWG2_concl` discharged by the proved LocalAuto11 twin
`PQCSXWG2_p11` (the registry's former (d)-blocker is gone: post the
2026-09-17 `deltaX5` dedup `mkSimplex1 = mkSimplex1_p11` — shim
`mkSimplex1_eq_p11` — and `Collinear3` is definitionally
`Collinear ℝ {·, ·, ·}`). -/
theorem PQCSXWG2_discharged : ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    ContinuousAt (fun q => mkSimplex1 v0 v1 v2 x1 x2 x3 x4 q x6) x5 := by
  intro v0 v1 v2 v3 x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 hnc hx1 hx2 hx6 hd _hv3
  have h := PQCSXWG2_p11 v0 v1 v2 x1 x2 x3 x4 x5 x6
    ⟨h1, h2, h3, h4, h5, h6, hnc, hx1, hx2, hx6, hd⟩
  simpa only [mkSimplex1_eq_p11] using h

/-! ## Assembly wiring (2026-09-21 skeleton wave): WIRE entries

Each entry applies its upstream twin directly; a twin that is still sorried
passes its `sorryAx` along the proof term (the debt graph), which is the
point of the assembly mode.  A twin whose interface consumes the terminal bank
takes it as an explicit `hmn` hypothesis supplied by the consumer.
(2026-11-06: `p21_anchor` is gone -- see the §anchor ERRATA at the top of this
file.  2026-11-12: `mnt11_anchor` is gone too -- the nine terminal-bank wires
take `(hmn : main_nonlinear_terminal_v11)`.) -/

/-- WIRE `LocalAuto1.XWITCCN_concl` <- LA36 master `XWITCCN` (verbatim twin;
still sorried — debt flows). -/
theorem XWITCCN_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅ :=
  XWITCCN

/-- WIRE `LocalAuto1.XWITCCN2_concl` <- `XWITCCN2_p27` (verbatim twin). -/
theorem XWITCCN2_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprime2V39 s ≠ ∅ :=
  XWITCCN2_p27

/-- WIRE `LocalAuto1.AYQJTMD_concl` <- `AYQJTMD_p27` (verbatim twin). -/
theorem AYQJTMD_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → MMsV39 s ≠ ∅ :=
  AYQJTMD_p27

/-- WIRE `LocalAuto1.EAPGLE_concl` <- `EAPGLE_p27` (verbatim twin). -/
theorem EAPGLE_discharged :
    (∀ s ∈ sInitListV39, MMsV39 s = ∅) → JEJTVGB_assume_v39 :=
  EAPGLE_p27

/-- WIRE `LocalAuto1.ZLZTHIC_concl` <- `ZLZTHIC_p14` (verbatim twin, named
hypotheses). -/
theorem ZLZTHIC_discharged :
    ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3),
      ConvexLocalFan V E FF →
      Generic V E →
      Deformation f V a b →
      (∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
        interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Generic ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E) :=
  @ZLZTHIC_p14

/-- WIRE `LocalAuto1.LKGRQUI_concl` <- `LKGRQUI_p27` (verbatim twin). -/
theorem LKGRQUI_discharged : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop),
    isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    scsArrowV39 {s} {s', s''} :=
  LKGRQUI_p27

/-- WIRE `LocalAuto1.FEKTYIY_concl` <- `FEKTYIY_p27` (verbatim twin). -/
theorem FEKTYIY_discharged : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → 3 < s.k →
    ¬Coplanar (({0} ∪ Set.range v : Set V3)) :=
  FEKTYIY_p27

/-- WIRE `LocalAuto1.AURSIPD_concl` <- `AURSIPD_p18` (verbatim twin). -/
theorem AURSIPD_discharged : ∀ (s : ScsV39) (v : ℕ → V3), 3 < s.k → isScsV39 s →
    scsGeneric v → v ∈ MMsV39 s →
    3 + {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ s.k :=
  AURSIPD_p18

/-- WIRE `LocalAuto1.PPBTYDQ_concl` <- `PPBTYDQ_p26` (verbatim twin). -/
theorem PPBTYDQ_discharged : ∀ (u v p : V3), ¬Collinear ℝ ({0, v, p} : Set V3) →
    ¬Collinear ℝ ({0, u, p} : Set V3) →
    arcV 0 u p + arcV 0 p v < Real.pi →
    ¬(0 ∈ convexHull ℝ ({u, v} : Set V3)) :=
  PPBTYDQ_p26

/-- WIRE `LocalAuto1.BKOSSGE_concl` <- `BKOSSGE_p16` (verbatim twin). -/
theorem BKOSSGE_discharged : scsArrowV39 {scs3M1} {scs3T1, scs3T5} :=
  BKOSSGE_p16

/-- WIRE `LocalAuto1.YRTAFYH_concl` <- `YRTAFYH_p17` (verbatim twin; the
giant case tree). -/
theorem YRTAFYH_discharged : ∀ (s : ScsV39) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → 3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j) :=
  @YRTAFYH_p17

/-! ### LA20 engine-sink lane (la20-engine-sink-w1, 2026-10-28): real-proof
supply for the two LA20 slicing-arrow leaves `AQICLXA`/`FZIOTEF` at the one
spine position that sees both the LA20 source systems and the LA27 engine
(`LocalAuto20` cannot import the engine: `LocalAuto24` imports `LocalAuto20`,
so an upstream import would cycle).  The two registry wires
`AQICLXA_discharged`/`FUNOUYH_discharged` are re-pointed from the sorried
LA20 twins to the bodies below: two `LKGRQUI_p27` instances over
`scsStabDiagV39 scs6I1` (the `(0,2)` slice with `d' = 0.103 -> 3M1` /
`d'' = 0.616 -> 5M1` and the `(0,3)` slice with `d' = d'' = 0.3789 -> 4M2`;
`dTame 6 = 0.712` beaten by `0.719` resp. `0.7578`, `bm = cstab < 4`,
`mkj = False`), four PSORT/FUNLIST half-table record bashes (9 + 25 + 16 + 16
cells, `wd_half_*` style) and the clean `YXIONXL3_discharged` half-arrow
rotations (`pe (pe s 1) (k - 1) = s` at `k = 3/4/5`).  All pieces private
(`l20es` prefix); the statement lines of both wires stay verbatim.  The
remaining axiom face of the two wires is the engine's own roots
(`QKNVMLB1_p35`, `SGTRNAF_p27`), which close on their own lanes — same
contract as the W-D `CNICGSF` supply above. -/

private theorem l20es_funlistV39_add_period (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ)
    (k j j' : ℕ) :
    funlistV39 data d k (k + j) (k + j') = funlistV39 data d k j j' := by
  unfold funlistV39 psort
  have h1 : (k + j) % k = j % k := by
    rw [Nat.add_comm k j]
    simpa using (Nat.add_mul_mod_self_left j 1 k)
  have h2 : (k + j') % k = j' % k := by
    rw [Nat.add_comm k j']
    simpa using (Nat.add_mul_mod_self_left j' 1 k)
  rw [h1, h2]

private theorem l20es_funlistV39_add_mul_period (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ)
    (k c j j' : ℕ) :
    funlistV39 data d k (k * c + j) (k * c + j') = funlistV39 data d k j j' := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show k * (c + 1) + j = k + (k * c + j) from by ring,
        show k * (c + 1) + j' = k + (k * c + j') from by ring,
        l20es_funlistV39_add_period, ih]

private theorem l20es_propEqu_propEqu_mkUnadorned (k : ℕ) (d : ℝ)
    (data1 : List ((ℕ × ℕ) × ℝ)) (d1 : ℝ) (data2 : List ((ℕ × ℕ) × ℝ)) (d2 : ℝ)
    (i m c : ℕ) (h : i + m = k * c) :
    scsPropEquV39 (scsPropEquV39
        (mkUnadornedV39 k d (funlistV39 data1 d1 k) (funlistV39 data2 d2 k)) i) m
      = mkUnadornedV39 k d (funlistV39 data1 d1 k) (funlistV39 data2 d2 k) := by
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals
    ext j j'
    simp only [scsPropEquV39, mkUnadornedV39]
    rw [show i + (m + j) = k * c + j from by omega,
        show i + (m + j') = k * c + j' from by omega]
    exact l20es_funlistV39_add_mul_period _ _ k c j j'

private theorem l20es_scsArrowV39_pair_union {a b c d : ScsV39}
    (h1 : scsArrowV39 {a} {b}) (h2 : scsArrowV39 {c} {d}) :
    scsArrowV39 {a, c} {b, d} := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with h | h
    · rw [h]; exact h1.1 b (by simp)
    · rw [h]; exact h2.1 d (by simp)
  · rcases h1.2 with h1e | ⟨s, hs, hne⟩
    · rcases h2.2 with h2e | ⟨t, ht, hne'⟩
      · left
        intro u hu
        rcases hu with h | h
        · rw [h]; exact h1e a (by simp)
        · rw [h]; exact h2e c (by simp)
      · exact Or.inr ⟨t, Or.inr (Set.mem_singleton_iff.mp ht), hne'⟩
    · exact Or.inr ⟨s, Or.inl (Set.mem_singleton_iff.mp hs), hne⟩

private theorem l20es_scsArrowV39_lift {a b b' : ScsV39} (h : scsArrowV39 {a} {b'})
    (heq : b' = b) : scsArrowV39 {a} {b} := by rw [← heq]; exact h

private theorem l20es_pair_eq02 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 2} ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
    rcases h0 with ha | ha <;> rcases h2 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem l20es_pair_eq03 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 3} ↔ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h3 : (3 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h3
    rcases h0 with ha | ha <;> rcases h3 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem l20es_pair_eq04 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 4} ↔ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h4 : (4 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h4
    rcases h0 with ha | ha <;> rcases h4 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem l20es_sing_ne02 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 2}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h2 : (2 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h2
  omega

private theorem l20es_sing_ne03 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 3}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h3 : (3 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h3
  omega

private theorem l20es_sing_ne04 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 4}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h4 : (4 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h4
  omega

/-! ## The four 6I1 half-table record bashes -/

private theorem l20es_half_6I1_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs6I1 0 2) 0 2 0.103 False =
      scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3M1, scs6I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq02, l20es_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq02, l20es_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq02, l20es_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq02, l20es_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem l20es_half_6I1_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs6I1 0 2) 2 0 0.616 False =
      scsPropEquV39 scs5M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs5M1, scs6I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi5 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hj5 : j % 5 < 5 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 5 = (i % 5 + 1) % 5 := by omega
    have e2 : (1 + j) % 5 = (j % 5 + 1) % 5 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    have hd : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rcases hd with h' | h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq04, l20es_sing_ne04,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi5 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hj5 : j % 5 < 5 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 5 = (i % 5 + 1) % 5 := by omega
    have e2 : (1 + j) % 5 = (j % 5 + 1) % 5 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    have hd : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rcases hd with h' | h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq04, l20es_sing_ne04,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi5 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hj5 : j % 5 < 5 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 5 = (i % 5 + 1) % 5 := by omega
    have e2 : (1 + j) % 5 = (j % 5 + 1) % 5 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    have hd : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rcases hd with h' | h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq04, l20es_sing_ne04,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi5 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hj5 : j % 5 < 5 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 5 = (i % 5 + 1) % 5 := by omega
    have e2 : (1 + j) % 5 = (j % 5 + 1) % 5 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    have hd : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rcases hd with h' | h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq04, l20es_sing_ne04,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 5, j % 5} : Set ℕ) = {0, 4} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem l20es_half_6I1_03_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs6I1 0 3) 0 3 0.3789 False =
      scsPropEquV39 scs4M2 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M2, scs6I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem l20es_half_6I1_03_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs6I1 0 3) 3 0 0.3789 False =
      scsPropEquV39 scs4M2 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M2, scs6I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, l20es_pair_eq03, l20es_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-! ## The two 6I1 slice bridges (LKGRQUI_p27 instances) -/

private theorem l20es_SLICE_6I1_02 :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 2}
      {scsPropEquV39 scs3M1 1, scsPropEquV39 scs5M1 1} := by
  have mkjF : (scsPropEquV39 scs3M1 1).J 0
      ((scsPropEquV39 scs3M1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs6I1 0 2)
      (scsPropEquV39 scs3M1 1) (scsPropEquV39 scs5M1 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨l20es_half_6I1_02_lo.symm, l20es_half_6I1_02_hi.symm⟩
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) < 0.9
      norm_num
    · show dTame 6 ≤ 0.103 + 0.616
      norm_num [dTame]
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs6I1 0 2) (scsPropEquV39 scs3M1 1)
    (scsPropEquV39 scs5M1 1) 0 2 0 0 True
    (STAB_6I1_SCS 0 2 SCS_DIAG_SCS_6I1_02).1 SCS_DIAG_SCS_6I1_02 hsl

private theorem l20es_SLICE_6I1_03 :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 3}
      {scsPropEquV39 scs4M2 1, scsPropEquV39 scs4M2 1} := by
  have mkjF : (scsPropEquV39 scs4M2 1).J 0
      ((scsPropEquV39 scs4M2 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs6I1 0 3)
      (scsPropEquV39 scs4M2 1) (scsPropEquV39 scs4M2 1) 0 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨l20es_half_6I1_03_lo.symm, l20es_half_6I1_03_hi.symm⟩
    · show (0.3789 : ℝ) < 0.9
      norm_num
    · show (0.3789 : ℝ) < 0.9
      norm_num
    · show dTame 6 ≤ 0.3789 + 0.3789
      norm_num [dTame]
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs6I1 0 3) (scsPropEquV39 scs4M2 1)
    (scsPropEquV39 scs4M2 1) 0 3 0 0 True
    (STAB_6I1_SCS 0 3 SCS_DIAG_SCS_6I1_03).1 SCS_DIAG_SCS_6I1_03 hsl

/-! ## The two leaf arrows (engine-sunk real bodies of the LA20 sorries) -/

/-- Engine-sunk real body of LA20 `AQICLXA` (hexagons.hl:1449): the
`(0,2)` slice bridge + the two `YXIONXL3_discharged` half-arrows
(`pe (pe scs3M1 1) 2 = scs3M1`, `pe (pe scs5M1 1) 4 = scs5M1`)
composed with `FZIOTEF_TRANS`.  Statement verbatim twin. -/
private theorem l20es_AQICLXA :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs3M1, scs5M1} := by
  have his1 : isScsV39 (scsPropEquV39 scs3M1 1) := l20es_SLICE_6I1_02.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs5M1 1) := l20es_SLICE_6I1_02.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs3M1 1) 2 = scs3M1 :=
    l20es_propEqu_propEqu_mkUnadorned 3 0.103
      [((0, 1), 2 * h0)] 2 [((0, 1), cstab)] (2 * h0) 1 2 1 (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs5M1 1) 4 = scs5M1 :=
    l20es_propEqu_propEqu_mkUnadorned 5 0.616
      [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
        ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2
      [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
        ((2, 4), 6)] (2 * h0) 1 4 1 (by norm_num)
  exact FZIOTEF_TRANS _ _ _ l20es_SLICE_6I1_02
    (l20es_scsArrowV39_pair_union
      (l20es_scsArrowV39_lift (YXIONXL3_discharged _ 2 his1) heq1)
      (l20es_scsArrowV39_lift (YXIONXL3_discharged _ 4 his2) heq2))

/-- Engine-sunk real body of LA20 `FZIOTEF` (hexagons.hl:1592): the
`(0,3)` slice bridge (both halves `4M2`) + the `YXIONXL3_discharged`
half-arrow (`pe (pe scs4M2 1) 3 = scs4M2`) composed with `FZIOTEF_TRANS`.
Statement verbatim twin. -/
private theorem l20es_FZIOTEF :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2} := by
  have his1 : isScsV39 (scsPropEquV39 scs4M2 1) := l20es_SLICE_6I1_03.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs4M2 1) 3 = scs4M2 :=
    l20es_propEqu_propEqu_mkUnadorned 4 0.3789
      [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1 (by norm_num)
  have hrot : scsArrowV39 {scsPropEquV39 scs4M2 1} {scs4M2} :=
    l20es_scsArrowV39_lift (YXIONXL3_discharged _ 3 his1) heq1
  have hleg : scsArrowV39 {scsPropEquV39 scs4M2 1, scsPropEquV39 scs4M2 1}
      ({scs4M2, scs4M2} : Set ScsV39) :=
    l20es_scsArrowV39_pair_union hrot hrot
  have hset : (({scs4M2, scs4M2} : Set ScsV39)) = {scs4M2} := by
    ext s
    simp
  rw [hset] at hleg
  exact FZIOTEF_TRANS _ _ _ l20es_SLICE_6I1_03 hleg

/-- WIRE (real proof, la20-engine-sink-w1) `LocalAuto1.FUNOUYH_concl` <- the
`LKGRQUI_p27` instance `l20es_SLICE_6I1_03` (LA27 engine over `scs6I1 0 3`,
`d' = d'' = 0.3789 -> 4M2`) + the clean `YXIONXL3_discharged` rotation
(`pe (pe scs4M2 1) 3 = scs4M2`), replacing the LA20 twin `FZIOTEF` (still
sorried; the LA20 leaf cannot import the engine - LA24 imports LA20).
Statement verbatim. -/
theorem FUNOUYH_discharged :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2} :=
  l20es_FZIOTEF

/-
  W-D lane (la35-access-wd1, 2026-10-28): LA35-series real-proof supply for
  the five CNICGSF slots of `JEJTVGB_p16_discharged`.  The LA18 twins
  `CNICGSF{1,2,3,5}_p18`/`CNICGSF4_p18` compose their `(p,q)`-slice arrows
  `SCS_*_SLICE_*_p18` (bare LA18 sorries, no upstream closure path) with the
  LA1 registry arrow `YXIONXL3_concl`.  Both roots are replaced here: the
  slice arrows are re-proved as `LKGRQUI_p27` instances (LA27's real-proof
  assembly over the LA35 engine `SCS_HALF_SLICE_IS_A_SCS_p35` /
  `SCS_SLICE_SYM_p35` / `QKNVMLB1_p35` / `QKNVMLB3_p35`; pm root
  `pmPlaneCrowding_p35` + the `SGTRNAF_p27` leg), and the rotations consume
  this file's clean `YXIONXL3_discharged`.  All pieces private; the half-slice
  record identities are PSORT/FUNLIST table bashes (HOL CNICGSF.hl route);
  `wd_isScs_stab`/`wd_csAdj_far` are copies of LA24's private
  `la24isScs_stab`/`la24csAdj_far` (deps public) and `wd_STAB_5I1_SCS` fills
  the one diag-stabilisation SCS lemma LA24 does not carry.
-/

private theorem wd_csAdj_far {a1 a2 : ℝ} {i j x y : ℕ} (hd : scsDiag 5 i j)
    (hxy : (i % 5 = x % 5 ∧ j % 5 = y % 5) ∨ (i % 5 = y % 5 ∧ j % 5 = x % 5)) :
    csAdj 5 a1 a2 x y = a2 := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [csAdj, ← h1, ← h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl
  · simp only [csAdj, ← h1, ← h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl

private theorem wd_isScs_stab (s : ScsV39) (i j : ℕ) (hd : scsDiag s.k i j)
    (hs : isScsV39 s)
    (hdom : ∀ u v, psort s.k (i, j) = psort s.k (u, v) → s.a u v ≤ cstab) :
    isScsV39 (scsStabDiagV39 s i j) := by
  have hk0 : s.k ≠ 0 := by have := hs.2.1; omega
  have hk2 : 1 < s.k := by have := hs.2.1; omega
  obtain ⟨hdd, hk1, hk6, -, -, -, -, hpa, -, -, hpb, -, hsym, hch, hdiag0, h2a, hb3,
    hbc, -, -, hcard⟩ := hs
  have hpb1 : ∀ u v, s.b (u + s.k) v = s.b u v := fun u v => (hpb u v).1
  have hpb2 : ∀ u v, s.b u (v + s.k) = s.b u v := fun u v => (hpb u v).2
  set b' : ℕ → ℕ → ℝ := fun x y =>
    if psort s.k (i, j) = psort s.k (x, y) then cstab else s.b x y with hb'def
  rw [show scsStabDiagV39 s i j = mkUnadornedV39 s.k s.d s.a b' from by
    simp only [scsStabDiagV39, mkUnadornedV39, hb'def]]
  simp only [isScsV39, mkUnadornedV39]
  have psort_add1 : ∀ u v : ℕ, psort s.k (u + s.k, v) = psort s.k (u, v) := by
    intro u v
    rw [(PSORT_MOD s.k (u + s.k) v hk0).symm, Nat.add_mod_right, PSORT_MOD s.k u v hk0]
  have psort_add2 : ∀ u v : ℕ, psort s.k (u, v + s.k) = psort s.k (u, v) := by
    intro u v
    rw [(PSORT_MOD s.k u (v + s.k) hk0).symm, Nat.add_mod_right, PSORT_MOD s.k u v hk0]
  have hb'edge : ∀ u, b' u (u + 1) = s.b u (u + 1) := by
    intro u
    simp only [hb'def]
    rw [if_neg (diag_not_edge_psort_p20 u hk2 hd)]
  have hsymB' : ∀ u v, b' u v = b' v u := by
    intro u v
    simp only [hb'def]
    by_cases hcls : psort s.k (i, j) = psort s.k (u, v)
    · rw [if_pos hcls, psort_swap_p20 s.k v u, if_pos hcls]
    · rw [if_neg hcls, psort_swap_p20 s.k v u, if_neg hcls]
      exact (hsym u v).2.2.2.1
  have hpb' : Periodic2 b' s.k := by
    intro u v
    refine ⟨?_, ?_⟩
    · show b' (u + s.k) v = b' u v
      simp only [hb'def]
      rw [psort_add1, hpb1 u v]
    · show b' u (v + s.k) = b' u v
      simp only [hb'def]
      rw [psort_add2, hpb2 u v]
  have hdomcase : ∀ u v, s.a u v ≤ b' u v := by
    intro u v
    by_cases hcls : psort s.k (i, j) = psort s.k (u, v)
    · simp only [hb'def, if_pos hcls]
      exact hdom u v hcls
    · simp only [hb'def, if_neg hcls]
      exact (hch u v).1.trans ((hch u v).2.1.trans (hch u v).2.2)
  refine ⟨hdd, hk1, hk6, periodic_empty s.k, periodic_empty s.k, periodic_empty s.k,
    periodic_empty s.k, hpa, hpa, hpb', hpb', fun _ _ => ⟨rfl, rfl⟩,
    fun u v => ⟨(hsym u v).1, (hsym u v).1, hsymB' u v, hsymB' u v, trivial⟩,
    fun u v => ⟨le_refl _, hdomcase u v, le_refl _⟩, hdiag0, h2a,
    fun u h3 => by rw [hb'edge u]; exact hb3 u h3,
    fun u h3 => by rw [hb'edge u]; exact hbc u h3,
    fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, ?_⟩
  simp only [hb'edge]
  exact hcard

/-- `STAB_5I1_SCS` (missing from LA24): diag-stabilisations of `scs5I1` are
SCS; the stab overrides the diag b-slot to `cstab` and the a-table far value
`2 * h0` is `≤ cstab` on the stabilised class. -/
private theorem wd_STAB_5I1_SCS (i j : ℕ) (hd : scsDiag scs5I1.k i j) :
    isScsV39 (scsStabDiagV39 scs5I1 i j) ∧ scsBasicV39 (scsStabDiagV39 scs5I1 i j) := by
  refine ⟨wd_isScs_stab scs5I1 i j hd SCS_5I1_IS_SCS ?_,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩
  intro u v hcls
  rw [show scs5I1.k = 5 from rfl] at hcls
  show csAdj 5 2 (2 * h0) u v ≤ cstab
  rw [wd_csAdj_far hd (psort_eq_cases_p20 hcls)]
  norm_num [h0, cstab]

/-! ## wd copies of the LA18 rotation kit (LA18-privates are not visible) -/

private theorem wd_funlistV39_add_period (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ)
    (k j j' : ℕ) :
    funlistV39 data d k (k + j) (k + j') = funlistV39 data d k j j' := by
  unfold funlistV39 psort
  have h1 : (k + j) % k = j % k := by
    rw [Nat.add_comm k j]
    simpa using (Nat.add_mul_mod_self_left j 1 k)
  have h2 : (k + j') % k = j' % k := by
    rw [Nat.add_comm k j']
    simpa using (Nat.add_mul_mod_self_left j' 1 k)
  rw [h1, h2]

private theorem wd_funlistV39_add_mul_period (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ)
    (k c j j' : ℕ) :
    funlistV39 data d k (k * c + j) (k * c + j') = funlistV39 data d k j j' := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show k * (c + 1) + j = k + (k * c + j) from by ring,
        show k * (c + 1) + j' = k + (k * c + j') from by ring,
        wd_funlistV39_add_period, ih]

private theorem wd_propEqu_propEqu_mkUnadorned (k : ℕ) (d : ℝ)
    (data1 : List ((ℕ × ℕ) × ℝ)) (d1 : ℝ) (data2 : List ((ℕ × ℕ) × ℝ)) (d2 : ℝ)
    (i m c : ℕ) (h : i + m = k * c) :
    scsPropEquV39 (scsPropEquV39
        (mkUnadornedV39 k d (funlistV39 data1 d1 k) (funlistV39 data2 d2 k)) i) m
      = mkUnadornedV39 k d (funlistV39 data1 d1 k) (funlistV39 data2 d2 k) := by
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals
    ext j j'
    simp only [scsPropEquV39, mkUnadornedV39]
    rw [show i + (m + j) = k * c + j from by omega,
        show i + (m + j') = k * c + j' from by omega]
    exact wd_funlistV39_add_mul_period _ _ k c j j'

private theorem wd_scsArrowV39_pair_union {a b c d : ScsV39}
    (h1 : scsArrowV39 {a} {b}) (h2 : scsArrowV39 {c} {d}) :
    scsArrowV39 {a, c} {b, d} := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with h | h
    · rw [h]; exact h1.1 b (by simp)
    · rw [h]; exact h2.1 d (by simp)
  · rcases h1.2 with h1e | ⟨s, hs, hne⟩
    · rcases h2.2 with h2e | ⟨t, ht, hne'⟩
      · left
        intro u hu
        rcases hu with h | h
        · rw [h]; exact h1e a (by simp)
        · rw [h]; exact h2e c (by simp)
      · exact Or.inr ⟨t, Or.inr (Set.mem_singleton_iff.mp ht), hne'⟩
    · exact Or.inr ⟨s, Or.inl (Set.mem_singleton_iff.mp hs), hne⟩

private theorem wd_scsArrowV39_lift {a b b' : ScsV39} (h : scsArrowV39 {a} {b'})
    (heq : b' = b) : scsArrowV39 {a} {b} := by rw [← heq]; exact h

private theorem wd_pair_eq02 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 2} ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
    rcases h0 with ha | ha <;> rcases h2 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem wd_pair_eq03 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 3} ↔ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h3 : (3 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h3
    rcases h0 with ha | ha <;> rcases h3 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem wd_sing_ne02 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 2}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h2 : (2 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h2
  omega

private theorem wd_sing_ne03 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 3}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h3 : (3 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h3
  omega

/-! ## The ten half-table record bashes -/

private theorem wd_half_5I1_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5I1 0 2) 0 2 0.103 False =
      scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3M1, scs5I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5I1_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5I1 0 2) 2 0 0.3789 False =
      scsPropEquV39 scs4M2 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M2, scs5I1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5I2_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5I2 0 2) 0 2 0.11 False =
      scsPropEquV39 scs3T1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T1, scs5I2]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5I2_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5I2 0 2) 2 0 0.513 False =
      scsPropEquV39 scs4M3' 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M3', scs5I2]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 0 2) 0 2 0.2759 False =
      scsPropEquV39 scs3T4 2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T4, scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 0 2) 2 0 0.3789 False =
      scsPropEquV39 scs4M2 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M2, scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_03_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 0 3) 0 3 0.513 False =
      scsPropEquV39 scs4M4' 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M4', scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_03_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 0 3) 3 0 0.103 False =
      scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3M1, scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_24_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 2 4) 2 4 0.103 False =
      scsPropEquV39 scs3M1 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3M1, scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq02, wd_sing_ne02, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem wd_half_5M1_24_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M1 2 4) 4 2 0.513 False =
      scsPropEquV39 scs4M5' 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M5', scs5M1]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [csAdj, funlistV39, psort, assocdV39, wd_pair_eq03, wd_sing_ne03, Set.mem_insert_iff,
        Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-! ## The five slice bridges (LKGRQUI_p27 instances) -/

private theorem SCS_5I1_SLICE_02_wd :
    scsArrowV39 {scsStabDiagV39 scs5I1 0 2}
      {scsPropEquV39 scs3M1 1, scsPropEquV39 scs4M2 1} := by
  have mkjF : (scsPropEquV39 scs3M1 1).J 0
      ((scsPropEquV39 scs3M1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5I1 0 2)
      (scsPropEquV39 scs3M1 1) (scsPropEquV39 scs4M2 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨wd_half_5I1_02_lo.symm, wd_half_5I1_02_hi.symm⟩
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.3789 : ℝ) < 0.9
      norm_num
    · show dTame 5 ≤ 0.103 + 0.3789
      norm_num [dTame]
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5I1 0 2) (scsPropEquV39 scs3M1 1)
    (scsPropEquV39 scs4M2 1) 0 2 0 0 True
    (wd_STAB_5I1_SCS 0 2 ⟨by decide, by decide, by decide⟩).1 ⟨by decide, by decide, by decide⟩ hsl

private theorem SCS_5I2_SLICE_02_wd :
    scsArrowV39 {scsStabDiagV39 scs5I2 0 2}
      {scsPropEquV39 scs3T1 1, scsPropEquV39 scs4M3' 1} := by
  have mkjF : (scsPropEquV39 scs3T1 1).J 0
      ((scsPropEquV39 scs3T1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5I2 0 2)
      (scsPropEquV39 scs3T1 1) (scsPropEquV39 scs4M3' 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨wd_half_5I2_02_lo.symm, wd_half_5I2_02_hi.symm⟩
    · show (0.11 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.11 + 0.513
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5I2 0 2) (scsPropEquV39 scs3T1 1)
    (scsPropEquV39 scs4M3' 1) 0 2 0 0 True
    (STAB_5I2_SCS 0 2 ⟨by decide, by decide, by decide⟩).1 ⟨by decide, by decide, by decide⟩ hsl

private theorem SCS_5M1_SLICE_02_wd :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 2}
      {scsPropEquV39 scs3T4 2, scsPropEquV39 scs4M2 1} := by
  have mkjF : (scsPropEquV39 scs3T4 2).J 0
      ((scsPropEquV39 scs3T4 2).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M1 0 2)
      (scsPropEquV39 scs3T4 2) (scsPropEquV39 scs4M2 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨wd_half_5M1_02_lo.symm, wd_half_5M1_02_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.3789 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.2759 + 0.3789
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M1 0 2) (scsPropEquV39 scs3T4 2)
    (scsPropEquV39 scs4M2 1) 0 2 0 0 True
    (STAB_5M1_SCS 0 2 ⟨by decide, by decide, by decide⟩).1 ⟨by decide, by decide, by decide⟩ hsl

private theorem SCS_5M1_SLICE_03_wd :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 3}
      {scsPropEquV39 scs4M4' 1, scsPropEquV39 scs3M1 1} := by
  have mkjF : (scsPropEquV39 scs4M4' 1).J 0
      ((scsPropEquV39 scs4M4' 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M1 0 3)
      (scsPropEquV39 scs4M4' 1) (scsPropEquV39 scs3M1 1) 0 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨wd_half_5M1_03_lo.symm, wd_half_5M1_03_hi.symm⟩
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.513 + 0.103
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M1 0 3) (scsPropEquV39 scs4M4' 1)
    (scsPropEquV39 scs3M1 1) 0 3 0 0 True
    (STAB_5M1_SCS 0 3 ⟨by decide, by decide, by decide⟩).1 ⟨by decide, by decide, by decide⟩ hsl

private theorem SCS_5M1_SLICE_24_wd :
    scsArrowV39 {scsStabDiagV39 scs5M1 2 4}
      {scsPropEquV39 scs3M1 1, scsPropEquV39 scs4M5' 1} := by
  have mkjF : (scsPropEquV39 scs3M1 1).J 0
      ((scsPropEquV39 scs3M1 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M1 2 4)
      (scsPropEquV39 scs3M1 1) (scsPropEquV39 scs4M5' 1) 2 4 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨wd_half_5M1_24_lo.symm, wd_half_5M1_24_hi.symm⟩
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.103 + 0.513
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M1 2 4) (scsPropEquV39 scs3M1 1)
    (scsPropEquV39 scs4M5' 1) 2 4 0 0 True
    (STAB_5M1_SCS 2 4 ⟨by decide, by decide, by decide⟩).1 ⟨by decide, by decide, by decide⟩ hsl

/-- WIRE (real proof, W-D 2026-10-28) `LocalAuto1.CNICGSF4_concl`: body
re-derived from the `LKGRQUI_p27` instance `SCS_5M1_SLICE_03_wd` (LA35 engine;
slice-arrow debt) + the clean `YXIONXL3_discharged` rotations, replacing the
LA18 twin `CNICGSF4_p18` whose debt was the bare LA18 sorry
`SCS_5M1_SLICE_03_p18` + the registry arrow `YXIONXL3_concl`.  Statement
verbatim. -/
theorem CNICGSF4_discharged :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 3} {scs4M4', scs3M1} := by
  have his1 : isScsV39 (scsPropEquV39 scs4M4' 1) := SCS_5M1_SLICE_03_wd.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs3M1 1) := SCS_5M1_SLICE_03_wd.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs4M4' 1) 3 = scs4M4' :=
    wd_propEqu_propEqu_mkUnadorned 4 0.513
      [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2
      [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1
      (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs3M1 1) 2 = scs3M1 :=
    wd_propEqu_propEqu_mkUnadorned 3 0.103
      [((0, 1), 2 * h0)] 2 [((0, 1), cstab)] (2 * h0) 1 2 1 (by norm_num)
  exact FZIOTEF_TRANS _ _ _ SCS_5M1_SLICE_03_wd
    (wd_scsArrowV39_pair_union
      (wd_scsArrowV39_lift (YXIONXL3_discharged _ 3 his1) heq1)
      (wd_scsArrowV39_lift (YXIONXL3_discharged _ 2 his2) heq2))

/-- WIRE (real proof, W-D 2026-10-28) `LocalAuto1.CNICGSF1_concl`: body
re-derived from the `LKGRQUI_p27` instance `SCS_5I1_SLICE_02_wd` + clean
`YXIONXL3_discharged` rotations + the target-set permutation shim
(`{scs3M1, scs4M2} = {scs4M2, scs3M1}`), replacing the LA18 twin's debt
(`SCS_5I1_SLICE_02_p18` bare sorry + `YXIONXL3_concl`).  Statement verbatim. -/
theorem CNICGSF1_discharged :
    scsArrowV39 {scsStabDiagV39 scs5I1 0 2} {scs4M2, scs3M1} := by
  have his1 : isScsV39 (scsPropEquV39 scs3M1 1) := SCS_5I1_SLICE_02_wd.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs4M2 1) := SCS_5I1_SLICE_02_wd.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs3M1 1) 2 = scs3M1 :=
    wd_propEqu_propEqu_mkUnadorned 3 0.103
      [((0, 1), 2 * h0)] 2 [((0, 1), cstab)] (2 * h0) 1 2 1 (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs4M2 1) 3 = scs4M2 :=
    wd_propEqu_propEqu_mkUnadorned 4 0.3789
      [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1 (by norm_num)
  exact arrowSetRight
    (FZIOTEF_TRANS _ _ _ SCS_5I1_SLICE_02_wd
      (wd_scsArrowV39_pair_union
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 2 his1) heq1)
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 3 his2) heq2)))
    (by ext t; simp; tauto)

/-- WIRE (real proof, W-D 2026-10-28) `LocalAuto1.CNICGSF2_concl`: body
re-derived from the `LKGRQUI_p27` instance `SCS_5I2_SLICE_02_wd` + clean
`YXIONXL3_discharged` rotations + the target-set permutation shim
(`{scs3T1, scs4M3'} = {scs4M3', scs3T1}`), replacing the LA18 twin's debt
(`SCS_5I2_SLICE_02_p18` bare sorry + `YXIONXL3_concl`).  Statement verbatim. -/
theorem CNICGSF2_discharged :
    scsArrowV39 {scsStabDiagV39 scs5I2 0 2} {scs4M3', scs3T1} := by
  have his1 : isScsV39 (scsPropEquV39 scs3T1 1) := SCS_5I2_SLICE_02_wd.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs4M3' 1) := SCS_5I2_SLICE_02_wd.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs3T1 1) 2 = scs3T1 := by
    rw [scs_3T1]
    exact wd_propEqu_propEqu_mkUnadorned 3 0.11
      [((0, 1), Real.sqrt 8)] 2 [((0, 1), cstab)] (2 * h0) 1 2 1 (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs4M3' 1) 3 = scs4M3' :=
    wd_propEqu_propEqu_mkUnadorned 4 0.513
      [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1 (by norm_num)
  exact arrowSetRight
    (FZIOTEF_TRANS _ _ _ SCS_5I2_SLICE_02_wd
      (wd_scsArrowV39_pair_union
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 2 his1) heq1)
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 3 his2) heq2)))
    (by ext t; simp; tauto)

/-- WIRE (real proof, W-D 2026-10-28) `LocalAuto1.CNICGSF3_concl`: body
re-derived from the `LKGRQUI_p27` instance `SCS_5M1_SLICE_02_wd` + clean
`YXIONXL3_discharged` rotations + the target-set permutation shim
(`{scs3T4, scs4M2} = {scs4M2, scs3T4}`), replacing the LA18 twin's debt
(`SCS_5M1_SLICE_02_p18` bare sorry + `YXIONXL3_concl`).  Statement verbatim. -/
theorem CNICGSF3_discharged :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 2} {scs4M2, scs3T4} := by
  have his1 : isScsV39 (scsPropEquV39 scs3T4 2) := SCS_5M1_SLICE_02_wd.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs4M2 1) := SCS_5M1_SLICE_02_wd.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs3T4 2) 1 = scs3T4 :=
    wd_propEqu_propEqu_mkUnadorned 3 0.2759
      [((0, 1), 2)] (2 * h0) [((0, 1), 2 * h0)] cstab 2 1 1 (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs4M2 1) 3 = scs4M2 :=
    wd_propEqu_propEqu_mkUnadorned 4 0.3789
      [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1 (by norm_num)
  exact arrowSetRight
    (FZIOTEF_TRANS _ _ _ SCS_5M1_SLICE_02_wd
      (wd_scsArrowV39_pair_union
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 1 his1) heq1)
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 3 his2) heq2)))
    (by ext t; simp; tauto)

/-- WIRE (real proof, W-D 2026-10-28) `LocalAuto1.CNICGSF5_concl`: body
re-derived from the `LKGRQUI_p27` instance `SCS_5M1_SLICE_24_wd` + clean
`YXIONXL3_discharged` rotations + the target-set permutation shim
(`{scs3M1, scs4M5'} = {scs4M5', scs3M1}`), replacing the LA18 twin's debt
(`SCS_5M1_SLICE_24_p18` bare sorry + `YXIONXL3_concl`).  Statement verbatim. -/
theorem CNICGSF5_discharged :
    scsArrowV39 {scsStabDiagV39 scs5M1 2 4} {scs4M5', scs3M1} := by
  have his1 : isScsV39 (scsPropEquV39 scs3M1 1) := SCS_5M1_SLICE_24_wd.1 _ (by simp)
  have his2 : isScsV39 (scsPropEquV39 scs4M5' 1) := SCS_5M1_SLICE_24_wd.1 _ (by simp)
  have heq1 : scsPropEquV39 (scsPropEquV39 scs3M1 1) 2 = scs3M1 :=
    wd_propEqu_propEqu_mkUnadorned 3 0.103
      [((0, 1), 2 * h0)] 2 [((0, 1), cstab)] (2 * h0) 1 2 1 (by norm_num)
  have heq2 : scsPropEquV39 (scsPropEquV39 scs4M5' 1) 3 = scs4M5' :=
    wd_propEqu_propEqu_mkUnadorned 4 0.513
      [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 1 3 1
      (by norm_num)
  exact arrowSetRight
    (FZIOTEF_TRANS _ _ _ SCS_5M1_SLICE_24_wd
      (wd_scsArrowV39_pair_union
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 2 his1) heq1)
        (wd_scsArrowV39_lift (YXIONXL3_discharged _ 3 his2) heq2)))
    (by ext t; simp; tauto)

/-- WIRE `LocalAuto1.JKQEWGV1_concl` <- `JKQEWGV1_p23` (shims: hypothesis
reorder `hs hBB hta hk` -> `hs hk hBB hta`; `(f '' univ)` -> `Set.range f`).
Twin still sorried — debt flows. -/
theorem JKQEWGV1_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    solLocal (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) < Real.pi := by
  intro s vv hs hBB hta hk
  simpa only [Set.image_univ] using JKQEWGV1_p23 s vv hs hk hBB hta

/-- WIRE `LocalAuto1.JKQEWGV2_concl` <- `JKQEWGV2_p23` (same two shims). -/
theorem JKQEWGV2_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    ¬Circular (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)}) := by
  intro s vv hs hBB hta hk
  simpa only [Set.image_univ] using JKQEWGV2_p23 s vv hs hk hBB hta

/-- WIRE `LocalAuto1.JKQEWGV3_concl` <- `JKQEWGV3_p23` (shims: hypothesis
reorder `hs hBB hta hl hk` -> `hs hBB hk hta hl`; `f '' univ` ->
`Set.range f`). -/
theorem JKQEWGV3_discharged : ∀ (s : ScsV39) (vv : ℕ → V3) (v w : V3),
    isScsV39 s → BBsV39 s vv → taustarV39 s vv < 0 →
    Lunar v w (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) → 3 < s.k →
    interiorAngle1 0 (Set.range fun i => (vv i, vv (i + 1))) v <
      Real.pi / 2 := by
  intro s vv v w hs hBB hta hl hk
  have hl' : Lunar v w (Set.range vv)
      ((fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ) := by
    rw [Set.image_univ]; exact hl
  simpa only [Set.image_univ] using JKQEWGV3_p23 s vv v w hs hBB hk hta hl'

/-- WIRE `LocalAuto1.UAGHHBM_concl` <- `UAGHHBM_p30` (shim: hypothesis
reorder `hs h1 h2 hk hij hJ hne hedge` -> `hs hij hJ h1 h2 hedge hk hne`;
`i % s.k ≠ j % s.k` is `¬(i % s.k = j % s.k)` definitionally and
`setOfList l` unfolds to `{x | x ∈ l}`). Twin still sorried — debt flows. -/
theorem UAGHHBM_discharged : ∀ (s : ScsV39) (i j : ℕ) (c : ℝ),
    isScsV39 s → s.a i j ≤ c → c ≤ s.b i j → 3 < s.k →
    ¬(i % s.k = j % s.k) → ¬s.J i j →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k → ¬(c = s.am i j)) →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k →
      2 < s.a i j ∨ 2 * h0 < s.b i j) →
    scsArrowV39 {s} (setOfList (subdivV39 s i j c)) :=
  fun s i j c hs h1 h2 hk hij hJ hne hedge =>
    UAGHHBM_p30 s i j c hs hij hJ h1 h2 hedge hk hne

/-- WIRE `LocalAuto1.ODXLSTCv2_concl` <- `ODXLSTCv2_p28` (shim: the twin
states `s.k = k` where the registry carries `k = s.k`).  Twin still
sorried — debt flows.  (The LA31 twin `ODXLSTCv2_p31` is anchored to the
LA31-local `ZLZTHIC_concl_p31`/`MHAEYJN_concl_p31` props and is not used.) -/
theorem ODXLSTCv2_discharged : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s → k = s.k → 3 < k →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, ¬(i % k = l % k) → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    False :=
  fun s k w l hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar =>
    ODXLSTCv2_p28 s k w l hs hmw hk.symm hk3 hdiag1 hnorm hlt hJ hlunar

/-- WIRE `LocalAuto1.IMJXPHRv2_concl` <- `IMJXPHRv2_p28` (shim: reorder
`hs hmw haz hk` -> `hk hs hmw haz`).  Twin still sorried — debt flows. -/
theorem IMJXPHRv2_discharged : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    k = s.k → 3 < k →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) :=
  fun s k w l hs hmw haz hk hk3 hnc haff hdiag1 hnorm hdiag2 hJ hlunar =>
    IMJXPHRv2_p28 s k w l hk.symm hs hmw haz hk3 hnc haff hdiag1 hnorm hdiag2
      hJ hlunar

/-- WIRE `LocalAuto1.NUXCOEAv2_concl` <- `NUXCOEAv2_p28` (shims: reorder
`hs hmw haz hnc haff hk hk3` -> `hk hk3 hs hmw haz hnc haff`; the twin's
`dist (w j) (w l) < s.b j l` is the registry's `s.a j l < s.b j l` under
`haj : s.a j l = dist (w j) (w l)`).  Twin still sorried — debt flows. -/
theorem NUXCOEAv2_discharged : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    k = s.k → 3 < k →
    (j % k = (l + 1) % k ∨ (j + 1) % k = l % k) →
    s.a j l = dist (w j) (w l) → s.a j l < s.b j l →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) :=
  fun s k w l j hs hmw haz hnc haff hk hk3 hj haj hlt hdiag1 hdiag2 hJ hlunar =>
    NUXCOEAv2_p28 s k w l j hk.symm hk3 hs hmw haz hnc haff hj haj
      (show dist (w j) (w l) < s.b j l by rw [← haj]; exact hlt)
      hdiag1 hdiag2 hJ hlunar

/-- WIRE `LocalAuto1.PQCSXWG1_concl` <- `PQCSXWG1_p11` (shim: the p11
statement is a `PQCSXWG1_concl_p11` Prop-def with the antecedent packed as
one conjunction, `Collinear3`/`mkSimplex1_p11`/`toLp ∘ crossProduct ∘ ofLp`
all definitionally the registry's forms — cf. `mkSimplex1_eq_p11`).  Twin
still sorried — debt flows. -/
theorem PQCSXWG1_discharged : ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
      0 < ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ)) := by
  intro v0 v1 v2 v3 x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 hnc hx1 hx2 hx6 hd hv3
  simpa only [mkSimplex1_eq_p11] using
    PQCSXWG1_p11 v0 v1 v2 v3 x1 x2 x3 x4 x5 x6
      ⟨h1, h2, h3, h4, h5, h6, hnc, hx1, hx2, hx6, hd, hv3⟩

/-- WIRE `LocalAuto1.MXQTIED_concl` <- `MXQTIED_p26` (shim: the twin states
`s'.d = s.d` where the registry carries `s.d = s'.d`).  Twin still sorried —
debt flows. -/
theorem MXQTIED_discharged : ∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → scsM s = scsM s' →
    s.k = s'.k → v ∈ MMsV39 s → BBsV39 s' v → s.d = s'.d →
    (∀ i, s'.a i (i + 1) = s.a i (i + 1)) →
    (∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j) → v ∈ MMsV39 s' :=
  fun s s' v hs hs' hb hb' hM hk hv hv' hd ha hab =>
    MXQTIED_p26 s s' v hs hs' hb hb' hM hk hd.symm hv hv' ha hab

/-- WIRE `LocalAuto1.AXJRPNC_concl` <- `AXJRPNC_p26` (shim: hypothesis swap
`hs hbasic hv hb hlunar` -> `hs hbasic hb hv hlunar`).  Twin still sorried —
debt flows. -/
theorem AXJRPNC_discharged : ∀ (s : ScsV39) (v : ℕ → V3) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → v ∈ MMsV39 s → (∀ i, s.b i (i + 1) ≤ cstab) →
    Lunar (v i) (v j) (Set.range v) (Set.range fun i => {v i, v (i + 1)}) →
    s.k = 6 ∧ v j = v (i + 3) :=
  fun s v i j hs hbasic hv hb hlunar =>
    AXJRPNC_p26 s v i j hs hbasic hb hv hlunar

/-- WIRE `LocalAuto1.RRCWNSJ_concl` <- `RRCWNSJ_p26` (shims: passed terminal-bank hypothesis `hmn`; hypothesis
reorder `hs hb hk3 hv` -> `hs hb hv hk3`).  Twin still sorried — debt
flows. -/
theorem RRCWNSJ_discharged (hmn : main_nonlinear_terminal_v11) : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    scsBasicV39 s → 3 < s.k → v ∈ MMsV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.b i (i + 1) ≤ cstab) → scsGeneric v :=
  fun s v hs hb hk3 hv hd4 hab hb1 =>
    RRCWNSJ_p26 hmn s v hs hb hv hk3 hd4 hab hb1

/-- WIRE `LocalAuto1.JCYFMRP_concl` <- `JCYFMRP_p27` (shims: passed terminal-bank hypothesis `hmn`; reorder moving `3 < s.k` forward).  Twin still sorried —
debt flows.  (The LA29 `_V2/_V3` siblings are variant forms with a
conjunction conclusion and an extra `a < b` row hypothesis — not needed.) -/
theorem JCYFMRP_discharged (hmn : main_nonlinear_terminal_v11) : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
    3 < s.k →
    (∀ i, s.a i (i + 1) = 2) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    ∃ i, dist (v i) (v (i + 1)) = 2 :=
  fun s v hs hv hgen hbasic hb4 hm1 hk3 hA hdiag =>
    JCYFMRP_p27 hmn s v hk3 hs hv hgen hbasic hb4 hm1 hA hdiag

/-- WIRE `LocalAuto1.TFITSKC_concl` <- `TFITSKC_p27` (shims: passed terminal-bank hypothesis `hmn`; hypothesis reorder; `le_of_eq` turns the registry's
`b (i+1) (i+2) = 2*h0` into the twin's `≤ 2*h0`).  Twin still sorried —
debt flows. -/
theorem TFITSKC_discharged (hmn : main_nonlinear_terminal_v11) : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    3 < s.k → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    s.a (i + 1) (i + 2) = 2 → s.b (i + 1) (i + 2) = 2 * h0 →
    dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → (s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) ∧
      4 * h0 < s.b i j) →
    2 < s.b i (i + 1) → s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) →
    dist (v (i + 1)) (v (i + 2)) = 2 :=
  fun s v i hs hk3 hv hgen hbasic hA hB hd hdiag h2 hlt =>
    TFITSKC_p27 hmn s v i hlt hk3 hs hv hgen hbasic hA (le_of_eq hB)
      hd h2 (fun j j' hdiag' =>
        ⟨(hdiag j j' hdiag').1.1, (hdiag j j' hdiag').1.2, (hdiag j j' hdiag').2⟩)

/-! ### LV program slot B materialization capstones (lane lv34-w1,
2026-11-04, after the leftover-mat-scout workorder LV3/LV4): the clean
top-level public LocalAuto13 exits (68) and LocalAuto9 exits
(68) that no e2e root reaches are re-exposed as TWO verbatim
conjunctions -- the sorried exits (LA13: 40 giants, LA9: 9 chapter
capstones) are excluded one-by-one per the workorder ("sorried 出口
排除"), their debt owners are the existing queues (LA13: LA1 registry
`YXIONXL2_concl` line + Local Fan queue; LA9: §2-1 GIANT W2 +
EJRCFJD_ALT2).  Measured by the scout on baseline I 1e139a28: clean
subset closures GROUP_SORRIED = 0 (probe2), representative axioms
standard-three (axprobe); expected cone yield at the lv-wire-w2 wiring
gate +209 / +180 (+389 pair), K_SORRIED 134 and K_AXIOM 624 unchanged.
This section is self-contained: pure insertion, zero import changes,
zero edits to existing content.  Each capstone carries a scoped
`set_option linter.unusedVariables false in`: the restated exit
statements keep their original (conclusion-unused) hypothesis binders
verbatim, and the linter would otherwise emit ~109 noise warnings per
compile in this file -- the option is statement- and axiom-neutral. -/

set_option linter.unusedVariables false in
/-- LocalAuto13 materialization capstone (LV program slot B, wave
lv34-w1, 2026-11-04; scout lane leftover-mat-scout §1-§3, generator
precedent la35-root-w1 `a8e35ccf`).  The 68 clean top-level public
LocalAuto13 theorem exits unreachable from every e2e root (probe1
SEED_PROBES: 68 clean + 40 sorried
exits excluded per the workorder -- the sorried half is not entered,
zero of its proof debt flows into this file; group closure of the clean
subset measured GROUP_SORRIED = 0, so K_SORRIED 134 and K_AXIOM 624 are
untouched). 3 of the 68 conjuncts are auto-generated equation/structure exits restated from the `#check @name` printer output (no verbatim source declaration exists).
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LocalAuto13 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied
verbatim and mechanically split at the binder/conclusion separator by
the generator gen_items.py), or the Lean `#check @name` printer dump
for the auto-generated items (logs/sigprobe_w1.out); semantic identity
is re-verified by the elaboration of the ⟨…⟩ assembly below (each
component must unify definitionally with its conjunct); the
per-conjunct comments carry each exit's LocalAuto13 declaration line and
file-local docstring HOL anchor.
Conjunct order: the seed-list order (seeds_clean.txt module block,
scout logs).  Body = the assembly of the exit constants -- zero new
proof obligations, zero new imports (LocalAuto13 is already imported
directly (:484)).
Wiring (Assembly consumption) is NOT part of this wave -- lane
lv-wire-w2 owns it; expected cone yield at the wiring gate: +209
(LA13) / +180 (LA9) per the scout BFS upper bound, +389 for the pair. -/
theorem la13_capstone_w1 :
    -- 1. Kepler.Text.BALL_ANNULUS_SYM_0_p13 (LocalAuto13:968; HOL `BALL_ANNULUS_SYM_0`)
    (∀ (v : V3),
          -v ∈ ballAnnulus ↔ v ∈ ballAnnulus
    ) ∧
    -- 2. Kepler.Text.CARD_EQUI_FF_SYM_0_p13 (LocalAuto13:1147; HOL `CARD_EQUI_FF_SYM_0`)
    (∀ (vv : ℕ → V3)
          (h : (Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ).Finite),
          Nat.card (Set.image (fun i : ℕ => (vv (i + 1), vv i)) Set.univ)
          = Nat.card (Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ)
    ) ∧
    -- 3. Kepler.Text.CARD_SYM_0_p13 (LocalAuto13:425; HOL `CARD_SYM_0`)
    (∀ {A : Set V3} (h : A.Finite),
          Nat.card (Set.image (fun x : V3 => -x) A) = Nat.card A
    ) ∧
    -- 4. Kepler.Text.COLLINEAR_POINT_SYM_0_p13 (LocalAuto13:1482; HOL `COLLINEAR_POINT_SYM_0`)
    (∀ {v1 w1 : V3} (h : ¬Collinear ℝ ({0, v1, w1} : Set V3)),
          ¬Collinear ℝ ({0, v1, -w1} : Set V3)
    ) ∧
    -- 5. Kepler.Text.COLLINEAR_SYM_0_p13 (LocalAuto13:506; HOL `COLLINEAR_SYM_0`)
    (∀ {e : Set V3} (h : Collinear ℝ e),
          Collinear ℝ (Set.image (fun x : V3 => -x) e)
    ) ∧
    -- 6. Kepler.Text.COMMUTATIVE_POINT_PAIR_0_p13 (LocalAuto13:1115; HOL `COMMUTATIVE_POINT_PAIR_0`)
    (∀ {a b : V3 × V3},
          (fun p : V3 × V3 => (-p.1, -p.2)) a = b ↔ a = (fun p : V3 × V3 => (-p.1, -p.2)) b
    ) ∧
    -- 7. Kepler.Text.DART_OF_HYP_VV_p13 (LocalAuto13:1035; HOL `DART_OF_HYP_VV`)
    (∀ (vv : ℕ → V3),
          dartsOfHypP13 (Set.image (fun i : ℕ => ({vv i, vv (i + 1)} : Set V3)) Set.univ)
            (Set.image vv Set.univ)
          = Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ
            ∪ Set.image (fun i : ℕ => (vv (i + 1), vv i)) Set.univ
    ) ∧
    -- 8. Kepler.Text.DIST_SYM_0_p13 (LocalAuto13:973; HOL `DIST_SYM_0`)
    (∀ (a b : V3),
          dist (-a) (-b) = dist a b
    ) ∧
    -- 9. Kepler.Text.DIST_SYM_0_p13._abel_1_1 (auto-generated exit, signature = probe printer output)
    (∀ (a b : V3), -a - -b = -(a - b)
    ) ∧
    -- 10. Kepler.Text.DUALNEG_PEROPP_BB_p13 (LocalAuto13:1378; HOL `DUALNEG_PEROPP_BB`)
    (∀ {s : ScsV39P13} {k : ℕ} (ww : ℕ → V3)
          (hk : s.k = k) (hbb : BBsV39P13 (scsOppV39P13 s) ww) (hk3 : ¬(k ≤ 3)),
          (fun i => -(peroppP13 (fun i => -(peroppP13 ww k i)) k i)) = ww
    ) ∧
    -- 11. Kepler.Text.DUAL_EXISTS_MOD0_p13 (LocalAuto13:1263; HOL `DUAL_EXISTS_MOD0`)
    (∀ {k b : ℕ} (hk : k ≠ 0),
          ∃ n : ℕ, (n * (k - 1)) % k = b % k
    ) ∧
    -- 12. Kepler.Text.DUAL_EXISTS_MOD_GE_p13 (LocalAuto13:1295; HOL `DUAL_EXISTS_MOD_GE`)
    (∀ {k a b : ℕ} (hk : k ≠ 0) (hge : b % k ≤ a % k),
          ∃ n : ℕ, (n * (k - 1) + a) % k = b % k
    ) ∧
    -- 13. Kepler.Text.DUAL_EXISTS_MOD_LE_p13 (LocalAuto13:1284; HOL `DUAL_EXISTS_MOD_LE`)
    (∀ {k a b : ℕ} (hk : k ≠ 0) (hle : a % k ≤ b % k),
          ∃ n : ℕ, (n * (k - 1) + a) % k = b % k
    ) ∧
    -- 14. Kepler.Text.DUAL_EXISTS_MOD_p13 (LocalAuto13:1306; HOL `DUAL_EXISTS_MOD`)
    (∀ {k a b : ℕ} (hk : k ≠ 0),
          ∃ n : ℕ, (n * (k - 1) + a) % k = b % k
    ) ∧
    -- 15. Kepler.Text.DUAL_NEG_PEROPP_p13 (LocalAuto13:1369; HOL `DUAL_NEG_PEROPP`)
    (∀ {k : ℕ} (ww : ℕ → V3) (hk : k ≠ 0)
          (hper : PeriodicP13 ww k),
          (fun i => -(peroppP13 (fun i => -(peroppP13 ww k i)) k i)) = ww
    ) ∧
    -- 16. Kepler.Text.DUAL_PEROPP2_p13 (LocalAuto13:1353; HOL `DUAL_PEROPP2`)
    (∀ {α : Sort u} {a : ℕ → ℕ → α} {k : ℕ} (hk : k ≠ 0)
          (hper : Periodic2P13 a k),
          peropp2P13 (peropp2P13 a k) k = a
    ) ∧
    -- 17. Kepler.Text.DUAL_PEROPP_p13 (LocalAuto13:1330; HOL `DUAL_PEROPP`)
    (∀ {α : Sort u} {a : ℕ → α} {k : ℕ} (hk : k ≠ 0)
          (hper : PeriodicP13 a k),
          peroppP13 (peroppP13 a k) k = a
    ) ∧
    -- 18. Kepler.Text.EE_SYM_0_p13 (LocalAuto13:1186; HOL `EE_SYM_0`)
    (∀ (vv : ℕ → V3) (a : V3),
          eeP13 (-a) (Set.image (fun i : ℕ => ({-(vv i), -(vv (i + 1))} : Set V3)) Set.univ)
          = Set.image (fun x : V3 => -x)
              (eeP13 a (Set.image (fun i : ℕ => ({vv i, vv (i + 1)} : Set V3)) Set.univ))
    ) ∧
    -- 19. Kepler.Text.ELEMENT2_SYM_0_p13 (LocalAuto13:430; HOL `ELEMENT2_SYM_0`)
    (∀ (a b : V3),
          ({-a, -b} : Set V3) = Set.image (fun x : V3 => -x) ({a, b} : Set V3)
    ) ∧
    -- 20. Kepler.Text.EQUI_FF_SYM_0_p13 (LocalAuto13:1132; HOL `EQUI_FF_SYM_0`)
    (∀ (vv : ℕ → V3) (x : V3 × V3),
          (x.2, x.1) ∈ Set.image (fun i : ℕ => (vv (i + 1), vv i)) Set.univ
          ↔ x ∈ Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ
    ) ∧
    -- 21. Kepler.Text.EQ_SET_PAIR_SYM_0_p13 (LocalAuto13:1096; HOL `EQ_SET_PAIR_SYM_0`)
    (∀ {A B : Set (V3 × V3)},
          Set.image (fun p : V3 × V3 => (-p.1, -p.2)) A
            = Set.image (fun p : V3 × V3 => (-p.1, -p.2)) B
          ↔ A = B
    ) ∧
    -- 22. Kepler.Text.FINITE_SYM_0_p13 (LocalAuto13:421; HOL `FINITE_SYM_0`)
    (∀ {A : Set V3} (h : A.Finite),
          (Set.image (fun x : V3 => -x) A).Finite
    ) ∧
    -- 23. Kepler.Text.FST_SND_EQ_PAIR_SYM_0_p13 (LocalAuto13:1127; HOL `FST_SND_EQ_PAIR_SYM_0`)
    (∀ (x : V3 × V3),
          (fun p : V3 × V3 => (-p.1, -p.2)) x = (-x.1, -x.2)
    ) ∧
    -- 24. Kepler.Text.FST_SND_PAIR_SYM_0_p13 (LocalAuto13:1090; HOL `FST_SND_PAIR_SYM_0`)
    (∀ (x : V3 × V3),
          ((fun p : V3 × V3 => (-p.1, -p.2)) x).1 = -x.1
          ∧ ((fun p : V3 × V3 => (-p.1, -p.2)) x).2 = -x.2
    ) ∧
    -- 25. Kepler.Text.FUN_COMMUTATIVE_p13 (LocalAuto13:1164; HOL `FUN_COMMUTATIVE`)
    (∀ {f g f1 : V3 × V3 → V3 × V3}
          (h : ∀ x, f (g x) = g (f1 x)),
          ∀ n x, f^[n] (g x) = g (f1^[n] x)
    ) ∧
    -- 26. Kepler.Text.GRAPH_SYM_0_p13 (LocalAuto13:444; HOL `GRAPH_SYM_0`, HOL `graph`)
    (∀ (vv : ℕ → V3)
          (h : Kepler.Text.Fan.Graph (Set.image (fun i : ℕ => {vv i, vv (i + 1)}) Set.univ)),
          Kepler.Text.Fan.Graph (Set.image (fun i : ℕ => {-(vv i), -(vv (i + 1))}) Set.univ)
    ) ∧
    -- 27. Kepler.Text.ID_PAIR_SYM_0_p13 (LocalAuto13:1064; HOL `ID_PAIR_SYM_0`)
    (∀ (A : Set (V3 × V3)),
          Set.image (fun p : V3 × V3 => (-p.1, -p.2))
            (Set.image (fun p : V3 × V3 => (-p.1, -p.2)) A)
          = A
    ) ∧
    -- 28. Kepler.Text.ID_SYM_0_p13 (LocalAuto13:1059; HOL `ID_SYM_0`)
    (∀ (x : V3 × V3),
          (fun p : V3 × V3 => (-p.1, -p.2)) ((fun p : V3 × V3 => (-p.1, -p.2)) x) = x
    ) ∧
    -- 29. Kepler.Text.IMAGE_E_SYM_0_p13 (LocalAuto13:491; HOL `IMAGE_E_SYM_0`)
    (∀ (vv : ℕ → V3) {e : Set V3}
          (h : e ∈ Set.image (fun i : ℕ => {-(vv i), -(vv (i + 1))}) Set.univ),
          Set.image (fun x : V3 => -x) e
          ∈ Set.image (fun i : ℕ => {vv i, vv (i + 1)}) Set.univ
    ) ∧
    -- 30. Kepler.Text.IMAGE_E_UNION_V_SYM_0_p13 (LocalAuto13:558; HOL `IMAGE_E_UNION_V_SYM_0`)
    (∀ (vv : ℕ → V3) {e : Set V3}
          (h : e ∈ Set.image (fun i : ℕ => {-(vv i), -(vv (i + 1))}) Set.univ
            ∪ Set.image (fun v : V3 => {v}) (Set.range fun i => -(vv i))),
          Set.image (fun x : V3 => -x) e
          ∈ Set.image (fun i : ℕ => {vv i, vv (i + 1)}) Set.univ
            ∪ Set.image (fun v : V3 => {v}) (Set.range vv)
    ) ∧
    -- 31. Kepler.Text.IMAGE_V_SYM_0_p13 (LocalAuto13:385; HOL `IMAGE_V_SYM_0`)
    (∀ (vv : ℕ → V3),
          Set.image (fun i : ℕ => -(vv i)) Set.univ
          = Set.image (fun x : V3 => -x) (Set.image vv Set.univ)
    ) ∧
    -- 32. Kepler.Text.INTER_SYM_0_p13 (LocalAuto13:578; HOL `INTER_SYM_0`)
    (∀ (e1 e2 : Set V3),
          Set.image (fun x : V3 => -x) (e1 ∩ e2)
          = Set.image (fun x : V3 => -x) e1 ∩ Set.image (fun x : V3 => -x) e2
    ) ∧
    -- 33. Kepler.Text.IN_EQ_PAIR_SYM_0_p13 (LocalAuto13:1072; HOL `IN_EQ_PAIR_SYM_0`)
    (∀ {a : V3 × V3} {A : Set (V3 × V3)},
          (fun p : V3 × V3 => (-p.1, -p.2)) a
            ∈ Set.image (fun p : V3 × V3 => (-p.1, -p.2)) A
          ↔ a ∈ A
    ) ∧
    -- 34. Kepler.Text.IN_PAIR_SYM_0_p13 (LocalAuto13:1053; HOL `IN_PAIR_SYM_0`)
    (∀ {a : V3 × V3} {A : Set (V3 × V3)} (h : a ∈ A),
          (fun p : V3 × V3 => (-p.1, -p.2)) a
          ∈ Set.image (fun p : V3 × V3 => (-p.1, -p.2)) A
    ) ∧
    -- 35. Kepler.Text.IN_SYM_0_p13 (LocalAuto13:371; HOL `IN_SYM_0`)
    (∀ {a : V3} {A : Set V3} (h : a ∈ A),
          -a ∈ Set.image (fun x : V3 => -x) A
    ) ∧
    -- 36. Kepler.Text.K_SCS_OPP_p13 (LocalAuto13:1327; HOL `K_SCS_OPP`)
    (∀ (s : ScsV39P13),
          (scsOppV39P13 s).k = s.k
    ) ∧
    -- 37. Kepler.Text.LINAER_SYM_0_p13 (LocalAuto13:573; HOL `LINAER_SYM_0`, HOL `linear f`)
    ((∀ x y : V3, -(x + y) = -x + -y) ∧ ∀ (c : ℝ) (x : V3), -(c • x) = c • -x
    ) ∧
    -- 38. Kepler.Text.MOD_SUC_MOD_p13 (LocalAuto13:623; HOL `MOD_SUC_MOD`)
    (∀ {k x : ℕ} (hk : 1 < k),
          (x % k + 1) % k = (x + 1) % k
    ) ∧
    -- 39. Kepler.Text.NOT_COLLINEAR_SYM_0_p13 (LocalAuto13:543; HOL `NOT_COLLINEAR_SYM_0`)
    (∀ {e : Set V3} (h : ¬Collinear ℝ e),
          ¬Collinear ℝ (Set.image (fun x : V3 => -x) e)
    ) ∧
    -- 40. Kepler.Text.NOT_SUBSET_EMPTY_SYM_0_p13 (LocalAuto13:479; HOL `NOT_SUBSET_EMPTY_SYM_0`)
    (∀ {A : Set V3} (h : ¬(A ⊆ ∅)),
          ¬(Set.image (fun x : V3 => -x) A ⊆ ∅)
    ) ∧
    -- 41. Kepler.Text.NO_IS_EAR_SCS_OPP_p13 (LocalAuto13:1319; HOL `NO_IS_EAR_SCS_OPP`)
    (∀ (s : ScsV39P13) (hk : ¬(s.k ≤ 3)),
          ¬(isEarV39P13 (scsOppV39P13 s))
    ) ∧
    -- 42. Kepler.Text.NO_IS_EAR_p13 (LocalAuto13:1313; HOL `NO_IS_EAR`)
    (∀ (s : ScsV39P13) (hk : ¬(s.k ≤ 3)),
          ¬(isEarV39P13 s)
    ) ∧
    -- 43. Kepler.Text.OPP_IMAGE_E_EQ_NEG_p13 (LocalAuto13:933; HOL `OPP_IMAGE_E_EQ_NEG`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image (fun i : ℕ =>
            ({-(vv (k - (i % k + 1))), -(vv (k - ((i + 1) % k + 1)))} : Set V3))
            Set.univ
          = Set.image (fun i : ℕ => ({-(vv i), -(vv (i + 1))} : Set V3)) Set.univ
    ) ∧
    -- 44. Kepler.Text.OPP_IMAGE_E_EQ_p13 (LocalAuto13:675; HOL `OPP_IMAGE_E_EQ`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image (fun i : ℕ => ({vv (k - (i % k + 1)), vv (k - ((i + 1) % k + 1))} : Set V3))
            Set.univ
          = Set.image (fun i : ℕ => ({vv i, vv (i + 1)} : Set V3)) Set.univ
    ) ∧
    -- 45. Kepler.Text.OPP_IMAGE_F_EQ2_NEG_p13 (LocalAuto13:956; HOL `OPP_IMAGE_F_EQ2_NEG`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image (fun i : ℕ =>
            (-(vv (k - (i % k + 1))), -(vv (k - ((i + 1) % k + 1))))) Set.univ
          = Set.image (fun i : ℕ => (-(vv (i + 1)), -(vv i))) Set.univ
    ) ∧
    -- 46. Kepler.Text.OPP_IMAGE_F_EQ2_p13 (LocalAuto13:826; HOL `OPP_IMAGE_F_EQ2`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image
            (fun i : ℕ => (vv (k - (i % k + 1)), vv (k - ((i + 1) % k + 1)))) Set.univ
          = Set.image (fun i : ℕ => (vv (i + 1), vv i)) Set.univ
    ) ∧
    -- 47. Kepler.Text.OPP_IMAGE_F_EQ_NEG_p13 (LocalAuto13:945; HOL `OPP_IMAGE_F_EQ_NEG`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image (fun i : ℕ =>
            (-(vv (k - ((i + 1) % k + 1))), -(vv (k - (i % k + 1))))) Set.univ
          = Set.image (fun i : ℕ => (-(vv i), -(vv (i + 1)))) Set.univ
    ) ∧
    -- 48. Kepler.Text.OPP_IMAGE_F_EQ_p13 (LocalAuto13:758; HOL `OPP_IMAGE_F_EQ`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : 1 < k),
          Set.image
            (fun i : ℕ => (vv (k - ((i + 1) % k + 1)), vv (k - (i % k + 1)))) Set.univ
          = Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ
    ) ∧
    -- 49. Kepler.Text.OPP_IMAGE_V_EQ_NEG_p13 (LocalAuto13:925; HOL `OPP_IMAGE_V_EQ_NEG`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : k ≠ 0),
          Set.image (fun i : ℕ => -(vv (k - (i % k + 1)))) Set.univ
          = Set.image (fun i : ℕ => -(vv i)) Set.univ
    ) ∧
    -- 50. Kepler.Text.OPP_IMAGE_V_EQ_p13 (LocalAuto13:606; HOL `OPP_IMAGE_V_EQ`)
    (∀ (vv : ℕ → V3) {k : ℕ} (hper : PeriodicP13 vv k)
          (hk : k ≠ 0),
          Set.image (fun i : ℕ => vv (k - (i % k + 1))) Set.univ
          = Set.image vv Set.univ
    ) ∧
    -- 51. Kepler.Text.OPP_SUC_MOD_p13 (LocalAuto13:593; HOL `OPP_SUC_MOD`)
    (∀ {k x : ℕ} (hk : k ≠ 0),
          k - ((k - (x % k + 1)) % k + 1) = x % k
    ) ∧
    -- 52. Kepler.Text.ORD_PAIRS_E_VV_p13 (LocalAuto13:993; HOL `ORD_PAIRS_E_VV`)
    (∀ (vv : ℕ → V3),
          ordPairsP13 (Set.image (fun i : ℕ => ({vv i, vv (i + 1)} : Set V3)) Set.univ)
          = Set.image (fun i : ℕ => (vv i, vv (i + 1))) Set.univ
            ∪ Set.image (fun i : ℕ => (vv (i + 1), vv i)) Set.univ
    ) ∧
    -- 53. Kepler.Text.PAIR_FUN_SYM_0_p13 (LocalAuto13:1046; HOL `PAIR_FUN_SYM_0`)
    (∀ (vv1 vv2 : ℕ → V3),
          Set.image (fun i : ℕ => (-(vv1 i), -(vv2 i))) Set.univ
          = Set.image (fun p : V3 × V3 => (-p.1, -p.2))
              (Set.image (fun i : ℕ => (vv1 i, vv2 i)) Set.univ)
    ) ∧
    -- 54. Kepler.Text.PERIODIC_PROPERTY_p13 (LocalAuto13:601; HOL `periodic`)
    (∀ {α : Sort u} {f : ℕ → α} {k : ℕ}
          (hper : PeriodicP13 f k) (hk : k ≠ 0) (j : ℕ),
          f (j % k) = f j
    ) ∧
    -- 55. Kepler.Text.POINT_IN_AFF_LT_SYM_0_p13 (LocalAuto13:1427; HOL `POINT_IN_AFF_LT_SYM_0`)
    (∀ {v1 w2 : V3}
          (hd : Disjoint ({0, v1} : Set V3) {w2}),
          -w2 ∈ affLt ({0, v1} : Set V3) {w2}
    ) ∧
    -- 56. Kepler.Text.REFL_SYM_0_p13 (LocalAuto13:486; HOL `REFL_SYM_0`)
    (∀ (A : Set V3),
          Set.image (fun x : V3 => -x) (Set.image (fun x : V3 => -x) A) = A
    ) ∧
    -- 57. Kepler.Text.SELF_PAIR_EMPTY_VV_p13 (LocalAuto13:1021; HOL `SELF_PAIR_EMPTY_VV`)
    (∀ (vv : ℕ → V3),
          selfPairsP13 (Set.image (fun i : ℕ => ({vv i, vv (i + 1)} : Set V3)) Set.univ)
            (Set.image vv Set.univ)
          = ∅
    ) ∧
    -- 58. Kepler.Text.SET_EQ_SYM_0_p13 (LocalAuto13:381; HOL `SET_EQ_SYM_0`)
    (∀ {A B : Set V3} (h : A = B),
          Set.image (fun x : V3 => -x) A = Set.image (fun x : V3 => -x) B
    ) ∧
    -- 59. Kepler.Text.SUBSET_SYM_0_p13 (LocalAuto13:376; HOL `SUBSET_SYM_0`)
    (∀ {A B : Set V3} (h : A ⊆ B),
          Set.image (fun x : V3 => -x) A ⊆ Set.image (fun x : V3 => -x) B
    ) ∧
    -- 60. Kepler.Text.SUC_MOD_EQ_MOD_SUC_p13 (LocalAuto13:630; HOL `SUC_MOD_EQ_MOD_SUC`)
    (∀ {k x : ℕ} (hk : 1 < k),
          (k - (x % k + 1)) % k = (k - ((x + 1) % k)) % k
    ) ∧
    -- 61. Kepler.Text.SUM_PAIR_SYM_0_p13 (LocalAuto13:1225; HOL `SUM_PAIR_SYM_0`)
    (∀ {s : Set (V3 × V3)} (f : V3 × V3 → ℝ),
          setSum (Set.image (fun p : V3 × V3 => (-p.1, -p.2)) s) f
          = setSum s (f ∘ (fun p : V3 × V3 => (-p.1, -p.2)))
    ) ∧
    -- 62. Kepler.Text.UNIONS_IMAGE_FAN_SYM_0_p13 (LocalAuto13:397; HOL `UNIONS_IMAGE_FAN_SYM_0`)
    (∀ (vv : ℕ → V3),
          ⋃₀ (Set.image (fun i : ℕ => {-(vv i), -(vv (i + 1))}) Set.univ)
          = Set.image (fun x : V3 => -x)
              (⋃₀ (Set.image (fun i : ℕ => {vv i, vv (i + 1)}) Set.univ))
    ) ∧
    -- 63. Kepler.Text.UNION_SYM_0_p13 (LocalAuto13:525; HOL `UNION_SYM_0`)
    (∀ (s e : Set V3),
          Set.image (fun x : V3 => -x) (s ∪ e)
          = Set.image (fun x : V3 => -x) s ∪ Set.image (fun x : V3 => -x) e
    ) ∧
    -- 64. Kepler.Text.VEC0_NOT_COLLINEAR_SYM_0_p13 (LocalAuto13:548; HOL `VEC0_NOT_COLLINEAR_SYM_0`)
    (∀ {e : Set V3}
          (h : ¬Collinear ℝ (({0} : Set V3) ∪ e)),
          ¬Collinear ℝ (({0} : Set V3) ∪ Set.image (fun x : V3 => -x) e)
    ) ∧
    -- 65. Kepler.Text.VEC0_SYM_0_p13 (LocalAuto13:531; HOL `VEC0_SYM_0`)
    (Set.image (fun x : V3 => -x) ({0} : Set V3) = ({0} : Set V3)
    ) ∧
    -- 66. Kepler.Text.VEC0_UNION_SYM_0_p13 (LocalAuto13:537; HOL `VEC0_UNION_SYM_0`)
    (∀ (e : Set V3),
          Set.image (fun x : V3 => -x) (({0} : Set V3) ∪ e)
          = ({0} : Set V3) ∪ Set.image (fun x : V3 => -x) e
    ) ∧
    -- 67. Kepler.Text.dartsOfHypP13.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (E : Set (Set V3)) (V : Set V3), dartsOfHypP13 E V = ordPairsP13 E ∪ selfPairsP13 E V
    ) ∧
    -- 68. Kepler.Text.eeP13.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (v : V3) (S : Set (Set V3)), eeP13 v S = {w | {v, w} ∈ S}
    ) :=
  ⟨BALL_ANNULUS_SYM_0_p13, CARD_EQUI_FF_SYM_0_p13, CARD_SYM_0_p13, COLLINEAR_POINT_SYM_0_p13,
      COLLINEAR_SYM_0_p13, COMMUTATIVE_POINT_PAIR_0_p13, DART_OF_HYP_VV_p13, DIST_SYM_0_p13,
      DIST_SYM_0_p13._abel_1_1, DUALNEG_PEROPP_BB_p13, DUAL_EXISTS_MOD0_p13,
      DUAL_EXISTS_MOD_GE_p13, DUAL_EXISTS_MOD_LE_p13, DUAL_EXISTS_MOD_p13, DUAL_NEG_PEROPP_p13,
      DUAL_PEROPP2_p13, DUAL_PEROPP_p13, EE_SYM_0_p13, ELEMENT2_SYM_0_p13, EQUI_FF_SYM_0_p13,
      EQ_SET_PAIR_SYM_0_p13, FINITE_SYM_0_p13, FST_SND_EQ_PAIR_SYM_0_p13, FST_SND_PAIR_SYM_0_p13,
      FUN_COMMUTATIVE_p13, GRAPH_SYM_0_p13, ID_PAIR_SYM_0_p13, ID_SYM_0_p13, IMAGE_E_SYM_0_p13,
      IMAGE_E_UNION_V_SYM_0_p13, IMAGE_V_SYM_0_p13, INTER_SYM_0_p13, IN_EQ_PAIR_SYM_0_p13,
      IN_PAIR_SYM_0_p13, IN_SYM_0_p13, K_SCS_OPP_p13, LINAER_SYM_0_p13, MOD_SUC_MOD_p13,
      NOT_COLLINEAR_SYM_0_p13, NOT_SUBSET_EMPTY_SYM_0_p13, NO_IS_EAR_SCS_OPP_p13, NO_IS_EAR_p13,
      OPP_IMAGE_E_EQ_NEG_p13, OPP_IMAGE_E_EQ_p13, OPP_IMAGE_F_EQ2_NEG_p13, OPP_IMAGE_F_EQ2_p13,
      OPP_IMAGE_F_EQ_NEG_p13, OPP_IMAGE_F_EQ_p13, OPP_IMAGE_V_EQ_NEG_p13, OPP_IMAGE_V_EQ_p13,
      OPP_SUC_MOD_p13, ORD_PAIRS_E_VV_p13, PAIR_FUN_SYM_0_p13, PERIODIC_PROPERTY_p13,
      POINT_IN_AFF_LT_SYM_0_p13, REFL_SYM_0_p13, SELF_PAIR_EMPTY_VV_p13, SET_EQ_SYM_0_p13,
      @SUBSET_SYM_0_p13, SUC_MOD_EQ_MOD_SUC_p13, SUM_PAIR_SYM_0_p13, UNIONS_IMAGE_FAN_SYM_0_p13,
      UNION_SYM_0_p13, VEC0_NOT_COLLINEAR_SYM_0_p13, VEC0_SYM_0_p13, VEC0_UNION_SYM_0_p13,
      dartsOfHypP13.eq_1, eeP13.eq_1⟩

set_option linter.unusedVariables false in
/-- LocalAuto9 materialization capstone (LV program slot B, wave
lv34-w1, 2026-11-04; scout lane leftover-mat-scout §1-§3, generator
precedent la35-root-w1 `a8e35ccf`).  The 68 clean top-level public
LocalAuto9 theorem exits unreachable from every e2e root (probe1
SEED_PROBES: 68 clean + 9 sorried
exits excluded per the workorder -- the sorried half is not entered,
zero of its proof debt flows into this file; group closure of the clean
subset measured GROUP_SORRIED = 0, so K_SORRIED 134 and K_AXIOM 624 are
untouched). 12 of the 68 conjuncts are auto-generated equation/structure exits restated from the `#check @name` printer output (no verbatim source declaration exists).
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LocalAuto9 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied
verbatim and mechanically split at the binder/conclusion separator by
the generator gen_items.py), or the Lean `#check @name` printer dump
for the auto-generated items (logs/sigprobe_w1.out); semantic identity
is re-verified by the elaboration of the ⟨…⟩ assembly below (each
component must unify definitionally with its conjunct); the
per-conjunct comments carry each exit's LocalAuto9 declaration line and
file-local docstring HOL anchor.
Conjunct order: the seed-list order (seeds_clean.txt module block,
scout logs).  Body = the assembly of the exit constants -- zero new
proof obligations, zero new imports (LocalAuto9 is already imported
transitively via LocalAuto23 (:494 → LocalAuto23:111)).
Wiring (Assembly consumption) is NOT part of this wave -- lane
lv-wire-w2 owns it; expected cone yield at the wiring gate: +209
(LA13) / +180 (LA9) per the scout BFS upper bound, +389 for the pair. -/
theorem la9_capstone_w1 :
    -- 1. Kepler.Text.AFF_GE_2_2_p9 (LocalAuto9:2455; HOL `AFF_GE_2_2`)
    (∀ (x u v w : V3) (hd : Disjoint ({x, u} : Set V3) {v, w}),
          affGe {x, u} {v, w} =
          {y | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
            y = t1 • x + t2 • u + t3 • v + t4 • w}
    ) ∧
    -- 2. Kepler.Text.AFF_GE_3_1_p9 (LocalAuto9:2206; HOL `AFF_GE_3_1`)
    (∀ (x v u w : V3) (hd : Disjoint ({x, v, u} : Set V3) {w}),
          affGe {x, v, u} {w} =
          {y | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
            y = t1 • x + t2 • v + t3 • u + t4 • w}
    ) ∧
    -- 3. Kepler.Text.AFF_GE_3_1_p9._abel_1_4 (auto-generated exit, signature = probe printer output)
    (∀ (x v u w : V3) (f : V3 → ℝ),
          f x • x + (f v • v + (f u • u + f w • w)) = f x • x + f v • v + f u • u + f w • w
    ) ∧
    -- 4. Kepler.Text.AFF_GE_3_1_p9._abel_1_6 (auto-generated exit, signature = probe printer output)
    (∀ (x v u w : V3) (t1 t2 t3 t4 : ℝ),
          t1 • x + t2 • v + t3 • u + t4 • w = t1 • x + (t2 • v + (t3 • u + t4 • w))
    ) ∧
    -- 5. Kepler.Text.AFF_GE_EQ_AFF_GE_UNION_p9 (LocalAuto9:2990; HOL `AFF_GE_EQ_AFF_GE_UNION`)
    (∀ (x v u v1 : V3)
          (h1 : Disjoint ({x} : Set V3) {v, u})
          (h2 : Disjoint ({x} : Set V3) {v, v1})
          (h3 : Disjoint ({x} : Set V3) {v1, u})
          (h4 : v1 ∈ affGt {x} {v, u}),
          affGe {x} {v, u} = affGe {x} {v, v1} ∪ affGe {x} {v1, u}
    ) ∧
    -- 6. Kepler.Text.AFF_GE_SUBSET_AFF_GE_UNION_p9 (LocalAuto9:2919; HOL `AFF_GE_SUBSET_AFF_GE_UNION`)
    (∀ (x v u v1 : V3)
          (h1 : Disjoint ({x} : Set V3) {v, u})
          (h2 : Disjoint ({x} : Set V3) {v, v1})
          (h3 : Disjoint ({x} : Set V3) {v1, u})
          (h4 : v1 ∈ affGt {x} {v, u}),
          affGe {x} {v, u} ⊆ affGe {x} {v, v1} ∪ affGe {x} {v1, u}
    ) ∧
    -- 7. Kepler.Text.AFF_GT_SUBSET_WEDGE_IMP_VERTEX_p9 (LocalAuto9:2116; HOL `AFF_GT_SUBSET_WEDGE_IMP_VERTEX`)
    (∀ (x v w y z : V3)
          (h1 : ¬ Collinear ℝ ({x, v, w} : Set V3))
          (h2 : ¬ Collinear ℝ ({x, v, y} : Set V3))
          (h3 : ¬ Collinear ℝ ({x, v, z} : Set V3))
          (h4 : affGt {x} {v, w} ⊆ wedge x v y z),
          w ∈ wedge x v y z
    ) ∧
    -- 8. Kepler.Text.AFF_LT_1_1_p9 (LocalAuto9:1744; HOL `AFF_LT_1_1`)
    (∀ (x w : V3) (hxw : x ≠ w),
          affLt {x} {w} =
          {y | ∃ t1 t2 : ℝ, t2 < 0 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • w}
    ) ∧
    -- 9. Kepler.Text.AZIM_PI_WEDGE_CROSS_DOT_p9 (LocalAuto9:2070; HOL `AZIM_PI_WEDGE_CROSS_DOT`)
    (∀ (u v w ww : V3) (h : azim u v w ww = Real.pi),
          wedge u v w ww = {x | 0 < dot3_p9 (cross3_p9 (v - u) (w - u)) (x - u)}
    ) ∧
    -- 10. Kepler.Text.AZIM_PI_WEDGE_SIN_p9 (LocalAuto9:1894; HOL `AZIM_PI_WEDGE_SIN`)
    (∀ (u v w ww : V3) (h : azim u v w ww = Real.pi),
          wedge u v w ww = {x | 0 < Real.sin (azim u v w x)}
    ) ∧
    -- 11. Kepler.Text.BOUNDED_TRI_SY_p9 (LocalAuto9:3359; HOL `BOUNDED_TRI_SY`)
    (∀ {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Finset (Finset ℕ)} {f : ℕ → ℕ} (_h : triStable_p9 k d s a b J f),
          Bornology.IsBounded (BSY1body_p9 k a b)
    ) ∧
    -- 12. Kepler.Text.BSY1body_p9.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (k : ℕ) (a b : ℕ → ℕ → ℝ),
          BSY1body_p9 k a b =
            {l |
              (∀ (j : Fin k), vecmatsV3_p4 l j ∈ ballAnnulus) ∧
                ∀ (i j : ℕ),
                  1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i j ≤ ‖rowV3_p9 l i - rowV3_p9 l j‖ ∧ ‖rowV3_p9 l i - rowV3_p9 l j‖ ≤ b i j}
    ) ∧
    -- 13. Kepler.Text.CARD_VERTEX_GE_3_LOCAL_FAN_p9 (LocalAuto9:1468; HOL `CARD_VERTEX_GE_3_LOCAL_FAN`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (h : convexLocalFan_p2 V E FF),
          3 ≤ V.ncard
    ) ∧
    -- 14. Kepler.Text.CLOSED_TRI_SY_p9 (LocalAuto9:3297; HOL `CLOSED_TRI_SY`)
    (∀ {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Finset (Finset ℕ)} {f : ℕ → ℕ} (_h : triStable_p9 k d s a b J f),
          IsClosed (BSY1body_p9 k a b)
    ) ∧
    -- 15. Kepler.Text.COMPACT_TRI_STABLE_p9 (LocalAuto9:3408; HOL `COMPACT_TRI_STABLE`)
    (∀ {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Finset (Finset ℕ)} {f : ℕ → ℕ} (h : triStable_p9 k d s a b J f),
          IsCompact (BSY1body_p9 k a b)
    ) ∧
    -- 16. Kepler.Text.CONDITION_INANGLE_CROSS_DOT_p9 (LocalAuto9:2136; HOL `CONDITION_INANGLE_CROSS_DOT`)
    (∀ (x v w y z : V3)
          (h1 : affGt {x} {v, w} ⊆ wedge x v y z)
          (h2 : ¬ Collinear ℝ ({x, v, w} : Set V3))
          (h3 : ¬ Collinear ℝ ({x, v, y} : Set V3))
          (h4 : ¬ Collinear ℝ ({x, v, z} : Set V3))
          (h5 : azim x v y z < Real.pi),
          0 < dot3_p9 (cross3_p9 (v - x) (y - x)) (w - x) ∧
          0 < dot3_p9 (cross3_p9 (v - x) (w - x)) (z - x)
    ) ∧
    -- 17. Kepler.Text.CONTINUOUS_ON_D_FUN_p9 (LocalAuto9:513; HOL `CONTINUOUS_ON_D_FUN`)
    (∀ (s : StableSyP9) (m : ℕ),
          ContinuousOn (fun l : FinVec m 3 => dFun_p9 s l) (B_SY1_p9 m s.a_sy s.b_sy)
    ) ∧
    -- 18. Kepler.Text.CONTINUOUS_ON_ROW_p9 (LocalAuto9:502; HOL `CONTINUOUS_ON_ROW`)
    (∀ {m : ℕ} (i : ℕ) (S : Set (FinVec m 3)),
          ContinuousOn (fun l : FinVec m 3 => rowV3_p9 l i) S
    ) ∧
    -- 19. Kepler.Text.CONTINUOUS_ON_TAU_STAR_p9 (LocalAuto9:1242; HOL `CONTINUOUS_ON_TAU_STAR`)
    (∀ (s : StableSyP9) {m : ℕ}
          (hm : StableSysHyp_p9 s m),
          ContinuousOn (fun l : FinVec m 3 => tauStar_p9 s l)
          (B_SY1_p9 m s.a_sy s.b_sy)
    ) ∧
    -- 20. Kepler.Text.CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9 (LocalAuto9:1525; HOL `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (h : convexLocalFan_p2 V E FF),
          ∀ v ∈ V, interiorAngle1_p2 0 FF v =
          azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
    ) ∧
    -- 21. Kepler.Text.EAR_STABLE_SYSTEM_p9 (LocalAuto9:372; HOL `EAR_STABLE_SYSTEM`)
    (stableSystem_p9 3 0.11 (Finset.Icc 0 2)
          (aEar0_p9 {{1, 2}}) (bEar0_p9 {{1, 2}})
          {{1, 2}} (fun i => (1 + i) % 3)
    ) ∧
    -- 22. Kepler.Text.EAR_TRI_STABLE_SYSTEM_p9 (LocalAuto9:3270; HOL `EAR_TRI_STABLE_SYSTEM`)
    (triStable_p9 3 0.11 (Finset.Icc 0 2) (aEar0_p9 {{1, 2}}) (bEar0_p9 {{1, 2}})
          {{1, 2}} (fun i => (1 + i) % 3)
    ) ∧
    -- 23. Kepler.Text.FINITE_J1_SY_p9 (LocalAuto9:498; HOL `FINITE_J1_SY`)
    (∀ (s : StableSyP9),
          (J1_SY_p9 s : Set (ℕ × ℕ)).Finite
    ) ∧
    -- 24. Kepler.Text.FINITE_J_SY_p9 (LocalAuto9:494; HOL `FINITE_J_SY`)
    (∀ (s : StableSyP9),
          (s.J_SY : Set (Finset ℕ)).Finite
    ) ∧
    -- 25. Kepler.Text.INDEX_J1_SY_p9 (LocalAuto9:507; HOL `INDEX_J1_SY`)
    (∀ (s : StableSyP9) {x : ℕ × ℕ} (hx : x ∈ J1_SY_p9 s),
          1 ≤ x.1 ∧ x.1 ≤ s.k_sy
    ) ∧
    -- 26. Kepler.Text.IN_V_IMP_AZIM_LESS_PI (LocalAuto9:1378; HOL `IN_V_IMP_AZIM_LESS_PI`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (h : convexLocalFan_p2 V E FF) (v : V3) (hv : v ∈ V),
          ∀ w ∈ V, azim 0 v (rhoNode1_p2 FF v) w ≤ Real.pi
    ) ∧
    -- 27. Kepler.Text.MOD_EQ_MOD1_p9 (LocalAuto9:131; HOL `MOD_EQ_MOD1`)
    (∀ {x1 x2 y n : ℕ} (_hn : n ≠ 0)
          (h : (y + x1) % n = (y + x2) % n) (_hle : x2 ≤ x1),
          x1 % n = x2 % n
    ) ∧
    -- 28. Kepler.Text.MOD_EQ_MOD_p9 (LocalAuto9:140; HOL `MOD_EQ_MOD`)
    (∀ {x1 x2 y n : ℕ} (hn : n ≠ 0)
          (h : (y + x1) % n = (y + x2) % n),
          x1 % n = x2 % n
    ) ∧
    -- 29. Kepler.Text.ORDER_p9 (LocalAuto9:3026; HOL `ORDER`)
    (∀ {α : Type*} (f : α → α) (x y : α) (n : ℕ)
          (h : f^[n] x = y) (hmin : ∀ i, 0 < i → i < n → ¬(f^[i] x = y)),
          f^[order_p9 f x y] x = y ∧
          ∀ i, 0 < i → i < order_p9 f x y → ¬(f^[i] x = y)
    ) ∧
    -- 30. Kepler.Text.PROPERTIES_GENERIC_LOCAL_FAN_p9 (LocalAuto9:1821; HOL `PROPERTIES_GENERIC_LOCAL_FAN`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (h : localFan_p2 V E FF) (hv0 : ∀ v0 ∈ V, True)
          (hg : generic_p2 V E) (v0 : V3) (hv0V : v0 ∈ V),
          ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3)
    ) ∧
    -- 31. Kepler.Text.REP_VERTEX_3_LOCAL_FAN_p9 (LocalAuto9:1494; HOL `REP_VERTEX_3_LOCAL_FAN`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (hcard : V.ncard = 3) (h : convexLocalFan_p2 V E FF),
          ∃ v : V3, V = {v, rhoNode1_p2 FF v, rhoNode1_p2 FF (rhoNode1_p2 FF v)} ∧
          v ≠ rhoNode1_p2 FF v ∧
          rhoNode1_p2 FF v ≠ rhoNode1_p2 FF (rhoNode1_p2 FF v) ∧
          rhoNode1_p2 FF (rhoNode1_p2 FF v) ≠ v
    ) ∧
    -- 32. Kepler.Text.SEQUENTIALLY_DIVH_p9 (LocalAuto9:667; HOL `SEQUENTIALLY_DIVH`, HOL `LIM_*`)
    (∀ (f g h : ℕ → V3) (a b c : V3)
          (hf : Filter.Tendsto f Filter.atTop (nhds a))
          (hg : Filter.Tendsto g Filter.atTop (nhds b))
          (hh : Filter.Tendsto h Filter.atTop (nhds c))
          (_hab : ¬ Collinear ℝ ({0, a, b} : Set V3))
          (_hac : ¬ Collinear ℝ ({0, a, c} : Set V3))
          (_hn : ∀ n : ℕ, ¬ Collinear ℝ ({0, f n, g n} : Set V3) ∧
            ¬ Collinear ℝ ({0, f n, h n} : Set V3)),
          Filter.Tendsto (fun n => dihV 0 (f n) (g n) (h n)) Filter.atTop
          (nhds (dihV 0 a b c))
    ) ∧
    -- 33. Kepler.Text.SOL_LOCAL_FAN_POS_CASE3_p9 (LocalAuto9:1571; HOL `SOL_LOCAL_FAN_POS_CASE3`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (h : convexLocalFan_p2 V E FF) (hcard : V.ncard = 3),
          0 ≤ solLocal_p9 E FF
    ) ∧
    -- 34. Kepler.Text.TriSyP9.prop (auto-generated exit, signature = probe printer output)
    (∀ (self : TriSyP9), triStable_p9 self.k_ts self.d_ts self.I_TS self.a_ts self.b_ts self.J_TS self.f_ts
    ) ∧
    -- 35. Kepler.Text.UNIQUE_ORDER_p9 (LocalAuto9:3036; HOL `UNIQUE_ORDER`)
    (∀ {α : Type*} (f : α → α) (x y : α) (n : ℕ)
          (h : f^[n] x = y) (hmin : ∀ i, 0 < i → i < n → ¬(f^[i] x = y))
          (hxy : ¬(x = y)),
          order_p9 f x y = n
    ) ∧
    -- 36. Kepler.Text.aEar0_p9.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (J : Finset (Finset ℕ)) (i j : ℕ),
          aEar0_p9 J i j = if i % 3 = j % 3 then 0 else if {i % 3, j % 3} ∈ J then √8 else 2
    ) ∧
    -- 37. Kepler.Text.aEar0_p9_mod (LocalAuto9:183; no HOL anchor line in file docstring)
    (∀ (J : Finset (Finset ℕ)) (i j : ℕ),
          aEar0_p9 J i (j % 3) = aEar0_p9 J i j
    ) ∧
    -- 38. Kepler.Text.aff_ge_subset3_aff_ge_p9 (LocalAuto9:2977; HOL `aff_ge_subset3_aff_ge`)
    (∀ (x v u v1 : V3)
          (h1 : Disjoint ({x} : Set V3) {v, u})
          (h2 : Disjoint ({x} : Set V3) {v, v1})
          (h3 : v1 ∈ affGt {x} {v, u}),
          affGe {x} {v, v1} ⊆ affGe {x} {v, u}
    ) ∧
    -- 39. Kepler.Text.bEar0_p9.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (J : Finset (Finset ℕ)) (i j : ℕ),
          bEar0_p9 J i j = if i % 3 = j % 3 then 0 else if {i % 3, j % 3} ∈ J then cstab_p4 else 2 * h0
    ) ∧
    -- 40. Kepler.Text.bEar0_p9_mod (LocalAuto9:284; no HOL anchor line in file docstring)
    (∀ (J : Finset (Finset ℕ)) (i j : ℕ),
          bEar0_p9 J i (j % 3) = bEar0_p9 J i j
    ) ∧
    -- 41. Kepler.Text.bsy1body_rows_p9 (LocalAuto9:3403; no HOL anchor line in file docstring)
    (∀ {k : ℕ} {a b : ℕ → ℕ → ℝ} {l : FinVec k 3}
          (hl : l ∈ BSY1body_p9 k a b),
          ∀ j : Fin k, vecmatsV3_p4 l j ∈ ballAnnulus
    ) ∧
    -- 42. Kepler.Text.cross3_p9.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (u w : V3), cross3_p9 u w = WithLp.toLp 2 ((crossProduct u.ofLp) w.ofLp)
    ) ∧
    -- 43. Kepler.Text.dot3_p9.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ (u w : V3), dot3_p9 u w = u.ofLp ⬝ᵥ w.ofLp
    ) ∧
    -- 44. Kepler.Text.earJ_mem_p9 (LocalAuto9:192; HOL `{{1,2}}`)
    (∀ {e : Finset ℕ}
          (h : e ∈ ({({1, 2} : Finset ℕ)} : Finset (Finset ℕ))),
          e = ({1, 2} : Finset ℕ)
    ) ∧
    -- 45. Kepler.Text.ear_J_p9 (LocalAuto9:347; no HOL anchor line in file docstring)
    (∀ i j : ℕ, ({i, j} : Finset ℕ) ∈
          ({({1, 2} : Finset ℕ)} : Finset (Finset ℕ)) →
            aEar0_p9 {{1, 2}} i j = Real.sqrt 8 ∧ bEar0_p9 {{1, 2}} i j = cstab_p4
    ) ∧
    -- 46. Kepler.Text.ear_card_p9 (LocalAuto9:307; no HOL anchor line in file docstring)
    (({({1, 2} : Finset ℕ)} : Finset (Finset ℕ)).card + 3 ≤ 6
    ) ∧
    -- 47. Kepler.Text.ear_closed_p9 (LocalAuto9:212; no HOL anchor line in file docstring)
    (∀ x ∈ (Finset.Icc 0 2 : Finset ℕ), (1 + x) % 3 ∈ Finset.Icc 0 2
    ) ∧
    -- 48. Kepler.Text.ear_diag_lt_p9 (LocalAuto9:3242; no HOL anchor line in file docstring)
    (∀ i ∈ (Finset.Icc 0 2 : Finset ℕ),
          aEar0_p9 {{1, 2}} i i = 0 ∧ bEar0_p9 {{1, 2}} i ((1 + i) % 3) < 4
    ) ∧
    -- 49. Kepler.Text.ear_diag_p9 (LocalAuto9:322; no HOL anchor line in file docstring)
    (∀ i ∈ (Finset.Icc 0 2 : Finset ℕ),
          aEar0_p9 {{1, 2}} i i = 0 ∧
            bEar0_p9 {{1, 2}} i ((1 + i) % 3) ≤ cstab_p4
    ) ∧
    -- 50. Kepler.Text.ear_ge2_p9 (LocalAuto9:311; no HOL anchor line in file docstring)
    (∀ i ∈ (Finset.Icc 0 2 : Finset ℕ), ∀ j ∈ Finset.Icc 0 2,
          i ≠ j → 2 ≤ aEar0_p9 {{1, 2}} i j
    ) ∧
    -- 51. Kepler.Text.ear_inj_p9 (LocalAuto9:218; no HOL anchor line in file docstring)
    (∀ x₁ ∈ (Finset.Icc 0 2 : Finset ℕ), ∀ x₂ ∈ Finset.Icc 0 2,
          (1 + x₁) % 3 = (1 + x₂) % 3 → x₁ = x₂
    ) ∧
    -- 52. Kepler.Text.ear_nofix1_p9 (LocalAuto9:225; no HOL anchor line in file docstring)
    (∀ x ∈ (Finset.Icc 0 2 : Finset ℕ), (1 + x) % 3 ≠ x
    ) ∧
    -- 53. Kepler.Text.ear_nofix2_p9 (LocalAuto9:231; no HOL anchor line in file docstring)
    (∀ x ∈ (Finset.Icc 0 2 : Finset ℕ),
          (fun i => (1 + i) % 3)^[2] x ≠ x
    ) ∧
    -- 54. Kepler.Text.ear_num_p9 (LocalAuto9:199; no HOL anchor line in file docstring)
    (Real.sqrt 8 ≤ cstab_p4 ∧ (2:ℝ) ≤ 2 * h0 ∧ 2 * h0 ≤ cstab_p4 ∧
          (2:ℝ) ≤ Real.sqrt 8
    ) ∧
    -- 55. Kepler.Text.ear_period_ab_p9 (LocalAuto9:291; no HOL anchor line in file docstring)
    (∀ (i j : ℕ),
          aEar0_p9 {{1, 2}} i j = aEar0_p9 {{1, 2}} i ((fun n => (1 + n) % 3)^[3] j) ∧
          bEar0_p9 {{1, 2}} i j = bEar0_p9 {{1, 2}} i ((fun n => (1 + n) % 3)^[3] j)
    ) ∧
    -- 56. Kepler.Text.ear_period_p9 (LocalAuto9:239; no HOL anchor line in file docstring)
    (∀ x ∈ (Finset.Icc 0 2 : Finset ℕ),
          (fun i => (1 + i) % 3)^[3] x = x
    ) ∧
    -- 57. Kepler.Text.ear_subset_p9 (LocalAuto9:298; no HOL anchor line in file docstring)
    (({({1, 2} : Finset ℕ)} : Finset (Finset ℕ)) ⊆
          (Finset.Icc 0 2).image (fun i => ({i, (1 + i) % 3} : Finset ℕ))
    ) ∧
    -- 58. Kepler.Text.ear_sym_p9 (LocalAuto9:247; no HOL anchor line in file docstring)
    (∀ (i j : ℕ),
          aEar0_p9 {{1, 2}} i j = aEar0_p9 {{1, 2}} j i ∧
          bEar0_p9 {{1, 2}} i j = bEar0_p9 {{1, 2}} j i ∧
          aEar0_p9 {{1, 2}} i j ≤ bEar0_p9 {{1, 2}} i j
    ) ∧
    -- 59. Kepler.Text.exist_stable_system_p9 (LocalAuto9:451; HOL `exist_stable_system`)
    (∃ (k : ℕ) (d : ℝ) (s : Finset ℕ) (a b : ℕ → ℕ → ℝ)
          (J : Finset (Finset ℕ)), ∃ f : ℕ → ℕ, stableSystem_p9 k d s a b J f
    ) ∧
    -- 60. Kepler.Text.exist_tri_stable_p9 (LocalAuto9:3276; HOL `exist_tri_stable`)
    (∃ (k : ℕ) (d : ℝ) (s : Finset ℕ) (a b : ℕ → ℕ → ℝ)
          (J : Finset (Finset ℕ)), ∃ f : ℕ → ℕ, triStable_p9 k d s a b J f
    ) ∧
    -- 61. Kepler.Text.inter_aff_ge_3_1_is_aff_ge_2_2_p9 (LocalAuto9:2681; HOL `inter_aff_ge_3_1_is_aff_ge_2_2`)
    (∀ (x v u w : V3)
          (h : ¬ Coplanar ℝ ({x, v, u, w} : Set V3)),
          affGe {x, v, u} {w} ∩ affGe {x, u, w} {v} = affGe {x, u} {v, w}
    ) ∧
    -- 62. Kepler.Text.inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_3 (auto-generated exit, signature = probe printer output)
    (∀ (x v u w : V3) (a' b' c' d' : ℝ),
          a' • x + b' • u + c' • w + d' • v = a' • x + b' • u + d' • v + c' • w
    ) ∧
    -- 63. Kepler.Text.inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_5 (auto-generated exit, signature = probe printer output)
    (∀ (x v u w : V3) (t1 t2 t3 t4 : ℝ),
          t1 • x + t2 • u + t3 • v + t4 • w = t1 • x + t3 • v + t2 • u + t4 • w
    ) ∧
    -- 64. Kepler.Text.inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_6 (auto-generated exit, signature = probe printer output)
    (∀ (x v u w : V3) (t1 t2 t3 t4 : ℝ),
          t1 • x + t2 • u + t3 • v + t4 • w = t1 • x + t2 • u + t4 • w + t3 • v
    ) ∧
    -- 65. Kepler.Text.iter3_ear_p9 (LocalAuto9:178; no HOL anchor line in file docstring)
    (∀ (j : ℕ),
          (fun i => (1 + i) % 3)^[3] j = j % 3
    ) ∧
    -- 66. Kepler.Text.nkezLemma1_p9 (LocalAuto9:3057; HOL `lemma1`)
    (∀ (A : Prop),
          ¬A ∨ A
    ) ∧
    -- 67. Kepler.Text.nkezLemma_p9 (LocalAuto9:2778; HOL `lemma`)
    (∀ (A : Prop),
          A ∨ ¬A
    ) ∧
    -- 68. Kepler.Text.vecmatsV3_p4.eq_1 (auto-generated exit, signature = probe printer output)
    (∀ {m : ℕ} (l : FinVec m 3) (j : Fin m), vecmatsV3_p4 l j = WithLp.toLp 2 (vecmats_p4 l j)
    ) :=
  ⟨AFF_GE_2_2_p9, AFF_GE_3_1_p9, AFF_GE_3_1_p9._abel_1_4, AFF_GE_3_1_p9._abel_1_6,
      AFF_GE_EQ_AFF_GE_UNION_p9, @AFF_GE_SUBSET_AFF_GE_UNION_p9,
      AFF_GT_SUBSET_WEDGE_IMP_VERTEX_p9, AFF_LT_1_1_p9, @AZIM_PI_WEDGE_CROSS_DOT_p9,
      AZIM_PI_WEDGE_SIN_p9, BOUNDED_TRI_SY_p9, BSY1body_p9.eq_1, CARD_VERTEX_GE_3_LOCAL_FAN_p9,
      CLOSED_TRI_SY_p9, COMPACT_TRI_STABLE_p9, CONDITION_INANGLE_CROSS_DOT_p9,
      CONTINUOUS_ON_D_FUN_p9, CONTINUOUS_ON_ROW_p9, CONTINUOUS_ON_TAU_STAR_p9,
      CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p9, EAR_STABLE_SYSTEM_p9, EAR_TRI_STABLE_SYSTEM_p9,
      FINITE_J1_SY_p9, FINITE_J_SY_p9, INDEX_J1_SY_p9, IN_V_IMP_AZIM_LESS_PI, MOD_EQ_MOD1_p9,
      MOD_EQ_MOD_p9, ORDER_p9, PROPERTIES_GENERIC_LOCAL_FAN_p9, REP_VERTEX_3_LOCAL_FAN_p9,
      SEQUENTIALLY_DIVH_p9, SOL_LOCAL_FAN_POS_CASE3_p9, TriSyP9.prop, UNIQUE_ORDER_p9,
      aEar0_p9.eq_1, aEar0_p9_mod, @aff_ge_subset3_aff_ge_p9, bEar0_p9.eq_1, bEar0_p9_mod,
      bsy1body_rows_p9, cross3_p9.eq_1, dot3_p9.eq_1, earJ_mem_p9, ear_J_p9, ear_card_p9,
      ear_closed_p9, ear_diag_lt_p9, ear_diag_p9, ear_ge2_p9, ear_inj_p9, ear_nofix1_p9,
      ear_nofix2_p9, ear_num_p9, ear_period_ab_p9, ear_period_p9, @ear_subset_p9, ear_sym_p9,
      exist_stable_system_p9, exist_tri_stable_p9, inter_aff_ge_3_1_is_aff_ge_2_2_p9,
      inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_3, inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_5,
      inter_aff_ge_3_1_is_aff_ge_2_2_p9._abel_1_6, iter3_ear_p9, nkezLemma1_p9, nkezLemma_p9,
      vecmatsV3_p4.eq_1⟩

#print axioms la13_capstone_w1
#print axioms la9_capstone_w1

/-- WIRE (real proof, la20-engine-sink-w1) `LocalAuto1.AQICLXA_concl` <- the
`LKGRQUI_p27` instance `l20es_SLICE_6I1_02` (LA27 engine over `scs6I1 0 2`;
`d' = 0.103 -> 3M1`, `d'' = 0.616 -> 5M1`) + the clean `YXIONXL3_discharged`
rotations + the target-set permutation shim (`{scs3M1, scs5M1} =
{scs5M1, scs3M1}`), replacing the LA20 twin `AQICLXA` (still sorried; the
LA20 leaf cannot import the engine - LA24 imports LA20).  Statement verbatim. -/
theorem AQICLXA_discharged :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs5M1, scs3M1} :=
  arrowSetRight l20es_AQICLXA (by ext t; simp; tauto)

/-- WIRE `LocalAuto1.HIJQAHA_concl` <- `HIJQAHA_p29` (shims: passed terminal-bank hypothesis `hmn`; target-set permutation — same ten systems, re-ordered).
Twin still sorried — debt flows. -/
theorem HIJQAHA_discharged (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs5M2} {scs3T1, scs3T4, scs4M6', scs4M7, scs4M8, scs5T1,
      scsStabDiagV39 scs5I2 0 2, scsStabDiagV39 scs5M1 0 2,
      scsStabDiagV39 scs5M1 0 3, scsStabDiagV39 scs5M1 2 4} :=
  arrowSetRight (HIJQAHA_p29 hmn) (by ext t; simp; tauto)

/-- WIRE `LocalAuto1.ARDBZYE_concl` <- PROVED `ARDBZYE_p33` through the
passed terminal-bank hypothesis `hmn` (verbatim modulo the hypothesis). -/
theorem ARDBZYE_discharged (hmn : main_nonlinear_terminal_v11) : scsArrowV39 {scs4I2} {scs4T1, scs4T2} :=
  ARDBZYE_p33 hmn

/-- WIRE `LocalAuto1.FYSSVEV_concl` <- PROVED `FYSSVEV_p33` through the
passed terminal-bank hypothesis `hmn` (verbatim modulo the hypothesis). -/
theorem FYSSVEV_discharged (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4I1} {scs4I2, scsStabDiagV39 scs4I1 0 2} :=
  FYSSVEV_p33 hmn

/-- WIRE `LocalAuto1.NWDGKXH_concl` <- `NWDGKXH_p32` through the passed terminal-bank hypothesis `hmn` (verbatim modulo the
hypothesis).  Twin still sorried — debt
flows. -/
theorem NWDGKXH_discharged (hmn : main_nonlinear_terminal_v11) : scsArrowV39 {scs4M6'} {scs4T3, scs4T5} :=
  NWDGKXH_p32 hmn

/-- WIRE `LocalAuto1.YOBIMPP_concl` <- `YOBIMPP_p32` (shims: passed terminal-bank hypothesis `hmn`; target-set permutation
`{scs4M6', scs3T3, scs3M1, scs3T4} = {scs3M1, scs3T3, scs3T4, scs4M6'}`).
Twin still sorried — debt flows. -/
theorem YOBIMPP_discharged (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4M7} {scs3M1, scs3T3, scs3T4, scs4M6'} :=
  arrowSetRight (YOBIMPP_p32 hmn) (by ext t; simp; tauto)

/-- WIRE `LocalAuto1.MIQMCSN_concl` <- `MIQMCSN_p32` through the passed terminal-bank hypothesis `hmn` (verbatim modulo the
hypothesis).  Twin still sorried — debt
flows. -/
theorem MIQMCSN_discharged (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4M8} {scs4M6', scs3T7, scs3T4} :=
  MIQMCSN_p32 hmn

/-- WIRE `LocalAuto1.CUXVZOZ_concl` <- PROVED `CUXVZOZ_p21` (hypotheses
verbatim).  The twin's hypothesis `mainNonlinearTerminalV11_p21` **is**
`main_nonlinear_terminal_v11` (LocalAuto21 alias, `p21-anchor` DEF-FIX), so the
wire's own `_hmn` is passed straight through — no anchor.  The twin's engine
`general_482_deformation_p21` is still sorried — debt flows. -/
theorem CUXVZOZ_discharged : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + k - 1)) (v (p1 + 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + k - 1, p1 + 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + 1)) < Real.pi) →
      s.a p1 (p1 + 1) = 2 → s.b p1 (p1 + 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + k - 1)) (v p1) →
      dist (v (p1 + k - 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + 1)) = 2 := by
  intro _hmn s FF k p1 v hFF hs hk hk3 hMMs hbasic hgen hd ha hb hang hcase
    ha12 hb12 h2 hdc
  -- the registry writes the mirror index `p1 + k - 1` (= `(p1 + k) - 1`);
  -- the twin writes `p1 + (k - 1)` — transport the four consumers.
  have hkm : p1 + (k - 1) = p1 + k - 1 := by omega
  have hd' : 3 ≤ dist (v (p1 + (k - 1))) (v (p1 + 1)) := by rw [hkm]; exact hd
  have h2' : 2 ≤ dist (v (p1 + (k - 1))) (v p1) := by rw [hkm]; exact h2
  have hdc' : dist (v (p1 + (k - 1))) (v p1) ≤ cstab := by rw [hkm]; exact hdc
  refine CUXVZOZ_p21 _hmn s FF k p1 v hFF hs hk hk3 hMMs hbasic hgen
    hd' (fun i j hdiag hps => ha i j ⟨hdiag, by rw [← hkm]; exact hps⟩) hb
    hang hcase ha12 hb12 h2' hdc'

/-- WIRE `LocalAuto1.CJBDXXN_concl` <- PROVED `CJBDXXN_p21` (mirror of
CUXVZOZ, same straight-through `_hmn`). -/
theorem CJBDXXN_discharged : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + 1)) (v (p1 + k - 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + 1, p1 + k - 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + k - 1)) < Real.pi) →
      s.a p1 (p1 + k - 1) = 2 → s.b p1 (p1 + k - 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + 1)) (v p1) →
      dist (v (p1 + 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + k - 1)) = 2 := by
  intro _hmn s FF k p1 v hFF hs hk hk3 hMMs hbasic hgen hd ha hb hang hcase
    ha12 hb12 h2 hdc
  -- same mirror-index transport as CUXVZOZ: registry `p1 + k - 1` vs twin
  -- `p1 + (k - 1)` (five consumers: hd, ha, hcase, ha12, hb12).
  have hkm : p1 + (k - 1) = p1 + k - 1 := by omega
  have hd' : 3 ≤ dist (v (p1 + 1)) (v (p1 + (k - 1))) := by rw [hkm]; exact hd
  have hcase' : Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
      interiorAngle1 0 FF (v (p1 + (k - 1))) < Real.pi := by rw [hkm]; exact hcase
  have ha12' : s.a p1 (p1 + (k - 1)) = 2 := by rw [hkm]; exact ha12
  have hb12' : s.b p1 (p1 + (k - 1)) ≤ 2 * h0 := by rw [hkm]; exact hb12
  have hfin : dist (v p1) (v (p1 + (k - 1))) = 2 :=
    CJBDXXN_p21 _hmn s FF k p1 v hFF hs hk hk3 hMMs hbasic hgen hd'
      (fun i j hdiag hps => ha i j ⟨hdiag, by rw [← hkm]; exact hps⟩) hb hang
      hcase' ha12' hb12' h2 hdc
  rw [← hkm]
  exact hfin

/-! ## Skeleton holds (2026-09-21 wave): entries with no bridgeable twin

Each HOLD re-exposes its registry contract with an explicit `sorry` and the
blocker recorded.  28 holds = 5 (a) no-twin + 11 (b) circular re-export +
7 (c) non-bridgeable + 5 (d) shape mismatch.  (2026-09-21 II: the four
OTMTOTJ1-4 holds left this section as WIREs through the new
`LocalAuto24.OTMTOTJ1-4` restatements.  2026-09-21 III: the ASSWPOW and
DRNDRDV holds left as WIREs through `LocalAuto25.ASSWPOW_p25` and the
already-in-place PROVED `LocalAuto22.derived_form_xrr_p22`.) -/

/-! ### (a) No downstream twin anywhere in LocalAuto2-38 (5; after the
2026-09-21 II wave moved OTMTOTJ1-4 out via the new LA24 restatements and
the 2026-09-21 III wave moved ASSWPOW/DRNDRDV out via LA25.ASSWPOW_p25 and
the proved LA22.derived_form_xrr_p22) -/

/-- HOLD (a) `HFNXPZA_concl`: no twin in any lane.  HOL audit 2026-09-21 II:
the corpus carries this only as the appendix.hl:710 registry let; no proved
lemma under this name exists anywhere in `lean/scripts/local/` (corpus-wide
grep).  Ruling 2026-09-21 IV: the let is a proposition-valued statement
binding (k = 3 dihedral sum < 2*pi -- theorem-shaped), NOT a
`new_definition` and NOT a `prove`; no `HFNXPZA.hl` proof file exists and
no k = 3 lane (JKQEWGV/UXCKFPE/XWITCCN) even mentions `dihV`.  Verdict:
upstream proof absent (class iii); the registry entry is a faithful
transcription of a real unproved book conclusion -- HOLD stands. -/
theorem HFNXPZA_discharged : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → s.k = 3 →
    dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 1) (vv 2) (vv 3) +
      dihV 0 (vv 2) (vv 3) (vv 1) < 2 * Real.pi := by
  sorry

/-- HOLD (a) `EQTTNZI1_concl`: no twin in any lane.  HOL audit 2026-09-21 II:
appendix.hl:1110 registry let only; no proved lemma in the corpus
(restriction_typ1_v39 is defined appendix.hl:715).  Ruling 2026-09-21 IV:
the let is a proposition-valued statement binding, NOT a definition; its
`restriction_typ1_v39` is a `new_definition` (appendix.hl:716) whose ZERO
corpus consumers outside appendix.hl make the whole restriction toolkit a
dead end -- no `EQTTNZI.hl` proof file exists.  Verdict: class (iii)
upstream proof absent; HOLD stands. -/
theorem EQTTNZI1_discharged : ∀ s : ScsV39, isScsV39 s →
    (∀ i j, s.J i j → s.b i j = s.bm i j) →
    (s.J = fun _ _ => False ∨ 3 < s.k) →
    scsArrowV39 {s} {restrictionTyp1V39 s} := by
  sorry

/-- HOLD (a) `EQTTNZI2_concl`: no twin in any lane.  HOL audit 2026-09-21 II:
appendix.hl:1115 registry let only; no proved lemma in the corpus
(restriction_typ2_v39 is defined appendix.hl:719).  Ruling 2026-09-21 IV:
same shape as EQTTNZI1 -- proposition-valued statement let, no `prove`
upstream, `restriction_typ2_v39` a dead-end `new_definition` (appendix.hl:
719).  Verdict: class (iii); HOLD stands. -/
theorem EQTTNZI2_discharged : ∀ (s t : ScsV39), isScsV39 s → s.am = s.bm →
    t = restrictionTyp2V39 s → (∀ i j, ¬s.J i j) → (∀ i, s.am i i = 0) →
    {i | i < t.k ∧ (2 * h0 < t.b i (i + 1) ∨ 2 < t.a i (i + 1))}.ncard + t.k ≤ 6 →
    scsArrowV39 {s} {t} := by
  sorry

/-- WIRE `LocalAuto1.DRNDRDV_concl` <- PROVED `LocalAuto22.derived_form_xrr_p22`
(LA22:260).  The faithful twin was ALREADY in place: it is the verbatim Lean
rendering of the HOL original `derived_form_xrr` (OCBICBY.hl:766; aliased
`let DRNDRDV = derived_form_xrr` at OCBICBY.hl:849) and its statement
matches the registry form verbatim — no new code needed (2026-09-21 III).
The twin's proof is sorry-free (`xrr` re-derived onto the proved
`hasDerivWithinAt_quad_p22` derivative kernel) and registry-independent, so
the wire is not a (b)-style cycle. -/
theorem DRNDRDV_discharged : ∀ y1 y2 y6 : ℝ,
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      (Set.univ : Set ℝ) :=
  derived_form_xrr_p22

/-- WIRE `LocalAuto1.ASSWPOW_concl` <- `LocalAuto25.ASSWPOW_p25` (faithful
twin of the PROVED HOL original VASYYAU.hl:154, statement verbatim; added
2026-09-21 III in the owning module).  The twin's body is still a skeleton
`sorry` — the HOL proof runs through the `BBS_IMP_CONVEX_LOCAL_FAN` fan kit
plus the Flyspeck-constants `arclength_lt_1553` calc, not yet ported — so
debt flows; the twin is an independent proof piece (not a re-export of the
registry concl), hence no (b)-style cycle. -/
theorem ASSWPOW_discharged : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → s.k = 4 → scsBasicV39 s →
    s.b i (i + 1) ≤ 2 * h0 → s.b (i + 1) (i + 2) ≤ 2 * h0 →
    xrr (norm (v i)) (norm (v (i + 2))) (dist (v i) (v (i + 2))) ≤ 15.53 :=
  ASSWPOW_p25

/-- HOLD (a) `EFLYGAU_concl`: no twin in any lane.  HOL audit 2026-09-21 II:
appendix.hl:1500 registry let only; no proved lemma in the corpus.  Ruling
2026-09-21 IV: proposition-valued statement let (NOT a definition); no
`scs_arrow_v39 {scs_4M7} {scs_4M6'}` is proved anywhere -- the nearest
scs_4M7 activity, `MM_4M7_IMP_STAB_4M7` (MIQMCSN.hl:1101), proves
stab-diag nonemptiness, a different statement.  Verdict: class (iii);
HOLD stands. -/
theorem EFLYGAU_discharged :
    (∃ v : ℕ → V3, v ∈ MMsV39 scs4M7 ∧ cstab < dist (v 0) (v 2) ∧
      cstab < dist (v 1) (v 3)) → scsArrowV39 {scs4M7} {scs4M6'} := by
  sorry

/-- HOLD (a) `BJTDWPS_concl`: no twin in any lane.  HOL audit 2026-09-21 II:
appendix.hl:1506 registry let only; no proved lemma in the corpus.  Ruling
2026-09-21 IV: proposition-valued statement let (NOT a definition); no
`scs_arrow_v39 {scs_4M8} {scs_4M6', scs_3T7}` is proved anywhere -- the
nearest scs_4M8 activity, `MM_4M8_IMP_STAB_4M8` (MIQMCSN.hl:1521), proves
stab-diag nonemptiness, a different statement.  Verdict: class (iii);
HOLD stands. -/
theorem BJTDWPS_discharged :
    (∃ v : ℕ → V3, v ∈ MMsV39 scs4M8 ∧ cstab < dist (v 0) (v 2) ∧
      cstab < dist (v 1) (v 3)) → scsArrowV39 {scs4M8} {scs4M6', scs3T7} := by
  sorry

/-- WIRE `LocalAuto1.OTMTOTJ1_concl` <- `LocalAuto24.OTMTOTJ1` (verbatim
twin; faithful restatement of the PROVED HOL master OTMTOTJ.hl:1156, added
2026-09-21 II in the owning module).  Twin still sorried — debt flows. -/
theorem OTMTOTJ1_discharged :
    scsArrowV39 {scs5I1} {scsStabDiagV39 scs5I1 0 2, scs5M2} :=
  OTMTOTJ1

/-- WIRE `LocalAuto1.OTMTOTJ2_concl` <- `LocalAuto24.OTMTOTJ2` (verbatim
twin; faithful restatement of OTMTOTJ.hl:1169).  Twin still sorried — debt
flows. -/
theorem OTMTOTJ2_discharged :
    scsArrowV39 {scs5I2} {scsStabDiagV39 scs5I2 0 2, scs5M2} :=
  OTMTOTJ2

/-- WIRE `LocalAuto1.OTMTOTJ3_concl` <- `LocalAuto24.OTMTOTJ3` (verbatim
twin; faithful restatement of OTMTOTJ.hl:1500).  Twin still sorried — debt
flows. -/
theorem OTMTOTJ3_discharged :
    scsArrowV39 {scs5I3} {scsStabDiagV39 scs5M1 0 2, scsStabDiagV39 scs5M1 0 3,
      scsStabDiagV39 scs5M1 2 4, scs5M2} :=
  OTMTOTJ3

/-- WIRE `LocalAuto1.OTMTOTJ4_concl` <- `LocalAuto24.OTMTOTJ4` (verbatim
twin; faithful restatement of OTMTOTJ.hl:1520).  Twin still sorried — debt
flows. -/
theorem OTMTOTJ4_discharged :
    scsArrowV39 {scs5M1} {scsStabDiagV39 scs5M1 0 2, scsStabDiagV39 scs5M1 0 3,
      scsStabDiagV39 scs5M1 2 4, scs5M2} :=
  OTMTOTJ4

/-! ### (b) Twin is a circular re-export of the registry sorry itself (11) -/

/-- HOLD (b) `ZITHLQN_concl`: cycle path
`ZITHLQN_concl -> LA25.ZITHLQN_p25 (LA25:1002, proof = `ZITHLQN_concl h`);
the PROVED `ZITHLQN_CASE_3/4/5/6_p25` are only BBs-realisation components,
not the implication. -/
theorem ZITHLQN_discharged :
    (∀ s ∈ sInitListV39, ∀ vv : ℕ → V3, BBsV39 s vv → 0 ≤ taustarV39 s vv) →
    JEJTVGB_assume_v39 := by
  sorry

/-- DISCHARGED 2026-11-13 (lane vasw0-w1, VASYYAU Wave 0): the in-place paste
of the kit proof into `LocalAuto25.WGDHPPI_p25` is DAG-blocked (LA25 cannot
import LocalAuto33 `GSXRFWM_p33` / LocalAuto18 `AURSIPD_p18` — cycle via
LocalAuto27 -> LocalAuto25; twinning would cascade past 700 lines), so the
discharge goes through the proved `VasTuaKit.WGDHPPI_vaskit` verbatim twin
(standard three, probe in lane Evidence).  Historical cycle path:
`WGDHPPI_concl -> LA25.WGDHPPI_p25 (LA25:1796, proof = `WGDHPPI_concl ...`). -/
theorem WGDHPPI_discharged : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    s.k = 4 → v ∈ MMsV39 s → {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ 1 :=
  WGDHPPI_vaskit

/-- HOLD (b) `TUAPYYU_concl`: cycle path
`TUAPYYU_concl -> LA25.TUAPYYU_p25 (LA25:1264, proof = `fun _ =>
TUAPYYU_concl`). ERRATA (SF-107, 2026-11-12): added `(hmn : main_nonlinear_terminal_v11)` per HOL `VASYYAU.hl:524`; cycle/line refs kept as historical record (at HEAD fb89790e the twin is LA25:2251, body `fun h => TUAPYYU_concl h`).
DISCHARGED 2026-11-14 (lane vasyyau-disch-w25): wired to `VasMasterKit.TUAPYYU_kit`. -/
theorem TUAPYYU_discharged (hmn : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) →
    dist (v p) (v (p + 1)) = s.a p (p + 1) ∨
      dist (v p) (v (p + 1)) = s.b p (p + 1) :=
  TUAPYYU_kit hmn

/-- DISCHARGED 2026-11-13 (lane vasw0-w1, VASYYAU Wave 0): proved as
`YebwjngKit.YEBWJNG_kit` (CUXVZOZ_p21 engine + the TUAPYYU1-style fan
assembly) and wired here; the LA25 `YEBWJNG_p25` re-export stays a
registry twin for the same DAG reason as WGDHPPI (LA25 cannot import
LA21/26/33).  Historical cycle path:
`YEBWJNG_concl -> LA25.YEBWJNG_p25 (LA25:2556, proof = `YEBWJNG_concl ...`). -/
theorem YEBWJNG_discharged (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) → s.a p (p + 1) = 2 →
    dist (v p) (v (p + 1)) = 2 :=
  YEBWJNG_kit h

/-- HOLD (b) `WKZZEEH_concl`: cycle path
`WKZZEEH_concl -> LA25.WKZZEEH_p25 (LA25:1400, proof = `WKZZEEH_concl ...`).
DISCHARGED 2026-11-14 (lane vasyyau-disch-w25): wired to `VasMasterKit.WKZZEEH_kit`. -/
theorem WKZZEEH_discharged (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) → ¬scsIsStr s v (p + 3) →
    ¬(dist (v p) (v (p + 3)) = cstab ∧ dist (v p) (v (p + 1)) = cstab) :=
  WKZZEEH_kit h

/-- HOLD (b) `PWEIWBZ_concl`: cycle path
`PWEIWBZ_concl -> LA25.PWEIWBZ_p25 (LA25:1543, proof = `PWEIWBZ_concl ...`).
DISCHARGED 2026-11-14 (lane vasyyau-disch-w25): wired to `VasMasterKit.PWEIWBZ_kit`. -/
theorem PWEIWBZ_discharged (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    s.a p (p + 1) = 2 → dist (v p) (v (p + 1)) = 2 :=
  PWEIWBZ_kit h

/-- HOLD (b) `VASYYAU_concl`: cycle path
`VASYYAU_concl -> LA25.VASYYAU_p25 (LA25:1554, proof = `VASYYAU_concl ...`);
the six `VASYYAU.hl` LA32 mentions are NEEDS-comments, not twins.
DISCHARGED 2026-11-14 (lane vasyyau-disch-w25): wired to `VasMasterKit.VASYYAU_kit`. -/
theorem VASYYAU_discharged (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    scsIsStr s v p →
    (dist (v p) (v (p + 1)) = s.a p (p + 1) ∧
      dist (v p) (v (p + 3)) = s.a p (p + 3)) :=
  VASYYAU_kit h

/-- HOLD (b) `WKEIDFT_concl`: cycle path
`WKEIDFT_concl -> LA24.WKEIDFT_concl_p24 (LA24:144, verbatim restatement
proved by `WKEIDFT_concl`); the v2 `WKEIDFT`/`WKEIDFT_EQU` twins remain
sorried. -/
theorem WKEIDFT_discharged : ∀ (s : ScsV39) (a b a' b' : ℝ) (p q p' q' : ℕ),
    isScsV39 s → scsBasicV39 s →
    (∀ i, s.a i (i + 1) = a) → (∀ i, s.b i (i + 1) = b) → p' + q = p + q' →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab) →
    (∀ i j, scsDiag s.k i j → s.a i j = a') →
    (∀ i j, scsDiag s.k i j → s.b i j = b') →
    scsArrowV39 {scsStabDiagV39 s p q} {scsStabDiagV39 s p' q'} := by
  sorry

/-- HOLD (b) `PEDSLGV1_concl`: cycle path
`PEDSLGV1_concl -> LA20.PEDSLGV1 (LA20:739, proof = `PEDSLGV1_concl ...`). -/
theorem PEDSLGV1_discharged : ∀ (v : ℕ → V3) (i j : ℕ), v ∈ MMsV39 scs6I1 →
    scsDiag 6 i j → dist (v i) (v j) ≤ cstab →
    v ∈ MMsV39 (scsStabDiagV39 scs6I1 i j) := by
  sorry

/-- HOLD (b) `PEDSLGV2_concl`: cycle path
`PEDSLGV2_concl -> LA20.PEDSLGV2 (LA20:819, proof = `PEDSLGV2_concl ...`). -/
theorem PEDSLGV2_discharged : ∀ v : ℕ → V3, v ∈ MMsV39 scs6I1 →
    (∀ i j, scsDiag 6 i j → cstab ≤ dist (v i) (v j)) →
    v ∈ MMsV39 scs6M1 := by
  sorry

/-- HOLD (b) `OIQKKEP_concl`: cycle path
`OIQKKEP_concl -> LA26.OIQKKEP_p26 (LA26:768, proof = `exact OIQKKEP_concl
...`). -/
theorem OIQKKEP_discharged : ∀ (u v : V3) (c : ℝ), u ∈ ballAnnulus →
    v ∈ ballAnnulus → c < 4 → 2 ≤ dist u v → dist u v ≤ c →
    arcV 0 u v ≤ arcLength 2 2 c := by
  sorry

/-! ### (c) Twin exists but demands content the registry does not carry (7) -/

/-- HOLD (c) `YXIONXL2_concl`: twin `YXIONXL2_p33` carries an extra
`3 < s.k` antecedent the registry does not have (`isScsV39` pins only
`3 ≤ s.k`; the s.k = 3 case is uncovered; `YXIONXL2_p13` lives on the wrong
lane type `ScsV39P13`). -/
theorem YXIONXL2_discharged : ∀ s : ScsV39, isScsV39 s →
    3 < s.k → scsArrowV39 {s} {scsOppV39 s} := by
  sorry

/-- WIRE `LocalAuto1.MHAEYJN_concl` <- `MHAEYJN_p37` (the twin is typed by
the LA37 Prop-def `MHAEYJN_prop_p37`, whose body is the verbatim registry
statement; the LA37 lane now builds on this checkout — import caveat (5)
lifted 2026-09-21).  Twin still sorried — debt flows. -/
theorem MHAEYJN_discharged :
    ∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3) (v w u : V3),
      ConvexLocalFan V E FF →
      Lunar v w V E →
      Deformation f V a b →
      interiorAngle1 0 FF v < Real.pi →
      u ∈ V → u ≠ v → u ≠ w →
      (∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u') →
      (∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Lunar v w ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E) :=
  MHAEYJN_p37

/-- HOLD (c) `SYNQIWN_concl`: the LA22 twin `SYNQIWN_p22` is a different
k-general statement — `azim 0 (v i) (v (i+1)) (v (i+k-1))` conclusion
(registry: `azim 0 (v (i+1)) (v (i+2)) (v i)`), a `hears` six-way
disjunction kit with `he1/he2 : dist ≤ 2*h0` and
`cstab ≤ dist (v (i+1)) (v (i+k-1))` — none of which the registry carries
(its `cstab ≤` edge is `dist (v i) (v (i+2))`); also mnt11-consuming. -/
theorem SYNQIWN_discharged : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (v : ℕ → V3) (i k : ℕ), isScsV39 s → BBsV39 s v →
    s.k = k → 3 < k →
    (norm (v (i + 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2 ∨
      (norm (v (i + k - 1)) = 2 ∧ dist (v i) (v (i + 1)) = 2) ∨
      (norm (v (i + 1)) = 2 ∧ norm (v (i + k - 1)) = 2) ∨
      (dist (v i) (v (i + 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2) ∨
      (norm (v (i + 1)) = 2 ∧ dist (v i) (v (i + 1)) = 2) ∨
      (norm (v (i + k - 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2)) →
    dist (v i) (v (i + 1)) ≤ 2 * h0 →
    dist (v i) (v (i + k - 1)) ≤ 2 * h0 →
    cstab ≤ dist (v (i + 1)) (v (i + k - 1)) →
    Real.pi / 2 < azim 0 (v i) (v (i + 1)) (v (i + k - 1)) := by
  sorry

/-- HOLD (c) `CQAOQLR_concl`: the LA16 twin `CQAOQLR_p16` consumes the
combined diag form `a ≤ cstab ∧ cstab < dist ∧ 4*h0 < b`, plus `2 < b` on
two edges and strict `a < b` on two further edges; the registry carries
neither the `4*h0` conjunct nor those strict edge facts (only
`b i (i+1) = 2*h0`). -/
theorem CQAOQLR_discharged : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ),
    3 < s.k →
    isScsV39 s → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    2 < s.b i (i + 1) → 2 < s.b (i + 1) (i + 2) →
    s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) →
    s.a (i + s.k - 1) i < s.b (i + s.k - 1) i →
    s.a i (i + 1) = 2 → s.b i (i + 1) ≤ 2 * h0 →
    s.a (i + 1) (i + 2) = 2 → s.b (i + 1) (i + 2) ≤ 2 * h0 →
    (dist (v i) (v (i + 1)) = 2 ↔ dist (v (i + 1)) (v (i + 2)) = 2) := by
  sorry

/-- HOLD (c) `JLXFDMJ_concl`: the LA27 twin `JLXFDMJ_p27` consumes
`j % s.k ∉ scsM s` while the registry carries `j ∉ scsM s`; the mod-transfer
across the `scsM` boundary (its `i+1` index is unreduced at `i = k-1`) is
real work, not a term-level shim. -/
theorem JLXFDMJ_discharged : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s → dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.a i (i + 1) < s.b i (i + 1)) →
    s.a i (i + 1) = 2 → s.b i (i + 1) ≤ 2 * h0 →
    ∀ j, j ∉ scsM s → dist (v j) (v (j + 1)) = 2 := by
  sorry

/-- HOLD (c) `LFLACKU_concl`: the ledger's LA23 twin is a DIFFERENT
statement (`mnt11 → scsArrowV39 {scs3I1} ∅`, LA23:310); no twin of the
registry's `{scs3T1} → {scs3T2, scs3T5}` exists in any lane. -/
theorem LFLACKU_discharged : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs3I1} ∅ := by
  sorry

/-- WIRE `LocalAuto1.QKNVMLB1_concl` <- `QKNVMLB1_p35` (verbatim twin,
LA35:31426).  SF-87 re-based this exit onto the corpus original form: the
registry statement is the twin's conclusion with `s'`/`vv'` inlined at
`scsHalfSliceV39 s p q d' mkj` / `fun i => vv (i % s'.k + p % s.k)` --
the `let s' =`/`let vv' =` shape of the PROVED HOL original `QKNVMLB1`
(QKNVMLB.hl:5223-5230; `vv'` at :5225), per RULING 2026-09-21 IV
(arbitration: the twin side is the faithful encoding; machine-checked by
the W-E mod-boundary probe `vvAppendix_ne_vvCorpus`, lane
la35-access-we1 -- the appendix form `vv ((i+p) % s'.k)` is a different
function off the mod boundary and has NO proof in the corpus).
Debt-consolidating wiring, sorryAx standing: the twin's proof body is
sorry-free (the EQ4F/LE4F case split `QKNVMLB1_EQ4F_p35`/
`QKNVMLB1_LE4F_p35`; the EQ4F branch is already axiom-clean), but the
LE4 branch's axiom face inherits the LA35 sectorTri/pmPlaneCrowding root
(`QKNVMLB1_LE4F_p35` <- `TECOXBMv2_p35` <- LA35 bare sorry at :7583);
the debt has that single known root and self-clears when W-A (pm12)
closes it.
History: HOLD (c) 2026-09-19..2026-10-31 while the registry carried the
appendix form; SF-64 re-based the registry onto the corpus form, SF-87
completes the reshape and wires. -/
theorem QKNVMLB1_discharged : ∀ (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    MMsV39 s vv → s.bm p q < 4 → (s.k = 4 ∨ s.bm p q ≤ cstab) → isScsV39 s →
    d' < 0.9 → scsDiag s.k p q →
    BBsV39 (scsHalfSliceV39 s p q d' mkj)
      (fun i => vv (i % (scsHalfSliceV39 s p q d' mkj).k + p % s.k)) :=
  fun s p q d' mkj vv hMM hbm h4 hscs hd' hdiag =>
    QKNVMLB1_p35 (s' := scsHalfSliceV39 s p q d' mkj)
      (vv' := fun i => vv (i % (scsHalfSliceV39 s p q d' mkj).k + p % s.k))
      s p q d' mkj vv hMM hbm h4 hscs hd' hdiag rfl rfl

/-- WIRE `LocalAuto1.QKNVMLB2_concl` <- `QKNVMLB2_p35` (verbatim twin,
LA35:31654).  SF-87 re-based this exit onto the corpus original form:
the half-slice realisation pair is carried as the corpus two-equation
antecedents `scsHalfSliceV39 s p q d' mkj = s'` /
`scsHalfSliceV39 s q p d'' mkj = s''` (QKNVMLB.hl:5523/:5524; twin
`hs'`/`hs''` same direction) instead of the `(s', s'') = scsSliceV39 ...`
tuple slot -- the two shapes are inter-derivable via the `scsSliceV39`
def + `Prod.mk.injEq`, so the restatement is content-preserving; the
realisations stay inlined (= the `let vv'`/`let vv''` shape of the proved
original, `vv (i MOD s'.k + p MOD s.k)` at :5525 and
`vv (i MOD s''.k + q MOD s.k)` at :5527, RULING 2026-09-21 IV).
Debt: measured CLEAN at this exit -- the twin's proof body is sorry-free
(the mkj flag split `QKNVMLB2_step06/07_mkj*_p35`) and its axiom face is
`[propext, Classical.choice, Quot.sound]` (the tausplit-chain assemblies
feeding it are closed; the recon-era pmPlaneCrowding-pollution
expectation no longer applies to this item).
History: HOLD (c) 2026-09-19..2026-10-31 (SF-65
had already fixed the index convention; the tuple slot was the remaining
registry delta). -/
theorem QKNVMLB2_discharged : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    dsvV39 s vv ≤ dsvV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      dsvV39 s'' (fun i => vv (i % s''.k + q % s.k)) :=
  fun s s' s'' p q d' d'' mkj vv hs' hs'' hMM hscs hdiag hsl hd =>
    QKNVMLB2_p35 (vv' := fun i => vv (i % s'.k + p % s.k))
      (vv'' := fun i => vv (i % s''.k + q % s.k))
      s s' s'' p q d' d'' mkj vv hs' hs'' rfl rfl hMM hscs hdiag hsl hd

end Kepler.Text
