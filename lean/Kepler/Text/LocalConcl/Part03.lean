/-
  Part 3/3 of `Kepler.Text.LocalConcl`, split verbatim from
  `Kepler/Text/LocalConcl.lean` @ HEAD 004237b6 (module refactor lane refactor-c1b).
  No statement, definition or proof body was edited; only file layout.  Imports Part02.
-/
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto11
import Kepler.Text.LocalAuto8
import Kepler.Text.LocalAuto12
import Kepler.Text.Local.Yxionxl2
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
import Kepler.Text.Local.Uaghhbm
import Kepler.Text.LocalAuto31
import Kepler.Text.Local.Miqmcsn
import Kepler.Text.LocalAuto33
import Kepler.Text.LocalAuto34
import Kepler.Text.LocalAuto35
import Kepler.Text.LocalAuto36
import Kepler.Text.LocalAuto37
import Kepler.Text.LocalAuto38
import Kepler.Text.Local.Vasyyau.VasMasterKit
import Kepler.Text.Local.Vasyyau.VasTuaKit
import Kepler.Text.Local.Vasyyau.YebwjngKit
import Mathlib

import Kepler.Text.LocalConcl.Part02

namespace Kepler.Text

set_option maxHeartbeats 5000000

open Kepler.Geom Set Classical

/-! ### LA14 + LA37 + LA17 materialization capstones (lane
capstone-wire-w1, 2026-11-04): the clean public top-level exits of
LocalAuto14, LocalAuto37 and LocalAuto17 that the Assembly `textCapstone`
cone does not yet consume are re-exposed as ONE conjunction each, and the
three `have hla{14,37,17} := ..._capstone_w1` lines in Assembly.textCapstone
pull the capstone proof terms into the e2e cone (pure insertion there too).
All three modules are already imported by this file (LA14 :485, LA17 :488,
LA37 :508), so zero import changes.  Cleanliness criterion: each exit's
`#print axioms` face is a subset of the standard three
[propext, Classical.choice, Quot.sound]; exits carrying sorryAx or a
non-standard axiom are excluded and named per item in the capstone
docstrings and logs/gen_report.txt.  Statement drops follow the lv56
generator rules (module-private constant `✝`, def-kind, universe-
polymorphic statement).  Extraction purely mechanical (gen_items.py):
conjuncts are verbatim module source signatures, bodies are the exit
constants; the `set_option maxHeartbeats 50000000 in` scope mirrors the
existing large-conjunction sections in this file (LocalConcl:1150
precedent).  Two environment-alignment scopes mirror module-local
declarations so the verbatim signatures elaborate under the same name and
instance resolution as their source modules: LA37 carries the module's own
`attribute [-instance] dartDecEq2 dartDecEq3` (LocalAuto37:125, required by
the `hypIso_p37`/`hypermapOfFan` instance arguments) and LA17 carries the
module's own `open Kepler.Text.Fan` (LocalAuto17:105, required by the
unqualified `FAN`/`fan7`/`Graph` names).  The exact cone increment is
re-measured at the orchestrator e2e gate. -/


set_option maxHeartbeats 50000000 in

/-- LA14 materialization capstone (lane capstone-wire-w1,
2026-11-04): the clean public top-level LocalAuto14 theorem exits that are
statable in Kepler.Text, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume them (39 of the 54 public
top-level theorem exits; 15 dropped per the workorder's no-forcing
rule "抽不出/不一致 → 剔除并如实报", mechanically detected from the
`#print axioms` / `#check @` probe dumps and the module source; each drop
is named below with its reason -- 13 carry a sorryAx axiom face
or a non-standard axiom, the remainder are mechanical statement drops).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA14 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA14
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la14_capstone_w1 :
    -- 1. NONPLANAR_OPEN_p14 (LA14:967; no HOL anchor line in file docstring)
    (∀ (v1 v2 v3 v4 : ℝ → V3) (t : ℝ)
          (h : ¬ Coplanar ({v1 t, v2 t, v3 t, v4 t} : Set V3))
          (hc1 : ContinuousAt v1 t) (hc2 : ContinuousAt v2 t) (hc3 : ContinuousAt v3 t)
          (hc4 : ContinuousAt v4 t),
          ∃ e : ℝ, 0 < e ∧ ∀ t', |t - t'| < e →
          ¬ Coplanar ({v1 t', v2 t', v3 t', v4 t'} : Set V3)
    ) ∧
    -- 2. COLL_IFF_COLL_CROSS2_p14 (LA14:1002; no HOL anchor line in file docstring)
    (∀ (v w : V3)
    ,
          Collinear ℝ ({0, v, w} : Set V3) ↔
          Collinear ℝ ({0, w, cross3 v w} : Set V3)
    ) ∧
    -- 3. azim_cross_0_p14 (LA14:1027; HOL `azim_cross_0`)
    (∀ (v w : V3) (h : ¬ Collinear ℝ ({0, v, w} : Set V3))
    ,
          ¬ (azim 0 (cross3 v w) v w = 0)
    ) ∧
    -- 4. wedge_ge_cross_p14 (LA14:1075; HOL `wedge_ge_cross`)
    (∀ (v w : V3) (h : ¬ Collinear ℝ ({0, v, w} : Set V3))
    ,
          wedgeGe 0 (cross3 v w) v w = affGe ({0, cross3 v w} : Set V3) ({v, w} : Set V3)
    ) ∧
    -- 5. azim_lt_pi_cross_p14 (LA14:1195; HOL `azim_lt_pi_cross`)
    (∀ (u1 u2 u3 : V3)
    ,
          (0 < azim 0 u1 u2 u3 ∧ azim 0 u1 u2 u3 < Real.pi) ↔
          0 < (cross3 u1 u2) ⬝ᵥ u3
    ) ∧
    -- 6. generic_alt_p14 (LA14:1306; HOL `generic_alt`)
    (∀ (u v w : V3) (h1 : ¬ Collinear ℝ ({0, v, w} : Set V3))
          (h2 : u ≠ 0),
          affGe ({0} : Set V3) ({v, w} : Set V3) ∩ affLt ({0} : Set V3) ({u} : Set V3) = ∅ ↔
          ¬ Coplanar ({0, u, v, w} : Set V3) ∨ (-u) ∈ Kepler.Geom.wedge 0 (cross3 v w) w v
    ) ∧
    -- 7. vuy1_p14 (LA14:1422; HOL `vuy1`)
    (∀ (v u0 u1 : V3) (h1 : ¬ Collinear ℝ ({0, u0, v} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (h3 : v ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3)),
          ∃ t0 t1 : ℝ, 0 < t1 ∧ v = t0 • u0 + t1 • u1
    ) ∧
    -- 8. vuy3_p14 (LA14:1459; HOL `vuy3`)
    (∀ (v u0 u1 : V3) (h1 : ¬ Collinear ℝ ({0, u0, v} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (h3 : v ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3)),
          ¬ Collinear ℝ ({0, cross3 u0 u1, v} : Set V3)
    ) ∧
    -- 9. vuy4_p14 (LA14:1479; HOL `vuy4`)
    (∀ (v u0 u1 : V3) (h1 : ¬ Collinear ℝ ({0, u0, v} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (h3 : v ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3)),
          azim 0 (cross3 u0 u1) u0 v < Real.pi
    ) ∧
    -- 10. cross_independent_p14 (LA14:1504; HOL `cross_independent`)
    (∀ (u0 u1 : V3) (h : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (a b c : ℝ) (heq : a • cross3 u0 u1 + b • u0 + c • u1 = 0),
          a = 0
    ) ∧
    -- 11. ybt_inj_p14 (LA14:1519; no HOL anchor line in file docstring)
    (∀ (u0 u1 v1 v2 : V3) (h1 : ¬ Collinear ℝ ({0, u0, v1} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, u0, v2} : Set V3))
          (h3 : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (h4 : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (h5 : v1 ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3))
          (h6 : v2 ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3)),
          ¬ (azim 0 (cross3 u0 u1) u0 v1 = azim 0 (cross3 u0 u1) u0 v2)
    ) ∧
    -- 12. ybt_inj_0_p14 (LA14:1573; HOL `ybt_inj_0`)
    (∀ (u0 u1 v2 : V3) (h1 : ¬ Collinear ℝ ({0, u0, v2} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, u0, u1} : Set V3))
          (h3 : v2 ∈ affGe ({0, u0} : Set V3) ({u1} : Set V3)),
          ¬ (azim 0 (cross3 u0 u1) u0 v2 = 0)
    ) ∧
    -- 13. ECAU_aff_ge_p14 (LA14:1624; HOL `ECAU_aff_ge`)
    (∀ (u : ℝ → V3) (r : ℕ)
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3)),
          ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGe ({0, u 0} : Set V3) ({u 1} : Set V3)
    ) ∧
    -- 14. collinear_cross_p14 (LA14:1633; HOL `collinear_cross`)
    (∀ (u : ℕ → V3) (i r : ℕ) (hi : i ≤ r) (hr : 1 ≤ r)
          (h : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (hu : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3)),
          ¬ Collinear ℝ ({0, cross3 (u 0) (u 1), u i} : Set V3)
    ) ∧
    -- 15. coplanar_in_affine_hull_p14 (LA14:1743; no HOL anchor line in file docstring)
    (∀ (u v w x : V3)
          (h1 : ¬ Collinear ℝ ({u, v, w} : Set V3)) (h2 : Coplanar ({x, u, v, w} : Set V3)),
          x ∈ affineSpan ℝ ({u, v, w} : Set V3)
    ) ∧
    -- 16. azim_0_as_closed_p14 (LA14:2417; HOL `azim_0_as_closed`)
    (∀ (v2 v3 v4 : V3)
          (h1 : ¬ Collinear ℝ ({0, v2, v3} : Set V3))
          (h2 : ¬ Collinear ℝ ({0, v2, v4} : Set V3)),
          azim 0 v2 v3 v4 = 0 ↔
          Coplanar ({0, v2, v3, v4} : Set V3) ∧
            0 ≤ (cross3 (cross3 v2 v3) v2) ⬝ᵥ v4
    ) ∧
    -- 17. azim_pos_open_p14 (LA14:2597; HOL `azim_pos_open`)
    (∀ (v2 v3 v4 : ℝ → V3) (t a b : ℝ)
          (h1 : ∀ x, x ∈ Set.Icc a b → ContinuousAt v2 x)
          (h2 : ∀ x, x ∈ Set.Icc a b → ContinuousAt v3 x)
          (h3 : ∀ x, x ∈ Set.Icc a b → ContinuousAt v4 x)
          (h4 : t ∈ Set.Icc a b)
          (h5 : ¬ Collinear ℝ ({0, v2 t, v3 t} : Set V3))
          (h6 : ¬ Collinear ℝ ({0, v2 t, v4 t} : Set V3))
          (h7 : ¬ (azim 0 (v2 t) (v3 t) (v4 t) = 0)),
          ∃ e : ℝ, 0 < e ∧ ∀ t', |t' - t| < e →
          ¬ (azim 0 (v2 t') (v3 t') (v4 t') = 0)
    ) ∧
    -- 18. azim_real_continuous_on_p14 (LA14:2633; no HOL anchor line in file docstring)
    (∀ (v2 v3 v4 : ℝ → V3) (t a b : ℝ)
          (h1 : ∀ x, x ∈ Set.Ioo a b → ContinuousAt v2 x)
          (h2 : ∀ x, x ∈ Set.Ioo a b → ContinuousAt v3 x)
          (h3 : ∀ x, x ∈ Set.Ioo a b → ContinuousAt v4 x)
          (h4 : t ∈ Set.Ioo a b)
          (h5 : ¬ Collinear ℝ ({0, v2 t, v3 t} : Set V3))
          (h6 : ¬ Collinear ℝ ({0, v2 t, v4 t} : Set V3))
          (h7 : ¬ (azim 0 (v2 t) (v3 t) (v4 t) = 0)),
          ∃ e : ℝ, 0 < e ∧
          ContinuousOn (fun q => azim 0 (v2 q) (v3 q) (v4 q)) (Set.Icc (t - e) (t + e))
    ) ∧
    -- 19. azim_pos_iff_nz_p14 (LA14:2734; HOL `azim_pos_iff_nz`)
    (∀ (v1 v2 v3 v4 : V3)
    ,
          0 < azim v1 v2 v3 v4 ↔ azim v1 v2 v3 v4 ≠ 0
    ) ∧
    -- 20. NHCXLRV_p14 (LA14:2745; HOL `NHCXLRV`)
    (∀ (v w0 w1 w2 : V3) (f : V3 → ℝ → V3) (a b : ℝ)
          (h1 : Deformation f ({w0, w1, w2, v} : Set V3) a b)
          (h2 : ¬ Collinear ℝ ({0, f w1 0, f w2 0} : Set V3))
          (h3 : ¬ Collinear ℝ ({0, f w1 0, f w0 0} : Set V3))
          (h4 : ¬ Collinear ℝ ({0, f w1 0, f v 0} : Set V3))
          (h5 : v ∈ Kepler.Geom.wedge 0 w1 w2 w0),
          ∃ e : ℝ, 0 < e ∧ ∀ t, |t| < e →
          f v t ∈ Kepler.Geom.wedge 0 (f w1 t) (f w2 t) (f w0 t)
    ) ∧
    -- 21. NHCXLRV_ALT_p14 (LA14:2817; no HOL anchor line in file docstring)
    (∀ (v w0 w1 w2 : V3) (f : V3 → ℝ → V3) (a b : ℝ)
          (h1 : Deformation f ({w0, w1, w2, v} : Set V3) a b)
          (h2 : ¬ Collinear ℝ ({0, w1, w2} : Set V3))
          (h3 : ¬ Collinear ℝ ({0, w1, w0} : Set V3))
          (h4 : ¬ Collinear ℝ ({0, w1, v} : Set V3))
          (h5 : v ∈ Kepler.Geom.wedge 0 w1 w2 w0),
          ∃ e : ℝ, 0 < e ∧ ∀ t, |t| < e →
          f v t ∈ Kepler.Geom.wedge 0 (f w1 t) (f w2 t) (f w0 t)
    ) ∧
    -- 22. WNWSHJT_p14 (LA14:2833; HOL `WNWSHJT`)
    (∀ (w0 w1 w2 : V3) (f : V3 → ℝ → V3) (a b : ℝ)
          (h1 : Deformation f ({w0, w1, w2} : Set V3) a b)
          (h2 : ¬ Collinear ℝ ({0, f w1 0, f w2 0} : Set V3))
          (h3 : ¬ Collinear ℝ ({0, f w1 0, f w0 0} : Set V3))
          (h4 : 0 < azim 0 w1 w2 w0) (h5 : azim 0 w1 w2 w0 < Real.pi),
          ∃ e : ℝ, 0 < e ∧ ∀ t, |t| < e →
          azim 0 (f w1 t) (f w2 t) (f w0 t) < Real.pi
    ) ∧
    -- 23. LOFA_IMP_INANGLE_EQ_AZIM_p14 (LA14:2866; no HOL anchor line in file docstring)
    (∀ (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (v : V3) (h1 : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (h2 : v ∈ V),
          interiorAngle1 0 FF v = azimInFan (v, rhoNode1 FF v) E
    ) ∧
    -- 24. deformation_rho_node1_equivariant1_p14 (LA14:2884; no HOL anchor line in file docstring)
    (∀ (f : V3 → ℝ → V3) (V : Set V3)
          (E : Set (Set V3)) (FF : Set (V3 × V3)) (a b : ℝ) (v : V3) (t : ℝ)
          (h1 : Deformation f V a b) (h2 : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
          (h3 : LocalFan ((fun v => f v t) '' V) ((fun s => (fun v => f v t) '' s) '' E)
            ((fun d => (f d.1 t, f d.2 t)) '' FF)) (h4 : v ∈ V),
          f (rhoNode1 FF v) t =
          rhoNode1 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t)
    ) ∧
    -- 25. deformation_ivs_rho_node1_equivariant1_p14 (LA14:2898; no HOL anchor line in file docstring)
    (∀ (f : V3 → ℝ → V3) (V : Set V3)
          (E : Set (Set V3)) (FF : Set (V3 × V3)) (a b : ℝ) (v : V3) (t : ℝ)
          (h1 : Deformation f V a b) (h2 : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
          (h3 : LocalFan ((fun v => f v t) '' V) ((fun s => (fun v => f v t) '' s) '' E)
            ((fun d => (f d.1 t, f d.2 t)) '' FF)) (h4 : v ∈ V),
          f (ivsRhoNode1 FF v) t =
          ivsRhoNode1 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t)
    ) ∧
    -- 26. deformation_subset_p14 (LA14:2911; HOL `deformation_subset`)
    (∀ (f : V3 → ℝ → V3) (U V : Set V3) (a b : ℝ)
          (hsub : U ⊆ V) (h : Deformation f V a b),
          Deformation f U a b
    ) ∧
    -- 27. zlz_reduction_p14 (LA14:2949; no HOL anchor line in file docstring)
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (f : V3 → ℝ → V3)
          (h1 : ConvexLocalFan V E FF) (h2 : Generic V E) (h3 : Deformation f V a b)
          (h4 : ∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
            interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi)
          (h5 : ∀ u v w : V3, ∃ e4 : ℝ, ((v, w) ∈ FF ∧ u ∈ V) →
            0 < e4 ∧ ∀ t, -e4 < t ∧ t < e4 →
              affGe ({0} : Set V3) ({f v t, f w t} : Set V3) ∩
                affLt ({0} : Set V3) ({f u t} : Set V3) = ∅)
          (h6 : ∀ x : V3 × V3, ∃ e3 : ℝ, x ∈ FF →
            0 < e3 ∧ ∀ t, -e3 < t ∧ t < e3 →
              ((fun v => f v t) '' V) ⊆ wedgeInFanGe (f x.1 t, f x.2 t)
                ((fun s => (fun v => f v t) '' s) '' E))
          (h7 : ∀ x : V3 × V3, ∃ e2 : ℝ, x ∈ FF →
            0 < e2 ∧ ∀ t, -e2 < t ∧ t < e2 →
              azimInFan (f x.1 t, f x.2 t) ((fun s => (fun v => f v t) '' s) '' E) ≤ Real.pi),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t, -ε < t ∧ t < ε →
          ConvexLocalFan ((fun v => f v t) '' V)
            ((fun s => (fun v => f v t) '' s) '' E)
            ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
          Generic ((fun v => f v t) '' V)
            ((fun s => (fun v => f v t) '' s) '' E)
    ) ∧
    -- 28. real_interval_contains_0_ball_p14 (LA14:3075; HOL `real_interval_contains_0_ball`)
    (∀ (a b e1 : ℝ) (ha : a < 0) (hb : 0 < b)
          (he1 : 0 < e1),
          ∃ e : ℝ, 0 < e ∧ e ≤ e1 ∧ ∀ t, |t| < e → t ∈ Icc a b
    ) ∧
    -- 29. zlz_generic_p14 (LA14:3163; HOL `zlz_generic`)
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (f : V3 → ℝ → V3)
          (h1 : ConvexLocalFan V E FF) (h2 : Generic V E) (h3 : Deformation f V a b),
          ∀ u v w : V3, ∃ e4 : ℝ, ((v, w) ∈ FF ∧ u ∈ V) →
          0 < e4 ∧ ∀ t, -e4 < t ∧ t < e4 →
            affGe ({0} : Set V3) ({f v t, f w t} : Set V3) ∩
              affLt ({0} : Set V3) ({f u t} : Set V3) = ∅
    ) ∧
    -- 30. zlz_wedge_skolem_p14 (LA14:3295; no HOL anchor line in file docstring)
    (∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
          (f : V3 → ℝ → V3) (h1 : ConvexLocalFan V E FF)
          (h2 : ∀ x : V3 × V3, ∀ v : V3, ∃ e3 : ℝ, (x ∈ FF ∧ v ∈ V) →
            0 < e3 ∧ ∀ t, -e3 < t ∧ t < e3 →
              f v t ∈ wedgeInFanGe (f x.1 t, f x.2 t)
                ((fun s => (fun v => f v t) '' s) '' E)),
          ∀ x : V3 × V3, ∃ e3 : ℝ, x ∈ FF →
          0 < e3 ∧ ∀ t, -e3 < t ∧ t < e3 →
            ((fun v => f v t) '' V) ⊆ wedgeInFanGe (f x.1 t, f x.2 t)
              ((fun s => (fun v => f v t) '' s) '' E)
    ) ∧
    -- 31. wedge_ge_refl_p14 (LA14:3323; HOL `wedge_ge_refl`)
    (∀ (v1 v2 v3 v4 : V3)
    ,
          v2 ∈ wedgeGe v1 v2 v3 v4
    ) ∧
    -- 32. PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14 (LA14:3363; no HOL anchor line in file docstring)
    (∀ (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (u v : V3) (h1 : LocalFan V E FF) (h2 : u ∈ V)
          (h3 : v ∈ V) (h4 : u ≠ v) (h5 : Generic V E),
          ¬ Collinear ℝ ({0, u, v} : Set V3)
    ) ∧
    -- 33. cyclic_set_scale_p14 (LA14:3467; no HOL anchor line in file docstring)
    (∀ (U : Set V3) (e : V3) (t : ℝ) (ht : t ≠ 0)
    ,
          cyclicSet U 0 (t • e) ↔ cyclicSet U 0 e
    ) ∧
    -- 34. projection_scale_p14 (LA14:3503; no HOL anchor line in file docstring)
    (∀ (e u : V3) (t : ℝ) (ht : t ≠ 0)
    ,
          projection u (t • e) = projection u e
    ) ∧
    -- 35. azim_cycle_scale_p14 (LA14:3615; HOL `azim_cycle_scale`)
    (∀ (U : Set V3) (e : V3) (t : ℝ) (ht : 0 < t)
    ,
          azimCycle_p14 U 0 (t • e) = azimCycle_p14 U 0 e
    ) ∧
    -- 36. IDENTIFY_AZIM_CYCLE_SIMPLE_p14 (LA14:3630; HOL `IDENTIFY_AZIM_CYCLE_SIMPLE`)
    (∀ (W : Set V3) (v w p u : V3)
          (h1 : ¬ (W ⊆ {p})) (h2 : p ∈ W) (hc : cyclicSet W v w) (h3 : u ≠ p) (h4 : u ∈ W)
          (h5 : ∀ q : V3, q ≠ p → q ∈ W → q ≠ u → azim v w p u < azim v w p q),
          azimCycle_p14 W v w p = u
    ) ∧
    -- 37. coplanar_cross_scale_p14 (LA14:3712; no HOL anchor line in file docstring)
    (∀ (u1 u2 v1 v2 : V3)
          (h1 : Coplanar ({0, u1, u2, v1, v2} : Set V3))
          (h2 : 0 < (cross3 v1 v2) ⬝ᵥ (cross3 u1 u2)),
          ∃ t : ℝ, 0 < t ∧ cross3 v1 v2 = t • (cross3 u1 u2)
    ) ∧
    -- 38. azim_cycle_distinct_p14 (LA14:3761; no HOL anchor line in file docstring)
    (∀ (U : Set V3) (e v w : V3) (h1 : U.Finite)
          (h2 : v ∈ U) (h3 : w ∈ U) (h4 : v ≠ w)
          (h5 : ∀ x ∈ U, e ⬝ᵥ (cross3 x (azimCycle_p14 U 0 e x)) ≠ 0),
          0 < azim 0 e v w
    ) ∧
    -- 39. azim_cycle_neg_p14 (LA14:4029; no HOL anchor line in file docstring)
    (∀ (U : Set V3) (e v w : V3) (h1 : U.Finite) (h2 : v ∈ U)
          (h3 : azimCycle_p14 U 0 e v = w)
          (h4 : ∀ x ∈ U, e ⬝ᵥ (cross3 x (azimCycle_p14 U 0 e x)) ≠ 0),
          azimCycle_p14 U 0 (-e) w = v
    ) :=
    ⟨@NONPLANAR_OPEN_p14, @COLL_IFF_COLL_CROSS2_p14, azim_cross_0_p14, wedge_ge_cross_p14,
      azim_lt_pi_cross_p14, generic_alt_p14, vuy1_p14, @vuy3_p14, vuy4_p14,
      cross_independent_p14, ybt_inj_p14, ybt_inj_0_p14, ECAU_aff_ge_p14,
      @collinear_cross_p14, coplanar_in_affine_hull_p14, azim_0_as_closed_p14,
      azim_pos_open_p14, azim_real_continuous_on_p14, azim_pos_iff_nz_p14, NHCXLRV_p14,
      NHCXLRV_ALT_p14, WNWSHJT_p14, LOFA_IMP_INANGLE_EQ_AZIM_p14,
      deformation_rho_node1_equivariant1_p14, deformation_ivs_rho_node1_equivariant1_p14,
      deformation_subset_p14, zlz_reduction_p14, real_interval_contains_0_ball_p14,
      zlz_generic_p14, zlz_wedge_skolem_p14, wedge_ge_refl_p14,
      PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14, cyclic_set_scale_p14, projection_scale_p14,
      azim_cycle_scale_p14, IDENTIFY_AZIM_CYCLE_SIMPLE_p14, coplanar_cross_scale_p14,
      azim_cycle_distinct_p14, azim_cycle_neg_p14⟩

#print axioms la14_capstone_w1


attribute [-instance] dartDecEq2 dartDecEq3 in
set_option maxHeartbeats 50000000 in

/-- LA37 materialization capstone (lane capstone-wire-w1,
2026-11-04): the clean public top-level LocalAuto37 theorem exits that are
statable in Kepler.Text, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume them (38 of the 49 public
top-level theorem exits; 11 dropped per the workorder's no-forcing
rule "抽不出/不一致 → 剔除并如实报", mechanically detected from the
`#print axioms` / `#check @` probe dumps and the module source; each drop
is named below with its reason -- 3 carry a sorryAx axiom face
or a non-standard axiom, the remainder are mechanical statement drops).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA37 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA37
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la37_capstone_w1 :
    -- 1. CONS_IMP_CONTINUOUS_ATREAL_p37 (LA37:163; no HOL anchor line in file docstring)
    (∀ {a b : ℝ} {f : ℝ → V3} {u : V3}
          (h : ∀ t ∈ Icc a b, f t = u),
          ∀ t ∈ Icc a b, ContinuousWithinAt f (Icc a b) t
    ) ∧
    -- 2. AFF_GT_SUBSET_AFFINE_HULL21_p37 (LA37:612; no HOL anchor line in file docstring)
    (∀ (u v w : V3)
    ,
          affGt {u, v} {w} ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)
    ) ∧
    -- 3. DISJTINCT_PROPERTY_p37 (LA37:632; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {f : V3 → ℝ → V3} {u : V3} {a b : ℝ}
          (hV : V.Finite) (hcu : ContinuousAt (f u) 0) (hu0 : f u 0 = u)
          (ha : a < 0) (hb : 0 < b)
          (hpin : ∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u'),
          ∃ e : ℝ, 0 < e ∧ ∀ t u', -e < t ∧ t < e ∧ u' ∈ V ∧ u' ≠ u → f u t ≠ f u' t
    ) ∧
    -- 4. EDGE_FORM_IN_LOCAL_FAN_p37 (LA37:691; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {x : Set V3} (h : LocalFan V E FF) (hx : x ∈ E),
          ∃ u v : V3, u ≠ v ∧ {u, v} = x
    ) ∧
    -- 5. EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37 (LA37:711; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {x : Set V3} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hx : x ∈ E),
          ∃ v ∈ V, {v, rhoNode1 FF v} = x
    ) ∧
    -- 6. TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37 (LA37:729; no HOL anchor line in file docstring)
    (∀ {x u v a b : V3}
          (_h1 : Disjoint ({x, u} : Set V3) ({v} : Set V3))
          (_ha : a ∈ affGt {x, u} {v}) (_hb : b ∈ affGt {x, u} {v})
          (_h2 : Disjoint ({x} : Set V3) ({a, b} : Set V3)),
          affGt {x} {a, b} ⊆ affGt {x, u} {v}
    ) ∧
    -- 7. REAL_LT_MUL12_p37 (LA37:793; HOL `REAL_LT_MUL12`)
    (∀ {a b : ℝ} (hb : 0 < b) (ha : a < 0)
    ,
          a * b < 0
    ) ∧
    -- 8. COLL_IN_AFF_GT_INTER_EMPTY_p37 (LA37:799; no HOL anchor line in file docstring)
    (∀ {a b x u : V3}
          (hnc : ¬Collinear ℝ ({a, b, x} : Set V3)) (hu : u ∈ affGt {a, b} {x}),
          affGt {a, b} {x} ∩ affLt {a} {u} = ∅
    ) ∧
    -- 9. HKIRPEP_ALT_p37 (LA37:916; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v w : V3} (_h : ConvexLocalFan V E FF) (_hl : Lunar v w V E),
          (∀ u ∈ V \ {v, w}, interiorAngle1 0 FF u = Real.pi) ∧
          0 < interiorAngle1 0 FF v ∧
          interiorAngle1 0 FF v ≤ Real.pi ∧
          interiorAngle1 0 FF v = interiorAngle1 0 FF w ∧
          ∃ i j : ℕ, i + j = Set.ncard V ∧ i < Set.ncard V ∧ i ≠ 0 ∧ i ≠ 1 ∧
            w = (rhoNode1 FF)^[i] v ∧
            {z | ∃ l, 0 < l ∧ l < i ∧ z = (rhoNode1 FF)^[l] v} =
              affGt {0, v} {rhoNode1 FF v} ∩ V ∧
            j < Set.ncard V ∧ j ≠ 0 ∧ j ≠ 1 ∧
            v = (rhoNode1 FF)^[j] w ∧
            {z | ∃ l, 0 < l ∧ l < j ∧ z = (rhoNode1 FF)^[l] w} =
              affGt {0, v} {ivsRhoNode1 FF v} ∩ V
    ) ∧
    -- 10. LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37 (LA37:953; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v w : V3} (_h : ConvexLocalFan V E FF)
          (_hl : Lunar v w V E),
          ∀ u ∈ V, u ≠ v → u ≠ w →
          u ∈ affGt {0, v} {rhoNode1 FF v} ∨ u ∈ affGt {0, v} {ivsRhoNode1 FF v}
    ) ∧
    -- 11. IN_CONV0_IMP_AFF_EQ1_p37 (LA37:1009; no HOL anchor line in file docstring)
    (∀ {x y a : V3} (ha : a ∈ openSegment ℝ x y)
    ,
          (affineSpan ℝ ({a, x} : Set V3) : Set V3) = (affineSpan ℝ ({a, y} : Set V3) : Set V3)
    ) ∧
    -- 12. AFF_LT_SUBSET_AFF11_p37 (LA37:1054; no HOL anchor line in file docstring)
    (∀ {a b : V3} (_h : Disjoint ({a} : Set V3) ({b} : Set V3))
    ,
          affLt {a} {b} ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3)
    ) ∧
    -- 13. AZIM_PI_LEMMA_p37 (LA37:1091; no HOL anchor line in file docstring)
    (∀ {u v x y a : V3} {s : Set V3}
          (_h1 : ¬(affGt {u} s ∩ affLt {u} {a} = ∅))
          (_h2 : affGt {u} s ⊆ affGt {u, v} {y})
          (_h3 : a ∈ affGt {u, v} {x})
          (_h4 : ¬Collinear ℝ ({u, v, x} : Set V3))
          (_h5 : ¬Collinear ℝ ({u, v, y} : Set V3)),
          azim u v x y = Real.pi
    ) ∧
    -- 14. LOCAL_FAN_SET_E_p37 (LA37:1782; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (_h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E),
          {p : Set V3 | ∃ v ∈ V, p = {v, rhoNode1 FF v}} = E
    ) ∧
    -- 15. LOCAL_FAN_FACE_FF_p37 (LA37:1821; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (_h : LocalFan V E FF),
          {p : V3 × V3 | ∃ v ∈ V, p = (v, rhoNode1 FF v)} = FF
    ) ∧
    -- 16. ORD_PAIRS_INJ_IMAGE_p37 (LA37:1837; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} {f : V3 → V3}
          (h : ∀ s ∈ E, Set.InjOn f s),
          ordPairs_p4 ((fun s => f '' s) '' E) = (fun p => (f p.1, f p.2)) '' ordPairs_p4 E
    ) ∧
    -- 17. SET2_DETER_p37 (LA37:1872; no HOL anchor line in file docstring)
    (∀ {x y a b : V3} {s : Set V3} (hs : s = {x, y}) (ha : a ∈ s)
          (hb : b ∈ s) (hab : a ≠ b),
          s = {a, b}
    ) ∧
    -- 18. INJ_IMP_BIJ_IMAGE_p37 (LA37:1882; HOL `INJ_IMP_BIJ_IMAGE`)
    (∀ {f : V3 → V3} {S S' : Set V3}
          (h : Set.InjOn f S),
          Set.BijOn f S (f '' S)
    ) ∧
    -- 19. BIJ_AND_MAP_COMM_p37 (LA37:2283; no HOL anchor line in file docstring)
    (∀ {V V' : Set V3} {E E' : Set (Set V3)}
          {FF : Set (V3 × V3)} {f : V3 → V3} {ff : V3 × V3 → V3 × V3}
          (_hlf : LocalFan V E FF) (_hbij : Set.BijOn f V V')
          (_hE : (fun s => f '' s) '' E = E') (_hfan' : Fan.FAN 0 V' E')
          (_hff : (fun p => (f p.1, f p.2)) = ff),
          Set.BijOn ff (dartsOfHyp_p4 E V) (dartsOfHyp_p4 E' V') ∧
          (∀ x ∈ dartsOfHyp_p4 E V,
            ffOfHyp_p4 0 V' E' (ff x) = ff (ffOfHyp_p4 0 V E x))
    ) ∧
    -- 20. NODE_EDGE_COMM_LEMMA_p37 (LA37:2304; no HOL anchor line in file docstring)
    (∀ {V V' : Set V3} {E E' : Set (Set V3)}
          {FF : Set (V3 × V3)} {f : V3 → V3} {ff : V3 × V3 → V3 × V3}
          (_hlf : LocalFan V E FF) (_hbij : Set.BijOn f V V')
          (_hE : (fun s => f '' s) '' E = E') (_hfan' : Fan.FAN 0 V' E')
          (_hff : (fun p => (f p.1, f p.2)) = ff),
          ∀ x ∈ dartsOfHyp_p4 E V,
          nnOfHyp_p4 0 V' E' (ff x) = ff (nnOfHyp_p4 0 V E x) ∧
          eeOfHyp_p4 0 V' E' (ff x) = ff (eeOfHyp_p4 0 V E x)
    ) ∧
    -- 21. HYP_ISO_LEMMAA_p37 (LA37:2392; no HOL anchor line in file docstring)
    (∀ {V V' : Set V3} {E E' : Set (Set V3)}
          {FF : Set (V3 × V3)} {f : V3 → V3}
          (_hlf : LocalFan V E FF) (_hbij : Set.BijOn f V V')
          (_hE : (fun s => f '' s) '' E = E') (_hfan : Fan.FAN 0 V E)
          (_hfan' : Fan.FAN 0 V' E'),
          hypIso_p37 (fun (p : V3 × V3) => (f p.1, f p.2)) (Fan.hypermapOfFan 0 V E _hfan)
          (Fan.hypermapOfFan 0 V' E' _hfan')
    ) ∧
    -- 22. COMM_THEN_IMAGE_IMAGE_EQ_p37 (LA37:2632; HOL `COMM_THEN_IMAGE_IMAGE_EQ`)
    (∀ {S A : Set V3} {f g h : V3 → V3}
          (hcomm : ∀ x ∈ S, f (g x) = h (f x)) (hA : A ⊆ S),
          f '' (g '' A) = h '' (f '' A)
    ) ∧
    -- 23. XRECQNS_UPDATE_p37 (LA37:2869; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {f : V3 → ℝ → V3} {a b : ℝ} (_hd : Deformation f V a b) (_hl : LocalFan V E FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e →
          LocalFan ((fun v => f v t) '' V)
            ((fun s => (fun v => f v t) '' s) '' E)
            ((fun p => (f p.1 t, f p.2 t)) '' FF)
    ) ∧
    -- 24. NORM_CROSS_LE_p37 (LA37:2955; no HOL anchor line in file docstring)
    (∀ (u w : V3)
    ,
          ‖cross3_p37 u w‖ ≤ ‖u‖ * ‖w‖
    ) ∧
    -- 25. CONT_ATREAL_INJ_PRESERVED_p37 (LA37:2967; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {ff : V3 → ℝ → V3} {r : ℝ}
          (_hV : V.Finite) (_hc : ∀ v ∈ V, ContinuousAt (ff v) r)
          (_hinj : Set.InjOn (fun v => ff v r) V),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t - r| < e →
          Set.InjOn (fun v => ff v t) V
    ) ∧
    -- 26. INJ_BIJ_IMAGE_p37 (LA37:3030; HOL `INJ_BIJ_IMAGE`)
    (∀ {f : V3 → V3} {S S' A : Set V3}
          (h : Set.InjOn f S) (hA : A ⊆ S),
          Set.BijOn f A (f '' A)
    ) ∧
    -- 27. CONT_ATREAL_REAL_CONTS_p37 (LA37:3036; no HOL anchor line in file docstring)
    (∀ {f : ℝ → V3} {r : ℝ} {x y : V3}
          (h : ContinuousAt f r),
          ContinuousAt
          (fun s => ((cross3_p37 (f s) y : V3) : Fin 3 → ℝ) ⬝ᵥ
            ((cross3_p37 x y : V3) : Fin 3 → ℝ)) r
    ) ∧
    -- 28. CONTINUOUS_POS_PRES_p37 (LA37:3063; no HOL anchor line in file docstring)
    (∀ {x y : V3} {a b r : ℝ} {f : ℝ → V3}
          (_hnc : ¬Collinear ℝ ({x, y, (0 : V3)} : Set V3)) (_hab : f r = a • x + b • y)
          (_h0 : 0 < a) (_hc : ContinuousAt f r),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → ∀ t1 t2 : ℝ,
          f (r + t) = t1 • x + t2 • y → 0 < t1
    ) ∧
    -- 29. IVS_RHO_NODE_V_IN_FF_p37 (LA37:3158 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); no HOL anchor line in file docstring)
    (∀ {v : Kepler.Geom.V3} {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)}, LocalFan V E FF → v ∈ V → (ivsRhoNode1 FF v, v) ∈ FF
    ) ∧
    -- 30. IN_AFF_GT_IMP_AZIMEQ_p37 (LA37:3178; no HOL anchor line in file docstring)
    (∀ {u v w x y : V3}
          (_hx : x ∈ affGt {u, v} {y}),
          azim u v w x = azim u v w y
    ) ∧
    -- 31. IN_AFF_GT_IMP_AZIMEQ2_p37 (LA37:3196; HOL `IN_AFF_GT_IMP_AZIMEQ2`)
    (∀ {u v x y : V3} (hx : x ∈ affGt {u, v} {y})
          (w : V3),
          azim u v w x = azim u v w y
    ) ∧
    -- 32. CROSS_IN_SAME_DIRECTION_p37 (LA37:3274; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3} {e : V3}
          (_hlf : LocalFan V E FF) (_hv : v ∈ V)
          (_hU : {z | ∃ n ≤ l, z = (rhoNode1 FF)^[n] v} = U)
          (_hP : PlaneP_p37 P) (_h0 : (0 : V3) ∈ P) (_hUsub : U ⊆ P)
          (_he : cross3_p37 v (rhoNode1 FF v) = e),
          ∀ i < l, ∃ k : ℝ, 0 < k ∧
          cross3_p37 ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) = k • e
    ) ∧
    -- 33. ITER_CROSS_SAME_DIRECTION_p37 (LA37:3446; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3}
          (_hlf : LocalFan V E FF) (_hv : v ∈ V)
          (_hU : {z | ∃ n ≤ l, z = (rhoNode1 FF)^[n] v} = U)
          (_hP : PlaneP_p37 P) (_h0 : (0 : V3) ∈ P) (_hUsub : U ⊆ P),
          ∀ i j, i < l → j < l → ∃ k : ℝ, 0 < k ∧
          cross3_p37 ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) =
            k • (cross3_p37 ((rhoNode1 FF)^[j] v) ((rhoNode1 FF)^[j + 1] v))
    ) ∧
    -- 34. ITER_IN_AFF_GT_2_1_p37 (LA37:3482; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3}
          (_hlf : LocalFan V E FF) (_hv : v ∈ V)
          (_hU : {z | ∃ n ≤ l, z = (rhoNode1 FF)^[n] v} = U)
          (_hP : PlaneP_p37 P) (_h0 : (0 : V3) ∈ P) (_hUsub : U ⊆ P),
          ∀ i < l - 1,
          (rhoNode1 FF)^[i + 2] v ∈
            affLt {0, (rhoNode1 FF)^[i + 1] v} {(rhoNode1 FF)^[i] v}
    ) ∧
    -- 35. AZIM_PI_ITER_LOCAL_FAN_p37 (LA37:3576; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3}
          (_hlf : LocalFan V E FF) (_hv : v ∈ V)
          (_hU : {z | ∃ n ≤ l, z = (rhoNode1 FF)^[n] v} = U)
          (_hP : PlaneP_p37 P) (_h0 : (0 : V3) ∈ P) (_hUsub : U ⊆ P),
          ∀ i < l - 1,
          azim 0 ((rhoNode1 FF)^[i + 1] v) ((rhoNode1 FF)^[i] v)
            ((rhoNode1 FF)^[i + 2] v) = Real.pi
    ) ∧
    -- 36. LOCAL_CONVEX_NOT_COLLINEAR_p37 (LA37:3607; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v w : V3}
          (_h : ConvexLocalFan V E FF) (_hl : Lunar v w V E),
          ∀ u ∈ V, u ≠ v → u ≠ w → ¬Collinear ℝ ({0, v, u} : Set V3)
    ) ∧
    -- 37. LOCAL_FAN_RHO_NODE_PROS2_p37 (LA37:3626; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (_h : LocalFan V E FF),
          ∀ x ∈ V, (x, rhoNode1 FF x) ∈ FF
    ) ∧
    -- 38. CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37 (LA37:3684; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (_h : ConvexLocalFan V E FF),
          ∀ v ∈ V, interiorAngle1 0 FF v = azim 0 v (rhoNode1 FF v) (ivsRhoNode1 FF v)
    ) :=
    ⟨CONS_IMP_CONTINUOUS_ATREAL_p37, @AFF_GT_SUBSET_AFFINE_HULL21_p37, DISJTINCT_PROPERTY_p37,
      EDGE_FORM_IN_LOCAL_FAN_p37, @EDGE_IN_LOCAL_FAN_DET_RHO_NODE_p37,
      @TOW_POINTS_IN_IMP_AFF_GT_SUBSET_p37, REAL_LT_MUL12_p37,
      COLL_IN_AFF_GT_INTER_EMPTY_p37, @HKIRPEP_ALT_p37, @LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37,
      IN_CONV0_IMP_AFF_EQ1_p37, @AFF_LT_SUBSET_AFF11_p37, AZIM_PI_LEMMA_p37,
      @LOCAL_FAN_SET_E_p37, LOCAL_FAN_FACE_FF_p37, @ORD_PAIRS_INJ_IMAGE_p37, SET2_DETER_p37,
      @INJ_IMP_BIJ_IMAGE_p37, @BIJ_AND_MAP_COMM_p37, @NODE_EDGE_COMM_LEMMA_p37,
      @HYP_ISO_LEMMAA_p37, COMM_THEN_IMAGE_IMAGE_EQ_p37, XRECQNS_UPDATE_p37,
      NORM_CROSS_LE_p37, CONT_ATREAL_INJ_PRESERVED_p37, @INJ_BIJ_IMAGE_p37,
      CONT_ATREAL_REAL_CONTS_p37, CONTINUOUS_POS_PRES_p37, IVS_RHO_NODE_V_IN_FF_p37,
      IN_AFF_GT_IMP_AZIMEQ_p37, IN_AFF_GT_IMP_AZIMEQ2_p37, CROSS_IN_SAME_DIRECTION_p37,
      ITER_CROSS_SAME_DIRECTION_p37, ITER_IN_AFF_GT_2_1_p37, AZIM_PI_ITER_LOCAL_FAN_p37,
      LOCAL_CONVEX_NOT_COLLINEAR_p37, LOCAL_FAN_RHO_NODE_PROS2_p37,
      CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37⟩

#print axioms la37_capstone_w1


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- LA17 materialization capstone (lane capstone-wire-w1,
2026-11-04): the clean public top-level LocalAuto17 theorem exits that are
statable in Kepler.Text, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume them (49 of the 50 public
top-level theorem exits; 1 dropped per the workorder's no-forcing
rule "抽不出/不一致 → 剔除并如实报", mechanically detected from the
`#print axioms` / `#check @` probe dumps and the module source; each drop
is named below with its reason -- 0 carry a sorryAx axiom face
or a non-standard axiom, the remainder are mechanical statement drops).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA17 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA17
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la17_capstone_w1 :
    -- 1. MOD_EQ_MOD_SHIFT_p17 (LA17:357; HOL `Ocbicby.MOD_EQ_MOD_SHIFT`)
    (∀ (k i' p p' i : ℕ) (hk : k ≠ 0)
          (h : (i + p) % k = p' % k),
          (i' + i + p) % k = (i' + p') % k
    ) ∧
    -- 2. SGIN_POW_EQ_p17 (LA17:408; HOL `SGIN_POW_EQ`)
    (∀ (a : ℝ) (h : a ∈ ({-1, 1} : Set ℝ))
    ,
          a ^ 2 = 1
    ) ∧
    -- 3. EYYPQDW_COPLANAR_p17 (LA17:414; no HOL anchor line in file docstring)
    (∀ (v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5)
          (hv3 : ((x1 + x3 - x5) / (2 * x1)) • v1 +
            ((a / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) •
              cross3 v1 (cross3 v1 v2) = v3),
          Coplanar ({0, v1, v2, v3} : Set V3)
    ) ∧
    -- 4. EYYPQDW_NORMV3_p17 (LA17:504; no HOL anchor line in file docstring)
    (∀ (v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5)
          (hv3 : ((x1 + x3 - x5) / (2 * x1)) • v1 +
            ((a / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) •
              cross3 v1 (cross3 v1 v2) = v3),
          ‖v3‖ ^ 2 = x3
    ) ∧
    -- 5. EYYPQDW_NORM_V3_V1_p17 (LA17:539; no HOL anchor line in file docstring)
    (∀ (v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5)
          (hv3 : ((x1 + x3 - x5) / (2 * x1)) • v1 +
            ((a / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) •
              cross3 v1 (cross3 v1 v2) = v3),
          ‖v3 - v1‖ ^ 2 = x5
    ) ∧
    -- 6. EYYPQDW_SCALAR_POS_p17 (LA17:577; no HOL anchor line in file docstring)
    (∀ (v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5)
          (hv3 : ((x1 + x3 - x5) / (2 * x1)) • v1 +
            ((a / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) •
              cross3 v1 (cross3 v1 v2) = v3),
          ∃ t : ℝ, 0 < t ∧ cross3 v3 v1 = (a * t) • cross3 v1 v2
    ) ∧
    -- 7. LIFT_CONTINUOUS_ATREAL_p17 (LA17:613; no HOL anchor line in file docstring)
    (∀ (x : ℝ)
    ,
          ContinuousAt (fun x : ℝ => x) x
    ) ∧
    -- 8. LIFT_CONTINUOUS_ATREAL_I_p17 (LA17:617; HOL `LIFT_CONTINUOUS_ATREAL_I`)
    (∀ (x : ℝ)
    ,
          ContinuousAt (fun x : ℝ => (id ∘ id) x) x
    ) ∧
    -- 9. EYYPQDW_CONTINUOUS_AT_X_p17 (LA17:622; HOL `EYYPQDW_CONTINUOUS_AT_X`)
    (∀ (a : ℝ) (v1 v2 : V3)
          (x1 x2 x3 x4 x5 x6 : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5),
          ContinuousAt (fun x3 => v3DeforV1_p17 a v1 v2 x1 x2 x5 x6 x3) x3
    ) ∧
    -- 10. EYYPQDW_CONTINUOUS_AT_V_p17 (LA17:655; HOL `EYYPQDW_CONTINUOUS_AT_V`)
    (∀ (a : ℝ) (x1 x2 x3 x4 x5 x6 : ℝ) (v1 v2 : V3)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5),
          ContinuousAt (fun w => v3DeforV2_p17 a x1 x2 x3 x5 x6 v1 w) v2
    ) ∧
    -- 11. V3_DEFOR_V1_EQV3_DEFOR_V2_p17 (LA17:674; HOL `V3_DEFOR_V1_EQV3_DEFOR_V2`)
    (∀ (a : ℝ) (v1 v2 : V3) (x1 x2 x5 x6 x3 : ℝ)
    ,
          v3DeforV1_p17 a v1 v2 x1 x2 x5 x6 x3 =
          v3DeforV2_p17 a x1 x2 x3 x5 x6 v1 v2
    ) ∧
    -- 12. LIFT_UPS_CONTINUOUS_p17 (LA17:680; HOL `LIFT_UPS_CONTINUOUS`)
    (∀ (v1 v2 : V3) (x1 x2 x6 : ℝ)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6),
          ContinuousAt (fun x2 => upsX x1 x2 x6) x2
    ) ∧
    -- 13. MK_PLANAR_REP_p17 (LA17:690; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 a : ℝ)
    ,
          mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 a - v0 =
          ((x1 + x3 - x5) / (2 * x1)) • (v1 - v0) +
            ((a / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) •
              cross3 (v1 - v0) (cross3 (v1 - v0) (v2 - v0))
    ) ∧
    -- 14. EYYPQDW_p17 (LA17:707; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x5 x6 s : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h5 : 0 < x5) (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (hx1 : x1 = dist v1 v0 ^ 2) (hx2 : x2 = dist v2 v0 ^ 2)
          (hx6 : x6 = dist v1 v2 ^ 2)
          (hups : 0 < upsX x1 x3 x5) (hs : s = 1 ∨ s = -1)
          (hv3 : v3 = mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 s),
          Coplanar ({v0, v1, v2, v3} : Set V3) ∧
          x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧
          ∃ t : ℝ, 0 < t ∧
            t • cross3 (v3 - v0) (v1 - v0) = s • cross3 (v1 - v0) (v2 - v0)
    ) ∧
    -- 15. MK_PLANAR_V3_DEFOR_V1_p17 (LA17:786; HOL `MK_PLANAR_V3_DEFOR_V1`)
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 a : ℝ)
    ,
          mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 a - v0 =
          v3DeforV1_p17 a (v1 - v0) (v2 - v0) x1 x2 x5 x6 x3
    ) ∧
    -- 16. MK_PLANAR_V3_DEFOR_V1_FUN_p17 (LA17:792; HOL `MK_PLANAR_V3_DEFOR_V1_FUN`)
    (∀ (v0 v1 v2 : V3) (x1 x2 x5 x6 s : ℝ)
    ,
          (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) =
          (fun x3 => v3DeforV1_p17 s (v1 - v0) (v2 - v0) x1 x2 x5 x6 x3 + v0)
    ) ∧
    -- 17. EYYPQDW2_p17 (LA17:800; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h5 : 0 < x5) (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (hx1 : x1 = dist v1 v0 ^ 2) (hx2 : x2 = dist v2 v0 ^ 2)
          (hx6 : x6 = dist v1 v2 ^ 2)
          (hups : 0 < upsX x1 x3 x5) (hs : s = 1 ∨ s = -1),
          ContinuousAt (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) x3
    ) ∧
    -- 18. MK_PLANAR_V3_DEFOR_V2_FUN_p17 (LA17:824; HOL `MK_PLANAR_V3_DEFOR_V2_FUN`)
    (∀ (v0 v1 : V3) (x1 x2 x3 x5 x6 s : ℝ)
    ,
          (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) =
          (fun v2 => v3DeforV2_p17 s x1 x2 x3 x5 x6 (v1 - v0) (v2 - v0) + v0)
    ) ∧
    -- 19. lemma30000_p17 (LA17:834; HOL `lemma30000`)
    (∀ (s x3 x5 : ℝ) (v0 v1 v2 : V3)
    ,
          (fun v2' => v3DeforV2_p17 s (‖v1 - v0‖ ^ 2) (‖v2 - v0‖ ^ 2) x3 x5
            (‖v1 - v2‖ ^ 2) (v1 - v0) (v2' - v0)) =
          (fun v2' => v3DeforV2_p17 s (‖v1 - v0‖ ^ 2) (‖v2 - v0‖ ^ 2) x3 x5
            (‖v1 - v2‖ ^ 2) (v1 - v0) v2') ∘ fun v2 : V3 => v2 - v0
    ) ∧
    -- 20. EYYPQDW3_p17 (LA17:843; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h5 : 0 < x5) (h6 : 0 < x6)
          (hnc : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (hx1 : x1 = dist v1 v0 ^ 2) (hx2 : x2 = dist v2 v0 ^ 2)
          (hx6 : x6 = dist v1 v2 ^ 2)
          (hups : 0 < upsX x1 x3 x5) (hs : s = 1 ∨ s = -1),
          ContinuousAt (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) v2
    ) ∧
    -- 21. SUR_MOD_FUN_p17 (LA17:876; HOL `SUR_MOD_FUN`)
    (∀ (k p p' : ℕ) (hk : k ≠ 0)
    ,
          ∃ i : ℕ, (i + p) % k = p' % k
    ) ∧
    -- 22. TRANS_DIAG_p17 (LA17:888; HOL `TRANS_DIAG`)
    (∀ (k i p p' q q' : ℕ) (hk : k ≠ 0)
          (h1 : (i + p) % k = p' % k) (h2 : p' + q = p + q'),
          (i + q) % k = q' % k
    ) ∧
    -- 23. scs_components_p17 (LA17:898; no HOL anchor line in file docstring)
    (∀ (s : ScsV39)
    ,
          ScsV39.mk s.k s.d s.a s.am s.bm s.b s.J s.lo s.hi s.str = s
    ) ∧
    -- 24. scs_inj_p17 (LA17:904; no HOL anchor line in file docstring)
    (∀ (s s' : ScsV39) (h1 : scsBasicV39 s) (h1' : scsBasicV39 s')
          (hd : s.d = s'.d) (hk : s.k = s'.k) (ha : s.a = s'.a) (hb : s.b = s'.b),
          s = s'
    ) ∧
    -- 25. DIAG_PSORT1_p17 (LA17:910 (autoImplicit parameter leak p'; statement = probe printer dump verbatim (complete signature)); HOL `DIAG_PSORT1`)
    (∀ {p' : ℕ} (k i p i' j q' q : ℕ),
          k ≠ 0 →
            (i + p) % k = p' % k →
              p' + q = p + q' → psort k (i', j) = psort k (p, q) → psort k (i + i', i + j) = psort k (p', q')
    ) ∧
    -- 26. DIAG_PSORT2_p17 (LA17:929 (autoImplicit parameter leak p'; statement = probe printer dump verbatim (complete signature)); HOL `DIAG_PSORT2`)
    (∀ {p' : ℕ} (k i p i' j q' q : ℕ),
          k ≠ 0 →
            (i + p) % k = p' % k →
              p' + q = p + q' → psort k (i + i', i + j) = psort k (p', q') → psort k (i', j) = psort k (p, q)
    ) ∧
    -- 27. DIAG_PSORT_p17 (LA17:950 (autoImplicit parameter leak p'; statement = probe printer dump verbatim (complete signature)); HOL `DIAG_PSORT`)
    (∀ {p' : ℕ} (k i p i' j q' q : ℕ),
          k ≠ 0 →
            (i + p) % k = p' % k →
              p' + q = p + q' → (psort k (i + i', i + j) = psort k (p', q') ↔ psort k (i', j) = psort k (p, q))
    ) ∧
    -- 28. TRANS_DIAG_SCS_p17 (LA17:959; no HOL anchor line in file docstring)
    (∀ (k i' i j : ℕ) (hk : k ≠ 0)
    ,
          scsDiag k i' j ↔ scsDiag k (i + i') (i + j)
    ) ∧
    -- 29. A_EQ_PSORT_p17 (LA17:972; HOL `A_EQ_PSORT`)
    (∀ (s : ScsV39) (i j p q : ℕ) (his : isScsV39 s)
          (h : psort s.k (i, j) = psort s.k (p, q)),
          s.a i j = s.a p q
    ) ∧
    -- 30. B_EQ_PSORT_p17 (LA17:983; HOL `B_EQ_PSORT`)
    (∀ (s : ScsV39) (i j p q : ℕ) (his : isScsV39 s)
          (h : psort s.k (i, j) = psort s.k (p, q)),
          s.b i j = s.b p q
    ) ∧
    -- 31. PROPERTY_OF_K_SCS_p17 (LA17:995; HOL `PROPERTY_OF_K_SCS`)
    (∀ (s : ScsV39) (his : isScsV39 s)
    ,
          s.k ≠ 0 ∧ 0 < s.k ∧ 1 < s.k ∧ 2 < s.k
    ) ∧
    -- 32. PSORT_PERIODIC_p17 (LA17:1001; HOL `PSORT_PERIODIC`)
    (∀ (k i j : ℕ) (hk : k ≠ 0)
    ,
          psort k (i + k, j) = psort k (i, j) ∧ psort k (i, j + k) = psort k (i, j)
    ) ∧
    -- 33. DIAG_NOT_PSORT_p17 (LA17:1010; no HOL anchor line in file docstring)
    (∀ (k i j : ℕ) (hk : k ≠ 0) (hd : scsDiag k i j)
          (i' : ℕ),
          ¬ (psort k (i, j) = psort k (i', i' + 1))
    ) ∧
    -- 34. YRTAFYH_p17 (LA17:1129; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (i j : ℕ), isScsV39 s → scsBasicV39 s →
          3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
          isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j)
    ) ∧
    -- 35. STAB_IS_SCS_p17 (LA17:1159; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (i j : ℕ) (his : isScsV39 s)
          (hbas : scsBasicV39 s) (hk : 3 < s.k) (hdiag : scsDiag s.k i j)
          (ha : s.a i j ≤ cstab),
          isScsV39 (scsStabDiagV39 s i j)
    ) ∧
    -- 36. COMPACT_SPHERE_0_p17 (LA17:1171; HOL `COMPACT_SPHERE_0`)
    (∀ (a : ℝ)
    ,
          IsCompact {x : V3 | ‖x‖ = a}
    ) ∧
    -- 37. SEPARATE_CLOSED_CONES_p17 (LA17:1246; no HOL anchor line in file docstring)
    (∀ (c d : Set V3) (hc : conicP17 c)
          (hcc : IsClosed c) (hd : conicP17 d) (hdc : IsClosed d)
          (hint : c ∩ d ⊆ ({0} : Set V3)),
          ∃ e : ℝ, 0 < e ∧ ∀ x ∈ c, ∀ y ∈ d, dist x y ≥ e * max ‖x‖ ‖y‖
    ) ∧
    -- 38. AFF_GE_1_1_0_p17 (LA17:1267; HOL `AFF_GE_1_1_0`)
    (∀ (v : V3) (hv : v ≠ (0:V3))
    ,
          affGe ({0} : Set V3) {v} = {y : V3 | ∃ t : ℝ, 0 ≤ t ∧ y = t • v}
    ) ∧
    -- 39. AFF_GE_1_2_0_p17 (LA17:1305; HOL `AFF_GE_1_2_0`)
    (∀ (v w : V3) (hv : v ≠ (0:V3)) (hw : w ≠ (0:V3))
    ,
          affGe ({0} : Set V3) {v, w} =
          {y : V3 | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • v + b • w}
    ) ∧
    -- 40. CONIC_AFF_GE_0_p17 (LA17:1373; no HOL anchor line in file docstring)
    (∀ (s : Set V3) (hfin : s.Finite) (h0 : (0:V3) ∉ s)
    ,
          conicP17 (affGe ({0} : Set V3) s)
    ) ∧
    -- 41. GMLWKPK_p17 (LA17:2065; no HOL anchor line in file docstring)
    (∀ (x : V3) (V : Set V3) (E : Set (Set V3)) (hE : Graph E)
    ,
          fan7 x V E ↔
          ∀ e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, ∀ e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}},
            (e1 ∩ e2 = ∅ → affGe {x} e1 ∩ affGe {x} e2 = ({x} : Set V3)) ∧
              (∀ v : V3, e1 ∩ e2 = {v} →
                affGe {x} e1 ∩ affGe {x} e2 = affGe {x} ({v} : Set V3))
    ) ∧
    -- 42. GMLWKPK_ALT_p17 (LA17:2074; no HOL anchor line in file docstring)
    (∀ (x : V3) (V : Set V3) (E : Set (Set V3)) (hE : Graph E)
          (hx : ∀ e ∈ E, x ∉ e),
          fan7 x V E ↔
          ((∀ e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, ∀ e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}},
              e1 ∩ e2 = ∅ → affGe {x} e1 ∩ affGe {x} e2 = ({x} : Set V3)) ∧
            (∀ e1 ∈ E, ∀ e2 ∈ E, ∀ v : V3, e1 ∩ e2 = {v} →
              affGe {x} e1 ∩ affGe {x} e2 = affGe {x} ({v} : Set V3)))
    ) ∧
    -- 43. GMLWKPK_SIMPLE_p17 (LA17:2085; no HOL anchor line in file docstring)
    (∀ (V : Set V3) (E : Set (Set V3)) (x : V3)
          (hsup : ⋃₀ E ⊆ V) (hE : Graph E) (h6 : fan6 x V E)
          (hx : ∀ e ∈ E, x ∉ e),
          fan7 x V E ↔
          ∀ e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, ∀ e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}},
            e1 ∩ e2 = ∅ → affGe {x} e1 ∩ affGe {x} e2 = ({x} : Set V3)
    ) ∧
    -- 44. lemma_1_p17 (LA17:2094; no HOL anchor line in file docstring)
    (∀ (x : V3) (e : ℝ) (hx : x ≠ (0:V3)) (he : 0 < e)
    ,
          ∃ d : ℝ, 0 < d ∧ ∀ x' : V3, dist x x' < d →
          ∀ z' ∈ affGe ({0} : Set V3) {x'}, ∃ z ∈ affGe ({0} : Set V3) {x},
            ‖z' - z‖ ≤ e * ‖z‖
    ) ∧
    -- 45. lemma_2_p17 (LA17:2195; no HOL anchor line in file docstring)
    (∀ (x y : V3) (e : ℝ)
          (hnc : ¬ Collinear ℝ ({0, x, y} : Set V3)) (he : 0 < e),
          ∃ d : ℝ, 0 < d ∧ ∀ x' y' : V3, dist x x' < d → dist y y' < d →
          ∀ z' ∈ affGe ({0} : Set V3) {x', y'}, ∃ z ∈ affGe ({0} : Set V3) {x, y},
            ‖z' - z‖ ≤ e * ‖z‖
    ) ∧
    -- 46. MINIMIZE_OVER_2_p17 (LA17:2321; HOL `MINIMIZE_OVER_2`)
    (∀ {P Q : ℝ → Prop}
          (h1 : ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → P t)
          (h2 : ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → Q t),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → P t ∧ Q t
    ) ∧
    -- 47. MINIMIZE_OVER_STRONGER_p17 (LA17:2332; HOL `MINIMIZE_OVER_STRONGER`)
    (∀ {P Q : ℝ → Prop} (hPQ : ∀ t : ℝ, P t → Q t)
          (h1 : ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → P t),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e → Q t
    ) ∧
    -- 48. FAN7_SMALL_DEFORMATION_p17 (LA17:2628; no HOL anchor line in file docstring)
    (∀ (V : Set V3) (E : Set (Set V3)) (a b : ℝ)
          (phii : V3 → ℝ → V3) (hdef : Deformation phii V a b) (hfan : FAN 0 V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t → t < e →
          fan7 (0:V3) ((fun v : V3 => phii v t) '' V)
            ((fun e' => (fun v : V3 => phii v t) '' e') '' E)
    ) ∧
    -- 49. XRECQNS_p17 (LA17:3041; no HOL anchor line in file docstring)
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (f : V3 → ℝ → V3)
          (hdef : Deformation f V a b) (hfan : FAN 0 V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t → t < e →
          FAN (0:V3) ((fun v : V3 => f v t) '' V)
            ((fun e' => (fun v : V3 => f v t) '' e') '' E)
    ) :=
    ⟨MOD_EQ_MOD_SHIFT_p17, SGIN_POW_EQ_p17, EYYPQDW_COPLANAR_p17, EYYPQDW_NORMV3_p17,
      EYYPQDW_NORM_V3_V1_p17, EYYPQDW_SCALAR_POS_p17, LIFT_CONTINUOUS_ATREAL_p17,
      LIFT_CONTINUOUS_ATREAL_I_p17, EYYPQDW_CONTINUOUS_AT_X_p17, EYYPQDW_CONTINUOUS_AT_V_p17,
      V3_DEFOR_V1_EQV3_DEFOR_V2_p17, LIFT_UPS_CONTINUOUS_p17, MK_PLANAR_REP_p17, EYYPQDW_p17,
      MK_PLANAR_V3_DEFOR_V1_p17, MK_PLANAR_V3_DEFOR_V1_FUN_p17, EYYPQDW2_p17,
      MK_PLANAR_V3_DEFOR_V2_FUN_p17, lemma30000_p17, EYYPQDW3_p17, SUR_MOD_FUN_p17,
      TRANS_DIAG_p17, @scs_components_p17, scs_inj_p17, @DIAG_PSORT1_p17, @DIAG_PSORT2_p17,
      @DIAG_PSORT_p17, TRANS_DIAG_SCS_p17, A_EQ_PSORT_p17, B_EQ_PSORT_p17,
      @PROPERTY_OF_K_SCS_p17, PSORT_PERIODIC_p17, DIAG_NOT_PSORT_p17, YRTAFYH_p17,
      STAB_IS_SCS_p17, COMPACT_SPHERE_0_p17, SEPARATE_CLOSED_CONES_p17, AFF_GE_1_1_0_p17,
      AFF_GE_1_2_0_p17, CONIC_AFF_GE_0_p17, GMLWKPK_p17, GMLWKPK_ALT_p17, GMLWKPK_SIMPLE_p17,
      @lemma_1_p17, @lemma_2_p17, MINIMIZE_OVER_2_p17, MINIMIZE_OVER_STRONGER_p17,
      FAN7_SMALL_DEFORMATION_p17, XRECQNS_p17⟩

#print axioms la17_capstone_w1
/-! ### Incremental delta capstones la14/la37/la28/la34/la6 (lane
capstone-refresh-w2, 2026-11-04, roadmap M0b second item): the 45 exits
that became clean after the w1 baseline (HEAD 4a8f8914) are re-exposed as
ONE conjunction per module and the five `have hla{14b,37b,28b,34b,6}` lines
in Assembly.textCapstone pull the capstone proof terms into the e2e cone
(pure insertion there too, after hla17; the w1 capstones stay wired).
Delta definition (measured, not assumed): current source declaration kind
is `theorem`, current `#print axioms` face is exactly the standard three
[propext, Classical.choice, Quot.sound] with no sorryAx (all 45 delta exits
are individually exactly standard three), the exit was not already a
conjunct of the module's w1 capstone, and it is not universe-polymorphic
or module-private.  The newly-closed set is the source-body sorry set
difference between HEAD 4a8f8914 and the current tree, restricted to
public `theorem` exports; counts match the four closing waves exactly:
LA14 W9+W10 5, LA37 B11 1, LA28 W7 14, LA34 W5 9, LA6 sweep-w3 16.
Statement drops follow the lv56 generator rules (module-private constant
`✝`, def-kind, universe-polymorphic statement); none fired here.
Extraction purely mechanical (gen_items.py): conjuncts are verbatim module
source signatures, bodies are the exit constants; the `set_option
maxHeartbeats 50000000 in` scope mirrors the existing large-conjunction
sections in this file.  Environment-alignment scopes mirror module-local
declarations so the verbatim signatures elaborate under the same name,
instance and open resolution as their source modules: LA37 carries the
module's own `attribute [-instance] dartDecEq2 dartDecEq3` (LocalAuto37:125)
and LA6 carries the module's own `open Kepler.Text.Fan` (LocalAuto6:48).
All five modules are already imported by this file (LA14 :485, LA28 :499,
LA34 :505, LA37 :508, LA6 :511), so zero import changes.  The exact cone
increment is re-measured at the orchestrator e2e gate. -/


set_option maxHeartbeats 50000000 in

/-- LA14 incremental capstone (lane capstone-refresh-w2,
2026-11-04): the public top-level LocalAuto14 theorem exits that became
clean after the w1 baseline (HEAD 4a8f8914) and are statable in
Kepler.Text, re-exposed as ONE conjunction so the Assembly `textCapstone`
cone can consume them (5 of the 5 newly-closed exits; 0
dropped per the workorder's no-forcing rule "抽不出/不一致 → 剔除并如实报",
mechanically detected from the `#print axioms` / `#check @` probe dumps
and the module source; each drop is named below with its reason --
0 carry a sorryAx axiom face or a non-standard axiom, the
remainder are mechanical statement drops).  Provenance: these exits were dropped from `la14_capstone_w1` at w1 generation as sorryAx-carrying and became clean in wave W9+W10; the existing `la14_capstone_w1` is left untouched (incremental, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA14 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA14
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la14_capstone_w2 :
    -- 1. YBTASCZ1_p14 (LA14:1757; no HOL anchor line in file docstring)
    (∀ (u : ℕ → V3) (r j : ℕ) (hj : j ≤ r) (hr : 1 ≤ r)
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3))
          (h3 : cyclicSet (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)))
          (h4 : ∀ i, i < r →
            azimCycle_p14 (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)) (u i) = u (i + 1)),
          ∀ i, i < j →
          azim 0 (cross3 (u 0) (u 1)) (u 0) (u i) < azim 0 (cross3 (u 0) (u 1)) (u 0) (u j)
    ) ∧
    -- 2. YBTASCZ2_p14 (LA14:1839; no HOL anchor line in file docstring)
    (∀ (u : ℕ → V3) (r i j : ℕ) (hij : i < j) (hj : j ≤ r) (hr : 1 ≤ r)
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3))
          (h3 : cyclicSet (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)))
          (h4 : ∀ i, i < r →
            azimCycle_p14 (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)) (u i) = u (i + 1)),
          azim 0 (cross3 (u 0) (u 1)) (u i) (u j) < Real.pi
    ) ∧
    -- 3. YBTASCZ3_p14 (LA14:1864; no HOL anchor line in file docstring)
    (∀ (u : ℕ → V3) (r i j : ℕ) (hij : i < j) (hj : j ≤ r) (hr : 1 ≤ r)
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3))
          (h3 : cyclicSet (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)))
          (h4 : ∀ i, i < r →
            azimCycle_p14 (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)) (u i) = u (i + 1)),
          0 < azim 0 (cross3 (u 0) (u 1)) (u i) (u j)
    ) ∧
    -- 4. zlz_wedge_refl_p14 (LA14:3621; no HOL anchor line in file docstring)
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (f : V3 → ℝ → V3)
          (h1 : ConvexLocalFan V E FF) (h2 : Generic V E) (h3 : Deformation f V a b)
          (h4 : ∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
            interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi),
          ∀ v w : V3, w ∈ V → v ∈ ({w, rhoNode1 FF w, ivsRhoNode1 FF w} : Set V3) →
          ∃ e : ℝ, 0 < e ∧ ∀ t, -e < t ∧ t < e →
            f v t ∈ wedgeInFanGe (f w t, f (rhoNode1 FF w) t)
              ((fun s => (fun v => f v t) '' s) '' E)
    ) ∧
    -- 5. zlz_wedge_open_p14 (LA14:3666; no HOL anchor line in file docstring)
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (f : V3 → ℝ → V3)
          (h1 : ConvexLocalFan V E FF) (h2 : Generic V E) (h3 : Deformation f V a b)
          (h4 : ∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
            interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi),
          ∀ v w : V3, v ∈ V → w ∈ V →
          v ∈ Kepler.Geom.wedge 0 w (rhoNode1 FF w) (ivsRhoNode1 FF w) →
          ∃ e : ℝ, 0 < e ∧ ∀ t, -e < t ∧ t < e →
            f v t ∈ wedgeInFanGe (f w t, f (rhoNode1 FF w) t)
              ((fun s => (fun v => f v t) '' s) '' E)
    ) :=
    ⟨YBTASCZ1_p14, YBTASCZ2_p14, YBTASCZ3_p14, @zlz_wedge_refl_p14, zlz_wedge_open_p14
⟩

#print axioms la14_capstone_w2


attribute [-instance] dartDecEq2 dartDecEq3 in
set_option maxHeartbeats 50000000 in

/-- LA37 incremental capstone (lane capstone-refresh-w2,
2026-11-04): the public top-level LocalAuto37 theorem exits that became
clean after the w1 baseline (HEAD 4a8f8914) and are statable in
Kepler.Text, re-exposed as ONE conjunction so the Assembly `textCapstone`
cone can consume them (1 of the 1 newly-closed exits; 0
dropped per the workorder's no-forcing rule "抽不出/不一致 → 剔除并如实报",
mechanically detected from the `#print axioms` / `#check @` probe dumps
and the module source; each drop is named below with its reason --
0 carry a sorryAx axiom face or a non-standard axiom, the
remainder are mechanical statement drops).  Provenance: these exits were dropped from `la37_capstone_w1` at w1 generation as sorryAx-carrying and became clean in wave B11; the existing `la37_capstone_w1` is left untouched (incremental, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA37 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA37
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la37_capstone_w2 :
    -- 1. SUB_LUNAR_DEFORM_LEMMA_p37 (LA37:2250; no HOL anchor line in file docstring)
    (∀ {a b : ℝ} {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {f : V3 → ℝ → V3} {u v w : V3}
          (_hV : V.Finite) (_hcf : ConvexLocalFan V E FF) (_hl : Lunar v w V E)
          (_hE : ∀ x ∈ E, x ⊆ V) (_hu0 : f u 0 = u) (_hcu : ContinuousAt (f u) 0)
          (_hang : interiorAngle1 0 FF v < Real.pi) (_ha : a < 0) (_hb : 0 < b)
          (_hu : u ∈ V) (_hv : u ≠ v) (_hw : u ≠ w)
          (_hpin : ∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u')
          (_haff : ∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          Lunar v w ((fun z => f z t) '' V) ((fun s => (fun z => f z t) '' s) '' E)
    ) :=
    @SUB_LUNAR_DEFORM_LEMMA_p37

#print axioms la37_capstone_w2


set_option maxHeartbeats 50000000 in

/-- LA28 incremental capstone (lane capstone-refresh-w2,
2026-11-04): the public top-level LocalAuto28 theorem exits that became
clean after the w1 baseline (HEAD 4a8f8914) and are statable in
Kepler.Text, re-exposed as ONE conjunction so the Assembly `textCapstone`
cone can consume them (14 of the 14 newly-closed exits; 0
dropped per the workorder's no-forcing rule "抽不出/不一致 → 剔除并如实报",
mechanically detected from the `#print axioms` / `#check @` probe dumps
and the module source; each drop is named below with its reason --
0 carry a sorryAx axiom face or a non-standard axiom, the
remainder are mechanical statement drops).  Provenance: these exits were dropped from `la28_capstone_w1` at w1 generation as sorryAx-carrying and became clean in wave W7; the existing `la28_capstone_w1` is left untouched (incremental, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA28 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA28
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la28_capstone_w2 :
    -- 1. DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28 (LA28:2626; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)) =
          azim 0 v2 (rhoNode1 FF v2) (epPair_p28 FF v2)
    ) ∧
    -- 2. V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_p28 (LA28:2901; HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM`)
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
          ∀ a' : V3, (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (a', v1) ∈ FF
    ) ∧
    -- 3. DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28 (LA28:2938; HOL `DEFORMATION_AZIM_V3_DEFOR_SUB_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)) =
          azim 0 v1 (rhoNode1 FF v1) (epPair_p28 FF v1)
    ) ∧
    -- 4. V3_DEFOR_EQ_IN_FF_SUC_MK_p28 (LA28:3156; HOL `V3_DEFOR_EQ_IN_FF_SUC_MK`)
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
          ∀ a' : V3,
          (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (w (l + 1), a') ∈ FF
    ) ∧
    -- 5. V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_p28 (LA28:3199; HOL `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM`)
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
          epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t) =
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
    ) ∧
    -- 6. DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28 (LA28:3268; HOL `DEFORMATION_AZIM_V3_DEFOR_SUC_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + 1)) t)) =
          azim 0 (w (l + 1)) (rhoNode1 FF (w (l + 1))) (epPair_p28 FF (w (l + 1)))
    ) ∧
    -- 7. V3_DEFOR_EQ_IN_FF_NOT_MK_p28 (LA28:3487 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `V3_DEFOR_EQ_IN_FF_NOT_MK`)
    (∀ {v : Kepler.Geom.V3} (s : Kepler.Text.ScsV39) (w : ℕ → Kepler.Geom.V3)
          (k l : ℕ) (v1 v2 : Kepler.Geom.V3) (x1 x2 x5 a e t : ℝ) (FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3))
          (V : Set Kepler.Geom.V3),
          3 < k →
            s.k = k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  w l = v2 →
                    w (l + k - 1) = v1 →
                      0 < x1 →
                        0 < x2 →
                          0 < x5 →
                            ¬Collinear ℝ {0, v1, v2} →
                              ‖v1‖ ^ 2 = x1 →
                                ‖v2‖ ^ 2 = x2 →
                                  ‖v2 - v1‖ ^ 2 = x5 →
                                    a = -1 →
                                      0 < e →
                                        -e < t →
                                          (∀ (r : ℝ) (i : ℕ),
                                              -e < r ∧ r < e ∧ ¬i % k = l % k →
                                                Kepler.Text.v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i) →
                                            t < e →
                                              (Set.range fun i => (w i, w (i + 1))) = FF →
                                                Set.range w = V →
                                                  v ≠ v1 →
                                                    v ≠ v2 →
                                                      v ≠ w (l + 1) →
                                                        v ∈ V →
                                                          ∀ (a' : Kepler.Geom.V3),
                                                            (Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t, a') ∈
                                                                Kepler.Text.deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
                                                              (v, a') ∈ FF
    ) ∧
    -- 8. V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28 (LA28:3508 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM`)
    (∀ {v : Kepler.Geom.V3} (s : Kepler.Text.ScsV39) (w : ℕ → Kepler.Geom.V3)
          (k l : ℕ) (v1 v2 : Kepler.Geom.V3) (x1 x2 x5 a e t : ℝ) (FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3))
          (V : Set Kepler.Geom.V3),
          3 < k →
            s.k = k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  w l = v2 →
                    w (l + k - 1) = v1 →
                      0 < x1 →
                        0 < x2 →
                          0 < x5 →
                            ¬Collinear ℝ {0, v1, v2} →
                              ‖v1‖ ^ 2 = x1 →
                                ‖v2‖ ^ 2 = x2 →
                                  ‖v2 - v1‖ ^ 2 = x5 →
                                    a = -1 →
                                      0 < e →
                                        -e < t →
                                          (∀ (r : ℝ) (i : ℕ),
                                              -e < r ∧ r < e ∧ ¬i % k = l % k →
                                                Kepler.Text.v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i) →
                                            t < e →
                                              (Set.range fun i => (w i, w (i + 1))) = FF →
                                                Set.range w = V →
                                                  v ≠ v1 →
                                                    v ≠ v2 →
                                                      v ≠ w (l + 1) →
                                                        v ∈ V →
                                                          ∀ (a' : Kepler.Geom.V3),
                                                            (a', Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ∈
                                                                Kepler.Text.deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
                                                              (a', v) ∈ FF
    ) ∧
    -- 9. DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28 (LA28:3528; HOL `DEFORMATION_AZIM_V3_DEFOR_NOT_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ≠ v1 ∧ v ≠ v2 ∧ v ≠ w (l + 1) ∧
            v ∈ V →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
          azim 0 v (rhoNode1 FF v) (epPair_p28 FF v)
    ) ∧
    -- 10. DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28 (LA28:3747; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
          azim 0 v (rhoNode1 FF v) (epPair_p28 FF v)
    ) ∧
    -- 11. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28 (LA28:3830; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK`)
    (∀ (s : ScsV39) (k : ℕ)
          (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
          (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) = interiorAngle1 0 FF v
    ) ∧
    -- 12. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28 (LA28:3853; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK`)
    (∀ (s : ScsV39) (k : ℕ)
          (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
          (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V ∧
            interiorAngle1 0 FF v = Real.pi →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi
    ) ∧
    -- 13. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (LA28:5975; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES`)
    (∀ (s : ScsV39)
          (k : ℕ) (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
          (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) = interiorAngle1 0 FF v
    ) ∧
    -- 14. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28 (LA28:6000; no HOL anchor line in file docstring)
    (∀ (s : ScsV39)
          (k : ℕ) (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
          (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V ∧
            interiorAngle1 0 FF v = Real.pi →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ≤ Real.pi
    ) :=
    ⟨DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28, V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_p28,
      DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28, V3_DEFOR_EQ_IN_FF_SUC_MK_p28,
      V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_p28, DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28,
      V3_DEFOR_EQ_IN_FF_NOT_MK_p28, V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28,
      DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28, DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28⟩

#print axioms la28_capstone_w2


set_option maxHeartbeats 50000000 in

/-- LA34 incremental capstone (lane capstone-refresh-w2,
2026-11-04): the public top-level LocalAuto34 theorem exits that became
clean after the w1 baseline (HEAD 4a8f8914) and are statable in
Kepler.Text, re-exposed as ONE conjunction so the Assembly `textCapstone`
cone can consume them (9 of the 9 newly-closed exits; 0
dropped per the workorder's no-forcing rule "抽不出/不一致 → 剔除并如实报",
mechanically detected from the `#print axioms` / `#check @` probe dumps
and the module source; each drop is named below with its reason --
0 carry a sorryAx axiom face or a non-standard axiom, the
remainder are mechanical statement drops).  Provenance: these exits were dropped from `la34_capstone_w1` at w1 generation as sorryAx-carrying and became clean in wave W5; the existing `la34_capstone_w1` is left untouched (incremental, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA34 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA34
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la34_capstone_w2 :
    -- 1. DEFORMATION_AZIM_V3_DEFOR_V1_p34 (LA34:3670; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)) = Real.pi
    ) ∧
    -- 2. DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34 (LA34:3758; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)) = Real.pi
    ) ∧
    -- 3. RHO_FUN_DEFORMATION_V3_DEFOR_p34 (LA34:4494; HOL `RHO_FUN_DEFORMATION_V3_DEFOR`)
    (∀ (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          rhoFun ‖(v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t) : V3)‖ < rhoFun ‖v2‖
    ) ∧
    -- 4. DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34 (LA34:4625; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬((l + 1) % k = j % k) → s.a l j < dist v2 (w j)),
          ∀ j, ¬(l % k = j % k) → ¬((l + 1) % k = j % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 5. DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES_p34 (LA34:4642; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) → s.a l j < dist v2 (w j)),
          ∀ j, ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 6. DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES_p34 (LA34:4714; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hkk : s.k = k) (hk : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, scsDiag k l i →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) < s.b l i
    ) ∧
    -- 7. DEFORMATION_DIST_LE_2_TWO_CASES_p34 (LA34:4744; HOL `DEFORMATION_DIST_LE_2_TWO_CASES`)
    (∀ (s : ScsV39) (k l i : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hlk : w (l + k - 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l i < dist v2 (w i))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hmod : (l + 1) % k = i % k),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          2 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 8. DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34 (LA34:4778; HOL `DEFORMATION_V3_DEFOR_EDGE_TWO_CASES`)
    (∀ (s : ScsV39) (k l i : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hlk : w (l + k - 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l i < dist v2 (w i))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hmod : (l + 1) % k = i % k),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) < dist v2 (w i)
    ) ∧
    -- 9. DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34 (LA34:5053; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hlk : w (l + k - 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l (l + 1) < dist v2 (w (l + 1)))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, ¬(i % k = l % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) ≤ s.b l i
    ) :=
    ⟨DEFORMATION_AZIM_V3_DEFOR_V1_p34, DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34,
      RHO_FUN_DEFORMATION_V3_DEFOR_p34, DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34,
      DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES_p34,
      DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES_p34, DEFORMATION_DIST_LE_2_TWO_CASES_p34,
      DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34,
      DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34⟩

#print axioms la34_capstone_w2


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- LA6 incremental capstone (lane capstone-refresh-w2,
2026-11-04): the public top-level LocalAuto6 theorem exits that became
clean after the w1 baseline (HEAD 4a8f8914) and are statable in
Kepler.Text, re-exposed as ONE conjunction so the Assembly `textCapstone`
cone can consume them (16 of the 16 newly-closed exits; 0
dropped per the workorder's no-forcing rule "抽不出/不一致 → 剔除并如实报",
mechanically detected from the `#print axioms` / `#check @` probe dumps
and the module source; each drop is named below with its reason --
0 carry a sorryAx axiom face or a non-standard axiom, the
remainder are mechanical statement drops).  Provenance: LA6 had no w1 capstone; this is its first capstone and covers only the exits newly cleaned by the LA6 sweep wave sweep-w3 (own-sorry 43 -> 27); the remaining 27 sorried exits are excluded.
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA6 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA6
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la6_capstone_w1 :
    -- 1. NOT_COLL_ORTHONORMAL (LA6:318; HOL `NOT_COLL_ORTHONORMAL`)
    (∀ {x y : V3} (h : ¬ Collinear3 0 x y)
    ,
          ∃ u : V3, u ∈ affineSpan ℝ ({0, x, y} : Set V3) ∧ ‖u‖ = 1 ∧ x ⬝ᵥ u = 0
    ) ∧
    -- 2. CONTINUOUS_FUN_DISTINCT_FINITE_SET (LA6:596; HOL `CONTINUOUS_FUN_DISTINCT_FINITE_SET`)
    (∀ {ff : V3 → ℝ → V3} {r : ℝ} {v0 : V3} (V : Set V3)
          (hV : V.Finite) (h1 : ∀ v1 ∈ V, v1 ≠ v0 → ff v0 r ≠ ff v1 r)
          (h2 : ∀ v ∈ insert v0 V, ContinuousAt (ff v) r),
          ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - r| < d → ∀ v1 ∈ V, v1 ≠ v0 → ff v0 t ≠ ff v1 t
    ) ∧
    -- 3. CONTINUOUS_ATREAL_INJ_PRESERVED (LA6:632; HOL `CONTINUOUS_ATREAL_INJ_PRESERVED`)
    (∀ {ff : V3 → ℝ → V3} {r : ℝ} (V : Set V3)
          (hV : V.Finite) (h1 : ∀ v1 ∈ V, ∀ v2 ∈ V, v1 ≠ v2 → ff v1 r ≠ ff v2 r)
          (h2 : ∀ v ∈ V, ContinuousAt (ff v) r),
          ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - r| < d →
          ∀ v1 ∈ V, ∀ v2 ∈ V, v1 ≠ v2 → ff v1 t ≠ ff v2 t
    ) ∧
    -- 4. CONTINUOUS_ATREAL_DISTINCT_FINITE (LA6:669; HOL `CONTINUOUS_ATREAL_DISTINCT_FINITE`)
    (∀ {ff : V3 → ℝ → V3} {r : ℝ} {v0 : V3} (V : Set V3)
          (hV : V.Finite) (h1 : ∀ v1 ∈ V, ff v1 r ≠ v0)
          (h2 : ∀ v ∈ V, ContinuousAt (ff v) r),
          ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - r| < d → ∀ v1 ∈ V, ff v1 t ≠ v0
    ) ∧
    -- 5. DIJ_AFF_GE_PARTITION (LA6:719; HOL `DIJ_AFF_GE_PARTITION`)
    (∀ {u v w : V3} (h : Disjoint ({u, v} : Set V3) ({w} : Set V3))
    ,
          affGe ({u, v} : Set V3) ({w} : Set V3) =
          {z | z ∈ affineSpan ℝ ({u, v} : Set V3)} ∪
            affGt ({u, v} : Set V3) ({w} : Set V3)
    ) ∧
    -- 6. AFF_GE_WEDGE_DISJOINTION (LA6:802; HOL `AFF_GE_WEDGE_DISJOINTION`)
    (∀ (v0 v1 w1 w2 : V3)
    ,
          affGe ({v0, v1} : Set V3) ({w1} : Set V3) ∩ wedge v0 v1 w1 w2 = ∅ ∧
          affGe ({v0, v1} : Set V3) ({w2} : Set V3) ∩ wedge v0 v1 w1 w2 = ∅
    ) ∧
    -- 7. AZIM_POS_IMP_CYCLIC_SET (LA6:919; HOL `AZIM_POS_IMP_CYCLIC_SET`)
    (∀ {v0 v1 w1 w2 : V3} (h : 0 < azim v0 v1 w1 w2)
    ,
          cyclicSet_p3 {w1, w2} v0 v1
    ) ∧
    -- 8. CROSS_PAIR_NOT_IN_FF (LA6:1043 (autoImplicit parameter leak v, w; statement = probe printer dump verbatim (complete signature)); HOL `CROSS_PAIR_NOT_IN_FF`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V → w ∈ V → v ≠ w → (∀ x ∈ FF, Kepler.Geom.affGt {0} {v, w} ⊆ Kepler.Text.wedgeInFanGt_p2 x E) → (v, w) ∉ FF
    ) ∧
    -- 9. FACE_MAP_ADD_SET2_EQ (LA6:1137; HOL `FACE_MAP_ADD_SET2_EQ`)
    (∀ {V : Set V3} {E : Set (Set V3)} (HS1 HS2 : Hypermap (V3 × V3)) (a b x y : V3)
          (hd : (x, y) ∈ dartsOfHyp_p2 (E ∪ {{a, b}}) V) (hya : y ≠ a) (hyb : y ≠ b)
          (hE1 : FAN 0 V E) (hE2 : FAN 0 V (E ∪ {{a, b}}))
          (hHS1 : IsHyp_p2 0 V (E ∪ {{a, b}}) HS1) (hHS2 : IsHyp_p2 0 V E HS2),
          HS1.faceMap (x, y) = HS2.faceMap (x, y)
    ) ∧
    -- 10. LOCAL_FACE_MAP_RHO_NODE1 (LA6:1178 (autoImplicit parameter leak x, y; statement = probe printer dump verbatim (complete signature)); HOL `LOCAL_FACE_MAP_RHO_NODE1`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {x y : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            ∀ (HS : Kepler.Text.Hypermap (Kepler.Geom.V3 × Kepler.Geom.V3)),
              Kepler.Text.IsHyp_p2 0 V E HS →
                (x, y) ∈ FF → HS.faceMap (x, y) = (Kepler.Text.rhoNode1_p2 FF x, Kepler.Text.rhoNode1_p2 FF y)
    ) ∧
    -- 11. LOCAL_FAN_SIMPLE_HYP (LA6:1237; HOL `LOCAL_FAN_SIMPLE_HYP`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p2 V E FF)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V E HS),
          HS.Simple
    ) ∧
    -- 12. WEDGE_IN_FAN_LOFA_DETER (LA6:1284 (autoImplicit parameter leak v, w; statement = probe printer dump verbatim (complete signature)); HOL `WEDGE_IN_FAN_LOFA_DETER`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              Kepler.Text.rhoNode1_p2 FF v = w →
                Kepler.Text.wedgeInFanGt_p2 (w, Kepler.Text.rhoNode1_p2 FF w) E =
                  Kepler.Text.wedge 0 w (Kepler.Text.rhoNode1_p2 FF w) v
    ) ∧
    -- 13. LOCAL_FAN_ORBIT_MAP_VITERFF (LA6:1328 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LOCAL_FAN_ORBIT_MAP_VITERFF`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V → ∀ (n : ℕ), ((Kepler.Text.rhoNode1_p2 FF)^[n] v, (Kepler.Text.rhoNode1_p2 FF)^[n + 1] v) ∈ FF
    ) ∧
    -- 14. WEDGE_IN_FAN_LOFA_DETER2 (LA6:1685 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `WEDGE_IN_FAN_LOFA_DETER2`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              Kepler.Text.wedgeInFanGt_p2 (v, Kepler.Text.rhoNode1_p2 FF v) E =
                Kepler.Text.wedge 0 v (Kepler.Text.rhoNode1_p2 FF v) (Kepler.Text.ivsRhoNode1_p2 FF v)
    ) ∧
    -- 15. AFF_SUB_PLANE (LA6:1698; HOL `AFF_SUB_PLANE`)
    (∀ (P : Set V3) (hP : plane_p2 P) {S : Set V3} (hS : S ⊆ P)
    ,
          ∀ z ∈ affineSpan ℝ S, z ∈ P
    ) ∧
    -- 16. LUNAR_DEFORM_PRESERVE_NORM (LA6:1745; no HOL anchor line in file docstring)
    (∀ {e1 e2 e3 : V3} (horth : Orthonormal3 e1 e2 e3)
          (t : ℝ) (x : V3),
          ‖lunarDeform e1 e2 e3 t x‖ = ‖x‖
    ) :=
    ⟨NOT_COLL_ORTHONORMAL, CONTINUOUS_FUN_DISTINCT_FINITE_SET, CONTINUOUS_ATREAL_INJ_PRESERVED,
      CONTINUOUS_ATREAL_DISTINCT_FINITE, DIJ_AFF_GE_PARTITION, AFF_GE_WEDGE_DISJOINTION,
      AZIM_POS_IMP_CYCLIC_SET, @CROSS_PAIR_NOT_IN_FF, FACE_MAP_ADD_SET2_EQ,
      @LOCAL_FACE_MAP_RHO_NODE1, @LOCAL_FAN_SIMPLE_HYP, @WEDGE_IN_FAN_LOFA_DETER,
      @LOCAL_FAN_ORBIT_MAP_VITERFF, @WEDGE_IN_FAN_LOFA_DETER2, AFF_SUB_PLANE,
      LUNAR_DEFORM_PRESERVE_NORM⟩

#print axioms la6_capstone_w1
/-! ### Residual clean-exit capstones la28/la34/la6 (lane capstone-w3,
2026-11-04, roadmap M0b third item): every remaining clean public exit of
LA28 / LA34 / LA6 that had NEVER been materialised into any capstone is
re-exposed as ONE conjunction per module (la28_capstone_w3 /
la34_capstone_w3 / la6_capstone_w2) and the three `have hla{28c,34c,6b}`
lines in Assembly.textCapstone pull the capstone proof terms into the e2e
cone (pure insertion there too, after hla6; the w1 and w2 capstones stay
wired).  Delta definition (measured at the lane HEAD, not assumed): the
public top-level `theorem` exports of the module whose probed `#print
axioms` face is exactly the standard three [propext, Classical.choice,
Quot.sound] (no sorryAx), whose statement declares no module-private
constant, whose declaration kind is `theorem`, and which is not
universe-polymorphic, MINUS the conjunct name set of every existing
capstone of the module (LA28 w1 42 + w2 14, LA34 w1 52 + w2 9, LA6 w1
16).  Counts at HEAD da9b5fd4: LA28 50, LA34 28, LA6 73 (151 total; the
workorder's rough 64/37/89 expectation only subtracted the w1 capstones
and re-counted the 14/9/16 w2 exits; strict dedup as required gives
50/28/73).  All 151 are individually exactly standard three; no delta
candidate was dropped by the mechanical statement filters (module-private
`✝`, def-kind, universe-polymorphic) -- those filters only remove exits
that are not part of the clean-statability set in the first place.
Extraction purely mechanical (gen_items.py): conjuncts are verbatim module
source signatures, bodies are the exit constants; the `set_option
maxHeartbeats 50000000 in` scope mirrors the existing large-conjunction
sections in this file.  Environment-alignment scopes mirror module-local
declarations so the verbatim signatures elaborate under the same name and
open resolution as their source modules: LA6 carries the module's own
`open Kepler.Text.Fan` (LocalAuto6:48); LA28 and LA34 need none.  All
three modules are already imported by this file, so zero import changes.
The exact cone increment is re-measured at the orchestrator e2e gate. -/


set_option maxHeartbeats 50000000 in

/-- LA28 w3 capstone (lane capstone-w3, 2026-11-04,
roadmap M0b third item): every public top-level LocalAuto28 theorem exit
that is clean and statable in Kepler.Text and was never a conjunct of an
existing capstone, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume it (50 of the 50 w3 delta exits;
0 dropped per the workorder's no-forcing rule "抽不出/不一致 →
剔除并如实报", mechanically detected from the `#print axioms` /
`#check @` probe dumps and the module source; each drop is named below
with its reason).  Clean means the probed `#print axioms` face is exactly
[propext, Classical.choice, Quot.sound] (no sorryAx, no other axiom), the
statement declares no module-private constant, the declaration kind is
`theorem`, and the statement is not universe-polymorphic.  Provenance:
the exit set is the residual workorder sweep (`#print axioms` exactly the standard three at the lane HEAD) minus the conjunct names of every existing capstone of this module (la28_capstone_w1/w2); the existing capstones are left untouched (pure insertion, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA28 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA28
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la28_capstone_w3 :
    -- 1. NORM_LE_2_IN_BBS_p28 (LA28:185; HOL `NORM_LE_2_IN_BBS`)
    (∀ (s : ScsV39) (w : ℕ → V3) (l : ℕ) (h : BBsV39 s w)
    ,
          2 ≤ ‖w l‖
    ) ∧
    -- 2. MMS_IMP_BBS_p28 (LA28:193; HOL `MMS_IMP_BBS`)
    (∀ (s : ScsV39) (w : ℕ → V3) (h : w ∈ MMsV39 s)
    ,
          BBsV39 s w
    ) ∧
    -- 3. MMS_IMP_BBPRIME_p28 (LA28:198; HOL `MMS_IMP_BBPRIME`)
    (∀ (s : ScsV39) (w : ℕ → V3) (h : w ∈ MMsV39 s)
    ,
          w ∈ BBprimeV39 s
    ) ∧
    -- 4. DEFORMATION_DIST_LE_MK_A_p28 (LA28:888; HOL `DEFORMATION_DIST_LE_MK_A`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
          (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k) (hk3 : 3 < k)
          (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)),
          ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
            s.a l i < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 5. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28 (LA28:903; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
          (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧
          ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) →
          s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 6. DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28 (LA28:984; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, scsDiag k l i → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 7. V3_DEFOR_IN_AFF_GT_V1_MK_p28 (LA28:1014; HOL `V3_DEFOR_IN_AFF_GT_V1_MK`)
    (∀ (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
          (haff : v2 ∈ affGt {0} {v1, w}),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ∈ affGt {0} {v1, w}
    ) ∧
    -- 8. V3_DEFOR_INCREASING_IN_ANGLE_p28 (LA28:1182; HOL `V3_DEFOR_INCREASING_IN_ANGLE`)
    (∀ (v1 v2 w : V3) (x1 x2 x5 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hncw : ¬ Collinear ℝ ({0, v1, w} : Set V3))
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (haff : v2 ∈ affGt {0} {v1, w}),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist v2 w < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) w
    ) ∧
    -- 9. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28 (LA28:1323; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
          (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (l + 1) % k = j % k) (haj : s.a l j = dist v2 (w j)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          s.a l j < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)
    ) ∧
    -- 10. DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28 (LA28:1368; HOL `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
          (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (l + 1) % k = j % k) (haj : s.a l j = dist v2 (w j))
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬((l + 1) % k = i % k) → s.a l i < dist v2 (w i)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
          s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 11. DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28 (LA28:1520; HOL `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))}),
          ∀ j : ℕ, l % k = (j + 1) % k → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j
    ) ∧
    -- 12. DIST_V3_DEFOR_EDGE_SUC_p28 (LA28:1567; HOL `DIST_V3_DEFOR_EDGE_SUC`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j
    ) ∧
    -- 13. DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28 (LA28:1627; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i : ℕ, ¬(l % k = i % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 14. DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28 (LA28:1660; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + k - 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (l + 1) % k = j % k) (hlt : dist v2 (w j) < s.b l j)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 15. DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28 (LA28:1709; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1),
          ∀ i : ℕ, ¬(i % k = l % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 16. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_p28 (LA28:1720; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
          0 < dist (v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 17. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28 (LA28:1758; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i
    ) ∧
    -- 18. V3_DEFOR_DEFORMATION_V5_p28 (LA28:3881; HOL `V3_DEFOR_DEFORMATION_V5`)
    (∀ (v1 v2 : V3) (x1 x2 x5 : ℝ) (V : Set V3)
          (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5),
          ∃ ε : ℝ, 0 < ε ∧ Deformation (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2) V (-ε) ε
    ) ∧
    -- 19. DEFORMATION_LUNAR_AFFINE_HULL_MK_p28 (LA28:4045 (autoImplicit parameter leak FF; statement = probe printer dump verbatim (complete signature)); HOL `DEFORMATION_LUNAR_AFFINE_HULL_MK`)
    (∀ {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)}
          (s : Kepler.Text.ScsV39) (k : ℕ) (w : ℕ → Kepler.Geom.V3) (l j : ℕ) (v1 v2 v w1 : Kepler.Geom.V3) (x1 x2 x5 a : ℝ)
          (E : Set (Set Kepler.Geom.V3)) (V : Set Kepler.Geom.V3),
          s.k = k →
            3 < k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  Kepler.Geom.azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
                    ¬Collinear ℝ {0, w (l + 1), w (l + (s.k - 1))} →
                      w l ∈ Kepler.Geom.affGt {0} {w (l + 1), w (l + (s.k - 1))} →
                        j % k = (l + 1) % k →
                          s.a j l = dist (w j) (w l) →
                            dist (w j) (w l) < s.b j l →
                              (∀ (i : ℕ), Kepler.Text.scsDiag k l i → 4 * Kepler.Text.h0 < s.b l i) →
                                (∀ (i : ℕ), Kepler.Text.scsDiag k l i → s.a l i < dist (w l) (w i)) →
                                  (∀ (i : ℕ), ¬s.J l i) →
                                    w l = v2 →
                                      w (l + k - 1) = v1 →
                                        ‖v1‖ ^ 2 = x1 →
                                          ‖v2‖ ^ 2 = x2 →
                                            ‖v2 - v1‖ ^ 2 = x5 →
                                              a = -1 →
                                                (Set.range fun i => (w i, w (i + 1))) = FF →
                                                  Set.range w = V →
                                                    v ≠ v2 →
                                                      w1 ≠ v2 →
                                                        (Set.range fun i => {w i, w (i + 1)}) = E →
                                                          Kepler.Text.Lunar v w1 V E →
                                                            ∃ ε,
                                                              0 < ε ∧
                                                                ∀ t ∈ Set.Ioo (-ε) ε,
                                                                  Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈
                                                                    affineSpan ℝ {0, v, w1, v2}
    ) ∧
    -- 20. CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28 (LA28:4199; HOL `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k : ℕ)
          (v1 v2 : V3) (a x1 x5 x2 e1 : ℝ) (V : Set V3)
          (hk : s.k = k) (hV : Set.range w = V) (hs : isScsV39 s) (hk3 : 3 < k)
          (hbb : BBsV39 s w)
          (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
            BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)),
          ∀ t : ℝ, 0 < t ∧ t < e1 →
          Nat.card (Set.range fun i : ℕ =>
              (v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t,
               v3DeforV5_p28 a x1 x5 x2 v1 v2 (w (i + 1)) t)) =
          Nat.card (Set.range fun i : ℕ => (w i, w (i + 1)))
    ) ∧
    -- 21. DSV_V3_DEFOR_EQ_MK_p28 (LA28:4218; HOL `DSV_V3_DEFOR_EQ_MK`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 : V3)
          (a x1 x5 x2 t : ℝ) (hk : s.k = k) (hs : isScsV39 s) (hbb : BBsV39 s w)
          (hJ : ∀ i, ¬ s.J l i),
          dsvV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 (w l) (w i) t) = dsvV39 s w
    ) ∧
    -- 22. INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28 (LA28:4284; HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V)
          (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
            BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)) =
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k)))
    ) ∧
    -- 23. TAUSTAR_V3_DEFOR_MK_p28 (LA28:4345; HOL `TAUSTAR_V3_DEFOR_MK`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : j % k = (l + 1) % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
            BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          taustarV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t) = taustarV39 s w
    ) ∧
    -- 24. DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28 (LA28:4461; HOL `DEFORMATION_DIST_LE_MK_A_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hk : s.k = k)
          (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)),
          ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
            s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 25. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28 (LA28:4476; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧
          ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) →
          s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 26. DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28 (LA28:4533; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, scsDiag k l i → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 27. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28 (LA28:4563; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : l % k = (j + 1) % k) (haj : s.a l j = dist v2 (w j)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          s.a l j < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j)
    ) ∧
    -- 28. DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28 (LA28:4599; HOL `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (hk : s.k = k) (hk3 : 3 < k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : l % k = (j + 1) % k) (haj : s.a l j = dist v2 (w j))
          (hi : ∀ i : ℕ, ¬(l % k = i % k) ∧ ¬(l % k = (i + 1) % k) → s.a l i < dist v2 (w i)),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
          s.a l i < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 29. DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28 (LA28:4676; HOL `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))}),
          ∀ j : ℕ, (l + 1) % k = j % k → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j
    ) ∧
    -- 30. DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28 (LA28:4711; HOL `DIST_V3_DEFOR_EDGE_SUC_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1)
          (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w j) < s.b l j
    ) ∧
    -- 31. DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28 (LA28:4724; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i : ℕ, ¬(l % k = i % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 32. DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28 (LA28:4756; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hk : s.k = k) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : l % k = (j + 1) % k) (hlt : dist v2 (w j) < s.b l j)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε ∧ ¬(l % k = i % k) →
          dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i) < s.b l i
    ) ∧
    -- 33. DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28 (LA28:4806; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1),
          ∀ i : ℕ, ¬(i % k = l % k) → ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          0 < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 34. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28 (LA28:4817; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
          0 < dist (v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1) (w i)
    ) ∧
    -- 35. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28 (LA28:4855; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3)
          (k l : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (hk3 : 3 < k) (hk : s.k = k) (hs : isScsV39 s)
          (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, -ε < t ∧ t < ε ∧ ¬(i % k = l % k) →
          v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1 ≠ w i
    ) ∧
    -- 36. V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28 (LA28:4896; HOL `V3_DEFOR_EQ_IN_FF_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ) (v1 v2 : V3)
          (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k) (hk : s.k = k)
          (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2) (hl1 : w (l + 1) = v1)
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
    -- 37. V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28 (LA28:4971; HOL `V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
          (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
          (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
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
    -- 38. DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28 (LA28:5098; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t)) =
          azim 0 v2 (rhoNode1 FF v2) (epPair_p28 FF v2)
    ) ∧
    -- 39. V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28 (LA28:5346; HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
          (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
          (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
          (het : -e < t)
          (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
            v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
          (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
            (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t) =
          v3DeforV1_p17 (-1) (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - t) + v1
    ) ∧
    -- 40. V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28 (LA28:5400; HOL `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
          (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
          (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
          (het : -e < t)
          (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
            v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
          (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∀ a' : V3, (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t, a') ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (v1, a') ∈ FF
    ) ∧
    -- 41. DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28 (LA28:5438; HOL `DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v1 t)) =
          azim 0 v1 (rhoNode1 FF v1) (epPair_p28 FF v1)
    ) ∧
    -- 42. V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28 (LA28:5593; HOL `V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES`)
    (∀ (s : ScsV39) (w : ℕ → V3) (k l : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e t : ℝ) (FF : Set (V3 × V3)) (V : Set V3) (hk3 : 3 < k)
          (hk : s.k = k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s) (hl : w l = v2)
          (hl1 : w (l + 1) = v1) (h1 : 0 < x1) (h2 : 0 < x2) (h5 : 0 < x5)
          (hnc : ¬ Collinear ℝ ({0, v1, v2} : Set V3)) (hx1 : ‖v1‖ ^ 2 = x1)
          (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5) (ha : a = -1) (he : 0 < e)
          (het : -e < t)
          (hni : ∀ r : ℝ, ∀ i : ℕ, -e < r ∧ r < e ∧ ¬(i % k = l % k) →
            v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i)
          (hte : t < e) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∀ a' : V3,
          (a', v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t) ∈ deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
          (a', w (l + k - 1)) ∈ FF
    ) ∧
    -- 43. DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28 (LA28:5654; HOL `DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l + k - 1)) t)) =
          azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1)))
            (epPair_p28 FF (w (l + k - 1)))
    ) ∧
    -- 44. V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28 (LA28:5863 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES`)
    (∀ {v : Kepler.Geom.V3} (s : Kepler.Text.ScsV39)
          (w : ℕ → Kepler.Geom.V3) (k l : ℕ) (v1 v2 : Kepler.Geom.V3) (x1 x2 x5 a e t : ℝ)
          (FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)) (V : Set Kepler.Geom.V3),
          3 < k →
            s.k = k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  w l = v2 →
                    w (l + 1) = v1 →
                      0 < x1 →
                        0 < x2 →
                          0 < x5 →
                            ¬Collinear ℝ {0, v1, v2} →
                              ‖v1‖ ^ 2 = x1 →
                                ‖v2‖ ^ 2 = x2 →
                                  ‖v2 - v1‖ ^ 2 = x5 →
                                    a = -1 →
                                      0 < e →
                                        -e < t →
                                          (∀ (r : ℝ) (i : ℕ),
                                              -e < r ∧ r < e ∧ ¬i % k = l % k →
                                                Kepler.Text.v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i) →
                                            t < e →
                                              (Set.range fun i => (w i, w (i + 1))) = FF →
                                                Set.range w = V →
                                                  v ≠ w (l + k - 1) →
                                                    v ≠ v2 →
                                                      v ≠ v1 →
                                                        v ∈ V →
                                                          ∀ (a' : Kepler.Geom.V3),
                                                            (Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t, a') ∈
                                                                Kepler.Text.deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
                                                              (v, a') ∈ FF
    ) ∧
    -- 45. V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28 (LA28:6012 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES`)
    (∀ {v : Kepler.Geom.V3} (s : Kepler.Text.ScsV39)
          (w : ℕ → Kepler.Geom.V3) (k l : ℕ) (v1 v2 : Kepler.Geom.V3) (x1 x2 x5 a e t : ℝ)
          (FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)) (V : Set Kepler.Geom.V3),
          3 < k →
            s.k = k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  w l = v2 →
                    w (l + 1) = v1 →
                      0 < x1 →
                        0 < x2 →
                          0 < x5 →
                            ¬Collinear ℝ {0, v1, v2} →
                              ‖v1‖ ^ 2 = x1 →
                                ‖v2‖ ^ 2 = x2 →
                                  ‖v2 - v1‖ ^ 2 = x5 →
                                    a = -1 →
                                      0 < e →
                                        -e < t →
                                          (∀ (r : ℝ) (i : ℕ),
                                              -e < r ∧ r < e ∧ ¬i % k = l % k →
                                                Kepler.Text.v3DeforV1_p17 a (-v1) (v2 - v1) x1 x5 x2 x2 (x5 - r) + v1 ≠ w i) →
                                            t < e →
                                              (Set.range fun i => (w i, w (i + 1))) = FF →
                                                Set.range w = V →
                                                  v ≠ w (l + k - 1) →
                                                    v ≠ v2 →
                                                      v ≠ v1 →
                                                        v ∈ V →
                                                          ∀ (a' : Kepler.Geom.V3),
                                                            (a', Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t) ∈
                                                                Kepler.Text.deformedFF_p28 x1 x5 x2 v1 v2 t FF ↔
                                                              (a', v) ∈ FF
    ) ∧
    -- 46. DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28 (LA28:6161; HOL `DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ≠ w (l + k - 1) ∧ v ≠ v2 ∧
            v ≠ v1 ∧ v ∈ V →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
          azim 0 v (rhoNode1 FF v) (epPair_p28 FF v)
    ) ∧
    -- 47. DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (LA28:6404; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ)
          (w : ℕ → V3) (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a : ℝ) (FF : Set (V3 × V3))
          (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ v : V3, -ε < t ∧ t < ε ∧ v ∈ V →
          azim 0 (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)
            (rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t))
            (epPair_p28 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v t)) =
          azim 0 v (rhoNode1 FF v) (epPair_p28 FF v)
    ) ∧
    -- 48. DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28 (LA28:6544 (autoImplicit parameter leak FF; statement = probe printer dump verbatim (complete signature)); HOL `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES`)
    (∀ {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)}
          (s : Kepler.Text.ScsV39) (k : ℕ) (w : ℕ → Kepler.Geom.V3) (l j : ℕ) (v1 v2 v w1 : Kepler.Geom.V3) (x1 x2 x5 a : ℝ)
          (E : Set (Set Kepler.Geom.V3)) (V : Set Kepler.Geom.V3),
          s.k = k →
            3 < k →
              Kepler.Text.isScsV39 s →
                w ∈ Kepler.Text.MMsV39 s →
                  Kepler.Geom.azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
                    ¬Collinear ℝ {0, w (l + 1), w (l + (s.k - 1))} →
                      w l ∈ Kepler.Geom.affGt {0} {w (l + 1), w (l + (s.k - 1))} →
                        (j + 1) % k = l % k →
                          s.a j l = dist (w j) (w l) →
                            dist (w j) (w l) < s.b j l →
                              (∀ (i : ℕ), Kepler.Text.scsDiag k l i → 4 * Kepler.Text.h0 < s.b l i) →
                                (∀ (i : ℕ), Kepler.Text.scsDiag k l i → s.a l i < dist (w l) (w i)) →
                                  (∀ (i : ℕ), ¬s.J l i) →
                                    w l = v2 →
                                      w (l + 1) = v1 →
                                        ‖v1‖ ^ 2 = x1 →
                                          ‖v2‖ ^ 2 = x2 →
                                            ‖v2 - v1‖ ^ 2 = x5 →
                                              a = -1 →
                                                (Set.range fun i => (w i, w (i + 1))) = FF →
                                                  Set.range w = V →
                                                    v ≠ v2 →
                                                      w1 ≠ v2 →
                                                        (Set.range fun i => {w i, w (i + 1)}) = E →
                                                          Kepler.Text.Lunar v w1 V E →
                                                            ∃ ε,
                                                              0 < ε ∧
                                                                ∀ t ∈ Set.Ioo (-ε) ε,
                                                                  Kepler.Text.v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 v2 t ∈
                                                                    affineSpan ℝ {0, v, w1, v2}
    ) ∧
    -- 49. INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28 (LA28:6682; HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (l j : ℕ) (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ) (FF : Set (V3 × V3)) (V : Set V3)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1) (hFF : (Set.range fun i : ℕ => (w i, w (i + 1))) = FF)
          (hV : Set.range w = V)
          (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
            BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t ∧ t < ε →
          interiorAngle1 0 (deformedFF_p28 x1 x5 x2 v1 v2 t FF)
              ((rhoNode1 (deformedFF_p28 x1 x5 x2 v1 v2 t FF))^[i]
                (v3DeforV5_p28 (-1) x1 x5 x2 v1 v2 (w (l % k)) t)) =
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k)))
    ) ∧
    -- 50. TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28 (LA28:6744; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ)
          (v1 v2 : V3) (x1 x2 x5 a e1 : ℝ)
          (hk : s.k = k) (hk3 : 3 < k) (hs : isScsV39 s) (hm : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬ Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} {w (l + 1), w (l + (s.k - 1))})
          (hj : (j + 1) % k = l % k) (haj : s.a j l = dist (w j) (w l))
          (hbj : dist (w j) (w l) < s.b j l)
          (hdiag1 : ∀ i, scsDiag k l i → 4 * h0 < s.b l i)
          (hdiag2 : ∀ i, scsDiag k l i → s.a l i < dist (w l) (w i))
          (hJ : ∀ i, ¬ s.J l i) (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx5 : ‖v2 - v1‖ ^ 2 = x5)
          (ha : a = -1)
          (hBB : ∀ t : ℝ, 0 < t ∧ t < e1 →
            BBsV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t)) (he1 : 0 < e1),
          ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t ∧ t < ε →
          taustarV39 s (fun i => v3DeforV5_p28 a x1 x5 x2 v1 v2 (w i) t) = taustarV39 s w
    ) :=
    ⟨NORM_LE_2_IN_BBS_p28, MMS_IMP_BBS_p28, MMS_IMP_BBPRIME_p28, DEFORMATION_DIST_LE_MK_A_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28, DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28,
      V3_DEFOR_IN_AFF_GT_V1_MK_p28, V3_DEFOR_INCREASING_IN_ANGLE_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28, DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28, DIST_V3_DEFOR_EDGE_SUC_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28, DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28,
      DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28, DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_p28,
      DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28, V3_DEFOR_DEFORMATION_V5_p28,
      @DEFORMATION_LUNAR_AFFINE_HULL_MK_p28, CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28,
      DSV_V3_DEFOR_EQ_MK_p28, INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28, TAUSTAR_V3_DEFOR_MK_p28,
      DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28,
      DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28,
      DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28,
      DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28,
      DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28,
      DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28,
      V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28, V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28,
      DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28, V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28,
      V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28,
      DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28, V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28,
      DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28, V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28,
      V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28,
      DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28,
      @DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28,
      INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28, TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28⟩

#print axioms la28_capstone_w3


set_option maxHeartbeats 50000000 in

/-- LA34 w3 capstone (lane capstone-w3, 2026-11-04,
roadmap M0b third item): every public top-level LocalAuto34 theorem exit
that is clean and statable in Kepler.Text and was never a conjunct of an
existing capstone, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume it (28 of the 28 w3 delta exits;
0 dropped per the workorder's no-forcing rule "抽不出/不一致 →
剔除并如实报", mechanically detected from the `#print axioms` /
`#check @` probe dumps and the module source; each drop is named below
with its reason).  Clean means the probed `#print axioms` face is exactly
[propext, Classical.choice, Quot.sound] (no sorryAx, no other axiom), the
statement declares no module-private constant, the declaration kind is
`theorem`, and the statement is not universe-polymorphic.  Provenance:
the exit set is the residual workorder sweep (`#print axioms` exactly the standard three at the lane HEAD) minus the conjunct names of every existing capstone of this module (la34_capstone_w1/w2); the existing capstones are left untouched (pure insertion, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA34 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA34
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la34_capstone_w3 :
    -- 1. V3_DEFOR_DEFORMATION_p34 (LA34:1091; HOL `V3_DEFOR_DEFORMATION`)
    (∀ (v1 w : V3) (V : Set V3) (x1 x2 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, w} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖w‖ ^ 2 = x2) (hx6 : ‖v1 - w‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ Deformation (v3DeforV4_p34 a x1 x2 x6 v1 w) V (-e) e
    ) ∧
    -- 2. V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34 (LA34:1124; HOL `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION`)
    (∀ (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hball : v2 ∈ ballAnnulus) (hn : ‖v2‖ ≠ 2),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          v3DeforV4_p34 a x1 x2 x6 v1 v2 v2 t ∈ ballAnnulus
    ) ∧
    -- 3. HYPER_MM_COLLINEAR_p34 (LA34:1231; HOL `HYPER_MM_COLLINEAR`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 : ℝ)
          (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hk : 3 < k)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6),
          0 < x1 ∧ 0 < x2 ∧ 0 < x6 ∧ ¬Collinear ℝ ({0, v1, v2} : Set V3)
    ) ∧
    -- 4. DEFORMATION_DIST_LE_V3_DEFOR_A_p34 (LA34:1317; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A`)
    (∀ (s : ScsV39) (k l i : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) → s.a l j < dist v2 (w j)),
          ∀ j, ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 5. DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34 (LA34:1334; HOL `DEFORMATION_DIST_LE_V3_DEFOR_A_SUC`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬((l + 1) % k = j % k) → s.a l j < dist v2 (w j)),
          ∀ j, ¬(l % k = j % k) → ¬((l + 1) % k = j % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 6. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_p34 (LA34:1406; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬((l + 1) % k = j % k) → s.a l j < dist v2 (w j)),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ j : ℕ,
          ¬(l % k = j % k) → ¬((l + 1) % k = j % k) →
          s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 7. DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34 (LA34:1520; HOL `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hkk : s.k = k) (hk : 3 < k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, scsDiag k l i →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) < s.b l i
    ) ∧
    -- 8. xrr_decreasing_lt_p34 (LA34:1550; HOL `xrr_decreasing_lt`)
    (∀ (y1 y1' y2 y6 : ℝ) (h1 : 2 ≤ y1) (h1' : 2 ≤ y1')
          (h2 : 2 ≤ y2) (h6 : 2 ≤ y6) (h2h : y2 ≤ 2 * h0) (hlt : y1 < y1'),
          xrr y1' y2 y6 < xrr y1 y2 y6
    ) ∧
    -- 9. exp_aff_gt_by_dot_p34 (LA34:1587; HOL `exp_aff_gt_by_dot`)
    (∀ (x v u : V3) (hnc : ¬Collinear ℝ {x, v, u})
    ,
          affGt {x, v} {u} = {w : V3 | (w - x) ⬝ᵥ e2Fan_p34 x v u = 0 ∧ 0 < (w - x) ⬝ᵥ e1Fan_p34 x v u}
    ) ∧
    -- 10. exp_aff_by_dot_p34 (LA34:1634; HOL `exp_aff_by_dot`)
    (∀ (x v u : V3) (hnc : ¬Collinear ℝ {x, v, u})
    ,
          affineSpan ℝ ({x, v, u} : Set V3) = {w : V3 | (w - x) ⬝ᵥ e2Fan_p34 x v u = 0}
    ) ∧
    -- 11. IN_AFF_EQ_DOT_E2_FAN_p34 (LA34:1652; HOL `IN_AFF_EQ_DOT_E2_FAN`)
    (∀ (x y z : V3) (hnc : ¬Collinear ℝ ({0, x, y} : Set V3))
    ,
          e2Fan_p34 0 x y ⬝ᵥ z = 0 ↔ z ∈ affineSpan ℝ ({0, x, y} : Set V3)
    ) ∧
    -- 12. OPEN_RELA_AFF_GT_p34 (LA34:1669; HOL `OPEN_RELA_AFF_GT`)
    (∀ (z x y : V3)
          (h1 : ¬Collinear ℝ ({0, z, x} : Set V3))
          (h2 : ¬Collinear ℝ ({0, x, y} : Set V3))
          (hz : z ∈ affGt {0} {x, y}),
          ∃ e : ℝ, 0 < e ∧ Metric.ball z e ∩ affineSpan ℝ ({0, x, z} : Set V3) ⊆ affGt {0} {x, y}
    ) ∧
    -- 13. V3_DEFOR_IN_AFF_GT_p34 (LA34:1771; HOL `V3_DEFOR_IN_AFF_GT`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hnc2 : ¬Collinear ℝ ({0, v1, w} : Set V3))
          (hv2 : v2 ∈ affGt {0} {v1, w}),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t) ∈ affGt {0} {v1, w}
    ) ∧
    -- 14. V3_DEFOR_IN_AFF_GT_V1_p34 (LA34:1821; HOL `V3_DEFOR_IN_AFF_GT_V1`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hnc2 : ¬Collinear ℝ ({0, v1, w} : Set V3))
          (hv2 : v2 ∈ affGt {0} {v1, w}),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t) ∈ affGt {0} {v1, w}
    ) ∧
    -- 15. xrr_increasing_le_p34 (LA34:1872; HOL `xrr_increasing_le`)
    (∀ (y1 y2 y6 y6' : ℝ) (h1 : 0 < y1) (h2 : 0 < y2)
          (h6 : 0 ≤ y6) (h6' : y6 ≤ y6'),
          xrr y1 y2 y6 ≤ xrr y1 y2 y6'
    ) ∧
    -- 16. DEFORMATION_DIST_LE_2_p34 (LA34:1887; HOL `DEFORMATION_DIST_LE_2`)
    (∀ (s : ScsV39) (k l i : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l i < dist v2 (w i))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hmod : l % k = (i + 1) % k),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          2 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 17. DEFORMATION_V3_DEFOR_EDGE_p34 (LA34:2140; HOL `DEFORMATION_V3_DEFOR_EDGE`)
    (∀ (s : ScsV39) (k l i : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l i < dist v2 (w i))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hmod : l % k = (i + 1) % k),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) < dist v2 (w i)
    ) ∧
    -- 18. DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34 (LA34:2409; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l (l + k - 1) < dist v2 (w (l + k - 1)))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∀ i, ¬(i % k = l % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
            dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) ≤ s.b l i
    ) ∧
    -- 19. DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34 (LA34:2483; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hnc : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l (l + k - 1) < dist v2 (w (l + k - 1)))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ i : ℕ, ¬(i % k = l % k) →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) ≤ s.b l i
    ) ∧
    -- 20. DEFORMATION_V3_DEFOR_NOT_IN_V_p34 (LA34:2573; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∀ i : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          0 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 21. DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34 (LA34:2611; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∀ i : ℕ, ¬(i % k = l % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
            0 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 22. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_p34 (LA34:2632; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ i : ℕ,
          0 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 23. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_p34 (LA34:2658; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → ∀ i : ℕ, ¬(i % k = l % k) →
          0 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 24. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_p34 (LA34:2696; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ i : ℕ,
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t) ≠ w i
    ) ∧
    -- 25. DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1_p34 (LA34:2712; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → ∀ i : ℕ, ¬(i % k = l % k) →
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t) ≠ w i
    ) ∧
    -- 26. HYPER_MM_COLLINEAR_TWO_CASES_p34 (LA34:4567; HOL `HYPER_MM_COLLINEAR_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 : ℝ)
          (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hk : 3 < k)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6),
          0 < x1 ∧ 0 < x2 ∧ 0 < x6 ∧ ¬Collinear ℝ ({0, v1, v2} : Set V3)
    ) ∧
    -- 27. DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_TWO_CASES_p34 (LA34:4661; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hs : isScsV39 s) (hmw : w ∈ MMsV39 s) (hkk : s.k = k) (hk : 3 < k)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hbound : ∀ j, ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) → s.a l j < dist v2 (w j)),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ j : ℕ,
          ¬(l % k = j % k) → ¬(l % k = (j + 1) % k) →
          s.a l j < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w j)
    ) ∧
    -- 28. DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_b_p34 (LA34:5125; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hlk : w (l + k - 1) = v1) (hn : ‖v2‖ ≠ 2)
          (ha_lt : s.a l (l + 1) < dist v2 (w (l + 1)))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hdiag : ∀ i, scsDiag k l i → 4 * h0 < s.b l i),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e → ∀ i : ℕ, ¬(i % k = l % k) →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i) ≤ s.b l i
    ) :=
    ⟨V3_DEFOR_DEFORMATION_p34, V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34, HYPER_MM_COLLINEAR_p34,
      DEFORMATION_DIST_LE_V3_DEFOR_A_p34, DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_p34, DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34,
      xrr_decreasing_lt_p34, exp_aff_gt_by_dot_p34, exp_aff_by_dot_p34,
      IN_AFF_EQ_DOT_E2_FAN_p34, @OPEN_RELA_AFF_GT_p34, V3_DEFOR_IN_AFF_GT_p34,
      V3_DEFOR_IN_AFF_GT_V1_p34, xrr_increasing_le_p34, DEFORMATION_DIST_LE_2_p34,
      DEFORMATION_V3_DEFOR_EDGE_p34, DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34,
      DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34, DEFORMATION_V3_DEFOR_NOT_IN_V_p34,
      DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34, DEFORMATION_V3_DEFOR_NOT_IN_V_COM_p34,
      DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_p34, DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_p34,
      DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1_p34, HYPER_MM_COLLINEAR_TWO_CASES_p34,
      DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_TWO_CASES_p34,
      DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_b_p34⟩

#print axioms la34_capstone_w3


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- LA6 w3 capstone (lane capstone-w3, 2026-11-04,
roadmap M0b third item): every public top-level LocalAuto6 theorem exit
that is clean and statable in Kepler.Text and was never a conjunct of an
existing capstone, re-exposed as ONE conjunction so the Assembly
`textCapstone` cone can consume it (73 of the 73 w3 delta exits;
0 dropped per the workorder's no-forcing rule "抽不出/不一致 →
剔除并如实报", mechanically detected from the `#print axioms` /
`#check @` probe dumps and the module source; each drop is named below
with its reason).  Clean means the probed `#print axioms` face is exactly
[propext, Classical.choice, Quot.sound] (no sorryAx, no other axiom), the
statement declares no module-private constant, the declaration kind is
`theorem`, and the statement is not universe-polymorphic.  Provenance:
the exit set is the residual workorder sweep (`#print axioms` exactly the standard three at the lane HEAD) minus the conjunct names of every existing capstone of this module (la6_capstone_w1); the existing capstones are left untouched (pure insertion, no rewiring).
Anchors (no fabricated edges): every conjunct is asserted in the verbatim
wording of its LA6 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); conjuncts whose source text leaves an autoImplicit variable
free take the `#check @name` printer dump verbatim (the complete
signature, marked printer-form in their per-conjunct comment) so the
capstone itself stays parameter-free; the `#check @name` printer dump is
retained as cross reference; semantic identity is re-verified by the elaboration of the
`⟨...⟩` assembly below (each component must unify definitionally with its
conjunct); per-conjunct comments carry each exit's LA6
declaration line and file-local docstring HOL anchor.
Conjunct order: source declaration order.  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la6_capstone_w2 :
    -- 1. arcV_eq (LA6:74; HOL `Trigonometry2.NOT_EQ_IMPCOS_ARC`)
    (∀ (u v w : V3)
    ,
          arcV u v w = Real.arccos (inner ℝ (v - u) (w - u) / (dist v u * dist w u))
    ) ∧
    -- 2. arcV_add_smul_sub (LA6:81; no HOL anchor line in file docstring)
    (∀ {u v : V3} (huv : u ≠ v) (t : ℝ)
    ,
          arcV u v (u + t • (v - u)) = Real.arccos (t / |t|)
    ) ∧
    -- 3. ACR_REFL (LA6:104; HOL `ACR_REFL`)
    (∀ {u v : V3} (h : u ≠ v)
    ,
          arcV u v v = 0
    ) ∧
    -- 4. ARC_OPPOSITE (LA6:113; HOL `ARC_OPPOSITE`)
    (∀ {u v : V3} (h : u ≠ v)
    ,
          arcV u v (2 • u - v) = Real.pi
    ) ∧
    -- 5. ARCV_EQ_0 (LA6:125; HOL `ARCV_EQ_0`)
    (∀ {u v : V3} (h : u ≠ v) {t : ℝ} (ht : 0 < t)
    ,
          arcV u v (u + t • (v - u)) = 0
    ) ∧
    -- 6. ARCV_EQ_0_ORIGIN (LA6:130; HOL `ARCV_EQ_0_ORIGIN`)
    (∀ {u : V3} (h : u ≠ 0) {t : ℝ} (ht : 0 < t)
    ,
          arcV 0 u (t • u) = 0
    ) ∧
    -- 7. ARCV_PI_OPPOSITE (LA6:138; HOL `ARCV_PI_OPPOSITE`)
    (∀ {u v : V3} (h : u ≠ v) {t : ℝ} (ht : t < 0)
    ,
          arcV u v (u + t • (v - u)) = Real.pi
    ) ∧
    -- 8. DOT_0_ARCV (LA6:144; HOL `DOT_0_ARCV`)
    (∀ {u v w : V3} (h : (v - u) ⬝ᵥ (w - u) = 0)
    ,
          arcV u v w = Real.pi / 2
    ) ∧
    -- 9. ARCV_DEGENERATE (LA6:150; HOL `ARCV_DEGENERATE`)
    (∀ (u v : V3)
    ,
          arcV u u v = Real.pi / 2 ∧ arcV u v u = Real.pi / 2
    ) ∧
    -- 10. ARCV_DIRECTIONS (LA6:161; HOL `ARCV_DIRECTIONS`)
    (∀ {u v : V3} (h : u ≠ v) (t : ℝ)
    ,
          (arcV u v (u + t • (v - u)) = 0 ↔ 0 < t) ∧
          (arcV u v (u + t • (v - u)) = Real.pi ↔ t < 0)
    ) ∧
    -- 11. ARCV_ORI_DIRECTIONS (LA6:200; HOL `ARCV_ORI_DIRECTIONS`)
    (∀ {v : V3} (h : v ≠ 0) (t : ℝ)
    ,
          (arcV 0 v (t • v) = 0 ↔ 0 < t) ∧ (arcV 0 v (t • v) = Real.pi ↔ t < 0)
    ) ∧
    -- 12. REAL_NEG_MUL_EQ (LA6:208; HOL `REAL_NEG_MUL_EQ`)
    (∀ {a x : ℝ} (ha : a < 0)
    ,
          (a * x < 0 ↔ 0 < x) ∧ (0 < a * x ↔ x < 0)
    ) ∧
    -- 13. NOT_EQ_0 (LA6:219; HOL `NOT_EQ_0`)
    (∀ (x : ℝ)
    ,
          ¬(x = 0) ↔ 0 < x ∨ x < 0
    ) ∧
    -- 14. SIN_ARCV_EQ_0 (LA6:230; HOL `SIN_ARCV_EQ_0`)
    (∀ {u v : V3} (h : u ≠ v) {t : ℝ} (ht : t ≠ 0)
    ,
          Real.sin (arcV u v (u + t • (v - u))) = 0
    ) ∧
    -- 15. COLLINEAR_SIN_ARCV_0 (LA6:237; HOL `COLLINEAR_SIN_ARCV_0`)
    (∀ {u v x : V3} (hcol : Collinear3 u v x) (hx : u ≠ x)
          (hv : u ≠ v),
          Real.sin (arcV u v x) = 0
    ) ∧
    -- 16. COLL_AFF_GT_2_1 (LA6:253; HOL `COLL_AFF_GT_2_1`)
    (∀ (x v w : V3) (hcol : ¬ Collinear3 x v w)
    ,
          affGt ({x, v} : Set V3) ({w} : Set V3) =
          {y | ∃ t1 t2 t3 : ℝ, 0 < t3 ∧ t1 + t2 + t3 = 1 ∧
            y = t1 • x + t2 • v + t3 • w}
    ) ∧
    -- 17. COLL_EQ_DEPENDENT (LA6:277; HOL `COLL_EQ_DEPENDENT`)
    (∀ (x y : V3)
    ,
          Collinear3 0 x y ↔ ∃ tx ty : ℝ, ¬(tx = 0 ∧ ty = 0) ∧
          tx • x + ty • y = (0 : V3)
    ) ∧
    -- 18. NORM1_NOT_0 (LA6:382; HOL `NORM1_NOT_0`)
    (∀ {x : V3} (h : ‖x‖ = 1)
    ,
          x ≠ (0 : V3)
    ) ∧
    -- 19. NORM_NORMIZE (LA6:395; no HOL anchor line in file docstring)
    (∀ {v : V3} (h : v ≠ (0 : V3))
    ,
          ‖normize v‖ = 1
    ) ∧
    -- 20. NORM_CAUCHY_SCHWARZ_FRAC2 (LA6:413; HOL `NORM_CAUCHY_SCHWARZ_FRAC2`)
    (∀ (u v : V3)
    ,
          -1 ≤ u ⬝ᵥ v / (‖u‖ * ‖v‖) ∧ u ⬝ᵥ v / (‖u‖ * ‖v‖) ≤ 1
    ) ∧
    -- 21. ARCV_BOUNDS (LA6:433; HOL `ARCV_BOUNDS`)
    (∀ (x y z : V3)
    ,
          0 ≤ arcV x y z ∧ arcV x y z ≤ Real.pi
    ) ∧
    -- 22. COS_ARCV_EQ_ARCV (LA6:438; HOL `COS_ARCV_EQ_ARCV`)
    (∀ (x y z xx yy zz : V3)
    ,
          Real.cos (arcV x y z) = Real.cos (arcV xx yy zz) ↔ arcV x y z = arcV xx yy zz
    ) ∧
    -- 23. SIN_ARCV_EQ_0_EQ_LAP (LA6:449; HOL `SIN_ARCV_EQ_0_EQ_LAP`)
    (∀ (x y z : V3)
    ,
          Real.sin (arcV x y z) = 0 ↔ arcV x y z = 0 ∨ arcV x y z = Real.pi
    ) ∧
    -- 24. ORTHONORMAL_NOT_COLLINEAR (LA6:477; HOL `ORTHONORMAL_NOT_COLLINEAR`)
    (∀ {e1 e2 e3 : V3} (horth : Orthonormal3 e1 e2 e3)
    ,
          ¬ Collinear3 0 e3 e1
    ) ∧
    -- 25. GRAPH_IMAGE_IMAGE (LA6:510; HOL `GRAPH_IMAGE_IMAGE`)
    (∀ {E : Set (Set V3)} {E : Set (Set V3)} (f : V3 → V3) (hE : Graph E)
          (hinj : ∀ x y : V3, f x = f y → x = y),
          Graph ((fun e : Set V3 => f '' e) '' E)
    ) ∧
    -- 26. LUNAR_DEFORM_ORIGIN (LA6:527; HOL `LUNAR_DEFORM_ORIGIN`)
    (∀ (e1 e2 e3 : V3) (t : ℝ)
    ,
          lunarDeform e1 e2 e3 t 0 = 0
    ) ∧
    -- 27. CVLF_COLLINEAR_CIRCULAR_LUNAR (LA6:531; HOL `CVLF_COLLINEAR_CIRCULAR_LUNAR`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {v w : V3} (hcl : convexLocalFan_p2 V E FF)
          (hsub : ({v, w} : Set V3) ⊆ V) (hcol : Collinear3 0 v w) (hvw : v ≠ w),
          circular_p2 V E ∨ lunar_p2 v w V E
    ) ∧
    -- 28. TOW_REAL_EXISTS_COMBINED (LA6:542; HOL `TOW_REAL_EXISTS_COMBINED`)
    (∀ (P Q : ℝ → Prop)
          (h1 : ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → P t)
          (h2 : ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → Q t),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → P t ∧ Q t
    ) ∧
    -- 29. CONTINUOUS_FUNS_DISTINCT_POINTS (LA6:555; HOL `CONTINUOUS_FUNS_DISTINCT_POINTS`)
    (∀ (f g : ℝ → V3) (r rr : ℝ)
          (hf : ContinuousAt f r) (hg : ContinuousAt g rr) (hne : f r ≠ g rr),
          ∃ d : ℝ, 0 < d ∧ ∀ x y : ℝ, |x - r| < d ∧ |y - rr| < d → f x ≠ g y
    ) ∧
    -- 30. CONTINUOUS_TWO_POINTS_DISTINCT (LA6:578; HOL `CONTINUOUS_TWO_POINTS_DISTINCT`)
    (∀ {ff : V3 → ℝ → V3} {v1 v2 : V3} {r : ℝ}
          (h1 : ContinuousAt (ff v1) r) (h2 : ContinuousAt (ff v2) r) (hne : ff v1 r ≠ ff v2 r),
          ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - r| < d → ff v1 t ≠ ff v2 t
    ) ∧
    -- 31. CONTINUOUS_ATREAL_DISTINCT (LA6:585; HOL `CONTINUOUS_ATREAL_DISTINCT`)
    (∀ {ff : V3 → ℝ → V3} {v v0 : V3} {r : ℝ}
          (h : ContinuousAt (ff v) r) (hne : ff v r ≠ v0),
          ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - r| < d → ff v t ≠ v0
    ) ∧
    -- 32. CON_ATREAL_REAL_CON (LA6:694 (autoImplicit parameter leak v0; statement = probe printer dump verbatim (complete signature)); HOL `CON_ATREAL_REAL_CON`)
    (∀ {v0 : Kepler.Geom.V3} (f : ℝ → Kepler.Geom.V3) (t : ℝ),
          ContinuousAt f t → ContinuousAt (fun s => dist (f s) v0) t
    ) ∧
    -- 33. CON_ATREAL_REAL_CON2 (LA6:698; HOL `CON_ATREAL_REAL_CON2`)
    (∀ (f g : ℝ → V3) (t : ℝ) (h1 : ContinuousAt f t)
          (h2 : ContinuousAt g t),
          ContinuousAt (fun s => dist (f s) (g s)) t
    ) ∧
    -- 34. CON_ATREAL_REAL_CON2_REDO (LA6:702; HOL `CON_ATREAL_REAL_CON2_REDO`)
    (∀ (f g : ℝ → V3) (r : ℝ) (h1 : ContinuousAt f r)
          (h2 : ContinuousAt g r),
          ContinuousAt (fun s => dist (f s) (g s)) r
    ) ∧
    -- 35. FAN_E_SUB_V (LA6:854; HOL `FAN_E_SUB_V`)
    (∀ {V : Set V3} {E : Set (Set V3)} {x y : V3} (h : FAN 0 V E) (he : {x, y} ∈ E)
    ,
          x ∈ V ∧ y ∈ V
    ) ∧
    -- 36. LOCAL_E_SUB_V (LA6:860; HOL `LOCAL_E_SUB_V`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {x y : V3} (h : localFan_p2 V E FF) (he : {x, y} ∈ E)
    ,
          x ∈ V ∧ y ∈ V
    ) ∧
    -- 37. EDGE_NOT_INTER_WITH_WEDGE (LA6:866; HOL `EDGE_NOT_INTER_WITH_WEDGE`)
    (∀ (v0 v1 w1 w2 : V3)
    ,
          ((affineSpan ℝ ({v0, v1} : Set V3) : Set V3) ∩ wedge v0 v1 w1 w2) = ∅
    ) ∧
    -- 38. AFF_GE11_SUB_AFF2 (LA6:883; HOL `AFF_GE11_SUB_AFF2`)
    (∀ (v0 v1 : V3)
    ,
          affGe ({v0} : Set V3) ({v1} : Set V3) ⊆ affineSpan ℝ ({v0, v1} : Set V3)
    ) ∧
    -- 39. AZ_REFL11 (LA6:915; no HOL anchor line in file docstring)
    (∀ (v w1 w2 : V3)
    ,
          azim v v w1 w2 = 0
    ) ∧
    -- 40. AZIM_POS_IMP_SUM_2PI (LA6:994; HOL `AZIM_POS_IMP_SUM_2PI`)
    (∀ {a b c d : V3} (h : 0 < azim a b c d)
    ,
          azim a b c d + azim a b d c = 2 * Real.pi
    ) ∧
    -- 41. FST_LST_IN_WEDGE_GE (LA6:1006; HOL `FST_LST_IN_WEDGE_GE`)
    (∀ (v0 v1 w1 w2 : V3)
    ,
          w1 ∈ wedgeGe_p2 v0 v1 w1 w2 ∧ w2 ∈ wedgeGe_p2 v0 v1 w1 w2
    ) ∧
    -- 42. EE_UNION (LA6:1013; HOL `EE_UNION`)
    (∀ {E : Set (Set V3)} (v : V3) (E S : Set (Set V3))
    ,
          EE_p2 v (E ∪ S) = EE_p2 v E ∪ EE_p2 v S
    ) ∧
    -- 43. EE_SING_SING (LA6:1018; HOL `EE_SING_SING`)
    (∀ (v w : V3)
    ,
          EE_p2 v {{v, w}} = {w}
    ) ∧
    -- 44. IN_DARTS_EXTENSION (LA6:1030; HOL `IN_DARTS_EXTENSION`)
    (∀ {V : Set V3} {E : Set (Set V3)} {x y : V3} {E S : Set (Set V3)} (h : {x, y} ∈ E)
    ,
          (x, y) ∈ dartsOfHyp_p2 (E ∪ S) V
    ) ∧
    -- 45. LOCAL_RHO_NODE_PAIR_E (LA6:1037 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LOCAL_RHO_NODE_PAIR_E`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → {v, Kepler.Text.rhoNode1_p2 FF v} ∈ E
    ) ∧
    -- 46. LOFA_IMP_ITER_RHO_NODE_ID2 (LA6:1120 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); no HOL anchor line in file docstring)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → (Kepler.Text.rhoNode1_p2 FF)^[V.ncard] v = v
    ) ∧
    -- 47. CARD_IS_LEAST_CYCLE (LA6:1351 (autoImplicit parameter leak FF, v; statement = probe printer dump verbatim (complete signature)); HOL `CARD_IS_LEAST_CYCLE`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → ∀ (n : ℕ), (Kepler.Text.rhoNode1_p2 FF)^[n] v = v → n ≠ 0 → V.ncard ≤ n
    ) ∧
    -- 48. LOCAL_FAN_RHO_NODE_IVS (LA6:1384 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LOCAL_FAN_RHO_NODE_IVS`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → Kepler.Text.rhoNode1_p2 FF (Kepler.Text.ivsRhoNode1_p2 FF v) = v
    ) ∧
    -- 49. LOCAL_FAN_IVS_IN_V (LA6:1404 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LOCAL_FAN_IVS_IN_V`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → Kepler.Text.ivsRhoNode1_p2 FF v ∈ V
    ) ∧
    -- 50. LF_AZIM_CYCLE_EQ_IVS_ND (LA6:1412 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LF_AZIM_CYCLE_EQ_IVS_ND`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              Kepler.Text.azimCycle_p2 (Kepler.Text.EE_p2 v E) 0 v (Kepler.Text.rhoNode1_p2 FF v) =
                Kepler.Text.ivsRhoNode1_p2 FF v
    ) ∧
    -- 51. AZIM_IN_FAN_RHOND_IVS_RHOND (LA6:1419 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `AZIM_IN_FAN_RHOND_IVS_RHOND`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              Kepler.Text.azimInFan_p2 (v, Kepler.Text.rhoNode1_p2 FF v) E =
                Kepler.Geom.azim 0 v (Kepler.Text.rhoNode1_p2 FF v) (Kepler.Text.ivsRhoNode1_p2 FF v)
    ) ∧
    -- 52. LOFA_IMP_EE_TWO_ELMS_INS_ND (LA6:1430 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LOFA_IMP_EE_TWO_ELMS_INS_ND`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V → Kepler.Text.EE_p2 v E = {Kepler.Text.rhoNode1_p2 FF v, Kepler.Text.ivsRhoNode1_p2 FF v}
    ) ∧
    -- 53. WEDGE_IN_FAN_RHOND_IVS_RHOND (LA6:1435 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `WEDGE_IN_FAN_RHOND_IVS_RHOND`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              Kepler.Text.wedgeInFanGe_p2 (v, Kepler.Text.rhoNode1_p2 FF v) E =
                Kepler.Text.wedgeGe_p2 0 v (Kepler.Text.rhoNode1_p2 FF v) (Kepler.Text.ivsRhoNode1_p2 FF v)
    ) ∧
    -- 54. IVS_RHO_NODE_DIFF_ID (LA6:1446 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `IVS_RHO_NODE_DIFF_ID`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF → v ∈ V → Kepler.Text.ivsRhoNode1_p2 FF v ≠ v
    ) ∧
    -- 55. POINT_PRESENTED_IN_RHOND1 (LA6:1457 (autoImplicit parameter leak v, w; statement = probe printer dump verbatim (complete signature)); HOL `POINT_PRESENTED_IN_RHOND1`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              w ∈ V → ∃ n < V.ncard, (Kepler.Text.rhoNode1_p2 FF)^[n] v = w ∧ ∀ m < n, ¬(Kepler.Text.rhoNode1_p2 FF)^[m] v = w
    ) ∧
    -- 56. CARD_V_TWO_HAFL_CIRCLE (LA6:1506 (autoImplicit parameter leak FF, v, w; statement = probe printer dump verbatim (complete signature)); HOL `CARD_V_TWO_HAFL_CIRCLE`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              w ∈ V →
                v ≠ w →
                  ∀ (n n' : ℕ),
                    (Kepler.Text.rhoNode1_p2 FF)^[n] v = w →
                      (Kepler.Text.rhoNode1_p2 FF)^[n'] w = v → n < V.ncard → n' < V.ncard → n + n' = V.ncard
    ) ∧
    -- 57. DIFFERENCE_IMP_LT_CARDV (LA6:1544 (autoImplicit parameter leak FF, v, w; statement = probe printer dump verbatim (complete signature)); HOL `DIFFERENCE_IMP_LT_CARDV`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V → w ∈ V → ∀ (m : ℕ), (∀ n < m, ¬(Kepler.Text.rhoNode1_p2 FF)^[n] v = w) → m < V.ncard
    ) ∧
    -- 58. LT_CARD_MONO_LOFA (LA6:1560 (autoImplicit parameter leak v; statement = probe printer dump verbatim (complete signature)); HOL `LT_CARD_MONO_LOFA`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
          {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v : Kepler.Geom.V3},
          Kepler.Text.localFan_p2 V E FF →
            v ∈ V →
              ∀ (i j : ℕ),
                i < V.ncard ∧ j < V.ncard ∧ (Kepler.Text.rhoNode1_p2 FF)^[i] v = (Kepler.Text.rhoNode1_p2 FF)^[j] v → i = j
    ) ∧
    -- 59. DIST_TRIANGLE_AS_ABS (LA6:1732; HOL `DIST_TRIANGLE_AS_ABS`)
    (∀ (x y z : V3)
    ,
          |dist x y - dist x z| ≤ dist y z
    ) ∧
    -- 60. REAL_POS_LT_MUL (LA6:1739; HOL `REAL_POS_LT_MUL`)
    (∀ {a b x y : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 0 ≤ x)
          (hxy : x < y),
          a * x < b * y
    ) ∧
    -- 61. COS_ARCV (LA6:1783; HOL `COS_ARCV`)
    (∀ (v0 u w : V3)
    ,
          Real.cos (arcV v0 u w) =
          (u - v0) ⬝ᵥ (w - v0) / (‖u - v0‖ * ‖w - v0‖)
    ) ∧
    -- 62. REAL_CONTINUOUS_ATREAL_IMP_MUL_FUN (LA6:1792; HOL `REAL_CONTINUOUS_ATREAL_IMP_MUL_FUN`)
    (∀ (f g : ℝ → ℝ) (r : ℝ)
          (hf : ContinuousAt f r) (hg : ContinuousAt g r),
          ContinuousAt (fun t => f t * g t) r
    ) ∧
    -- 63. REAL_CONTINUOUS_ATREAL_POW_2 (LA6:1797; HOL `REAL_CONTINUOUS_ATREAL_POW_2`)
    (∀ (f : ℝ → ℝ) (r : ℝ)
          (h : ContinuousAt f r),
          ContinuousAt (fun t => f t ^ 2) r
    ) ∧
    -- 64. CONSTANCE_FUN_CONTINUOUS (LA6:1805; HOL `CONSTANCE_FUN_CONTINUOUS`)
    (∀ (c : ℝ) (r : ℝ)
    ,
          ContinuousAt (fun _ : ℝ => c) r
    ) ∧
    -- 65. REAL_CONS_IMP_SCALAR_MUL (LA6:1809; HOL `REAL_CONS_IMP_SCALAR_MUL`)
    (∀ (f : ℝ → ℝ) (r : ℝ) (c : ℝ)
          (h : ContinuousAt f r),
          ContinuousAt (fun t => c * f t) r
    ) ∧
    -- 66. CONS_IMP_SO_IVS (LA6:1814; HOL `CONS_IMP_SO_IVS`)
    (∀ (f : ℝ → ℝ) (r : ℝ) (h : ContinuousAt f r)
    ,
          ContinuousAt (fun t => -f t) r
    ) ∧
    -- 67. REAL_CONS_IMP_SUM_CONS (LA6:1818; HOL `REAL_CONS_IMP_SUM_CONS`)
    (∀ (f g : ℝ → ℝ) (r : ℝ) (h1 : ContinuousAt f r)
          (h2 : ContinuousAt g r),
          ContinuousAt (fun t => f t + g t) r
    ) ∧
    -- 68. REAL_CONS_IMP_SCALAR_MUL_ALT (LA6:1822; HOL `REAL_CONS_IMP_SCALAR_MUL_ALT`)
    (∀ (f : ℝ → ℝ) (r : ℝ)
          (h : ContinuousAt f r) (c : ℝ),
          ContinuousAt (fun t => c * f t) r
    ) ∧
    -- 69. CONTS_FUN_CONTINUOUS_ATREAL (LA6:1827; HOL `CONTS_FUN_CONTINUOUS_ATREAL`)
    (∀ (v0 : V3) (r : ℝ)
    ,
          ContinuousAt (fun _ : ℝ => v0) r
    ) ∧
    -- 70. REAL_CONS_STILL_DIFF (LA6:1831; HOL `REAL_CONS_STILL_DIFF`)
    (∀ (f : ℝ → ℝ) (r a : ℝ)
          (h : ContinuousAt f r) (hne : f r ≠ a),
          ∃ d : ℝ, 0 < d ∧ ∀ rr : ℝ, |rr - r| < d → f rr ≠ a
    ) ∧
    -- 71. UPS_X_CONTS_FUNC (LA6:1848; no HOL anchor line in file docstring)
    (∀ (f g h : ℝ → V3) (r : ℝ) (hf : ContinuousAt f r)
          (hg : ContinuousAt g r) (hh : ContinuousAt h r),
          ContinuousAt
          (fun r => upsX_p6 (dist (f r) (g r) ^ 2) (dist (h r) (f r) ^ 2)
            (dist (g r) (h r) ^ 2)) r
    ) ∧
    -- 72. CONTINUOUS_PRESERVE_COLLINEAR (LA6:1916; HOL `CONTINUOUS_PRESERVE_COLLINEAR`)
    (∀ (v0 : V3) (f g : ℝ → V3) (r : ℝ)
          (hf : ContinuousAt f r) (hg : ContinuousAt g r)
          (hnc : ¬ Collinear3 v0 (f r) (g r)),
          ∃ e : ℝ, 0 < e ∧ ∀ r' : ℝ, |r - r'| < e → ¬ Collinear3 v0 (f r') (g r')
    ) ∧
    -- 73. EACH_ELM_PRESERVED_IMP_ALLL (LA6:1948; HOL `EACH_ELM_PRESERVED_IMP_ALLL`)
    (∀ {E : Set (Set V3)} (phii : V3 → ℝ → V3) (E : Set (Set V3))
          (h1 : ∀ x ∈ E, ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e →
            ¬ Collinear ℝ (Set.insert (0 : V3) ((fun v : V3 => phii v t) '' x)))
          (hE : E.Finite),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t| < e →
          ∀ e' ∈ (fun x : Set V3 => (fun v : V3 => phii v t) '' x) '' E,
            ¬ Collinear ℝ (Set.insert (0 : V3) e')
    ) :=
    ⟨arcV_eq, arcV_add_smul_sub, ACR_REFL, ARC_OPPOSITE, ARCV_EQ_0, ARCV_EQ_0_ORIGIN,
      ARCV_PI_OPPOSITE, DOT_0_ARCV, ARCV_DEGENERATE, ARCV_DIRECTIONS, ARCV_ORI_DIRECTIONS,
      REAL_NEG_MUL_EQ, NOT_EQ_0, @SIN_ARCV_EQ_0, @COLLINEAR_SIN_ARCV_0, COLL_AFF_GT_2_1,
      COLL_EQ_DEPENDENT, NORM1_NOT_0, NORM_NORMIZE, NORM_CAUCHY_SCHWARZ_FRAC2, ARCV_BOUNDS,
      @COS_ARCV_EQ_ARCV, @SIN_ARCV_EQ_0_EQ_LAP, ORTHONORMAL_NOT_COLLINEAR, GRAPH_IMAGE_IMAGE,
      LUNAR_DEFORM_ORIGIN, CVLF_COLLINEAR_CIRCULAR_LUNAR, TOW_REAL_EXISTS_COMBINED,
      CONTINUOUS_FUNS_DISTINCT_POINTS, CONTINUOUS_TWO_POINTS_DISTINCT,
      CONTINUOUS_ATREAL_DISTINCT, CON_ATREAL_REAL_CON, CON_ATREAL_REAL_CON2,
      CON_ATREAL_REAL_CON2_REDO, FAN_E_SUB_V, LOCAL_E_SUB_V, EDGE_NOT_INTER_WITH_WEDGE,
      @AFF_GE11_SUB_AFF2, AZ_REFL11, AZIM_POS_IMP_SUM_2PI, FST_LST_IN_WEDGE_GE, EE_UNION,
      EE_SING_SING, IN_DARTS_EXTENSION, @LOCAL_RHO_NODE_PAIR_E, @LOFA_IMP_ITER_RHO_NODE_ID2,
      @CARD_IS_LEAST_CYCLE, @LOCAL_FAN_RHO_NODE_IVS, @LOCAL_FAN_IVS_IN_V,
      @LF_AZIM_CYCLE_EQ_IVS_ND, @AZIM_IN_FAN_RHOND_IVS_RHOND, @LOFA_IMP_EE_TWO_ELMS_INS_ND,
      @WEDGE_IN_FAN_RHOND_IVS_RHOND, @IVS_RHO_NODE_DIFF_ID, @POINT_PRESENTED_IN_RHOND1,
      @CARD_V_TWO_HAFL_CIRCLE, @DIFFERENCE_IMP_LT_CARDV, @LT_CARD_MONO_LOFA,
      DIST_TRIANGLE_AS_ABS, REAL_POS_LT_MUL, @COS_ARCV, REAL_CONTINUOUS_ATREAL_IMP_MUL_FUN,
      REAL_CONTINUOUS_ATREAL_POW_2, CONSTANCE_FUN_CONTINUOUS, REAL_CONS_IMP_SCALAR_MUL,
      CONS_IMP_SO_IVS, REAL_CONS_IMP_SUM_CONS, REAL_CONS_IMP_SCALAR_MUL_ALT,
      CONTS_FUN_CONTINUOUS_ATREAL, REAL_CONS_STILL_DIFF, UPS_X_CONTS_FUNC,
      CONTINUOUS_PRESERVE_COLLINEAR, EACH_ELM_PRESERVED_IMP_ALLL⟩

#print axioms la6_capstone_w2
/-! ### w4 delta capstones la6/la34/la14/misc (lane capstone-w4,
2026-11-05, roadmap M0b fourth item): every clean public exit newly closed
after the w3 baseline (da9b5fd4) that had never been materialised into any
capstone is re-exposed as ONE conjunction per module group -- la6_capstone_w3
(10), la34_capstone_w4 (21), la14_capstone_w3 (2), and one misc_capstone_w1
for the twelve modules with small deltas (LA16 1, LA27 1, LA11 1, LA25 1,
LA21 1, LA36 1, LA15 1, LA33 1, LA12 1, LA2 1, LA26 5, LA20 4 = 19).  Total 52
exits; the four `have hla6c/hla34d/hla14c/hmisc` lines in Assembly.textCapstone
pull the capstone proof terms into the e2e cone (pure insertion there too,
after hla6b; the w1/w2/w3 capstones stay wired).  Delta definition
(measured at the lane HEAD 64959a80): public top-level `theorem` exports with
a `sorry` in the da9b5fd4 declaration body and none at HEAD, whose probed
`#print axioms` face is exactly [propext, Classical.choice, Quot.sound],
whose statement declares no module-private constant, whose declaration kind
is `theorem`, and which is not universe-polymorphic, MINUS the conjunct name
set of every existing capstone (intersection 0, verified mechanically).
All 51 are individually exactly standard three.  Environment-alignment
scopes mirror module-local opens so the verbatim signatures elaborate under
the same name resolution: LA6 carries `open Kepler.Text.Fan`
(LocalAuto6:49), LA14 carries `open Kepler.Text.V3Coe`
(LocalAuto14:74); every other module only opens `Kepler.Geom Set Classical`,
already open in this file.  All modules are already imported by this file,
so zero import changes.  The exact cone increment is re-measured at the
orchestrator e2e gate. -/


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- la6_capstone_w3 (lane capstone-w4, 2026-11-05): every public top-level
exit of LocalAuto6 (10 exits) that was newly closed after the w3 baseline
(da9b5fd4) and was never a conjunct of any existing capstone, re-exposed as
ONE conjunction so the Assembly `textCapstone` cone can consume it (10
of the 10 w4 delta exits; 0 dropped mechanically, reason
per name below).  Delta definition (measured, not assumed): a public
top-level `theorem` also present at da9b5fd4 with a `sorry` in its
declaration body (comments stripped) and with no `sorry` at HEAD, whose
probed `#print axioms` face is exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
10), whose statement declares no module-private constant (`✝` in the
`#check @` dump), whose declaration kind is `theorem`, and which is not
universe-polymorphic; MINUS the conjunct name set of every existing
capstone in LocalConcl (all w1/w2/w3 and older roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: la6_capstone w4 delta, source
declaration order.  Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la6_capstone_w3 :
    -- 1. PROVE_SLICING_FAN (LA6:1924 (autoImplicit parameter leak v, w; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `PROVE_SLICING_FAN`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E),
          FAN 0 V (E ∪ {{v, w}})
    ) ∧
    -- 2. LOFA_HYP_UNION_CARD_GT2 (LA6:2078 (autoImplicit parameter leak FF, v, w, fv; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `LOFA_HYP_UNION_CARD_GT2`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v)),
          2 < fv.ncard
    ) ∧
    -- 3. FACE_MAP_AT_TURNING_DART (LA6:2258 (autoImplicit parameter leak v, w, x; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `FACE_MAP_AT_TURNING_DART`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w x : Kepler.Geom.V3} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hxv : (x, v) ∈ FF),
          HS.faceMap (x, v) = (v, w)
    ) ∧
    -- 4. FACE_MAP_SLICING_HYP_TRANS_POINT (LA6:2427 (autoImplicit parameter leak v, w; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `FACE_MAP_SLICING_HYP_TRANS_POINT`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} (h : localFan_p2 V E FF) (hv : v ∈ V)
          (hw : w ∈ V) (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS),
          HS.faceMap (v, w) = (w, rhoNode1_p2 FF w)
    ) ∧
    -- 5. FACE_MAP_AT_TURNING_DART1 (LA6:2581 (autoImplicit parameter leak v, w, x; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `FACE_MAP_AT_TURNING_DART1`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w x : Kepler.Geom.V3} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hxw : (x, w) ∈ FF),
          HS.faceMap (x, w) = (w, v)
    ) ∧
    -- 6. DETERMINE_FV (LA6:2613 (autoImplicit parameter leak FF, v, w, fv; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `DETERMINE_FV`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v)),
          fv = insert (w, v) {p | ∃ n : ℕ,
          (∀ m : ℕ, m < n + 1 → ¬((rhoNode1_p2 FF)^[m] v = w)) ∧
            p = ((rhoNode1_p2 FF)^[n] v, (rhoNode1_p2 FF)^[n + 1] v)}
    ) ∧
    -- 7. POINTS_IN_HAFL_CIRCLE (LA6:2904 (autoImplicit parameter leak FF, v, w, fv; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `POINTS_IN_HAFL_CIRCLE`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v)),
          vPrime_p2 V fv = {z | ∃ n : ℕ,
          (∀ m : ℕ, m < n → ¬((rhoNode1_p2 FF)^[m] v = w)) ∧
            z = (rhoNode1_p2 FF)^[n] v}
    ) ∧
    -- 8. CONDS_IN_V_PRIME_NUM (LA6:3039 (autoImplicit parameter leak FF, v, w, fv, n; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `CONDS_IN_V_PRIME_NUM`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {n : ℕ} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
          (hn : n < V.ncard) (hw : (rhoNode1_p2 FF)^[n] v = w),
          ∀ i : ℕ, i < V.ncard ∧ (rhoNode1_p2 FF)^[i] v ∈ vPrime_p2 V fv ↔ i < n + 1
    ) ∧
    -- 9. DETERMINE_FV2 (LA6:3107 (autoImplicit parameter leak FF, v, w, fv, n; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `DETERMINE_FV2`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {n : ℕ} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
          (hn : n < V.ncard) (hw : (rhoNode1_p2 FF)^[n] v = w),
          fv = insert (w, v) {p | ∃ m : ℕ, m < n ∧
          p = ((rhoNode1_p2 FF)^[m] v, (rhoNode1_p2 FF)^[m + 1] v)}
    ) ∧
    -- 10. AZIM_COND_FOR_COPLANAR (LA6:3418; no HOL anchor line in file docstring)
    (∀ (v0 v1 w1 w2 : V3)
    ,
          azim v0 v1 w1 w2 = 0 ∨ azim v0 v1 w1 w2 = Real.pi ↔ Coplanar {v0, v1, w1, w2}
    ) :=
    ⟨PROVE_SLICING_FAN, LOFA_HYP_UNION_CARD_GT2, FACE_MAP_AT_TURNING_DART,
      FACE_MAP_SLICING_HYP_TRANS_POINT, FACE_MAP_AT_TURNING_DART1, DETERMINE_FV,
      POINTS_IN_HAFL_CIRCLE, CONDS_IN_V_PRIME_NUM, DETERMINE_FV2, AZIM_COND_FOR_COPLANAR⟩

#print axioms la6_capstone_w3


set_option maxHeartbeats 50000000 in

/-- la34_capstone_w4 (lane capstone-w4, 2026-11-05): every public top-level
exit of LocalAuto34 (21 exits) that was newly closed after the w3 baseline
(da9b5fd4) and was never a conjunct of any existing capstone, re-exposed as
ONE conjunction so the Assembly `textCapstone` cone can consume it (21
of the 21 w4 delta exits; 0 dropped mechanically, reason
per name below).  Delta definition (measured, not assumed): a public
top-level `theorem` also present at da9b5fd4 with a `sorry` in its
declaration body (comments stripped) and with no `sorry` at HEAD, whose
probed `#print axioms` face is exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
21), whose statement declares no module-private constant (`✝` in the
`#check @` dump), whose declaration kind is `theorem`, and which is not
universe-polymorphic; MINUS the conjunct name set of every existing
capstone in LocalConcl (all w1/w2/w3 and older roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: la34_capstone w4 delta, source
declaration order.  Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la34_capstone_w4 :
    -- 1. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_p34 (LA34:3847; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t)) = azim 0 v1 (rhoNode1 FF v1) (epPair_p34 FF v1)
    ) ∧
    -- 2. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_p34 (LA34:3936; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v1 t)) = azim 0 v1 (rhoNode1 FF v1) (epPair_p34 FF v1)
    ) ∧
    -- 3. DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_p34 (LA34:4175; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)) = azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1))) (epPair_p34 FF (w (l + k - 1)))
    ) ∧
    -- 4. DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_p34 (LA34:4295; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)) = azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1))) (epPair_p34 FF (w (l + k - 1)))
    ) ∧
    -- 5. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_p34 (LA34:4548; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, 0 < t ∧ t < e → v ≠ v1 → v ≠ v2 →
          v ≠ w (l + k - 1) → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 6. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_p34 (LA34:4595; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, -e < t ∧ t < e → v ≠ v1 → v ≠ v2 →
          v ≠ w (l + k - 1) → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 7. DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34 (LA34:4642; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, 0 < t ∧ t < e → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 8. DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_p34 (LA34:4748; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, -e < t ∧ t < e → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 9. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_p34 (LA34:4853; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ v : V3, ∀ t : ℝ, v ∈ Set.range w → 0 < t → t < e →
          interiorAngle1 0 FF v = Real.pi →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) ≤ Real.pi
    ) ∧
    -- 10. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_p34 (LA34:4878; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ v : V3, ∀ t : ℝ, v ∈ Set.range w → -e < t → t < e →
          interiorAngle1 0 FF v = Real.pi →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) ≤ Real.pi
    ) ∧
    -- 11. CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34 (LA34:5066; HOL `CARD_FF_EQ_V3_DEFOR_DEFORMATION`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (V : Set V3)
          (v1 v2 : V3) (x1 x2 x6 a e1 : ℝ)
          (hkk : s.k = k) (hV : Set.range w = V) (hs : isScsV39 s) (hk : 3 < k)
          (hBB : BBsV39 s w)
          (hBBd : ∀ t : ℝ, 0 < t → t < e1 →
            BBsV39 s (fun i => v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t)),
          ∀ t : ℝ, 0 < t → t < e1 →
          (Set.range (fun i => (v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t,
              v3DeforV4_p34 a x1 x2 x6 v1 v2 (w (i + 1)) t))).ncard =
            (Set.range fun i => (w i, w (i + 1))).ncard
    ) ∧
    -- 12. DSV_V3_DEFOR_EQ_p34 (LA34:5123; HOL `DSV_V3_DEFOR_EQ`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 : V3) (t a x1 x2 x6 : ℝ)
          (hkk : s.k = k) (hs : isScsV39 s) (hBB : BBsV39 s w)
          (hJ : ∀ i, ¬s.J l i),
          dsvV39 s (fun i => v3DeforV4_p34 a x1 x2 x6 v1 (w l) (w i) t) = dsvV39 s w
    ) ∧
    -- 13. DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34 (LA34:5179; HOL `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ v : V3, ∀ t : ℝ, v ∈ Set.range w → -e < t → t < e →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) = interiorAngle1 0 FF v
    ) ∧
    -- 14. DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34 (LA34:5905; HOL `DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ)
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1),
          ∀ i : ℕ, ¬(i % k = l % k) →
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
            0 < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) (w i)
    ) ∧
    -- 15. DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34 (LA34:6063; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t)) = Real.pi
    ) ∧
    -- 16. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34 (LA34:6319; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + 1)) t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + 1)) t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + 1)) t)) = azim 0 (w (l + 1)) (rhoNode1 FF (w (l + 1))) (epPair_p34 FF (w (l + 1)))
    ) ∧
    -- 17. DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34 (LA34:6514; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)) = azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1))) (epPair_p34 FF (w (l + k - 1)))
    ) ∧
    -- 18. DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34 (LA34:6710; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, -e < t ∧ t < e → v ≠ v1 → v ≠ v2 →
          v ≠ w (l + 1) → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 19. DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34 (LA34:6756; HOL `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ v : V3, -e < t ∧ t < e → v ∈ Set.range w →
          azim 0 (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)
            (rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t))
            (epPair_p34 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)
    ) ∧
    -- 20. DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34 (LA34:6905; HOL `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ v : V3, ∀ t : ℝ, v ∈ Set.range w → -e < t → t < e →
          interiorAngle1 0 FF v = Real.pi →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) ≤ Real.pi
    ) ∧
    -- 21. DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34 (LA34:6974; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k l : ℕ)
          (w : ℕ → V3) (v1 v2 : V3) (x1 x2 x6 a : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ v : V3, ∀ t : ℝ, v ∈ Set.range w → -e < t → t < e →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) = interiorAngle1 0 FF v
    ) :=
    ⟨DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_p34, DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_p34, DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_p34, DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_p34, DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_p34,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_p34, CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34,
      @DSV_V3_DEFOR_EQ_p34, DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34,
      DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34,
      DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34,
      DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34,
      DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34⟩

#print axioms la34_capstone_w4


open Kepler.Text.V3Coe in
set_option maxHeartbeats 50000000 in

/-- la14_capstone_w3 (lane capstone-w4, 2026-11-05): every public top-level
exit of LocalAuto14 (2 exits) that was newly closed after the w3 baseline
(da9b5fd4) and was never a conjunct of any existing capstone, re-exposed as
ONE conjunction so the Assembly `textCapstone` cone can consume it (2
of the 2 w4 delta exits; 0 dropped mechanically, reason
per name below).  Delta definition (measured, not assumed): a public
top-level `theorem` also present at da9b5fd4 with a `sorry` in its
declaration body (comments stripped) and with no `sorry` at HEAD, whose
probed `#print axioms` face is exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
2), whose statement declares no module-private constant (`✝` in the
`#check @` dump), whose declaration kind is `theorem`, and which is not
universe-polymorphic; MINUS the conjunct name set of every existing
capstone in LocalConcl (all w1/w2/w3 and older roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: la14_capstone w4 delta, source
declaration order.  Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la14_capstone_w3 :
    -- 1. KCZXLLE_p14 (LA14:2424; HOL `KCZXLLE`)
    (∀ (u : ℕ → V3) (r i j k : ℕ) (hjk : j < k) (hk : k ≤ r) (hr : 1 ≤ r)
          (hii : i ≤ r) (hijk : i < j ∨ k < i)
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3))
          (h3 : cyclicSet (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)))
          (h4 : ∀ i, i < r →
            azimCycle_p14 (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)) (u i) = u (i + 1)),
          azim 0 (u i) (u j) (u k) = 0
    ) ∧
    -- 2. KCZXLLE_SYM_p14 (LA14:2435; HOL `KCZXLLE_SYM`)
    (∀ (u : ℕ → V3) (r i j k : ℕ) (hk : k ≤ r) (hj : j ≤ r) (hr : 1 ≤ r)
          (hi : i ≤ r) (hord : (j < k ∧ (i < j ∨ k < i)) ∨ (k < j ∧ (i < k ∨ j < i)))
          (h1 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → ¬ Collinear ℝ ({0, u i, u j} : Set V3))
          (h2 : ∀ i, 1 ≤ i → i ≤ r → u i ∈ affGt ({0, u 0} : Set V3) ({u 1} : Set V3))
          (h3 : cyclicSet (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)))
          (h4 : ∀ i, i < r →
            azimCycle_p14 (u '' Set.Icc 0 r) 0 (cross3 (u 0) (u 1)) (u i) = u (i + 1)),
          azim 0 (u i) (u j) (u k) = 0
    ) :=
    ⟨KCZXLLE_p14, KCZXLLE_SYM_p14
⟩

#print axioms la14_capstone_w3


set_option maxHeartbeats 50000000 in

/-- misc_capstone_w1 (lane capstone-w4, 2026-11-05): every public top-level
exit of twelve modules (LA16 1, LA27 1, LA11 1, LA25 1, LA21 1, LA36 1, LA15 1, LA33 1, LA12 1, LA2 1, LA26 5, LA20 4; module order as listed, source declaration order within each module) that was newly closed after the w3 baseline
(da9b5fd4) and was never a conjunct of any existing capstone, re-exposed as
ONE conjunction so the Assembly `textCapstone` cone can consume it (19
of the 19 w4 delta exits; 0 dropped mechanically, reason
per name below).  Delta definition (measured, not assumed): a public
top-level `theorem` also present at da9b5fd4 with a `sorry` in its
declaration body (comments stripped) and with no `sorry` at HEAD, whose
probed `#print axioms` face is exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
19), whose statement declares no module-private constant (`✝` in the
`#check @` dump), whose declaration kind is `theorem`, and which is not
universe-polymorphic; MINUS the conjunct name set of every existing
capstone in LocalConcl (all w1/w2/w3 and older roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: w4 misc root, source
declaration order.  Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem misc_capstone_w1 :
    -- 1. FSQKWKK_p16 (LA16:829; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 v3 : V3) (h : azim v0 v1 v2 v3 ≤ Real.pi)
    ,
          azim v0 v2 v3 v1 ≤ Real.pi
    ) ∧
    -- 2. FEKTYIY_p27 (LA27:935; HOL `FEKTYIY`)
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
          v ∈ MMsV39 s → 3 < s.k → ¬Coplanar (({0} ∪ Set.range v : Set V3))
    ) ∧
    -- 3. PQCSXWG1_p11 (LA11:1432; no HOL anchor line in file docstring)
    (PQCSXWG1_concl_p11
    ) ∧
    -- 4. ASSWPOW_p25 (LA25:2050; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ) (his : isScsV39 s)
          (hv : v ∈ MMsV39 s) (hk : s.k = 4) (hbasic : scsBasicV39 s)
          (hb1 : s.b i (i + 1) ≤ 2 * h0) (hb2 : s.b (i + 1) (i + 2) ≤ 2 * h0),
          xrr (norm (v i)) (norm (v (i + 2))) (dist (v i) (v (i + 2))) ≤ 15.53
    ) ∧
    -- 5. PQCSXWG1_SYM_p21 (LA21:146; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6) (hnc : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (hx1 : x1 = dist v1 v0 ^ 2) (hx2 : x2 = dist v2 v0 ^ 2)
          (hx6 : x6 = dist v1 v2 ^ 2) (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6)
          (hv3 : v3 = mkSimplex1 v0 v2 v1 x2 x1 x3 x5 x4 x6),
          x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
          (v2 - v0) ⬝ᵥ cross3 (v1 - v0) (v3 - v0) > 0
    ) ∧
    -- 6. XWITCCN (LA36:2645; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
          BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅
    ) ∧
    -- 7. POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15 (LA15:420; no HOL anchor line in file docstring)
    (∀ u v w : V3,
          ({u, v, w} : Set V3) ⊆ ballAnnulus →
          Kepler.Packing ({u, v, w} : Set V3) →
          u ≠ v → u ≠ w → v ≠ w →
          v ∉ segment ℝ u w
    ) ∧
    -- 8. ear_acute_p33 (LA33:2002; no HOL anchor line in file docstring)
    (∀ (_hmn : main_nonlinear_terminal_v11)
    ,
          ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 →
          2 ≤ y3 → y3 ≤ 2 * h0 → 2 ≤ y4 → y4 ≤ 2 * h0 → 2 ≤ y6 → y6 ≤ 2 * h0 →
          3 ≤ y5 → 0 < upsX (y1 ^ 2) (y3 ^ 2) (y5 ^ 2) →
          dihY y1 y2 y3 y4 y5 y6 < Real.pi / 2
    ) ∧
    -- 9. sgtrnaf_p12 (LA12:282; no HOL anchor line in file docstring)
    (∀ {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
          (hu : unadornedV39 s) (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0),
          MMsV39 s ≠ ∅
    ) ∧
    -- 10. LDURDPN (LA2:1922; no HOL anchor line in file docstring)
    (∀ {u v w : V3} (huv : ¬ Collinear ℝ ({0, u, v} : Set V3))
          (huw : ¬ Collinear ℝ ({0, u, w} : Set V3)),
          (azim 0 u v w = Real.pi ↔
          (∃ A : Set V3, plane_p2 A ∧ ({0, u, v, w} : Set V3) ⊆ A) ∧
            ¬((affineSpan ℝ ({0, u} : Set V3) ∩ conv0_p2 {v, w} : Set V3) = ∅))
    ) ∧
    -- 11. AXJRPNC_p26 (LA26:1307; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (v : ℕ → V3) (i j : ℕ)
          (hs : isScsV39 s) (hbasic : scsBasicV39 s)
          (hb : ∀ i, s.b i (i + 1) ≤ cstab) (hv : MMsV39 s v)
          (hlunar : Lunar (v i) (v j) (Set.range v)
            (Set.range fun l : ℕ => ({v l, v (l + 1)} : Set V3))),
          s.k = 6 ∧ v j = v (i + 3)
    ) ∧
    -- 12. MXQTIED_PRIME_p26 (LA26:1531; no HOL anchor line in file docstring)
    (∀ (s s' : ScsV39) (v : ℕ → V3)
          (hs : isScsV39 s) (hs' : isScsV39 s') (hb : scsBasicV39 s) (hb' : scsBasicV39 s')
          (hM : scsM s = scsM s') (hk : s.k = s'.k) (hd : s'.d = s.d)
          (hv : v ∈ BBprimeV39 s) (hv' : BBsV39 s' v)
          (ha : ∀ i, s'.a i (i + 1) = s.a i (i + 1))
          (hab : ∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j),
          v ∈ BBprimeV39 s'
    ) ∧
    -- 13. MXQTIED_PRIME2_p26 (LA26:1550; no HOL anchor line in file docstring)
    (∀ (s s' : ScsV39) (v : ℕ → V3)
          (hs : isScsV39 s) (hs' : isScsV39 s') (hb : scsBasicV39 s) (hb' : scsBasicV39 s')
          (hM : scsM s = scsM s') (hk : s.k = s'.k) (hd : s'.d = s.d)
          (hv : v ∈ MMsV39 s) (hv' : BBsV39 s' v)
          (ha : ∀ i, s'.a i (i + 1) = s.a i (i + 1))
          (hab : ∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j),
          v ∈ BBprime2V39 s'
    ) ∧
    -- 14. MXQTIED_p26 (LA26:1608; no HOL anchor line in file docstring)
    (∀ (s s' : ScsV39) (v : ℕ → V3)
          (hs : isScsV39 s) (hs' : isScsV39 s') (hb : scsBasicV39 s) (hb' : scsBasicV39 s')
          (hM : scsM s = scsM s') (hk : s.k = s'.k) (hd : s'.d = s.d)
          (hv : v ∈ MMsV39 s) (hv' : BBsV39 s' v)
          (ha : ∀ i, s'.a i (i + 1) = s.a i (i + 1))
          (hab : ∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j),
          v ∈ MMsV39 s'
    ) ∧
    -- 15. PPBTYDQ_p26 (LA26:1631; no HOL anchor line in file docstring)
    (∀ (u v p : V3) (hu : ¬Collinear ℝ ({0, v, p} : Set V3))
          (hv : ¬Collinear ℝ ({0, u, p} : Set V3))
          (harc : arcV 0 u p + arcV 0 p v < Real.pi),
          ¬(0 ∈ convexHull ℝ ({u, v} : Set V3))
    ) ∧
    -- 16. AQICLXA_SLICE (LA20:1347; HOL `AQICLXA_SLICE`)
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 2}
          {scsPropEquV39 scs3M1 1, scsPropEquV39 scs5M1 1}
    ) ∧
    -- 17. AQICLXA (LA20:1398; HOL `AQICLXA`)
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs3M1, scs5M1}
    ) ∧
    -- 18. FUNOUYH_SLICE (LA20:1405; HOL `FUNOUYH_SLICE`)
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 3}
          {scsPropEquV39 scs4M2 1, scsPropEquV39 scs4M2 1}
    ) ∧
    -- 19. FZIOTEF (LA20:1437; HOL `FZIOTEF`)
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2}
    ) :=
    ⟨FSQKWKK_p16, FEKTYIY_p27, PQCSXWG1_p11, ASSWPOW_p25, PQCSXWG1_SYM_p21, XWITCCN,
      @POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15, ear_acute_p33, sgtrnaf_p12, LDURDPN,
      @AXJRPNC_p26, @MXQTIED_PRIME_p26, @MXQTIED_PRIME2_p26, @MXQTIED_p26, PPBTYDQ_p26,
      @AQICLXA_SLICE, @AQICLXA, @FUNOUYH_SLICE, @FZIOTEF⟩

#print axioms misc_capstone_w1
/-! ### w5 delta capstones la3/la6/la14/la16/la34 (lane capstone-w5,
2026-11-05, roadmap M0b fifth item): every clean public exit newly closed
or newly added after the w4 generation baseline (64959a80) that had never
been materialised into any capstone is re-exposed as ONE conjunction per
module group -- la3_capstone_w1 (8), la6_capstone_w4 (3),
la14_capstone_w4 (16), la16_capstone_w1 (2, XIVPHKS material moved to
XivphksKit by dcb7f63d), la34_capstone_w5 (7).  Total 36 exits; the five
`have hla3d/hla6d/hla14d/hla16d/hla34e` lines in Assembly.textCapstone pull
the capstone proof terms into the e2e cone (pure insertion there too, after
hmisc; the w1/w2/w3/w4 capstones stay wired).  Delta definition (measured at
the lane HEAD f51ed20b vs baseline 64959a80): (a) public top-level `theorem`
exports with a `sorry` in the baseline declaration body and none at HEAD,
or (b) public top-level `theorem` exports whose name did not exist at the
baseline; in both cases the probed `#print axioms` face is exactly
[propext, Classical.choice, Quot.sound], the statement declares no
module-private constant, the declaration kind is `theorem`, and it is not
universe-polymorphic, MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots, 1,540 member names;
intersection 0, verified mechanically).  All 36 are individually exactly
standard three.  LA10's 17 newly closed exports are out of scope by
workorder decision (all 17 exact-std3; 2 also universe-polymorphic); note
LA10 is now transitively reachable via LA6's import added in 697e3dfc, so a
future wave can wire it without a new LocalConcl import.  LA3 is reachable
transitively via LocalConcl -> LocalAuto14 -> LocalAuto6 -> LocalAuto3.
Environment-alignment scopes mirror module-local opens so the verbatim
signatures elaborate under the same name resolution: LA3 and LA6 carry
`open Kepler.Text.Fan`, LA14 carries `open Kepler.Text.V3Coe`; every other
module only opens `Kepler.Geom Set Classical`, already open in this file.
Zero import changes.  The exact cone increment is re-measured at the
orchestrator e2e gate. -/


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- la3_capstone_w1 (lane capstone-w5, 2026-11-05): every public top-level
exit of LocalAuto3 that was newly closed or newly added after the w4
generation baseline (64959a80) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (8 of the 8 w5 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
64959a80 with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD f51ed20b, or (b) a public top-level `theorem` whose
name did not exist at 64959a80 at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
8), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w5.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la3_capstone_w1 :
    -- 1. IDENTIFY_AZIM_CYCLE (LA3:751; no HOL anchor line in file docstring)
    (∀ {W : Set V3} {v w p u : V3}
          (h1 : ¬(W ⊆ {p})) (h2 : ¬Collinear3 v w p) (h3 : cyclicSet_p3 W v w)
          (h4 : u ≠ p ∧ u ∈ W)
          (h5 : ∀ q ∈ W, q ≠ p →
            azim v w p u < azim v w p q ∨
              azim v w p u = azim v w p q ∧
                ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖),
          azimCycle_p3 W v w p = u
    ) ∧
    -- 2. FIRST_AAUHTVE (LA3:1490; no HOL anchor line in file docstring)
    (∀ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    ,
          ∃ H : Hypermap (V3 × V3),
          (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
          (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
          (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
          (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
          (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id
    ) ∧
    -- 3. HYP_LEMMA (LA3:1515; no HOL anchor line in file docstring)
    (∀ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    ,
          ∃ H : Hypermap (V3 × V3),
          (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
          (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
          (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
          (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E
    ) ∧
    -- 4. ELMS_OF_HYPERMAP_HYP (LA3:1524; no HOL anchor line in file docstring)
    (∀ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    ,
          ∃ H : Hypermap (V3 × V3),
          HYP_p3 x V E = ((↑H.darts : Set (V3 × V3)),
            ((H.edgeMap : V3 × V3 → V3 × V3),
              ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3))))
    ) ∧
    -- 5. FAN_IMP_BIJ_V_NODE_OF_HYP (LA3:1919; no HOL anchor line in file docstring)
    (∀ {x : V3} {V : Set V3} {E : Set (Set V3)}
          (_hfan : FAN x V E),
          ∃ H : Hypermap (V3 × V3),
          (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
          (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
          (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
          (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
          Set.BijOn
            (fun u : V3 =>
              if u ∈ V then H.node (u, chooseNdPoint_p3 u E V) else (∅ : Set (V3 × V3)))
            V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V)
    ) ∧
    -- 6. LOCAL_FAN_IMP_BIJ_FF_NODES (LA3:1990; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (_h : localFan_p3 V E FF),
          ∃ H : Hypermap (V3 × V3),
          (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
          (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
          (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
          (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
          Set.BijOn (fun y : V3 × V3 => H.node y) FF
            ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V)
    ) ∧
    -- 7. WRGCVDR (LA3:2167; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (_hlf : localFan_p3 V E FF) (hro : V3 → V3),
          Set.BijOn (fun d : V3 × V3 => d.1) FF V ∧
          ((∀ x ∈ V, (x, hro x) ∈ FF) →
            (∀ x ∈ FF, x = (x.1, hro x.1)) →
            ∀ x ∈ V, V = orbitF_p3 hro x)
    ) ∧
    -- 8. IMP_FAN_V_PRIME_E_PRIME (LA3:2247; no HOL anchor line in file docstring)
    (∀ {v : V3} {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (_hfan : FAN v V E)
          (_hH : ∃ H : Hypermap (V3 × V3),
            (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
            (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 v V E ∧
            (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 v V E ∧
            (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 v V E ∧
            ∃ x ∈ H.darts, FF = H.face x),
          FAN v (vPrime_p3 V FF) (ePrime_p3 E FF)
    ) :=
    ⟨IDENTIFY_AZIM_CYCLE, FIRST_AAUHTVE, HYP_LEMMA, ELMS_OF_HYPERMAP_HYP,
      FAN_IMP_BIJ_V_NODE_OF_HYP, LOCAL_FAN_IMP_BIJ_FF_NODES, @WRGCVDR,
      @IMP_FAN_V_PRIME_E_PRIME⟩

#print axioms la3_capstone_w1


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- la6_capstone_w4 (lane capstone-w5, 2026-11-05): every public top-level
exit of LocalAuto6 that was newly closed or newly added after the w4
generation baseline (64959a80) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (3 of the 3 w5 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
64959a80 with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD f51ed20b, or (b) a public top-level `theorem` whose
name did not exist at 64959a80 at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
3), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w5.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la6_capstone_w4 :
    -- 1. HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih (LA6:2809; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v w : V3} {fv : Set (V3 × V3)}
          (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
          (hdihFor : ∀ HS' : Hypermap (V3 × V3),
            IsHyp_p2 0 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) HS' →
            dih2k_p2 HS' fv.ncard),
          localFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv
    ) ∧
    -- 2. CONDS_IN_V_PRIME_NUM2 (LA6:3166 (autoImplicit parameter leak FF, v, w, fw, n; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `CONDS_IN_V_PRIME_NUM2`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fw : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {n : ℕ} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfw : fw = HS.face (w, rhoNode1_p2 FF w))
          (hn : n < V.ncard) (hw : (rhoNode1_p2 FF)^[n] v = w),
          ∀ i : ℕ, i < V.ncard ∧ (rhoNode1_p2 FF)^[i] v ∈ vPrime_p2 V fw ↔
          i = 0 ∨ n ≤ i ∧ i < V.ncard
    ) ∧
    -- 3. PROVE_THE_SLICE_ASSUMPTION (LA6:3570 (autoImplicit parameter leak v, w; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `PROVE_THE_SLICE_ASSUMPTION`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} (hcl : convexLocalFan_p2 V E FF) (hv : v ∈ V)
          (hw : w ∈ V) (hvw : v ≠ w)
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E),
          ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
          ¬ Collinear ℝ ({0, z, t} : Set V3)
    ) :=
    ⟨HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih, CONDS_IN_V_PRIME_NUM2, PROVE_THE_SLICE_ASSUMPTION
⟩

#print axioms la6_capstone_w4


open Kepler.Text.V3Coe in
set_option maxHeartbeats 50000000 in

/-- la14_capstone_w4 (lane capstone-w5, 2026-11-05): every public top-level
exit of LocalAuto14 that was newly closed or newly added after the w4
generation baseline (64959a80) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (16 of the 16 w5 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
64959a80 with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD f51ed20b, or (b) a public top-level `theorem` whose
name did not exist at 64959a80 at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
16), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w5.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la14_capstone_w4 :
    -- 1. w15_char3 (LA14:5126; HOL `LOCAL_FAN_CHARACTER_OF_RHO_NODE3`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (h : LocalFan V E FF) {v : V3} (hv : v ∈ V) (i : ℕ),
          ¬ Collinear ℝ ({0, (rhoNode1 FF)^[i] v, (rhoNode1 FF)^[i + 1] v} : Set V3)
    ) ∧
    -- 2. w15_affLt_swap (LA14:5191; no HOL anchor line in file docstring)
    (∀ {a b x y : V3}
          (hx : x ∉ ({a, b} : Set V3)) (hy : y ∉ ({a, b} : Set V3)),
          y ∈ affLt ({a, b} : Set V3) ({x} : Set V3) ↔
          x ∈ affLt ({a, b} : Set V3) ({y} : Set V3)
    ) ∧
    -- 3. OPPOSITE_SIDES_IMP_INTER (LA14:5225; no HOL anchor line in file docstring)
    (∀ {va vb vc a b : V3}
          (hvab : va ≠ vb)
          (hd : Disjoint ({va, vb} : Set V3) ({vc} : Set V3))
          (ha : a ∈ affGt ({va, vb} : Set V3) ({vc} : Set V3))
          (hb : b ∈ affLt ({va, vb} : Set V3) ({vc} : Set V3)),
          conv0_p2 ({a, b} : Set V3) ∩
          (affineSpan ℝ ({va, vb} : Set V3) : Set V3) ≠ ∅
    ) ∧
    -- 4. SUCCESSIVE_RHO_NODE1_AFF_LT (LA14:5291; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3}
          (h : LocalFan V E FF) (hv : v ∈ V)
          (hU : {(rhoNode1 FF)^[n] v | n ≤ l} = U)
          (hP : plane_p2 P) (h0 : (0 : V3) ∈ P) (hUsub : U ⊆ P),
          ∀ i, 0 < i → i < l →
          (rhoNode1 FF)^[i - 1] v ∈
            affLt ({0, (rhoNode1 FF)^[i] v} : Set V3) ({(rhoNode1 FF)^[i + 1] v} : Set V3)
    ) ∧
    -- 5. TWO_SIDES_SUCESSIVE (LA14:5330; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v : V3} {l : ℕ} {U P : Set V3}
          (h : LocalFan V E FF) (hv : v ∈ V)
          (hU : {(rhoNode1 FF)^[n] v | n ≤ l} = U)
          (hP : plane_p2 P) (h0 : (0 : V3) ∈ P) (hUsub : U ⊆ P),
          ∀ i, 0 < i → i < l →
          conv0_p2 ({(rhoNode1 FF)^[i - 1] v, (rhoNode1 FF)^[i + 1] v} : Set V3) ∩
            (affineSpan ℝ ({0, (rhoNode1 FF)^[i] v} : Set V3) : Set V3) ≠ ∅
    ) ∧
    -- 6. w15_clf2 (LA14:5363; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (h : ConvexLocalFan V E FF),
          convexLocalFan_p2 V E FF
    ) ∧
    -- 7. CNVX_IMP_INTERIOR_ANGLE_PI (LA14:5386; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} {l : ℕ} {U P : Set V3}
          (h : ConvexLocalFan V E FF) (hv : v ∈ V)
          (hU : {(rhoNode1 FF)^[n] v | n ≤ l} = U)
          (hP : plane_p2 P) (h0 : (0 : V3) ∈ P) (hUsub : U ⊆ P),
          ∀ i, 0 < i → i < l →
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] v) = Real.pi
    ) ∧
    -- 8. CONV02_SU_CONV2 (LA14:5554; HOL `CONV02_SU_CONV2`)
    (∀ (a b : V3)
    ,
          conv0_p2 ({a, b} : Set V3) ⊆ convexHull ℝ ({a, b} : Set V3)
    ) ∧
    -- 9. AZIM_EQ_PI_ALT (LA14:5634; HOL `AZIM_EQ_PI_ALT`)
    (∀ {u v w : V3}
          (huv : ¬ Collinear3 0 u v) (huw : ¬ Collinear3 0 u w),
          azim 0 u v w = Real.pi ↔ w ∈ affLt ({0, u} : Set V3) ({v} : Set V3)
    ) ∧
    -- 10. w16_affGe_empty_singleton (LA14:5745; no HOL anchor line in file docstring)
    (∀ (x : V3)
    ,
          affGe ({x} : Set V3) (∅ : Set V3) = {x}
    ) ∧
    -- 11. w16_smul_mem_affGe (LA14:5791; no HOL anchor line in file docstring)
    (∀ {u : V3} (hu : u ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    ,
          t • u ∈ affGe ({0} : Set V3) ({u} : Set V3)
    ) ∧
    -- 12. w16_smul_mem_affLt (LA14:5798; no HOL anchor line in file docstring)
    (∀ {u : V3} (hu : u ≠ 0) {t : ℝ} (ht : t < 0)
    ,
          t • u ∈ affLt ({0} : Set V3) ({u} : Set V3)
    ) ∧
    -- 13. w16_affGt_empty_subset (LA14:5805; no HOL anchor line in file docstring)
    (∀ {S : Set V3} (h0S : (0:V3) ∉ S)
    ,
          affGt (∅ : Set V3) S ⊆ affGt ({0} : Set V3) S
    ) ∧
    -- 14. w16_noWrap (LA14:5867; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v0 : V3} {vv : ℕ → V3} {k i : ℕ}
          (h : ConvexLocalFan V E FF) (hv0 : v0 ∈ V) (hk : V.ncard = k)
          (hcol : ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
          (hiter : ∀ n, (rhoNode1 FF)^[n] v0 = vv n)
          (hi : i + 1 < k),
          ¬(azim 0 v0 (vv 1) (vv i) = Real.pi ∧ azim 0 v0 (vv 1) (vv (i + 1)) = 0)
    ) ∧
    -- 15. MONO_AZIM_AS_BTA_I (LA14:6145; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v0 : V3} {vv : ℕ → V3} {bta : ℕ → ℝ} {k : ℕ}
          (h : ConvexLocalFan V E FF) (hv0 : v0 ∈ V) (hk : V.ncard = k)
          (hcol : ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
          (hiter : ∀ i, (rhoNode1 FF)^[i] v0 = vv i)
          (hbta : ∀ i, azim 0 v0 (vv 1) (vv i) = bta i),
          ∀ i j, i < j → j < k → bta i ≤ bta j
    ) ∧
    -- 16. EGHNAVX (LA14:6211; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v0 : V3} {vv : ℕ → V3} {bta : ℕ → ℝ} {k : ℕ}
          (h : ConvexLocalFan V E FF) (hv0 : v0 ∈ V) (hk : V.ncard = k)
          (hcol : ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
          (hiter : ∀ i, (rhoNode1 FF)^[i] v0 = vv i)
          (hbta : ∀ i, azim 0 v0 (vv 1) (vv i) = bta i),
          bta 1 = 0 ∧ bta (k - 1) ≤ Real.pi ∧
          (∀ i j, i < j → j < k → bta i ≤ bta j) ∧
          (∀ i, (bta i = 0 ∧ i < k →
              (∀ j, 0 < j ∧ j < i → interiorAngle1 0 FF (vv j) = Real.pi) ∧
              ({z : V3 | ∃ n, 0 < n ∧ n ≤ i ∧ vv n = z} ⊆
                affGt ({0, v0} : Set V3) ({vv 1} : Set V3))) ∧
            (bta i = bta (k - 1) ∧ 0 < i ∧ i < k - 1 →
              (∀ j, i < j ∧ j < k → interiorAngle1 0 FF (vv j) = Real.pi) ∧
              ({z : V3 | ∃ n, i ≤ n ∧ n < k ∧ vv n = z} ⊆
                affGt ({0, v0} : Set V3) ({vv (k - 1)}))))
    ) :=
    ⟨w15_char3, w15_affLt_swap, OPPOSITE_SIDES_IMP_INTER, SUCCESSIVE_RHO_NODE1_AFF_LT,
      TWO_SIDES_SUCESSIVE, w15_clf2, CNVX_IMP_INTERIOR_ANGLE_PI, @CONV02_SU_CONV2,
      AZIM_EQ_PI_ALT, w16_affGe_empty_singleton, w16_smul_mem_affGe, w16_smul_mem_affLt,
      @w16_affGt_empty_subset, w16_noWrap, MONO_AZIM_AS_BTA_I, EGHNAVX⟩

#print axioms la14_capstone_w4


set_option maxHeartbeats 50000000 in

/-- la16_capstone_w1 (lane capstone-w5, 2026-11-05): every public top-level
exit of XivphksKit that was newly closed or newly added after the w4
generation baseline (64959a80) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (2 of the 2 w5 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
64959a80 with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD f51ed20b, or (b) a public top-level `theorem` whose
name did not exist at 64959a80 at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
2), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w5.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la16_capstone_w1 :
    -- 1. XIVPHKS_p16 (XIVPHKS:360; no HOL anchor line in file docstring)
    (∀ (W : ℕ → Set V3) (a d : ℕ → ℕ → ℕ → ℝ) (e : ℝ) (n r : ℕ)
          (w : ℕ → V3) (hn : 1 ≤ n) (hr : n - 1 = r)
          (hpair : (Set.Icc (0:ℕ) n).Pairwise fun i j => ¬ Collinear3 0 (w i) (w j))
          (hd : (fun i j k => dihV 0 (w i) (w j) (w k)) = d)
          (ha : (fun i j k => azim 0 (w i) (w j) (w k)) = a)
          (hW : (fun i => wedgeGe 0 (w i) (w (i + 1)) (w (i - 1))) = W)
          (he : 0 < 2 * e)
          (h1 : ∀ i ∈ Finset.Icc 1 r, 2 * e < a i (i + 1) (i - 1))
          (h2 : ∀ i ∈ Finset.Icc 1 r, a i (i + 1) (i - 1) ≤ Real.pi)
          (h3 : ∀ p q, ({p, q, q + 1} : Finset ℕ) ⊆ Finset.Icc 0 r → p ≠ q →
            p ≠ q + 1 → d p q (q + 1) < e)
          (h4 : ∀ p q, ({p, p + 1, q} : Finset ℕ) ⊆ Finset.Icc 0 r → q > p + 1 →
            d p (p + 1) q < e)
          (h5 : ∀ p q, ({p + 1, p, q} : Finset ℕ) ⊆ Finset.Icc 0 r → q < p →
            d (p + 1) p q < e),
          (∀ k j, j + k ≤ r → w j ∈ W (j + k)) ∧
          (∀ k j, 1 ≤ j → j + k ≤ r → w (j + k) ∈ W j)
    ) ∧
    -- 2. XIVPHKS_SHIFT_p16 (XIVPHKS:620; no HOL anchor line in file docstring)
    (∀ (W : ℕ → Set V3) (a d : ℕ → ℕ → ℕ → ℝ) (e : ℝ)
          (r : ℕ) (w : ℕ → V3)
          (hpair1 : (Set.Icc (0:ℕ) (r + 1)).Pairwise fun i j => ¬ Collinear3 0 (w i) (w j))
          (hpair2 : (Set.Icc (1:ℕ) (r + 2)).Pairwise fun i j => ¬ Collinear3 0 (w i) (w j))
          (hd : (fun i j k => dihV 0 (w i) (w j) (w k)) = d)
          (ha : (fun i j k => azim 0 (w i) (w j) (w k)) = a)
          (hW : (fun i => wedgeGe 0 (w i) (w (i + 1)) (w (i - 1))) = W)
          (he : 0 < 2 * e)
          (h1 : ∀ i ∈ Finset.Icc 1 (r + 1), 2 * e < a i (i + 1) (i - 1))
          (h2 : ∀ i ∈ Finset.Icc 1 (r + 1), a i (i + 1) (i - 1) ≤ Real.pi)
          (h3 : ∀ p q, ({p, q, q + 1} : Finset ℕ) ⊆ Finset.Icc 1 (r + 1) → p ≠ q →
            p ≠ q + 1 → d p q (q + 1) < e)
          (h4 : ∀ p q, ({p, p + 1, q} : Finset ℕ) ⊆ Finset.Icc 1 (r + 1) →
            q > p + 1 → d p (p + 1) q < e)
          (h5 : ∀ p q, ({p + 1, p, q} : Finset ℕ) ⊆ Finset.Icc 1 (r + 1) → q < p →
            d (p + 1) p q < e),
          (∀ k j, 1 ≤ j → j + k ≤ r + 1 → w j ∈ W (j + k)) ∧
          (∀ k j, 1 ≤ j → j + k ≤ r + 1 → w (j + k) ∈ W j)
    ) :=
    ⟨XIVPHKS_p16, XIVPHKS_SHIFT_p16
⟩

#print axioms la16_capstone_w1


set_option maxHeartbeats 50000000 in

/-- la34_capstone_w5 (lane capstone-w5, 2026-11-05): every public top-level
exit of LocalAuto34 that was newly closed or newly added after the w4
generation baseline (64959a80) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (7 of the 7 w5 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
64959a80 with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD f51ed20b, or (b) a public top-level `theorem` whose
name did not exist at 64959a80 at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
7), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 28 roots + PackingConcl 5 roots; intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w5.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la34_capstone_w5 :
    -- 1. DEFORMATION_LUNAR_AFFINE_HULL_p34 (LA34:5128 (autoImplicit parameter leak FF''; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `DEFORMATION_LUNAR_AFFINE_HULL`)
    (∀ {FF'' : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 v w1 : V3) (x1 x2 x6 a : ℝ) (V : Set V3) (E : Set (Set V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hvv2 : v ≠ v2) (hw1v2 : w1 ≠ v2)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF'')
          (hV : Set.range w = V)
          (hE : Set.range (fun i : ℕ => {w i, w (i + 1)}) = E)
          (hlun : Lunar v w1 V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t → t < e →
          v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t ∈ affineSpan ℝ ({0, v, w1, v2} : Set V3)
    ) ∧
    -- 2. DEFORMATION_LUNAR_AFFINE_HULL_V1_p34 (LA34:5164; HOL `DEFORMATION_LUNAR_AFFINE_HULL_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 v w1 : V3) (x1 x2 x6 a : ℝ) (V : Set V3) (E : Set (Set V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hl1 : w (l + 1) = v1) (hn : ‖v2‖ ≠ 2)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hvv2 : v ≠ v2) (hw1v2 : w1 ≠ v2)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = Set.range (fun i : ℕ => (w i, w (i + 1))))
          (hV : Set.range w = V)
          (hE : Set.range (fun i : ℕ => {w i, w (i + 1)}) = E)
          (hlun : Lunar v w1 V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, t ∈ Icc (-e) e →
          v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t ∈ affineSpan ℝ ({0, v, w1, v2} : Set V3)
    ) ∧
    -- 3. V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34 (LA34:5213; no HOL anchor line in file docstring)
    (∀ (hz : ZLZTHIC_prop_p34)
          (hm : MHAEYJN_prop_p34) (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ) (x1 x2 x6 : ℝ)
          (v1 v2 : V3) (a : ℝ)
          (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hk : 3 < k)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hn2 : ¬(2 = ‖v2‖))
          (hJ : ∀ i, ¬s.J l i)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
            E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          ConvexLocalFan (Set.range fun i => v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t)
            (Set.range fun i => {v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t,
              v3DeforV4_p34 a x1 x2 x6 v1 v2 (w (i + 1)) t})
            (Set.range fun i => (v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t,
              v3DeforV4_p34 a x1 x2 x6 v1 v2 (w (i + 1)) t))
    ) ∧
    -- 4. INTERIOR_ANGLE_SAME_V3_DEFOR1_p34 (LA34:5695; HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e1 : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hBBd : ∀ t : ℝ, 0 < t → t < e1 →
            BBsV39 s (fun i => v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t))
          (he1 : 0 < e1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t → t < e →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            ((rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF))^[i]
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l % k)) t)) =
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k)))
    ) ∧
    -- 5. DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34 (LA34:7394; HOL `DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 v w1 : V3) (x1 x2 x6 a : ℝ) (V : Set V3) (E : Set (Set V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hl : w l = v2) (hlk : w (l + k - 1) = v1) (hn : ‖v2‖ ≠ 2)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hvv2 : v ≠ v2) (hw1v2 : w1 ≠ v2)
          (hV : Set.range w = V)
          (hE : Set.range (fun i : ℕ => {w i, w (i + 1)}) = E)
          (hlun : Lunar v w1 V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, t ∈ Icc (-e) e →
          v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v2 t ∈ affineSpan ℝ ({0, v, w1, v2} : Set V3)
    ) ∧
    -- 6. V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34 (LA34:7432; no HOL anchor line in file docstring)
    (∀ (hz : ZLZTHIC_prop_p34)
          (hm : MHAEYJN_prop_p34) (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ) (x1 x2 x6 : ℝ)
          (v1 v2 : V3) (a : ℝ)
          (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hk : 3 < k)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hn2 : ¬(2 = ‖v2‖))
          (hJ : ∀ i, ¬s.J l i)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
            E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          ConvexLocalFan (Set.range fun i => v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t)
            (Set.range fun i => {v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t,
              v3DeforV4_p34 a x1 x2 x6 v1 v2 (w (i + 1)) t})
            (Set.range fun i => (v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t,
              v3DeforV4_p34 a x1 x2 x6 v1 v2 (w (i + 1)) t))
    ) ∧
    -- 7. INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34 (LA34:7607; HOL `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e1 : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (haz : azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (haff : w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1)
          (hBBd : ∀ t : ℝ, 0 < t → t < e1 →
            BBsV39 s (fun i => v3DeforV4_p34 a x1 x2 x6 v1 v2 (w i) t))
          (he1 : 0 < e1)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, ∀ i : ℕ, 0 < t → t < e →
          interiorAngle1 0 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF)
            ((rhoNode1 (deformedFF4_p34 x1 x2 x6 v1 v2 t FF))^[i]
              (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l % k)) t)) =
          interiorAngle1 0 FF ((rhoNode1 FF)^[i] (w (l % k)))
    ) :=
    ⟨@DEFORMATION_LUNAR_AFFINE_HULL_p34, DEFORMATION_LUNAR_AFFINE_HULL_V1_p34,
      V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34, INTERIOR_ANGLE_SAME_V3_DEFOR1_p34,
      DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34,
      V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34,
      INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34⟩

#print axioms la34_capstone_w5
/-! ### w6 delta capstones la6/la18/la34 (lane capstone-w6,
2026-11-05, roadmap M0b sixth item): every clean public exit newly closed
or newly added after the w5 generation baseline (f51ed20b) that had never
been materialised into any capstone is re-exposed as ONE conjunction per
module group -- la6_capstone_w6 (8), la18_capstone_w6 (1), la34_capstone_w6
(2).  Total 11 exits; the three `have hla6f/hla18f/hla34f` lines in
Assembly.textCapstone pull the capstone proof terms into the e2e cone (pure
insertion there too, after hla34e; the w1/w2/w3/w4/w5 capstones stay wired).
Delta definition (measured at the lane HEAD 550697b9 vs baseline f51ed20b):
(a) public top-level `theorem` exports with a `sorry` in the baseline
declaration body and none at HEAD, or (b) public top-level `theorem` exports
whose name did not exist at the baseline; in both cases the probed
`#print axioms` face is exactly [propext, Classical.choice, Quot.sound], the
statement declares no module-private constant, the declaration kind is
`theorem`, and it is not universe-polymorphic, MINUS the conjunct name set
of every existing capstone (LocalConcl 33 roots + PackingConcl 5 roots,
1,576 member names; intersection 0, verified mechanically).  All 11 are
individually exactly standard three.  The w5 delivery's LA18 top-up
(SUM_AZIM_EQ_ANGLE_LE4_FUN_p18), the LA6 HAFL/HAFL2 closures and the LA6
MONO_AZIM_AS_BTA_I_p2 cluster, and the LA34 W12 TAUSTAR pair are all
accounted for.  LA14 w17 was still uncommitted at the lane HEAD (dirty
worktree, not read) and is recorded as w7 drift.  Environment-alignment
scopes mirror module-local opens so the verbatim signatures elaborate under
the same name resolution: LA6 carries `open Kepler.Text.Fan`; LA18 and LA34
only open `Kepler.Geom Set Classical`, already open in this file.  Zero
import changes.  The exact cone increment is re-measured at the orchestrator
e2e gate. -/


open Kepler.Text.Fan in
set_option maxHeartbeats 50000000 in

/-- la6_capstone_w6 (lane capstone-w6, 2026-11-05): every public top-level
exit of LocalAuto6 that was newly closed or newly added after the w5
generation baseline (f51ed20b) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (8 of the 8 w6 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
f51ed20b with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD 550697b9, or (b) a public top-level `theorem` whose
name did not exist at f51ed20b at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
8), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 33 roots + PackingConcl 5 roots, 1,576 member names;
intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w6.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la6_capstone_w6 :
    -- 1. w2_slice_hyp_simple (LA6:2976 (autoImplicit parameter leak V, FF, v, w, fv; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); no HOL anchor line in file docstring)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
          (HS' : Hypermap (V3 × V3))
          (hHS' : IsHyp_p2 0 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) HS'),
          HS'.Simple
    ) ∧
    -- 2. HAFL_CIRCLE_FORM_LOCAL_FAN (LA6:3366 (autoImplicit parameter leak FF, v, w, fv; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v)),
          localFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv
    ) ∧
    -- 3. HAFL_CIRCLE_FORM_LOCAL_FAN2 (LA6:3387 (autoImplicit parameter leak FF, v, w, fv, fw; statement = source signature with the printer's leading implicit binders made explicit (keeps source set-literal ascriptions)); HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`)
    (∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)} {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} {v w : Kepler.Geom.V3} {fv fw : Set (Kepler.Geom.V3 × Kepler.Geom.V3)} (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hvw : v ≠ w)
          (hcol : ∀ z t : V3, z ∈ ({v, w} : Set V3) → t ∈ V \ {z} →
            ¬ Collinear ℝ ({0, z, t} : Set V3))
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p2 x E)
          (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
          (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
          (hfw : fw = HS.face (w, rhoNode1_p2 FF w)),
          localFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv ∧
          localFan_p2 (vPrime_p2 V fw) (ePrime_p2 (E ∪ {{w, v}}) fw) fw
    ) ∧
    -- 4. monoStepCore_p2 (LA6:4221; no HOL anchor line in file docstring)
    (∀ {u b x y : V3} (hu0 : u ≠ 0)
          (hb : ¬ Collinear3 0 u b) (hx : ¬ Collinear3 0 u x)
          (hy : ¬ Collinear3 0 u y) (hx0 : x ≠ 0) (hncxy : ¬ Collinear3 0 x y)
          (hvapi : azim 0 u b x ≤ Real.pi)
          (hdart0 : 0 ≤ azim 0 x y u) (hdartpi : azim 0 x y u ≤ Real.pi)
          (hvb0 : 0 ≤ azim 0 u b y),
          azim 0 u b x ≤ azim 0 u b y ∨
          (azim 0 u b x = Real.pi ∧ azim 0 u b y = 0)
    ) ∧
    -- 5. monoStepOrbit_p2 (LA6:4270; no HOL anchor line in file docstring)
    (∀ (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
          (hr0 : ρ 0 = v0) (hv0 : v0 ≠ 0) (hb : ¬ Collinear3 0 v0 b)
          (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 v0 (ρ i))
          (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
          (hbnds : ∀ i, 0 < i → i < k → 0 ≤ azim 0 v0 b (ρ i) ∧
            azim 0 v0 b (ρ i) ≤ Real.pi)
          (hdart : ∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
            0 ≤ azim 0 (ρ i) (ρ (i + 1)) v0 ∧
            azim 0 (ρ i) (ρ (i + 1)) v0 ≤ Real.pi) (i : ℕ) (hik : i + 1 < k),
          azim 0 v0 b (ρ i) ≤ azim 0 v0 b (ρ (i + 1)) ∨
          (azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0)
    ) ∧
    -- 6. monoWindowNowrap_p2 (LA6:4293; no HOL anchor line in file docstring)
    (∀ (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
          (hr0 : ρ 0 = v0) (hv0 : v0 ≠ 0) (hb : ¬ Collinear3 0 v0 b)
          (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 v0 (ρ i))
          (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
          (hbnds : ∀ i, 0 < i → i < k → 0 ≤ azim 0 v0 b (ρ i) ∧
            azim 0 v0 b (ρ i) ≤ Real.pi)
          (hdart : ∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
            0 ≤ azim 0 (ρ i) (ρ (i + 1)) v0 ∧
            azim 0 (ρ i) (ρ (i + 1)) v0 ≤ Real.pi)
          (hnowrap : ∀ i, i + 1 < k →
            ¬(azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0))
          {i j : ℕ} (hij : i < j) (hjk : j < k),
          azim 0 v0 b (ρ i) ≤ azim 0 v0 b (ρ j)
    ) ∧
    -- 7. w16_noWrap_p2 (LA6:4333; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v0 : V3} {vv : ℕ → V3} {k i : ℕ}
          (hcl : convexLocalFan_p2 V E FF) (hv0 : v0 ∈ V) (hk : V.ncard = k)
          (hcol : ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
          (hiter : ∀ n, (rhoNode1_p2 FF)^[n] v0 = vv n)
          (hi : i + 1 < k),
          ¬(azim 0 v0 (vv 1) (vv i) = Real.pi ∧ azim 0 v0 (vv 1) (vv (i + 1)) = 0)
    ) ∧
    -- 8. MONO_AZIM_AS_BTA_I_p2 (LA6:4610; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v0 : V3} {vv : ℕ → V3} {bta : ℕ → ℝ} {k : ℕ}
          (hcl : convexLocalFan_p2 V E FF) (hv0 : v0 ∈ V) (hk : V.ncard = k)
          (hcol : ∀ v ∈ V, v ≠ v0 → ¬ Collinear ℝ ({0, v0, v} : Set V3))
          (hiter : ∀ i, (rhoNode1_p2 FF)^[i] v0 = vv i)
          (hbta : ∀ i, azim 0 v0 (vv 1) (vv i) = bta i),
          ∀ i j, i < j → j < k → bta i ≤ bta j
    ) :=
    ⟨w2_slice_hyp_simple, HAFL_CIRCLE_FORM_LOCAL_FAN, HAFL_CIRCLE_FORM_LOCAL_FAN2,
      monoStepCore_p2, monoStepOrbit_p2, monoWindowNowrap_p2, w16_noWrap_p2,
      MONO_AZIM_AS_BTA_I_p2⟩

#print axioms la6_capstone_w6


set_option maxHeartbeats 50000000 in

/-- la18_capstone_w6 (lane capstone-w6, 2026-11-05): every public top-level
exit of LocalAuto18 that was newly closed or newly added after the w5
generation baseline (f51ed20b) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (1 of the 1 w6 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
f51ed20b with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD 550697b9, or (b) a public top-level `theorem` whose
name did not exist at f51ed20b at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
1), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 33 roots + PackingConcl 5 roots, 1,576 member names;
intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w6.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la18_capstone_w6 :
    -- 1. SUM_AZIM_EQ_ANGLE_LE4_FUN_p18 (LA18:1885; no HOL anchor line in file docstring)
    (∀ (ff : V3 → ℝ) (s : ScsV39)
          (vv : ℕ → V3) (p : ℕ) (u : V3) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (hk : ¬s.k ≤ 3) (hBB : BBsV39 s vv)
          (his : isScsV39 s) (hu : vv (p % s.k) = u) (hV : Set.range vv = V)
          (hE : (Set.range fun i => {vv i, vv (i + 1)}) = E)
          (hFF : (Set.range fun i => (vv i, vv (i + 1))) = FF),
          setSum {i | i < s.k}
            (fun i => ff (vv (i + p % s.k)) *
              interiorAngle1 0 FF ((rhoNode1_p18 FF)^[i] u)) =
          setSum FF (fun e => ff e.1 * azimInFan_p18 e E)
    ) :=
    SUM_AZIM_EQ_ANGLE_LE4_FUN_p18

#print axioms la18_capstone_w6


set_option maxHeartbeats 50000000 in

/-- la34_capstone_w6 (lane capstone-w6, 2026-11-05): every public top-level
exit of LocalAuto34 that was newly closed or newly added after the w5
generation baseline (f51ed20b) and was never a conjunct of any existing
capstone, re-exposed as ONE conjunction so the Assembly `textCapstone` cone
can consume it (2 of the 2 w6 delta exits; 0
dropped mechanically, reason per name below).  Delta definition (measured,
not assumed): either (a) a public top-level `theorem` also present at
f51ed20b with a `sorry` in its declaration body (comments stripped) and no
`sorry` at lane HEAD 550697b9, or (b) a public top-level `theorem` whose
name did not exist at f51ed20b at all; in both cases the probed
`#print axioms` face must be exactly [propext, Classical.choice,
Quot.sound] (no sorryAx, no other axiom; checked individually for all
2), the statement must declare no module-private constant (`✝` in the
`#check @` dump), the declaration kind must be `theorem`, and it must not
be universe-polymorphic; MINUS the conjunct name set of every existing
capstone (LocalConcl 33 roots + PackingConcl 5 roots, 1,576 member names;
intersection 0).
Provenance: conjunct text is the declaration's source signature (binders +
conclusion, copied verbatim and mechanically split at the binder/conclusion
separator by scripts/gen_items_w6.py); conjuncts whose source text leaves an
autoImplicit variable free are emitted from the source signature with the
printer's leading implicit binder run (module variables + the leaked
autoImplicit names, printer order) written out explicitly, so the capstone
itself stays parameter-free while the source's set-literal ascriptions
(e.g. `({v, w} : Set V3)`) survive (marked printer-form in their
per-conjunct comment); semantic identity is re-verified by the elaboration
of the `⟨...⟩` assembly below (each component must unify definitionally with
its conjunct); per-conjunct comments carry each exit's source line and
file-local docstring HOL anchor.  Conjunct order: source declaration order.
Mechanical drops: none.
Body = the assembly of the exit constants -- zero new proof obligations,
zero new imports. -/
theorem la34_capstone_w6 :
    -- 1. TAUSTAR_V3_DEFOR_p34 (LA34:5938; no HOL anchor line in file docstring)
    (TAUSTAR_V3_DEFOR_concl_p34
    ) ∧
    -- 2. TAUSTAR_V3_DEFOR_TWO_CASES_p34 (LA34:7865; no HOL anchor line in file docstring)
    (TAUSTAR_V3_DEFOR_TWO_CASES_concl_p34
    ) :=
    ⟨TAUSTAR_V3_DEFOR_p34, TAUSTAR_V3_DEFOR_TWO_CASES_p34
⟩

#print axioms la34_capstone_w6

end Kepler.Text
