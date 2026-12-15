/-
Kepler.Text.LocalAuto3 — port of Flyspeck `local/WRGCVDR.hl` (module
`Wrgcvdr_cizmrrh`, Truong Nguyen Quang, 2010-03-30; 3331 lines, 23
`new_definition` + 1 `new_specification` + 97 theorems): the local-fan
hypermap layer — `darts_of_hyp`/`ee/nn/ff_of_hyp` dart maps, the
`azim_cycle`/`ivs_azim_cycle` cyclic-order kit, `dih2k` hypermaps,
`local_fan`, and the MFMPCVM/PJRIMCV/localization entry defs
(`v_prime`, `e_prime`, `generic`, `circular`, `lunar`).

Encoding notes (per Kepler/Text/Polytope.lean conventions):
- HOL `real^3` ↔ `V3`; `vec 0` ↔ `(0 : V3)`; `ITER n f` ↔ `f^[n]`
  (`Nat.iterate`); HOL `POWER n f` collapses to `Nat.iterate` too, so
  `POWER_TO_ITER` is a definitional no-op (documented at the statement).
- HOL `hypermap` type ↔ `structure Hypermap` (Kepler.Text.Hypermap, imported
  transitively via Kepler.Text.Fan). The HOL tuple constructor
  `hypermap (D,e,n,f)` + `tuple_hypermap`/`hypermap_tybij` round-trip is
  ABSORBED by the structure: the permutation side-conditions are fields.
  Consequently `HYP_LEMMA`/`ELMS_OF_HYPERMAP_HYP`/`local_fan` are rendered
  with an existential `H : Hypermap (V3 × V3)` whose components equal the
  components of `HYP_p3 x V E` — the faithful reading of
  `let H = hypermap (HYP (vec 0,V,E)) in …`.
- HOL `e permutes D` on `Equiv.Perm` maps ↔ `PermutesOn` (repo); on plain
  functions `g : V3×V3 → V3×V3` it is rendered by the local 3-conjunct
  `permutesF_p3` below (injectivity on D, identity off D).
- HOL `CARD` on sets ↔ `Set.ncard` (ENat; infinity ↦ 0 junk matches HOL's
  junk-free `CARD` only on finite sets); `CARD (dart H)` ↔ `H.darts.card`.
  In `localFan_p3` the conjunct `dih2k H (CARD FF)` is rendered with
  `(Set.ncard FF).toNat` (faces of local fans are finite; see
  `LOCAL_FAN_FINITE_FF`).
- `azim_cycle` is NOT yet ported upstream (flyspeck sphere.hl:414, the
  minimal-azimuth choice with norm tiebreak, condition `W SUBSET {p}`);
  `azimCycle_p3` is a verbatim `_p3` copy — NEEDS: move to the fan_defs /
  sphere layer at merge and re-point.
  DEDUP (atn2-merge pass): the merge landed `Kepler.Text.SphereKit` for the
  numeric kit only; the localization/fan kit (`EE`, `azim_cycle`,
  `azim_in_fan`, …) is DEFERRED there (no rendering bridge yet), so
  `azimCycle_p3`/`EE_p3` stay as the `_p3` lane home and were NOT deleted
  (no hosted twin in this file; otherwise a no-op pass).
- Names suffixed `_p3` overlap the localization lane (LocalAuto2 worker owns
  `localization.hl`, whose definitions share these HOL names) or upstream
  files; they are deliberate local copies for independent compilation —
  NEEDS: dedup against `PackingAuto2.wedgeGe` (identical body) and
  `PolyAuto1.cyclicSet` at merge. `chooseNdPoint_p3` is defined after
  `IN_V_OF_FAN_EXISTS_DART` (name-resolution order in Lean).
- DISCHARGE note: theorems here are stated and proved standalone; where a
  conclusion coincides in shape with an appendix (LocalAuto1) result, no
  dependence is taken — consumers may discharge such goals by shape-matching
  either file.
- FILL LEDGER (proof-fill worker, this wave): 12 of the 30 sorried
  declarations were discharged; then the bij wave discharged 7 more
  (CYCLIC_SET_IMP_STABLE_SET2 via TopologyFan.orbit_eq_setOfEdge;
  IN_NODE_IMP_FIRST_EQ; BIJ_BETWEEN_FF_AND_V; DIH2K_IMP_PRE_SIMPLE_HYP,
  DIH2K_IMP_SIMPLE_HYPERMAP, DIH_IMP_EVERY_NODE_INTER_FACE,
  DIH2K_IMP_NODE_MAP_X_DIFF_X — private working copies live in the aux kit
  `p3_*` before CYCLIC_SET_IMP_STABLE_SET2); 11 giants remain
  (IDENTIFY_AZIM_CYCLE, FIRST_AAUHTVE, HYP_LEMMA, ELMS_OF_HYPERMAP_HYP,
  FAN_IMP_BIJ_V_NODE_OF_HYP, LOCAL_FAN_IMP_BIJ_FF_NODES, WRGCVDR,
  IMP_FAN_V_PRIME_E_PRIME, AFF_GE_TO_AFF_GT2_GE1,
  AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL, CIZMRRH).
  Filled: EXIS_SMALLEST_WITH_AZIM_ORD (lex-min port of the proved
  LocalAuto7.AZIM_CYCLE_BASIC_PROPERTIES technique); AZIM_CYCLE_EQ_SIGMA_FAN,
  IVS_AZIM_AS_SIGMA_FAN, IVS_AZIM_PROPERTIES, IVS_AZIM_EQ_INVERSE_SIGMA_FAN
  (via the importable Fan.lean kit SIGMA_FAN/unique_azim_point_fan/
  mono_sigma_fan/INVERSE1_SIGMA_FAN); IN_DARTS_IFF_NN_OF_HYP_TOO,
  FAN_IMP_NN_OF_HYP_PERMUTES_DARTS, FAN_IMP_IN_DARTS_IFF_FF_TOO,
  FAN_IMP_FACE_MAP_PERMUTES_DARTS, FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP,
  N_HYP_TO_AZIM_CYCLE_LEM, ITER_AZIM_CYCLE_EQ_ITER_SIGMA (via
  nFanPair/fFanPair dart kit + private shim helpers FAN_darts_dichotomy,
  nnOfHyp_isolated, ffOfHyp_isolated, nnOfHyp_eq_nFanPair,
  ffOfHyp_eq_fFanPair, nnOfHyp_dart below); AZIM_CYCLE_PROPERTIES is now
  unconditional (was proved modulo EXIS_SMALLEST_WITH_AZIM_ORD).
- Anonymous HOL `prove(...)` blocks (e.g. WRGCVDR.hl:238) are kept as named
  helpers (`PAIRS_IN_UNIONS`); tactic-only `let`s (`SET_TAC`,
  `TR_SET_RULE`, `types_in_th`, `SMOOTH_GEN_ALL`, `AFF_SGN_TRULE`, …) have
  no Lean counterpart; the two bare `REWRITE_RULE` statements at
  WRGCVDR.hl:2496/2500 are refoldings of `LOCAL_FAN_IMP_BIJ_FF_NODES`/
  `FAN_IMP_BIJ_V_NODE_OF_HYP` and are subsumed by their `∃`-renderings.
-/

module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.PackingAuto5
public import Mathlib

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Local instances and plain-function orbit (`orbit_map`) -/

/-- Compatibility alias for the canonical `DecidableEq (V3 × V3)` instance
(`instDecidableEqProd` under `open Classical`), lowered to priority 0 so
typeclass synthesis always resolves to `instDecidableEqProd` without clashing. -/
noncomputable instance (priority := 0) dartDecEq3 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

/-- HOL `orbit_map f x` (hypermap.hl:49) on a plain function; the
`Equiv.Perm` version is `Kepler.Text.orbitMap`. NEEDS: merge with the
hypermap layer's plain-function `orbit_map` when ported. -/
def orbitF_p3 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

/-- HOL `azim_cycle` (sphere.hl:414; minimal azimuth, distance tiebreak,
`W SUBSET {p}` degenerate case). NEEDS: upstream home in the sphere/fan_defs
layer; `_p3` copy. Note the argument order of the repo `projection`:
HOL `projection (w-v) (u-v)` ↔ `projection (u - v) (w - v)`. -/
noncomputable def azimCycle_p3 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

/-! ## Definitions (WRGCVDR.hl:78–172, 341, 2773–2914) -/

/-- HOL `has_orders` (WRGCVDR.hl:78; also localization.hl:20 — `_p3`). -/
def hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

/-- HOL `cyclic_on` (WRGCVDR.hl:82; also localization.hl:27 — `_p3`). -/
def cyclicOn_p3 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

/-- HOL `dih2k` (WRGCVDR.hl:86; also localization.hl:30 — `_p3`), with the
`Hypermap` structure carrying `dart`/maps (finiteness built in). -/
def dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p3 (H.faceMap : α → α) k ∧
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧
    hasOrders_p3 (H.nodeMap : α → α) 2

/-- HOL `EE` (WRGCVDR.hl:95; also localization.hl:38 — `_p3`). -/
def EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

/-- HOL `ord_pairs` (WRGCVDR.hl:97; also localization.hl:40 — `_p3`). -/
def ordPairs_p3 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

/-- HOL `self_pairs` (WRGCVDR.hl:99; also localization.hl:42 — `_p3`). -/
def selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p3 p.1 E = ∅}

/-- HOL `darts_of_hyp` (WRGCVDR.hl:102; also localization.hl:45 — `_p3`). -/
def dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p3 E ∪ selfPairs_p3 E V

/-- HOL `ee_of_hyp` (WRGCVDR.hl:105; also localization.hl:48 — `_p3`). -/
noncomputable def eeOfHyp_p3 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d

/-- HOL `nn_of_hyp` (WRGCVDR.hl:113; also localization.hl:51 — `_p3`). -/
noncomputable def nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d

/-- HOL `ivs_azim_cycle` (WRGCVDR.hl:126; also localization.hl:55, whose
owner is the LocalAuto2 lane — `_p3`). -/
noncomputable def ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p3 W v0 v x = w

/-- HOL `ff_of_hyp` (WRGCVDR.hl:130; also localization.hl:59 — `_p3`). -/
noncomputable def ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d

/-- HOL `HYP` (WRGCVDR.hl:140; also localization.hl:63 — `_p3`): the 4-tuple
`(darts, e, n, f)`; the hypermap coercion is rendered by the `∃`-form in
`localFan_p3`/`HYP_LEMMA` (see encoding notes). -/
noncomputable def HYP_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p3 E V, (eeOfHyp_p3 x V E, (nnOfHyp_p3 x V E, ffOfHyp_p3 x V E)))

/-- HOL `local_fan` (WRGCVDR.hl:144; also localization.hl:66 — `_p3`),
rendered existentially over the `Hypermap` whose components are those of
`HYP_p3 0 V E` (encoding notes). -/
def localFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ H : Hypermap (V3 × V3),
    (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
    (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
    (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ H.darts, FF = H.face x) ∧
    dih2k_p3 H FF.ncard

/-- HOL `azim_in_fan` (WRGCVDR.hl:151; also localization.hl:74 — `_p3`;
compare `Kepler.Text.Fan.azimFan`). -/
noncomputable def azimInFan_p3 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  let dd := azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2
  if 1 < (EE_p3 d.1 E).ncard then azim 0 d.1 d.2 dd else 2 * Real.pi

/-- HOL `wedge_in_fan_gt` (WRGCVDR.hl:156; also localization.hl:79 — `_p3`). -/
noncomputable def wedgeInFanGt_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    Kepler.Geom.wedge 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else if EE_p3 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

/-- HOL `wedge_ge` (WRGCVDR.hl:162; also localization.hl:85 — `_p3`).
Identical body to `Kepler.Text.wedgeGe` (PackingAuto2); kept as a `_p3`
copy per the lane convention. NEEDS: dedup at merge. -/
def wedgeGe_p3 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- HOL `wedge_in_fan_ge` (WRGCVDR.hl:165; also localization.hl:88 — `_p3`). -/
noncomputable def wedgeInFanGe_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    wedgeGe_p3 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else univ

/-- HOL `convex_local_fan` (WRGCVDR.hl:169; also localization.hl:92 — `_p3`). -/
def convexLocalFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p3 V E FF ∧
    ∀ x ∈ FF, azimInFan_p3 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p3 x E

/-- HOL `cyclic_set` (polyhedron.hl:126; needed by IDENTIFY_AZIM_CYCLE and
CYCLIC_SET_IMP_NOT_COLLINEAR). Identical to `Kepler.Text.cyclicSet`
(PolyAuto1). NEEDS: dedup at merge — `_p3` copy. -/
def cyclicSet_p3 (W : Set V3) (v w : V3) : Prop :=
  v ≠ w ∧ W.Finite ∧
    (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
    W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅

/-- HOL `permutes` for a plain function (hypermap.hl): maps D into D,
identity off D, injective on D. Used for `ee/nn/ff_of_hyp` permutes
statements (`PermutesOn` covers the `Equiv.Perm` case). -/
def permutesF_p3 {α : Type*} (g : α → α) (D : Set α) : Prop :=
  (∀ d ∈ D, g d ∈ D) ∧ (∀ d ∉ D, g d = d) ∧ ∀ a ∈ D, ∀ b ∈ D, g a = g b → a = b

-- HOL `choose_nd_point` (WRGCVDR.hl:341, `new_specification` from
-- `IN_V_OF_FAN_EXISTS_DART` via SKOLEM) is defined after that theorem below
-- (Lean name-resolution order).

/-- HOL `power_map_points` (fan_chemin.hl; upstream, not ported): the
`n`-fold iterate of `f x V E v` started at `w`. `_p3` copy. -/
def powerMapPoints_p3 (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3)
    (V : Set V3) (E : Set (Set V3)) (v w : V3) (n : ℕ) : V3 :=
  (f x V E v)^[n] w

/-- HOL `v_prime` (WRGCVDR.hl:2773; also localization.hl — `_p3`). -/
def vPrime_p3 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 := {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

/-- HOL `e_prime` (WRGCVDR.hl:2776; also localization.hl — `_p3`). -/
def ePrime_p3 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

/-- HOL `generic` (WRGCVDR.hl:2902, Definition 7.8 RTPRRJS; also
localization.hl — `_p3`). -/
def generic_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

/-- HOL `circular` (WRGCVDR.hl:2907; also localization.hl — `_p3`). -/
def circular_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

/-- HOL `lunar` (WRGCVDR.hl:2912; also localization.hl — `_p3`). -/
def lunar_p3 (d : V3 × V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p3 V E ∧ {d.1, d.2} ⊆ V ∧ d.1 ≠ d.2 ∧ Collinear3 0 d.1 d.2

/-! ## Hypermap plumbing and iterate basics (WRGCVDR.hl:49–233, 261–271,
347–351, 778–784, 227–232) -/

/-- WRGCVDR.hl:174 `FST_SND_FORM_OF_4_TUPLE`: the 4-tuple is determined by
its iterated projections. -/
theorem FST_SND_FORM_OF_4_TUPLE {α β γ δ : Type*} {X : α × β × γ × δ}
    {D : α} {e : β} {n : γ} {f : δ} :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have heta : X = (X.1, X.2.1, X.2.2.1, X.2.2.2) := rfl
    rw [heta, h1, h2, h3, h4]
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- WRGCVDR.hl:49 `SPEC_HY_ELEMS`: the component reading of the
hypermap-carrier tuple (structure encoding absorbs `tuple_hypermap`). -/
theorem SPEC_HY_ELEMS {α : Type*} [DecidableEq α]
    (X : Finset α × Equiv.Perm α × Equiv.Perm α × Equiv.Perm α)
    (D : Finset α) (e n f : Equiv.Perm α) :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) :=
  FST_SND_FORM_OF_4_TUPLE

/-- WRGCVDR.hl:66 `hypermap`: the carrier of a hypermap permutes its darts
and `e∘n∘f = I` (structure fields; HOL derives it from `hypermap_lemma`). -/
theorem HYPERMAP {α : Type*} [DecidableEq α] (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  H.hypermap_lemma

/-- WRGCVDR.hl:238 (anonymous prove): edges land in `V` under `⋃₀ E ⊆ V`. -/
theorem PAIRS_IN_UNIONS {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (he : {a, b} ∈ E) (hsub : ⋃₀ E ⊆ V) : a ∈ V ∧ b ∈ V :=
  ⟨hsub (show a ∈ ⋃₀ E from ⟨{a, b}, he, Set.mem_insert a {b}⟩),
    hsub (show b ∈ ⋃₀ E from
      ⟨{a, b}, he, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩)⟩

/-- WRGCVDR.hl:245 `IN_DARTS_HYP_IMP_FST_SND_IN_V`. -/
theorem IN_DARTS_HYP_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y.1 ∈ V ∧ y.2 ∈ V := by
  rcases (Set.mem_union _ _ _).mp hy with h | h
  · exact PAIRS_IN_UNIONS h hsub
  · exact ⟨h.2.1, by rw [← h.1]; exact h.2.1⟩

/-- WRGCVDR.hl:187 `V_IN_DARTS_IMP_SWICH_SO_DO`. -/
theorem V_IN_DARTS_IMP_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} (h : v ∈ dartsOfHyp_p3 E V) : (v.2, v.1) ∈ dartsOfHyp_p3 E V := by
  rcases (Set.mem_union _ _ _).mp h with h | h
  · refine Set.mem_union_left _ ?_
    have h' : {v.1, v.2} ∈ E := h
    rw [Set.pair_comm] at h'
    exact h'
  · have h' : v.1 = v.2 ∧ v.1 ∈ V ∧ EE_p3 v.1 E = ∅ := h
    refine Set.mem_union_right _ ?_
    show v.2 = v.1 ∧ v.2 ∈ V ∧ EE_p3 v.2 E = ∅
    exact ⟨h'.1.symm, by rw [← h'.1]; exact h'.2.1, by rw [← h'.1]; exact h'.2.2⟩

/-- WRGCVDR.hl:198 `V_IN_DARTS_IFF_SWICH_SO_DO` (HOL takes the implication
as the iff). -/
theorem V_IN_DARTS_IFF_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} : v ∈ dartsOfHyp_p3 E V ↔ (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  ⟨V_IN_DARTS_IMP_SWICH_SO_DO, V_IN_DARTS_IMP_SWICH_SO_DO⟩

/-- WRGCVDR.hl:261 `POWER_SND`; HOL `POWER`/`ITER` both collapse to
`Nat.iterate`. -/
theorem POWER_SND {α : Type*} (f : α → α) (n : ℕ) : f^[n + 1] = f ∘ f^[n] :=
  Function.iterate_succ' f n

/-- WRGCVDR.hl:268 `POWER_TO_ITER`: definitional in the Lean encoding. -/
theorem POWER_TO_ITER {α : Type*} (f : α → α) (n : ℕ) :
    (f^[n] : α → α) = fun x => f^[n] x := rfl

/-- WRGCVDR.hl:347 `ITER_N_I`. -/
theorem ITER_N_I {α : Type*} (n : ℕ) : (id : α → α)^[n] = id := Function.iterate_id n

/-- WRGCVDR.hl:633 `ITER1`. -/
theorem ITER1 {α : Type*} (f : α → α) : f^[1] = f := Function.iterate_one f

/-- WRGCVDR.hl:227 `X_IN_ITS_ORBIT`. -/
theorem X_IN_ITS_ORBIT {α : Type*} (f : α → α) (x : α) : x ∈ orbitF_p3 f x :=
  ⟨0, rfl⟩

/-- WRGCVDR.hl:231 `X_IN_HYP_ORBITS`. -/
theorem X_IN_HYP_ORBITS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    x ∈ H.edge x ∧ x ∈ H.node x ∧ x ∈ H.face x :=
  ⟨H.mem_edge_self x, H.mem_node_self x, H.mem_face_self x⟩

/-- WRGCVDR.hl:778 `IN_ORBIT_MAP_IMP_F_Y`. -/
theorem IN_ORBIT_MAP_IMP_F_Y {α : Type*} {f : α → α} {x y : α}
    (h : y ∈ orbitF_p3 f x) : f y ∈ orbitF_p3 f x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩

/-! ## Darts-set basics (WRGCVDR.hl:275–342, 1294–1297, 1347–1588,
1802–1804, 2857–2863) -/

/-- WRGCVDR.hl:290 `IN_ORD_PAIRS_IMP_IMP_IN_TOO`. -/
theorem IN_ORD_PAIRS_IMP_IMP_IN_TOO {α : Type*} {E : Set (Set α)} {V : Set α}
    {y : α × α} {d : α} (hy : y ∈ ordPairs_p3 E)
    (hd : (y.1, d) ∈ dartsOfHyp_p3 E V) : (y.1, d) ∈ ordPairs_p3 E := by
  rcases (Set.mem_union _ _ _).mp hd with h | h
  · exact h
  · exfalso
    have hself : y.1 = d ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅ := h
    have hyE : y.2 ∈ EE_p3 y.1 E := hy
    exact absurd hyE (by rw [hself.2.2]; exact fun hc => hc)

/-- WRGCVDR.hl:313 `IN_ORD_PAIRS_IMP_SND_IN_EE_FST`. -/
theorem IN_ORD_PAIRS_IMP_SND_IN_EE_FST {α : Type*} {E : Set (Set α)}
    {y : α × α} (hy : y ∈ ordPairs_p3 E) : y.2 ∈ EE_p3 y.1 E := hy

/-- WRGCVDR.hl:1294 `IN_SELF_PAIRS_IMP_EE_EMPTY`. -/
theorem IN_SELF_PAIRS_IMP_EE_EMPTY {α : Type*} {E : Set (Set α)} {V : Set α}
    {x : α × α} (h : x ∈ selfPairs_p3 E V) : EE_p3 x.1 E = ∅ := h.2.2

/-- WRGCVDR.hl:327 `IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL`. -/
theorem IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL {α : Type*} {E : Set (Set α)} {V : Set α}
    (v : α) {y : α × α} (hy : y ∈ selfPairs_p3 E V)
    (hd : (y.1, v) ∈ dartsOfHyp_p3 E V) : y.1 = v := by
  rcases (Set.mem_union _ _ _).mp hd with h | h
  · exfalso
    have hv : v ∈ EE_p3 y.1 E := h
    exact absurd hv (by rw [hy.2.2]; exact fun hc => hc)
  · exact h.1

/-- WRGCVDR.hl:1347 `IN_E_IMP_IMP_IN_DARTS`. -/
theorem IN_E_IMP_IMP_IN_DARTS {α : Type*} {E : Set (Set α)} {V : Set α} {a b : α}
    (h : {a, b} ∈ E) : (a, b) ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ h

/-- WRGCVDR.hl:1358 `PAIR_EQ2`. -/
theorem PAIR_EQ2 {α β : Type*} {a b : α × β} : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · intro h
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        simp only at h
        rw [h.1, h.2]

/-- WRGCVDR.hl:1363 `IN_ORD_E_EQ_IN_E`. -/
theorem IN_ORD_E_EQ_IN_E {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ {x.1, x.2} ∈ E := Iff.rfl

/-- WRGCVDR.hl:1568 `IN_E_IFF_IN_ORD_E`. -/
theorem IN_E_IFF_IN_ORD_E {α : Type*} {E : Set (Set α)} (a b : α) :
    {a, b} ∈ E ↔ (a, b) ∈ ordPairs_p3 E := Iff.rfl

/-- WRGCVDR.hl:1576 `IN_ORD_E_IFF_SWITCH_TOO`. -/
theorem IN_ORD_E_IFF_SWITCH_TOO {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ (x.2, x.1) ∈ ordPairs_p3 E := by
  rw [IN_ORD_E_EQ_IN_E, IN_ORD_E_EQ_IN_E]
  exact ⟨fun h => Set.pair_comm x.1 x.2 ▸ h, fun h => Set.pair_comm x.2 x.1 ▸ h⟩

/-- WRGCVDR.hl:275 `UNI_E_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem UNI_E_IMP_EE_EQ_SET_OF_EDGE {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p3 v E = setOfEdge v V E := by
  ext w
  constructor
  · intro hw
    have hwV : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩
    exact ⟨hw, h hwV⟩
  · rintro ⟨hw, -⟩
    exact hw

/-- WRGCVDR.hl:1264 `EE_SUBSET_UNIONS_E`. -/
theorem EE_SUBSET_UNIONS_E {α : Type*} (v : α) (E : Set (Set α)) :
    EE_p3 v E ⊆ ⋃₀ E := fun w hw => Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩

/-- WRGCVDR.hl:2861 `SUBSET_IMP_SO_DO_EE`. -/
theorem SUBSET_IMP_SO_DO_EE {α : Type*} {W1 W2 : Set (Set α)} (h : W1 ⊆ W2) (v : α) :
    EE_p3 v W1 ⊆ EE_p3 v W2 := fun _ hw => h hw

/-- WRGCVDR.hl:203 `IN_V_OF_FAN_EXISTS_DART`. -/
theorem IN_V_OF_FAN_EXISTS_DART {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {u : V3} (hu : u ∈ V) : ∃ v ∈ V, (u, v) ∈ dartsOfHyp_p3 E V := by
  by_cases hex : ∃ w, {u, w} ∈ E
  · obtain ⟨w, hw⟩ := hex
    have hwV : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩
    exact ⟨w, hsub hwV, Set.mem_union_left _ hw⟩
  · have hE : EE_p3 u E = ∅ := by
      rw [EE_p3]
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩
    exact ⟨u, hu, Set.mem_union_right _ ⟨rfl, hu, hE⟩⟩

-- HOL `choose_nd_point` (WRGCVDR.hl:341): Skolemization of the previous.

/-- HOL `choose_nd_point` (WRGCVDR.hl:341, `new_specification` from
`IN_V_OF_FAN_EXISTS_DART` via SKOLEM). -/
noncomputable def chooseNdPoint_p3 (u : V3) (E : Set (Set V3)) (V : Set V3) : V3 :=
  if h : ⋃₀ E ⊆ V ∧ u ∈ V then Classical.choose (IN_V_OF_FAN_EXISTS_DART h.1 h.2) else u

/-- WRGCVDR.hl:341 `choose_nd_point` (the specification). -/
theorem choose_nd_point (u : V3) (E : Set (Set V3)) (V : Set V3) (h1 : ⋃₀ E ⊆ V)
    (h2 : u ∈ V) :
    chooseNdPoint_p3 u E V ∈ V ∧ (u, chooseNdPoint_p3 u E V) ∈ dartsOfHyp_p3 E V := by
  have hexp : chooseNdPoint_p3 u E V = Classical.choose (IN_V_OF_FAN_EXISTS_DART h1 h2) :=
    dif_pos ⟨h1, h2⟩
  rw [hexp]
  exact Classical.choose_spec (IN_V_OF_FAN_EXISTS_DART h1 h2)

/-! ## Order/cardinality lemmas (WRGCVDR.hl:357–586, 744–791,
2503–2504, 2868–2888) -/

/-- WRGCVDR.hl:357 `HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW`. -/
theorem HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p3 f x = {y | ∃ n < k, f^[n] x = y} := by
  have hid := hf.2
  have key : ∀ n : ℕ, f^[n] x = f^[n % k] x := by
    intro n
    have hnm : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    conv => lhs; rw [hnm]
    rw [Function.iterate_add, Function.iterate_mul, hid]
    simp
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (key n).symm⟩
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩

/-- WRGCVDR.hl:469 `FINITENESS_OF_K_FIRST_ELMS` (stated early for reuse;
HOL places it at line 469). -/
theorem FINITENESS_OF_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    (f '' {n : ℕ | n < k}).Finite :=
  (Set.finite_Iio k).image f

/-- WRGCVDR.hl:381 `FINITE_OF_N_FIRST_ELMS`. -/
theorem FINITE_OF_N_FIRST_ELMS {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    {y : α | ∃ n < k, f^[n] x = y}.Finite := by
  have hsub : {y : α | ∃ n < k, f^[n] x = y} ⊆ (fun n => f^[n] x) '' {n : ℕ | n < k} :=
    fun y hy => hy
  exact ((FINITENESS_OF_K_FIRST_ELMS (fun n => f^[n] x) k).subset hsub)

/-- WRGCVDR.hl:396 `CARD_INSERT_GE_AND_LE`. -/
theorem CARD_INSERT_GE_AND_LE {α : Type*} (s : Finset α) (x : α) :
    s.card ≤ (insert x s).card ∧ (insert x s).card ≤ s.card + 1 :=
  ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le x s⟩

/-- WRGCVDR.hl:408 `HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K`. -/
theorem HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) : (orbitF_p3 f x).ncard ≤ k := by
  have hEq : {y : α | ∃ n < k, f^[n] x = y} = (fun n => f^[n] x) '' (Finset.range k : Set ℕ) := by
    ext y
    simp [Finset.mem_range]
  rw [HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hf hk x, hEq]
  calc Set.ncard ((fun n => f^[n] x) '' (Finset.range k : Set ℕ))
      ≤ Set.ncard (Finset.range k : Set ℕ) := Set.ncard_image_le
    _ = k := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- WRGCVDR.hl:479 `CARD_K_FIRST_ELMS_LE_K`. -/
theorem CARD_K_FIRST_ELMS_LE_K {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by
    ext y
    simp [Finset.mem_range]
  rw [hEq]
  calc Set.ncard (f '' (Finset.range k : Set ℕ))
      ≤ Set.ncard (Finset.range k : Set ℕ) := Set.ncard_image_le
    _ = k := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- WRGCVDR.hl:434 `CARD_LE_K_OF_SET_K_FIRST_ELMS` (HOL derives it from
`CARD_FINITE_SERIES_LE`; identical content to `CARD_K_FIRST_ELMS_LE_K`). -/
theorem CARD_LE_K_OF_SET_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k :=
  CARD_K_FIRST_ELMS_LE_K f k

/-- WRGCVDR.hl:528 `CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT`. -/
theorem CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT {α : Type*} [DecidableEq α] (f : ℕ → α)
    (k : ℕ) (h : Set.ncard (f '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f i ≠ f j := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by
    ext y; simp
  rw [hEq] at h
  have h2 : (Finset.image f (Finset.range k)).card = (Finset.range k).card := by
    rw [← Set.ncard_coe_finset (Finset.image f (Finset.range k)), Finset.coe_image, h,
      Finset.card_range]
  have hinj : Set.InjOn f ((Finset.range k : Finset ℕ) : Set ℕ) :=
    Finset.card_image_iff.mp h2
  intro i j hi hj hij hfe
  exact hij (hinj (by simpa using hi) (by simpa using hj) hfe)

/-- WRGCVDR.hl:575 `CARD_ITER_K_EK_IMP_DIST`. -/
theorem CARD_ITER_K_EK_IMP_DIST {α : Type*} [DecidableEq α] (f : α → α) (x : α) (k : ℕ)
    (h : Set.ncard ((fun n => f^[n] x) '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f^[i] x ≠ f^[j] x :=
  CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT (fun n => f^[n] x) k h

/-- WRGCVDR.hl:546 `CARD_UNION_NOT_DISTJ_LT`. -/
theorem CARD_UNION_NOT_DISTJ_LT {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (h : s ∩ t ≠ ∅) : (s ∪ t).ncard < s.ncard + t.ncard :=
  Set.ncard_union_lt hs ht fun hd => h (by rwa [Set.disjoint_iff_inter_eq_empty] at hd)

/-- WRGCVDR.hl:683 `HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT`. -/
theorem HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) {x y : α} (h : x ∈ orbitF_p3 f y) :
    orbitF_p3 f x = orbitF_p3 f y := by
  obtain ⟨n, rfl⟩ := h
  have key : ∀ m : ℕ, f^[m] y = f^[m % k] y := by
    intro m
    have hnm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    conv => lhs; rw [hnm]
    rw [Function.iterate_add, Function.iterate_mul, hf.2]
    simp
  have main : ∀ q < k, orbitF_p3 f (f^[q] y) = orbitF_p3 f y := by
    intro q hq
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + q, Function.iterate_add_apply f m q y⟩
    · rintro ⟨m, rfl⟩
      have hEq2 : k - q + q = k := by omega
      have hy : f^[k - q] (f^[q] y) = y := by
        rw [← Function.iterate_add_apply, hEq2, hf.2]
        simp
      exact ⟨m + (k - q), by rw [Function.iterate_add_apply, hy]⟩
  have hnx : orbitF_p3 f (f^[n] y) = orbitF_p3 f (f^[n % k] y) := by congr 1; exact key n
  rw [hnx, main (n % k) (Nat.mod_lt n (Nat.pos_of_ne_zero hk))]

/-- WRGCVDR.hl:744 `TOW_BIJS_IMP_BIJ_BETWEEN_FIRST` (the HOL choice
`@a. a IN S2 /\ f x = g a` rendered by a `dite` on the existence, since
Lean's `Classical.epsilon` needs `Nonempty`). -/
theorem TOW_BIJS_IMP_BIJ_BETWEEN_FIRST {α β γ : Type*} {f : β → α} {g : γ → α}
    {S1 : Set β} {S2 : Set γ} {V : Set α}
    {aa : γ} (hf : Set.BijOn f S1 V) (hg : Set.BijOn g S2 V) (ff : β → γ)
    (hff : ∀ x, ff x = if h : ∃ a : γ, a ∈ S2 ∧ f x = g a then h.choose else aa) :
    Set.BijOn ff S1 S2 := by
  have hkey : ∀ x ∈ S1, ff x ∈ S2 ∧ f x = g (ff x) := by
    intro x hx
    obtain ⟨a, ha2, hga⟩ := hg.surjOn (hf.mapsTo hx)
    have hex : ∃ a : γ, a ∈ S2 ∧ f x = g a := ⟨a, ha2, hga.symm⟩
    rw [hff x, dif_pos hex]
    exact hex.choose_spec
  have hmaps : Set.MapsTo ff S1 S2 := fun x hx => (hkey x hx).1
  have hinj : Set.InjOn ff S1 := by
    intro a ha c hc hfe
    have h1 : f a = g (ff a) := (hkey a ha).2
    have h2 : f c = g (ff c) := (hkey c hc).2
    rw [hfe] at h1
    exact hf.injOn ha hc (by rw [h1, h2])
  have hsurj : Set.SurjOn ff S1 S2 := by
    intro y hy
    obtain ⟨x, hx1, hx2⟩ := hf.surjOn (hg.mapsTo hy)
    have hfe := hkey x hx1
    exact ⟨x, hx1, hg.injOn hfe.1 hy (hfe.2.symm.trans hx2)⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- WRGCVDR.hl:762 `INDENT_IN_S1_IMP_BIJ`. -/
theorem INDENT_IN_S1_IMP_BIJ {α β : Type*} {f g : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.BijOn f S1 S2) (h2 : ∀ x ∈ S1, f x = g x) : Set.BijOn g S1 S2 := by
  have hmaps : Set.MapsTo g S1 S2 := fun y hy => h2 y hy ▸ h.mapsTo hy
  have hinj : Set.InjOn g S1 := by
    intro a ha c hc hfe
    exact h.injOn ha hc (by rw [h2 a ha, h2 c hc]; exact hfe)
  have hsurj : Set.SurjOn g S1 S2 := by
    intro z hz
    obtain ⟨a, ha, hfa⟩ := h.surjOn hz
    exact ⟨a, ha, (h2 a ha).symm.trans hfa⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- WRGCVDR.hl:790 `SURJ_IMP_S2_EQ_IMAGE_S1` (HOL `SURJ` bundles
maps-to with surjectivity; rendered as the conjunction). -/
theorem SURJ_IMP_S2_EQ_IMAGE_S1 {α β : Type*} {f : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.MapsTo f S1 S2 ∧ Set.SurjOn f S1 S2) : f '' S1 = S2 := by
  refine Set.Subset.antisymm ?_ h.2
  rintro y ⟨x, hx, rfl⟩
  exact h.1 hx

/-- WRGCVDR.hl:2503 `ITER_FIXPOINT2`. -/
theorem ITER_FIXPOINT2 {α : Type*} {f : α → α} {x : α} (h : f x = x) (n : ℕ) :
    f^[n] x = x := Function.iterate_fixed h n

private theorem existsMinAux {α : Type*} [DecidableEq α] (ll : α → α → Prop) :
    ∀ n : ℕ, ∀ s : Finset α, s.card ≤ n → s.Nonempty →
      (∀ x y : α, ll x y ∨ ll y x) → (∀ x y z : α, ll x y → ll y z → ll x z) →
      ∃ v ∈ s, ∀ w ∈ s, ll v w := by
  intro n
  induction n with
  | zero =>
    intro s hcard hne _ _
    obtain ⟨x, hx⟩ := hne
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact absurd hx (by rw [hs0]; exact Finset.notMem_empty x)
  | succ k ih =>
    intro s hcard hne hconn htrans
    obtain ⟨x, hx⟩ := hne
    by_cases hall : ∀ w ∈ s, ll x w
    · exact ⟨x, hx, hall⟩
    · push_neg at hall
      obtain ⟨w, hw, hnx⟩ := hall
      have hwx : w ≠ x := by
        intro he
        apply hnx
        rw [he]
        exact (hconn x x).elim id id
      have hcard2 : (s.erase x).card ≤ k := by
        have h1 : (s.erase x).card < s.card := Finset.card_erase_lt_of_mem hx
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le h1 hcard)
      obtain ⟨v, hv, hvall⟩ :=
        ih (s.erase x) hcard2 ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩ hconn htrans
      by_cases hxv : ll x v
      · refine ⟨x, hx, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact (hconn x x).elim id id
        · exact htrans x v y hxv (hvall y (Finset.mem_erase.mpr ⟨hyx, hy⟩))
      · refine ⟨v, Finset.mem_of_mem_erase hv, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact (hconn x v).resolve_left hxv
        · exact hvall y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

/-- WRGCVDR.hl:956 `EXISTS_SMALLEST_ELMS`: a nonempty finite set has an
`ll`-least element for any connex transitive relation. -/
theorem EXISTS_SMALLEST_ELMS {α : Type*} [DecidableEq α] (ll : α → α → Prop)
    (W : Set α) (hfin : W.Finite) (hne : W ≠ ∅)
    (hconn : ∀ x y : α, ll x y ∨ ll y x)
    (htrans : ∀ x y z : α, ll x y → ll y z → ll x z) :
    ∃ v ∈ W, ∀ w ∈ W, ll v w := by
  have hne2 : hfin.toFinset.Nonempty := by
    by_contra hc
    exact hne (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hc ⟨x, by simpa using hx⟩)
  obtain ⟨v, hv, hvall⟩ :=
    existsMinAux ll hfin.toFinset.card hfin.toFinset (Nat.le_refl _) (by simpa using hne2)
      hconn htrans
  refine ⟨v, by simpa using hv, ?_⟩
  intro w hw
  exact hvall w (by simpa using hw)

/-! ## azim_cycle kit, ivs_azim_cycle, permutes of ee (WRGCVDR.hl:796–950,
1009–1281, 1594–1603) -/

/-- WRGCVDR.hl:1009 `EXIS_SMALLEST_WITH_AZIM_ORD` (minimal-azimuth element
with distance tiebreak; HOL proves it from `EXISTS_SMALLEST_ELMS` with
azim/projection connexity — genuine geometry, deferred). -/
theorem EXIS_SMALLEST_WITH_AZIM_ORD {W : Set V3} {v w p : V3}
    (h1 : ¬(W ⊆ {p})) (hfin : W.Finite) :
    ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ := by
  -- Proof adapted from the proved LocalAuto7.AZIM_CYCLE_BASIC_PROPERTIES:
  -- lexicographic minimizer of (azim, ‖projection‖) on W \ {p}.
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc
    apply h1
    intro x hx
    by_contra hxp
    exact hc ⟨x, hx, hxp⟩
  have hf : {u : V3 | u ∈ W ∧ u ≠ p}.Finite := hfin.subset fun x hx => hx.1
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image
    {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖)) hf hne
  refine ⟨q, hqin.2, hqin.1, fun r hr hpr => ?_⟩
  have h := hqmin r ⟨hr, hpr⟩
  rw [Prod.Lex.toLex_le_toLex] at h
  exact h

/-- WRGCVDR.hl:1086 `AZIM_CYCLE_PROPERTIES`. -/
theorem AZIM_CYCLE_PROPERTIES {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p})) (hfin : W.Finite)
    (v w : V3) :
    azimCycle_p3 W v w p ≠ p ∧ azimCycle_p3 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p3 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p3 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := EXIS_SMALLEST_WITH_AZIM_ORD hsub hfin
  have hex : ∃ z : V3, z ≠ p ∧ z ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p z < azim v w p q ∨
        azim v w p z = azim v w p q ∧
          ‖projection (z - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ :=
    ⟨u, hu1, hu2, hu3⟩
  rw [azimCycle_p3, if_neg hsub]
  exact Classical.epsilon_spec hex

/-- WRGCVDR.hl:1102 `W_SUBSET_SINGLETON_IMP_IDE`. -/
theorem W_SUBSET_SINGLETON_IMP_IDE {W : Set V3} {p : V3} (h : W ⊆ {p}) (v w : V3) :
    azimCycle_p3 W v w p = p := by
  simp only [azimCycle_p3, if_pos h]

/-- WRGCVDR.hl:832 `IDENTIFY_AZIM_CYCLE` (characterization of the chosen
cyclic successor; heavy geometry). -/
theorem IDENTIFY_AZIM_CYCLE {W : Set V3} {v w p u : V3}
    (h1 : ¬(W ⊆ {p})) (h2 : ¬Collinear3 v w p) (h3 : cyclicSet_p3 W v w)
    (h4 : u ≠ p ∧ u ∈ W)
    (h5 : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p3 W v w p = u := by
  obtain ⟨hvw, hWfin, hline, hinter⟩ := h3
  obtain ⟨hu, huW⟩ := h4
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES h1 hWfin v w
  -- both u and the ε-choice realize the minimum: the lex order is antisymmetric
  have hkey : azim v w p u = azim v w p (azimCycle_p3 W v w p) ∧
      ‖projection (u - v) (w - v)‖ ≤ ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ∧
      ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤ ‖projection (u - v) (w - v)‖ := by
    rcases h5 (azimCycle_p3 W v w p) huu2 huu1 with h1' | ⟨h1', h1''⟩
    · rcases huu3 u huW hu with h2' | ⟨h2', -⟩
      · linarith
      · exact absurd h2'.symm h1'.ne
    · rcases huu3 u huW hu with h2' | ⟨h2', h2''⟩
      · exact absurd h1'.symm h2'.ne
      · exact ⟨h1', h1'', h2''⟩
  -- cyclic_set's exclusion conditions, read off for u and the ε-choice
  have hmemAFF : ∀ z : V3, z ∈ W → z ∉ affineSpan ℝ ({v, w} : Set V3) := by
    intro z hz hz2
    exact (Set.eq_empty_iff_forall_notMem.mp hinter) z (Set.mem_inter hz hz2)
  have huv : u ≠ v := by
    intro he
    refine hmemAFF u huW ?_
    rw [he]
    exact mem_affineSpan ℝ (by simp)
  have huw : u ≠ w := by
    intro he
    refine hmemAFF u huW ?_
    rw [he]
    exact mem_affineSpan ℝ (by simp)
  have huucoll : ¬ Collinear ℝ ({v, w, u} : Set V3) := by
    intro hcol
    exact hmemAFF u huW
      (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  have huucoll2 : ¬ Collinear ℝ ({v, w, azimCycle_p3 W v w p} : Set V3) := by
    intro hcol
    exact hmemAFF _ huu2
      (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  -- equal azimuths put the ε-choice on the affGt ray through u
  have haffgt : azimCycle_p3 W v w p ∈ affGt ({v, w} : Set V3) ({u} : Set V3) :=
    (azim_eq_azim_iff h2 huucoll huucoll2).mp hkey.1
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp haffgt
  -- projection algebra along the ray
  have proj_add : ∀ (d x y : V3), projection (x + y) d = projection x d + projection y d := by
    intro d x y
    rw [projection, projection, projection, WithLp.ofLp_add 2, add_dotProduct, add_div, add_smul]
    module
  have proj_smul : ∀ (t : ℝ) (x d : V3), projection (t • x) d = t • projection x d := by
    intro t x d
    rw [projection, projection, WithLp.ofLp_smul 2, smul_dotProduct, smul_eq_mul]
    module
  have proj_self : ∀ (d : V3),
      ((d : V3) : Fin 3 → ℝ) ⬝ᵥ ((d : V3) : Fin 3 → ℝ) ≠ 0 → projection d d = 0 := by
    intro d hd
    rw [projection, div_self hd, one_smul, sub_self]
  have hse2 : ((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hz
    exact hvw (sub_eq_zero.mp
      (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))).symm
  have hproj0 : projection (w - v) (w - v) = 0 := proj_self (w - v) hse2
  have hprojray : projection (azimCycle_p3 W v w p - v) (w - v)
      = c • projection (u - v) (w - v) := by
    rw [hray, proj_add, proj_smul, proj_smul, hproj0, smul_zero, add_zero]
  have hnormeq : ‖projection (azimCycle_p3 W v w p - v) (w - v)‖
      = c * ‖projection (u - v) (w - v)‖ := by
    rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hAc : c * ‖projection (u - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    have h1' := hkey.2.1
    have h2' := hkey.2.2
    rw [hnormeq] at h1' h2'
    exact le_antisymm h2' h1'
  have hprod : ‖projection (u - v) (w - v)‖ * (c - 1) = 0 := by
    have hA := hAc
    linarith
  rcases mul_eq_zero.mp hprod with hA0 | hc1
  · -- ‖proj (u - v)‖ = 0 would put u on the line aff {v, w}
    exfalso
    apply hmemAFF u huW
    have hp0 : projection (u - v) (w - v) = 0 := norm_eq_zero.mp hA0
    rw [projection] at hp0
    set t : ℝ := ((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
      (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ)) with htdef
    have huv2 : u - v = t • (w - v) := sub_eq_zero.mp hp0
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [← huv2]
    abel
  · -- c = 1: the ε-choice and u differ by a multiple of v - w — excluded
    rw [sub_eq_zero.mp hc1, one_smul] at hray
    have huu_eq : u = azimCycle_p3 W v w p := by
      have hkey2 : u - azimCycle_p3 W v w p = h • (v - w) := by
        have hsplit : u - azimCycle_p3 W v w p
            = (u - v) - (azimCycle_p3 W v w p - v) := by abel
        rw [hsplit, hray]
        module
      exact hline u huW _ huu2 h hkey2
    exact huu_eq.symm

/-- WRGCVDR.hl:796 `CYCLIC_SET_IMP_NOT_COLLINEAR`. -/
theorem CYCLIC_SET_IMP_NOT_COLLINEAR {W : Set V3} {x y : V3} (h : cyclicSet_p3 W x y) :
    ∀ v ∈ W, ¬Collinear3 v x y := by
  obtain ⟨hxy, -, -, hdisj⟩ := h
  intro v hv hcol
  have hv2 : v ∈ affineSpan ℝ ({x, y} : Set V3) :=
    Collinear.mem_affineSpan_of_mem_of_ne hcol
      (by simp) (by simp) (by simp) hxy
  exact absurd (Set.mem_inter hv hv2) (by rw [hdisj]; exact Set.notMem_empty v)

/-- WRGCVDR.hl:1111 `AZIM_CYCLE_EQ_SIGMA_FAN`. -/
theorem AZIM_CYCLE_EQ_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p3 (EE_p3 v E) x v u = sigmaFan x V E v u := by
  -- Both are azimuth-minimal elements of setOfEdge v V E; uniqueness of the
  -- minimizer is `unique_azim_point_fan` (Fan.hl:711, importable, proved).
  -- (`FAN_IMP_EE_EQ_SET_OF_EDGE`/`FAN_IMP_FINITE_EE` are stated below in this
  -- file, so their proofs are inlined here.)
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hfinEE : (EE_p3 v E).Finite :=
    hfan.2.2.1.1.subset (Set.Subset.trans (EE_SUBSET_UNIONS_E v E) hfan.1)
  by_cases hne : setOfEdge v V E = {u}
  · have hsub : EE_p3 v E ⊆ {u} := by rw [hEE]; exact hne.subset
    rw [W_SUBSET_SINGLETON_IMP_IDE hsub x v, sigmaFan, if_pos hne]
  · have hneE : ¬(EE_p3 v E ⊆ {u}) := by
      intro hc
      refine hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => ?_⟩)
      exact hc (by rw [← hEE] at hw; exact hw)
    obtain ⟨hz1, hz2, hz3⟩ :=
      AZIM_CYCLE_PROPERTIES (W := EE_p3 v E) (p := u) hneE hfinEE x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hEu : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
    have hEz : {v, azimCycle_p3 (EE_p3 v E) x v u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v _ hfan).mpr (by rw [← hEE]; exact hz2)
    have hEs : {v, sigmaFan x V E v u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1
    have hminz : azim x v u (azimCycle_p3 (EE_p3 v E) x v u)
        ≤ azim x v u (sigmaFan x V E v u) := by
      rcases hz3 (sigmaFan x V E v u) (by rw [hEE]; exact hs1) hs2 with h | h
      · exact le_of_lt h
      · exact le_of_eq h.1
    have hmins : azim x v u (sigmaFan x V E v u)
        ≤ azim x v u (azimCycle_p3 (EE_p3 v E) x v u) :=
      hs3 _ (by rw [← hEE]; exact hz2) hz1
    exact unique_azim_point_fan hfan hEu hEz hEs (le_antisymm hminz hmins)

/-- WRGCVDR.hl:1151 `IVS_AZIM_AS_SIGMA_FAN`. -/
theorem IVS_AZIM_AS_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u =
      Classical.epsilon (fun xx : V3 => xx ∈ setOfEdge v V E ∧ sigmaFan x V E v xx = u) := by
  -- The predicates agree pointwise: on `setOfEdge v V E` the proved
  -- `AZIM_CYCLE_EQ_SIGMA_FAN` identifies `azimCycle_p3` with `sigmaFan`
  -- (`UNI_E_IMP_EE_EQ_SET_OF_EDGE` is used since `FAN_IMP_EE_EQ_SET_OF_EDGE`
  -- is only stated later in this file).
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have key : ∀ z : V3, z ∈ setOfEdge v V E →
      azimCycle_p3 (setOfEdge v V E) x v z = sigmaFan x V E v z := by
    intro z hz
    rw [← hEE]
    exact AZIM_CYCLE_EQ_SIGMA_FAN hfan hz
  have hne : setOfEdge v V E ≠ ∅ := by
    intro hc
    rw [hc] at hu
    exact absurd hu (by simp)
  rw [ivsAzimCycle_p3, if_neg hne]
  refine congrArg Classical.epsilon (funext fun z => propext ?_)
  by_cases hz : z ∈ setOfEdge v V E
  · rw [key z hz]
  · simp only [hz, false_and]

/-- WRGCVDR.hl:1177 `IVS_AZIM_PROPERTIES`. -/
theorem IVS_AZIM_PROPERTIES {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (ivsAzimCycle_p3 (setOfEdge v V E) x v u) = u := by
  rw [IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hEu : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
  have hgu : inverse1SigmaFan x V E v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (inverse1SigmaFan x V E v u) = u :=
    ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hEu),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hEu⟩
  exact Classical.epsilon_spec
    (p := fun z : V3 => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u, hgu⟩

/-- WRGCVDR.hl:1208 `IVS_AZIM_EQ_INVERSE_SIGMA_FAN`. -/
theorem IVS_AZIM_EQ_INVERSE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hw : {v, u} ∈ E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v u = inverse1SigmaFan x V E v u := by
  have hu : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hw
  rw [UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v, IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hgu : inverse1SigmaFan x V E v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (inverse1SigmaFan x V E v u) = u :=
    ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hw),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hw⟩
  have huniq : ∀ z : V3, z ∈ setOfEdge v V E → sigmaFan x V E v z = u →
      z = inverse1SigmaFan x V E v u := fun z hz hsig =>
    mono_sigma_fan hfan hz hgu.1 (hsig.trans hgu.2.symm)
  obtain ⟨heps1, heps2⟩ := Classical.epsilon_spec
    (p := fun z : V3 => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u, hgu⟩
  exact huniq _ heps1 heps2

/-- WRGCVDR.hl:1236 `EE_OF_HYP_PERMUTES_DARTS`. -/
theorem EE_OF_HYP_PERMUTES_DARTS (x : V3) (V : Set V3) (E : Set (Set V3)) :
    permutesF_p3 (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [show eeOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d from rfl,
      if_pos hd]
    exact V_IN_DARTS_IMP_SWICH_SO_DO hd
  · intro d hd
    rw [show eeOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d from rfl,
      if_neg hd]
  · intro a ha b hb hab
    have ha' : eeOfHyp_p3 x V E a = (a.2, a.1) := by rw [eeOfHyp_p3, if_pos ha]
    have hb' : eeOfHyp_p3 x V E b = (b.2, b.1) := by rw [eeOfHyp_p3, if_pos hb]
    rw [ha', hb'] at hab
    rw [Prod.mk.injEq] at hab
    exact Prod.ext hab.2 hab.1

/-- WRGCVDR.hl:1276 `FAN_IMP_FINITE_EE`. -/
theorem FAN_IMP_FINITE_EE {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    (v : V3) : (EE_p3 v E).Finite :=
  hfan.2.2.1.1.subset (Set.Subset.trans (EE_SUBSET_UNIONS_E v E) hfan.1)

/-- WRGCVDR.hl:1594 `SIG_AND_INVERSE1_SIG`. -/
theorem SIG_AND_INVERSE1_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u w v : V3} (hw : {u, w} ∈ E) (hv : sigmaFan x V E u w = v) :
    inverse1SigmaFan x V E u v = w := by
  have hmem : w ∈ setOfEdge u V E := (properties_of_setOfEdge_fan x V E u w hfan).mp hw
  have hvo : sigmaFan x V E u w ∈ setOfEdge u V E := sigma_fan_in_setOfEdge hfan hmem
  have hve : {u, v} ∈ E := by
    rw [← hv]
    exact (properties_of_setOfEdge_fan x V E u _ hfan).mpr hvo
  have hin := INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan
  have hiv : inverse1SigmaFan x V E u v ∈ setOfEdge u V E :=
    (properties_of_setOfEdge_fan x V E u _ hfan).mp (hin.1 v hve)
  exact mono_sigma_fan (x := x) (V := V) (E := E) (v := u) hfan hiv hmem (by
    rw [hin.2.1 v hve, hv])

/-- WRGCVDR.hl:1600 `INVERSE1_SIG_AND_SIG`. -/
theorem INVERSE1_SIG_AND_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u v w : V3} (hv : {u, v} ∈ E) (hw : inverse1SigmaFan x V E u v = w) :
    sigmaFan x V E u w = v := by
  have h2 := (INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan).2.1
  rw [← hw]
  exact h2 v hv

/-! ## nn/ff machinery and the hypermap of a fan (WRGCVDR.hl:811–826,
1302–1962, 1995–2038) -/

/-- WRGCVDR.hl:811 `SLIDABLE_PROJECTION` (repo `projection` argument order:
HOL `projection e (t % e + x)` ↔ `projection (t • e + x) e`). -/
theorem SLIDABLE_PROJECTION (t : ℝ) {e x : V3} (he : e ≠ 0) :
    projection (t • e + x) e = projection x e := by
  have hne : (e ⬝ᵥ e) ≠ 0 := by
    intro h
    have hsum : ∑ i : Fin 3, e.ofLp i * e.ofLp i = 0 := by simpa [dotProduct] using h
    have hz : e.ofLp = 0 := by
      funext i
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (e.ofLp j)).mp hsum i
          (Finset.mem_univ i))
    exact he (by simpa using hz)
  unfold projection
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [add_dotProduct, smul_dotProduct, add_div, add_smul]
  have h1 : (t • (e ⬝ᵥ e)) / (e ⬝ᵥ e) = t := by rw [smul_eq_mul]; field_simp
  rw [h1, add_sub_add_left_eq_sub]

/-- WRGCVDR.hl:825 `LINEAR_PROJECTION`. -/
theorem LINEAR_PROJECTION (t : ℝ) (x e : V3) :
    projection (t • x) e = t • projection x e := by
  unfold projection
  simp only [WithLp.ofLp_smul]
  rw [smul_dotProduct, smul_sub, smul_smul, smul_eq_mul, ← mul_div_assoc']


/-! ## FAN darts machinery: nn/ff of hyp vs the fan pair maps (proved; the
helpers transport between `dartsOfHyp_p3` (WRGCVDR encoding) and the
`dart1OfFan`/`nFanPair`/`fFanPair` kit of Kepler.Text.Fan) -/

private theorem FAN_darts_dichotomy {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y ∈ dart1OfFan V E ∨ (y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) := by
  rcases (Set.mem_union _ _ _).mp hy with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, h.2.1, h.2.2⟩

private theorem nnOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    nnOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr (show y ∈ selfPairs_p3 E V from hy)
  rw [show nnOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y from rfl,
    if_pos hd,
    W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 y.1 E) (p := y.2) (v := x) (w := y.1)
      (fun w hw => by rw [hy.2.2] at hw; exact absurd hw (by simp))]

private theorem ffOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    ffOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr (show y ∈ selfPairs_p3 E V from hy)
  rw [show ffOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
    from rfl,
    if_pos hd,
    show EE_p3 y.2 E = (∅ : Set V3) from by rw [← hy.1]; exact hy.2.2,
    show ivsAzimCycle_p3 (∅ : Set V3) x y.2 y.1 = y.1 from by
      rw [ivsAzimCycle_p3, if_pos (c := (∅ : Set V3) = ∅) rfl]]
  exact Prod.ext hy.1.symm hy.1

private theorem nnOfHyp_eq_nFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    nnOfHyp_p3 x V E y = nFanPair x V E y := by
  have hy2 : y.2 ∈ setOfEdge y.1 V E :=
    (properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl (show y ∈ ordPairs_p3 E from hy)
  rw [show nnOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
    from rfl,
    if_pos hd, AZIM_CYCLE_EQ_SIGMA_FAN hfan hy2]
  rfl

private theorem ffOfHyp_eq_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    ffOfHyp_p3 x V E y = fFanPair x V E y := by
  have hw : {y.2, y.1} ∈ E := Set.pair_comm _ _ ▸ hy
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl (show y ∈ ordPairs_p3 E from hy)
  rw [show ffOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
    from rfl,
    if_pos hd, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw,
    inverse_sigma_fan_eq_inverse1 hfan hw]
  rfl

/-- WRGCVDR.hl:1302 `IN_DARTS_IFF_NN_OF_HYP_TOO`. -/
private theorem nnOfHyp_dart {x : V3} {V : Set V3} {E : Set (Set V3)} {u w : V3}
    (hw : (u, w) ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 x V E (u, w) = (u, azimCycle_p3 (EE_p3 u E) x u w) := by
  have hd : (u, w) ∈ dartsOfHyp_p3 E V := hw
  rw [show nnOfHyp_p3 x V E (u, w) =
    if (u, w) ∈ dartsOfHyp_p3 E V
    then ((u, w).1, azimCycle_p3 (EE_p3 (u, w).1 E) x (u, w).1 (u, w).2) else (u, w)
    from rfl, if_pos hd]

theorem IN_DARTS_IFF_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · intro hy
    rcases FAN_darts_dichotomy _hfan hy with h1 | h2
    · rw [nnOfHyp_eq_nFanPair _hfan h1]
      exact Set.mem_union_left (b := selfPairs_p3 E V)
        (show (nFanPair x V E y) ∈ ordPairs_p3 E from nFanPair_mem_dart1 _hfan h1)
    · rw [nnOfHyp_isolated h2]
      exact hy
  · intro hy
    by_contra hnd
    rw [show nnOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_neg hnd] at hy
    exact hnd hy

/-- WRGCVDR.hl:1372 `FAN_IMP_NN_OF_HYP_PERMUTES_DARTS`. -/
theorem FAN_IMP_NN_OF_HYP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan d).mp hd, fun d hd => ?_, ?_⟩
  · rw [show nnOfHyp_p3 x V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
      from rfl, if_neg hd]
  · intro a ha b hb hab
    rcases FAN_darts_dichotomy _hfan ha with ha1 | ha2
    · rw [nnOfHyp_eq_nFanPair _hfan ha1] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [nnOfHyp_eq_nFanPair _hfan hb1] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : sigmaFan x V E a.1 a.2 = sigmaFan x V E b.1 b.2 :=
          congrArg Prod.snd hab
        have hmem1 : a.2 ∈ setOfEdge a.1 V E :=
          (properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1
        have hmem2 : b.2 ∈ setOfEdge b.1 V E :=
          (properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1
        rw [← hc1] at hmem2 hc2
        exact Prod.ext hc1 (mono_sigma_fan _hfan hmem1 hmem2 hc2)
      · rw [nnOfHyp_isolated hb2] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : sigmaFan x V E a.1 a.2 = b.2 := congrArg Prod.snd hab
        have h12 : sigmaFan x V E a.1 a.2 = b.1 := hc2.trans hb2.1.symm
        have hsig : sigmaFan x V E a.1 a.2 ∈ setOfEdge a.1 V E :=
          sigma_fan_in_setOfEdge _hfan
            ((properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1)
        rw [h12, ← hc1] at hsig
        exact absurd rfl
          (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.1 a.1 _hfan).mpr hsig))
    · rw [nnOfHyp_isolated ha2] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [nnOfHyp_eq_nFanPair _hfan hb1] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : a.2 = sigmaFan x V E b.1 b.2 := congrArg Prod.snd hab
        have hsig : sigmaFan x V E b.1 b.2 ∈ setOfEdge b.1 V E :=
          sigma_fan_in_setOfEdge _hfan
            ((properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1)
        rw [← hc2, hc1.symm.trans ha2.1] at hsig
        exact absurd rfl
          (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.2 a.2 _hfan).mpr hsig))
      · rw [nnOfHyp_isolated hb2] at hab
        exact hab

/-- WRGCVDR.hl:1521 `IVS_AZIM_EMPTY_IDE`. -/
theorem IVS_AZIM_EMPTY_IDE (x y t : V3) : ivsAzimCycle_p3 ∅ x y t = t := by
  rw [ivsAzimCycle_p3, if_pos rfl]

/-- WRGCVDR.hl:1529 `FAN_IMP_IN_DARTS_IFF_FF_TOO`. -/
theorem FAN_IMP_IN_DARTS_IFF_FF_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ ffOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · intro hy
    rcases FAN_darts_dichotomy _hfan hy with h1 | h2
    · rw [ffOfHyp_eq_fFanPair _hfan h1]
      exact Set.mem_union_left (b := selfPairs_p3 E V)
        (show (fFanPair x V E y) ∈ ordPairs_p3 E from fFanPair_mem_dart1 _hfan h1)
    · rw [ffOfHyp_isolated h2]
      exact hy
  · intro hy
    by_contra hnd
    rw [show ffOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
      from rfl, if_neg hnd] at hy
    exact hnd hy

/-- WRGCVDR.hl:1748 `nn_of_hyp3_alt`. -/
theorem nn_of_hyp3_alt (x : V3) (V : Set V3) (E : Set (Set V3)) (y : V3 × V3) :
    nnOfHyp_p3 x V E y =
      if y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V then y
      else (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
  by_cases h : y ∈ dartsOfHyp_p3 E V
  · rw [show nnOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_pos h]
    by_cases hs : y ∈ selfPairs_p3 E V
    · have he : y.1 = y.2 := hs.1
      have hE : EE_p3 y.1 E = ∅ := hs.2.2
      rw [if_pos (Or.inr hs),
        W_SUBSET_SINGLETON_IMP_IDE (v := x) (w := y.1) (p := y.2) (by simp [hE]),
        Prod.mk.eta]
    · have hneg : ¬(y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V) := by
        intro hc
        rcases hc with h' | h'
        · exact h' h
        · exact hs h'
      rw [if_neg hneg]
  · rw [show nnOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_neg h, if_pos (Or.inl h)]

/-- WRGCVDR.hl:1762 `ff_of_hyp3`. -/
theorem ff_of_hyp3 (x : V3) (V : Set V3) (E : Set (Set V3)) (u : V3 × V3) :
    ffOfHyp_p3 x V E u =
      if u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V then u
      else (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) := by
  by_cases h : u ∈ dartsOfHyp_p3 E V
  · rw [show ffOfHyp_p3 x V E u =
        if u ∈ dartsOfHyp_p3 E V then (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) else u
      from rfl, if_pos h]
    by_cases hs : u ∈ selfPairs_p3 E V
    · have he : u.1 = u.2 := hs.1
      have hE : EE_p3 u.1 E = ∅ := hs.2.2
      have hz : ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1 = u.1 := by
        rw [ivsAzimCycle_p3, if_pos (by rw [← he]; exact hE)]
      rw [if_pos (Or.inr hs), hz]
      have hu' : u = (u.2, u.2) := PAIR_EQ2.mpr ⟨he, rfl⟩
      rw [he, hu']
    · have hneg : ¬(u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V) := by
        intro hc
        rcases hc with h' | h'
        · exact h' h
        · exact hs h'
      rw [if_neg hneg]
  · rw [show ffOfHyp_p3 x V E u =
        if u ∈ dartsOfHyp_p3 E V then (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) else u
      from rfl, if_neg h, if_pos (Or.inl h)]

/-- WRGCVDR.hl:1610 `FAN_IMP_FACE_MAP_PERMUTES_DARTS`. -/
theorem FAN_IMP_FACE_MAP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (FAN_IMP_IN_DARTS_IFF_FF_TOO _hfan d).mp hd, fun d hd => ?_, ?_⟩
  · rw [show ffOfHyp_p3 x V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d
      from rfl, if_neg hd]
  · intro a ha b hb hab
    rcases FAN_darts_dichotomy _hfan ha with ha1 | ha2
    · rw [ffOfHyp_eq_fFanPair _hfan ha1] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [ffOfHyp_eq_fFanPair _hfan hb1] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.2 = b.2 := hc
        have hc2 : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E b.2 b.1 :=
          congrArg Prod.snd hab
        have hmem : a.1 ∈ setOfEdge a.2 V E :=
          (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp
            (Set.pair_comm _ _ ▸ ha1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
        have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
          congrFun hcomp a.1
        have h2 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 b.1) = b.1 :=
          congrFun hcomp b.1
        have hc2' : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E a.2 b.1 := by
          rw [← hc1] at hc2
          exact hc2
        rw [hc2'] at h1
        rw [h1] at h2
        exact Prod.ext h2 hc1
      · rw [ffOfHyp_isolated hb2] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.2 = b.1 := hc
        have hc2 : inverseSigmaFan x V E a.2 a.1 = b.2 := congrArg Prod.snd hab
        have h13 : inverseSigmaFan x V E a.2 a.1 = a.2 := by
          rw [hc2, ← hb2.1, ← hc1]
        have hmem : a.1 ∈ setOfEdge a.2 V E :=
          (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp
            (Set.pair_comm _ _ ▸ ha1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
        have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
          congrFun hcomp a.1
        have hnotmem : ¬ (a.2 ∈ setOfEdge a.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.2 a.2 _hfan).mpr hm))
        have h2 : extensionSigmaFan x V E a.2 a.2 = a.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [h13] at h1
        have hal : a.1 = a.2 := h1.symm.trans h2
        have hae : {a.2, a.1} ∈ E := Set.pair_comm _ _ ▸ ha1
        rw [hal] at hae
        exact absurd rfl (edge_ne_of_fan _hfan hae)
    · rw [ffOfHyp_isolated ha2] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [ffOfHyp_eq_fFanPair _hfan hb1] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.2 := hc
        have hc2 : a.2 = inverseSigmaFan x V E b.2 b.1 := congrArg Prod.snd hab
        have h13 : inverseSigmaFan x V E b.2 b.1 = b.2 := by
          rw [← hc2, ← ha2.1, ← hc1]
        have hmem : b.1 ∈ setOfEdge b.2 V E :=
          (properties_of_setOfEdge_fan x V E b.2 b.1 _hfan).mp
            (Set.pair_comm _ _ ▸ hb1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := b.1) hmem).2
        have h1 : extensionSigmaFan x V E b.2 (inverseSigmaFan x V E b.2 b.1) = b.1 :=
          congrFun hcomp b.1
        have hnotmem : ¬ (b.2 ∈ setOfEdge b.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E b.2 b.2 _hfan).mpr hm))
        have h2 : extensionSigmaFan x V E b.2 b.2 = b.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [h13] at h1
        have hal : b.1 = b.2 := h1.symm.trans h2
        have hbe : {b.2, b.1} ∈ E := Set.pair_comm _ _ ▸ hb1
        rw [hal] at hbe
        exact absurd rfl (edge_ne_of_fan _hfan hbe)
      · rw [ffOfHyp_isolated hb2] at hab
        exact hab

/-- WRGCVDR.hl:1779 `FAN_IMP_FIMITE_DARTS`. -/
theorem FAN_IMP_FIMITE_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    (dartsOfHyp_p3 E V).Finite := by
  have hprod : (V ×ˢ V).Finite := hfan.2.2.1.1.prod hfan.2.2.1.1
  refine hprod.subset ?_
  intro p hp
  obtain ⟨h1, h2⟩ := IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 hp
  exact ⟨h1, h2⟩

/-- WRGCVDR.hl:1802 `FAN_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem FAN_IMP_EE_EQ_SET_OF_EDGE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v

/-- WRGCVDR.hl:1809 `FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP`. -/
theorem FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ selfPairs_p3 E V ↔ ffOfHyp_p3 x V E y ∈ selfPairs_p3 E V := by
  constructor
  · intro hy
    rw [ffOfHyp_isolated hy]
    exact hy
  · intro hy
    by_cases hd : y ∈ dartsOfHyp_p3 E V
    · rcases FAN_darts_dichotomy _hfan hd with h1 | h2
      · rw [ffOfHyp_eq_fFanPair _hfan h1, fFanPair] at hy
        -- hy : (y.2, σ⁻¹ y.2 y.1) ∈ selfPairs forces y.2 = σ⁻¹ y.2 y.1; applying
        -- the extension σ (which fixes y.2 off its own neighbor set) gives y.2 = y.1
        have hc : y.2 = inverseSigmaFan x V E y.2 y.1 := hy.1
        have hmem : y.1 ∈ setOfEdge y.2 V E :=
          (properties_of_setOfEdge_fan x V E y.2 y.1 _hfan).mp
            (Set.pair_comm _ _ ▸ h1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := y.1) hmem).2
        have h2 : extensionSigmaFan x V E y.2 (inverseSigmaFan x V E y.2 y.1) = y.1 :=
          congrFun hcomp y.1
        have hnotmem : ¬ (y.2 ∈ setOfEdge y.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E y.2 y.2 _hfan).mpr hm))
        have h3 : extensionSigmaFan x V E y.2 y.2 = y.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [← hc, h3] at h2
        exact absurd h2.symm (edge_ne_of_fan _hfan h1)
      · rw [ffOfHyp_isolated h2] at hy
        exact hy
    · rw [show ffOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
        from rfl, if_neg hd] at hy
      exact hy

/-- Kit: the `Hypermap` witness underlying `FIRST_AAUHTVE`/`HYP_LEMMA`
(same construction as `ELMS_OF_HYPERMAP_HYP`, stopping at the component
equalities instead of the `HYP_p3` tuple equality). -/
private theorem p3_exists_hyp_hypermap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin : (dartsOfHyp_p3 E V).Finite := FAN_IMP_FIMITE_DARTS hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  -- `permutesF_p3` + finiteness ↦ `Set.BijOn` (surjectivity by cardinality)
  have permutesF_bijOn : ∀ {g : V3 × V3 → V3 × V3},
      permutesF_p3 g (dartsOfHyp_p3 E V) →
      Set.BijOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
    intro g hp
    have himg : g '' (dartsOfHyp_p3 E V) ⊆ dartsOfHyp_p3 E V := fun y hy => by
      obtain ⟨a, ha, hay⟩ := hy
      have hg : g a ∈ dartsOfHyp_p3 E V := hp.1 a ha
      rw [← hay]
      exact hg
    have hinj : (g '' (dartsOfHyp_p3 E V)).ncard = (dartsOfHyp_p3 E V).ncard :=
      Set.InjOn.ncard_image hp.2.2
    have heq : g '' (dartsOfHyp_p3 E V) = dartsOfHyp_p3 E V :=
      Set.eq_of_subset_of_ncard_le himg (le_of_eq hinj.symm) hfin
    exact ⟨hp.1, hp.2.2, fun y hy => by
      rw [← heq] at hy
      obtain ⟨a, ha, hay⟩ := hy
      exact ⟨a, ha, hay⟩⟩
  have hBe : Set.BijOn (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E)
  have hBn : Set.BijOn (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan)
  have hBf : Set.BijOn (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan)
  have hBre := bijOn_res hcoe hBe
  have hBrn := bijOn_res hcoe hBn
  have hBrf := bijOn_res hcoe hBf
  have hHe : ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [eeOfHyp_p3, if_neg hd]
  have hHn : ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [nnOfHyp_p3, if_neg hd]
  have hHf : ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [ffOfHyp_p3, if_neg hd]
  -- the pointwise composition law `e ∘ n ∘ f = id`
  have ee_eq_eFanPair : ∀ {z : V3 × V3}, z ∈ dartsOfHyp_p3 E V →
      eeOfHyp_p3 x V E z = eFanPair V E z := by
    intro z hz
    show (if z ∈ dartsOfHyp_p3 E V then (z.2, z.1) else z) = eFanPair V E z
    rw [if_pos hz]
    rfl
  have comp : ∀ d : V3 × V3, eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
    intro d
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rcases (Set.mem_union _ _ _).mp hd with hord | hself
      · have hd1 : d ∈ dart1OfFan V E := hord
        rw [ffOfHyp_eq_fFanPair hfan hd1]
        have hf1 : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
        rw [nnOfHyp_eq_nFanPair hfan hf1]
        have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
          Or.inl (nFanPair_mem_dart1 hfan hf1)
        rw [ee_eq_eFanPair hn1]
        exact condition_hypermap_fan hfan d hd1
      · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
        rw [show eeOfHyp_p3 x V E d = (d.2, d.1) from by rw [eeOfHyp_p3, if_pos hd]]
        exact Prod.ext hself.1.symm hself.1
    · simp only [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, if_neg hd]
  let H : Hypermap (V3 × V3) :=
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := by
        refine Equiv.Perm.ext fun d => ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp d }
  refine ⟨H, hcoe, ?_, ?_, ?_⟩
  · show ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E
    exact hHe
  · show ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E
    exact hHn
  · show ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E
    exact hHf

/-- WRGCVDR.hl:1846 `FIRST_AAUHTVE`: under `FAN`, the components of `HYP`
carry a hypermap structure with `e² = I`. -/
theorem FIRST_AAUHTVE {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_⟩
  rw [he]
  funext d
  show eeOfHyp_p3 x V E (eeOfHyp_p3 x V E d) = d
  by_cases hmem : d ∈ dartsOfHyp_p3 E V
  · have h1 : eeOfHyp_p3 x V E d = (d.2, d.1) := by rw [eeOfHyp_p3, if_pos hmem]
    have hsw : (d.2, d.1) ∈ dartsOfHyp_p3 E V := by
      rw [← h1]
      exact (EE_OF_HYP_PERMUTES_DARTS x V E).1 d hmem
    have h2 : eeOfHyp_p3 x V E (d.2, d.1) = ((d.2, d.1).2, (d.2, d.1).1) := by
      rw [eeOfHyp_p3, if_pos hsw]
    rw [h1, h2]
  · have h1 : eeOfHyp_p3 x V E d = d := by rw [eeOfHyp_p3, if_neg hmem]
    rw [h1, h1]

/-- WRGCVDR.hl:1966 `HYP_LEMMA` (structure encoding: the tuple is realized
by an honest `Hypermap`). -/
theorem HYP_LEMMA {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := p3_exists_hyp_hypermap _hfan

/-- WRGCVDR.hl:1986 `ELMS_OF_HYPERMAP_HYP` (component reading of
`hypermap (HYP (x,V,E))`). -/
theorem ELMS_OF_HYPERMAP_HYP {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      HYP_p3 x V E = ((↑H.darts : Set (V3 × V3)),
        ((H.edgeMap : V3 × V3 → V3 × V3),
          ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3)))) := by
  have hfin : (dartsOfHyp_p3 E V).Finite := FAN_IMP_FIMITE_DARTS _hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  -- `permutesF_p3` + finiteness ↦ `Set.BijOn` (surjectivity by cardinality)
  have permutesF_bijOn : ∀ {g : V3 × V3 → V3 × V3},
      permutesF_p3 g (dartsOfHyp_p3 E V) →
      Set.BijOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
    intro g hp
    have himg : g '' (dartsOfHyp_p3 E V) ⊆ dartsOfHyp_p3 E V := fun y hy => by
      obtain ⟨a, ha, hay⟩ := hy
      have hg : g a ∈ dartsOfHyp_p3 E V := hp.1 a ha
      rw [← hay]
      exact hg
    have hinj : (g '' (dartsOfHyp_p3 E V)).ncard = (dartsOfHyp_p3 E V).ncard :=
      Set.InjOn.ncard_image hp.2.2
    have heq : g '' (dartsOfHyp_p3 E V) = dartsOfHyp_p3 E V :=
      Set.eq_of_subset_of_ncard_le himg (le_of_eq hinj.symm) hfin
    exact ⟨hp.1, hp.2.2, fun y hy => by
      rw [← heq] at hy
      obtain ⟨a, ha, hay⟩ := hy
      exact ⟨a, ha, hay⟩⟩
  have hBe : Set.BijOn (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E)
  have hBn : Set.BijOn (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS _hfan)
  have hBf : Set.BijOn (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS _hfan)
  have hBre := bijOn_res hcoe hBe
  have hBrn := bijOn_res hcoe hBn
  have hBrf := bijOn_res hcoe hBf
  have hHe : ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [eeOfHyp_p3, if_neg hd]
  have hHn : ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [nnOfHyp_p3, if_neg hd]
  have hHf : ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [ffOfHyp_p3, if_neg hd]

  -- the pointwise composition law `e ∘ n ∘ f = id`
  have ee_eq_eFanPair : ∀ {z : V3 × V3}, z ∈ dartsOfHyp_p3 E V →
      eeOfHyp_p3 x V E z = eFanPair V E z := by
    intro z hz
    show (if z ∈ dartsOfHyp_p3 E V then (z.2, z.1) else z) = eFanPair V E z
    rw [if_pos hz]
    rfl
  have comp : ∀ d : V3 × V3, eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
    intro d
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rcases (Set.mem_union _ _ _).mp hd with hord | hself
      · have hd1 : d ∈ dart1OfFan V E := hord
        rw [ffOfHyp_eq_fFanPair _hfan hd1]
        have hf1 : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 _hfan hd1
        rw [nnOfHyp_eq_nFanPair _hfan hf1]
        have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
          Or.inl (nFanPair_mem_dart1 _hfan hf1)
        rw [ee_eq_eFanPair hn1]
        exact condition_hypermap_fan _hfan d hd1
      · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
        rw [show eeOfHyp_p3 x V E d = (d.2, d.1) from by rw [eeOfHyp_p3, if_pos hd]]
        exact Prod.ext hself.1.symm hself.1
    · simp only [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, if_neg hd]
  let H : Hypermap (V3 × V3) :=
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := by
        refine Equiv.Perm.ext fun d => ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp d }
  refine ⟨H, ?_⟩
  show HYP_p3 x V E = ((↑hfin.toFinset : Set (V3 × V3)),
    ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre : V3 × V3 → V3 × V3),
      ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn : V3 × V3 → V3 × V3),
        (extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf : V3 × V3 → V3 × V3))))
  exact Prod.ext hcoe.symm (Prod.ext hHe.symm (Prod.ext hHn.symm hHf.symm))


/-- WRGCVDR.hl:2030 `iter_sigma_fan_in_set_of_edge`. -/
theorem iter_sigma_fan_in_set_of_edge {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) (n : ℕ) :
    (sigmaFan x V E v)^[n] u ∈ setOfEdge v V E := by
  induction n with
  | zero => simpa using hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Orbits of the nn map; faces as orbits (WRGCVDR.hl:1995–2101,
2311–2360, 2503–2616) -/

/-- WRGCVDR.hl:1995 `N_HYP_TO_AZIM_CYCLE_LEM`. -/
theorem N_HYP_TO_AZIM_CYCLE_LEM {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {u v : V3} (_huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle_p3 (EE_p3 u E) x u)^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih _huv]
    have hwD : (u, (azimCycle_p3 (EE_p3 u E) x u)^[k] v) ∈ dartsOfHyp_p3 E V := by
      rcases FAN_darts_dichotomy _hfan _huv with h1 | h2
      · have hEE : EE_p3 u E = setOfEdge u V E :=
          UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 u
        have hvE : v ∈ EE_p3 u E := by
          rw [hEE]
          exact (properties_of_setOfEdge_fan x V E u v _hfan).mp h1
        have hstep : ∀ m : ℕ, ∀ z : V3, z ∈ EE_p3 u E →
            (azimCycle_p3 (EE_p3 u E) x u)^[m] z ∈ EE_p3 u E := by
          intro m
          induction m with
          | zero => intro z hz; exact hz
          | succ j jh =>
            intro z hz
            rw [Function.iterate_succ_apply']
            have hq : (azimCycle_p3 (EE_p3 u E) x u)^[j] z ∈ EE_p3 u E := jh z hz
            by_cases hsub : EE_p3 u E ⊆ {(azimCycle_p3 (EE_p3 u E) x u)^[j] z}
            · rw [W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 u E)
                (p := (azimCycle_p3 (EE_p3 u E) x u)^[j] z) (v := x) (w := u) hsub]
              exact hq
            · exact (AZIM_CYCLE_PROPERTIES (W := EE_p3 u E)
                (p := (azimCycle_p3 (EE_p3 u E) x u)^[j] z) hsub
                (FAN_IMP_FINITE_EE _hfan u) x u).2.1
        have hwE : (azimCycle_p3 (EE_p3 u E) x u)^[k] v ∈ EE_p3 u E := hstep k v hvE
        have hE2 : {u, (azimCycle_p3 (EE_p3 u E) x u)^[k] v} ∈ E :=
          (properties_of_setOfEdge_fan x V E u _ _hfan).mpr
            (by rw [hEE] at hwE ⊢; exact hwE)
        exact Set.mem_union_left (b := selfPairs_p3 E V) hE2
      · have hE : EE_p3 u E = ∅ := h2.2.2
        have huv2 : u = v := h2.1
        rw [← huv2, hE]
        have hfix : ∀ m : ℕ, (azimCycle_p3 (∅ : Set V3) x u)^[m] u = u := by
          intro m
          induction m with
          | zero => rfl
          | succ j jh =>
            rw [Function.iterate_succ_apply',
              W_SUBSET_SINGLETON_IMP_IDE (W := (∅ : Set V3))
                (p := (azimCycle_p3 (∅ : Set V3) x u)^[j] u) (v := x) (w := u)
                (by simp), jh]
        rw [hfix]
        exact Set.mem_union_right (a := ordPairs_p3 E)
          ⟨rfl, h2.2.1, h2.2.2⟩
    rw [nnOfHyp_dart hwD]

/-- WRGCVDR.hl:2044 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`. -/
theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E)
    (n : ℕ) :
    (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a := by
  have haE : a ∈ setOfEdge v V E := by
    rw [← UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v]
    exact _ha
  have hmem : ∀ m : ℕ, (sigmaFan x V E v)^[m] a ∈ setOfEdge v V E := by
    intro m
    induction m with
    | zero => exact haE
    | succ j jh =>
      rw [Function.iterate_succ_apply']
      exact sigma_fan_in_setOfEdge _hfan jh
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact AZIM_CYCLE_EQ_SIGMA_FAN _hfan (hmem k)

/-- WRGCVDR.hl:2070 `pmp_to_iter`. -/
theorem pmp_to_iter (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3) (V : Set V3)
    (E : Set (Set V3)) (v w : V3) (n : ℕ) :
    powerMapPoints_p3 f x V E v w n = (f x V E v)^[n] w := rfl

/-! ### Private aux kit for the bij block (fills of CYCLIC_SET_IMP_STABLE_SET2,
IN_NODE_IMP_FIRST_EQ, BIJ_BETWEEN_FF_AND_V and the DIH2K trio; the HOL source
is WRGCVDR.hl:589–744, 2519, 2548 with the `hypermap (HYP …)` tuple absorbed
by the proof-carrying `Hypermap` rendering) -/

/-- Node orbits read through the `HYP` component `nn_of_hyp` (plain-function
iterate form of `H.node`; the bridge is `Equiv.Perm.coe_pow`). -/
private theorem p3_nodeMem_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)}
    (hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E) (d w : V3 × V3) :
    w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p3 x V E)^[n] d = w := by
  rw [Hypermap.node, orbitMap]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rwa [Equiv.Perm.coe_pow, hn] at hnn⟩
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rw [Equiv.Perm.coe_pow, hn]; exact hnn⟩

/-- Faces are orbits of the face map (bridge, generic form). -/
private theorem p3_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p3 (H.faceMap : α → α) d := by
  rw [Hypermap.face, orbitMap]
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rwa [Equiv.Perm.coe_pow] at hnn⟩
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rw [Equiv.Perm.coe_pow]; exact hnn⟩

/-- `nn_of_hyp` preserves the first component, hence so do its iterates. -/
private theorem p3_fst_iterate (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (m : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[m] d).1 = d.1 := by
  have hFST : ∀ d : V3 × V3, (nnOfHyp_p3 x V E d).1 = d.1 := by
    intro d
    by_cases hdd : d ∈ dartsOfHyp_p3 E V
    · rw [show nnOfHyp_p3 x V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
        from rfl, if_pos hdd]
    · rw [show nnOfHyp_p3 x V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
        from rfl, if_neg hdd]
  intro m
  induction m with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    rw [Function.iterate_succ_apply', hFST]
    exact ih d

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP` (abstract; private working copy
for the bij block). -/
private theorem p3_preSimple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) :
    ∀ z ∈ H.darts, (H.nodeMap : α → α) z ∉ H.face z := by
  intro z hz hmem
  have hxS : z ∈ H.face z := H.mem_face_self z
  have hsub : H.face z ⊆ (↑H.darts : Set α) := H.face_subset_darts hz
  have hfinS : (H.face z).Finite := (H.darts.finite_toSet).subset hsub
  have hfinImg : ((H.nodeMap : α → α) '' H.face z).Finite :=
    Set.Finite.image (H.nodeMap : α → α) hfinS
  have hSle : (H.face z).ncard ≤ k := by
    rw [p3_faceEqOrbit]
    exact HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K (f := (H.faceMap : α → α)) hd.2.2.1 hk z
  have hmemI : (H.nodeMap : α → α) z ∈ H.face z ∩ ((H.nodeMap : α → α) '' H.face z) :=
    ⟨hmem, z, hxS, rfl⟩
  have hinter : (H.face z ∩ ((H.nodeMap : α → α) '' H.face z)) ≠ ∅ := by
    intro hc
    rw [hc] at hmemI
    simp at hmemI
  have hcard := CARD_UNION_NOT_DISTJ_LT hfinS hfinImg hinter
  have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
    Set.ncard_image_le (hs := hfinS)
  have hcover := hd.2.1 z hz
  have hstep1 : (↑H.darts : Set α).ncard <
      (H.face z).ncard + ((H.nodeMap : α → α) '' H.face z).ncard := by
    rw [hcover]; exact hcard
  have hstep2 : (H.face z).ncard + ((H.nodeMap : α → α) '' H.face z).ncard
      ≤ (H.face z).ncard + (H.face z).ncard := add_le_add (le_refl _) himg
  have h9 : (↑H.darts : Set α).ncard = 2 * k := by
    rw [Set.ncard_coe_finset, hd.1]
  omega

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP` (abstract; private working
copy). -/
private theorem p3_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple := by
  have hpre := p3_preSimple hd hk
  intro z hz
  have horders2 : hasOrders_p3 (H.nodeMap : α → α) 2 := hd.2.2.2.2
  have hnodeOrbit : H.node z = orbitF_p3 (H.nodeMap : α → α) z := by
    simp only [Hypermap.node, orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    rw [hnodeOrbit, HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW horders2 two_ne_zero z]
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hnlt, hn⟩
      have hn2 : n = 0 ∨ n = 1 := by omega
      rcases hn2 with rfl | rfl
      · subst hn; simp
      · subst hn; simp
    · rintro (hy | hy)
      · exact ⟨0, by norm_num, hy.symm⟩
      · refine ⟨1, by norm_num, ?_⟩
        rw [hy, Function.iterate_one]
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases Set.mem_insert_iff.mp hn' with hw | hw
    · exact hw
    · exact absurd (hw ▸ hf') (hpre z hz)
  · intro hw
    rw [hw]
    exact ⟨H.mem_node_self z, H.mem_face_self z⟩

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE` (abstract; private working
copy). -/
private theorem p3_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have horders2 : hasOrders_p3 (H.nodeMap : α → α) 2 := hd.2.2.2.2
  have hinv : ∀ z : α, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := by
    intro z
    have h2 : (H.nodeMap : α → α)^[2] z = z := by rw [horders2.2]; rfl
    simpa [Function.iterate_succ_apply', Function.iterate_one] using h2
  have hcover := hd.2.1 b hb
  have hamem : a ∈ ((H.face b : Set α) ∪ (H.nodeMap : α → α) '' H.face b) := hcover ▸ ha
  rcases Set.mem_or_mem_of_mem_union hamem with h1 | h2
  · exact ⟨a, H.mem_node_self a, h1⟩
  · obtain ⟨z, hzF, hza⟩ := h2
    refine ⟨z, ?_, hzF⟩
    rw [Hypermap.node, orbitMap]
    simp only [Set.mem_setOf_eq]
    refine ⟨1, ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_one]
    exact ((hinv z).symm.trans (congrArg (H.nodeMap : α → α) hza)).symm

/-- WRGCVDR.hl:2080 `CYCLIC_SET_IMP_STABLE_SET2`. -/
theorem CYCLIC_SET_IMP_STABLE_SET2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E) :
    EE_p3 v E = {y | ∃ n : ℕ, y = (azimCycle_p3 (EE_p3 v E) x v)^[n] a} := by
  -- WRGCVDR.hl:2080. Single-cyclicity `orbit_eq_setOfEdge` (TopologyFan) makes
  -- every `a ∈ EE v E` a generator of the full neighbor set; the σ/azim_cycle
  -- iterate bridge is `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`.
  have hfan : FAN x V E := ‹FAN x V E›
  have hv : {v, u} ∈ E := ‹{v, u} ∈ E›
  have ha : a ∈ EE_p3 v E := ‹a ∈ EE_p3 v E›
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hae : {v, a} ∈ E :=
    (properties_of_setOfEdge_fan x V E v a hfan).mpr (by rw [← hEE]; exact ha)
  have hconv : ∀ n : ℕ, (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a :=
    fun n => ITER_AZIM_CYCLE_EQ_ITER_SIGMA hfan hv a ha n
  ext y
  constructor
  · intro hy
    have hyE : y ∈ setOfEdge v V E := hEE ▸ hy
    have hyn : y ∈ setOfOrbitsPointsFan x V E v a :=
      orbit_eq_setOfEdge hfan hae ▸ hyE
    simp only [setOfOrbitsPointsFan, Set.mem_setOf_eq] at hyn
    obtain ⟨n, hn⟩ := hyn
    exact ⟨n, hn.symm.trans (hconv n).symm⟩
  · rintro ⟨n, hn⟩
    have hyE : y ∈ setOfEdge v V E := by
      rw [← orbit_eq_setOfEdge hfan hae]
      simp only [setOfOrbitsPointsFan, Set.mem_setOf_eq]
      exact ⟨n, (hconv n).symm.trans hn.symm⟩
    rw [hEE]
    exact hyE

/-- Early copy of the `p3_same_fst_node` combinatorial core (that lemma is
declared later in the file; `FAN_IMP_BIJ_V_NODE_OF_HYP` needs it here). Two
darts with the same first component lie in the same node orbit. -/
private theorem p3_same_fst_node_early {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases Set.mem_or_mem_of_mem_union hd1 with ho1 | hs1
  · have hvE1 : d1.2 ∈ EE_p3 d1.1 E := ho1
    rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      have hE1 : {d1.1, d1.2} ∈ E := ho1
      obtain ⟨m, hm⟩ :=
        (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan (v := d1.1) (u := d1.2) hE1 d1.2 hvE1) ▸ hvE2
      exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan hd1 m]; exact Prod.ext h12 hm.symm⟩
    · exfalso
      have hz2 : EE_p3 d1.1 E = ∅ := by rw [h12]; exact hs2.2.2
      exact absurd hvE1 (by rw [hz2]; exact fun hc => hc)
  · rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · exfalso
      have hz1 : EE_p3 d1.1 E = ∅ := hs1.2.2
      have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      exact absurd hvE2 (by rw [hz1]; exact fun hc => hc)
    · have he2 : d1.2 = d2.2 := hs1.1.symm.trans (h12.trans hs2.1)
      exact ⟨0, by rw [Function.iterate_zero_apply]; exact Prod.ext h12 he2⟩

/-- WRGCVDR.hl:2106 `FAN_IMP_BIJ_V_NODE_OF_HYP` (`∃`-rendering; the HOL
`f` is the stated pointwise function). -/
theorem FAN_IMP_BIJ_V_NODE_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      Set.BijOn
        (fun u : V3 =>
          if u ∈ V then H.node (u, chooseNdPoint_p3 u E V) else (∅ : Set (V3 × V3)))
        V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · -- MapsTo: the chosen dart at `u ∈ V` is a dart, and its node orbit is the value
    intro u hu
    simp only [if_pos hu]
    exact ⟨(u, chooseNdPoint_p3 u E V),
      (choose_nd_point u E V _hfan.1 hu).2, rfl⟩
  · -- InjOn: equal node orbits force equal first components (`IN_NODE_IMP_FIRST_EQ`)
    intro u1 hu1 u2 hu2 heq
    simp only [if_pos hu1, if_pos hu2] at heq
    have hmem : (u1, chooseNdPoint_p3 u1 E V) ∈ H.node (u2, chooseNdPoint_p3 u2 E V) := by
      rw [← heq]
      exact H.mem_node_self _
    rw [p3_nodeMem_iterate hn] at hmem
    obtain ⟨n, hnn⟩ := hmem
    have hfst := p3_fst_iterate x V E n (u2, chooseNdPoint_p3 u2 E V)
    rw [hnn] at hfst
    exact hfst
  · -- SurjOn: a dart `d` and the chosen dart at `d.1` share `FST`, hence the same
    -- node orbit (`p3_same_fst_node` + `p3_nodeMem_iterate`)
    rintro y ⟨d, hdD, rfl⟩
    have hdV : d.1 ∈ V := (IN_DARTS_HYP_IMP_FST_SND_IN_V _hfan.1 hdD).1
    refine ⟨d.1, hdV, ?_⟩
    simp only [if_pos hdV]
    have hc : (d.1, chooseNdPoint_p3 d.1 E V) ∈ dartsOfHyp_p3 E V :=
      (choose_nd_point d.1 E V _hfan.1 hdV).2
    have hsame : d ∈ orbitF_p3 (nnOfHyp_p3 x V E) (d.1, chooseNdPoint_p3 d.1 E V) :=
      p3_same_fst_node_early _hfan hc hdD rfl
    have hmem : d ∈ H.node (d.1, chooseNdPoint_p3 d.1 E V) := by
      rw [p3_nodeMem_iterate hn]
      exact hsame
    exact H.node_eq_of_mem hmem

/-- WRGCVDR.hl:2311 `LOCAL_FAN_IMP_FF_SUBSET_DARTS`. -/
theorem LOCAL_FAN_IMP_FF_SUBSET_DARTS {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : localFan_p3 V E FF) : FF ⊆ dartsOfHyp_p3 E V := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := H.face_subset_darts hx
  intro d hdF
  rw [hFx] at hdF
  rw [← hd]
  exact hsub hdF

/-- WRGCVDR.hl:2333 `LOCAL_IMP_FINITE_DARTS`. -/
theorem LOCAL_IMP_FINITE_DARTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : (dartsOfHyp_p3 E V).Finite := by
  obtain ⟨H, hd, -, -, -, -, -, -⟩ := h
  rw [← hd]
  exact H.darts.finite_toSet

/-- WRGCVDR.hl:2345 `LOCAL_FAN_FINITE_FF`. -/
theorem LOCAL_FAN_FINITE_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : FF.Finite := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := H.face_subset_darts hx
  refine (H.darts.finite_toSet).subset ?_
  rw [hFx]
  exact hsub

/-- WRGCVDR.hl:2362 `LOCAL_FAN_IMP_BIJ_FF_NODES` (`∃`-rendering). -/
theorem LOCAL_FAN_IMP_BIJ_FF_NODES {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
      Set.BijOn (fun y : V3 × V3 => H.node y) FF
        ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hzF : z ∈ FF := by rw [hFF]; exact H.mem_face_self z
  have hfinFF : FF.Finite := LOCAL_FAN_FINITE_FF ‹localFan_p3 V E FF›
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    rw [hFE] at hzF
    simp at hzF
  have hfaceOrbit : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hbr : FF = orbitF_p3 (H.faceMap : V3 × V3 → V3 × V3) z := by
      rw [hFF, p3_faceEqOrbit]
    rw [hbr]
    exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT
      (f := (H.faceMap : V3 × V3 → V3 × V3)) hdih.2.2.1 hk
      ((p3_faceEqOrbit H z) ▸ (hFF ▸ hdF))
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · -- MapsTo
    intro d hdF
    exact ⟨d, LOCAL_FAN_IMP_FF_SUBSET_DARTS ‹localFan_p3 V E FF› hdF, rfl⟩
  · -- InjOn: same node orbit + same face orbit, and the hypermap is simple
    intro d1 hd1 d2 hd2 heq
    have hnode2 : d2 ∈ H.node d1 := by
      rw [show H.node d1 = H.node d2 from heq]
      exact H.mem_node_self d2
    have hsimple : H.node d1 ∩ H.face d1 = {d1} :=
      p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨hnode2, by rw [hfaceOrbit d1 hd1]; exact hd2⟩
    rw [hsimple] at hboth
    exact hboth.symm
  · -- SurjOn: every node orbit meets the face `FF` (`p3_everyNode`)
    rintro y ⟨d, hdD, rfl⟩
    have hdd : d ∈ (↑H.darts : Set (V3 × V3)) := by rw [hd]; exact hdD
    obtain ⟨e, heN, heF⟩ := p3_everyNode hdih hdd hzd
    refine ⟨e, hFF ▸ heF, ?_⟩
    exact (H.node_eq_of_mem heN).symm

/-- WRGCVDR.hl:2508 `NOT_IN_DARTS_NN_OF_HYP_POWER_IDE`. -/
theorem NOT_IN_DARTS_NN_OF_HYP_POWER_IDE (x : V3) (V : Set V3) (E : Set (Set V3))
    {y : V3 × V3} (h : y ∉ dartsOfHyp_p3 E V) :
    ∀ n : ℕ, (nnOfHyp_p3 x V E)^[n] y = y := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [show nnOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y from rfl,
      if_neg h]

/-- The combinatorial core of `BIJ_BETWEEN_FF_AND_V`: two darts with the same
first component lie in the same node orbit (`EE` is a single azim cycle:
`CYCLIC_SET_IMP_STABLE_SET2` + `N_HYP_TO_AZIM_CYCLE_LEM`). -/
private theorem p3_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases Set.mem_or_mem_of_mem_union hd1 with ho1 | hs1
  · have hvE1 : d1.2 ∈ EE_p3 d1.1 E := ho1
    rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      have hE1 : {d1.1, d1.2} ∈ E := ho1
      obtain ⟨m, hm⟩ :=
        (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan (v := d1.1) (u := d1.2) hE1 d1.2 hvE1) ▸ hvE2
      exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan hd1 m]; exact Prod.ext h12 hm.symm⟩
    · exfalso
      have hz2 : EE_p3 d1.1 E = ∅ := by rw [h12]; exact hs2.2.2
      exact absurd hvE1 (by rw [hz2]; exact fun hc => hc)
  · rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · exfalso
      have hz1 : EE_p3 d1.1 E = ∅ := hs1.2.2
      have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      exact absurd hvE2 (by rw [hz1]; exact fun hc => hc)
    · have he2 : d1.2 = d2.2 := hs1.1.symm.trans (h12.trans hs2.1)
      exact ⟨0, by rw [Function.iterate_zero_apply]; exact Prod.ext h12 he2⟩

/-- WRGCVDR.hl:2519 `IN_NODE_IMP_FIRST_EQ` (given the fan hypermap). -/
theorem IN_NODE_IMP_FIRST_EQ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {H : Hypermap (V3 × V3)}
    (_hd : (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V)
    (_he : (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E)
    (_hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E)
    (_hf : (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E)
    {a b : V3 × V3} (_ha : a ∈ H.node b) : a.1 = b.1 := by
  -- WRGCVDR.hl:2519. `nn_of_hyp` preserves the first component in both
  -- branches of its defining conditional, so node orbits never change `FST`.
  have ha : a ∈ H.node b := ‹a ∈ H.node b›
  have hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E :=
    ‹(H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E›
  rw [p3_nodeMem_iterate hn b a] at ha
  obtain ⟨n, hnn⟩ := ha
  rw [← hnn]
  exact p3_fst_iterate x V E n b

/-- WRGCVDR.hl:2548 `BIJ_BETWEEN_FF_AND_V` (fst maps faces bijectively to
vertices). -/
theorem BIJ_BETWEEN_FF_AND_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) : Set.BijOn (fun d : V3 × V3 => d.1) FF V := by
  -- WRGCVDR.hl:2548. Direct route (avoiding the HOL TOW_BIJS assembly):
  -- MapsTo from `FF ⊆ darts`; SurjOn from `DIH_IMP_EVERY_NODE_INTER_FACE` +
  -- `choose_nd_point`; InjOn because darts of one face sharing `FST` share the
  -- node orbit (`p3_same_fst_node`), lie in the same face orbit
  -- (`HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT`), and the hypermap is simple
  -- (`DIH2K_IMP_SIMPLE_HYPERMAP`).
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hzF : z ∈ FF := by rw [hFF]; exact H.mem_face_self z
  have hfinFF : FF.Finite := LOCAL_FAN_FINITE_FF ‹localFan_p3 V E FF›
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    rw [hFE] at hzF
    simp at hzF
  have hfaceOrbit : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hbr : FF = orbitF_p3 (H.faceMap : V3 × V3 → V3 × V3) z := by
      rw [hFF, p3_faceEqOrbit]
    rw [hbr]
    exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT
      (f := (H.faceMap : V3 × V3 → V3 × V3)) hdih.2.2.1 hk
      ((p3_faceEqOrbit H z) ▸ (hFF ▸ hdF))
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hdF
    have hsub := H.face_subset_darts hzd (hFF ▸ hdF)
    rw [hd] at hsub
    exact hsub
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro d hdF
    exact (IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 (hdartOf d hdF)).1
  · -- InjOn
    intro d1 hd1 d2 hd2 h12
    have hsame : d2 ∈ orbitF_p3 (nnOfHyp_p3 0 V E) d1 :=
      p3_same_fst_node hfan (hdartOf d1 hd1) (hdartOf d2 hd2) h12
    have hnode2 : d2 ∈ H.node d1 := by
      rw [p3_nodeMem_iterate hn d1 d2]
      exact hsame
    have hsimple : H.node d1 ∩ H.face d1 = {d1} :=
      p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨hnode2, by rw [hfaceOrbit d1 hd1]; exact hd2⟩
    rw [hsimple] at hboth
    exact hboth.symm
  · -- SurjOn
    intro v hv
    have hcp := choose_nd_point v E V hfan.1 hv
    have hdart : ((v, chooseNdPoint_p3 v E V) : V3 × V3) ∈ (↑H.darts : Set (V3 × V3)) := by
      rw [hd]; exact hcp.2
    obtain ⟨d, hdN, hdF⟩ := p3_everyNode hdih hdart hzd
    refine ⟨d, ?_, ?_⟩
    · rw [hFF]; exact hdF
    rw [p3_nodeMem_iterate hn (v, chooseNdPoint_p3 v E V) d] at hdN
    obtain ⟨n, hnn⟩ := hdN
    rw [← hnn]
    exact p3_fst_iterate 0 V E n (v, chooseNdPoint_p3 v E V)

/-! ## WRGCVDR main theorem; localization defs; Definition 7.8 trichotomy
(WRGCVDR.hl:2622–2725, 2780–2863, 2868–2888, 2920–3328) -/

/-- WRGCVDR.hl:2622 `WRGCVDR` (the file's name theorem): on a local fan the
face-start map `hro` (with the two compatibility hypotheses) makes `V` an
`orbit_map` of itself. -/
theorem WRGCVDR {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) (hro : V3 → V3) :
    Set.BijOn (fun d : V3 × V3 => d.1) FF V ∧
      ((∀ x ∈ V, (x, hro x) ∈ FF) →
        (∀ x ∈ FF, x = (x.1, hro x.1)) →
        ∀ x ∈ V, V = orbitF_p3 hro x) := by
  refine ⟨BIJ_BETWEEN_FF_AND_V _hlf, ?_⟩
  intro h1 h2 x hxV
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hxFF : (x, hro x) ∈ FF := h1 x hxV
  -- `FF` is the face of every one of its darts
  have hfaceEq : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hmem : d ∈ H.face z := by rw [← hFF]; exact hdF
    rw [hFF]
    exact (H.face_eq_of_mem hmem).symm
  have hFx : H.face (x, hro x) = FF := hfaceEq _ hxFF
  -- on `FF` the face map is `d ↦ (d.2, hro d.2)` (by the hypothesis `h2`)
  have hstep : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d = (d.2, hro d.2) := by
    intro d hdF
    have hdart : d ∈ dartsOfHyp_p3 E V :=
      LOCAL_FAN_IMP_FF_SUBSET_DARTS ‹localFan_p3 V E FF› hdF
    have hmemF : (H.faceMap : V3 × V3 → V3 × V3) d ∈ FF := by
      have hfmem : (H.faceMap : V3 × V3 → V3 × V3) d ∈ H.face d := by
        rw [p3_faceEqOrbit]
        exact ⟨1, by rw [Function.iterate_one]⟩
      rw [← hfaceEq d hdF]
      exact hfmem
    have h2' := h2 _ hmemF
    have hfst : ((H.faceMap : V3 × V3 → V3 × V3) d).1 = d.2 := by
      rw [hf]
      rw [show ffOfHyp_p3 0 V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) 0 d.2 d.1) else d
        from rfl, if_pos hdart]
    rw [h2', hfst]
  -- the face-map iterates of `(x, hro x)` are `(hro^[n] x, hro^[n+1] x)`
  have hiter : ∀ n : ℕ,
      (H.faceMap : V3 × V3 → V3 × V3)^[n] (x, hro x) = (hro^[n] x, hro^[n+1] x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmemF : (hro^[k] x, hro^[k+1] x) ∈ FF := by
        rw [← ih]
        have hfm : (H.faceMap : V3 × V3 → V3 × V3)^[k] (x, hro x) ∈ H.face (x, hro x) := by
          rw [p3_faceEqOrbit]
          exact ⟨k, rfl⟩
        rw [hFx] at hfm
        exact hfm
      rw [hstep _ hmemF]
      simp only [Function.iterate_succ_apply']
  ext y
  constructor
  · -- `V ⊆ orbit`: the first component of a face iterate is a `hro`-iterate of `x`
    intro hyV
    have hyFF : (y, hro y) ∈ FF := h1 y hyV
    have hmem : (y, hro y) ∈ H.face (x, hro x) := by
      rw [hFx]
      exact hyFF
    rw [p3_faceEqOrbit] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hfst : hro^[n] x = y := by
      have := congrArg Prod.fst ((hiter n).symm.trans hn)
      simpa using this
    exact ⟨n, hfst⟩
  · -- `orbit ⊆ V`: every iterate stays in `FF`, whose first components lie in `V`
    rintro ⟨n, rfl⟩
    have hmemF : (hro^[n] x, hro^[n+1] x) ∈ FF := by
      rw [← hiter n]
      have hfm : (H.faceMap : V3 × V3 → V3 × V3)^[n] (x, hro x) ∈ H.face (x, hro x) := by
        rw [p3_faceEqOrbit]
        exact ⟨n, rfl⟩
      rw [hFx] at hfm
      exact hfm
    have hmaps : ∀ a ∈ FF, (fun d : V3 × V3 => d.1) a ∈ V :=
      (BIJ_BETWEEN_FF_AND_V ‹localFan_p3 V E FF›).1
    exact hmaps _ hmemF

/-- WRGCVDR.hl:2780 `IMP_FAN_V_PRIME_E_PRIME`. -/
theorem IMP_FAN_V_PRIME_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (_hfan : FAN v V E)
    (_hH : ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 v V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 v V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 v V E ∧
      ∃ x ∈ H.darts, FF = H.face x) :
    FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := by
  obtain ⟨hUn, hGraph, hfan1, hfan2, hfan6, hfan7⟩ := _hfan
  obtain ⟨H, hdarts, hedge, hnode, hface, x, hxd, hxFF⟩ := _hH
  -- FF is a face of H, hence a subset of the darts, hence of `dartsOfHyp`
  have hFFsub : ∀ d ∈ FF, d ∈ (↑H.darts : Set (V3 × V3)) := by
    intro d hd
    rw [hxFF] at hd
    exact H.face_subset_darts hxd hd
  have hFFdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hd
    rw [← hdarts]
    exact hFFsub d hd
  -- `H.face` is constant on FF
  have hfaceEq : ∀ d ∈ FF, (H.face d : Set (V3 × V3)) = FF := by
    intro d hd
    rw [hxFF] at hd
    rw [hxFF]
    exact (H.face_eq_of_mem hd).symm
  -- face map value on FF (the `ff_of_hyp` computation)
  have hffd : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d
      = (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) v d.2 d.1) := by
    intro d hd
    rw [hface, ffOfHyp_p3, if_pos (hFFdarts d hd)]
  -- second-end supply: every face dart `(a,b)` has an `ff`-successor `(b,c)` in FF
  have hstep : ∀ d ∈ FF, ∃ c : V3, (d.2, c) ∈ FF := by
    intro d hd
    have hmem : H.faceMap d ∈ H.face d := by
      simpa using H.pow_faceMap_mem_face d 1
    rw [hfaceEq d hd] at hmem
    rw [hffd d hd] at hmem
    exact ⟨_, hmem⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⋃₀ (ePrime) ⊆ vPrime
    intro z hz
    obtain ⟨e, he, hze⟩ := hz
    obtain ⟨a, b, rfl, hEab, hab⟩ := he
    have hab' : (a, b) ∈ dartsOfHyp_p3 E V := hFFdarts (a, b) hab
    have hend := IN_DARTS_HYP_IMP_FST_SND_IN_V hUn hab'
    rcases Set.mem_insert_iff.mp hze with hza | hzb
    · rw [hza]
      exact ⟨hend.1, b, hab⟩
    · rw [Set.mem_singleton_iff] at hzb
      rw [hzb]
      obtain ⟨c, hbc⟩ := hstep (a, b) hab
      exact ⟨hend.2, c, hbc⟩
  · -- Graph (ePrime)
    intro e he
    obtain ⟨a, b, rfl, hEab, -⟩ := he
    exact hGraph {a, b} hEab
  · -- fan1 : finite and nonempty
    refine ⟨hfan1.1.subset (fun z hz => hz.1), ?_⟩
    have hxFFmem : x ∈ FF := by rw [hxFF]; exact H.mem_face_self x
    have hx1 : x.1 ∈ V :=
      (IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (by rw [← hdarts]; exact hxd)).1
    refine Set.nonempty_iff_ne_empty.mp ⟨x.1, hx1, x.2, ?_⟩
    simpa using hxFFmem
  · -- fan2 : apex off the slice vertex set
    intro h0
    exact hfan2 h0.1
  · -- fan6
    intro e he
    obtain ⟨a, b, rfl, hEab, -⟩ := he
    exact hfan6 {a, b} hEab
  · -- fan7 : transfer through `ePrime ⊆ E`, singletons through `vPrime ⊆ V`
    intro e1 he1 e2 he2
    refine hfan7 e1 ?_ e2 ?_
    · rcases (Set.mem_union _ _ _).mp he1 with h | h
      · obtain ⟨a, b, rfl, hEab, -⟩ := h
        exact Set.mem_union_left _ hEab
      · obtain ⟨u, hu, rfl⟩ := Set.mem_setOf_eq.mp h
        exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨u, hu.1, rfl⟩)
    · rcases (Set.mem_union _ _ _).mp he2 with h | h
      · obtain ⟨a, b, rfl, hEab, -⟩ := h
        exact Set.mem_union_left _ hEab
      · obtain ⟨u, hu, rfl⟩ := Set.mem_setOf_eq.mp h
        exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨u, hu.1, rfl⟩)

/-- WRGCVDR.hl:2857 `E_PRIME_SUBSET_E`. -/
theorem E_PRIME_SUBSET_E (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    ePrime_p3 E FF ⊆ E := by
  intro x he
  obtain ⟨v, w, rfl, hE, -⟩ := he
  exact hE

/-- WRGCVDR.hl:2868 `CYCLIC_MAP_IMP_CIRCLE_ITSELF`. -/
theorem CYCLIC_MAP_IMP_CIRCLE_ITSELF {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) {y : α} (hy : y ∈ W) : ∃ x ∈ W, y = f x := by
  have h1 : f y ∈ W := by
    have hmem := IN_ORBIT_MAP_IMP_F_Y (f := f) (x := y) (y := y) (X_IN_ITS_ORBIT f y)
    rw [← h y hy] at hmem
    exact hmem
  have h2 : y ∈ orbitF_p3 f (f y) := by
    rw [← h (f y) h1]
    exact hy
  obtain ⟨n, hn⟩ := h2
  have hm : f^[n] y ∈ W := by
    rw [h y hy]
    exact ⟨n, rfl⟩
  refine ⟨f^[n] y, hm, ?_⟩
  symm
  rw [show f (f^[n] y) = f^[n + 1] y from (Function.iterate_succ_apply' f n y).symm,
    Function.iterate_succ_apply]
  exact hn

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP`. -/
theorem DIH2K_IMP_PRE_SIMPLE_HYP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ∉ H.face x :=
  p3_preSimple ‹dih2k_p3 H k› ‹k ≠ 0›

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP`. -/
theorem DIH2K_IMP_SIMPLE_HYPERMAP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) : H.Simple :=
  p3_simple ‹dih2k_p3 H k› ‹k ≠ 0›

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE`. -/
theorem DIH_IMP_EVERY_NODE_INTER_FACE {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) :
    ∀ x ∈ H.darts, ∀ y ∈ H.darts, ∃ d, d ∈ H.node x ∧ d ∈ H.face y := by
  intro x hx y hy
  exact p3_everyNode ‹dih2k_p3 H k› hx hy

/-- WRGCVDR.hl:2920 `DIH2K_IMP_NODE_MAP_X_DIFF_X`. -/
theorem DIH2K_IMP_NODE_MAP_X_DIFF_X {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x := by
  intro x hx h0
  refine p3_preSimple ‹dih2k_p3 H k› ‹k ≠ 0› x hx ?_
  rw [h0]
  exact H.mem_face_self x

/-- WRGCVDR.hl:2938 `FAN7_SIMPLE`. -/
theorem FAN7_SIMPLE {V : Set V3} {E : Set (Set V3)} {x : V3} (h : fan7 x V E)
    (a b : V3) (ha : a ∈ V) (hb : b ∈ V) :
    affGe {x} ({a} : Set V3) ∩ affGe {x} ({b} : Set V3) =
      affGe {x} (({a} ∩ {b} : Set V3)) := by
  have h1 := h {a} (Set.mem_union_right _ ⟨a, ha, rfl⟩)
    {b} (Set.mem_union_right _ ⟨b, hb, rfl⟩)
  simpa using h1

/-- WRGCVDR.hl:2927 `FAN_IMP_NOT_EMPTY_DARTS`. -/
theorem FAN_IMP_NOT_EMPTY_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : dartsOfHyp_p3 E V ≠ ∅ := by
  have hvne : V ≠ ∅ := hfan.2.2.1.2
  obtain ⟨u, hu⟩ : V.Nonempty := by
    by_contra hnc
    exact hvne (Set.eq_empty_iff_forall_notMem.mpr fun w hw => hnc ⟨w, hw⟩)
  by_cases hE : EE_p3 u E = ∅
  · intro hEq
    have hm : (u, u) ∈ dartsOfHyp_p3 E V := Set.mem_union_right _ ⟨rfl, hu, hE⟩
    rw [hEq] at hm
    exact absurd hm (fun hc => hc)
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hE
    have hwo : {u, w} ∈ E := hw
    intro hEq
    have hm : (u, w) ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hwo
    rw [hEq] at hm
    exact absurd hm (fun hc => hc)

/-- WRGCVDR.hl:2948 `FAN_IMP_DIFF`. -/
theorem FAN_IMP_DIFF {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∀ v ∈ (V ∪ ⋃₀ E), v ≠ x := by
  intro v hv
  rcases (Set.mem_union _ _ _).mp hv with h | h
  · intro he
    subst he
    exact hfan.2.2.2.1 h
  · intro he
    subst he
    exact hfan.2.2.2.1 (hfan.1 h)

/-! ### Private kit for the trichotomy block (wsewpch-w3b lane) -/

/-- `aff_gt s t ⊆ aff_ge s t`（sgn `0 < x` 蕴含 `0 ≤ x`）。 -/
private theorem w3b_affGt_sub_affGe {s t : Set V3} : affGt s t ⊆ affGe s t := by
  intro z hz
  simp only [affGt, affGe, Set.mem_setOf_eq, Affsign] at hz ⊢
  obtain ⟨f, hfin, hv, hpos, hone⟩ := hz
  exact ⟨f, hfin, hv, fun w hw => le_of_lt (hpos w hw), hone⟩

/-- `aff_ge {x} ∅ = {x}`。 -/
private theorem w3b_affGe_empty (x : V3) : affGe {x} (∅ : Set V3) = {x} := by
  ext y
  simp only [affGe, Set.mem_setOf_eq, Affsign, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hTeq : hfin.toFinset = ({x} : Finset V3) := by ext z; simp
    rw [hTeq, Finset.sum_singleton] at hsum hone
    rw [hsum, hone, one_smul]
  · intro heq
    rw [heq]
    have hfin : ({x} ∪ (∅ : Set V3)).Finite :=
      (Set.finite_singleton x).union Set.finite_empty
    have hTeq : hfin.toFinset = ({x} : Finset V3) := by
      ext z
      simp
    refine ⟨fun _ => 1, hfin, ?_, ?_, ?_⟩
    · rw [hTeq]
      simp
    · intro z hz
      simp at hz
    · rw [hTeq]
      simp

/-- `aff_ge {x} {v}` 的带号射线提取（系数 `t ≥ 0`）。 -/
private theorem w3b_affGe_single_ray {x v z : V3} (hxv : x ≠ v) (hmem : z ∈ affGe {x} {v}) :
    ∃ t : ℝ, 0 ≤ t ∧ z = (1 - t) • x + t • v := by
  obtain ⟨f, hfin, hvz, hpos, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hvz
  refine ⟨f v, hpos v (Set.mem_singleton_iff.mpr rfl), ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hvz, hfx]

/-- `aff_lt {x} {v}` 的带号射线提取（系数 `t < 0`）。 -/
private theorem w3b_affLt_single_ray {x v z : V3} (hxv : x ≠ v) (hmem : z ∈ affLt {x} {v}) :
    ∃ t : ℝ, t < 0 ∧ z = (1 - t) • x + t • v := by
  obtain ⟨f, hfin, hvz, hneg, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hvz
  refine ⟨f v, hneg v (Set.mem_singleton_iff.mpr rfl), ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hvz, hfx]

/-- `aff_ge {x} {v}` 的组合成员构造。 -/
private theorem w3b_affGe_single_intro {x v z : V3} (hxv : x ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hy : z = (1 - t) • x + t • v) : z ∈ affGe {x} {v} := by
  have hfin : ({x} ∪ {v} : Set V3).Finite :=
    (Set.finite_singleton x).union (Set.finite_singleton v)
  refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
  · rw [sum_insert_single_v hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    simp only [hw, if_pos rfl, if_true]
    exact ht
  · rw [sum_insert_single_s hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    ring

/-- `aff_lt {x} {v}` 的组合成员构造。 -/
private theorem w3b_affLt_single_intro {x v z : V3} (hxv : x ≠ v) (t : ℝ) (ht : t < 0)
    (hy : z = (1 - t) • x + t • v) : z ∈ affLt {x} {v} := by
  have hfin : ({x} ∪ {v} : Set V3).Finite :=
    (Set.finite_singleton x).union (Set.finite_singleton v)
  refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
  · rw [sum_insert_single_v hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    simp only [hw, if_pos rfl, if_true]
    exact ht
  · rw [sum_insert_single_s hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    ring

/-- 两点锥成员的三系数提取。 -/
private theorem w3b_affGe_pair_ray {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hmem : z ∈ affGe {x} {u, v}) :
    ∃ a b c : ℝ, a + b + c = 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ z = a • x + b • u + c • v := by
  obtain ⟨f, hfin, hvz, hsign, hone⟩ := hmem
  have hT : hfin.toFinset = ({x, u, v} : Finset V3) := by
    apply Finset.ext
    intro w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    try tauto
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton] at hone
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton] at hvz
  rw [← add_assoc] at hone hvz
  exact ⟨f x, f u, f v, hone, hsign u (by simp), hsign v (by simp), hvz⟩

/-- 两点锥成员的三系数构造。 -/
private theorem w3b_affGe_pair_intro {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    {a b c : ℝ} (habc : a + b + c = 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : z = a • x + b • u + c • v) : z ∈ affGe {x} {u, v} := by
  show Affsign (fun r => (0:ℝ) ≤ r) ({x} : Set V3) ({u, v} : Set V3) z
  refine Affsign.of_triple (x := x) (v := u) (u := v) (y := z) b c hb hc ?_ hxu hxv huv
  have h1 : 1 - b - c = a := by linarith
  rw [h1]
  exact hz

/-- `Collinear3 a b c → Collinear3 a c b`。 -/
private theorem w3b_col3_swap {a b c : V3} (h : Collinear3 a b c) : Collinear3 a c b := by
  have hset : ({a, c, b} : Set V3) = {a, b, c} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  show Collinear ℝ ({a, c, b} : Set V3)
  rw [hset]
  exact h


/-! ## Affine-sign lemmas and the generic/circular/lunar trichotomy
(WRGCVDR.hl:2954–3328) -/

/-- WRGCVDR.hl:2954 `AFF_GE_TO_AFF_GT2_GE1`. -/
theorem AFF_GE_TO_AFF_GT2_GE1 {x u v : V3} (hu : u ≠ x) (hv : v ≠ x) :
    affGe {x} {u, v} = affGt {x} {u, v} ∪ affGe {x} {u} ∪ affGe {x} {v} := by
  by_cases huv : u = v
  · rw [huv]
    have hset : ({v, v} : Set V3) = {v} := by ext z; simp
    rw [hset]
    ext z
    constructor
    · intro hz
      exact Set.mem_union_right (affGt {x} {v} ∪ affGe {x} {v}) hz
    · intro hz
      rcases (Set.mem_union _ _ _).mp hz with h | h
      · rcases (Set.mem_union _ _ _).mp h with h | h
        · exact w3b_affGt_sub_affGe h
        · exact h
      · exact h
  · have hxu : x ≠ u := Ne.symm hu
    have hxv : x ≠ v := Ne.symm hv
    ext z
    constructor
    · intro hz
      obtain ⟨a, b, c, habc, hb, hc, hzabc⟩ := w3b_affGe_pair_ray hxu hxv huv hz
      rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
      · exact absurd hb0 (by linarith)
      · rw [hb0] at habc hzabc
        simp only [add_zero, zero_smul] at habc hzabc
        have ha : a = 1 - c := by linarith
        rw [ha] at hzabc
        exact Set.mem_union_right (affGt {x} {u, v} ∪ affGe {x} {u})
          (w3b_affGe_single_intro hxv c hc hzabc)
      · rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · exact absurd hc0 (by linarith)
        · rw [hc0] at habc hzabc
          simp only [add_zero, zero_smul] at habc hzabc
          have ha : a = 1 - b := by linarith
          rw [ha] at hzabc
          exact Set.mem_union_left (affGe {x} {v})
            (Set.mem_union_right (affGt {x} {u, v})
              (w3b_affGe_single_intro hxu b hb hzabc))
        · have hz' : z = (1 - b - c) • x + b • u + c • v := by
            have h1 : 1 - b - c = a := by linarith
            rw [h1]
            exact hzabc
          exact Set.mem_union_left (affGe {x} {v})
            (Set.mem_union_left (affGe {x} {u})
              (Affsign.of_triple (x := x) (v := u) (u := v) (y := z) b c hb0 hc0 hz'
                hxu hxv huv))
    · intro hz
      rcases (Set.mem_union _ _ _).mp hz with h | h
      · rcases (Set.mem_union _ _ _).mp h with h | h
        · exact w3b_affGt_sub_affGe h
        · obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray hxu h
          have habc : (1 - t) + t + 0 = 1 := by ring
          have hz' : z = (1 - t) • x + t • u + (0:ℝ) • v := by
            rw [zero_smul, add_zero]
            exact hzt
          exact w3b_affGe_pair_intro hxu hxv huv habc ht (le_refl 0) hz'
      · obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray hxv h
        have habc : (1 - t) + 0 + t = 1 := by ring
        have hz' : z = (1 - t) • x + (0:ℝ) • u + t • v := by
          rw [zero_smul, add_zero]
          exact hzt
        exact w3b_affGe_pair_intro hxu hxv huv habc (le_refl 0) ht hz'


/-- WRGCVDR.hl:3011 `AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL`. -/
theorem AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL {u v : V3} (hv : v ≠ 0) (hu : u ≠ 0)
    (hne : affGe {0} {v} ∩ affLt {0} {u} ≠ ∅) :
    u ≠ v ∧ Collinear3 0 u v := by
  obtain ⟨z, hz12⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
  obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray (x := (0:V3)) (v := v) (Ne.symm hv) hz1
  obtain ⟨s, hs, hzs⟩ := w3b_affLt_single_ray (x := (0:V3)) (v := u) (Ne.symm hu) hz2
  rw [smul_zero, zero_add] at hzt hzs
  have huvne : u ≠ v := by
    intro heq
    rw [heq] at hzs
    have hts : (t - s) • v = (0:V3) := by
      rw [sub_smul, ← hzt, hzs, sub_self]
    rcases smul_eq_zero.mp hts with h1 | h1
    · rw [← sub_eq_zero.mp h1] at hs
      linarith
    · exact hv h1
  refine ⟨huvne, ?_⟩
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hzt
    have hz0 : s • u = (0:V3) := by rw [← hzs, hzt]
    rcases smul_eq_zero.mp hz0 with h1 | h1
    · exact absurd h1 (by linarith)
    · exact hu h1
  have hveq : v = (s / t) • u := by
    apply smul_right_injective V3 ht0
    show t • v = t • ((s / t) • u)
    rw [← hzt, smul_smul]
    rw [show t * (s / t) = s from by field_simp]
    exact hzs
  exact (collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := v) hu).mpr
    ⟨s / t, by rw [sub_zero, sub_zero]; exact hveq⟩

/-- 探针辅助：generic 臂的 lunar 排除内核。 -/
private theorem w3b_lunar_absent {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : localFan_p3 V E FF) (hgen : generic_p3 V E) {p q : V3}
    (hsub : {p, q} ⊆ V) (hpq : p ≠ q) (hcol : Collinear3 0 p q) : False := by
  obtain ⟨H, hdarts, -, hnode, -, hfan, -, hdih⟩ := hlf
  have hf2 : (0:V3) ∉ V := hfan.2.2.2.1
  have hpV : p ∈ V := hsub (Set.mem_insert p {q})
  have hqV : q ∈ V := hsub (by simp)
  have hp0 : p ≠ 0 := fun he => hf2 (by rw [← he]; exact hpV)
  have hq0 : q ≠ 0 := fun he => hf2 (by rw [← he]; exact hqV)
  have hdne : dartsOfHyp_p3 E V ≠ ∅ := FAN_IMP_NOT_EMPTY_DARTS hfan
  have hk0 : FF.ncard ≠ 0 := by
    intro h0
    rw [h0] at hdih
    have hc0 : H.darts.card = 0 := by rw [hdih.1]
    have hE : H.darts = ∅ := Finset.card_eq_zero.mp hc0
    exact hdne (by rw [← hdarts, hE]; simp)
  obtain ⟨q', hq'V, hdart⟩ := IN_V_OF_FAN_EXISTS_DART hfan.1 hpV
  have hq'0 : q' ≠ 0 := fun he => hf2 (by rw [← he]; exact hq'V)
  have hdartH : (p, q') ∈ H.darts := Finset.mem_coe.mp (by rw [hdarts]; exact hdart)
  rcases (Set.mem_union _ _ _).mp hdart with hord | hself
  · -- 真边（ord-pair）
    have hE : {p, q'} ∈ E := hord
    have hpq'ne : p ≠ q' := by
      intro he
      obtain ⟨hfin, hcard⟩ := hfan.2.1 {p, q'} hE
      have hset : ({p, q'} : Set V3) = {q'} := by
        rw [he]; ext z; simp
      have hc1 : hfin.toFinset = ({q'} : Finset V3) := by
        ext z
        simp only [Set.Finite.mem_toFinset, hset, Set.mem_singleton_iff,
          Finset.mem_singleton]
      rw [hc1, Finset.card_singleton] at hcard
      exact absurd hcard (by norm_num)
    obtain ⟨t, ht⟩ := (collinear3_iff_smul (v := (0:V3)) (w := p) (w1 := q) hp0).mp hcol
    simp only [sub_zero] at ht
    rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
    · -- t < 0：-q ∈ aff_ge {0} {p,q'} ∩ aff_lt {0} {q}
      have hnegq : -q = (1 - (-t) - 0) • (0:V3) + (-t) • p + (0:ℝ) • q' := by
        rw [smul_zero, zero_smul, add_zero, zero_add, neg_smul, ← ht]
      have hge : (-q) ∈ affGe ({0} : Set V3) {p, q'} :=
        Affsign.of_triple (x := (0:V3)) (v := p) (u := q') (y := -q) (-t) 0
          (by linarith) (le_refl 0) hnegq (Ne.symm hp0) (Ne.symm hq'0) hpq'ne
      have hlt : (-q) ∈ affLt ({0} : Set V3) {q} :=
        w3b_affLt_single_intro (x := (0:V3)) (v := q) (z := -q) (Ne.symm hq0) (-1)
          (by norm_num) (by rw [smul_zero, zero_add, neg_one_smul])
      have hmem : (-q) ∈ affGe ({0} : Set V3) {p, q'} ∩ affLt ({0} : Set V3) {q} :=
        Set.mem_inter hge hlt
      rw [hgen p q' q hE hqV] at hmem
      exact hmem
    · -- t = 0：q = 0
      rw [ht0, zero_smul] at ht
      exact hq0 ht
    · -- 0 < t：同射线矛盾（fan7）
      have hqp : q ∈ affGe {0} {p} :=
        w3b_affGe_single_intro (x := (0:V3)) (v := p) (z := q) (Ne.symm hp0) t
          (le_of_lt ht0) (by rw [smul_zero, zero_add]; exact ht)
      have hqq : q ∈ affGe {0} {q} :=
        w3b_affGe_single_intro (x := (0:V3)) (v := q) (z := q) (Ne.symm hq0) 1
          (by norm_num) (by rw [smul_zero, zero_add, one_smul])
      have h12 := FAN7_SIMPLE hfan.2.2.2.2.2 p q hpV hqV
      rw [Set.singleton_inter_of_notMem (fun hm => hpq (Set.mem_singleton_iff.mp hm)),
        w3b_affGe_empty] at h12
      have hmem : q ∈ ({0} : Set V3) := by rw [← h12]; exact mem_inter hqp hqq
      exact hq0 (Set.mem_singleton_iff.mp hmem)
  · -- 自配对：node 映射不动点
    obtain ⟨-, -, hEE0⟩ := hself
    have hEE : EE_p3 p E = ∅ := hEE0
    have hfix : (H.nodeMap : V3 × V3 → V3 × V3) (p, q') ≠ (p, q') :=
      DIH2K_IMP_NODE_MAP_X_DIFF_X hdih hk0 _ hdartH
    refine hfix ?_
    rw [hnode]
    simp only [nnOfHyp_p3, if_pos hdart]
    simp only [hEE, W_SUBSET_SINGLETON_IMP_IDE (Set.empty_subset {q'})]


/-- WRGCVDR.hl:3056 `CIZMRRH`: a local fan is generically placed, or
circular, or lunar — exclusively. -/
theorem CIZMRRH {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) :
    generic_p3 V E ∧ ¬(circular_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      circular_p3 V E ∧ ¬(generic_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      (∃ v w, lunar_p3 (v, w) V E) ∧ ¬(generic_p3 V E ∨ circular_p3 V E) := by
  by_cases hgen : generic_p3 V E
  · refine Or.inl ⟨hgen, ?_⟩
    intro hneg
    rcases hneg with hc | hd0
    · have hc' : ∃ a b c : V3, {a, b} ∈ E ∧ c ∈ V ∧
          ¬(affGt ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} = ∅) := hc
      obtain ⟨a, b, c, he, hu, hgt⟩ := hc'
      obtain ⟨z, hz12⟩ := Set.nonempty_iff_ne_empty.mpr hgt
      obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
      have hmem : z ∈ affGe ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} :=
        Set.mem_inter (w3b_affGt_sub_affGe hz1) hz2
      rw [hgen a b c he hu] at hmem
      exact hmem
    · obtain ⟨d, e, hd⟩ := hd0
      have hd' : ¬circular_p3 V E ∧ {d, e} ⊆ V ∧ d ≠ e ∧ Collinear3 0 d e := hd
      exact w3b_lunar_absent _hlf hgen hd'.2.1 hd'.2.2.1 hd'.2.2.2
  · by_cases hcirc : circular_p3 V E
    · refine Or.inr (Or.inl ⟨hcirc, ?_⟩)
      intro hneg
      rcases hneg with hg | hd0
      · exact hgen hg
      · obtain ⟨d, e, hd⟩ := hd0
        have hd' : ¬circular_p3 V E ∧ {d, e} ⊆ V ∧ d ≠ e ∧ Collinear3 0 d e := hd
        exact hd'.1 hcirc
    · have hgen' : ¬∀ v w u : V3, {v, w} ∈ E → u ∈ V →
          affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅ := hgen
      push_neg at hgen'
      obtain ⟨v, w, u, he, hu, hne⟩ := hgen'
      obtain ⟨z, hz12⟩ := hne
      obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
      obtain ⟨-, -, -, -, -, hfan, -, -⟩ := _hlf
      have hsubU : ⋃₀ E ⊆ V := hfan.1
      have hvE : v ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert v {w}⟩
      have hwE : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert_of_mem v rfl⟩
      have hv0 : v ≠ 0 := FAN_IMP_DIFF hfan v (Or.inr hvE)
      have hw0 : w ≠ 0 := FAN_IMP_DIFF hfan w (Or.inr hwE)
      have hu0 : u ≠ 0 := FAN_IMP_DIFF hfan u (Or.inl hu)
      have hz1' : z ∈ affGe ({0} : Set V3) {v, w} := hz1
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [AFF_GE_TO_AFF_GT2_GE1 (x := (0:V3)) hv0 hw0] at hz1
        rcases (Set.mem_union _ _ _).mp hz1 with hzgt | hzw
        · rcases (Set.mem_union _ _ _).mp hzgt with hzgt' | hzv
          · exact absurd ⟨v, w, u, he, hu,
              Set.nonempty_iff_ne_empty.mp ⟨z, hzgt', hz2⟩⟩ hcirc
          · obtain ⟨hne2, hcol⟩ :=
              AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL (u := u) (v := v) hv0 hu0
                (Set.nonempty_iff_ne_empty.mp ⟨z, hzv, hz2⟩)
            refine ⟨v, u, ?_⟩
            refine ⟨hcirc, ?_, Ne.symm hne2, w3b_col3_swap hcol⟩
            intro z2 hz2'
            rcases Set.mem_insert_iff.mp hz2' with rfl | hz2'
            · exact hsubU hvE
            · rw [Set.mem_singleton_iff.mp hz2']
              exact hu
        · obtain ⟨hne2, hcol⟩ :=
            AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL (u := u) (v := w) hw0 hu0
              (Set.nonempty_iff_ne_empty.mp ⟨z, hzw, hz2⟩)
          refine ⟨w, u, ?_⟩
          refine ⟨hcirc, ?_, Ne.symm hne2, w3b_col3_swap hcol⟩
          intro z2 hz2'
          rcases Set.mem_insert_iff.mp hz2' with rfl | hz2'
          · exact hsubU hwE
          · rw [Set.mem_singleton_iff.mp hz2']
            exact hu
      · rintro (hg | hc)
        · have hmem : z ∈ affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} :=
            Set.mem_inter hz1' hz2
          rw [hg v w u he hu] at hmem
          exact hmem
        · exact hcirc hc
