/-
LocalAuto1: port of `scripts/local/appendix.hl` (Flyspeck "Local Fan /
Conclusions" appendix, T. Hales, 2013; 1571 lines, 89 defs + 21 theorems).

FILE MAP
  This appendix is the STATEMENT-REGISTRY of the Local Fan chapter's terminal
  SCS (semi-conic-system) case analysis: `svn 3270 contains deprecated
  terminal SCS cases`, so only the surviving conclusions are carried.  The
  file holds three payloads.
  (a) Local-fan-side primitives quoted by the conclusions but owned by the
      chapter proper (WRGCVDR/localization lanes): `azim_in_fan`,
      `interior_angle1`, `sol_local`, `circular`, `generic`, `lunar`,
      `deformation`, `convex_local_fan` (ported here; `local_fan` carries
      its full FAN / hypermap-face / `dih2k` content over `hypermapOfFan`).
  (b) Shared constants/kit feeding the tau inequalities: `cstab`, `rho_fun`,
      `rho_rho_fun` (rho_fun = Sphere.rho), `tau_fun`, `tau3`, `d_tame`,
      `tgt`, `arc1553_v39`, the torsor kit.
  (c) The scs_v39 record lane: the 10-component system type, `is_scs_v39` /
      `unadorned_v39` / `is_ear_v39`, the BB* / MM* minimality tower
      (`BBs_v39`, `dsv_v39`, `taustar_v39`, `BBprime_v39`, `BBindex_v39`,
      `BBprime2_v39`, `MMs_v39`), the initial list `s_init_list_v39`, the
      8 + 14 + 10 concrete systems (`scs_6I1`..`scs_3M1`), the arrow/slice/
      restriction toolkit, and every `*_concl` contract statement.

ENCODING NOTES
  - HOL `real^3` <-> `V3` (Kepler.Geom); `vec 0` <-> `0`; `packing` <->
    `Kepler.Statement.Packing`; `ball_annulus` <-> `ballAnnulus`;
    `sqrt8`/`#3.62`/`#15.53` etc. are exact decimal literals
    (`Real.sqrt 8`, `3.62`, `15.53`); NO `native_decide` anywhere.
  - The `scs_v39` type (appendix.hl:216-228, `new_type_definition` over the
    10-tuple `(k,d,a,alpha,beta,b,J,lo,hi,str)`) is ported as the structure
    `ScsV39`; the accessors `scs_k_v39`..`scs_str_v39` are the projections
    (`scs_str_v39 = SND(drop3(drop3 ...))` collapses to a field), so the ten
    `scs_*_v39_explicit` lemmas and `scs_components` are `rfl`.  `BBs_v39` /
    `MMs_v39` are the registry predicates over those tuple accessors.
  - `scs_J_v39`, `scs_lo_v39`, `scs_hi_v39`, `scs_str_v39` are predicates
    (`num->bool`); `periodic` is carried universe-polymorphically (`Periodic`)
    so it also applies to predicates, as in HOL.
  - The 21 mechanical theorems (`rho_rho_fun`, `peropp_periodic`,
    `periodic_empty`, `scs_components`, the ten `scs_*_v39_explicit`,
    `scs_v39_explicit`, `scs_unadorned`, `dsv_J_empty`,
    `LENGTH_s_init_list`, `FZIOTEF_REFL`, `FZIOTEF_TRANS`, `scs_inj`,
    `scs_3T1`) are PROVED here.  Every `*_concl` item keeps a `sorry` body:
    they are the chapter's contract registry (DISCHARGES convention — a later
    wave proves them and the `sorry` disappears). `JKQEWGV1_concl` was the
    first in-file discharge (2026-11-13, direct curvature kit `jkqw1_*`).
  - The six JEJTVGB items and `JEJTVGB_concl`/`JEJTVGB_assume_v39` are term
    bindings in HOL (`let X_concl = `stmt``, resp. `new_definition` of the
    conjunction), and are referenced as PROPOSITIONS by `ZITHLQN_concl` /
    `EAPGLE_concl`; they are therefore carried as Prop-valued defs (statement
    registry, no proof claimed).  All other `*_concl` items are sorry'd
    theorems.
  - HOL term-level lets that are re-declared later (`scs_6T1`..`scs_3T7` at
    appendix.hl:511-603, `ear_cs`, `terminal_tri_5405130650`, the tuple
    pattern `scs_data`) are skipped; only the `new_definition` versions are
    ported.  `scs_3T6'`/`scs_4M3'`..`scs_4M6'` keep their primed names.
  - Source typos kept or fixed: `is_scs_v39` carries `periodic ... str` twice
    (verbatim); VPWSHTO's duplicated `u1 IN ...` conjunct kept; AURSIPD's free
    `vv` is bound as `v` (fixed).  `mk_planar` is identified with this file's
    `mk_planar2` (same argument shape at the EYYPQDW2/3 call sites); function
    level `re_eqvl` in TBRMXRZ1 is rendered pointwise via `reEqvl`
    (PackingAuto18).
  - `Kepler.Text.LocalAnchors` (bridge lane) deliberately does NOT import this
    file; the canonical `cstab`/`scsBasicV39`/`scsDiag` live here per the
    anchor notes there.

DISCHARGES: nothing yet (this file IS the contract registry).
-/

import Kepler.Geom.Aff
import Kepler.Geom.Coplanar
import Kepler.Geom.LuneVolume
import Kepler.Text.Fan
import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto18
import Kepler.Text.SphereKit
import Kepler.Statement
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

-- 4.36: `Set` is a structure, so `s x` no longer elaborates (no `CoeFun (Set α) …`).
-- Restore the 4.32 application reading file-locally.
private instance instCoeFunSet436 (α : Type*) : CoeFun (Set α) (fun _ => α → Prop) := ⟨Set.Mem⟩

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Local-fan primitives quoted by the appendix conclusions
(localization.hl:66-131; `local_fan`'s FAN/face/`dih2k` content over
`hypermapOfFan`, with `has_orders`/`dih2k` ported below) -/

/-- HOL `EE` (localization.hl:38): the neighbours of `v` along `S`. -/
def ee (v : V3) (S : Set (Set V3)) : Set V3 := {w | {v, w} ∈ S}

/-- HOL `azim_in_fan (v,w) E` (localization.hl:74): the fan azimuth at the
dart, `2*pi` when the vertex is 1-valent; `azim_cycle (EE v E) (vec 0) v w`
is the fan successor `sigmaFan 0 univ E v w`. -/
noncomputable def azimInFan (e : V3 × V3) (E : Set (Set V3)) : ℝ :=
  if 1 < (ee e.1 E).ncard then azim 0 e.1 e.2 (sigmaFan 0 Set.univ E e.1 e.2)
  else 2 * Real.pi

/-- HOL `rho_node1 FF v = (@w. (v,w) IN FF)` (localization.hl:115). -/
noncomputable def rhoNode1 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon (fun w => (v, w) ∈ FF)

/-- HOL `ivs_rho_node1 FF v = (@a. (a,v) IN FF)` (localization.hl:117). -/
noncomputable def ivsRhoNode1 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon (fun a => (a, v) ∈ FF)

/-- HOL `interior_angle1 x FF v` (localization.hl:119). -/
noncomputable def interiorAngle1 (x : V3) (FF : Set (V3 × V3)) (v : V3) : ℝ :=
  azim x v (rhoNode1 FF v) (ivsRhoNode1 FF v)

/-- HOL `sol_local E f` (localization.hl:122); `sum` <-> `setSum`
(PackingAuto2:124, `0` on infinite sets, as in HOL Light). -/
noncomputable def solLocal (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  2 * Real.pi + setSum f (fun e => azimInFan e E - Real.pi)

/-- HOL `circular V E` (localization.hl:107). -/
def Circular (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u : V3, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

/-- HOL `generic V E` (localization.hl:103). -/
def Generic (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u : V3, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

/-- HOL `lunar (v,w) V E` (localization.hl:111). -/
def Lunar (v w : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬Circular V E ∧ {v, w} ⊆ V ∧ v ≠ w ∧ Collinear ℝ ({0, v, w} : Set V3)

/-- HOL `deformation ff V (a,b)` (localization.hl:128). -/
def Deformation (f : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Ioo a b ∧ (∀ v ∈ V, ∀ r ∈ Ioo a b, ContinuousAt (f v) r) ∧
    ∀ v ∈ V, f v 0 = v

/-- HOL `has_orders f k` (localization.hl:20): the iterates below `k` are
nontrivial and the `k`-th is the identity.  `ITER i f = I` on functions ↦
`(f ^ i : Equiv.Perm α) = 1` (Hypermap.lean encoding note). -/
def HasOrders {α : Type*} (f : Equiv.Perm α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → f ^ i ≠ 1) ∧ f ^ k = 1

/-- HOL `dih2k H k` (localization.hl:30): `CARD (dart H) = 2*k`, every dart's
face `S = face H x` satisfies `dart H = S UNION IMAGE (node_map H) S`, and
face/edge/node maps have orders `k`/`2`/`2`.  `face H x = orbit_map
(face_map H) x` ↦ `orbitMap H.faceMap x`; `dart H` ↦ `H.darts`. -/
def Dih2k {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ d ∈ H.darts, orbitMap H.faceMap d ∪ H.nodeMap '' orbitMap H.faceMap d =
      (H.darts : Set α)) ∧
    HasOrders H.faceMap k ∧ HasOrders H.edgeMap 2 ∧ HasOrders H.nodeMap 2

/-- HOL `local_fan (V,E,FF)` (WRGCVDR.hl:144 = localization.hl:66): `FAN
(vec 0,V,E)`, `FF` a hypermap face (`?x. x IN dart H /\ FF = face H x`) and
`dih2k H (CARD FF)` at `H = hypermap (HYP (vec 0,V,E))`.  Ported over the
fan chapter's dart-layer hypermap `hypermapOfFan 0 V E` (Fan.lean), whose
darts are `dart1OfFan V E`: on a fan the `HYP` kit's isolated-vertex
`self_pairs` are absent and its `azim_cycle` maps coincide with the
`sigmaFan` maps, so the face/`dih2k` content lands verbatim; the residual
`HYP`-layer bookkeeping is tracked by downstream obligations.  The lf-alpha
conjunction `∀ u ∈ V, (ee u E).ncard = 2` (no isolated vertices /
2-regular, HOL `LOFA_IMP_EE_TWO_ELMS`) is appended at the innermost `∧`,
so `hfan.1`/`hfan.1.1` projections and the two-level `∃` shape are
preserved (`ConvexLocalFan` below inherits it verbatim). -/
def LocalFan (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ hfan : FAN 0 V E,
    ∃ x ∈ (hypermapOfFan 0 V E hfan).darts,
      FF = orbitMap (hypermapOfFan 0 V E hfan).faceMap x ∧
        Dih2k (hypermapOfFan 0 V E hfan) FF.ncard ∧
        ∀ u ∈ V, (ee u E).ncard = 2

/-- HOL `wedge_in_fan_ge (v,w) E` (localization.hl:88). -/
noncomputable def wedgeInFanGe (e : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (ee e.1 E).ncard then wedgeGe 0 e.1 e.2 (sigmaFan 0 Set.univ E e.1 e.2)
  else Set.univ

/-- HOL `convex_local_fan (V,E,FF)` (localization.hl:92). -/
def ConvexLocalFan (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  LocalFan V E FF ∧ ∀ x ∈ FF, azimInFan x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe x E

/-! ## Shared constants and tau kit (appendix.hl:75-140) -/

/-- HOL `rho_fun` (appendix.hl:80). -/
noncomputable def rhoFun (y : ℝ) : ℝ :=
  1 + (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2)

/-- HOL `Sphere.rho` (sphere.hl; used by `rho_rho_fun`). Local copy for import
hygiene — merge note: prefer a shared Sphere lane copy if one lands. -/
noncomputable def rho (y : ℝ) : ℝ := 1 + (y - 2) * (sol0 / Real.pi) / (2 * h0 - 2)

/-- HOL `rho_rho_fun` (appendix.hl:82): `rho_fun` is `Sphere.rho`. -/
theorem rho_rho_fun (y : ℝ) : rhoFun y = rho y := by
  have h20 : (2:ℝ) * h0 - 2 ≠ 0 := by norm_num [h0]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold rhoFun rho
  field_simp [h20, hpi]

/-- HOL `arc1553_v39` (appendix.hl:75); `#15.53` is the exact literal
`1553/100` and `arclength` is `arcLength` (PackingAuto18:161). -/
noncomputable def arc1553V39 : ℝ := arcLength 2 2 (Real.sqrt 15.53)

/-- HOL `cstab` (appendix.hl:78) — canonical copy (LocalAnchors carries the
bridge alias `cstabAnchor`). -/
def cstab : ℝ := 3.01

/-- HOL `tgt` (appendix.hl:106). -/
def tgt : ℝ := 1.541

/-- HOL `d_tame` (appendix.hl:108). -/
def dTame (n : ℕ) : ℝ :=
  if n = 3 then 0 else
    if n = 4 then 0.206 else
      if n = 5 then 0.4819 else
        if n = 6 then 0.712 else tgt

set_option linter.unusedVariables false in
/-- HOL `tau_fun` (appendix.hl:96); the `V` argument is unused in the body
(verbatim arity kept). -/
noncomputable def tauFun (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun e => rhoFun (norm e.1) * azimInFan e E) -
    (Real.pi + sol0) * ((f.ncard - 2 : ℕ) : ℝ)

/-- HOL `tau3` (appendix.hl:98). -/
noncomputable def tau3 (v1 v2 v3 : V3) : ℝ :=
  rho (norm v1) * dihV 0 v1 v2 v3 + rho (norm v2) * dihV 0 v2 v3 v1 +
    rho (norm v3) * dihV 0 v3 v1 v2 - (Real.pi + sol0)

/-- HOL `torsor` (appendix.hl:102). -/
def Torsor {α : Type u} (s : Set α) (k : ℕ) (f : α → α) : Prop :=
  (∀ x ∈ s, f x ∈ s) ∧ (∀ x1 x2, x1 ∈ s → x2 ∈ s → f x1 = f x2 → x1 = x2) ∧
    (∀ i x, 0 < i → i < k → x ∈ s → f^[i] x ≠ x) ∧ (∀ x, x ∈ s → f^[k] x = x) ∧
    s.Finite ∧ Nat.card s = k

/-! ## The scs_v39 record lane (appendix.hl:199-260) -/

/-- HOL `periodic` (OXLZLEZ1.hl:59), universe-polymorphic so it also applies
to the predicate components `num->bool` of the scs record (Kepler.Text.periodic
covers only data types). -/
def Periodic {α : Sort u} (f : ℕ → α) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

/-- HOL `periodic2` (appendix.hl:349), universe-polymorphic. -/
def Periodic2 {α : Sort u} (f : ℕ → ℕ → α) (n : ℕ) : Prop :=
  ∀ i j, f (i + n) j = f i j ∧ f i (j + n) = f i j

/-- HOL `peropp` (appendix.hl:199). -/
def peropp {α : Sort u} (f : ℕ → α) (k : ℕ) (i : ℕ) : α := f (k - (i % k + 1))

/-- HOL `peropp2` (appendix.hl:201). -/
def peropp2 {α : Sort u} (f : ℕ → ℕ → α) (k i j : ℕ) : α :=
  f (k - (i % k + 1)) (k - (j % k + 1))

/-- HOL `peropp_periodic` (appendix.hl:203). -/
theorem peropp_periodic {α : Sort u} (f : ℕ → α) (k : ℕ) :
    Periodic (peropp f k) k := fun i => by
  simp [peropp, Nat.add_mod_right]

/-- HOL `scs_v39`: the 10-component system type (`new_type_definition` over
`(k,d,a,alpha,beta,b,J,lo,hi,str)`, appendix.hl:216-228) ported as a
structure; the accessors `scs_k_v39`..`scs_str_v39` are the projections
(`part*`/`drop*` collapse), so `scs_str_v39 = SND(drop3(drop3 ...))` is just
the last field. -/
structure ScsV39 where
  /-- `scs_k_v39` -/
  k : ℕ
  /-- `scs_d_v39` -/
  d : ℝ
  /-- `scs_a_v39` -/
  a : ℕ → ℕ → ℝ
  /-- `scs_am_v39` -/
  am : ℕ → ℕ → ℝ
  /-- `scs_bm_v39` -/
  bm : ℕ → ℕ → ℝ
  /-- `scs_b_v39` -/
  b : ℕ → ℕ → ℝ
  /-- `scs_J_v39` -/
  J : ℕ → ℕ → Prop
  /-- `scs_lo_v39` -/
  lo : ℕ → Prop
  /-- `scs_hi_v39` -/
  hi : ℕ → Prop
  /-- `scs_str_v39` -/
  str : ℕ → Prop
  deriving Inhabited

/-- HOL `scs_exists` (appendix.hl:216): carrier nonemptiness feeding
`new_type_definition`; manifest for a structure. -/
theorem scs_exists : Nonempty ScsV39 := ⟨default⟩

/-- HOL `scs_components` (appendix.hl:246). -/
theorem scs_components (s : ScsV39) :
    ScsV39.mk s.k s.d s.a s.am s.bm s.b s.J s.lo s.hi s.str = s := rfl

/-- HOL `scs_k_v39_explicit` (appendix.hl:261). -/
theorem scs_k_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).k = k := rfl

/-- HOL `scs_d_v39_explicit` (appendix.hl:269). -/
theorem scs_d_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).d = d := rfl

/-- HOL `scs_a_v39_explicit` (appendix.hl:277). -/
theorem scs_a_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).a = a := rfl

/-- HOL `scs_am_v39_explicit` (appendix.hl:285). -/
theorem scs_am_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).am = am := rfl

/-- HOL `scs_bm_v39_explicit` (appendix.hl:293). -/
theorem scs_bm_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).bm = bm := rfl

/-- HOL `scs_b_v39_explicit` (appendix.hl:301). -/
theorem scs_b_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).b = b := rfl

/-- HOL `scs_J_v39_explicit` (appendix.hl:309). -/
theorem scs_J_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).J = J := rfl

/-- HOL `scs_lo_v39_explicit` (appendix.hl:317). -/
theorem scs_lo_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).lo = lo := rfl

/-- HOL `scs_hi_v39_explicit` (appendix.hl:325). -/
theorem scs_hi_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).hi = hi := rfl

/-- HOL `scs_str_v39_explicit` (appendix.hl:333). -/
theorem scs_str_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).str = str := rfl

/-- HOL `scs_v39_explicit` (appendix.hl:341): the ten explicit lemmas,
conjoined (`end_itlist CONJ`). -/
theorem scs_v39_explicit (k : ℕ) (d : ℝ) (a am bm b : ℕ → ℕ → ℝ)
    (J : ℕ → ℕ → Prop) (lo hi str : ℕ → Prop) :
    (ScsV39.mk k d a am bm b J lo hi str).k = k ∧
    (ScsV39.mk k d a am bm b J lo hi str).d = d ∧
    (ScsV39.mk k d a am bm b J lo hi str).a = a ∧
    (ScsV39.mk k d a am bm b J lo hi str).am = am ∧
    (ScsV39.mk k d a am bm b J lo hi str).bm = bm ∧
    (ScsV39.mk k d a am bm b J lo hi str).b = b ∧
    (ScsV39.mk k d a am bm b J lo hi str).J = J ∧
    (ScsV39.mk k d a am bm b J lo hi str).lo = lo ∧
    (ScsV39.mk k d a am bm b J lo hi str).hi = hi ∧
    (ScsV39.mk k d a am bm b J lo hi str).str = str :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `periodic_empty` (appendix.hl:387). -/
theorem periodic_empty (n : ℕ) : Periodic (fun _ => False : ℕ → Prop) n := fun _ => rfl

/-- HOL `is_scs_v39` (appendix.hl:354; the duplicated `periodic ... str`
conjunct is verbatim from the source). -/
def isScsV39 (s : ScsV39) : Prop :=
  s.d < 0.9 ∧
  3 ≤ s.k ∧
  s.k ≤ 6 ∧
  Periodic s.lo s.k ∧
  Periodic s.hi s.k ∧
  Periodic s.str s.k ∧
  Periodic s.str s.k ∧
  Periodic2 s.a s.k ∧
  Periodic2 s.am s.k ∧
  Periodic2 s.bm s.k ∧
  Periodic2 s.b s.k ∧
  Periodic2 s.J s.k ∧
  (∀ i j, s.a i j = s.a j i ∧ s.am i j = s.am j i ∧
    s.bm i j = s.bm j i ∧ s.b i j = s.b j i ∧ s.J i j = s.J j i) ∧
  (∀ i j, s.a i j ≤ s.am i j ∧ s.am i j ≤ s.bm i j ∧ s.bm i j ≤ s.b i j) ∧
  (∀ i, s.a i i = 0) ∧
  (∀ i j, i < s.k ∧ j < s.k ∧ i ≠ j → 2 ≤ s.a i j) ∧
  (∀ i, s.k = 3 → s.b i (i + 1) < 4) ∧
  (∀ i, 3 < s.k → s.b i (i + 1) ≤ cstab) ∧
  (∀ i j, s.J i j → j % s.k = (i + 1) % s.k ∨ i % s.k = (j + 1) % s.k) ∧
  (∀ i j, s.J i j → s.a i j = Real.sqrt 8 ∧ s.b i j = cstab) ∧
  {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}.ncard + s.k ≤ 6

/-- HOL `unadorned_v39` (appendix.hl:384). -/
def unadornedV39 (s : ScsV39) : Prop :=
  s.lo = (fun _ => False : ℕ → Prop) ∧ s.hi = (fun _ => False : ℕ → Prop) ∧ s.str = (fun _ => False : ℕ → Prop) ∧
    s.a = s.am ∧ s.b = s.bm

/-- HOL `mk_unadorned_v39` (appendix.hl:448). -/
def mkUnadornedV39 (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) : ScsV39 :=
  ScsV39.mk k d a a b b (fun _ _ => False) (fun _ => False : ℕ → Prop) (fun _ => False : ℕ → Prop)
    (fun _ => False : ℕ → Prop)

/-- HOL `scs_unadorned` (appendix.hl:396). -/
theorem scs_unadorned (s : ScsV39) (h : isScsV39 s) :
    isScsV39 (mkUnadornedV39 s.k s.d s.a s.b) := by
  unfold isScsV39 at h
  obtain ⟨hd, hk1, hk2, -, -, -, -, hpa, -, -, hpb, -, hsym, hch, hdiag0, hdiag,
    hb3, hbc, -, -, hcard⟩ := h
  refine ⟨hd, hk1, hk2, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hpa, hpa,
    hpb, hpb, fun _ _ => ⟨rfl, rfl⟩,
    fun i j => ⟨(hsym i j).1, (hsym i j).1, (hsym i j).2.2.2.1, (hsym i j).2.2.2.1, rfl⟩,
    fun i j => ⟨le_refl _, (hch i j).1.trans ((hch i j).2.1.trans (hch i j).2.2),
      le_refl _⟩,
    hdiag0, hdiag, hb3, hbc, fun _ _ hj => hj.elim, fun _ _ hj => hj.elim, hcard⟩

/-- HOL `is_ear_v39` (appendix.hl:408). -/
def isEarV39 (s : ScsV39) : Prop :=
  isScsV39 s ∧ unadornedV39 s ∧ s.k = 3 ∧ s.d = 0.11 ∧ (∀ i, s.b i i = 0) ∧
  ∃ i, {j | j < 3 ∧ s.J j (j + 1)} = {i} ∧
    s.a i (i + 1) = Real.sqrt 8 ∧ s.b i (i + 1) = cstab ∧
    (∀ j, j < 3 ∧ j ≠ i → s.a j (j + 1) = 2 ∧ s.b j (j + 1) = 2 * h0)

/-- HOL `BBs_v39 s vv` (appendix.hl:418): the scs realisation predicate over
the tuple accessors (`IMAGE vv (:num)` <-> `Set.range vv`). -/
def BBsV39 (s : ScsV39) (vv : ℕ → V3) : Prop :=
  Set.range vv ⊆ ballAnnulus ∧
  Periodic vv s.k ∧
  (∀ i j, s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j) ∧
  (s.k ≤ 3 ∨ ConvexLocalFan (Set.range vv)
    (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))

/-- HOL `dsv_v39` (appendix.hl:427). -/
noncomputable def dsvV39 (s : ScsV39) (vv : ℕ → V3) : ℝ :=
  s.d + 0.1 * (if isEarV39 s then 1 else -1) *
    setSum {i | i < s.k ∧ s.J i (i + 1)}
      (fun i => cstab - dist (vv i) (vv (i + 1)))

/-- HOL `dsv_J_empty` (appendix.hl:431). -/
theorem dsv_J_empty (s : ScsV39) (vv : ℕ → V3) (hJ : s.J = fun _ _ => False) :
    dsvV39 s vv = s.d := by
  unfold dsvV39
  rw [hJ]
  simp [setSum]

/-- HOL `taustar_v39` (appendix.hl:441). -/
noncomputable def taustarV39 (s : ScsV39) (vv : ℕ → V3) : ℝ :=
  if s.k ≤ 3 then tau3 (vv 0) (vv 1) (vv 2) - dsvV39 s vv
  else
    tauFun (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) - dsvV39 s vv

/-- HOL `cs_adj` (appendix.hl:451). -/
def csAdj (k : ℕ) (a1 a2 : ℝ) (i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2

/-- HOL `psort` (appendix.hl:455). -/
def psort (k : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  let i := u.1 % k
  let j := u.2 % k
  if i ≤ j then (i, j) else (j, i)

/- Private psort/Periodic2 toolkit for this file's `*_concl` discharges
(scsStabDiagV39/restriction bookkeeping). -/
private theorem la1psort_cases {k i j x y : ℕ} (heq : psort k (i, j) = psort k (x, y)) :
    (i % k = x % k ∧ j % k = y % k) ∨ (i % k = y % k ∧ j % k = x % k) := by
  simp only [psort] at heq
  split at heq <;> split at heq <;>
    simp only [Prod.mk.injEq] at heq
  · exact Or.inl heq
  · exact Or.inr heq
  · exact Or.inr ⟨heq.2, heq.1⟩
  · exact Or.inl ⟨heq.2, heq.1⟩

private theorem la1psort_symm (k i j : ℕ) : psort k (i, j) = psort k (j, i) := by
  simp only [psort]
  by_cases h : i % k ≤ j % k
  · by_cases h2 : j % k ≤ i % k
    · rw [Nat.le_antisymm h h2]
    · simp [h, h2]
  · have h2 : j % k ≤ i % k := Nat.le_of_lt (by omega)
    simp [h, h2]

private theorem la1psort_add_left (k : ℕ) (i j : ℕ) :
    psort k (i + k, j) = psort k (i, j) := by
  have h : (i + k) % k = i % k := by
    rw [Nat.add_comm]
    exact Nat.add_mod_left k i
  simp only [psort, h]

private theorem la1periodic2_mod {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ}
    (h : Periodic2 f k) (i j : ℕ) : f i j = f (i % k) (j % k) := by
  have step1 : ∀ (n : ℕ) (x : ℕ), f (x + n * k) j = f x j := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        have he : x + (m + 1) * k = (x + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [he, (h (x + m * k) j).1]
        exact ih x
  have step2 : ∀ (n : ℕ) (x y : ℕ), f x (y + n * k) = f x y := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ m ih =>
        intro x y
        have he : y + (m + 1) * k = (y + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [he, (h x (y + m * k)).2]
        exact ih x y
  have main1 : ∀ x : ℕ, f x j = f (x % k) j := by
    intro x
    have hx := step1 (x / k) (x % k)
    rw [Nat.mul_comm, Nat.mod_add_div] at hx
    exact hx
  have main2 : ∀ (x y : ℕ), f x y = f x (y % k) := by
    intro x y
    have hy := step2 (y / k) x (y % k)
    rw [Nat.mul_comm, Nat.mod_add_div] at hy
    exact hy
  rw [main1 i, main2]

private theorem la1periodic_mul {α : Sort u} {f : ℕ → α} {k : ℕ} (h : Periodic f k) :
    ∀ n x, f (x + n * k) = f x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ m ih =>
      intro x
      have he : x + (m + 1) * k = (x + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [he, h]
      exact ih x

private theorem la1periodic_mod {α : Sort u} {f : ℕ → α} {k : ℕ} (h : Periodic f k)
    (x : ℕ) : f x = f (x % k) := by
  have hx := la1periodic_mul h (x / k) (x % k)
  have he : x % k + x / k * k = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x k
  rw [he] at hx
  exact hx

/-- HOL `ASSOCD_v39` (appendix.hl:465; list recursion). Data-typed (`Type`):
the Prop-valued `J` list uses (appendix.hl:641/650 term-lets) are skipped. -/
noncomputable def assocdV39 {β : Type u} (a : ℕ × ℕ) : List ((ℕ × ℕ) × β) → β → β
  | [], d => d
  | h :: t, d => if a = h.1 then h.2 else assocdV39 a t d

/-- HOL `funlist_v39` (appendix.hl:469; `&0` diagonal). -/
noncomputable def funlistV39 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else assocdV39 (psort k (i, j)) (data.map (fun p => (psort k p.1, p.2))) d

/-- HOL `funlistA_v39` (appendix.hl:474; diagonal carried). Data-typed:
the `bool`-valued `J` list uses are skipped term-lets. -/
noncomputable def funlistAV39 {A : Type u} (data : List ((ℕ × ℕ) × A)) (diag : A) (dflt : A)
    (k i j : ℕ) : A :=
  if i % k = j % k then diag
  else assocdV39 (psort k (i, j)) (data.map (fun p => (psort k p.1, p.2))) dflt

/-- HOL `override` (appendix.hl:479). -/
noncomputable def override (a : ℕ → ℕ → ℝ) (k : ℕ) (u : ℕ × ℕ) (d : ℝ) (i j : ℕ) : ℝ :=
  if psort k u = psort k (i, j) then d else a i j

/-- HOL `s_init_list_v39` (appendix.hl:484): the eight initial systems
(`upperbd = &6`, `a_pro` inlined as `aPro`). -/
noncomputable def sInitListV39 : List ScsV39 :=
  let upperbd : ℝ := 6
  let aPro : ℕ → ℝ → ℝ → ℝ → ℕ → ℕ → ℝ := fun k p a1 a2 i j =>
    if i % k = j % k then 0
    else if ({i % k, j % k} : Set ℕ) = {0, 1} then p
    else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2
  [ mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) upperbd),
    mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) upperbd),
    mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) upperbd),
    mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) upperbd),
    mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) upperbd),
    mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) upperbd),
    mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) upperbd),
    mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) upperbd)]

/-- HOL `LENGTH_s_init_list` (appendix.hl:500). -/
theorem LENGTH_s_init_list : sInitListV39.length = 8 := rfl

/-! ## JEJTVGB registry (appendix.hl:116-195)

The six statements and their `list_mk_conj` are TERM bindings in HOL
(`let X_concl = `stmt``) and `JEJTVGB_assume_v39` is the `new_definition` of
the conjunction; `ZITHLQN_concl`/`EAPGLE_concl` reference it as a PROPOSITION.
They are therefore carried as Prop-valued defs; the discharging theorems of a
later wave will take these names. -/

/-- HOL `JEJTVGB_std_concl` (appendix.hl:116). -/
def JEJTVGB_std_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    4 ≤ V.ncard → V.ncard ≤ 6 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    dTame V.ncard ≤ tauFun V E FF

/-- HOL `JEJTVGB_std3_concl` (appendix.hl:126). -/
def JEJTVGB_std3_concl : Prop :=
  ∀ v1 v2 v3 : V3, 2 ≤ norm v1 → 2 ≤ norm v2 → 2 ≤ norm v3 →
    norm v1 ≤ 2 * h0 → norm v2 ≤ 2 * h0 → norm v3 ≤ 2 * h0 →
    2 ≤ dist v1 v2 → 2 ≤ dist v1 v3 → 2 ≤ dist v2 v3 →
    dist v1 v2 ≤ 2 * h0 → dist v1 v3 ≤ 2 * h0 → dist v2 v3 ≤ 2 * h0 →
    0 ≤ tau3 v1 v2 v3

/-- HOL `JEJTVGB_pent_diag_concl` (appendix.hl:142). -/
def JEJTVGB_pent_diag_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 5 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E →
      Real.sqrt 8 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.616 ≤ tauFun V E FF

/-- HOL `JEJTVGB_pent_pro_concl` (appendix.hl:152). -/
def JEJTVGB_pent_pro_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 5 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
    (∃ v0 w0 : V3, (∀ v w : V3, {v, w} ∈ E → {v, w} ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧ {v0, w0} ∈ E ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    0.616 ≤ tauFun V E FF

/-- HOL `JEJTVGB_quad_pro_concl` (appendix.hl:166). -/
def JEJTVGB_quad_pro_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 4 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E →
      Real.sqrt 8 ≤ dist v w) →
    (∃ v0 w0 : V3, (∀ v w : V3, {v, w} ∈ E → {v, w} ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧ {v0, w0} ∈ E ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    0.477 ≤ tauFun V E FF

/-- HOL `JEJTVGB_quad_diag_concl` (appendix.hl:180; `0.467` is the 2013-06-03
correction). -/
def JEJTVGB_quad_diag_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 4 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 3 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.467 ≤ tauFun V E FF

/-- HOL `JEJTVGB_concl` (appendix.hl:190): `list_mk_conj` of the six items
above, in source order. -/
def JEJTVGB_concl : Prop :=
  JEJTVGB_std_concl ∧ JEJTVGB_std3_concl ∧ JEJTVGB_pent_diag_concl ∧
    JEJTVGB_pent_pro_concl ∧ JEJTVGB_quad_pro_concl ∧ JEJTVGB_quad_diag_concl

/-- HOL `JEJTVGB_assume_v39` (appendix.hl:195): `new_definition` of the
JEJTVGB conjunction. -/
def JEJTVGB_assume_v39 : Prop := JEJTVGB_concl

/-- HOL `ZITHLQN_concl` (appendix.hl:652). Proof pending (later wave). -/
theorem ZITHLQN_concl :
    (∀ s ∈ sInitListV39, ∀ vv : ℕ → V3, BBsV39 s vv → 0 ≤ taustarV39 s vv) →
    JEJTVGB_assume_v39 := by
  sorry

/-- HOL `min_num`: the least element of a set of naturals (`LEAST`; junk on
`∅`, rendered via choice). -/
noncomputable def minNum (S : Set ℕ) : ℕ :=
  Classical.epsilon (fun n => n ∈ S ∧ ∀ m ∈ S, n ≤ m)

/-- `minNum` spec: on a nonempty set the choice lands on an attained minimum
(well-ordering). -/
private theorem la1minNum_spec (S : Set ℕ) (hne : S.Nonempty) :
    minNum S ∈ S ∧ ∀ m ∈ S, minNum S ≤ m := by
  have hex : ∃ n : ℕ, n ∈ S ∧ ∀ m ∈ S, n ≤ m :=
    ⟨sInf S, Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
  exact Classical.epsilon_spec hex

/-- HOL `BBprime_v39` (appendix.hl:656). -/
def BBprimeV39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | BBsV39 s vv ∧ (∀ ww, BBsV39 s ww → taustarV39 s vv ≤ taustarV39 s ww) ∧
    taustarV39 s vv < 0}

/-- HOL `BBindex_v39` (appendix.hl:659). -/
noncomputable def BBindexV39 (s : ScsV39) (vv : ℕ → V3) : ℕ :=
  {i | i < s.k ∧ s.a i (i + 1) = dist (vv i) (vv (i + 1))}.ncard

/-- HOL `BBindex_min_v39` (appendix.hl:662). -/
noncomputable def BBindexMinV39 (s : ScsV39) : ℕ :=
  minNum (BBindexV39 s '' BBprimeV39 s)

/-- HOL `BBprime2_v39` (appendix.hl:665). -/
def BBprime2V39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | vv ∈ BBprimeV39 s ∧ BBindexV39 s vv = BBindexMinV39 s}

/-- HOL `MMs_v39` (appendix.hl:668). -/
def MMsV39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | vv ∈ BBprime2V39 s ∧
    (∀ i, s.str i → azim 0 (vv i) (vv (i + 1)) (vv (i + (s.k - 1))) = Real.pi) ∧
    (∀ i, s.lo i → norm (vv i) = 2) ∧
    (∀ i, s.hi i → norm (vv i) = 2 * h0) ∧
    (∀ i j, s.am i j ≤ dist (vv i) (vv j)) ∧
    (∀ i j, dist (vv i) (vv j) ≤ s.bm i j)}

/-- `BBindex_min` is dominated by every `BBprime` index. -/
private theorem la1bbindexMin_le (s : ScsV39) {v : ℕ → V3} (hv : v ∈ BBprimeV39 s) :
    BBindexMinV39 s ≤ BBindexV39 s v := by
  have himg : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s v, v, hv, rfl⟩
  exact (la1minNum_spec _ himg).2 _ ⟨v, hv, rfl⟩

/-- `BBindex_min` is attained (at a `BBprime` member). -/
private theorem la1bbindexMin_attained (s : ScsV39) (z : ℕ → V3)
    (hz : z ∈ BBprimeV39 s) : ∃ w, w ∈ BBprimeV39 s ∧ BBindexV39 s w = BBindexMinV39 s := by
  have himg : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s z, z, hz, rfl⟩
  obtain ⟨hmin, -⟩ := la1minNum_spec _ himg
  obtain ⟨w, hw, hwval⟩ := hmin
  exact ⟨w, hw, hwval⟩

/-- Two `BBprime` members have equal `taustar` (mutual domination). -/
private theorem la1bbprime_taustar_eq {s : ScsV39} {v w : ℕ → V3}
    (hv : v ∈ BBprimeV39 s) (hw : w ∈ BBprimeV39 s) : taustarV39 s v = taustarV39 s w :=
  le_antisymm (hv.2.1 w hw.1) (hw.2.1 v hv.1)

/-- HOL `unadorned_MMs_concl` (appendix.hl:676). Discharged 2026-09-30
(LocalAuto1 lane): unadorned kills the str/lo/hi clauses and identifies the
am/bm clauses with the BBs bounds. -/
theorem unadorned_MMs_concl :
    ∀ s : ScsV39, unadornedV39 s → MMsV39 s = BBprime2V39 s := by
  intro s ⟨hlo, hhi, hstr, ham, hbm⟩
  ext vv
  simp only [MMsV39, BBprime2V39, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb2, -, -, -, -, -⟩
    exact hb2
  · rintro ⟨⟨hBB, hmin, hneg⟩, hidx⟩
    refine ⟨⟨⟨hBB, hmin, hneg⟩, hidx⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hstr] at hi
      exact hi.elim
    · intro i hi
      rw [hlo] at hi
      exact hi.elim
    · intro i hi
      rw [hhi] at hi
      exact hi.elim
    · intro i j
      exact ham ▸ (hBB.2.2.1 i j).1
    · intro i j
      exact hbm ▸ (hBB.2.2.1 i j).2

/-- HOL `XWITCCN_concl` (appendix.hl:679). Proof pending. -/
theorem XWITCCN_concl : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅ := by
  sorry

/-- HOL `XWITCCN2_concl` (appendix.hl:682). Proof pending. -/
theorem XWITCCN2_concl : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprime2V39 s ≠ ∅ := by
  sorry

/-- HOL `AYQJTMD_concl` (appendix.hl:685). Proof pending. -/
theorem AYQJTMD_concl : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → MMsV39 s ≠ ∅ := by
  sorry

/-- HOL `EAPGLE_concl` (appendix.hl:688). Proof pending. -/
theorem EAPGLE_concl :
    (∀ s ∈ sInitListV39, MMsV39 s = ∅) → JEJTVGB_assume_v39 := by
  sorry

/-- HOL `scs_M` (appendix.hl:875). -/
def scsM (s : ScsV39) : Set ℕ :=
  {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}

/-- HOL `scs_basic_v39` (appendix.hl:834; the `scs_basic` new_definition). -/
def scsBasicV39 (s : ScsV39) : Prop :=
  unadornedV39 s ∧ ∀ i j, s.J i j = False

/-- HOL `scs_inj` (appendix.hl:837). -/
theorem scs_inj (s s' : ScsV39) (h1 : scsBasicV39 s) (h1' : scsBasicV39 s')
    (hd : s.d = s'.d) (hk : s.k = s'.k) (ha : s.a = s'.a) (hb : s.b = s'.b) :
    s = s' := by
  obtain ⟨hu, hJ⟩ := h1
  obtain ⟨hlo, hhi, hstr, ham, hbm⟩ := hu
  obtain ⟨hu', hJ'⟩ := h1'
  obtain ⟨hlo', hhi', hstr', ham', hbm'⟩ := hu'
  have hJeq : ∀ i j, s.J i j = False := hJ
  have hJeq' : ∀ i j, s'.J i j = False := hJ'
  have e : s = ScsV39.mk s.k s.d s.a s.am s.bm s.b s.J s.lo s.hi s.str := rfl
  have e' : s' = ScsV39.mk s'.k s'.d s'.a s'.am s'.bm s'.b s'.J s'.lo s'.hi s'.str := rfl
  rw [e, e', ScsV39.mk.injEq]
  refine ⟨hk, hd, ha, ?_, ?_, hb, ?_, ?_, ?_, ?_⟩
  · exact ham.symm.trans (ha.trans ham')
  · exact hbm.symm.trans (hb.trans hbm')
  · exact funext fun i => funext fun j => (hJeq i j).trans (hJeq' i j).symm
  · exact hlo.trans hlo'.symm
  · exact hhi.trans hhi'.symm
  · exact hstr.trans hstr'.symm

/-! ## Arrow / slice / restriction toolkit (appendix.hl:704-833) -/

/-- HOL `scs_generic` (appendix.hl:821). -/
def scsGeneric (v : ℕ → V3) : Prop :=
  Generic (Set.range v) (Set.range fun i => {v i, v (i + 1)})

/-- HOL `scs_is_str` (appendix.hl:825). -/
def scsIsStr (s : ScsV39) (vv : ℕ → V3) (i : ℕ) : Prop :=
  azim 0 (vv i) (vv (i + 1)) (vv (i + (s.k - 1))) = Real.pi

/-- HOL `scs_arrow_v39` (appendix.hl:804). -/
def scsArrowV39 (S1 S2 : Set ScsV39) : Prop :=
  (∀ s ∈ S2, isScsV39 s) ∧
    ((∀ s ∈ S1, MMsV39 s = ∅) ∨ ∃ s ∈ S2, MMsV39 s ≠ ∅)

/-- HOL `scs_diag` (appendix.hl:769). -/
def scsDiag (k i j : ℕ) : Prop :=
  ¬(i % k = j % k) ∧ ¬((i + 1) % k = j % k) ∧ ¬(i % k = (j + 1) % k)

/-- A diagonal pair never lands in the psort-class of an adjacent pair
(`x, x+1`); key step for the neighbour-preservation of `scsStabDiagV39`. -/
private theorem la1psort_diag (k : ℕ) {i j x : ℕ} (hd : scsDiag k i j)
    (heq : psort k (i, j) = psort k (x, x + 1)) : False := by
  obtain hc | hc := la1psort_cases heq
  · refine hd.2.1 ?_
    rw [← Nat.mod_add_mod i k 1, hc.1, hc.2]
    exact Nat.mod_add_mod x k 1
  · refine hd.2.2 ?_
    rw [← Nat.mod_add_mod j k 1, hc.1, hc.2]
    exact (Nat.mod_add_mod x k 1).symm

/-- `csAdj 6 a1 a2` is constant on a `psort`-class of a diagonal pair
(`scsDiag`): the class never lands on the 0/adjacent slots, so the value is
the far constant `a2` throughout the class. -/
private theorem la1csAdj_diag6 {a1 a2 : ℝ} {i j x y : ℕ}
    (hxy : (x % 6 = i % 6 ∧ y % 6 = j % 6) ∨ (x % 6 = j % 6 ∧ y % 6 = i % 6))
    (hd : scsDiag 6 i j) : csAdj 6 a1 a2 x y = a2 := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [csAdj, h1, h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl
  · simp only [csAdj, h1, h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl

/-- HOL `scs_stab_diag_v39` (appendix.hl:828). -/
noncomputable def scsStabDiagV39 (s : ScsV39) (i j : ℕ) : ScsV39 :=
  let k := s.k
  let b' : ℕ → ℕ → ℝ := fun i' j' =>
    if psort k (i, j) = psort k (i', j') then cstab else s.b i' j'
  mkUnadornedV39 k s.d s.a b'

/-- HOL `scs_half_slice_v39` (appendix.hl:776). -/
noncomputable def scsHalfSliceV39 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop) :
    ScsV39 :=
  let p' := p % s.k
  let k' := (q + 1 + (s.k - p')) % s.k
  let mod2 : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun f j j' => f (j % k' + p') (j' % k' + p')
  let mod2b : (ℕ → ℕ → Prop) → ℕ → ℕ → Prop := fun f j j' =>
    f (j % k' + p') (j' % k' + p')
  let a1 : ℕ → ℕ → ℝ := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then s.am p q
    else mod2 s.a i'' j''
  let b1 : ℕ → ℕ → ℝ := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then s.bm p q
    else mod2 s.b i'' j''
  let J : ℕ → ℕ → Prop := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then mkj
    else mod2b s.J i'' j''
  ScsV39.mk k' d' a1 a1 b1 b1 J (fun _ => False) (fun _ => False)
    (fun _ => False)

/-- HOL `scs_slice_v39` (appendix.hl:788). -/
noncomputable def scsSliceV39 (s : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop) :
    ScsV39 × ScsV39 :=
  (scsHalfSliceV39 s p q d' mkj, scsHalfSliceV39 s q p d'' mkj)

/-- HOL `is_scs_slice_v39` (appendix.hl:792). -/
noncomputable def isScsSliceV39 (s s' s'' : ScsV39) (p q : ℕ) : Prop :=
  let d' := s'.d
  let d'' := s''.d
  let mkj := s'.J 0 (s'.k - 1)
  (s', s'') = scsSliceV39 s p q d' d'' mkj ∧ d' < 0.9 ∧ d'' < 0.9 ∧
    s.d ≤ d' + d'' ∧ s.bm p q < 4 ∧ (s.k = 4 ∨ s.bm p q ≤ cstab) ∧
    (mkj → (isEarV39 s' ∨ isEarV39 s''))

/-- HOL `scs_prop_equ_v39` (appendix.hl:755). -/
def scsPropEquV39 (s : ScsV39) (i : ℕ) : ScsV39 :=
  ScsV39.mk s.k s.d (fun j j' => s.a (i + j) (i + j'))
    (fun j j' => s.am (i + j) (i + j')) (fun j j' => s.bm (i + j) (i + j'))
    (fun j j' => s.b (i + j) (i + j')) (fun j j' => s.J (i + j) (i + j'))
    (fun j => s.lo (i + j)) (fun j => s.hi (i + j)) (fun j => s.str (i + j))

/-- HOL `scs_opp_v39` (appendix.hl:763). -/
def scsOppV39 (s : ScsV39) : ScsV39 :=
  let k := s.k
  ScsV39.mk s.k s.d (peropp2 s.a k) (peropp2 s.am k) (peropp2 s.bm k) (peropp2 s.b k)
    (peropp2 s.J k) (peropp s.lo k) (peropp s.hi k) (peropp s.str k)

/-- HOL `transfer_v39` (appendix.hl:744). -/
def transferV39 (s t : ScsV39) : Prop :=
  (isEarV39 s → s = t) ∧ isScsV39 t ∧ unadornedV39 t ∧ s.d ≤ t.d ∧ t.k = s.k ∧
    (∀ i j, t.a i j ≤ s.a i j) ∧ (∀ i j, s.b i j ≤ t.b i j) ∧
    (∀ i j, t.J i j → s.J i j)

/-- HOL `restriction_typ1_v39` (appendix.hl:716). -/
def restrictionTyp1V39 (s : ScsV39) : ScsV39 :=
  ScsV39.mk s.k s.d s.a s.am s.bm s.bm s.J s.lo s.hi s.str

/-- HOL `restriction_typ2_v39` (appendix.hl:719). -/
def restrictionTyp2V39 (s : ScsV39) : ScsV39 :=
  ScsV39.mk s.k s.d s.am s.am s.am s.am s.J s.lo s.hi s.str

/-- HOL `restriction_cs1_v39` (appendix.hl:723). -/
noncomputable def restrictionCs1V39 (s : ScsV39) (p q : ℕ) (c : ℝ) : ScsV39 :=
  let b1 := override s.b s.k (p, q) c
  let bm := if c < s.bm p q then override s.bm s.k (p, q) c else s.bm
  ScsV39.mk s.k s.d s.a s.am bm b1 s.J s.lo s.hi s.str

/-- HOL `restriction_cs2_v39` (appendix.hl:730). -/
noncomputable def restrictionCs2V39 (s : ScsV39) (p q : ℕ) (c : ℝ) : ScsV39 :=
  let a1 := override s.a s.k (p, q) c
  let am := if s.am p q < c then override s.am s.k (p, q) c else s.am
  ScsV39.mk s.k s.d a1 am s.bm s.b s.J s.lo s.hi s.str

/-- HOL `subdiv_v39` (appendix.hl:737). -/
noncomputable def subdivV39 (s : ScsV39) (p q : ℕ) (c : ℝ) : List ScsV39 :=
  if c ≤ s.a p q then [s]
  else if c ≤ s.am p q then [restrictionCs2V39 s p q c]
  else if c < s.bm p q then [restrictionCs1V39 s p q c, restrictionCs2V39 s p q c]
  else if c < s.b p q then [restrictionCs1V39 s p q c] else [s]

/-- HOL `xrr` (appendix.hl:809). -/
noncomputable def xrr (y1 y2 y6 : ℝ) : ℝ :=
  8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))

/-- HOL `scs_basic3` (appendix.hl:811). -/
noncomputable def scsBasic3 (d a01 b01 a02 b02 a12 b12 : ℝ) : ScsV39 :=
  let a := funlistV39 [((0, 1), a01), ((0, 2), a02), ((1, 2), a12)] 0 3
  let b := funlistV39 [((0, 1), b01), ((0, 2), b02), ((1, 2), b12)] 0 3
  mkUnadornedV39 3 d a b

/-- HOL `scs_basic4` (appendix.hl:816). -/
noncomputable def scsBasic4 (d a01 b01 a02 b02 a03 b03 a12 b12 a13 b13 a23 b23 : ℝ) :
    ScsV39 :=
  let a := funlistV39 [((0, 1), a01), ((0, 2), a02), ((0, 3), a03), ((1, 2), a12),
      ((1, 3), a13), ((2, 3), a23)] 0 4
  let b := funlistV39 [((0, 1), b01), ((0, 2), b02), ((0, 3), b03), ((1, 2), b12),
      ((1, 3), b13), ((2, 3), b23)] 0 4
  mkUnadornedV39 4 d a b

/- `deltaX4`/`deltaX5` (HOL `delta_x4`/`delta_x5`, sphere.hl:110 / Nonlin_def.hl:435)
are canonical in `Kepler.Text.SphereKit` (imported above; `deltaX5` there is the
corrected 6-term body — DEDUP 2026-09-17, local copies removed to fix the
co-import clash). `mkSimplex1` below resolves against the canonical defs. -/

/-- HOL `mk_simplex1` (appendix.hl:862); `cross` <-> `cross3`
(PackingAuto18:86), `%` <-> `•`. BODY-FIX 2026-09-17: the `d5` coefficient
now picks up the corrected `deltaX5` (was the 4-term mis-port), so this
def's value has changed; the body is unchanged. -/
noncomputable def mkSimplex1 (v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ) : V3 :=
  let uinv := 1 / upsX x1 x2 x6
  let d := deltaX x1 x2 x3 x4 x5 x6
  let d5 := deltaX5 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4 x1 x2 x3 x4 x5 x6
  let vcross := cross3 (v1 - v0) (v2 - v0)
  v0 + uinv • ((2 * Real.sqrt d) • vcross + d5 • (v1 - v0) + d4 • (v2 - v0))

/-- HOL `mk_planar2` (appendix.hl:870); flyspeck `mk_planar` is identified
with this def at the EYYPQDW2/EYYPQDW3 call sites (same argument shape). -/
noncomputable def mkPlanar2 (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ) : V3 :=
  let vcross := cross3 (v1 - v0) (cross3 (v1 - v0) (v2 - v0))
  v0 + ((x1 + x3 - x5) / (2 * x1)) • (v1 - v0) +
    ((s / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) • vcross

/-! ## Localized `IneqClosureDefs` vocabulary (T0, 2026-11-03)

The 109 `Main_estimate` statements below need a handful of defs that live in
`Kepler.Text.IneqClosureDefs`.  That module cannot be imported here: the Text
root union (`LocalBridge` + `PackingAuto22`) already contains
`Kepler.Text.sqrt3` from `PackingAuto22`, and `IneqClosureDefs` carries a
second `sqrt3` twin, so importing both fails with
`environment already contains 'Kepler.Text.sqrt3'`.  The needed bodies are
therefore copied verbatim (HOL anchors kept) under the `_t11` suffix; this
file stays at **zero new imports**.  Transitive ICD references (`matan`,
`node2Y`) are localized as well. -/

/-- HOL `matan` (sphere.hl:728-731). -/
noncomputable def matan_t11 (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if x > 0 then Real.arctan (Real.sqrt x) / Real.sqrt x
  else Real.log ((1 + Real.sqrt (-x)) / (1 - Real.sqrt (-x))) /
    (2 * Real.sqrt (-x))

/-- HOL `rotate2` (sphere.hl:654-655). -/
def rotate2_t11 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x2 x3 x1 x5 x6 x4

/-- HOL `rotate3` (sphere.hl:657-658). -/
def rotate3_t11 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x3 x1 x2 x6 x4 x5

/-- HOL `dih_x_div_sqrtdelta_posbranch` (nonlin_def.hl:138-142). -/
noncomputable def dihXDivSqrtdeltaPosbranch_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let dX4 := deltaX4 x1 x2 x3 x4 x5 x6
  let d := deltaX x1 x2 x3 x4 x5 x6
  (Real.sqrt (4 * x1) / dX4) * matan_t11 (4 * x1 * d / dX4 ^ 2)

/-- HOL `delta4_squared_x` (sphere.hl:835-836). -/
noncomputable def delta4SquaredX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  deltaX4 x1 x2 x3 x4 x5 x6 ^ 2

/-- HOL `tame_table_d` (sphere.hl:803-805). -/
def tameTableD_t11 (r s : ℕ) : ℝ :=
  if r + 2 * s > 3 then
    0.103 * (2 - (s : ℝ)) + 0.2759 * ((r : ℝ) + 2 * (s : ℝ) - 4)
  else 0

/-- HOL `node2_y` (sphere.hl:222). -/
def node2Y_t11 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  f y2 y3 y1 y5 y6 y4

/-- HOL `rho` (sphere.hl:201). -/
noncomputable def rhoICD_t11 (y : ℝ) : ℝ := 1 + const1 - const1 * ly y

/-- HOL `rhazim` (sphere.hl:211). -/
noncomputable def rhazim_t11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  rhoICD_t11 y1 * dihY y1 y2 y3 y4 y5 y6

/-- HOL `rhazim2` (sphere.hl:226): `node2_y rhazim`. -/
noncomputable def rhazim2_t11 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := node2Y_t11 rhazim_t11

/-- HOL `cayleyR` (leg/cayleyR_def.hl:32). -/
noncomputable def cayleyR_t11 (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : ℝ) : ℝ :=

  ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-(((x14
  * x14) * x23) * x23)) + ((((2 * x14) * x15) * x23) * x23)) - (((x15 * x15) * x23) * x23))
  + ((((2 * x13) * x14) * x23) * x24)) - ((((2 * x13) * x15) * x23) * x24)) - ((((2 * x14) *
  x15) * x23) * x24)) + ((((2 * x15) * x15) * x23) * x24)) - (((x13 * x13) * x24) * x24)) +
  ((((2 * x13) * x15) * x24) * x24)) - (((x15 * x15) * x24) * x24)) - ((((2 * x13) * x14) *
  x23) * x25)) + ((((2 * x14) * x14) * x23) * x25)) + ((((2 * x13) * x15) * x23) * x25)) -
  ((((2 * x14) * x15) * x23) * x25)) + ((((2 * x13) * x13) * x24) * x25)) - ((((2 * x13) *
  x14) * x24) * x25)) - ((((2 * x13) * x15) * x24) * x25)) + ((((2 * x14) * x15) * x24) *
  x25)) - (((x13 * x13) * x25) * x25)) + ((((2 * x13) * x14) * x25) * x25)) - (((x14 * x14)
  * x25) * x25)) + ((((2 * x12) * x14) * x23) * x34)) - ((((2 * x12) * x15) * x23) * x34)) -
  ((((2 * x14) * x15) * x23) * x34)) + ((((2 * x15) * x15) * x23) * x34)) + ((((2 * x12) *
  x13) * x24) * x34)) - ((((2 * x12) * x15) * x24) * x34)) - ((((2 * x13) * x15) * x24) *
  x34)) + ((((2 * x15) * x15) * x24) * x34)) + ((((4 * x15) * x23) * x24) * x34)) - ((((2 *
  x12) * x13) * x25) * x34)) - ((((2 * x12) * x14) * x25) * x34)) + ((((4 * x13) * x14) *
  x25) * x34)) + ((((4 * x12) * x15) * x25) * x34)) - ((((2 * x13) * x15) * x25) * x34)) -
  ((((2 * x14) * x15) * x25) * x34)) - ((((2 * x14) * x23) * x25) * x34)) - ((((2 * x15) *
  x23) * x25) * x34)) - ((((2 * x13) * x24) * x25) * x34)) - ((((2 * x15) * x24) * x25) *
  x34)) + ((((2 * x13) * x25) * x25) * x34)) + ((((2 * x14) * x25) * x25) * x34)) - (((x12 *
  x12) * x34) * x34)) + ((((2 * x12) * x15) * x34) * x34)) - (((x15 * x15) * x34) * x34)) +
  ((((2 * x12) * x25) * x34) * x34)) + ((((2 * x15) * x25) * x34) * x34)) - (((x25 * x25) *
  x34) * x34)) - ((((2 * x12) * x14) * x23) * x35)) + ((((2 * x14) * x14) * x23) * x35)) +
  ((((2 * x12) * x15) * x23) * x35)) - ((((2 * x14) * x15) * x23) * x35)) - ((((2 * x12) *
  x13) * x24) * x35)) + ((((4 * x12) * x14) * x24) * x35)) - ((((2 * x13) * x14) * x24) *
  x35)) - ((((2 * x12) * x15) * x24) * x35)) + ((((4 * x13) * x15) * x24) * x35)) - ((((2 *
  x14) * x15) * x24) * x35)) - ((((2 * x14) * x23) * x24) * x35)) - ((((2 * x15) * x23) *
  x24) * x35)) + ((((2 * x13) * x24) * x24) * x35)) + ((((2 * x15) * x24) * x24) * x35)) +
  ((((2 * x12) * x13) * x25) * x35)) - ((((2 * x12) * x14) * x25) * x35)) - ((((2 * x13) *
  x14) * x25) * x35)) + ((((2 * x14) * x14) * x25) * x35)) + ((((4 * x14) * x23) * x25) *
  x35)) - ((((2 * x13) * x24) * x25) * x35)) - ((((2 * x14) * x24) * x25) * x35)) + ((((2 *
  x12) * x12) * x34) * x35)) - ((((2 * x12) * x14) * x34) * x35)) - ((((2 * x12) * x15) *
  x34) * x35)) + ((((2 * x14) * x15) * x34) * x35)) - ((((2 * x12) * x24) * x34) * x35)) -
  ((((2 * x15) * x24) * x34) * x35)) - ((((2 * x12) * x25) * x34) * x35)) - ((((2 * x14) *
  x25) * x34) * x35)) + ((((2 * x24) * x25) * x34) * x35)) - (((x12 * x12) * x35) * x35)) +
  ((((2 * x12) * x14) * x35) * x35)) - (((x14 * x14) * x35) * x35)) + ((((2 * x12) * x24) *
  x35) * x35)) + ((((2 * x14) * x24) * x35) * x35)) - (((x24 * x24) * x35) * x35)) + ((((4 *
  x12) * x13) * x23) * x45)) - ((((2 * x12) * x14) * x23) * x45)) - ((((2 * x13) * x14) *
  x23) * x45)) - ((((2 * x12) * x15) * x23) * x45)) - ((((2 * x13) * x15) * x23) * x45)) +
  ((((4 * x14) * x15) * x23) * x45)) + ((((2 * x14) * x23) * x23) * x45)) + ((((2 * x15) *
  x23) * x23) * x45)) - ((((2 * x12) * x13) * x24) * x45)) + ((((2 * x13) * x13) * x24) *
  x45)) + ((((2 * x12) * x15) * x24) * x45)) - ((((2 * x13) * x15) * x24) * x45)) - ((((2 *
  x13) * x23) * x24) * x45)) - ((((2 * x15) * x23) * x24) * x45)) - ((((2 * x12) * x13) *
  x25) * x45)) + ((((2 * x13) * x13) * x25) * x45)) + ((((2 * x12) * x14) * x25) * x45)) -
  ((((2 * x13) * x14) * x25) * x45)) - ((((2 * x13) * x23) * x25) * x45)) - ((((2 * x14) *
  x23) * x25) * x45)) + ((((4 * x13) * x24) * x25) * x45)) + ((((2 * x12) * x12) * x34) *
  x45)) - ((((2 * x12) * x13) * x34) * x45)) - ((((2 * x12) * x15) * x34) * x45)) + ((((2 *
  x13) * x15) * x34) * x45)) - ((((2 * x12) * x23) * x34) * x45)) - ((((2 * x15) * x23) *
  x34) * x45)) - ((((2 * x12) * x25) * x34) * x45)) - ((((2 * x13) * x25) * x34) * x45)) +
  ((((2 * x23) * x25) * x34) * x45)) + ((((2 * x12) * x12) * x35) * x45)) - ((((2 * x12) *
  x13) * x35) * x45)) - ((((2 * x12) * x14) * x35) * x45)) + ((((2 * x13) * x14) * x35) *
  x45)) - ((((2 * x12) * x23) * x35) * x45)) - ((((2 * x14) * x23) * x35) * x45)) - ((((2 *
  x12) * x24) * x35) * x45)) - ((((2 * x13) * x24) * x35) * x45)) + ((((2 * x23) * x24) *
  x35) * x45)) + ((((4 * x12) * x34) * x35) * x45)) - (((x12 * x12) * x45) * x45)) + ((((2 *
  x12) * x13) * x45) * x45)) - (((x13 * x13) * x45) * x45)) + ((((2 * x12) * x23) * x45) *
  x45)) + ((((2 * x13) * x23) * x45) * x45)) - (((x23 * x23) * x45) * x45))

/-! ## Terminal 11 statement kit (T0, 2026-11-03)

Statement-level port of the HOL `Main_estimate` vocabulary needed by the 109
`main_nonlinear_terminal_v11` conjuncts and not yet canonical in this file's
import closure.  Every def carries its HOL anchor and a verbatim body
(camelCase renames only); the `_t11` suffix keeps the kit disjoint from the
`_p11`/`_p19`/`_p38` twins (dedup debt recorded in the lane DELIVERY).

The 109 conjuncts themselves are the named `mainEstimate_<idv>` defs below:
each is a closed `Prop` (no proof claimed), so the terminal Prop stops being
an opaque placeholder and becomes 109 countable statement debts. -/

/-- HOL `mu_y` (nonlin_def.hl:401). -/
noncomputable def muY_t11 (y1 y2 y3 : ℝ) : ℝ :=
  0.012 + 0.07 * (2.52 - y1) + 0.01 * (2.52 * 2 - y2 - y3)

/-- HOL `mu6_x` (nonlin_def.hl:403): `mu_y ∘ (sqrt x1, sqrt x2, sqrt x3)`. -/
noncomputable def mu6X_t11 (x1 x2 x3 _x4 _x5 _x6 : ℝ) : ℝ :=
  muY_t11 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)

/-- HOL `flat_term` (sphere.hl:527). -/
noncomputable def flatTerm_t11 (y : ℝ) : ℝ :=
  sol0 * (y - 2 * h0) / (2 * h0 - 2)

/-- HOL `flat_term_x` (sphere.hl:825). -/
noncomputable def flatTermX_t11 (x : ℝ) : ℝ := flatTerm_t11 (Real.sqrt x)

/-- HOL `taud` (nonlin_def.hl:406). -/
noncomputable def taud_t11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  flatTerm_t11 y1 + Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * muY_t11 y1 y2 y3

/-- HOL `taud_x` (nonlin_def.hl:413). -/
noncomputable def taudX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  flatTermX_t11 x1 +
    Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
      muY_t11 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)

/-- HOL `delta_x1` (nonlin_def.hl:418). -/
def deltaX1_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1 * x4 + x2 * x5 - x3 * x5 - x2 * x6 + x3 * x6 +
    x4 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- HOL `delta_126_x` (sphere.hl:844). -/
def delta126x_t11 (s3 s4 s5 : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 _x3 _x4 _x5 x6 => deltaX x1 x2 s3 s4 s5 x6

/-- HOL `delta_234_x` (sphere.hl:848). -/
def delta234x_t11 (s1 s5 s6 : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _x1 x2 x3 x4 _x5 _x6 => deltaX s1 x2 x3 x4 s5 s6

/-- HOL `delta_135_x` (sphere.hl:852). -/
def delta135x_t11 (s2 s4 s6 : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 _x2 x3 _x4 x5 _x6 => deltaX x1 s2 x3 s4 x5 s6

/-- HOL `mud_126_x_v1` (nonlin_def.hl:496). -/
noncomputable def mud126xV1_t11 (a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    muY_t11 a (Real.sqrt x1) (Real.sqrt x2) *
      Real.sqrt (delta126x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)

/-- HOL `mud_135_x_v1` (nonlin_def.hl:491). -/
noncomputable def mud135xV1_t11 (a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    muY_t11 a (Real.sqrt x1) (Real.sqrt x3) *
      Real.sqrt (delta135x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)

/-- HOL `mud_234_x_v1` (nonlin_def.hl:501). -/
noncomputable def mud234xV1_t11 (a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    muY_t11 a (Real.sqrt x2) (Real.sqrt x3) *
      Real.sqrt (delta234x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6)

/-- HOL `mudLs_126_x` (nonlin_def.hl:511). -/
noncomputable def mudLs126x_t11 (d1s d2s a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    mu6X_t11 (a * a) x1 x2 0 0 0 *
      ((1 / (d1s + d2s)) *
          (delta126x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)

/-- HOL `mudLs_135_x` (nonlin_def.hl:516). -/
noncomputable def mudLs135x_t11 (d1s d2s a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    mu6X_t11 (a * a) x1 x3 0 0 0 *
      ((1 / (d1s + d2s)) *
          (delta135x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)

/-- HOL `mudLs_234_x` (nonlin_def.hl:506). -/
noncomputable def mudLs234x_t11 (d1s d2s a b c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 x3 x4 x5 x6 =>
    mu6X_t11 (a * a) x2 x3 0 0 0 *
      ((1 / (d1s + d2s)) *
          (delta234x_t11 (a * a) (b * b) (c * c) x1 x2 x3 x4 x5 x6 - d1s * d1s) + d1s)

/-- HOL `abc_of_quadratic` (sphere.hl:59). -/
noncomputable def abcOfQuadratic_t11 (f : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  let c := f 0
  let p := f 1
  let n := f (-1)
  ((p + n) / 2 - c, (p - n) / 2, c)

/-- HOL `edge2_flatD_x1` (nonlin_def.hl:473). -/
noncomputable def edge2FlatDX1_t11 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let abc := abcOfQuadratic_t11 fun x1 => d - deltaX x1 x2 x3 x4 x5 x6
  quadraticRootPlus abc.1 abc.2.1 abc.2.2

/-- HOL `flat_term2_126_x` (nonlin_def.hl:486). -/
noncomputable def flatTerm2_126x_t11 (d a b : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 x2 _x3 _x4 _x5 x6 => flatTermX_t11 (edge2FlatDX1_t11 d x1 x2 x6 a b)

/-- HOL `flat_term2_135_x` (nonlin_def.hl:489). -/
noncomputable def flatTerm2_135x_t11 (d a b : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 _x2 x3 _x4 x5 _x6 => flatTermX_t11 (edge2FlatDX1_t11 d x1 x3 x5 a b)

/-- HOL `flat_term2_234_x` (nonlin_def.hl:492). -/
noncomputable def flatTerm2_234x_t11 (d a b : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _x1 x2 x3 x4 _x5 _x6 => flatTermX_t11 (edge2FlatDX1_t11 d x2 x3 x4 a b)

/-- HOL `eulerA_x` (sphere.hl:831). -/
noncomputable def eulerAX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 +
    Real.sqrt x1 * (x2 + x3 - x4) / 2 +
    Real.sqrt x2 * (x1 + x3 - x5) / 2 +
    Real.sqrt x3 * (x1 + x2 - x6) / 2

/-- HOL `taud_D1_num_x` (nonlin_def.hl:457). -/
noncomputable def taudD1numX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let d := deltaX x1 x2 x3 x4 x5 x6
  let delta' := deltaX1_t11 x1 x2 x3 x4 x5 x6 * 2 * Real.sqrt x1
  let mu := mu6X_t11 x1 x2 x3 x4 x5 x6
  (-0.07) * d + (1 / 2) * mu * delta' + (sol0 / 0.52) * Real.sqrt d

/-- HOL `taud_D2_num_x` (nonlin_def.hl:465). -/
noncomputable def taudD2numX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let d := deltaX x1 x2 x3 x4 x5 x6
  let delta' := deltaX1_t11 x1 x2 x3 x4 x5 x6 * 2 * Real.sqrt x1
  let delta'' := (-8) * x1 * x4 + deltaX1_t11 x1 x2 x3 x4 x5 x6 * 2
  let mu := mu6X_t11 x1 x2 x3 x4 x5 x6
  (-0.07) * d * delta' - (1 / 4) * mu * (delta' * delta') +
    (1 / 2) * mu * d * delta''

/-- HOL `rhazim_x_div_sqrtdelta_posbranch` (nonlin_def.hl:169). -/
noncomputable def rhazimXDivSqrtdeltaPosbranch_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhoICD_t11 (Real.sqrt x1) * dihXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6

/-- HOL `tau_residual_x` (nonlin_def.hl:181). -/
noncomputable def tauResidualX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhazimXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6 +
    rotate2_t11 rhazimXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6 +
    rotate3_t11 rhazimXDivSqrtdeltaPosbranch_t11 x1 x2 x3 x4 x5 x6

/-- HOL `taum_x` (sphere.hl:827): `rhazim_x + rhazim2_x + rhazim3_x - (1+const1)*pi`. -/
noncomputable def taumX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhazim_t11 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
      (Real.sqrt x5) (Real.sqrt x6) +
    rhazim2_t11 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
      (Real.sqrt x5) (Real.sqrt x6) +
    rotate3_t11 rhazim_t11 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
      (Real.sqrt x5) (Real.sqrt x6) -
    (1 + const1) * Real.pi

/-- HOL `delta4_squared_y` (sphere.hl:838). -/
noncomputable def delta4SquaredY_t11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2

/-- HOL `x1_delta_y` (sphere.hl:842). -/
noncomputable def x1DeltaY_t11 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `cayleytr` (leg/collect_geom.hl:164). -/
noncomputable def cayleytr_t11 (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : ℝ) : ℝ :=
  2 * x23 * x25 * x34 + 2 * x23 * x24 * x35 + -1 * x23 ^ 2 * x45 + -2 * x15 * x23 * x34 + -2 * x15 * x23 * x24 + 2 * x15 * x23 ^ 2 + -2 * x14 * x23 * x35 + -2 * x14 * x23 * x25 + 2 * x14 * x23 ^ 2 + 4 * x14 * x15 * x23 + -2 * x13 * x25 * x34 + -2 * x13 * x24 * x35 + 4 * x13 * x24 * x25 + 2 * x13 * x23 * x45 + -2 * x13 * x23 * x25 + -2 * x13 * x23 * x24 + 2 * x13 * x15 * x34 + -2 * x13 * x15 * x24 + -2 * x13 * x15 * x23 + 2 * x13 * x14 * x35 + -2 * x13 * x14 * x25 + -2 * x13 * x14 * x23 + -1 * x13 ^ 2 * x45 + 2 * x13 ^ 2 * x25 + 2 * x13 ^ 2 * x24 + 4 * x12 * x34 * x35 + -2 * x12 * x25 * x34 + -2 * x12 * x24 * x35 + 2 * x12 * x23 * x45 + -2 * x12 * x23 * x35 + -2 * x12 * x23 * x34 + -2 * x12 * x15 * x34 + 2 * x12 * x15 * x24 + -2 * x12 * x15 * x23 + -2 * x12 * x14 * x35 + 2 * x12 * x14 * x25 + -2 * x12 * x14 * x23 + 2 * x12 * x13 * x45 + -2 * x12 * x13 * x35 + -2 * x12 * x13 * x34 + -2 * x12 * x13 * x25 + -2 * x12 * x13 * x24 + 4 * x12 * x13 * x23 + -1 * x12 ^ 2 * x45 + 2 * x12 ^ 2 * x35 + 2 * x12 ^ 2 * x34

/-- The r755 d-slot selector, 234 copy (HOL `mk_ineq_hex`, main_estimate_ineq.hl:904). -/
noncomputable def r755D234_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  match i with
  | 0 => yOfX (flatTerm2_234x_t11 0 4 4) y1 y2 y3 y4 y5 y6
  | 1 => 0
  | 2 => yOfX (mud234xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | 3 => yOfX (mudLs234x_t11 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | _ => 0 - sol0

/-- The r755 d-slot selector, 126 copy. -/
noncomputable def r755D126_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  match i with
  | 0 => yOfX (flatTerm2_126x_t11 0 4 4) y1 y2 y3 y4 y5 y6
  | 1 => 0
  | 2 => yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | 3 => yOfX (mudLs126x_t11 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | _ => 0 - sol0

/-- The r755 d-slot selector, 135 copy. -/
noncomputable def r755D135_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  match i with
  | 0 => yOfX (flatTerm2_135x_t11 0 4 4) y1 y2 y3 y4 y5 y6
  | 1 => 0
  | 2 => yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | 3 => yOfX (mudLs135x_t11 4 10 2 2 2) y1 y2 y3 y4 y5 y6 - sol0
  | _ => 0 - sol0

/-- The r755 c-slot (range guard) selector, 234 copy. -/
noncomputable def r755C234_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  match i with
  | 0 => yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta234x_t11 (2.52 ^ 2) 4 4) y1 y2 y3 y4 y5 y6 > 0
  | 1 => False
  | 2 => yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100
  | 3 => yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 16 ∨
      yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 100
  | _ => yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16

/-- The r755 c-slot selector, 126 copy. -/
noncomputable def r755C126_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  match i with
  | 0 => yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta126x_t11 (2.52 ^ 2) 4 4) y1 y2 y3 y4 y5 y6 > 0
  | 1 => False
  | 2 => yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100
  | 3 => yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 16 ∨
      yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 100
  | _ => yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16

/-- The r755 c-slot selector, 135 copy. -/
noncomputable def r755C135_t11 (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  match i with
  | 0 => yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta135x_t11 (2.52 ^ 2) 4 4) y1 y2 y3 y4 y5 y6 > 0
  | 1 => False
  | 2 => yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100
  | 3 => yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 16 ∨
      yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 100
  | _ => yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
      yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16

/-- The `template_hex` body of HOL `mk_ineq_hex` (main_estimate_ineq.hl:904),
with `s45`/`s56` resolved by the index equalities. -/
noncomputable def r755Body_t11 (i234 i126 i135 : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  taum y1 y2 y3 y4 y5 y6 + r755D234_t11 i234 y1 y2 y3 y4 y5 y6 +
      r755D126_t11 i126 y1 y2 y3 y4 y5 y6 +
      r755D135_t11 i135 y1 y2 y3 y4 y5 y6 > 0.712 ∨
    yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
    r755C234_t11 i234 y1 y2 y3 y4 y5 y6 ∨
    r755C126_t11 i126 y1 y2 y3 y4 y5 y6 ∨
    r755C135_t11 i135 y1 y2 y3 y4 y5 y6 ∨
    (if i234 = i126 then y6 < y4 else False) ∨
    (if i126 = i135 then y5 < y6 else False)

/-- One entry of the r755 family: HOL `mk_ineq_hex i234 i126 i135` over the
`template_hex` box `[2,2.52]^3 × [3.01,3.915]^3`. -/
noncomputable def r755Ineq_t11 (i234 i126 i135 : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
    3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
    3.01 ≤ y6 → y6 ≤ 3.915 → r755Body_t11 i234 i126 i135 y1 y2 y3 y4 y5 y6


/-! ## The 109 `Main_estimate` conjuncts (registry order) -/

/-- HOL `Main_estimate` `2125338128` (main_estimate_ineq.hl:1948). -/
noncomputable def mainEstimate_2125338128 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `2445657182` (main_estimate_ineq.hl:1931). -/
noncomputable def mainEstimate_2445657182 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 > (0.11 : ℝ) + (0.12 : ℝ) * (y1 - (2 : ℝ))

/-- HOL `Main_estimate` `9096461391` (main_estimate_ineq.hl:1913). -/
noncomputable def mainEstimate_9096461391 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y5 → y5 ≤ (3.01 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 + (0.12 : ℝ) * (y1 - (2 : ℝ)) > (0.403 : ℝ)

/-- HOL `Main_estimate` `8495326405` (main_estimate_ineq.hl:1894). -/
noncomputable def mainEstimate_8495326405 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y3 → y3 ≤ (6 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (2 : ℝ) * h0 ≤ y5 → y5 ≤ (2 : ℝ) * h0 → (3.01 : ℝ) ≤ y6 → y6 ≤ (6 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `OMKYNLT 3336871894` (main_estimate_ineq.hl:1877). -/
noncomputable def mainEstimate_OMKYNLT_3336871894 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2.0 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 ≥ (0.0 : ℝ)

/-- HOL `Main_estimate` `5541487347` (main_estimate_ineq.hl:1860). -/
noncomputable def mainEstimate_5541487347 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y6 → y6 ≤ (Real.sqrt 8) →
    taum y1 y2 y3 y4 y5 y6 > (0.103 : ℝ)

/-- HOL `Main_estimate` `6833979866` (main_estimate_ineq.hl:1842). -/
noncomputable def mainEstimate_6833979866 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y5 → y5 ≤ (3.01 : ℝ) → (2.52 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 > (0.2759 : ℝ)

/-- HOL `Main_estimate` `4010906068` (main_estimate_ineq.hl:1824). -/
noncomputable def mainEstimate_4010906068 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2.52 : ℝ) ≤ y5 → y5 ≤ (3.01 : ℝ) → (2.52 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 > (0.476 : ℝ)

/-- HOL `Main_estimate` `7881254908` (main_estimate_ineq.hl:1802). -/
noncomputable def mainEstimate_7881254908 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (Real.sqrt 8) ≤ y5 → y5 ≤ (3.01 : ℝ) → (Real.sqrt 8) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 > (0.696 : ℝ) - (2 : ℝ) * (0.11 : ℝ)

/-- HOL `Main_estimate` `5026777310a` (main_estimate_ineq.hl:1783). -/
noncomputable def mainEstimate_5026777310a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (Real.sqrt 8) ≤ y4 → y4 ≤ (3.01 : ℝ) → (Real.sqrt 8) ≤ y5 → y5 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    ( taum y1 y2 y3 y4 y5 y6 > tameTableD_t11 4 1 - (2 : ℝ) * (0.11 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `5405130650` (main_estimate_ineq.hl:1760). -/
noncomputable def mainEstimate_5405130650 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (Real.sqrt 8) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2.52 : ℝ) ≤ y5 → y5 ≤ (Real.sqrt 8) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    ( taum y1 y2 y3 y4 y5 y6 + (0.1 : ℝ) * ((3.01 : ℝ) - y4) > (0.477 : ℝ) - (0.11 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `3603097872` (main_estimate_ineq.hl:1738). -/
noncomputable def mainEstimate_3603097872 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (Real.sqrt 8) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    ( taum y1 y2 y3 y4 y5 y6 - (0.1 : ℝ) * ((3.01 : ℝ) - y4) > (0.11 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `2468307358` (main_estimate_ineq.hl:1530). -/
noncomputable def mainEstimate_2468307358 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.62 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    ( taum y1 y2 y3 y4 y5 y6 > (0.2565 : ℝ) )

/-- HOL `Main_estimate` `2171548893` (main_estimate_ineq.hl:1512). -/
noncomputable def mainEstimate_2171548893 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y2 → y2 ≤ (3.01 : ℝ) → (3.62 : ℝ) ≤ y3 → y3 ≤ (6 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.01 : ℝ) → (3.62 : ℝ) ≤ y6 → y6 ≤ (6 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `4680581274 delta top issue` (main_estimate_ineq.hl:1490). -/
noncomputable def mainEstimate_4680581274_delta_top_issue : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (3.166 : ℝ) ≤ y1 → y1 ≤ (4 : ℝ) → (3.01 : ℝ) ≤ y2 → y2 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) → (3.166 : ℝ) ≤ y4 → y4 ≤ (4 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `4680581274 delta issue-cayleyR` (main_estimate_ineq.hl:1455). -/
noncomputable def mainEstimate_4680581274_delta_issue_cayleyR : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ,
    (4.0 : ℝ) ≤ x1 → x1 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x2 → x2 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x3 → x3 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x4 → x4 ≤ (3.166 : ℝ) * (3.166 : ℝ) → (4.0 : ℝ) ≤ x5 → x5 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x6 → x6 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x7 → x7 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x8 → x8 ≤ (4.0 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x9 → x9 ≤ (3.01 : ℝ) * (3.01 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x10 → x10 ≤ (3.01 : ℝ) * (3.01 : ℝ) →
    (0 : ℝ) < cayleyR_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 x10 ∨ (10 : ℝ) + deltaX x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ) ∨ deltaX4 x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ)

/-- HOL `Main_estimate` `4680581274 delta issue-cayleytr` (main_estimate_ineq.hl:1422). -/
noncomputable def mainEstimate_4680581274_delta_issue_cayleytr : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ,
    (4.0 : ℝ) ≤ x1 → x1 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x2 → x2 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x3 → x3 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x4 → x4 ≤ (3.166 : ℝ) * (3.166 : ℝ) → (4.0 : ℝ) ≤ x5 → x5 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x6 → x6 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x7 → x7 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x8 → x8 ≤ (4.0 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x9 → x9 ≤ (3.01 : ℝ) * (3.01 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x10 → x10 ≤ (3.01 : ℝ) * (3.01 : ℝ) →
    (0 : ℝ) < (2 : ℝ) * upsX x2 x3 x4 * x10 + cayleytr_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 ((0 : ℝ)) ∨ (10 : ℝ) + deltaX x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ) ∨ deltaX4 x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ)

/-- HOL `Main_estimate` `4680581274 delta issue-cayleytr0` (main_estimate_ineq.hl:1389). -/
noncomputable def mainEstimate_4680581274_delta_issue_cayleytr0 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ,
    (4.0 : ℝ) ≤ x1 → x1 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x2 → x2 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x3 → x3 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x4 → x4 ≤ (3.166 : ℝ) * (3.166 : ℝ) → (4.0 : ℝ) ≤ x5 → x5 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x6 → x6 ≤ (4.0 : ℝ) → (4.0 : ℝ) ≤ x7 → x7 ≤ (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) → (4.0 : ℝ) ≤ x8 → x8 ≤ (4.0 : ℝ) → (3.01 : ℝ) * (3.01 : ℝ) ≤ x9 → x9 ≤ (3.01 : ℝ) * (3.01 : ℝ) →
    cayleytr_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 ((0 : ℝ)) < (0 : ℝ) ∨ (10 : ℝ) + deltaX x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ) ∨ deltaX4 x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ)

/-- HOL `Main_estimate` `4680581274 2x` (main_estimate_ineq.hl:1319). -/
noncomputable def mainEstimate_4680581274_2x : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (4.0 : ℝ) ≤ x1 → x1 ≤ ((2 : ℝ) * h0) ^ 2 → (4.0 : ℝ) ≤ x2 → x2 ≤ ((2 : ℝ) * h0) ^ 2 → (4.0 : ℝ) ≤ x3 → x3 ≤ ((2 : ℝ) * h0) ^ 2 → (3.01 : ℝ) ^ 2 ≤ x4 → x4 ≤ (3.166 : ℝ) ^ 2 → (3.01 : ℝ) ^ 2 ≤ x5 → x5 ≤ (3.01 : ℝ) ^ 2 → (4 : ℝ) ≤ x6 → x6 ≤ (4 : ℝ) →
    ( taumX_t11 x1 x2 x3 x4 x5 x6 > (0.541 : ℝ))

/-- HOL `Main_estimate` `4680581274 1x` (main_estimate_ineq.hl:1303). -/
noncomputable def mainEstimate_4680581274_1x : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (4.0 : ℝ) ≤ x1 → x1 ≤ ((2 : ℝ) * h0) ^ 2 → (4.0 : ℝ) ≤ x2 → x2 ≤ ((2 : ℝ) * h0) ^ 2 → (4.0 : ℝ) ≤ x3 → x3 ≤ ((2 : ℝ) * h0) ^ 2 → (3.01 : ℝ) ^ 2 ≤ x4 → x4 ≤ (3.166 : ℝ) ^ 2 → (4 : ℝ) ≤ x5 → x5 ≤ (4 : ℝ) → (4 : ℝ) ≤ x6 → x6 ≤ (4 : ℝ) →
    ( taudX_t11 x1 x2 x3 x4 x5 x6 > (-0.028 : ℝ)) ∨ deltaX x1 x2 x3 x4 x5 x6 < (10 : ℝ)

/-- HOL `Main_estimate` `5550839403 delta` (main_estimate_ineq.hl:1219). -/
noncomputable def mainEstimate_5550839403_delta : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.55 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
    (deltaY y1 y2 y3 y4 y5 y6 > (0 : ℝ))

/-- HOL `Main_estimate` `5550839403` (main_estimate_ineq.hl:1202). -/
noncomputable def mainEstimate_5550839403 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.55 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
    (dihY y1 y2 y3 y4 y5 y6 < (2.0 : ℝ))

/-- HOL `Main_estimate` `8405387449` (main_estimate_ineq.hl:1180). -/
noncomputable def mainEstimate_8405387449 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.55 : ℝ) → (2 : ℝ) * h0 ≤ y6 → y6 ≤ (3.01 : ℝ) →
    let tan2lower := (3.86 : ℝ); (((4 : ℝ) * x1DeltaY_t11 y1 y2 y3 y4 y5 y6 < tan2lower * delta4SquaredY_t11 y1 y2 y3 y4 y5 y6) ∨ deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `9368433105` (main_estimate_ineq.hl:1164). -/
noncomputable def mainEstimate_9368433105 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.55 : ℝ) → (2 : ℝ) * h0 ≤ y6 → y6 ≤ (3.01 : ℝ) →
    (delta4Y y1 y2 y3 y4 y5 y6 > (0 : ℝ))

/-- HOL `Main_estimate` `5557288534 delta` (main_estimate_ineq.hl:1147). -/
noncomputable def mainEstimate_5557288534_delta : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.3 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    (deltaY y1 y2 y3 y4 y5 y6 > (0 : ℝ))

/-- HOL `Main_estimate` `5557288534` (main_estimate_ineq.hl:1131). -/
noncomputable def mainEstimate_5557288534 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.3 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    (dihY y1 y2 y3 y4 y5 y6 < (1.7 : ℝ))

/-- HOL `Main_estimate` `1348932091 delta` (main_estimate_ineq.hl:1115). -/
noncomputable def mainEstimate_1348932091_delta : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.3 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    (deltaY y1 y2 y3 y4 y5 y6 > (0 : ℝ))

/-- HOL `Main_estimate` `1348932091` (main_estimate_ineq.hl:1099). -/
noncomputable def mainEstimate_1348932091 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.3 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    (dihY y1 y2 y3 y4 y5 y6 < (1.4 : ℝ))

/-- HOL `Main_estimate` `2073661826` (main_estimate_ineq.hl:1083). -/
noncomputable def mainEstimate_2073661826 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.55 : ℝ) ≤ y4 → y4 ≤ (4 : ℝ) * h0 → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2.52 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    (delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `6184614449` (main_estimate_ineq.hl:1067). -/
noncomputable def mainEstimate_6184614449 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3.3 : ℝ) ≤ y4 → y4 ≤ (4 : ℝ) * h0 → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
    (delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `5202826650 a` (main_estimate_ineq.hl:1031). -/
noncomputable def mainEstimate_5202826650_a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2.52 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (yOfX tauResidualX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `4821120729` (main_estimate_ineq.hl:1015). -/
noncomputable def mainEstimate_4821120729 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2.0 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2.0 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `8631418063` (main_estimate_ineq.hl:1000). -/
noncomputable def mainEstimate_8631418063 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX deltaX4 y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `8346775862` (main_estimate_ineq.hl:984). -/
noncomputable def mainEstimate_8346775862 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 > (200 : ℝ) ∨ yOfX deltaX4 y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `6762190381` (main_estimate_ineq.hl:968). -/
noncomputable def mainEstimate_6762190381 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    deltaY y1 y2 y3 y4 y5 y6 < (200 : ℝ) ∨ taum y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `7550003505 4 4 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_4_4_4 : Prop := r755Ineq_t11 4 4 4

/-- HOL `Main_estimate` `7550003505 3 4 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_3_4_4 : Prop := r755Ineq_t11 3 4 4

/-- HOL `Main_estimate` `7550003505 3 3 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_3_3_4 : Prop := r755Ineq_t11 3 3 4

/-- HOL `Main_estimate` `7550003505 3 3 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_3_3_3 : Prop := r755Ineq_t11 3 3 3

/-- HOL `Main_estimate` `7550003505 2 4 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_4_4 : Prop := r755Ineq_t11 2 4 4

/-- HOL `Main_estimate` `7550003505 2 3 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_3_4 : Prop := r755Ineq_t11 2 3 4

/-- HOL `Main_estimate` `7550003505 2 3 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_3_3 : Prop := r755Ineq_t11 2 3 3

/-- HOL `Main_estimate` `7550003505 2 2 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_2_4 : Prop := r755Ineq_t11 2 2 4

/-- HOL `Main_estimate` `7550003505 2 2 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_2_3 : Prop := r755Ineq_t11 2 2 3

/-- HOL `Main_estimate` `7550003505 2 2 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_2_2_2 : Prop := r755Ineq_t11 2 2 2

/-- HOL `Main_estimate` `7550003505 1 4 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_4_4 : Prop := r755Ineq_t11 1 4 4

/-- HOL `Main_estimate` `7550003505 1 3 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_3_4 : Prop := r755Ineq_t11 1 3 4

/-- HOL `Main_estimate` `7550003505 1 3 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_3_3 : Prop := r755Ineq_t11 1 3 3

/-- HOL `Main_estimate` `7550003505 1 2 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_2_4 : Prop := r755Ineq_t11 1 2 4

/-- HOL `Main_estimate` `7550003505 1 2 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_2_3 : Prop := r755Ineq_t11 1 2 3

/-- HOL `Main_estimate` `7550003505 1 2 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_2_2 : Prop := r755Ineq_t11 1 2 2

/-- HOL `Main_estimate` `7550003505 1 1 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_1_4 : Prop := r755Ineq_t11 1 1 4

/-- HOL `Main_estimate` `7550003505 1 1 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_1_3 : Prop := r755Ineq_t11 1 1 3

/-- HOL `Main_estimate` `7550003505 1 1 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_1_2 : Prop := r755Ineq_t11 1 1 2

/-- HOL `Main_estimate` `7550003505 1 1 1` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_1_1_1 : Prop := r755Ineq_t11 1 1 1

/-- HOL `Main_estimate` `7550003505 0 4 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_4_4 : Prop := r755Ineq_t11 0 4 4

/-- HOL `Main_estimate` `7550003505 0 3 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_3_4 : Prop := r755Ineq_t11 0 3 4

/-- HOL `Main_estimate` `7550003505 0 3 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_3_3 : Prop := r755Ineq_t11 0 3 3

/-- HOL `Main_estimate` `7550003505 0 2 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_2_4 : Prop := r755Ineq_t11 0 2 4

/-- HOL `Main_estimate` `7550003505 0 2 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_2_3 : Prop := r755Ineq_t11 0 2 3

/-- HOL `Main_estimate` `7550003505 0 2 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_2_2 : Prop := r755Ineq_t11 0 2 2

/-- HOL `Main_estimate` `7550003505 0 1 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_1_4 : Prop := r755Ineq_t11 0 1 4

/-- HOL `Main_estimate` `7550003505 0 1 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_1_3 : Prop := r755Ineq_t11 0 1 3

/-- HOL `Main_estimate` `7550003505 0 1 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_1_2 : Prop := r755Ineq_t11 0 1 2

/-- HOL `Main_estimate` `7550003505 0 1 1` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_1_1 : Prop := r755Ineq_t11 0 1 1

/-- HOL `Main_estimate` `7550003505 0 0 4` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_0_4 : Prop := r755Ineq_t11 0 0 4

/-- HOL `Main_estimate` `7550003505 0 0 3` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_0_3 : Prop := r755Ineq_t11 0 0 3

/-- HOL `Main_estimate` `7550003505 0 0 2` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_0_2 : Prop := r755Ineq_t11 0 0 2

/-- HOL `Main_estimate` `7550003505 0 0 1` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_0_1 : Prop := r755Ineq_t11 0 0 1

/-- HOL `Main_estimate` `7550003505 0 0 0` (main_estimate_ineq.hl:949), hex-ear template. -/
noncomputable def mainEstimate_7550003505_0_0_0 : Prop := r755Ineq_t11 0 0 0

/-- HOL `Main_estimate` `5744538693` (main_estimate_ineq.hl:862). -/
noncomputable def mainEstimate_5744538693 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (4 : ℝ) ≤ x1 → x1 ≤ (8 : ℝ) → (4 : ℝ) ≤ x2 → x2 ≤ (7 : ℝ) → (4 : ℝ) ≤ x3 → x3 ≤ (7 : ℝ) → (8 : ℝ) ≤ x4 → x4 ≤ (28 : ℝ) → (4 : ℝ) ≤ x5 → x5 ≤ (7 : ℝ) → (4 : ℝ) ≤ x6 → x6 ≤ (7 : ℝ) →
    (0 : ℝ) < delta4SquaredX_t11 x1 x2 x3 x4 x5 x6 ∨ (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6

/-- HOL `Main_estimate` `7823243247` (main_estimate_ineq.hl:840). -/
noncomputable def mainEstimate_7823243247 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (4 : ℝ) ≤ x1 → x1 ≤ (6.3504 : ℝ) → (4 : ℝ) ≤ x2 → x2 ≤ (6.3504 : ℝ) → (4 : ℝ) ≤ x3 → x3 ≤ (6.3504 : ℝ) → (9.0 : ℝ) ≤ x4 → x4 ≤ (15.328 : ℝ) → (9.0 : ℝ) ≤ x5 → x5 ≤ (15.328 : ℝ) → (9.0 : ℝ) ≤ x6 → x6 ≤ (15.328 : ℝ) →
    (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6 ∨ eulerAX_t11 x1 x2 x3 x4 x5 x6 < (0 : ℝ)

/-- HOL `Main_estimate` `9692636487` (main_estimate_ineq.hl:817). -/
noncomputable def mainEstimate_9692636487 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (yOfX taudD2numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)) ∨ deltaY y1 y2 y3 y4 y5 y6 > (15 : ℝ)

/-- HOL `Main_estimate` `6877738680` (main_estimate_ineq.hl:794). -/
noncomputable def mainEstimate_6877738680 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX taudD1numX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ) ∨ yOfX taudD1numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ (yOfX taudD2numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ yOfX taudX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 < (15 : ℝ))

/-- HOL `Main_estimate` `7439076204` (main_estimate_ineq.hl:754). -/
noncomputable def mainEstimate_7439076204 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.915 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.915 : ℝ) →
    yOfX deltaX4 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `6459846571` (main_estimate_ineq.hl:734). -/
noncomputable def mainEstimate_6459846571 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (4.52 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (y4 < (3.915 : ℝ)) ∨ deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `1008824382` (main_estimate_ineq.hl:701). -/
noncomputable def mainEstimate_1008824382 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 + (0.705 : ℝ) * yOfX (flatTerm2_135x_t11 ((20 : ℝ)) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + ((0.012 : ℝ) + (0.01 : ℝ) * ((2.52 : ℝ) * (2 : ℝ) - y1 - y3 )) * (4.47 : ℝ) + yOfX (flatTerm2_126x_t11 ((0 : ℝ)) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (0.616 : ℝ) ∨ yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (20 : ℝ) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `8875146520` (main_estimate_ineq.hl:672). -/
noncomputable def mainEstimate_8875146520 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 + yOfX (flatTerm2_135x_t11 ((20 : ℝ)) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + ((0.012 : ℝ) + (0.01 : ℝ) * ((2.52 : ℝ) * (2 : ℝ) - y1 - y3 )) * (4.47 : ℝ) + yOfX (mud126xV1_t11 ((2 : ℝ) * h0) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 > (0.616 : ℝ) ∨ yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (20 : ℝ) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 < (20 : ℝ)

/-- HOL `Main_estimate` `1586903463` (main_estimate_ineq.hl:643). -/
noncomputable def mainEstimate_1586903463 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 + yOfX (flatTerm2_135x_t11 ((20 : ℝ)) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + ((0.012 : ℝ) + (0.01 : ℝ) * ((2.52 : ℝ) * (2 : ℝ) - y1 - y3 )) * (4.47 : ℝ) + (0 : ℝ) > (0.616 : ℝ) ∨ yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (20 : ℝ) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (20 : ℝ)

/-- HOL `Main_estimate` `1948775510` (main_estimate_ineq.hl:617). -/
noncomputable def mainEstimate_1948775510 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 + yOfX (flatTerm2_126x_t11 ((0 : ℝ)) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + yOfX (mud135xV1_t11 ((2 : ℝ) * h0) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 > (0.616 : ℝ) ∨ yOfX (delta135x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 < (20 : ℝ) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `5708641738` (main_estimate_ineq.hl:588). -/
noncomputable def mainEstimate_5708641738 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    let d := (20 : ℝ); ((taum y1 y2 y3 y4 y5 y6 + (0.053 : ℝ) > (0.616 : ℝ)) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > d )

/-- HOL `Main_estimate` `2565248885` (main_estimate_ineq.hl:562). -/
noncomputable def mainEstimate_2565248885 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    let d := (0 : ℝ); ((taum y1 y2 y3 y4 y5 y6 + yOfX (flatTerm2_126x_t11 d ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + yOfX (mud135xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 > (0.616 : ℝ)) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > d )

/-- HOL `Main_estimate` `5429238960` (main_estimate_ineq.hl:538). -/
noncomputable def mainEstimate_5429238960 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > (20 : ℝ) ∨ (taum y1 y2 y3 y4 y5 y6 + yOfX (mud135xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 > (0.616 : ℝ))

/-- HOL `Main_estimate` `2320951108` (main_estimate_ineq.hl:512). -/
noncomputable def mainEstimate_2320951108 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    (taum y1 y2 y3 y4 y5 y6 + yOfX (mud135xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 + (0.053 : ℝ) > (0.616 : ℝ))

/-- HOL `Main_estimate` `7997589055` (main_estimate_ineq.hl:486). -/
noncomputable def mainEstimate_7997589055 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    (taum y1 y2 y3 y4 y5 y6 + yOfX (mud126xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 + yOfX (mud135xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 > (0.616 : ℝ))

/-- HOL `Main_estimate` `5546286427` (main_estimate_ineq.hl:460). -/
noncomputable def mainEstimate_5546286427 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    let d := (0 : ℝ); ((taum y1 y2 y3 y4 y5 y6 + yOfX (flatTerm2_126x_t11 d ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 + (0.12 : ℝ) > (0.616 : ℝ)) ∨ yOfX (delta126x_t11 ((4 : ℝ) * h0 * h0) ((4 : ℝ)) ((4 : ℝ))) y1 y2 y3 y4 y5 y6 > d )

/-- HOL `Main_estimate` `7903347843` (main_estimate_ineq.hl:435). -/
noncomputable def mainEstimate_7903347843 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    (taum y1 y2 y3 y4 y5 y6 + yOfX (mud126xV1_t11 ((2 : ℝ)) ((2 : ℝ)) ((2 : ℝ))) y1 y2 y3 y4 y5 y6 - sol0 + (0.12 : ℝ) > (0.616 : ℝ))

/-- HOL `Main_estimate` `3665919985` (main_estimate_ineq.hl:418). -/
noncomputable def mainEstimate_3665919985 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    taum y1 y2 y3 y4 y5 y6 > (0.541 : ℝ)

/-- HOL `Main_estimate` `6601228004` (main_estimate_ineq.hl:396). -/
noncomputable def mainEstimate_6601228004 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.237 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX taudD2numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 > (20 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `3078028960` (main_estimate_ineq.hl:375). -/
noncomputable def mainEstimate_3078028960 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX deltaX1_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 > (20 : ℝ)

/-- HOL `Main_estimate` `1347067436` (main_estimate_ineq.hl:351). -/
noncomputable def mainEstimate_1347067436 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.237 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    yOfX taudD1numX_t11 y1 y2 y3 y4 y5 y6 > (0 : ℝ) ∨ yOfX taudD1numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ yOfX taudD2numX_t11 y1 y2 y3 y4 y5 y6 < (0 : ℝ) ∨ yOfX taudX_t11 y1 y2 y3 y4 y5 y6 > (0.12 : ℝ) ∨ deltaY y1 y2 y3 y4 y5 y6 < (20 : ℝ)

/-- HOL `Main_estimate` `2314572187` (main_estimate_ineq.hl:329). -/
noncomputable def mainEstimate_2314572187 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2.0 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (taum y1 y2 y3 y4 y5 y6 > yOfX taudX_t11 y1 y2 y3 y4 y5 y6) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (80 : ℝ))

/-- HOL `Main_estimate` `7796879304` (main_estimate_ineq.hl:307). -/
noncomputable def mainEstimate_7796879304 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2.0 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 > (80 : ℝ)) ∨ (yOfX tauResidualX_t11 y1 y2 y3 y4 y5 y6 > (0.012 : ℝ) + (0.07 : ℝ) * ((2.52 : ℝ) - y1) + (0.01 : ℝ) * ((2.52 : ℝ) * (2 : ℝ) - y2 - y3 ))

/-- HOL `Main_estimate` `6789182745` (main_estimate_ineq.hl:287). -/
noncomputable def mainEstimate_6789182745 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (3.01 : ℝ) ≤ y6 → y6 ≤ (3.237 : ℝ) →
    (dihY y1 y2 y3 y4 y5 y6 < (1.109 : ℝ))

/-- HOL `Main_estimate` `4887115291` (main_estimate_ineq.hl:268). -/
noncomputable def mainEstimate_4887115291 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    (1.75 : ℝ) < dihY y1 y2 y3 y4 y5 y6

/-- HOL `Main_estimate` `7175074394` (main_estimate_ineq.hl:236). -/
noncomputable def mainEstimate_7175074394 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (3.237 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    let tan2lower := (0.110186 : ℝ); (deltaY y1 y2 y3 y4 y5 y6 > (20 : ℝ)) ∨ ((4 : ℝ) * x1DeltaY_t11 y1 y2 y3 y4 y5 y6 < tan2lower * delta4SquaredY_t11 y1 y2 y3 y4 y5 y6)

/-- HOL `Main_estimate` `2485876245b` (main_estimate_ineq.hl:213). -/
noncomputable def mainEstimate_2485876245b : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (3.01 : ℝ) →
    (delta4Y y1 y2 y3 y4 y5 y6 > (0 : ℝ)) ∨ (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ))

/-- HOL `Main_estimate` `2485876245a` (main_estimate_ineq.hl:193). -/
noncomputable def mainEstimate_2485876245a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.52 : ℝ) → (3.0 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    delta4Y y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- HOL `Main_estimate` `4559601669b` (main_estimate_ineq.hl:172). -/
noncomputable def mainEstimate_4559601669b : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `4559601669` (main_estimate_ineq.hl:154). -/
noncomputable def mainEstimate_4559601669 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.915 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `1117202051` (main_estimate_ineq.hl:136). -/
noncomputable def mainEstimate_1117202051 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.0 : ℝ) → (3.01 : ℝ) ≤ y4 → y4 ≤ (3.01 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) →
    delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ)

/-- HOL `Main_estimate` `6843920790` (main_estimate_ineq.hl:99). -/
noncomputable def mainEstimate_6843920790 : Prop :=
  ∀ e1 e2 e3 a2 b2 c2 : ℝ,
    (1 : ℝ) ≤ e1 → e1 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ e2 → e2 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ e3 → e3 ≤ (1 : ℝ) + sol0/ Real.pi → ((2 : ℝ) / h0) ^ 2 ≤ a2 → a2 ≤ (3.01 : ℝ) ^ 2 → (2.38 : ℝ) ^ 2 ≤ b2 → b2 ≤ (15.53 : ℝ) → (2.38 : ℝ) ^ 2 ≤ c2 → c2 ≤ (15.53 : ℝ) →
    (num1 e1 e2 e3 a2 b2 c2 > (0 : ℝ))

/-- HOL `Main_estimate` `4828966562` (main_estimate_ineq.hl:79). -/
noncomputable def mainEstimate_4828966562 : Prop :=
  ∀ e1 e2 e3 a2 b2 c2 : ℝ,
    (1 : ℝ) ≤ e1 → e1 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ e2 → e2 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ e3 → e3 ≤ (1 : ℝ) + sol0/ Real.pi → ((2 : ℝ) / h0) ^ 2 ≤ a2 → a2 ≤ ((2 : ℝ) * h0) ^ 2 → ((2 : ℝ)/ h0) ^ 2 ≤ b2 → b2 ≤ (3.01 : ℝ) ^ 2 → (2.38 : ℝ) ^ 2 ≤ c2 → c2 ≤ (16.0 : ℝ) →
    (num1 e1 e2 e3 a2 b2 c2 ) > (0 : ℝ)

/-- HOL `Main_estimate` `1834976363` (main_estimate_ineq.hl:60). -/
noncomputable def mainEstimate_1834976363 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (1 : ℝ) ≤ x1 → x1 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ x2 → x2 ≤ (1 : ℝ) + sol0/ Real.pi → (1 : ℝ) ≤ x3 → x3 ≤ (1 : ℝ) + sol0/ Real.pi → ((2 : ℝ) / h0) ^ 2 ≤ x4 → x4 ≤ (15.53 : ℝ) → ((2 : ℝ) / h0) ^ 2 ≤ x5 → x5 ≤ (4 : ℝ) ^ 2 → ((2 : ℝ) / h0) ^ 2 ≤ x6 → x6 ≤ (4 : ℝ) ^ 2 →
    num1 x1 x2 x3 x4 x5 x6 > (0 : ℝ) ∨ num1 x1 x2 x3 x4 x5 x6 < (0 : ℝ) ∨ dnum1 x1 x2 x3 x4 x5 x6 < (0 : ℝ)

/-- HOL `Main_estimate` `9563139965 f` (main_estimate_ineq.hl:2676). -/
noncomputable def mainEstimate_9563139965_f : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3 : ℝ) ≤ y4 → y4 ≤ (3 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
    (taum y1 y2 y3 y4 y5 y6 > (0.115 : ℝ))

/-- HOL `Main_estimate` `9563139965 e` (main_estimate_ineq.hl:2657). -/
noncomputable def mainEstimate_9563139965_e : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3 : ℝ) ≤ y4 → y4 ≤ (3 : ℝ) → (2.467 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 →
    (taum y1 y2 y3 y4 y5 y6 > (0.467 : ℝ) - (0.115 : ℝ))

/-- HOL `Main_estimate` `9563139965 d` (main_estimate_ineq.hl:2637). -/
noncomputable def mainEstimate_9563139965_d : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3 : ℝ) ≤ y4 → y4 ≤ (3 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.472 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.472 : ℝ) →
    (taum y1 y2 y3 y4 y5 y6 + (0.5 : ℝ) * ( (8.472 : ℝ) / (2 : ℝ) - y5 - y6) > (0.467 : ℝ) / (2 : ℝ))

/-- HOL `Main_estimate` `5691615370` (main_estimate_ineq.hl:2523). -/
noncomputable def mainEstimate_5691615370 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (3.0 : ℝ) ≤ y1 → y1 ≤ (3.0 : ℝ) → (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (3.0 : ℝ) ≤ y4 → y4 ≤ (3.0 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
    (deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ)) ∨ (y2 + y3 + y5 + y6 > (8.472 : ℝ)) ∨ (y2 < y3) ∨ (y2 < y5) ∨ (y2 < y6 ) ∨ (y3 < y6)

/-- HOL `Main_estimate` `4717061266` (main_estimate_ineq.hl:1698). -/
noncomputable def mainEstimate_4717061266 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ)*h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ)*h0 → (2 : ℝ) ≤ y3 → y3 ≤ (2 : ℝ)*h0 → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ)*h0 → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ)*h0 → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ)*h0 →
    deltaY y1 y2 y3 y4 y5 y6 > (0 : ℝ)

/-- The 109 `Main_estimate` ids in registry order (HOL `Ineq.ineqs` filtered
by the `Main_estimate` tag, terminal.hl:26-34); entry for entry identical to
`Kepler.Assembly.mainNonlinearTerminalV11Ids` (IdLists.lean:369). -/
def mainNonlinearTerminalV11Ids_t11 : List String :=
  ["2125338128",
  "2445657182",
  "9096461391",
  "8495326405",
  "OMKYNLT 3336871894",
  "5541487347",
  "6833979866",
  "4010906068",
  "7881254908",
  "5026777310a",
  "5405130650",
  "3603097872",
  "2468307358",
  "2171548893",
  "4680581274 delta top issue",
  "4680581274 delta issue-cayleyR",
  "4680581274 delta issue-cayleytr",
  "4680581274 delta issue-cayleytr0",
  "4680581274 2x",
  "4680581274 1x",
  "5550839403 delta",
  "5550839403",
  "8405387449",
  "9368433105",
  "5557288534 delta",
  "5557288534",
  "1348932091 delta",
  "1348932091",
  "2073661826",
  "6184614449",
  "5202826650 a",
  "4821120729",
  "8631418063",
  "8346775862",
  "6762190381",
  "7550003505 4 4 4",
  "7550003505 3 4 4",
  "7550003505 3 3 4",
  "7550003505 3 3 3",
  "7550003505 2 4 4",
  "7550003505 2 3 4",
  "7550003505 2 3 3",
  "7550003505 2 2 4",
  "7550003505 2 2 3",
  "7550003505 2 2 2",
  "7550003505 1 4 4",
  "7550003505 1 3 4",
  "7550003505 1 3 3",
  "7550003505 1 2 4",
  "7550003505 1 2 3",
  "7550003505 1 2 2",
  "7550003505 1 1 4",
  "7550003505 1 1 3",
  "7550003505 1 1 2",
  "7550003505 1 1 1",
  "7550003505 0 4 4",
  "7550003505 0 3 4",
  "7550003505 0 3 3",
  "7550003505 0 2 4",
  "7550003505 0 2 3",
  "7550003505 0 2 2",
  "7550003505 0 1 4",
  "7550003505 0 1 3",
  "7550003505 0 1 2",
  "7550003505 0 1 1",
  "7550003505 0 0 4",
  "7550003505 0 0 3",
  "7550003505 0 0 2",
  "7550003505 0 0 1",
  "7550003505 0 0 0",
  "5744538693",
  "7823243247",
  "9692636487",
  "6877738680",
  "7439076204",
  "6459846571",
  "1008824382",
  "8875146520",
  "1586903463",
  "1948775510",
  "5708641738",
  "2565248885",
  "5429238960",
  "2320951108",
  "7997589055",
  "5546286427",
  "7903347843",
  "3665919985",
  "6601228004",
  "3078028960",
  "1347067436",
  "2314572187",
  "7796879304",
  "6789182745",
  "4887115291",
  "7175074394",
  "2485876245b",
  "2485876245a",
  "4559601669b",
  "4559601669",
  "1117202051",
  "6843920790",
  "4828966562",
  "1834976363",
  "9563139965 f",
  "9563139965 e",
  "9563139965 d",
  "5691615370",
  "4717061266"]

set_option maxRecDepth 2048 in
/-- Registry length pinned at generation time (`rfl`). -/
theorem mainNonlinearTerminalV11Ids_t11_length :
    mainNonlinearTerminalV11Ids_t11.length = 109 := rfl

/-- HOL `get_main_nonlinear` (terminal.hl:26-44): the `Main_estimate`
statement selected by its `idv`.  Unknown ids fall back to `True` (the HOL
lookup is partial; the domain invariant is `id ∈ mainNonlinearTerminalV11Ids_t11`). -/
noncomputable def get_main_nonlinear (id : String) : Prop :=
  match id with
  | "2125338128" => mainEstimate_2125338128
  | "2445657182" => mainEstimate_2445657182
  | "9096461391" => mainEstimate_9096461391
  | "8495326405" => mainEstimate_8495326405
  | "OMKYNLT 3336871894" => mainEstimate_OMKYNLT_3336871894
  | "5541487347" => mainEstimate_5541487347
  | "6833979866" => mainEstimate_6833979866
  | "4010906068" => mainEstimate_4010906068
  | "7881254908" => mainEstimate_7881254908
  | "5026777310a" => mainEstimate_5026777310a
  | "5405130650" => mainEstimate_5405130650
  | "3603097872" => mainEstimate_3603097872
  | "2468307358" => mainEstimate_2468307358
  | "2171548893" => mainEstimate_2171548893
  | "4680581274 delta top issue" => mainEstimate_4680581274_delta_top_issue
  | "4680581274 delta issue-cayleyR" => mainEstimate_4680581274_delta_issue_cayleyR
  | "4680581274 delta issue-cayleytr" => mainEstimate_4680581274_delta_issue_cayleytr
  | "4680581274 delta issue-cayleytr0" => mainEstimate_4680581274_delta_issue_cayleytr0
  | "4680581274 2x" => mainEstimate_4680581274_2x
  | "4680581274 1x" => mainEstimate_4680581274_1x
  | "5550839403 delta" => mainEstimate_5550839403_delta
  | "5550839403" => mainEstimate_5550839403
  | "8405387449" => mainEstimate_8405387449
  | "9368433105" => mainEstimate_9368433105
  | "5557288534 delta" => mainEstimate_5557288534_delta
  | "5557288534" => mainEstimate_5557288534
  | "1348932091 delta" => mainEstimate_1348932091_delta
  | "1348932091" => mainEstimate_1348932091
  | "2073661826" => mainEstimate_2073661826
  | "6184614449" => mainEstimate_6184614449
  | "5202826650 a" => mainEstimate_5202826650_a
  | "4821120729" => mainEstimate_4821120729
  | "8631418063" => mainEstimate_8631418063
  | "8346775862" => mainEstimate_8346775862
  | "6762190381" => mainEstimate_6762190381
  | "7550003505 4 4 4" => mainEstimate_7550003505_4_4_4
  | "7550003505 3 4 4" => mainEstimate_7550003505_3_4_4
  | "7550003505 3 3 4" => mainEstimate_7550003505_3_3_4
  | "7550003505 3 3 3" => mainEstimate_7550003505_3_3_3
  | "7550003505 2 4 4" => mainEstimate_7550003505_2_4_4
  | "7550003505 2 3 4" => mainEstimate_7550003505_2_3_4
  | "7550003505 2 3 3" => mainEstimate_7550003505_2_3_3
  | "7550003505 2 2 4" => mainEstimate_7550003505_2_2_4
  | "7550003505 2 2 3" => mainEstimate_7550003505_2_2_3
  | "7550003505 2 2 2" => mainEstimate_7550003505_2_2_2
  | "7550003505 1 4 4" => mainEstimate_7550003505_1_4_4
  | "7550003505 1 3 4" => mainEstimate_7550003505_1_3_4
  | "7550003505 1 3 3" => mainEstimate_7550003505_1_3_3
  | "7550003505 1 2 4" => mainEstimate_7550003505_1_2_4
  | "7550003505 1 2 3" => mainEstimate_7550003505_1_2_3
  | "7550003505 1 2 2" => mainEstimate_7550003505_1_2_2
  | "7550003505 1 1 4" => mainEstimate_7550003505_1_1_4
  | "7550003505 1 1 3" => mainEstimate_7550003505_1_1_3
  | "7550003505 1 1 2" => mainEstimate_7550003505_1_1_2
  | "7550003505 1 1 1" => mainEstimate_7550003505_1_1_1
  | "7550003505 0 4 4" => mainEstimate_7550003505_0_4_4
  | "7550003505 0 3 4" => mainEstimate_7550003505_0_3_4
  | "7550003505 0 3 3" => mainEstimate_7550003505_0_3_3
  | "7550003505 0 2 4" => mainEstimate_7550003505_0_2_4
  | "7550003505 0 2 3" => mainEstimate_7550003505_0_2_3
  | "7550003505 0 2 2" => mainEstimate_7550003505_0_2_2
  | "7550003505 0 1 4" => mainEstimate_7550003505_0_1_4
  | "7550003505 0 1 3" => mainEstimate_7550003505_0_1_3
  | "7550003505 0 1 2" => mainEstimate_7550003505_0_1_2
  | "7550003505 0 1 1" => mainEstimate_7550003505_0_1_1
  | "7550003505 0 0 4" => mainEstimate_7550003505_0_0_4
  | "7550003505 0 0 3" => mainEstimate_7550003505_0_0_3
  | "7550003505 0 0 2" => mainEstimate_7550003505_0_0_2
  | "7550003505 0 0 1" => mainEstimate_7550003505_0_0_1
  | "7550003505 0 0 0" => mainEstimate_7550003505_0_0_0
  | "5744538693" => mainEstimate_5744538693
  | "7823243247" => mainEstimate_7823243247
  | "9692636487" => mainEstimate_9692636487
  | "6877738680" => mainEstimate_6877738680
  | "7439076204" => mainEstimate_7439076204
  | "6459846571" => mainEstimate_6459846571
  | "1008824382" => mainEstimate_1008824382
  | "8875146520" => mainEstimate_8875146520
  | "1586903463" => mainEstimate_1586903463
  | "1948775510" => mainEstimate_1948775510
  | "5708641738" => mainEstimate_5708641738
  | "2565248885" => mainEstimate_2565248885
  | "5429238960" => mainEstimate_5429238960
  | "2320951108" => mainEstimate_2320951108
  | "7997589055" => mainEstimate_7997589055
  | "5546286427" => mainEstimate_5546286427
  | "7903347843" => mainEstimate_7903347843
  | "3665919985" => mainEstimate_3665919985
  | "6601228004" => mainEstimate_6601228004
  | "3078028960" => mainEstimate_3078028960
  | "1347067436" => mainEstimate_1347067436
  | "2314572187" => mainEstimate_2314572187
  | "7796879304" => mainEstimate_7796879304
  | "6789182745" => mainEstimate_6789182745
  | "4887115291" => mainEstimate_4887115291
  | "7175074394" => mainEstimate_7175074394
  | "2485876245b" => mainEstimate_2485876245b
  | "2485876245a" => mainEstimate_2485876245a
  | "4559601669b" => mainEstimate_4559601669b
  | "4559601669" => mainEstimate_4559601669
  | "1117202051" => mainEstimate_1117202051
  | "6843920790" => mainEstimate_6843920790
  | "4828966562" => mainEstimate_4828966562
  | "1834976363" => mainEstimate_1834976363
  | "9563139965 f" => mainEstimate_9563139965_f
  | "9563139965 e" => mainEstimate_9563139965_e
  | "9563139965 d" => mainEstimate_9563139965_d
  | "5691615370" => mainEstimate_5691615370
  | "4717061266" => mainEstimate_4717061266
  | _ => True

/-- HOL `main_nonlinear_terminal_v11` (terminal.hl:24-44): the closed
conjunction of the 109 `Main_estimate` entries in registry order, built from
the per-id accessor exactly as HOL `end_itlist (curry mk_conj)` builds it.
T0 status: the placeholder body is gone, but this proposition is NOT proved — the 109
named `mainEstimate_*` defs are the countable statement debts. -/
def main_nonlinear_terminal_v11 : Prop :=
  ∀ id ∈ mainNonlinearTerminalV11Ids_t11, get_main_nonlinear id

/-- Accessor, HOL `get_main_nonlinear "<idv>"` consumption pattern. -/
theorem get_main_nonlinear_of_mem {id : String} (h : main_nonlinear_terminal_v11)
    (hid : id ∈ mainNonlinearTerminalV11Ids_t11) : get_main_nonlinear id :=
  h id hid

/-- T0 sample accessor (4717061266): the first `A`-batch entry, consumed by
the same pattern HOL uses (`get_main_nonlinear "<idv>"`).  The certificate
glue (`C4717061266_pos` -> this statement) is the T1 work order; it needs the
553-shard case build, so it is NOT imported here. -/
theorem main_nonlinear_terminal_v11_4717061266 (h : main_nonlinear_terminal_v11) :
    mainEstimate_4717061266 :=
  h "4717061266" (by simp [mainNonlinearTerminalV11Ids_t11])

/-- The accessor equation for the sample id (`rfl`). -/
theorem get_main_nonlinear_4717061266 :
    get_main_nonlinear "4717061266" = mainEstimate_4717061266 := rfl

/-- T0 sample: the EAR_DELTA_X4 consumption pattern (terminal.hl:2279) uses
two ids; the same accessor extracts both. -/
theorem main_nonlinear_terminal_v11_EAR_DELTA_X4_inputs
    (h : main_nonlinear_terminal_v11) :
    mainEstimate_8346775862 ∧ mainEstimate_8631418063 :=
  ⟨h "8346775862" (by simp [mainNonlinearTerminalV11Ids_t11]),
    h "8631418063" (by simp [mainNonlinearTerminalV11Ids_t11])⟩


/-! ## Conclusions, part 1 (appendix.hl:25-59, 679-714, 1089-1108) -/

/-- HOL `FZIOTEF_REFL` (appendix.hl:1089). -/
theorem FZIOTEF_REFL (S : Set ScsV39) (h : ∀ s ∈ S, isScsV39 s) :
    scsArrowV39 S S := by
  refine ⟨h, ?_⟩
  by_cases hex : ∃ s ∈ S, MMsV39 s ≠ ∅
  · exact Or.inr hex
  · exact Or.inl fun s hs => by
      by_contra hne
      exact hex ⟨s, hs, hne⟩

/-- HOL `FZIOTEF_TRANS` (appendix.hl:1098). -/
theorem FZIOTEF_TRANS (S1 S2 S3 : Set ScsV39) (h12 : scsArrowV39 S1 S2)
    (h23 : scsArrowV39 S2 S3) : scsArrowV39 S1 S3 := by
  refine ⟨h23.1, ?_⟩
  by_cases hex1 : ∃ s ∈ S1, MMsV39 s ≠ ∅
  · obtain ⟨s, hs1, hsne⟩ := hex1
    rcases h12.2 with hempty12 | ⟨t, ht2, htne⟩
    · exact absurd (hempty12 s hs1) hsne
    rcases h23.2 with hempty23 | ⟨u, hu3, hune⟩
    · exact absurd (hempty23 t ht2) htne
    · exact Or.inr ⟨u, hu3, hune⟩
  · exact Or.inl fun s hs1 => by
      by_contra hne
      exact hex1 ⟨s, hs1, hne⟩

/-! ### JKQEWGV1 in-file discharge kit (lane jkqewgv1-w1, 2026-11-13)

Direct curvature route ported verbatim from the `w5sg4_*` / `w3sg_*` /
`w2sg_*` private blocks of `LocalAuto23.lean` (scsgeneric-w5b4, landed
2026-11-03, all pieces standard three there; only renames plus the
`la1periodic_mod` reuse in `jkqw1_range_periodic_image`). Every consumer
definition (`solLocal`, `tauFun`, `azimInFan`, `rhoFun`, `dsvV39`,
`taustarV39`, `cstab`, `ballAnnulus`, `Periodic` here; `sol0`, `setSum`,
`h0` via `PackingAuto2`; `azim_nonneg` via `Kepler.Geom`) is already in this
file's import closure, so no new import is needed. HOL's 3,307-line
`JKQEWGV.hl` stable-system + `GBYCPXS` case machine (k = 4/5/6) is bypassed
exactly as in `JKQEWGV1_p23`: negative taustar forces
`solLocal < 9/10 + 4 * sol0 < pi`. -/

/-- A periodic sequence has range equal to its first `k` values
(`range_periodic_image_p23`, LocalAuto23). -/
private theorem jkqw1_range_periodic_image {α : Type u} (vv : ℕ → α) (k : ℕ)
    (hk0 : 0 < k) (hp : Periodic vv k) : Set.range vv = vv '' Set.Iio k := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i % k, Set.mem_Iio.mpr (Nat.mod_lt i hk0), (la1periodic_mod hp i).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- `0 <= sol0` (`w2sg_sol0_nonneg`, LocalAuto23). -/
private theorem jkqw1_sol0_nonneg : 0 ≤ sol0 := by
  have hb : Real.arcsin (1/3 : ℝ) ≤ Real.pi / 6 := by
    have h2 : Real.arcsin (1/3 : ℝ) ≤ Real.arcsin (1/2 : ℝ) :=
      Real.arcsin_le_arcsin (by norm_num)
    have h3 : Real.arcsin (1/2 : ℝ) = Real.pi / 6 := by
      rw [show (1/2 : ℝ) = Real.sin (Real.pi / 6) from Real.sin_pi_div_six.symm,
        Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
    rw [h3] at h2
    exact h2
  rw [show sol0 = 3 * (Real.pi / 2 - Real.arcsin (1/3 : ℝ)) - Real.pi from by
    unfold sol0; rw [Real.arccos_eq_pi_div_two_sub_arcsin]]
  linarith

/-- Ball-annulus membership gives norm at least two (`w2sg_norm_ge_two`). -/
private theorem jkqw1_norm_ge_two (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (m : ℕ) : (2:ℝ) ≤ norm (vv m) := by
  have h1 : vv m ∈ ballAnnulus := hBB.1 (Set.mem_range.mpr ⟨m, rfl⟩)
  obtain ⟨-, h2⟩ := h1
  rw [Metric.mem_ball, dist_zero_right] at h2
  exact le_of_not_gt h2

/-- `rhoFun y >= 1` for `y >= 2` (`w2sg_rhoFun_ge_one`). -/
private theorem jkqw1_rhoFun_ge_one {y : ℝ} (hy : 2 ≤ y) : (1:ℝ) ≤ rhoFun y := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hd1 : (0:ℝ) ≤ 1 / (2 * h0 - 2) :=
    div_nonneg (by norm_num) (by norm_num [h0])
  have hd2 : (0:ℝ) ≤ (1 / (2 * h0 - 2)) * (1 / Real.pi) :=
    mul_nonneg hd1 (div_nonneg (by norm_num) hpi.le)
  have hy2 : (0:ℝ) ≤ y - 2 := by linarith
  unfold rhoFun
  have hterm : (0:ℝ) ≤ (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2) :=
    mul_nonneg (mul_nonneg hd2 jkqw1_sol0_nonneg) hy2
  linarith

/-- The `dsv` upper bound (`w3sg_dsv_le`, LocalAuto23). -/
private theorem jkqw1_dsv_le (s : ScsV39) (vv : ℕ → V3) (hs : isScsV39 s)
    (hk : 3 < s.k) (hBB : BBsV39 s vv) : dsvV39 s vv ≤ s.d := by
  obtain ⟨hd09, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbc, -, -, -⟩ := hs
  have hne : ¬ isEarV39 s := by
    intro hc
    obtain ⟨-, -, hkear, -, -, -⟩ := hc
    omega
  have hsum : (0:ℝ) ≤ setSum {i : ℕ | i < s.k ∧ s.J i (i + 1)}
      (fun i => cstab - dist (vv i) (vv (i + 1))) := by
    rw [setSum]
    split
    · rename_i hfin
      refine Finset.sum_nonneg ?_
      intro i hi
      have hmem := hfin.mem_toFinset.mp hi
      obtain ⟨hik, hj⟩ := hmem
      have hdle := (hBB.2.2.1 i (i + 1)).2
      have hcb := hbc i hk
      exact sub_nonneg.mpr (le_trans hdle hcb)
    · exact le_refl 0
  unfold dsvV39
  rw [if_neg hne]
  linarith

/-- `sin (pi/12) = (sqrt 6 - sqrt 2)/4` (`w5sg4_sin_pi_twelve`). -/
private theorem jkqw1_sin_pi_twelve : Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2 : ℝ) / 4 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num) 3, show (2:ℝ) * 3 = 6 from by norm_num]
  have h : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by linarith [Real.pi_pos]
  rw [h, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.sin_pi_div_four, Real.cos_pi_div_four, h6]
  ring

/-- `cos (pi/12) = (sqrt 6 + sqrt 2)/4` (`w5sg4_cos_pi_twelve`). -/
private theorem jkqw1_cos_pi_twelve : Real.cos (Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2 : ℝ) / 4 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num) 3, show (2:ℝ) * 3 = 6 from by norm_num]
  have h : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by linarith [Real.pi_pos]
  rw [h, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_four, Real.sin_pi_div_four, h6]
  ring

/-- `43 sqrt 6 - 37 sqrt 2 < 160/3` (`w5sg4_sqrt_key`). -/
private theorem jkqw1_sqrt_key : 43 * Real.sqrt 6 - 37 * Real.sqrt 2 < 160 / 3 := by
  have s6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by positivity)
  have s2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by positivity)
  have m62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (show (0:ℝ) ≤ 6 by norm_num) 2,
      show (6:ℝ) * 2 = 4 * 3 from by norm_num,
      Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num) 3,
      show (Real.sqrt 4 : ℝ) = 2 from by
        rw [show (4:ℝ) = 2 ^ 2 from by norm_num, Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]]
  have hexp : (43 * Real.sqrt 6 - 37 * Real.sqrt 2 : ℝ)^2
      = 13832 - 6364 * Real.sqrt 3 := by
    have he : (43 * Real.sqrt 6 - 37 * Real.sqrt 2 : ℝ)^2
        = 43^2 * (Real.sqrt 6)^2 + 37^2 * (Real.sqrt 2)^2
          - 2 * (43 * Real.sqrt 6) * (37 * Real.sqrt 2) := by ring
    rw [he, s6, s2]
    linear_combination (-(2 * 43 * 37)) * m62
  have h3 : (98888 / 57276 : ℝ) < Real.sqrt 3 := by
    have hsq : ((98888 / 57276 : ℝ))^2 < 3 := by norm_num
    have hpos : 0 ≤ (98888 / 57276 : ℝ) := by norm_num
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq hpos] at h
  have hpos : 0 < 43 * Real.sqrt 6 - 37 * Real.sqrt 2 := by
    have hs37 : Real.sqrt (37 ^ 2) = 37 := Real.sqrt_sq (show (0:ℝ) ≤ 37 by norm_num)
    have hs43 : Real.sqrt (43 ^ 2) = 43 := Real.sqrt_sq (show (0:ℝ) ≤ 43 by norm_num)
    have h1 : Real.sqrt ((37:ℝ)^2 * 2) < Real.sqrt ((43:ℝ)^2 * 6) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rw [Real.sqrt_mul (show (0:ℝ) ≤ (37:ℝ)^2 by norm_num) 2, hs37,
      Real.sqrt_mul (show (0:ℝ) ≤ (43:ℝ)^2 by norm_num) 6, hs43] at h1
    linarith
  have hsq : (43 * Real.sqrt 6 - 37 * Real.sqrt 2 : ℝ)^2 < (160/3 : ℝ)^2 := by
    rw [hexp]; linarith
  nlinarith [hpos]

/-- The arcsin lower bound `pi/12 + 3/40 < arcsin (1/3)`
(`w5sg4_arcsin_third_gt`). -/
private theorem jkqw1_arcsin_third_gt : Real.pi / 12 + 3 / 40 < Real.arcsin (1 / 3 : ℝ) := by
  have htsin := jkqw1_sin_pi_twelve
  have htc := jkqw1_cos_pi_twelve
  have hkey := jkqw1_sqrt_key
  have hmain : (Real.sqrt 6 - Real.sqrt 2 : ℝ) / 4
      + (Real.sqrt 6 + Real.sqrt 2 : ℝ) / 4 * (3 / 40) < 1 / 3 := by linarith
  have hp0 : 0 ≤ Real.pi / 12 + 3 / 40 := by linarith [Real.pi_pos]
  have hp1 : Real.pi / 12 + 3 / 40 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsinpos : 0 ≤ Real.sin (Real.pi / 12 + 3 / 40) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hbound : Real.sin (Real.pi / 12 + 3 / 40) < 1 / 3 := by
    have hadd : Real.sin (Real.pi / 12 + 3 / 40)
        = Real.sin (Real.pi / 12) * Real.cos (3 / 40)
          + Real.cos (Real.pi / 12) * Real.sin (3 / 40) := Real.sin_add _ _
    have hc1 : Real.cos (3 / 40 : ℝ) ≤ 1 := Real.cos_le_one _
    have hs1 : Real.sin (3 / 40 : ℝ) ≤ 3 / 40 := le_of_lt (Real.sin_lt (by norm_num))
    have hsqpos : 0 ≤ (Real.sqrt 6 - Real.sqrt 2 : ℝ) / 4 := by
      have h2 : (Real.sqrt (2:ℝ)) < Real.sqrt 6 :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith [Real.sqrt_nonneg 2]
    have hsqpos2 : 0 ≤ (Real.sqrt 6 + Real.sqrt 2 : ℝ) / 4 := by positivity
    have hp1' : (Real.sqrt 6 - Real.sqrt 2 : ℝ) / 4 * Real.cos (3 / 40)
        ≤ (Real.sqrt 6 - Real.sqrt 2 : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_left hc1 hsqpos
      rwa [mul_one] at h
    have hp2' : (Real.sqrt 6 + Real.sqrt 2 : ℝ) / 4 * Real.sin (3 / 40)
        ≤ (Real.sqrt 6 + Real.sqrt 2 : ℝ) / 4 * (3 / 40) :=
      mul_le_mul_of_nonneg_left hs1 hsqpos2
    rw [hadd, htsin, htc]
    linarith
  have hneg : -(Real.pi / 2) ≤ Real.pi / 12 + 3 / 40 := by linarith [Real.pi_pos]
  have hlt := Real.arcsin_lt_arcsin (by linarith : (-1:ℝ) ≤ Real.sin (Real.pi / 12 + 3 / 40))
    hbound (by norm_num : (1 / 3 : ℝ) ≤ 1)
  rw [Real.arcsin_sin hneg hp1] at hlt
  linarith

/-- `9/10 + 4 sol0 < pi` (`w5sg4_nine_add_4sol0_lt_pi`). -/
private theorem jkqw1_nine_add_4sol0_lt_pi : 9 / 10 + 4 * sol0 < Real.pi := by
  have harc := jkqw1_arcsin_third_gt
  have hsol : sol0 = 3 * (Real.pi / 2 - Real.arcsin (1/3 : ℝ)) - Real.pi := by
    unfold sol0
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  rw [hsol]
  linarith

/-- Shift by multiples of the period (`w5sg4_vv_shift`). -/
private theorem jkqw1_vv_shift {α : Type*} {vv : ℕ → α} {k : ℕ}
    (hper : ∀ i, vv (i + k) = vv i) : ∀ m r : ℕ, vv (m * k + r) = vv r := by
  intro m
  induction m with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    have he : (n + 1) * k + r = (n * k + r) + k := by ring
    rw [he, hper, ih r]

/-- Darts are unchanged under index reduction mod `s.k` (`w5sg4_dart_mod`). -/
private theorem jkqw1_dart_mod {s : ScsV39} {vv : ℕ → V3} (hper : Periodic vv s.k)
    (i : ℕ) : (vv (i % s.k), vv (i % s.k + 1)) = (vv i, vv (i + 1)) := by
  have h1 := jkqw1_vv_shift (by intro j; exact hper j) (i / s.k) (i % s.k)
  have h2 := jkqw1_vv_shift (by intro j; exact hper j) (i / s.k) (i % s.k + 1)
  have hda : s.k * (i / s.k) + i % s.k = i := Nat.div_add_mod i s.k
  have heq : (i / s.k) * s.k + i % s.k = i := by rw [Nat.mul_comm]; omega
  have heq2 : (i / s.k) * s.k + (i % s.k + 1) = i + 1 := by rw [Nat.mul_comm]; omega
  have hv1 : vv i = vv (i % s.k) := (h1.symm.trans (by rw [heq])).symm
  have hv2 : vv (i + 1) = vv (i % s.k + 1) := (h2.symm.trans (by rw [heq2])).symm
  rw [hv1, hv2]

/-- `vv` is injective below `s.k` (`w5sg4_vv_inj`). -/
private theorem jkqw1_vv_inj {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
    (hBB : BBsV39 s vv) {i j : ℕ} (hi : i < s.k) (hj : j < s.k)
    (hne : i ≠ j) : vv i ≠ vv j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag, -, -, -, -, -⟩ := hs
  have hdist : s.a i j ≤ dist (vv i) (vv j) := (hBB.2.2.1 i j).1
  have h2 : (2:ℝ) ≤ s.a i j := hdiag i j ⟨hi, hj, hne⟩
  intro heq
  rw [heq, dist_self] at hdist
  linarith

/-- Dart injectivity below `s.k` (`w5sg4_dart_inj`). -/
private theorem jkqw1_dart_inj {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
    (hBB : BBsV39 s vv) {i j : ℕ} (hi : i < s.k) (hj : j < s.k)
    (heq : (vv i, vv (i + 1)) = (vv j, vv (j + 1))) : i = j := by
  simp only [Prod.mk.injEq] at heq
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd heq.1 (jkqw1_vv_inj hs hBB hi hj (by omega))
  · exact h
  · exact absurd heq.1.symm (jkqw1_vv_inj hs hBB hj hi (by omega))

/-- The dart range has `s.k` elements (`w5sg4_F_ncard`). -/
private theorem jkqw1_F_ncard {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
    (hBB : BBsV39 s vv) :
    Set.ncard (Set.range fun i : ℕ => (vv i, vv (i + 1))) = s.k := by
  have hk3 : 3 ≤ s.k := hs.2.1
  refine Set.ncard_eq_of_bijective (fun i (_ : i < s.k) => (vv i, vv (i + 1)))
    (fun d hd => ?_) (fun i hi => ⟨i, rfl⟩) (fun i j hi hj heq => jkqw1_dart_inj hs hBB hi hj heq)
  · obtain ⟨i, rfl⟩ := hd
    exact ⟨i % s.k, Nat.mod_lt i (by omega), jkqw1_dart_mod hBB.2.1 i⟩

/-- `setSum` over the dart range is the `s.k`-sample sum (`w5sg4_setSum_F`). -/
private theorem jkqw1_setSum_F {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
    (hBB : BBsV39 s vv)
    (hfinFF : (Set.range fun i : ℕ => (vv i, vv (i + 1))).Finite)
    (E : Set (Set V3)) (g : V3 × V3 → ℝ) :
    setSum (Set.range fun i : ℕ => (vv i, vv (i + 1))) g
      = ∑ i ∈ Finset.range s.k, g (vv i, vv (i + 1)) := by
  have hk3 : 3 ≤ s.k := hs.2.1
  rw [setSum, dif_pos hfinFF]
  have himg : hfinFF.toFinset = Finset.image (fun i : ℕ => (vv i, vv (i + 1)))
      (Finset.range s.k) := by
    ext d
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_image, Set.mem_range, Finset.mem_range]
    refine ⟨fun hd => ?_, fun ⟨i, hi, hd'⟩ => ⟨i, hd'⟩⟩
    obtain ⟨i, rfl⟩ := hd
    have hm : i % s.k < s.k := Nat.mod_lt i (by omega)
    exact ⟨i % s.k, hm, jkqw1_dart_mod hBB.2.1 i⟩
  rw [himg, Finset.sum_image]
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  simp only [] at heq
  exact jkqw1_dart_inj hs hBB hi hj heq

/-- Sum of `f i - pi` over a range (`w5sg4_sum_pi`). -/
private theorem jkqw1_sum_pi {f : ℕ → ℝ} {k : ℕ} :
    (∑ i ∈ Finset.range k, (f i - Real.pi))
      = (∑ i ∈ Finset.range k, f i) - Real.pi * k := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- `azimInFan` is nonnegative (`w5sg4_azimInFan_nonneg`). -/
private theorem jkqw1_azimInFan_nonneg (d : V3 × V3) (E : Set (Set V3)) :
    0 ≤ azimInFan d E := by
  unfold azimInFan
  split_ifs
  · exact azim_nonneg 0 d.1 d.2 _
  · positivity

/-- The curvature core: negative taustar gives `solLocal < 9/10 + 4 * sol0`
(direct route, no `JKQEWGV1` consumption; `w5sg4_solLocal_lt`). -/
private theorem jkqw1_solLocal_lt {s : ScsV39} {vv : ℕ → V3} (hs : isScsV39 s)
    (hBB : BBsV39 s vv) (hk : 3 < s.k)
    (hta : tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)})
        (Set.range fun i : ℕ => (vv i, vv (i + 1))) - dsvV39 s vv < 0)
    (hfinFF : (Set.range fun i : ℕ => (vv i, vv (i + 1))).Finite) :
    solLocal (Set.range fun i : ℕ => {vv i, vv (i + 1)})
        (Set.range fun i : ℕ => (vv i, vv (i + 1))) < 9 / 10 + 4 * sol0 := by
  have hsd := hs.1
  have hk6 := hs.2.2.1
  have hdsv := jkqw1_dsv_le s vv hs hk hBB
  have hcard0 := jkqw1_F_ncard hs hBB
  have hsol : solLocal (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) = 2 * Real.pi + setSum (Set.range fun i : ℕ => (vv i, vv (i + 1))) (fun d => azimInFan d (Set.range fun i : ℕ => {vv i, vv (i + 1)}) - Real.pi) := rfl
  have htaufun : tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1)))
      = setSum (Set.range fun i : ℕ => (vv i, vv (i + 1))) (fun d => rhoFun (norm d.1) * azimInFan d (Set.range fun i : ℕ => {vv i, vv (i + 1)}))
        - (Real.pi + sol0) * (((Set.range fun i : ℕ => (vv i, vv (i + 1))).ncard - 2 : ℕ) : ℝ) := rfl
  have hsum1 := jkqw1_setSum_F hs hBB hfinFF (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (fun d => rhoFun (norm d.1) * azimInFan d (Set.range fun i : ℕ => {vv i, vv (i + 1)}))
  have hsum2 := jkqw1_setSum_F hs hBB hfinFF (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (fun d => azimInFan d (Set.range fun i : ℕ => {vv i, vv (i + 1)}))
  have h1 := jkqw1_setSum_F hs hBB hfinFF (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (fun d => azimInFan d (Set.range fun i : ℕ => {vv i, vv (i + 1)}) - Real.pi)
  have hρ : ∀ i : ℕ, azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)})
      ≤ rhoFun (norm (vv i, vv (i + 1)).1) * azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) := by
    intro i
    have h2 : (2:ℝ) ≤ norm (vv i, vv (i + 1)).1 := jkqw1_norm_ge_two s vv hBB i
    have hρ1 := jkqw1_rhoFun_ge_one h2
    have haz : 0 ≤ azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) := jkqw1_azimInFan_nonneg _ (Set.range fun i : ℕ => {vv i, vv (i + 1)})
    calc azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)})
        = azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) * 1 := (mul_one _).symm
      _ ≤ azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) * rhoFun (norm (vv i, vv (i + 1)).1) :=
          mul_le_mul_of_nonneg_left hρ1 haz
      _ = rhoFun (norm (vv i, vv (i + 1)).1) * azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) := mul_comm _ _
  have hSum : ∑ i ∈ Finset.range s.k, azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)})
      ≤ ∑ i ∈ Finset.range s.k, rhoFun (norm (vv i, vv (i + 1)).1) * azimInFan (vv i, vv (i + 1)) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) :=
    by refine Finset.sum_le_sum fun i _ => ?_; exact hρ i
  rcases (by omega : s.k = 4 ∨ s.k = 5 ∨ s.k = 6) with hkc | hkc | hkc
  · rw [hkc] at hsum1 hsum2 h1 hSum hcard0
    rw [jkqw1_sum_pi] at h1
    norm_num at h1
    have hcast : (((Set.range fun i : ℕ => (vv i, vv (i + 1))).ncard - 2 : ℕ) : ℝ) = 2 := by rw [hcard0]; norm_num
    have htauge : solLocal (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) - 2 * sol0 ≤ tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) := by
      rw [htaufun, hcast]
      linarith [hsum1, hSum, hsum2, h1, hsol]
    linarith [htauge, hta, hdsv, hsd, jkqw1_nine_add_4sol0_lt_pi, jkqw1_sol0_nonneg]
  · rw [hkc] at hsum1 hsum2 h1 hSum hcard0
    rw [jkqw1_sum_pi] at h1
    norm_num at h1
    have hcast : (((Set.range fun i : ℕ => (vv i, vv (i + 1))).ncard - 2 : ℕ) : ℝ) = 3 := by rw [hcard0]; norm_num
    have htauge : solLocal (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) - 3 * sol0 ≤ tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) := by
      rw [htaufun, hcast]
      linarith [hsum1, hSum, hsum2, h1, hsol]
    linarith [htauge, hta, hdsv, hsd, jkqw1_nine_add_4sol0_lt_pi, jkqw1_sol0_nonneg]
  · rw [hkc] at hsum1 hsum2 h1 hSum hcard0
    rw [jkqw1_sum_pi] at h1
    norm_num at h1
    have hcast : (((Set.range fun i : ℕ => (vv i, vv (i + 1))).ncard - 2 : ℕ) : ℝ) = 4 := by rw [hcard0]; norm_num
    have htauge : solLocal (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) - 4 * sol0 ≤ tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)}) (Set.range fun i : ℕ => (vv i, vv (i + 1))) := by
      rw [htaufun, hcast]
      linarith [hsum1, hSum, hsum2, h1, hsol]
    linarith [htauge, hta, hdsv, hsd, jkqw1_nine_add_4sol0_lt_pi]

/-- HOL `JKQEWGV1_concl` (appendix.hl:690): negative taustar forces the
local solid angle under pi. Discharged in file (2026-11-13) by the direct
curvature route (`jkqw1_*` kit below): `solLocal < 9/10 + 4 * sol0 < pi`. -/
theorem JKQEWGV1_concl : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s → BBsV39 s vv →
    taustarV39 s vv < 0 → 3 < s.k →
    solLocal (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) < Real.pi := by
  intro s vv hs hBB hta hk
  obtain ⟨hann, hper, hdist, h4⟩ := hBB
  rcases h4 with hkle3 | hclf
  · omega
  have hk' : ¬(s.k ≤ 3) := by omega
  have hta' : tauFun (Set.range vv) (Set.range fun i : ℕ => {vv i, vv (i + 1)})
      (Set.range fun i : ℕ => (vv i, vv (i + 1))) - dsvV39 s vv < 0 := by
    have h := hta
    rw [taustarV39, if_neg hk'] at h
    exact h
  have hper2 : Periodic (fun i : ℕ => (vv i, vv (i + 1))) s.k := by
    intro i
    have h2 : vv (i + s.k + 1) = vv (i + 1) := by
      rw [Nat.add_right_comm i s.k 1]
      exact hper (i + 1)
    show (vv (i + s.k), vv (i + s.k + 1)) = (vv i, vv (i + 1))
    rw [hper i, h2]
  have hfinFF : (Set.range fun i : ℕ => (vv i, vv (i + 1))).Finite := by
    rw [jkqw1_range_periodic_image (fun i : ℕ => (vv i, vv (i + 1))) s.k (by omega) hper2]
    exact (Set.finite_Iio s.k).image (fun i : ℕ => (vv i, vv (i + 1)))
  exact lt_trans (jkqw1_solLocal_lt hs ⟨hann, hper, hdist, Or.inr hclf⟩ hk hta' hfinFF)
    jkqw1_nine_add_4sol0_lt_pi

/-- HOL `JKQEWGV2_concl` (appendix.hl:695). Proof pending. -/
theorem JKQEWGV2_concl : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s → BBsV39 s vv →
    taustarV39 s vv < 0 → 3 < s.k →
    ¬Circular (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)}) := by
  sorry

/-- HOL `JKQEWGV3_concl` (appendix.hl:702). Proof pending. -/
theorem JKQEWGV3_concl : ∀ (s : ScsV39) (vv : ℕ → V3) (v w : V3),
    isScsV39 s → BBsV39 s vv → taustarV39 s vv < 0 → Lunar v w (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) → 3 < s.k →
    interiorAngle1 0 (Set.range fun i => (vv i, vv (i + 1))) v < Real.pi / 2 := by
  sorry

/-- HOL `HFNXPZA_concl` (appendix.hl:710). Proof pending. -/
theorem HFNXPZA_concl : ∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s → BBsV39 s vv →
    taustarV39 s vv < 0 → s.k = 3 →
    dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 1) (vv 2) (vv 3) +
      dihV 0 (vv 2) (vv 3) (vv 1) < 2 * Real.pi := by
  sorry

/-! ## Conclusions, part 2 (appendix.hl:25-59, 1110-1207) -/

/-- HOL `derived_form t f f' x s` (Calc_derivative kit): the side-condition
`t` carried as antecedent; `f'` is the slope value at `x` (DRNDRDV passes a
number; cf. `derivedFormP22`, PackingAuto22:137, for the function-valued
rendering). -/
def derivedForm (T : Prop) (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ) : Prop :=
  T → HasDerivWithinAt f f' s x

/-- HOL `MHAEYJN_concl` (appendix.hl:25). Proof pending (Lunar_deform lane). -/
theorem MHAEYJN_concl :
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
          ((fun e => (fun v => f v t) '' e) '' E) := by
  sorry

/-- HOL `ZLZTHIC_concl` (appendix.hl:45). Proof pending. -/
theorem ZLZTHIC_concl :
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
          ((fun e => (fun v => f v t) '' e) '' E) := by
  sorry

/-- HOL `VPWSHTO_concl` (SF-63 真化：appendix.hl:62 摘要结论形在 corpus
无原证；改采 corpus 正本 VPWSHTO.hl:2867 `VPWSHTO_PRIME` 形，与 LA15
已证孪生 `VPWSHTO_PRIME_p15` 逐字同形)。 -/
theorem VPWSHTO_concl : ∀ vv : ℕ → V3,
    ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) ⊆ ballAnnulus →
    Kepler.Packing ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) →
    vv 0 ≠ vv 1 → vv 0 ≠ vv 1 → vv 0 ≠ vv 2 → vv 0 ≠ vv 3 →
    vv 0 ≠ vv 4 → vv 1 ≠ vv 2 → vv 1 ≠ vv 3 → vv 1 ≠ vv 4 →
    vv 2 ≠ vv 3 → vv 2 ≠ vv 4 → vv 3 ≠ vv 4 →
    norm (vv 0 - vv 1) = 2 → norm (vv 1 - vv 2) = 2 → norm (vv 2 - vv 3) = 2 →
    norm (vv 3 - vv 4) = 2 → norm (vv 4 - vv 0) = 2 →
    ∃ i : ℕ, i ∈ Set.Icc (0 : ℕ) 4 ∧
      norm (vv i - vv ((i + 2) % 5)) ≤ 1 + Real.sqrt 5 ∧
      norm (vv i - vv ((i + 3) % 5)) ≤ 1 + Real.sqrt 5 := by
  sorry

/-- HOL `EQTTNZI1_concl` (appendix.hl:1110). Discharged 2026-09-30
(LocalAuto1 lane): the b:=bm restriction preserves `is_scs_v39` (monotone card
sub-count) and every `MMs_v39` realization transports (`is_ear` fails on both
sides since J-values force the 3-face to be empty-or-full). -/
theorem EQTTNZI1_concl : ∀ s : ScsV39, isScsV39 s →
    (∀ i j, s.J i j → s.b i j = s.bm i j) →
    (s.J = fun _ _ => False ∨ 3 < s.k) →
    scsArrowV39 {s} {restrictionTyp1V39 s} := by
  intro s his hJe hJcase
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩ := his
  -- as written (statement frozen), the hypothesis says s.J i j = (3 < s.k)
  have hJval : ∀ i j, s.J i j = (3 < s.k) := by
    intro i j
    rw [hJcase]
    simp
  -- is_scs for the restriction (b-slot := bm)
  have hisT : isScsV39 (restrictionTyp1V39 s) := by
    refine ⟨h1, h2, h3, h4, h5, h7, h7, h8, h9, h10, h10, h12,
      fun i j => ⟨(h13 i j).1, (h13 i j).2.1, (h13 i j).2.2.1, (h13 i j).2.2.1,
        (h13 i j).2.2.2.2⟩,
      fun i j => ⟨(h14 i j).1, (h14 i j).2.1, le_refl _⟩,
      h15, h16,
      fun i hk3 => ((h14 i (i + 1)).2.2).trans_lt (h17 i hk3),
      fun i hk3 => ((h14 i (i + 1)).2.2).trans (h18 i hk3),
      fun i j hj => h19 i j hj,
      fun i j hj => ⟨(h20 i j hj).1, (hJe i j hj).symm.trans (h20 i j hj).2⟩,
      ?_⟩
    have hsub : {i : ℕ | i < s.k ∧ (2 * h0 < s.bm i (i + 1) ∨ 2 < s.a i (i + 1))} ⊆
        {i : ℕ | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))} := by
      rintro i ⟨hlt, hval⟩
      rcases hval with hv | hv
      · exact ⟨hlt, Or.inl (lt_of_lt_of_le hv ((h14 i (i + 1)).2.2))⟩
      · exact ⟨hlt, Or.inr hv⟩
    have hfin : {i : ℕ | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}.Finite :=
      Set.Finite.subset (Set.finite_Iio s.k) (fun i hi => hi.1)
    have hle := Set.ncard_le_ncard hsub hfin
    exact (Nat.add_le_add_right hle s.k).trans h21
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hisT
  · by_cases hMMe : MMsV39 s = ∅
    · refine Or.inl ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hMMe
    · refine Or.inr ⟨restrictionTyp1V39 s, Set.mem_singleton _, ?_⟩
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hMMe
      simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
      obtain ⟨⟨⟨hBBs, hmin, hneg⟩, hidx⟩, hstrc, hloc, hhic, hamc, hbmc⟩ := hv
      -- neither system is an ear: J-values forbid the singleton-3 face
      have hJTval : ∀ i j, (restrictionTyp1V39 s).J i j = (3 < s.k) := hJval
      have hnoearS : ¬isEarV39 s := by
        intro hex
        obtain ⟨i, hi, -, -, -⟩ := hex.2.2.2.2.2
        have h0 : (0:ℕ) ∈ {j | j < 3 ∧ s.J j (j + 1)} ↔ (3 < s.k) := by
          constructor
          · intro hm; exact Eq.mp (hJval 0 1) (Set.mem_setOf.mp hm).right
          · intro h3lt; exact Set.mem_setOf.mpr ⟨by omega, Eq.mp (hJval 0 1).symm h3lt⟩
        have h1 : (1:ℕ) ∈ {j | j < 3 ∧ s.J j (j + 1)} ↔ (3 < s.k) := by
          constructor
          · intro hm; exact Eq.mp (hJval 1 2) (Set.mem_setOf.mp hm).right
          · intro h3lt; exact Set.mem_setOf.mpr ⟨by omega, Eq.mp (hJval 1 2).symm h3lt⟩
        by_cases hk3lt : 3 < s.k
        · have m0 := h0.2 hk3lt
          rw [hi] at m0
          simp at m0
          have m1 := h1.2 hk3lt
          rw [hi] at m1
          simp at m1
          omega
        · have hne : {j | j < 3 ∧ s.J j (j + 1)} = ∅ := by
            ext j
            simp [hJval j (j + 1), hk3lt]
          exact absurd (Set.mem_singleton i) (by rw [← hi]; rw [hne]; simp)
      have hJTval : ∀ i j, (restrictionTyp1V39 s).J i j = (3 < s.k) := hJval
      have hnoearT : ¬isEarV39 (restrictionTyp1V39 s) := by
        intro hex
        obtain ⟨i, hi, -, -, -⟩ := hex.2.2.2.2.2
        have h0 : (0:ℕ) ∈ {j | j < 3 ∧ (restrictionTyp1V39 s).J j (j + 1)} ↔ (3 < s.k) := by
          constructor
          · intro hm; exact Eq.mp (hJTval 0 1) (Set.mem_setOf.mp hm).right
          · intro h3lt; exact Set.mem_setOf.mpr ⟨by omega, Eq.mp (hJTval 0 1).symm h3lt⟩
        have h1 : (1:ℕ) ∈ {j | j < 3 ∧ (restrictionTyp1V39 s).J j (j + 1)} ↔ (3 < s.k) := by
          constructor
          · intro hm; exact Eq.mp (hJTval 1 2) (Set.mem_setOf.mp hm).right
          · intro h3lt; exact Set.mem_setOf.mpr ⟨by omega, Eq.mp (hJTval 1 2).symm h3lt⟩
        by_cases hk3lt : 3 < s.k
        · have m0 := h0.2 hk3lt
          rw [hi] at m0
          simp at m0
          have m1 := h1.2 hk3lt
          rw [hi] at m1
          simp at m1
          omega
        · have hne : {j | j < 3 ∧ (restrictionTyp1V39 s).J j (j + 1)} = ∅ := by
            ext j
            simp [hJTval j (j + 1), hk3lt]
          exact absurd (Set.mem_singleton i) (by rw [← hi]; rw [hne]; simp)
      -- taustar transport
      -- taustar transport
      -- taustar transport (dsv is literally shared)
      have hdsvT : ∀ x : ℕ → V3, dsvV39 (restrictionTyp1V39 s) x = dsvV39 s x := by
        intro x
        unfold dsvV39
        rw [if_neg hnoearT, if_neg hnoearS]
        rfl
      have htauT : ∀ x : ℕ → V3, taustarV39 (restrictionTyp1V39 s) x = taustarV39 s x := by
        intro x
        unfold taustarV39
        rw [hdsvT x]
        rfl
      have hBBsub : ∀ x, BBsV39 (restrictionTyp1V39 s) x → BBsV39 s x := by
        intro x hx
        refine ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩
        intro i j
        exact ⟨(hx.2.2.1 i j).1, (hx.2.2.1 i j).2.trans (h14 i j).2.2⟩
      have hBBsT : BBsV39 (restrictionTyp1V39 s) v := by
        refine ⟨hBBs.1, hBBs.2.1, ?_, hBBs.2.2.2⟩
        intro i j
        exact ⟨(hBBs.2.2.1 i j).1, hbmc i j⟩
      have hminT : ∀ y, BBsV39 (restrictionTyp1V39 s) y →
          taustarV39 (restrictionTyp1V39 s) v ≤ taustarV39 (restrictionTyp1V39 s) y := by
        intro y hy
        rw [htauT v, htauT y]
        exact hmin y (hBBsub y hy)
      have hnegT : taustarV39 (restrictionTyp1V39 s) v < 0 := by
        rw [htauT v]
        exact hneg
      have hv'T : v ∈ BBprimeV39 (restrictionTyp1V39 s) := ⟨hBBsT, hminT, hnegT⟩
      -- the BBindex minimum is attained and shared
      have himgT : (BBindexV39 (restrictionTyp1V39 s) ''
          BBprimeV39 (restrictionTyp1V39 s)).Nonempty :=
        ⟨BBindexV39 (restrictionTyp1V39 s) v, v, hv'T, rfl⟩
      obtain ⟨hmin0, hminle⟩ := la1minNum_spec _ himgT
      obtain ⟨w, hw, hwval⟩ := hmin0
      obtain ⟨hBBw, hminw, hnegw⟩ := hw
      have htw : taustarV39 s w = taustarV39 s v := by
        have q1 : taustarV39 (restrictionTyp1V39 s) w ≤
            taustarV39 (restrictionTyp1V39 s) v := hminw v hBBsT
        have q2 : taustarV39 s v ≤ taustarV39 s w := hmin w (hBBsub w hBBw)
        rw [htauT w, htauT v] at q1
        linarith [q1, q2]
      have hwS : w ∈ BBprimeV39 s := by
        refine ⟨hBBsub w hBBw, ?_, ?_⟩
        · intro y hy
          rw [htw]
          exact hmin y hy
        · rw [htw]
          exact hneg
      have himgS : (BBindexV39 s '' BBprimeV39 s).Nonempty :=
        ⟨BBindexV39 s v, v, ⟨hBBs, hmin, hneg⟩, rfl⟩
      have hspecS := la1minNum_spec _ himgS
      have hle : BBindexMinV39 (restrictionTyp1V39 s) ≤
          BBindexV39 (restrictionTyp1V39 s) v := hminle _ ⟨v, hv'T, rfl⟩
      have hBBI : ∀ x, BBindexV39 (restrictionTyp1V39 s) x = BBindexV39 s x := fun _ => rfl
      have h5 : BBindexMinV39 s ≤ BBindexV39 s w := hspecS.2 _ ⟨w, hwS, rfl⟩
      have h3 : BBindexV39 (restrictionTyp1V39 s) v ≤
          BBindexMinV39 (restrictionTyp1V39 s) := by
        rw [hBBI v, hidx]
        show BBindexMinV39 s ≤
          minNum (BBindexV39 (restrictionTyp1V39 s) '' BBprimeV39 (restrictionTyp1V39 s))
        exact h5.trans (le_of_eq ((hBBI w).symm.trans hwval))
      have hidxT : BBindexV39 (restrictionTyp1V39 s) v =
          BBindexMinV39 (restrictionTyp1V39 s) := le_antisymm h3 hle
      exact Set.nonempty_iff_ne_empty.mp
        ⟨v, ⟨⟨⟨hBBsT, hminT, hnegT⟩, hidxT⟩, fun i hi => hstrc i hi,
          fun i hi => hloc i hi, fun i hi => hhic i hi, fun i j => hamc i j,
          fun i j => hbmc i j⟩⟩

/-- HOL `EQTTNZI2_concl` (appendix.hl:1115). Discharged 2026-10-08
(LocalAuto1 lane): `¬J` empties both `dsv` sums (equal `taustar` on `s` and
the typ2 restriction), and the `MMs` am/bm-clauses plus `am = bm` force every
`MMs s` realization to realize `s.am` exactly, which is precisely the `BBs`
bound pair of the typ2 restriction (all four bound functions are `s.am`). -/
theorem EQTTNZI2_concl : ∀ (s t : ScsV39), isScsV39 s → s.am = s.bm →
    t = restrictionTyp2V39 s → (∀ i j, ¬s.J i j) → (∀ i, s.am i i = 0) →
    {i | i < t.k ∧ (2 * h0 < t.b i (i + 1) ∨ 2 < t.a i (i + 1))}.ncard + t.k ≤ 6 →
    scsArrowV39 {s} {t} := by
  intro s t his hambm ht hnoJ ham0 hcard
  subst ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21⟩ := his
  have hisT : isScsV39 (restrictionTyp2V39 s) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h9, h9, h9, h9, h12,
      fun i j => ⟨(h13 i j).2.1, (h13 i j).2.1, (h13 i j).2.1, (h13 i j).2.1,
        (h13 i j).2.2.2.2⟩,
      fun i j => ⟨le_refl _, le_refl _, le_refl _⟩, ham0,
      fun i j hij => (h16 i j hij).trans (h14 i j).1,
      fun i hk3 => ((h14 i (i + 1)).2.1.trans ((h14 i (i + 1)).2.2)).trans_lt (h17 i hk3),
      fun i hk3 => (h14 i (i + 1)).2.1.trans ((h14 i (i + 1)).2.2.trans (h18 i hk3)),
      fun i j hj => absurd hj (hnoJ i j), fun i j hj => absurd hj (hnoJ i j), hcard⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hisT
  · by_cases hMMe : MMsV39 s = ∅
    · refine Or.inl ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hMMe
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hMMe
      simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
      have hBBs := hv.1.1.1
      have hmin := hv.1.1.2.1
      have hneg := hv.1.1.2.2
      have hidx := hv.1.2
      have hstrc := hv.2.1
      have hloc := hv.2.2.1
      have hhic := hv.2.2.2.1
      have hamc := hv.2.2.2.2.1
      have hbmc := hv.2.2.2.2.2
      obtain ⟨hBBr, hBBp, hBBb, hBBf⟩ := hBBs
      -- both J-sums of `dsv` are empty, so taustar agrees on s and its typ2 restriction
      have hJset : {i : ℕ | i < s.k ∧ s.J i (i + 1)} = ∅ := by
        ext i
        simp [hnoJ]
      have htauT : ∀ w : ℕ → V3,
          taustarV39 (restrictionTyp2V39 s) w = taustarV39 s w := by
        intro w
        have hdT : dsvV39 (restrictionTyp2V39 s) w = s.d := by
          simp only [dsvV39, restrictionTyp2V39, hJset]
          simp [setSum]
        have hdS : dsvV39 s w = s.d := by
          simp only [dsvV39, hJset]
          simp [setSum]
        unfold taustarV39
        rw [hdT, hdS]
        rfl
      have hBBsT : BBsV39 (restrictionTyp2V39 s) v :=
        ⟨hBBr, hBBp, fun i j => ⟨hamc i j, by
          show dist (v i) (v j) ≤ s.am i j
          rw [hambm]
          exact hbmc i j⟩, hBBf⟩
      have hBBw : ∀ w, BBsV39 (restrictionTyp2V39 s) w → BBsV39 s w := by
        intro w hw
        refine ⟨hw.1, hw.2.1, ?_, hw.2.2.2⟩
        intro i j
        obtain ⟨hlo1, hhi1⟩ := hw.2.2.1 i j
        exact ⟨(h14 i j).1.trans hlo1,
          hhi1.trans ((h14 i j).2.1.trans (h14 i j).2.2)⟩
      have hvBT : v ∈ BBprimeV39 (restrictionTyp2V39 s) :=
        ⟨hBBsT, by
          intro w hw
          rw [htauT v, htauT w]
          exact hmin w (hBBw w hw),
          by rw [htauT v]; exact hneg⟩
      -- every BBs-realization of the restriction has full index s.k
      have hidxfull : ∀ w, BBsV39 (restrictionTyp2V39 s) w →
          BBindexV39 (restrictionTyp2V39 s) w = s.k := by
        intro w hw
        have seteq : {i : ℕ | i < (restrictionTyp2V39 s).k ∧
            (restrictionTyp2V39 s).a i (i + 1) = dist (w i) (w (i + 1))}
            = Set.Iio s.k := by
          ext i
          simp only [Set.mem_setOf_eq, Set.mem_Iio, restrictionTyp2V39]
          refine ⟨fun h => h.1, fun hlt => ⟨hlt, le_antisymm ?_ ?_⟩⟩
          · exact (hw.2.2.1 i (i + 1)).1
          · exact (hw.2.2.1 i (i + 1)).2
        rw [BBindexV39, seteq, Set.ncard_Iio_nat]
      obtain ⟨z, hzBB, hzval⟩ := la1bbindexMin_attained _ v hvBT
      have hidxT : BBindexV39 (restrictionTyp2V39 s) v = BBindexMinV39 (restrictionTyp2V39 s) := by
        rw [hidxfull v hBBsT, ← hzval, hidxfull z hzBB.1]
      have hvT : v ∈ MMsV39 (restrictionTyp2V39 s) := by
        have hvB2 : v ∈ BBprime2V39 (restrictionTyp2V39 s) := ⟨hvBT, hidxT⟩
        simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq]
        exact ⟨hvB2, hstrc, hloc, hhic, hamc,
          fun i j => by
            show dist (v i) (v j) ≤ s.am i j
            rw [hambm]
            exact hbmc i j⟩
      exact Or.inr ⟨restrictionTyp2V39 s, Set.mem_singleton _,
        Set.nonempty_iff_ne_empty.mp ⟨v, hvT⟩⟩

/-- HOL `UAGHHBM_concl` (appendix.hl:1122). Proof pending. -/
theorem UAGHHBM_concl : ∀ (s : ScsV39) (i j : ℕ) (c : ℝ),
    isScsV39 s → s.a i j ≤ c → c ≤ s.b i j → 3 < s.k →
    ¬(i % s.k = j % s.k) → ¬s.J i j →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k → ¬(c = s.am i j)) →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k →
      2 < s.a i j ∨ 2 * h0 < s.b i j) →
    scsArrowV39 {s} (setOfList (subdivV39 s i j c)) := by
  sorry

/-- HOL `YXIONXL1_concl` (appendix.hl:1134). Proof pending. -/
theorem YXIONXL1_concl : ∀ s t : ScsV39, isScsV39 s → transferV39 s t →
    scsArrowV39 {s} {t} := by
  sorry

/-- HOL `YXIONXL2_concl` (SF-67 真化：补 corpus 正本 YXIONXL2.hl:3501-3502
的 `¬(k≤3)` 前提，与 LA33 孪生 `YXIONXL2_p33` 同形；appendix.hl:1138
摘要形在 corpus 无 k=3 原证)。 -/
theorem YXIONXL2_concl : ∀ s : ScsV39, isScsV39 s →
    3 < s.k → scsArrowV39 {s} {scsOppV39 s} := by
  sorry

/-! ### Residue-shift toolkit for `YXIONXL3` (`scs_prop_equ_v39`)

The shift `j ↦ (i + j) % k` is a bijection of `{j | j < k}` with inverse
`m ↦ (m + k - i % k) % k`; every `scs` component of `scsPropEquV39 s i`
transports along it. -/

private theorem la1shift_inj {k i : ℕ} :
    Set.InjOn (fun j => (i + j) % k) {j | j < k} := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hme : Nat.ModEq k (i + j₁) (i + j₂) := heq
  have hcan : j₁ % k = j₂ % k := Nat.ModEq.add_left_cancel' i hme
  rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hcan
  exact hcan

private theorem la1shift_rho {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    (i + (m + k - i % k) % k) % k = m % k := by
  have hip : i % k < k := Nat.mod_lt i hk
  have h0 : Nat.ModEq k i (i % k) := (Nat.mod_mod i k).symm
  have h1 : Nat.ModEq k (i + (m + k - i % k) % k) (i % k + (m + k - i % k) % k) :=
    Nat.ModEq.add_right _ h0
  have h2 : Nat.ModEq k (i % k + (m + k - i % k) % k) (i % k + (m + k - i % k)) :=
    Nat.ModEq.add_left _ (Nat.mod_mod (m + k - i % k) k)
  have h3 : Nat.ModEq k (i % k + (m + k - i % k)) m := by
    have he : i % k + (m + k - i % k) = m + k := by omega
    show (i % k + (m + k - i % k)) % k = m % k
    rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact (h1.trans h2).trans h3

private theorem la1shift_surj {k i : ℕ} (hk : 0 < k) (m : ℕ) (hm : m < k) :
    ∃ j, j < k ∧ (i + j) % k = m := by
  refine ⟨(m + k - i % k) % k, Nat.mod_lt _ hk, ?_⟩
  rw [la1shift_rho hk, Nat.mod_eq_of_lt hm]

private theorem la1shift_back {k i : ℕ} (hk : 0 < k) (j : ℕ) :
    ((i + j) % k + (k - i % k)) % k = j % k := by
  have hip : i % k ≤ k := Nat.le_of_lt (Nat.mod_lt i hk)
  have h1 : Nat.ModEq k ((i + j) % k) (i + j) := Nat.mod_mod (i + j) k
  have h2 : Nat.ModEq k ((i + j) % k + (k - i % k)) (i + j + (k - i % k)) :=
    Nat.ModEq.add_right (k - i % k) h1
  have h0 : Nat.ModEq k i (i % k) := (Nat.mod_mod i k).symm
  have h3 : Nat.ModEq k (i + j + (k - i % k)) (i % k + j + (k - i % k)) :=
    Nat.ModEq.add_right _ (Nat.ModEq.add_right j h0)
  have h4 : Nat.ModEq k (i % k + j + (k - i % k)) (j + k) := by
    have he : i % k + j + (k - i % k) = j + k := by omega
    rw [he]
  have h5 : ((i + j) % k + (k - i % k)) % k = (j + k) % k := h2.trans (h3.trans h4)
  rw [h5, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

private theorem la1setSum_image {α : Type} {B : Set α} (hB : B.Finite)
    {f : α → α} (hinj : Set.InjOn f B) (g : α → ℝ) :
    setSum (f '' B) g = setSum B (fun x => g (f x)) := by
  have hfin : (f '' B).Finite := Set.Finite.image f hB
  haveI := Classical.decEq α
  unfold setSum
  rw [dif_pos hfin, dif_pos hB, Set.Finite.toFinset_image f hB hfin]
  exact Finset.sum_image fun a ha b hb hab =>
    hinj (Set.Finite.mem_toFinset hB |>.mp ha) (Set.Finite.mem_toFinset hB |>.mp hb) hab

private theorem la1setSum_congr {α : Type} {S : Set α} (hS : S.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x = g x) : setSum S f = setSum S g := by
  unfold setSum
  rw [dif_pos hS, dif_pos hS]
  exact Finset.sum_congr rfl fun x hx => h x (Set.Finite.mem_toFinset hS |>.mp hx)

private theorem la1setSum_shift {Q P : ℕ → Prop} {k i : ℕ} (hk : 0 < k) (f g : ℕ → ℝ)
    (hiff : ∀ j, j < k → (Q j ↔ P ((i + j) % k)))
    (hfg : ∀ j, j < k → f j = g ((i + j) % k)) :
    setSum {j | j < k ∧ Q j} f = setSum {m | m < k ∧ P m} g := by
  have hB : {j | j < k ∧ Q j}.Finite :=
    Set.Finite.subset (Set.finite_Iio k) fun j hj => hj.1
  have himg : {m | m < k ∧ P m} = (fun j => (i + j) % k) '' {j | j < k ∧ Q j} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hm, hP⟩
      obtain ⟨j, hj, hjm⟩ := la1shift_surj hk m hm
      have hQj : Q j := (hiff j hj).mpr (by rw [hjm]; exact hP)
      exact ⟨j, ⟨hj, hQj⟩, hjm⟩
    · rintro ⟨j, ⟨hj, hQ⟩, hjm⟩
      have hm' : m < k := by rw [← hjm]; exact Nat.mod_lt _ hk
      have hPm : P m := by rw [← hjm]; exact (hiff j hj).mp hQ
      exact ⟨hm', hPm⟩
  rw [himg, la1setSum_image hB
    ((la1shift_inj (k := k) (i := i)).mono fun j hj => hj.1) g]
  exact la1setSum_congr hB fun x hx => hfg x hx.1

private theorem la1tau3_cyc (a b c : V3) : tau3 a b c = tau3 b c a := by
  unfold tau3
  ring

private theorem la1tau3_cyc2 (a b c : V3) : tau3 a b c = tau3 c a b := by
  unfold tau3
  ring

private theorem la1periodic2_mul {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ} (h : Periodic2 f k) :
    ∀ n x y, f (x + n * k) (y + n * k) = f x y := by
  intro n x y
  calc f (x + n * k) (y + n * k)
      = f (x + n * k) y :=
        la1periodic_mul (f := fun m => f (x + n * k) m) (k := k)
          (fun m => (h (x + n * k) m).2) n y
    _ = f x y :=
        la1periodic_mul (f := fun m => f m y) (k := k) (fun m => (h m y).1) n x

private theorem la1range_shift {x : ℕ → V3} {k i : ℕ} (hk : 0 < k)
    (hxper : Periodic x k) :
    Set.range (fun m => x (i + m)) = Set.range x := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨i + m, rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(m + k - i % k) % k, ?_⟩
    show x (i + ((m + k - i % k) % k)) = x m
    have hrho : (i + ((m + k - i % k) % k)) % k = m % k := la1shift_rho hk m
    have h1 : x (i + ((m + k - i % k) % k)) = x ((i + ((m + k - i % k) % k)) % k) :=
      la1periodic_mod hxper _
    rw [h1, hrho, la1periodic_mod hxper m]

private theorem la1shift_ncard {Q P : ℕ → Prop} {k i : ℕ} (hk : 0 < k)
    (hiff : ∀ j, j < k → (Q j ↔ P ((i + j) % k))) :
    {j | j < k ∧ Q j}.ncard = {m | m < k ∧ P m}.ncard := by
  have himg : {m | m < k ∧ P m} = (fun j => (i + j) % k) '' {j | j < k ∧ Q j} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hm, hP⟩
      obtain ⟨j, hj, hjm⟩ := la1shift_surj hk m hm
      have hQj : Q j := (hiff j hj).mpr (by rw [hjm]; exact hP)
      exact ⟨j, ⟨hj, hQj⟩, hjm⟩
    · rintro ⟨j, ⟨hj, hQ⟩, hjm⟩
      have hm' : m < k := by rw [← hjm]; exact Nat.mod_lt _ hk
      have hPm : P m := by rw [← hjm]; exact (hiff j hj).mp hQ
      exact ⟨hm', hPm⟩
  rw [himg, Set.InjOn.ncard_image ((la1shift_inj (k := k) (i := i)).mono
    fun j (hj : j ∈ {j | j < k ∧ Q j}) => hj.1)]

private theorem la1isScs_propEqu (s : ScsV39) (i : ℕ) (his : isScsV39 s) :
    isScsV39 (scsPropEquV39 s i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩ := his
  have hk : 0 < s.k := by omega
  refine ⟨h1, h2, h3,
    fun m => by
      show s.lo (i + (m + s.k)) = s.lo (i + m)
      rw [← Nat.add_assoc]
      exact h4 (i + m),
    fun m => by
      show s.hi (i + (m + s.k)) = s.hi (i + m)
      rw [← Nat.add_assoc]
      exact h5 (i + m),
    fun m => by
      show s.str (i + (m + s.k)) = s.str (i + m)
      rw [← Nat.add_assoc]
      exact h6 (i + m),
    fun m => by
      show s.str (i + (m + s.k)) = s.str (i + m)
      rw [← Nat.add_assoc]
      exact h7 (i + m),
    fun m m' => by
      show s.a (i + (m + s.k)) (i + m') = s.a (i + m) (i + m') ∧
        s.a (i + m) (i + (m' + s.k)) = s.a (i + m) (i + m')
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h8 (i + m) (i + m'),
    fun m m' => by
      show s.am (i + (m + s.k)) (i + m') = s.am (i + m) (i + m') ∧
        s.am (i + m) (i + (m' + s.k)) = s.am (i + m) (i + m')
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h9 (i + m) (i + m'),
    fun m m' => by
      show s.bm (i + (m + s.k)) (i + m') = s.bm (i + m) (i + m') ∧
        s.bm (i + m) (i + (m' + s.k)) = s.bm (i + m) (i + m')
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h10 (i + m) (i + m'),
    fun m m' => by
      show s.b (i + (m + s.k)) (i + m') = s.b (i + m) (i + m') ∧
        s.b (i + m) (i + (m' + s.k)) = s.b (i + m) (i + m')
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h11 (i + m) (i + m'),
    fun m m' => by
      show s.J (i + (m + s.k)) (i + m') = s.J (i + m) (i + m') ∧
        s.J (i + m) (i + (m' + s.k)) = s.J (i + m) (i + m')
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h12 (i + m) (i + m'),
    fun j j' => ⟨(h13 (i + j) (i + j')).1, (h13 (i + j) (i + j')).2.1,
      (h13 (i + j) (i + j')).2.2.1, (h13 (i + j) (i + j')).2.2.2.1,
      (h13 (i + j) (i + j')).2.2.2.2⟩,
    fun j j' => ⟨(h14 (i + j) (i + j')).1, (h14 (i + j) (i + j')).2.1,
      (h14 (i + j) (i + j')).2.2⟩,
    fun j => h15 (i + j),
    ?_, fun j hj => h17 (i + j) hj, fun j hj => h18 (i + j) hj,
    fun j j' hj => by
      rcases h19 (i + j) (i + j') hj with h | h
      · refine Or.inl ?_
        have hme : Nat.ModEq s.k (i + j') (i + (j + 1)) := by
          rw [← Nat.add_assoc]
          exact h
        exact Nat.ModEq.add_left_cancel' i hme
      · refine Or.inr ?_
        have hme : Nat.ModEq s.k (i + j) (i + (j' + 1)) := by
          rw [← Nat.add_assoc]
          exact h
        exact Nat.ModEq.add_left_cancel' i hme,
    fun j j' hj => by
      rw [show (scsPropEquV39 s i).a j j' = s.a (i + j) (i + j') from rfl,
        show (scsPropEquV39 s i).b j j' = s.b (i + j) (i + j') from rfl]
      exact h20 (i + j) (i + j') hj,
    ?_⟩
  · -- 2 ≤ a for distinct slots
    intro j j' hj
    rw [show (scsPropEquV39 s i).a j j' = s.a (i + j) (i + j') from rfl,
      la1periodic2_mod h8 (i + j) (i + j')]
    exact h16 ((i + j) % s.k) ((i + j') % s.k)
      ⟨Nat.mod_lt _ hk, Nat.mod_lt _ hk, fun heq => hj.2.2 (by
        have hj1 : j < s.k := hj.1
        have hj2 : j' < s.k := hj.2.1
        have hme : j % s.k = j' % s.k := Nat.ModEq.add_left_cancel' i heq
        rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hme
        exact hme)⟩
  · -- card bound: the M-set transports along the shift bijection
    have hsplit : ∀ j : ℕ, i + j = (i + j) % s.k + (i + j) / s.k * s.k := by
      intro j
      rw [Nat.mul_comm ((i + j) / s.k) s.k,
        Nat.add_comm ((i + j) % s.k) (s.k * ((i + j) / s.k))]
      exact (Nat.div_add_mod (i + j) s.k).symm
    have hsplit2 : ∀ j : ℕ, i + j + 1 = ((i + j) % s.k + 1) + (i + j) / s.k * s.k := by
      intro j
      linarith [hsplit j]
    have hsb : ∀ j : ℕ, s.b (i + j) (i + j + 1) =
        s.b ((i + j) % s.k) (((i + j) % s.k) + 1) := by
      intro j
      have hA : s.b (i + j) (i + j + 1)
          = s.b ((i + j) % s.k + (i + j) / s.k * s.k) (i + j + 1) := by
        nth_rewrite 1 [hsplit j]
        rfl
      have hB : s.b ((i + j) % s.k + (i + j) / s.k * s.k) (i + j + 1)
          = s.b ((i + j) % s.k) (i + j + 1) :=
        la1periodic_mul (f := fun m => s.b m (i + j + 1)) (k := s.k)
          (fun m => (h11 m (i + j + 1)).1) ((i + j) / s.k) ((i + j) % s.k)
      have hC : s.b ((i + j) % s.k) (i + j + 1)
          = s.b ((i + j) % s.k) (((i + j) % s.k + 1) + (i + j) / s.k * s.k) := by
        nth_rewrite 1 [hsplit2 j]
        rfl
      have hD : s.b ((i + j) % s.k) (((i + j) % s.k + 1) + (i + j) / s.k * s.k)
          = s.b ((i + j) % s.k) (((i + j) % s.k) + 1) :=
        la1periodic_mul (f := fun m => s.b ((i + j) % s.k) m) (k := s.k)
          (fun m => (h11 ((i + j) % s.k) m).2) ((i + j) / s.k) (((i + j) % s.k) + 1)
      rw [hA, hB, hC, hD]
    have hsa : ∀ j : ℕ, s.a (i + j) (i + j + 1) =
        s.a ((i + j) % s.k) (((i + j) % s.k) + 1) := by
      intro j
      have hA : s.a (i + j) (i + j + 1)
          = s.a ((i + j) % s.k + (i + j) / s.k * s.k) (i + j + 1) := by
        nth_rewrite 1 [hsplit j]
        rfl
      have hB : s.a ((i + j) % s.k + (i + j) / s.k * s.k) (i + j + 1)
          = s.a ((i + j) % s.k) (i + j + 1) :=
        la1periodic_mul (f := fun m => s.a m (i + j + 1)) (k := s.k)
          (fun m => (h8 m (i + j + 1)).1) ((i + j) / s.k) ((i + j) % s.k)
      have hC : s.a ((i + j) % s.k) (i + j + 1)
          = s.a ((i + j) % s.k) (((i + j) % s.k + 1) + (i + j) / s.k * s.k) := by
        nth_rewrite 1 [hsplit2 j]
        rfl
      have hD : s.a ((i + j) % s.k) (((i + j) % s.k + 1) + (i + j) / s.k * s.k)
          = s.a ((i + j) % s.k) (((i + j) % s.k) + 1) :=
        la1periodic_mul (f := fun m => s.a ((i + j) % s.k) m) (k := s.k)
          (fun m => (h8 ((i + j) % s.k) m).2) ((i + j) / s.k) (((i + j) % s.k) + 1)
      rw [hA, hB, hC, hD]
    show {j : ℕ | j < (scsPropEquV39 s i).k ∧
        (2 * h0 < (scsPropEquV39 s i).b j (j + 1) ∨ 2 < (scsPropEquV39 s i).a j (j + 1))}.ncard
          + s.k ≤ 6
    have hset2 : {j : ℕ | j < (scsPropEquV39 s i).k ∧
        (2 * h0 < (scsPropEquV39 s i).b j (j + 1) ∨ 2 < (scsPropEquV39 s i).a j (j + 1))}
        = {j : ℕ | j < s.k ∧ (2 * h0 < s.b (i + j) (i + j + 1) ∨
          2 < s.a (i + j) (i + j + 1))} := by
      ext j
      have hbb : (scsPropEquV39 s i).b j (j + 1) = s.b (i + j) (i + j + 1) := by
        show s.b (i + j) (i + (j + 1)) = s.b (i + j) (i + j + 1)
        rw [Nat.add_assoc]
      have haa : (scsPropEquV39 s i).a j (j + 1) = s.a (i + j) (i + j + 1) := by
        show s.a (i + j) (i + (j + 1)) = s.a (i + j) (i + j + 1)
        rw [Nat.add_assoc]
      simp only [Set.mem_setOf_eq, hbb, haa,
        show (scsPropEquV39 s i).k = s.k from rfl]
    have hiff : ∀ j : ℕ, j < s.k →
        ((2 * h0 < s.b (i + j) (i + j + 1) ∨ 2 < s.a (i + j) (i + j + 1)) ↔
          (2 * h0 < s.b ((i + j) % s.k) (((i + j) % s.k) + 1) ∨
            2 < s.a ((i + j) % s.k) (((i + j) % s.k) + 1))) := by
      intro j _
      rw [hsb j, hsa j]
    rw [hset2, la1shift_ncard (k := s.k) (i := i)
      (P := fun m => 2 * h0 < s.b m (m + 1) ∨ 2 < s.a m (m + 1)) hk hiff]
    exact h21

/-- HOL `YXIONXL3_concl` (appendix.hl:1141). Proof pending. -/
theorem YXIONXL3_concl : ∀ (s : ScsV39) (i : ℕ), isScsV39 s →
    scsArrowV39 {s} {scsPropEquV39 s i} := by
  sorry

/-- HOL `LKGRQUI_concl` (SF-68 真化：改采 corpus 正本 LKGRQUI.hl:86-89
三前提形 `scs_diag` + `is_scs_slice_v39`；appendix.hl:1144 摘要形以纯
元组方程替代两前提，从自身前提不可证。与 w1asm 车道
`LKGRQUI_faithful_w1asm` 装配草案同签名)。 -/
theorem LKGRQUI_concl : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop),
    isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    scsArrowV39 {s} {s', s''} := by
  sorry

/-- HOL `HXHYTIJ_concl` (appendix.hl:1147). Discharged 2026-09-30
(LocalAuto1 lane): pure bookkeeping — equal-taustar membership in `BBprime`
plus attainment of the `BBindex` minimum. -/
theorem HXHYTIJ_concl : ∀ (s : ScsV39) (vv ww : ℕ → V3), isScsV39 s →
    vv ∈ BBprime2V39 s → BBsV39 s ww →
    taustarV39 s vv < taustarV39 s ww ∨ BBindexV39 s vv ≤ BBindexV39 s ww := by
  intro s vv ww _ hv _
  simp only [BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
  obtain ⟨⟨hBBv, hminv, hnegv⟩, hidxv⟩ := hv
  by_cases hlt : taustarV39 s vv < taustarV39 s ww
  · exact Or.inl hlt
  · right
    have h1 : taustarV39 s vv ≤ taustarV39 s ww := hminv ww ‹BBsV39 s ww›
    have heq : taustarV39 s ww = taustarV39 s vv := by linarith
    have hwprime : ww ∈ BBprimeV39 s := by
      refine ⟨‹BBsV39 s ww›, ?_, ?_⟩
      · intro w hw
        rw [heq]
        exact hminv w hw
      · rw [heq]
        exact hnegv
    have himg : BBindexV39 s ww ∈ BBindexV39 s '' BBprimeV39 s :=
      ⟨ww, hwprime, rfl⟩
    have hspec := la1minNum_spec _ ⟨_, himg⟩
    rw [hidxv]
    exact hspec.2 _ himg

/-- HOL `ODXLSTCv2_concl` (appendix.hl:1154). Proof pending. -/
theorem ODXLSTCv2_concl : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s → k = s.k → 3 < k →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, ¬(i % k = l % k) → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    False := by
  sorry

/-- HOL `IMJXPHRv2_concl` (appendix.hl:1168). Proof pending. -/
theorem IMJXPHRv2_concl : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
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
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  sorry

/-- HOL `NUXCOEAv2_concl` (appendix.hl:1188). Proof pending. -/
theorem NUXCOEAv2_concl : ∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ),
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
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1))) := by
  sorry

/-! ## Conclusions, part 3 (appendix.hl:1212-1319) -/

/-- HOL `DRNDRDV_concl` (appendix.hl:1212); header note updated: `f'` is the
slope value `8*y6/(y1*y2)` at `y6`. Discharged 2026-09-30 (LocalAuto1 lane):
direct differentiation of `xrr` in the third argument. -/
theorem DRNDRDV_concl : ∀ y1 y2 y6 : ℝ,
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      (Set.univ : Set ℝ) := by
  intro y1 y2 y6 hy
  have h1 : HasDerivAt (fun q : ℝ => q * q) (2 * y6) y6 := by
    have h := (hasDerivAt_id y6).mul (hasDerivAt_id y6)
    rwa [show (id y6 = y6) from rfl,
      show ((1 * y6 + y6 * 1 : ℝ) = 2 * y6) from by ring,
      show ((id * id : ℝ → ℝ) = fun q : ℝ => q * q) from rfl] at h
  have h2 : HasDerivAt (fun q : ℝ => (y1 * y1 + y2 * y2 - q * q) / (2 * y1 * y2))
      (-(2 * y6) / (2 * y1 * y2)) y6 := by
    simpa using (h1.const_sub (y1 * y1 + y2 * y2)).div_const (2 * y1 * y2)
  have h3 : HasDerivAt (fun q : ℝ => 1 - (y1 * y1 + y2 * y2 - q * q) / (2 * y1 * y2))
      (2 * y6 / (2 * y1 * y2)) y6 := by
    have h := h2.const_sub 1
    rwa [show ((-(-(2 * y6) / (2 * y1 * y2)) : ℝ) = 2 * y6 / (2 * y1 * y2)) from by ring] at h
  have h4 : HasDerivAt (fun q : ℝ => 8 * (1 - (y1 * y1 + y2 * y2 - q * q) / (2 * y1 * y2)))
      (8 * y6 / (y1 * y2)) y6 := by
    have h := h3.const_mul 8
    rwa [show ((8:ℝ) * (2 * y6 / (2 * y1 * y2)) = 8 * y6 / (y1 * y2)) from by ring] at h
  exact h4.hasDerivWithinAt

-- NEEDS (LocalAuto1 lane, 2026-09-30): TBRMXRZ1_concl is FALSE as stated
-- (statement frozen; left as `sorry` for the statement-fix lane).  Explicit
-- counterexample: f = id, f' = 1, g = fun z => -z, h' = -1, x = y = 0.  Both
-- derivedForm True hypotheses hold (HasDerivWithinAt id 1 univ 0 resp.
-- HasDerivWithinAt (fun z => -z) (-1) univ 0) and g x = y holds, but
-- reEqvl 1 (-1) = ∃ t > 0, 1 = t * (-1) is false (no positive t).  The HOL
-- source statement (appendix.hl:1216 over calc_derivative.hl:402,
-- `derived_form p f f' x s = (p ==> (f has_real_derivative f') atreal x
-- within s)`) admits the same counterexample, so the flyspeck item itself
-- needs an extra slope-proportionality hypothesis (e.g. 0 < g' x) before it
-- can be discharged.
/-- HOL `TBRMXRZ1_concl` (SF-69 真化：改采 corpus 正本 OCBICBY.hl:1158-1164
链式复合形 `g ∘ f` + 外函数斜率前提 + `0 < f'`，结论 `reEqvl h' g'`——
与 LA22 已证孪生 `TBRMXRZ1_p22` 逐字同形。appendix.hl:1216 摘要形为假
命题：无 g 可导前提时 f∘g 可在 f'(y) = 0 处有非零导数，而 `reEqvl a b`
= `∃ t > 0, a = t * b`。 -/
theorem TBRMXRZ1_concl : ∀ (f g : ℝ → ℝ) (f' g' h' x y : ℝ),
    derivedForm True f f' x (Set.univ : Set ℝ) →
    derivedForm True g g' y (Set.univ : Set ℝ) →
    derivedForm True (g ∘ f) h' x (Set.univ : Set ℝ) →
    0 < f' → f x = y → reEqvl h' g' := by
  sorry

/-- HOL `PQCSXWG1_concl` (appendix.hl:1221). Proof pending. -/
theorem PQCSXWG1_concl : ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
      0 < ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ)) := by
  sorry

/-- HOL `PQCSXWG2_concl` (appendix.hl:1234). Proof pending. -/
theorem PQCSXWG2_concl : ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    ContinuousAt (fun q => mkSimplex1 v0 v1 v2 x1 x2 x3 x4 q x6) x5 := by
  sorry

/-- HOL `EYYPQDW_concl` (appendix.hl:1244). Proof pending. -/
theorem EYYPQDW_concl : ∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x5 x6 s : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < upsX x1 x3 x5 → s = 1 ∨ s = -1 →
    v3 = mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 s →
    Coplanar ({v0, v1, v2, v3} : Set V3) ∧
    x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧
    ∃ t : ℝ, 0 < t ∧ t • cross3 (v3 - v0) (v1 - v0) = s • cross3 (v1 - v0) (v2 - v0) := by
  sorry

/-- HOL `EYYPQDW2_concl` (appendix.hl:1259; `mk_planar` <-> `mkPlanar2`).
Proof pending. -/
theorem EYYPQDW2_concl : ∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < upsX x1 x3 x5 →
    ContinuousAt (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) x3 := by
  sorry

/-- HOL `EYYPQDW3_concl` (appendix.hl:1268; `mk_planar` <-> `mkPlanar2`).
Proof pending. -/
theorem EYYPQDW3_concl : ∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < upsX x1 x3 x5 →
    ContinuousAt (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) v2 := by
  sorry

/-- HOL `FEKTYIY_concl` (appendix.hl:1277). Proof pending. -/
theorem FEKTYIY_concl : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → 3 < s.k →
    ¬Coplanar (({0} ∪ Set.range v : Set V3)) := by
  sorry

/-- HOL `AURSIPD_concl` (appendix.hl:1281; the free `vv` of the source is
bound as `v`). Proof pending. -/
theorem AURSIPD_concl : ∀ (s : ScsV39) (v : ℕ → V3), 3 < s.k → isScsV39 s →
    scsGeneric v → v ∈ MMsV39 s →
    3 + {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ s.k := by
  sorry

/-! ## W5c-F1 helper kit: analytic `arcV` / `atn2` / `arcLength` lemmas
(proves `PPBTYDQ_concl` + `OIQKKEP_concl`; all pieces are within LA1's
existing import closure — no new imports). -/

/-- `arcV 0 x y = arccos (x ⬝ᵥ y / (‖x‖ * ‖y‖))` (angle at the origin;
same idiom as SolidAngle's private `arcV_zero_neg` proof). -/
private theorem w5cF1_arcV_zero (x y : V3) :
    arcV 0 x y = Real.arccos (x ⬝ᵥ y / (‖x‖ * ‖y‖)) := by
  simp only [arcV, dist_zero_right]
  congr 1
  simp

/-- `atn2 x y = arctan (y / x)` whenever `x > 0` (branch-resolved). -/
private theorem w5cF1_atn2_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  rw [atn2]
  split_ifs with hb1 hb2 hb3
  · rfl
  · -- `¬(|y| < x)`, `0 < y`: `π/2 - arctan (x/y) = arctan (y/x)`
    have hz : 0 < y / x := div_pos hb2 hx
    have hinv := Real.arctan_inv_of_pos hz
    rw [inv_div] at hinv
    linarith
  · -- `¬(0 < y)`, `y < 0`: `-(π/2) - arctan (x/y) = arctan (y/x)`
    have hy0 : y < 0 := hb3
    have hz : y / x < 0 := div_neg_of_neg_of_pos hy0 hx
    have hinv := Real.arctan_inv_of_neg hz
    rw [inv_div] at hinv
    linarith
  · -- `y = 0`: `|y| < x` holds, contradicting `hb1` — unreachable branch
    have hy0 : y = 0 := le_antisymm (by linarith) (by linarith)
    rw [hy0] at hb1
    simp at hb1
    exact absurd hx (not_lt.mpr hb1)

/-- `cos (π/2 + w) = -sin w`. -/
private theorem w5cF1_cos_pi_half_add (w : ℝ) :
    Real.cos (Real.pi / 2 + w) = -Real.sin w := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- `arctan z ∈ (-π/2, π/2)`. -/
private theorem w5cF1_arctan_mem (z : ℝ) :
    Real.arctan z < Real.pi / 2 ∧ -Real.pi / 2 < Real.arctan z := by
  constructor
  · exact Real.arctan_lt_pi_div_two z
  · have h := Real.arctan_lt_pi_div_two (-z)
    rw [Real.arctan_neg] at h
    linarith

/-- `arclength 2 2 c = acs ((8 - c^2)/8)` on the flyspeck range `2 ≤ c < 4`
(the angle of the isoceles triangle with legs `2, 2` and base `c`). -/
private theorem w5cF1_arclength222_eq_acos {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c < 4) :
    arcLength 2 2 c = Real.arccos ((8 - c * c) / 8) := by
  have hc0 : (0:ℝ) ≤ c := by linarith
  have hpos : (0:ℝ) < 16 - c * c := by nlinarith
  have hup : upsX (2 * 2) (2 * 2) (c * c) = c ^ 2 * (16 - c * c) := by
    simp only [upsX]
    ring
  have hx : Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) = c * Real.sqrt (16 - c * c) := by
    rw [hup, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0]
  have hxpos : (0:ℝ) < c * Real.sqrt (16 - c * c) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hpos)
  have hxne : c * Real.sqrt (16 - c * c) ≠ 0 := ne_of_gt hxpos
  have hX2Y2 : (c * Real.sqrt (16 - c * c)) ^ 2 + (c * c - 8) ^ 2 = 64 := by
    have hsq : (c * Real.sqrt (16 - c * c)) ^ 2 = c ^ 2 * (16 - c * c) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith : (0:ℝ) ≤ 16 - c * c)]
    rw [hsq]
    ring
  have hdL : arcLength 2 2 c
      = Real.pi / 2 + atn2 (Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)))
          (c * c - 2 * 2 - 2 * 2) := rfl
  have hsimp : (c * c - 2 * 2 - 2 * 2 : ℝ) = c * c - 8 := by ring
  rw [hdL, hsimp, hx, w5cF1_atn2_eq_arctan hxpos]
  refine (Real.arccos_eq_of_eq_cos ?_ ?_ ?_).symm
  · obtain ⟨_, hlo⟩ :=
      w5cF1_arctan_mem ((c * c - 8) / (c * Real.sqrt (16 - c * c)))
    linarith [Real.pi_pos]
  · obtain ⟨hhi, _⟩ :=
      w5cF1_arctan_mem ((c * c - 8) / (c * Real.sqrt (16 - c * c)))
    linarith [Real.pi_pos]
  · rw [w5cF1_cos_pi_half_add, Real.sin_arctan]
    have hsq0 : Real.sqrt (16 - c * c) ≠ 0 :=
      fun he => absurd (Real.sqrt_pos.mpr hpos) (by rw [he]; simp)
    have hsq0b : Real.sqrt (16 - c ^ 2) ≠ 0 := by rw [pow_two]; exact hsq0
    have hsq2 : (c * Real.sqrt (16 - c * c)) ^ 2 ≠ 0 :=
      fun he => hxne (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp he)
    have hsq1 : (1:ℝ) + ((c * c - 8) / (c * Real.sqrt (16 - c * c))) ^ 2
        = 64 / (c * Real.sqrt (16 - c * c)) ^ 2 := by
      rw [div_pow, ← div_self hsq2, ← add_div, hX2Y2]
    rw [hsq1, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 64),
      show (Real.sqrt 64 : ℝ) = 8 from by norm_num,
      Real.sqrt_sq (by nlinarith : (0:ℝ) ≤ c * Real.sqrt (16 - c * c))]
    rw [show ((c * c - 8) / (c * Real.sqrt (16 - c * c))
          / (8 / (c * Real.sqrt (16 - c * c))) : ℝ) = (c * c - 8) / 8
      from by field_simp [hsq0b],
      show (8:ℝ) - c * c = -(c * c - 8) from by ring, neg_div]

/-- For `x, y ≠ 0` and `t < 0`, the origin angles `arcV 0 x y` and
`arcV 0 y (t • x)` add up to `π` (`y` lies on the ray opposite to `x`). -/
private theorem w5cF1_arcV_neg_smul_sum {x y : V3} {t : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t < 0) :
    arcV 0 x y + arcV 0 y (t • x) = Real.pi := by
  have hxn : (0:ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : (0:ℝ) < ‖y‖ := norm_pos_iff.mpr hy
  have htn : ‖t • x‖ = (-t) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht]
  have e1 := w5cF1_arcV_zero x y
  have e2 : arcV 0 y (t • x) = Real.arccos (-(x ⬝ᵥ y / (‖x‖ * ‖y‖))) := by
    simp only [arcV, dist_zero_right, WithLp.ofLp_zero, sub_zero, WithLp.ofLp_smul,
      dotProduct_smul, dotProduct_comm, smul_eq_mul, htn]
    congr 1
    rw [show (‖y‖ * (-t * ‖x‖) : ℝ) = (-t) * (‖x‖ * ‖y‖) from by ring,
      ← div_mul_div_comm, div_neg, div_self ht.ne, neg_mul, one_mul]
  rw [e1, e2, Real.arccos_neg]
  ring

/-- HOL `PPBTYDQ_concl` (appendix.hl:1285). Proof pending. -/
theorem PPBTYDQ_concl : ∀ (u v p : V3), ¬Collinear ℝ ({0, v, p} : Set V3) →
    ¬Collinear ℝ ({0, u, p} : Set V3) →
    arcV 0 u p + arcV 0 p v < Real.pi →
    ¬(0 ∈ convexHull ℝ ({u, v} : Set V3)) := by
  intro u v p hv hu hlt hconv
  have h2set : ∀ (a b : V3), ({a, a, b} : Set V3) = {a, b} := by
    intro a b
    ext z
    simp
  have hu0 : u ≠ 0 := by
    intro he
    refine hu ?_
    rw [he, h2set]
    exact collinear_pair ℝ 0 p
  have hv0 : v ≠ 0 := by
    intro he
    refine hv ?_
    rw [he, h2set]
    exact collinear_pair ℝ 0 p
  have hp0 : p ≠ 0 := by
    intro he
    refine hu ?_
    rw [he]
    have hz : ({0, u, (0:V3)} : Set V3) = {0, u} := by ext z; simp; tauto
    rw [hz]
    exact collinear_pair ℝ 0 u
  have hcomb : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ a • u + b • v = (0:V3) := by
    rw [convexHull_pair] at hconv
    rw [mem_segment_iff_div] at hconv
    obtain ⟨a, b, ha, hb, hsum, hvec⟩ := hconv
    refine ⟨a / (a + b), b / (a + b), div_nonneg ha (le_of_lt hsum),
      div_nonneg hb (le_of_lt hsum),
      (by rw [← add_div, div_self (ne_of_gt hsum)]; norm_num), ?_⟩
    exact hvec
  obtain ⟨a, b, ha, hb, hsum, hvec⟩ := hcomb
  rcases lt_or_ge 0 b with hbp | hb0
  · rcases lt_or_ge 0 a with hap | ha0
    · -- main case: both coefficients positive ⇒ v = (-(a / b)) • u, negative scalar
      exact hlt.ne (by
        have hbn : b ≠ 0 := ne_of_gt hbp
        have htpos : (0:ℝ) < a / b := div_pos hap hbp
        have hsm : b • v = b • ((-(a / b)) • u) := by
          rw [smul_smul, show (b * -(a / b) : ℝ) = -a from by field_simp, neg_smul,
            eq_neg_of_add_eq_zero_right hvec]
        have hvt : v = (-(a / b)) • u := smul_right_injective V3 hbn hsm
        rw [hvt]
        rw [w5cF1_arcV_neg_smul_sum hu0 hp0 (by linarith)])
    · -- a = 0 ⇒ v = 0, contradicting ¬Collinear {0, v, p}
      have hae : a = 0 := by linarith
      rw [hae, zero_smul, zero_add] at hvec
      rw [smul_eq_zero] at hvec
      rcases hvec with he | he
      · exact absurd he hbp.ne'
      · exact hv (by rw [he, h2set]; exact collinear_pair ℝ 0 p)
  · -- b = 0 ⇒ u = 0, contradicting ¬Collinear {0, u, p}
    have hbe : b = 0 := by linarith
    rw [hbe, zero_smul, add_zero] at hvec
    rw [smul_eq_zero] at hvec
    rcases hvec with he | he
    · exact absurd he (fun hc => by linarith)
    · exact hu (by rw [he, h2set]; exact collinear_pair ℝ 0 p)

/-- HOL `MXQTIED_concl` (appendix.hl:1288). Proof pending. -/
theorem MXQTIED_concl : ∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s → isScsV39 s' →
    scsBasicV39 s → scsBasicV39 s' → scsM s = scsM s' → s.k = s'.k →
    v ∈ MMsV39 s → BBsV39 s' v → s.d = s'.d →
    (∀ i, s'.a i (i + 1) = s.a i (i + 1)) →
    (∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j) → v ∈ MMsV39 s' := by
  intro s s' v _ _ hb hb' _ hkk hv hvs' hdd hnb hmono
  obtain hu' := hb'.1
  rw [unadorned_MMs_concl s' hu']
  simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
  obtain ⟨⟨⟨hBBs, hmin, hneg⟩, hidx⟩, -, -, -, -, -⟩ := hv
  -- dsv and taustar agree pointwise on s vs s' (J-side sums are empty)
  have hJs : ∀ i j, s.J i j = False := hb.2
  have hJs' : ∀ i j, s'.J i j = False := hb'.2
  have hsetS : {i : ℕ | i < s.k ∧ s.J i (i + 1)} = ∅ := by
    ext i; simp [hJs]
  have hsetS' : {i : ℕ | i < s'.k ∧ s'.J i (i + 1)} = ∅ := by
    ext i; simp [hJs']
  have hdsv : ∀ x, dsvV39 s x = dsvV39 s' x := by
    intro x
    simp only [dsvV39, hsetS, hsetS']
    simp [hdd, setSum]
  have htau : ∀ x, taustarV39 s x = taustarV39 s' x := by
    intro x
    simp only [taustarV39]
    rw [hkk, hdsv x]
  -- BBs s' ⊆ BBs s (monotone bounds)
  have hBBsub : ∀ x, BBsV39 s' x → BBsV39 s x := by
    intro x hx
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · rw [hkk]
      exact hx.2.1
    · intro i j
      exact ⟨(hmono i j).1.trans (hx.2.2.1 i j).1, (hx.2.2.1 i j).2.trans (hmono i j).2⟩
    · rw [hkk]
      exact hx.2.2.2
  -- v is taustar-minimal for s' as well
  have hv' : v ∈ BBprimeV39 s' := by
    refine ⟨hvs', ?_, ?_⟩
    · intro y hy
      rw [← htau v, ← htau y]
      exact hmin y (hBBsub y hy)
    · rw [← htau]
      exact hneg
  -- BBindex transport (neighbour values agree)
  have hBI : ∀ x, BBindexV39 s' x = BBindexV39 s x := by
    intro x
    have seteq : {i : ℕ | i < s'.k ∧ s'.a i (i + 1) = dist (x i) (x (i + 1))} =
        {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (x i) (x (i + 1))} := by
      ext i
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hlt, hval⟩
        exact ⟨by rw [hkk]; exact hlt, by rw [← hnb i]; exact hval⟩
      · rintro ⟨hlt, hval⟩
        exact ⟨by rw [← hkk]; exact hlt, by rw [hnb i]; exact hval⟩
    simp only [BBindexV39]
    rw [seteq]
  refine And.intro hv' ?_
  -- index bookkeeping: the min of s' is attained at some w, which is then
  -- taustar-equal to v, hence also index-minimal for s
  have himg : (BBindexV39 s' '' BBprimeV39 s').Nonempty := ⟨BBindexV39 s' v, v, hv', rfl⟩
  obtain ⟨hmin0, hminle⟩ := la1minNum_spec _ himg
  obtain ⟨w, ⟨hw, hwval⟩⟩ := hmin0
  obtain ⟨hBBw, hminw, hnegw⟩ := hw
  have htw : taustarV39 s w = taustarV39 s v := by
    have h1 : taustarV39 s' w ≤ taustarV39 s' v := hminw v hvs'
    have h2 : taustarV39 s v ≤ taustarV39 s w := hmin w (hBBsub w hBBw)
    rw [← htau w, ← htau v] at h1
    linarith [h1, h2]
  have hw'S : v ∈ BBprimeV39 s := ⟨hBBs, hmin, hneg⟩
  have hwS : w ∈ BBprimeV39 s := by
    refine ⟨hBBsub w hBBw, ?_, ?_⟩
    · intro y hy
      rw [htw]
      exact hmin y hy
    · rw [htw]
      exact hneg
  have himgS : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s v, v, hw'S, rfl⟩
  have hspecS := la1minNum_spec _ himgS
  rw [hBI]
  have hle : BBindexMinV39 s' ≤ BBindexV39 s v := by
    rw [← hBI]
    exact hminle _ ⟨v, hv', rfl⟩
  have h3 : BBindexV39 s v ≤ BBindexMinV39 s' := by
    rw [hidx]
    have h5 : BBindexMinV39 s ≤ BBindexV39 s w := hspecS.2 _ ⟨w, hwS, rfl⟩
    unfold BBindexMinV39
    rw [← hwval, hBI]
    exact h5
  exact Nat.le_antisymm h3 hle

/-- HOL `SYNQIWN_concl` (SF-70 真化：改采 corpus 正本 OCBICBY.hl:2506-2520
形——mnt11 前提 + k 簿记 `s.k = k ∧ 3 < k` + 6 路 hears 套件 + 两条
`≤ 2*h0` 边前提，结论角点 `azim 0 (v i) (v (i+1)) (v (i+k-1))`。与 LA22
孪生 `SYNQIWN_p22` 逐字同形；appendix.hl:1296 摘要形为 k=3 特化残影，
corpus 无原证)。 -/
theorem SYNQIWN_concl : main_nonlinear_terminal_v11 →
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

/-- HOL `XWNHLMD_concl` (SF-71 真化：补 corpus 正本 PPBTYDQ.hl:574-581
的 `s.d ≤ s'.d` 前提——appendix.hl:1303 摘要同名 let 丢了它；与 LA26
已证孪生 `XWNHLMD_p26` 逐字同形)。 -/
theorem XWNHLMD_concl : ∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s → isScsV39 s' →
    scsBasicV39 s → scsBasicV39 s' → s.k = s'.k → s.d ≤ s'.d →
    v ∈ MMsV39 s → BBsV39 s' v →
    scsArrowV39 {s} {s'} := by
  sorry

/-- HOL `OIQKKEP_concl` (appendix.hl:1309). Proof pending. -/
theorem OIQKKEP_concl : ∀ (u v : V3) (c : ℝ), u ∈ ballAnnulus → v ∈ ballAnnulus →
    c < 4 → 2 ≤ dist u v → dist u v ≤ c → arcV 0 u v ≤ arcLength 2 2 c := by
  intro u v c hu hv hc4 hd2 hdc
  have hu' : dist u 0 ≤ 2 * h0 ∧ ¬(dist u 0 < 2) := by
    simpa [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_self] using hu
  have hv' : dist v 0 ≤ 2 * h0 ∧ ¬(dist v 0 < 2) := by
    simpa [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_self] using hv
  have hux : (2:ℝ) ≤ ‖u‖ := by
    rw [← dist_zero_right]
    exact le_of_not_gt hu'.2
  have hvx : (2:ℝ) ≤ ‖v‖ := by
    rw [← dist_zero_right]
    exact le_of_not_gt hv'.2
  have hup : (0:ℝ) < ‖u‖ * ‖v‖ :=
    mul_pos (lt_of_lt_of_le (by norm_num) hux) (lt_of_lt_of_le (by norm_num) hvx)
  have e1 : arcV 0 u v = Real.arccos (u ⬝ᵥ v / (‖u‖ * ‖v‖)) := w5cF1_arcV_zero u v
  have hnormsub : dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u ⬝ᵥ v) := by
    have h1 : (u : V3) ⬝ᵥ u = ‖u‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq u
    have h2 : (v : V3) ⬝ᵥ v = ‖v‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq v
    have h3 : (u - v : V3) ⬝ᵥ (u - v : V3) = ‖u - v‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq (u - v)
    have h4 : (u - v : V3) ⬝ᵥ (u - v : V3) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      rw [← Kepler.Geom.inner_eq_dot (u - v : V3) (u - v : V3)]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm, Kepler.Geom.inner_eq_dot]
      ring
    rw [dist_eq_norm, ← h3, h4, h1, h2]
    ring
  have hdc2 : dist u v ^ 2 ≤ c ^ 2 := by
    have hge : (0:ℝ) ≤ dist u v := by
      rw [dist_eq_norm]
      exact norm_nonneg _
    nlinarith
  have hxy4 : (4:ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith
  have hstep : (8:ℝ) * (u ⬝ᵥ v) ≥ 8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖) := by
    have hA4 : (8:ℝ) * (u ⬝ᵥ v) = 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * dist u v ^ 2 := by
      linear_combination 4 * hnormsub
    have hmid : (4:ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * c ^ 2
        ≥ 8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖) := by
      have heq : (4:ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * c ^ 2
          - (8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖))
          = 4 * (‖u‖ - ‖v‖) ^ 2 + c ^ 2 * (‖u‖ * ‖v‖ - 4) := by ring
      have hpos2 : (0:ℝ) ≤ 4 * (‖u‖ - ‖v‖) ^ 2 + c ^ 2 * (‖u‖ * ‖v‖ - 4) :=
        add_nonneg (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
          (mul_nonneg (sq_nonneg c) (by linarith))
      linarith
    linarith
  have hq2 : ((8 - c * c : ℝ) / 8) ≤ u ⬝ᵥ v / (‖u‖ * ‖v‖) := by
    rw [le_div_iff₀ hup]
    have hdv : ((8 - c * c) / 8) * (‖u‖ * ‖v‖) ≤ u ⬝ᵥ v := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
      linarith
    exact hdv
  have e2 : arcLength 2 2 c = Real.arccos ((8 - c * c) / 8) :=
    w5cF1_arclength222_eq_acos (by linarith) hc4
  calc arcV 0 u v = Real.arccos (u ⬝ᵥ v / (‖u‖ * ‖v‖)) := e1
    _ ≤ Real.arccos ((8 - c * c) / 8) := Real.arccos_le_arccos hq2
    _ = arcLength 2 2 c := e2.symm

/-- HOL `AXJRPNC_concl` (appendix.hl:1313). Proof pending. -/
theorem AXJRPNC_concl : ∀ (s : ScsV39) (v : ℕ → V3) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → v ∈ MMsV39 s → (∀ i, s.b i (i + 1) ≤ cstab) →
    Lunar (v i) (v j) (Set.range v) (Set.range fun i => {v i, v (i + 1)}) →
    s.k = 6 ∧ v j = v (i + 3) := by
  sorry

/-! ## Concrete systems: I / T rows (appendix.hl:878-938) -/

/-- HOL `scs_6I1` (appendix.hl:878). -/
noncomputable def scs6I1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6)

/-- HOL `scs_5I1` (appendix.hl:881). -/
noncomputable def scs5I1 : ScsV39 :=
  mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)

/-- HOL `scs_4I1` (appendix.hl:884). -/
noncomputable def scs4I1 : ScsV39 :=
  mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)

/-- HOL `scs_3I1` (appendix.hl:888). -/
noncomputable def scs3I1 : ScsV39 :=
  mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)

/-- HOL `scs_5I2` (appendix.hl:892). -/
noncomputable def scs5I2 : ScsV39 :=
  mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6)

/-- HOL `scs_4I2` (appendix.hl:896). -/
noncomputable def scs4I2 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)

/-- HOL `scs_5I3` (appendix.hl:900). -/
noncomputable def scs5I3 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
      ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_4I3` (appendix.hl:905). -/
noncomputable def scs4I3 : ScsV39 :=
  mkUnadornedV39 4 0.477
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_6T1` (appendix.hl:912). -/
noncomputable def scs6T1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 2 6)

/-- HOL `scs_5T1` (appendix.hl:915). -/
noncomputable def scs5T1 : ScsV39 :=
  mkUnadornedV39 5 0.616 (csAdj 5 2 cstab) (csAdj 5 2 6)

/-- HOL `scs_4T1` (appendix.hl:918). -/
noncomputable def scs4T1 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 2 6)

/-- HOL `scs_4T2` (appendix.hl:922). -/
noncomputable def scs4T2 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 3)

/-- HOL `scs_4T3` (appendix.hl:925). -/
noncomputable def scs4T3 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4)

/-- HOL `scs_4T4` (appendix.hl:930). -/
noncomputable def scs4T4 : ScsV39 :=
  mkUnadornedV39 4 0.477
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

/-- HOL `scs_4T5` (appendix.hl:935). -/
noncomputable def scs4T5 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

/-! ## Concrete systems: 3T row and M rows (appendix.hl:940-1050) -/

/-- HOL `scs_3T1` (appendix.hl:940, `scs_3T1_PRELIM`). -/
noncomputable def scs3T1 : ScsV39 :=
  ScsV39.mk 3 0.11 (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (fun _ _ => False) (fun _ => False) (fun _ => False) (fun _ => False)

/-- HOL `scs_3T1` equation (appendix.hl:948). -/
theorem scs_3T1 : scs3T1 = mkUnadornedV39 3 0.11
    (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3) := rfl

/-- HOL `scs_3T2` (appendix.hl:958). -/
noncomputable def scs3T2 : ScsV39 :=
  mkUnadornedV39 3 0 (funlistV39 [] 2 3) (funlistV39 [] 2 3)

/-- HOL `scs_3T3` (appendix.hl:965). -/
noncomputable def scs3T3 : ScsV39 :=
  mkUnadornedV39 3 0.476 (funlistV39 [] (2 * h0) 3) (funlistV39 [] cstab 3)

/-- HOL `scs_3T4` (appendix.hl:971). -/
noncomputable def scs3T4 : ScsV39 :=
  mkUnadornedV39 3 0.2759 (funlistV39 [((0, 1), 2)] (2 * h0) 3)
    (funlistV39 [((0, 1), 2 * h0)] cstab 3)

/-- HOL `scs_3T5` (appendix.hl:977). -/
noncomputable def scs3T5 : ScsV39 :=
  mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3)
    (funlistV39 [((0, 1), Real.sqrt 8)] (2 * h0) 3)

/-- HOL `scs_3T6'` (appendix.hl:983). -/
noncomputable def scs3T6' : ScsV39 :=
  mkUnadornedV39 3 0.4348
    (funlistV39 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3)

/-- HOL `scs_3T7` (appendix.hl:989). -/
noncomputable def scs3T7 : ScsV39 :=
  mkUnadornedV39 3 0.2565
    (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3)
    (funlistV39 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3)

/-- HOL `scs_6M1` (appendix.hl:994). -/
noncomputable def scs6M1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 (2 * h0) 6)

/-- HOL `scs_5M1` (appendix.hl:997). -/
noncomputable def scs5M1 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
      ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_5M2` (appendix.hl:1002). -/
noncomputable def scs5M2 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 5)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_4M1` (appendix.hl:1007). -/
noncomputable def scs4M1 : ScsV39 :=
  mkUnadornedV39 4 0.3401
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M2` (appendix.hl:1012). -/
noncomputable def scs4M2 : ScsV39 :=
  mkUnadornedV39 4 0.3789
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M3'` (appendix.hl:1017). -/
noncomputable def scs4M3' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M4'` (appendix.hl:1022). -/
noncomputable def scs4M4' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M5'` (appendix.hl:1027). -/
noncomputable def scs4M5' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M6'` (appendix.hl:1032). -/
noncomputable def scs4M6' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M7` (appendix.hl:1037). -/
noncomputable def scs4M7 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M8` (appendix.hl:1042). -/
noncomputable def scs4M8 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_3M1` (appendix.hl:1047). -/
noncomputable def scs3M1 : ScsV39 :=
  mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)

/-- HOL `pos_imp_scs_arrow_empty`. -/
theorem pos_imp_scs_arrow_empty_p22 (s : ScsV39)
    (h : ∀ vv, BBsV39 s vv → 0 ≤ taustarV39 s vv) :
    scsArrowV39 {s} ∅ := by
  refine ⟨fun x hx => absurd hx (by simp), ?_⟩
  refine Or.inl fun s' hs' => ?_
  rw [Set.mem_singleton_iff] at hs'
  subst hs'
  by_contra hne
  obtain ⟨vv, hvv⟩ := Set.nonempty_iff_ne_empty.mpr hne
  -- keep `BBindexV39 = BBindexMinV39` opaque: unfolding it to
  -- `encard-match = choice-projection` breaks dependent case analysis;
  -- projections instead of rcases so the contaminated equation is never cleared
  simp only [MMsV39, Set.mem_setOf_eq] at hvv
  have hp2 := hvv.1
  simp only [BBprime2V39, Set.mem_setOf_eq] at hp2
  have hbp := hp2.1
  simp only [BBprimeV39, Set.mem_setOf_eq] at hbp
  linarith [h vv hbp.1, hbp.2.2]


/-! ## Conclusions, part 4 (appendix.hl:1321-1408) -/

/-- HOL `RRCWNSJ_concl` (appendix.hl:1321). Proof pending. -/
theorem RRCWNSJ_concl : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → scsBasicV39 s →
    3 < s.k → v ∈ MMsV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.b i (i + 1) ≤ cstab) → scsGeneric v := by
  sorry

/-- HOL `JCYFMRP_concl` (appendix.hl:1329). Proof pending. -/
theorem JCYFMRP_concl : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → v ∈ MMsV39 s →
    scsGeneric v → scsBasicV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 → 3 < s.k →
    (∀ i, s.a i (i + 1) = 2) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    ∃ i, dist (v i) (v (i + 1)) = 2 := by
  sorry

/-- HOL `TFITSKC_concl` (appendix.hl:1337). Proof pending. -/
theorem TFITSKC_concl : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    3 < s.k → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    s.a (i + 1) (i + 2) = 2 → s.b (i + 1) (i + 2) = 2 * h0 →
    dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → (s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) ∧
      4 * h0 < s.b i j) →
    2 < s.b i (i + 1) → s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) →
    dist (v (i + 1)) (v (i + 2)) = 2 := by
  sorry

/-- HOL `CQAOQLR_concl` (SF-72 真化：改采 corpus 文件级注册表
CQAOQLR.hl:233-243 形——mnt11 前提 + `3 < s.k` + diag 组 `4*h0 < b`
合取 + 两条 `2 < b` 与两条 `a < b` 严格边前提，`b ≤ 2*h0` 上界形。与
LA16 `CQAOQLR_concl_p16` 逐字同形；appendix.hl:1349 摘要形为其失真
缩写)。 -/
theorem CQAOQLR_concl : main_nonlinear_terminal_v11 →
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

/-- HOL `JLXFDMJ_concl` (appendix.hl:1357). Proof pending. -/
theorem JLXFDMJ_concl : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s → dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.a i (i + 1) < s.b i (i + 1)) →
    s.a i (i + 1) = 2 → s.b i (i + 1) ≤ 2 * h0 →
    ∀ j, j ∉ scsM s → dist (v j) (v (j + 1)) = 2 := by
  sorry

/-! ### `WKEIDFT_concl` discharge kit (lanes `wkeidft2-w3`/`wkeidft3-w3`; private `_p1` names)

HOL route (WKEIDFT.hl:809-817) consumes `WKEIDFT_EQU_V2` (:769) and then
`YXIONXL3`.  In this file `YXIONXL3_concl` is a `sorry` (a true copy lives in
LA12, but `LocalAuto1` does not import it and the import block is frozen), so
consuming it would move the debt instead of closing it.  Bypass: unfold
`scsArrowV39` on the singleton sets and close the second disjunct by
transporting the `MMsV39` member along the `scsPropEquV39` shift — the
unadorned/stab special case of LA12's `TRANS_BBPRIME2_SUBSET`, rebuilt here
privately (`unadorned_MMs_concl` kills the str/lo/hi/am/bm clauses).  The set
identity `scsStabDiagV39 s p' q' = scsPropEquV39 (scsStabDiagV39 s p q) i`
(HOL `WKEIDFT_EQU_V2`) is re-proved from `scs_inj`; the shift direction is the
HOL one, `SUR_MOD_FUN` at `[p'; p; k]` giving `(i + p') % k = p % k`. -/

/-- Adding a common offset preserves residue equality. -/
private theorem la1p1_mdeq_add {k c a b : ℕ} (h : a % k = b % k) :
    (c + a) % k = (c + b) % k := by
  calc (c + a) % k = (c % k + a % k) % k := Nat.add_mod c a k
    _ = (c % k + b % k) % k := by rw [h]
    _ = (c + b) % k := (Nat.add_mod c b k).symm

/-- Adding a common offset is cancellable for residue equality. -/
private theorem la1p1_mdeq_cancel {k c a b : ℕ} (h : (c + a) % k = (c + b) % k) :
    a % k = b % k :=
  Nat.ModEq.add_left_cancel' c h

/-- `((i + m) + k - i % k) % k = m % k`: the backward shift of a forward
shift is the identity. -/
private theorem la1p1_back_self {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    ((i + m) + k - i % k) % k = m % k := by
  have hdm : i / k * k + i % k = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i k
  have h1 : i % k ≤ i := by omega
  have e1 : (i + m) + k - i % k = m + (i / k + 1) * k := by
    have h2 : (i / k + 1) * k = i / k * k + k := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [e1]
  exact la1periodic_mul (f := fun x : ℕ => x % k)
    (fun x => Nat.add_mod_right x k) (i / k + 1) m

/-- `(m % k + k - i % k) % k = (m + k - i % k) % k`. -/
private theorem la1p1_back_mod {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    (m % k + k - i % k) % k = (m + k - i % k) % k := by
  have hc : i % k ≤ k := le_of_lt (Nat.mod_lt i hk)
  have he1 : m % k + k - i % k = m % k + (k - i % k) := by omega
  have hA : (m % k + (k - i % k)) % k = (m + (k - i % k)) % k :=
    Nat.ModEq.add_right _ (Nat.mod_mod m k)
  have he2 : (m + (k - i % k)) % k = (m + k - i % k) % k := by
    congr 1
    omega
  rw [he1, hA, he2]

/-- `((m + i) % k + k - i % k) % k = m % k`: the backward shift applied at the
residue of `m + i` recovers `m`. -/
private theorem la1p1_back_idx0 {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    ((m + i) % k + k - i % k) % k = m % k := by
  have hc : i % k ≤ k := le_of_lt (Nat.mod_lt i hk)
  have hdm : i / k * k + i % k = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i k
  have hm : (i / k + 1) * k = i / k * k + k := by rw [Nat.add_mul, Nat.one_mul]
  have h1 : (m + i) % k + k - i % k = (m + i) % k + (k - i % k) := by omega
  have h2 : ((m + i) % k + (k - i % k)) % k = ((m + i) + (k - i % k)) % k :=
    Nat.ModEq.add_right _ (Nat.mod_mod (m + i) k)
  have h3 : (m + i) + (k - i % k) = m + (i / k + 1) * k := by omega
  rw [h1, h2, h3, la1periodic_mul (f := fun x : ℕ => x % k)
    (fun x => Nat.add_mod_right x k) (i / k + 1) m]

/-- `((m + i) % k + 1 + k - i % k) % k = (m + 1) % k`: same for the residue
successor. -/
private theorem la1p1_back_idx1 {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    ((m + i) % k + 1 + k - i % k) % k = (m + 1) % k := by
  have hc : i % k ≤ k := le_of_lt (Nat.mod_lt i hk)
  have hdm : i / k * k + i % k = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i k
  have hm : (i / k + 1) * k = i / k * k + k := by rw [Nat.add_mul, Nat.one_mul]
  have h1 : (m + i) % k + 1 + k - i % k = (m + i) % k + (1 + (k - i % k)) := by omega
  have h2 : ((m + i) % k + (1 + (k - i % k))) % k
      = ((m + i) + (1 + (k - i % k))) % k :=
    Nat.mod_add_mod (m + i) k (1 + (k - i % k))
  have h3 : (m + i) + (1 + (k - i % k)) = (m + 1) + (i / k + 1) * k := by omega
  rw [h1, h2, h3, la1periodic_mul (f := fun x : ℕ => x % k)
    (fun x => Nat.add_mod_right x k) (i / k + 1) (m + 1)]

/-- `psort` equality from matching residues (direct case). -/
private theorem la1p1_psort_eq {k a b c d : ℕ} (h1 : a % k = c % k)
    (h2 : b % k = d % k) : psort k (a, b) = psort k (c, d) := by
  simp only [psort, h1, h2]

/-- `psort` equality in residue form (iff completion of `la1psort_cases`). -/
private theorem la1p1_psort_iff {k : ℕ} (a b c d : ℕ) :
    psort k (a, b) = psort k (c, d) ↔
      (a % k = c % k ∧ b % k = d % k) ∨ (a % k = d % k ∧ b % k = c % k) := by
  constructor
  · exact la1psort_cases
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact la1p1_psort_eq h1 h2
    · exact (la1psort_symm k a b).trans (la1p1_psort_eq h2 h1)

/-- The `scs`-shift transport of `psort` classes (HOL `DIAG_PSORT`), in the
direction used by `WKEIDFT`: shifting `(u, v)` by `i` trades the base pair
`(p, q)` for `(p', q')` where `(i + p') % k = p % k` and `p' + q = p + q'`. -/
private theorem la1p1_psort_shift {k i p q p' q' u v : ℕ} (hk : 0 < k)
    (hmod : (i + p') % k = p % k) (hsum : p' + q = p + q') :
    psort k (p', q') = psort k (u, v) ↔ psort k (p, q) = psort k (i + u, i + v) := by
  have hqp : Nat.ModEq k (i + q') q := by
    have h1 : Nat.ModEq k (q' + p) (q + p') := by
      show (q' + p) % k = (q + p') % k
      rw [Nat.add_comm q' p, Nat.add_comm q p', hsum]
    have h2 : Nat.ModEq k (i + (q' + p)) (q + (i + p')) := by
      refine (Nat.ModEq.add_left i h1).trans ?_
      rw [← Nat.add_assoc i q p', Nat.add_comm i q, ← Nat.add_assoc q i p']
    refine Nat.ModEq.add_right_cancel' p ?_
    rw [Nat.add_assoc]
    exact h2.trans (Nat.ModEq.add_left q hmod)
  constructor
  · intro h
    obtain hc | hc := la1psort_cases h
    · refine (la1p1_psort_iff p q (i + u) (i + v)).2 ?_
      refine Or.inl ⟨?_, ?_⟩
      · show p % k = (i + u) % k
        rw [← Nat.ModEq.add_left i hc.1, hmod]
      · show q % k = (i + v) % k
        rw [← Nat.ModEq.add_left i hc.2, hqp]
    · refine (la1p1_psort_iff p q (i + u) (i + v)).2 ?_
      refine Or.inr ⟨?_, ?_⟩
      · show p % k = (i + v) % k
        rw [← Nat.ModEq.add_left i hc.1, hmod]
      · show q % k = (i + u) % k
        rw [← Nat.ModEq.add_left i hc.2, hqp]
  · intro h
    obtain hc | hc := la1psort_cases h
    · refine (la1p1_psort_iff p' q' u v).2 ?_
      refine Or.inl ⟨?_, ?_⟩
      · show p' % k = u % k
        exact (Nat.ModEq.add_left_cancel' i (show Nat.ModEq k (i + u) (i + p') from by
          show (i + u) % k = (i + p') % k
          rw [← hc.1, ← hmod])).symm
      · show q' % k = v % k
        exact (Nat.ModEq.add_left_cancel' i (show Nat.ModEq k (i + v) (i + q') from by
          show (i + v) % k = (i + q') % k
          rw [← hc.2, ← hqp])).symm
    · refine (la1p1_psort_iff p' q' u v).2 ?_
      refine Or.inr ⟨?_, ?_⟩
      · show p' % k = v % k
        exact (Nat.ModEq.add_left_cancel' i (show Nat.ModEq k (i + v) (i + p') from by
          show (i + v) % k = (i + p') % k
          rw [← hc.1, hmod])).symm
      · show q' % k = u % k
        exact (Nat.ModEq.add_left_cancel' i (show Nat.ModEq k (i + u) (i + q') from by
          show (i + u) % k = (i + q') % k
          rw [← hc.2, hqp])).symm

/-- Diagonal-ness is preserved by a common offset. -/
private theorem la1p1_diag_shift {k i u v : ℕ} :
    scsDiag k (i + u) (i + v) ↔ scsDiag k u v := by
  constructor
  · intro h
    refine ⟨fun he => h.1 ?_, fun he => h.2.1 ?_, fun he => h.2.2 ?_⟩
    · exact la1p1_mdeq_add (c := i) he
    · have hh := la1p1_mdeq_add (c := i) (k := k) (a := u + 1) (b := v) he
      rwa [← Nat.add_assoc] at hh
    · have hh := la1p1_mdeq_add (c := i) (k := k) (a := u) (b := v + 1) he
      rwa [← Nat.add_assoc] at hh
  · intro h
    refine ⟨fun he => h.1 ?_, fun he => h.2.1 ?_, fun he => h.2.2 ?_⟩
    · exact la1p1_mdeq_cancel (c := i) he
    · exact la1p1_mdeq_cancel (c := i) (k := k) (a := u + 1) (b := v) he
    · exact la1p1_mdeq_cancel (c := i) (k := k) (a := u) (b := v + 1) he

/-- Successor-slot value: `f r t = c` whenever `t` is the residue successor
of `r`. -/
private theorem la1p1_adj_val {f : ℕ → ℕ → ℝ} {c : ℝ} {k : ℕ} (hk : 0 < k)
    (hper : Periodic2 f k) (hc : ∀ m, f m (m + 1) = c) {r t : ℕ}
    (ht : t % k = (r % k + 1) % k) : f r t = c := by
  have hm : r % k < k := Nat.mod_lt _ hk
  have h1 : f r t = f (r % k) (t % k) := la1periodic2_mod hper r t
  rw [h1, ht]
  rcases Nat.lt_or_ge (r % k + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h2]
    exact hc (r % k)
  · have h3 : r % k + 1 = k := by omega
    have h5 : f (r % k) k = c := by
      have h0 := hc (r % k)
      rwa [h3] at h0
    have h6 : f (r % k) k = f (r % k) 0 := by
      rw [la1periodic2_mod hper (r % k) k]
      simp
    rw [h3, Nat.mod_self, ← h6]
    exact h5

/-- One-step diagonal transport: `f x (x+1) = f (x%k) (x%k+1)`. -/
private theorem la1p1_per2_step {f : ℕ → ℕ → ℝ} {k : ℕ} (hper : Periodic2 f k)
    (x : ℕ) : f x (x + 1) = f (x % k) (x % k + 1) := by
  have hx : x % k + x / k * k = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x k
  have hy : x % k + 1 + x / k * k = x + 1 := by omega
  have hA : f x (x + 1) = f (x % k + x / k * k) (x + 1) := by rw [hx]
  have hB : f (x % k + x / k * k) (x + 1) = f (x % k) (x + 1) :=
    la1periodic_mul (f := fun m => f m (x + 1)) (fun m => (hper m (x + 1)).1)
      (x / k) (x % k)
  have hC : f (x % k) (x + 1) = f (x % k) (x % k + 1 + x / k * k) := by rw [hy]
  have hD : f (x % k) (x % k + 1 + x / k * k) = f (x % k) (x % k + 1) :=
    la1periodic_mul (f := fun m => f (x % k) m) (fun m => (hper (x % k) m).2)
      (x / k) (x % k + 1)
  rw [hA, hB, hC, hD]

/-- Polymorphic range shift (periodic re-indexing does not change the range). -/
private theorem la1p1_range_shift {α : Type} {x : ℕ → α} {k i : ℕ} (hk : 0 < k)
    (hxper : Periodic x k) :
    Set.range (fun m => x (i + m)) = Set.range x := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨i + m, rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(m + k - i % k) % k, ?_⟩
    show x (i + ((m + k - i % k) % k)) = x m
    have h1 : x (i + ((m + k - i % k) % k)) = x ((i + ((m + k - i % k) % k)) % k) :=
      la1periodic_mod hxper _
    rw [h1, la1shift_rho hk m, la1periodic_mod hxper m]

/-- Residue-level regime invariance: a slot function pinned by the pair
regime (equal / successor / predecessor / `scsDiag` residues) takes the same
value at `(x, y)` and at the `i`-shifted residues. -/
private theorem la1p1_regime_res {f : ℕ → ℕ → ℝ} {c0 c1 cd : ℝ} {k i x y : ℕ}
    (hk : 0 < k) (hper : Periodic2 f k) (hsym : ∀ u v, f u v = f v u)
    (hm0 : ∀ m, f m m = c0) (hm1 : ∀ m, f m (m + 1) = c1)
    (hd : ∀ u v, scsDiag k u v → f u v = cd) :
    f x y = f ((i + x) % k) ((i + y) % k) := by
  by_cases h1 : x % k = y % k
  · have hshift : (i + x) % k = (i + y) % k := la1p1_mdeq_add (c := i) h1
    rw [la1periodic2_mod hper x y, h1, hm0, hshift, hm0]
  · by_cases h2 : y % k = (x % k + 1) % k
    · have hy2 : (i + y) % k = ((i + x) % k + 1) % k := by
        have e1 : y % k = (x + 1) % k := by rw [h2, Nat.mod_add_mod]
        have e2 : (i + y) % k = (i + (x + 1)) % k := la1p1_mdeq_add (c := i) e1
        rw [e2, ← Nat.add_assoc, Nat.mod_add_mod]
      have hv1 : f x y = c1 := la1p1_adj_val hk hper hm1 h2
      have hv2 : f ((i + x) % k) ((i + y) % k) = c1 :=
        la1p1_adj_val hk hper hm1 (t := (i + y) % k) (r := (i + x) % k)
          (by rw [Nat.mod_mod, Nat.mod_mod]; exact hy2)
      rw [hv1, hv2]
    · by_cases h3 : x % k = (y % k + 1) % k
      · have hx3 : (i + x) % k = ((i + y) % k + 1) % k := by
          have e1 : x % k = (y + 1) % k := by rw [h3, Nat.mod_add_mod]
          have e2 : (i + x) % k = (i + (y + 1)) % k := la1p1_mdeq_add (c := i) e1
          rw [e2, ← Nat.add_assoc, Nat.mod_add_mod]
        have hA1 : f y x = c1 := la1p1_adj_val hk hper hm1 h3
        have hA2 : f ((i + y) % k) ((i + x) % k) = c1 :=
          la1p1_adj_val hk hper hm1 (t := (i + x) % k) (r := (i + y) % k)
            (by rw [Nat.mod_mod, Nat.mod_mod]; exact hx3)
        calc f x y = f y x := hsym x y
          _ = c1 := hA1
          _ = f ((i + y) % k) ((i + x) % k) := hA2.symm
          _ = f ((i + x) % k) ((i + y) % k) := (hsym ((i + x) % k) ((i + y) % k)).symm
      · have hdg : scsDiag k x y :=
          ⟨h1, fun he => h2 (by rw [Nat.mod_add_mod]; exact he.symm),
            fun he => h3 (by rw [Nat.mod_add_mod]; exact he)⟩
        have hdg' : scsDiag k (i + x) (i + y) := la1p1_diag_shift.mpr hdg
        have hdgRes : scsDiag k ((i + x) % k) ((i + y) % k) := by
          obtain ⟨d1, d2, d3⟩ := hdg'
          refine ⟨?_, ?_, ?_⟩
          · simp only [Nat.mod_mod]
            exact d1
          · intro he
            rw [Nat.mod_mod, Nat.mod_add_mod] at he
            exact d2 he
          · intro he
            rw [Nat.mod_mod, Nat.mod_add_mod] at he
            exact d3 he
        exact (hd x y hdg).trans (hd ((i + x) % k) ((i + y) % k) hdgRes).symm

/-- Regime invariance at arbitrary indices (HOL `CHANGE_A_SCS_MOD` /
`CHANGE_B_SCS_MOD`). -/
private theorem la1p1_regime_gen {s : ScsV39} {i : ℕ} (f : ℕ → ℕ → ℝ)
    (c0 c1 cd : ℝ) (hk : 0 < s.k) (hper : Periodic2 f s.k)
    (hsym : ∀ u v, f u v = f v u) (hm0 : ∀ m, f m m = c0)
    (hm1 : ∀ m, f m (m + 1) = c1)
    (hd : ∀ u v, scsDiag s.k u v → f u v = cd) (u v : ℕ) :
    f u v = f (i + u) (i + v) := by
  refine (la1p1_regime_res (k := s.k) (i := i) (x := u) (y := v) hk hper hsym hm0 hm1 hd).trans ?_
  rw [la1periodic2_mod hper (i + u) (i + v)]

/-- `scsPropEquV39` keeps unadorned systems unadorned. -/
private theorem la1p1_unad_propEqu {s : ScsV39} (i : ℕ) (hu : unadornedV39 s) :
    unadornedV39 (scsPropEquV39 s i) := by
  obtain ⟨hlo, hhi, hstr, ham, hbm⟩ := hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext j
    show s.lo (i + j) = False
    rw [hlo]
  · funext j
    show s.hi (i + j) = False
    rw [hhi]
  · funext j
    show s.str (i + j) = False
    rw [hstr]
  · funext j j'
    show s.a (i + j) (i + j') = s.am (i + j) (i + j')
    rw [ham]
  · funext j j'
    show s.b (i + j) (i + j') = s.bm (i + j) (i + j')
    rw [hbm]

/-- The stab-`b` slot commutes with the `scs` shift (HOL `WKEIDFT_B_V2`
conclusion, in the component form consumed by `scs_inj`). -/
private theorem la1p1_bstab_shift {s : ScsV39} {b b' b1 : ℝ} {i p q p' q' : ℕ}
    (hk : 0 < s.k) (hmod : (i + p') % s.k = p % s.k) (hsum : p' + q = p + q')
    (h11 : Periodic2 s.b s.k) (hsymb : ∀ u v, s.b u v = s.b v u)
    (hbc : ∀ m, s.b m (m + 1) = b) (hdc : ∀ m, s.b m m = b1)
    (hbd : ∀ u v, scsDiag s.k u v → s.b u v = b') (u v : ℕ) :
    (scsStabDiagV39 s p' q').b u v = (scsStabDiagV39 s p q).b (i + u) (i + v) := by
  have hts1 : scsStabDiagV39 s p' q' = mkUnadornedV39 s.k s.d s.a
      (fun x y => if psort s.k (p', q') = psort s.k (x, y) then cstab else s.b x y) := rfl
  have hts2 : scsStabDiagV39 s p q = mkUnadornedV39 s.k s.d s.a
      (fun x y => if psort s.k (p, q) = psort s.k (x, y) then cstab else s.b x y) := rfl
  rw [hts1, hts2]
  show (if psort s.k (p', q') = psort s.k (u, v) then cstab else s.b u v)
      = (if psort s.k (p, q) = psort s.k (i + u, i + v) then cstab
        else s.b (i + u) (i + v))
  by_cases hcls : psort s.k (p', q') = psort s.k (u, v)
  · have hps : psort s.k (p, q) = psort s.k (i + u, i + v) :=
      (la1p1_psort_shift hk hmod hsum (u := u) (v := v)).mp hcls
    rw [if_pos hcls, if_pos hps]
  · have h2nd : ¬(psort s.k (p, q) = psort s.k (i + u, i + v)) := fun he =>
      hcls ((la1p1_psort_shift hk hmod hsum (u := u) (v := v)).mpr he)
    rw [if_neg hcls, if_neg h2nd]
    exact la1p1_regime_gen s.b b1 b b' hk h11 hsymb hdc hbc hbd u v

/-- HOL `WKEIDFT_EQU_V2` (WKEIDFT.hl:753): the two stabilizations are
`scsPropEquV39`-shifts of each other. -/
private theorem la1p1_equ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ)
    (his : isScsV39 s) (hac : ∀ m, s.a m (m + 1) = a) (hbc : ∀ m, s.b m (m + 1) = b)
    (hsum : p' + q = p + q') (hk3 : 3 < s.k)
    (had : ∀ u v, scsDiag s.k u v → s.a u v = a')
    (hbd : ∀ u v, scsDiag s.k u v → s.b u v = b')
    (hdc : ∀ m, s.b m m = b1) :
    ∃ i, scsStabDiagV39 s p' q' = scsPropEquV39 (scsStabDiagV39 s p q) i := by
  obtain ⟨h1, h2, h3, -, -, -, -, h8, -, -, h11, -, h13, -, h15, -, -, -, -, -, -⟩ := his
  have hk : 0 < s.k := by omega
  have hsym : ∀ u v, s.a u v = s.a v u ∧ s.b u v = s.b v u := fun u v =>
    ⟨(h13 u v).1, (h13 u v).2.2.2.1⟩
  refine ⟨(p + s.k - p' % s.k) % s.k, ?_⟩
  have hmod : ((p + s.k - p' % s.k) % s.k + p') % s.k = p % s.k := by
    have h := la1shift_rho (i := p') (m := p) hk
    rw [Nat.add_comm p' ((p + s.k - p' % s.k) % s.k)] at h
    exact h
  have hts1 : scsStabDiagV39 s p' q' = mkUnadornedV39 s.k s.d s.a
      (fun x y => if psort s.k (p', q') = psort s.k (x, y) then cstab else s.b x y) := rfl
  have hts2 : scsStabDiagV39 s p q = mkUnadornedV39 s.k s.d s.a
      (fun x y => if psort s.k (p, q) = psort s.k (x, y) then cstab else s.b x y) := rfl
  have hb1 : scsBasicV39 (scsStabDiagV39 s p' q') := by
    rw [hts1]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hb2 : scsBasicV39
      (scsPropEquV39 (scsStabDiagV39 s p q) ((p + s.k - p' % s.k) % s.k)) := by
    refine ⟨la1p1_unad_propEqu _ ?_, fun a b => ?_⟩
    · rw [hts2]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · show (scsStabDiagV39 s p q).J
        (((p + s.k - p' % s.k) % s.k) + a)
        (((p + s.k - p' % s.k) % s.k) + b) = False
      rw [hts2]
      rfl
  refine scs_inj _ _ hb1 hb2 rfl rfl ?_ ?_
  · funext u v
    exact la1p1_regime_gen s.a 0 a a' hk h8 (fun u v => (hsym u v).1) h15 hac had u v
  · funext u v
    exact la1p1_bstab_shift hk hmod hsum h11 (fun u v => (hsym u v).2) hbc hdc hbd u v

/-- `BBsV39` transports along the forward `scsPropEquV39` shift. -/
private theorem la1p1_BBs_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hv : BBsV39 s v) :
    BBsV39 (scsPropEquV39 s i) (fun m => v (i + m)) := by
  obtain ⟨hr, hper, hbnd, hfan⟩ := hv
  have hperi : Periodic (fun m => v (i + m)) s.k := by
    intro m
    show v (i + (m + s.k)) = v (i + m)
    rw [← Nat.add_assoc]
    exact hper (i + m)
  refine ⟨?_, hperi, ?_, ?_⟩
  · rw [la1p1_range_shift hk hper]
    exact hr
  · intro a b
    exact hbnd (i + a) (i + b)
  · rcases hfan with h3 | hcf
    · exact Or.inl h3
    · refine Or.inr ?_
      have heper : Periodic (fun m => ({v m, v (m + 1)} : Set V3)) s.k := by
        intro m
        show ({v (m + s.k), v (m + s.k + 1)} : Set V3) = ({v m, v (m + 1)} : Set V3)
        rw [hper m, show m + s.k + 1 = m + 1 + s.k from by omega, hper (m + 1)]
      have hpper : Periodic (fun m => (v m, v (m + 1))) s.k := by
        intro m
        show (v (m + s.k), v (m + s.k + 1)) = (v m, v (m + 1))
        rw [hper m, show m + s.k + 1 = m + 1 + s.k from by omega, hper (m + 1)]
      have r2 : Set.range (fun m => ({v (i + m), v (i + (m + 1))} : Set V3))
          = Set.range (fun m => ({v m, v (m + 1)} : Set V3)) :=
        la1p1_range_shift hk heper
      have r3 : Set.range (fun m => (v (i + m), v (i + (m + 1))))
          = Set.range (fun m => (v m, v (m + 1))) := la1p1_range_shift hk hpper
      beta_reduce
      rw [la1p1_range_shift hk hper, r2, r3]
      exact hcf

/-- `BBsV39` transports back along the `scsPropEquV39` shift. -/
private theorem la1p1_BBs_back {s : ScsV39} {i : ℕ} {w : ℕ → V3}
    (hk : 0 < s.k) (hper2a : Periodic2 s.a s.k) (hper2b : Periodic2 s.b s.k)
    (hw : BBsV39 (scsPropEquV39 s i) w) :
    BBsV39 s (fun m => w ((m + s.k - i % s.k) % s.k)) := by
  obtain ⟨hr, hper, hbnd, hfan⟩ := hw
  have hper : Periodic w s.k := hper
  have hbnd : ∀ a b, s.a (i + a) (i + b) ≤ dist (w a) (w b) ∧
      dist (w a) (w b) ≤ s.b (i + a) (i + b) := hbnd
  have hdm : i % s.k ≤ s.k := le_of_lt (Nat.mod_lt i hk)
  have hbnd' : ∀ r r', s.a r r' ≤
        dist (w ((r + s.k - i % s.k) % s.k)) (w ((r' + s.k - i % s.k) % s.k)) ∧
      dist (w ((r + s.k - i % s.k) % s.k)) (w ((r' + s.k - i % s.k) % s.k)) ≤
        s.b r r' := by
    intro r r'
    have hρ1 : (i + (r + s.k - i % s.k) % s.k) % s.k = r % s.k := la1shift_rho hk r
    have hρ2 : (i + (r' + s.k - i % s.k) % s.k) % s.k = r' % s.k := la1shift_rho hk r'
    have ea : s.a r r' = (scsPropEquV39 s i).a ((r + s.k - i % s.k) % s.k)
        ((r' + s.k - i % s.k) % s.k) := by
      have e1 : s.a r r' = s.a (r % s.k) (r' % s.k) := la1periodic2_mod hper2a r r'
      have e2 : s.a (r % s.k) (r' % s.k)
          = s.a ((i + (r + s.k - i % s.k) % s.k) % s.k)
            ((i + (r' + s.k - i % s.k) % s.k) % s.k) := by rw [hρ1, hρ2]
      have e3 : s.a ((i + (r + s.k - i % s.k) % s.k) % s.k)
          ((i + (r' + s.k - i % s.k) % s.k) % s.k)
          = (scsPropEquV39 s i).a ((r + s.k - i % s.k) % s.k)
            ((r' + s.k - i % s.k) % s.k) := by
        show s.a ((i + (r + s.k - i % s.k) % s.k) % s.k)
          ((i + (r' + s.k - i % s.k) % s.k) % s.k)
          = s.a (i + (r + s.k - i % s.k) % s.k) (i + (r' + s.k - i % s.k) % s.k)
        rw [la1periodic2_mod hper2a (i + (r + s.k - i % s.k) % s.k)
          (i + (r' + s.k - i % s.k) % s.k)]
      exact (e1.trans e2).trans e3
    have eb : s.b r r' = (scsPropEquV39 s i).b ((r + s.k - i % s.k) % s.k)
        ((r' + s.k - i % s.k) % s.k) := by
      have e1 : s.b r r' = s.b (r % s.k) (r' % s.k) := la1periodic2_mod hper2b r r'
      have e2 : s.b (r % s.k) (r' % s.k)
          = s.b ((i + (r + s.k - i % s.k) % s.k) % s.k)
            ((i + (r' + s.k - i % s.k) % s.k) % s.k) := by rw [hρ1, hρ2]
      have e3 : s.b ((i + (r + s.k - i % s.k) % s.k) % s.k)
          ((i + (r' + s.k - i % s.k) % s.k) % s.k)
          = (scsPropEquV39 s i).b ((r + s.k - i % s.k) % s.k)
            ((r' + s.k - i % s.k) % s.k) := by
        show s.b ((i + (r + s.k - i % s.k) % s.k) % s.k)
          ((i + (r' + s.k - i % s.k) % s.k) % s.k)
          = s.b (i + (r + s.k - i % s.k) % s.k) (i + (r' + s.k - i % s.k) % s.k)
        rw [la1periodic2_mod hper2b (i + (r + s.k - i % s.k) % s.k)
          (i + (r' + s.k - i % s.k) % s.k)]
      exact (e1.trans e2).trans e3
    have h2 := hbnd ((r + s.k - i % s.k) % s.k) ((r' + s.k - i % s.k) % s.k)
    refine ⟨?_, ?_⟩
    · rw [ea]
      exact h2.1
    · rw [eb]
      exact h2.2
  have hper' : Periodic (fun m => w ((m + s.k - i % s.k) % s.k)) s.k := by
    intro m
    have h2 : (m + s.k) + s.k - i % s.k = (m + s.k - i % s.k) + s.k := by omega
    show w (((m + s.k) + s.k - i % s.k) % s.k) = w ((m + s.k - i % s.k) % s.k)
    rw [h2, Nat.add_mod_right]
  have hrange : Set.range (fun m => w ((m + s.k - i % s.k) % s.k)) = Set.range w := by
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨(m + s.k - i % s.k) % s.k, rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨(n + i) % s.k, ?_⟩
      show w (((n + i) % s.k + s.k - i % s.k) % s.k) = w n
      have hidxm : ((n + i) % s.k + s.k - i % s.k) % s.k = n % s.k := by
        have hc : i % s.k ≤ s.k := le_of_lt (Nat.mod_lt i hk)
        have h1 : (n + i) % s.k + s.k - i % s.k
            = (n + i) % s.k + (s.k - i % s.k) := by omega
        have h2 : ((n + i) % s.k + (s.k - i % s.k)) % s.k
            = ((n + i) + (s.k - i % s.k)) % s.k :=
          Nat.ModEq.add_right _ (Nat.mod_mod (n + i) s.k)
        have h3 : (n + i) + (s.k - i % s.k) = n + (i / s.k + 1) * s.k := by
          have hdm : i / s.k * s.k + i % s.k = i := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod i s.k
          have hm : (i / s.k + 1) * s.k = i / s.k * s.k + s.k := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [h1, h2, h3, la1periodic_mul (f := fun x : ℕ => x % s.k)
          (fun x => Nat.add_mod_right x s.k) (i / s.k + 1) n]
      rw [hidxm, la1periodic_mod hper n]
  have hsucc : ∀ m, w ((m + s.k - i % s.k) % s.k + 1)
      = w (((m + 1) + s.k - i % s.k) % s.k) := by
    intro m
    have hc : i % s.k ≤ s.k := le_of_lt (Nat.mod_lt i hk)
    rw [la1periodic_mod hper ((m + s.k - i % s.k) % s.k + 1)]
    have r1 : ((m + s.k - i % s.k) % s.k + 1) % s.k
        = ((m + s.k - i % s.k) + 1) % s.k :=
      Nat.mod_add_mod (m + s.k - i % s.k) s.k 1
    rw [r1]
    have r2 : ((m + s.k - i % s.k) + 1) % s.k
        = (m + 1 + (s.k - i % s.k)) % s.k := by
      congr 1
      omega
    rw [r2]
    have r3 : (m + 1 + (s.k - i % s.k)) % s.k
        = ((m + 1) + s.k - i % s.k) % s.k := by
      congr 1
      omega
    rw [r3]
  have hrng2 : (Set.range (fun m => ({w ((m + s.k - i % s.k) % s.k),
        w (((m + 1) + s.k - i % s.k) % s.k)} : Set V3)) : Set (Set V3))
      = Set.range (fun m => ({w m, w (m + 1)} : Set V3)) := by
    ext t
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(m + s.k - i % s.k) % s.k, ?_⟩
      beta_reduce
      rw [hsucc m]
    · rintro ⟨n, rfl⟩
      refine ⟨(n + i) % s.k, ?_⟩
      show ({w (((n + i) % s.k + s.k - i % s.k) % s.k),
          w (((n + i) % s.k + 1 + s.k - i % s.k) % s.k)} : Set V3)
        = ({w n, w (n + 1)} : Set V3)
      have hidxm : ((n + i) % s.k + s.k - i % s.k) % s.k = n % s.k :=
        la1p1_back_idx0 hk n
      have hA : w (((n + i) % s.k + s.k - i % s.k) % s.k) = w n := by
        rw [hidxm, la1periodic_mod hper n]
      have hB : w (((n + i) % s.k + 1 + s.k - i % s.k) % s.k) = w (n + 1) := by
        rw [la1p1_back_idx1 hk, ← la1periodic_mod hper (n + 1)]
      rw [hA, hB]
  have hrng3 : Set.range (fun m => (w ((m + s.k - i % s.k) % s.k),
        w (((m + 1) + s.k - i % s.k) % s.k)))
      = Set.range (fun m => (w m, w (m + 1))) := by
    ext t
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(m + s.k - i % s.k) % s.k, ?_⟩
      beta_reduce
      rw [hsucc m]
    · rintro ⟨n, rfl⟩
      have hidxm : ((n + i) % s.k + s.k - i % s.k) % s.k = n % s.k :=
        la1p1_back_idx0 hk n
      have hA : w (((n + i) % s.k + s.k - i % s.k) % s.k) = w n := by
        rw [hidxm, la1periodic_mod hper n]
      have hB : w (((n + i) % s.k + 1 + s.k - i % s.k) % s.k) = w (n + 1) := by
        rw [la1p1_back_idx1 hk, ← la1periodic_mod hper (n + 1)]
      refine ⟨(n + i) % s.k, ?_⟩
      show (w (((n + i) % s.k + s.k - i % s.k) % s.k),
          w (((n + i) % s.k + 1 + s.k - i % s.k) % s.k)) = (w n, w (n + 1))
      rw [hA, hB]
  refine ⟨?_, hper', ?_, ?_⟩
  · rw [hrange]
    exact hr
  · intro r r'
    exact hbnd' r r'
  · rcases hfan with h3 | hcf
    · exact Or.inl h3
    · refine Or.inr ?_
      beta_reduce at *
      rw [hrange, hrng2, hrng3]
      exact hcf

/-- `taustarV39` transports along the forward `scsPropEquV39` shift (for
`J`-empty systems, i.e. the stabilizations; only the `tauFun` branch occurs
since `3 < s.k`). -/
private theorem la1p1_taustar_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hk3 : 3 < s.k) (hper : Periodic v s.k)
    (hJ : s.J = fun _ _ => False) :
    taustarV39 (scsPropEquV39 s i) (fun m => v (i + m)) = taustarV39 s v := by
  have heper : Periodic (fun m => ({v m, v (m + 1)} : Set V3)) s.k := by
    intro m
    show ({v (m + s.k), v (m + s.k + 1)} : Set V3) = ({v m, v (m + 1)} : Set V3)
    rw [hper m, show m + s.k + 1 = m + 1 + s.k from by omega, hper (m + 1)]
  have hpper : Periodic (fun m => (v m, v (m + 1))) s.k := by
    intro m
    show (v (m + s.k), v (m + s.k + 1)) = (v m, v (m + 1))
    rw [hper m, show m + s.k + 1 = m + 1 + s.k from by omega, hper (m + 1)]
  have hJt : (scsPropEquV39 s i).J = fun _ _ => False := by
    funext a b
    show s.J (i + a) (i + b) = False
    rw [hJ]
  have hk' : (scsPropEquV39 s i).k = s.k := rfl
  simp only [taustarV39, hk']
  rw [if_neg (by omega : ¬s.k ≤ 3), if_neg (by omega : ¬s.k ≤ 3)]
  have e1 : dsvV39 (scsPropEquV39 s i) (fun m => v (i + m)) = s.d :=
    dsv_J_empty _ _ hJt
  have e2 : dsvV39 s v = s.d := dsv_J_empty s v hJ
  rw [e1, e2]
  have hrange1 : tauFun (Set.range (fun m => v (i + m)))
      (Set.range (fun m => ({v (i + m), v (i + (m + 1))} : Set V3)))
      (Set.range (fun m => (v (i + m), v (i + (m + 1)))))
      = tauFun (Set.range v) (Set.range (fun m => ({v m, v (m + 1)} : Set V3)))
        (Set.range (fun m => (v m, v (m + 1)))) := by
    rw [la1p1_range_shift hk hper,
      show Set.range (fun m => ({v (i + m), v (i + (m + 1))} : Set V3))
          = Set.range (fun m => ({v m, v (m + 1)} : Set V3)) from
        la1p1_range_shift hk heper,
      show Set.range (fun m => (v (i + m), v (i + (m + 1))))
          = Set.range (fun m => (v m, v (m + 1))) from
        la1p1_range_shift hk hpper]
  rw [hrange1]

/-- `BBprime2V39` transports along the forward `scsPropEquV39` shift (the
unadorned/stab special case of LA12's `TRANS_BBPRIME2_SUBSET`). -/
private theorem la1p1_BBprime2_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hk3 : 3 < s.k) (hper2a : Periodic2 s.a s.k)
    (hper2b : Periodic2 s.b s.k) (hJ : s.J = fun _ _ => False)
    (hv : v ∈ BBprime2V39 s) :
    (fun m => v (i + m)) ∈ BBprime2V39 (scsPropEquV39 s i) := by
  obtain ⟨⟨hBB, hmin, hneg⟩, hidx⟩ := hv
  have hper : Periodic v s.k := hBB.2.1
  have hBBf : BBsV39 (scsPropEquV39 s i) (fun m => v (i + m)) := la1p1_BBs_fwd hk hBB
  have htau : ∀ u : ℕ → V3, Periodic u s.k →
      taustarV39 (scsPropEquV39 s i) (fun m => u (i + m)) = taustarV39 s u :=
    fun u hu => la1p1_taustar_fwd hk hk3 hu hJ
  have hback : ∀ z : ℕ → V3, BBsV39 (scsPropEquV39 s i) z →
      BBsV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) :=
    fun z hz => la1p1_BBs_back hk hper2a hper2b hz
  have hzback : ∀ z : ℕ → V3, BBsV39 (scsPropEquV39 s i) z →
      taustarV39 (scsPropEquV39 s i) z =
        taustarV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) := by
    intro z hz
    have hperz : Periodic z s.k := hz.2.1
    have hperz0 : Periodic (fun m => z ((m + s.k - i % s.k) % s.k)) s.k :=
      (hback z hz).2.1
    rw [← htau _ hperz0]
    congr 1
    funext m
    show z m = z (((i + m) + s.k - i % s.k) % s.k)
    rw [la1p1_back_self (i := i) hk m]
    rw [← la1periodic_mod hperz m]
  have hminf : ∀ z : ℕ → V3, BBsV39 (scsPropEquV39 s i) z →
      taustarV39 (scsPropEquV39 s i) (fun m => v (i + m)) ≤
        taustarV39 (scsPropEquV39 s i) z := by
    intro z hz
    rw [htau v hper, hzback z hz]
    exact hmin _ (hback z hz)
  have hnegf : taustarV39 (scsPropEquV39 s i) (fun m => v (i + m)) < 0 := by
    rw [htau v hper]
    exact hneg
  have hvBf : (fun m => v (i + m)) ∈ BBprimeV39 (scsPropEquV39 s i) :=
    ⟨hBBf, hminf, hnegf⟩
  have hidxT : ∀ u : ℕ → V3, Periodic u s.k →
      BBindexV39 (scsPropEquV39 s i) (fun m => u (i + m)) = BBindexV39 s u := by
    intro u hu
    show {j : ℕ | j < s.k ∧ (scsPropEquV39 s i).a j (j + 1)
          = dist ((fun m => u (i + m)) j) ((fun m => u (i + m)) (j + 1))}.ncard
        = {m : ℕ | m < s.k ∧ s.a m (m + 1) = dist (u m) (u (m + 1))}.ncard
    refine la1shift_ncard (i := i) hk ?_
    intro j hj
    have e1 : (scsPropEquV39 s i).a j (j + 1)
        = s.a ((i + j) % s.k) (((i + j) % s.k) + 1) := by
      show s.a (i + j) (i + (j + 1)) = _
      rw [← Nat.add_assoc, la1p1_per2_step hper2a (i + j)]
    have e2 : dist ((fun m => u (i + m)) j) ((fun m => u (i + m)) (j + 1))
        = dist (u ((i + j) % s.k)) (u (((i + j) % s.k) + 1)) := by
      show dist (u (i + j)) (u (i + (j + 1))) = _
      rw [← Nat.add_assoc, la1periodic_mod hu (i + j), la1periodic_mod hu (i + j + 1),
        show (i + j + 1) % s.k = ((i + j) % s.k + 1) % s.k from
          (Nat.mod_add_mod (i + j) s.k 1).symm,
        ← la1periodic_mod hu (((i + j) % s.k) + 1)]
    constructor
    · intro he
      rw [e1, e2] at he
      exact he
    · intro he
      rw [← e1, ← e2] at he
      exact he
  refine ⟨hvBf, ?_⟩
  obtain ⟨z, hz, hzval⟩ := la1bbindexMin_attained (scsPropEquV39 s i) _ hvBf
  have hzper : Periodic z s.k := hz.1.2.1
  have hzB : BBsV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) := hback z hz.1
  have hz0eq : (fun m => (fun m => z ((m + s.k - i % s.k) % s.k)) (i + m)) = z := by
    funext m
    show z (((i + m) + s.k - i % s.k) % s.k) = z m
    rw [la1p1_back_self (i := i) hk m, ← la1periodic_mod hzper m]
  have hzid : BBindexV39 s (fun m => z ((m + s.k - i % s.k) % s.k))
      = BBindexV39 (scsPropEquV39 s i) z := by
    have hzper0 : Periodic (fun m => z ((m + s.k - i % s.k) % s.k)) s.k := hzB.2.1
    rw [← hidxT _ hzper0, hz0eq]
  have hzmin : ∀ u : ℕ → V3, BBsV39 s u →
      taustarV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) ≤ taustarV39 s u := by
    intro u hu
    have hu1 : BBsV39 (scsPropEquV39 s i) (fun m => u (i + m)) := la1p1_BBs_fwd hk hu
    rw [← hzback z hz.1, ← htau u hu.2.1]
    exact hz.2.1 _ hu1
  have hzBp : (fun m => z ((m + s.k - i % s.k) % s.k)) ∈ BBprimeV39 s :=
    ⟨hzB, hzmin, by rw [← hzback z hz.1]; exact hz.2.2⟩
  have hle1 := la1bbindexMin_le (scsPropEquV39 s i) hvBf
  have hzle : BBindexMinV39 s ≤ BBindexMinV39 (scsPropEquV39 s i) := by
    have h1 : BBindexMinV39 s ≤ BBindexV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) :=
      la1bbindexMin_le s hzBp
    rwa [hzid, hzval] at h1
  refine le_antisymm ?_ hle1
  rw [hidxT v hper, hidx]
  exact hzle

/-- Stabilization of a diagonal pair is scs and basic (content of the public
`YRTAFYH_concl` registered later in this file; replicated privately because
Lean cannot back-reference it from `WKEIDFT_concl`'s position). -/
private theorem la1p1_isScs_stab {s : ScsV39} {i j : ℕ} (his : isScsV39 s)
    (hbasic : scsBasicV39 s) (hk3 : 3 < s.k) (hdg : scsDiag s.k i j)
    (hac : s.a i j ≤ cstab) :
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j) := by
  obtain ⟨h1, h2, h3, -, -, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -, -,
    h21⟩ := his
  set b' : ℕ → ℕ → ℝ :=
    fun x y => if psort s.k (i, j) = psort s.k (x, y) then cstab else s.b x y with hb'def
  have hts : scsStabDiagV39 s i j = mkUnadornedV39 s.k s.d s.a b' := by
    simp only [scsStabDiagV39, hb'def]
  have hb'periodic : Periodic2 b' s.k := by
    intro x y
    constructor
    · show b' (x + s.k) y = b' x y
      simp only [hb'def, la1psort_add_left, (h11 x y).1]
    · have hps : psort s.k (x, y + s.k) = psort s.k (x, y) := by
        rw [la1psort_symm, la1psort_add_left, la1psort_symm]
      show b' x (y + s.k) = b' x y
      simp only [hb'def, hps, (h11 x y).2]
  have hb'symm : ∀ x y, b' x y = b' y x := by
    intro x y
    by_cases hpxy : psort s.k (i, j) = psort s.k (x, y)
    · have hpyx : psort s.k (i, j) = psort s.k (y, x) := by rw [hpxy, la1psort_symm]
      simp only [hb'def, if_pos hpxy, if_pos hpyx]
    · have hyx : psort s.k (i, j) ≠ psort s.k (y, x) := by
        intro h
        exact hpxy (by rw [h, la1psort_symm])
      simp only [hb'def, if_neg hpxy, if_neg hyx]
      exact (h13 x y).2.2.2.1
  have hb'ge : ∀ x y, s.a x y ≤ b' x y := by
    intro x y
    by_cases hpxy : psort s.k (i, j) = psort s.k (x, y)
    · have hxy : s.a x y = s.a i j := by
        obtain hc | hc := la1psort_cases hpxy
        · rw [la1periodic2_mod h8 x y, hc.1.symm, hc.2.symm, ← la1periodic2_mod h8 i j]
        · rw [la1periodic2_mod h8 x y, hc.2.symm, hc.1.symm, ← la1periodic2_mod h8 j i,
            (h13 i j).1]
      have hbxy : b' x y = cstab := by simp only [hb'def, if_pos hpxy]
      rw [hbxy, hxy]
      exact hac
    · have hbxy : b' x y = s.b x y := by simp only [hb'def, if_neg hpxy]
      rw [hbxy]
      exact (h14 x y).1.trans ((h14 x y).2.1.trans (h14 x y).2.2)
  have hb'adj : ∀ x, psort s.k (i, j) ≠ psort s.k (x, x + 1) :=
    fun x heq => la1psort_diag s.k hdg heq
  have hb'nb : ∀ x, b' x (x + 1) = s.b x (x + 1) := fun x => if_neg (hb'adj x)
  rw [hts]
  refine ⟨⟨h1, h2, h3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, h8, h8,
    hb'periodic, hb'periodic, fun _ _ => ⟨rfl, rfl⟩,
    fun x y => ⟨(h13 x y).1, (h13 x y).1, hb'symm x y, hb'symm x y, rfl⟩,
    fun x y => ⟨le_refl _, hb'ge x y, le_refl _⟩,
    h15, h16, fun x h3' => absurd h3'.symm hk3.ne,
    fun x _ => by show b' x (x + 1) ≤ cstab; rw [hb'nb x]; exact h18 x hk3,
    fun x y hj => hj.elim, fun x y hj => hj.elim, ?_⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩
  show {x : ℕ | x < s.k ∧ (2 * h0 < b' x (x + 1) ∨ 2 < s.a x (x + 1))}.ncard + s.k ≤ 6
  have seteq : {x : ℕ | x < s.k ∧ (2 * h0 < b' x (x + 1) ∨ 2 < s.a x (x + 1))} =
      {x : ℕ | x < s.k ∧ (2 * h0 < s.b x (x + 1) ∨ 2 < s.a x (x + 1))} := by
    ext x
    simp only [Set.mem_setOf_eq, hb'nb x]
  rw [seteq]
  exact h21

/-- HOL `WKEIDFT_concl` (WKEIDFT.hl:793, PROVED at :813). FIDELITY fix
(SF-85): the frozen appendix.hl:1368 summary form dropped the four guards
`scs_diag k p q`, `scs_diag k p' q'`, `3 < k` and `(!i. scs_b_v39 s i i =
b1)` of the corpus original (there `b1` is an implicit universal, bound
here as an explicit `(b1 : ℝ)`); the unguarded appendix form is false
(k = 3 counterexample, wkeidft-w3 lane probe). Proof pending. -/
theorem WKEIDFT_concl : ∀ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ),
    isScsV39 s → scsBasicV39 s →
    (∀ i, s.a i (i + 1) = a) → (∀ i, s.b i (i + 1) = b) → p' + q = p + q' →
    scsDiag s.k p q → scsDiag s.k p' q' → 3 < s.k →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab) →
    (∀ i j, scsDiag s.k i j → s.a i j = a') →
    (∀ i j, scsDiag s.k i j → s.b i j = b') →
    (∀ i, s.b i i = b1) →
    scsArrowV39 {scsStabDiagV39 s p q} {scsStabDiagV39 s p' q'} := by
  intro s a b a' b' b1 p q p' q' his hbasic hac hbc hsum hdg hdg' hk3 hle had hbd hdiag
  have hk : 0 < s.k := by omega
  have hstab' := la1p1_isScs_stab his hbasic hk3 hdg' (hle p' q' hdg')
  have hstab := la1p1_isScs_stab his hbasic hk3 hdg (hle p q hdg)
  have h8 : Periodic2 s.a s.k := by
    obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id his
    exact h8
  have h11 : Periodic2 s.b s.k := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -, -, -, -, -, -, -, -, -⟩ := id his
    exact h11
  have h11s : Periodic2 (scsStabDiagV39 s p q).b (scsStabDiagV39 s p q).k := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11s, -, -, -, -, -, -, -, -, -, -⟩ := hstab.1
    exact h11s
  have hstJ : (scsStabDiagV39 s p q).J = fun _ _ => False := by
    funext a b
    rfl
  have hun1 : unadornedV39 (scsStabDiagV39 s p q) := by
    have hts : scsStabDiagV39 s p q = mkUnadornedV39 s.k s.d s.a
      (fun x y => if psort s.k (p, q) = psort s.k (x, y) then cstab else s.b x y) := rfl
    rw [hts]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    rw [ht]
    exact hstab'.1
  · by_cases hMM : MMsV39 (scsStabDiagV39 s p q) = ∅
    · refine Or.inl fun t ht => ?_
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact hMM
    · refine Or.inr ?_
      obtain ⟨v, hv⟩ :=
        (Set.nonempty_iff_ne_empty (s := MMsV39 (scsStabDiagV39 s p q))).mpr hMM
      obtain ⟨i₀, hi₀⟩ :=
        la1p1_equ s a b a' b' b1 p q p' q' his hac hbc hsum hk3 had hbd hdiag
      have hvMM : v ∈ BBprime2V39 (scsStabDiagV39 s p q) := by
        rw [← unadorned_MMs_concl _ hun1]
        exact hv
      have hun2 : unadornedV39 (scsPropEquV39 (scsStabDiagV39 s p q) i₀) :=
        la1p1_unad_propEqu i₀ hun1
      have hv' : (fun m => v (i₀ + m)) ∈
          BBprime2V39 (scsPropEquV39 (scsStabDiagV39 s p q) i₀) :=
        la1p1_BBprime2_fwd (s := scsStabDiagV39 s p q) (i := i₀) (v := v) hk hk3 h8 h11s
          hstJ hvMM
      rw [← unadorned_MMs_concl _ hun2] at hv'
      refine ⟨scsPropEquV39 (scsStabDiagV39 s p q) i₀, ?_, ?_⟩
      · rw [← hi₀]
        exact Set.mem_singleton _
      · exact (Set.nonempty_iff_ne_empty
          (s := MMsV39 (scsPropEquV39 (scsStabDiagV39 s p q) i₀))).mp
          (Set.nonempty_def.mpr ⟨_, hv'⟩)

/-- HOL `PEDSLGV1_concl` (appendix.hl:1379). Discharged 2026-10-08
(LocalAuto1 lane): the `cstab` diagonal override only shrinks the `b`-bound
on the class of `(i, j)` (far constant `6` there), so every `BBs`-realization
of the stab is one of `scs_6I1`, the `J`-empty `dsv`s agree (`taustar`
pointwise equal), and the diagonal class transports the required
`dist (v i) (v j) ≤ cstab`. -/
theorem PEDSLGV1_concl : ∀ (v : ℕ → V3) (i j : ℕ), v ∈ MMsV39 scs6I1 →
    scsDiag 6 i j → dist (v i) (v j) ≤ cstab →
    v ∈ MMsV39 (scsStabDiagV39 scs6I1 i j) := by
  intro v i j hv hdg hcl
  have hunad : unadornedV39 scs6I1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [unadorned_MMs_concl scs6I1 hunad] at hv
  simp only [BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
  obtain ⟨⟨hBBs, hmin, hneg⟩, hidx⟩ := hv
  obtain ⟨hBBr, hBBp, hBBb, hBBf⟩ := hBBs
  have hper : Periodic v 6 := hBBp
  set b' : ℕ → ℕ → ℝ := fun x y =>
    if psort 6 (i, j) = psort 6 (x, y) then cstab else csAdj 6 (2 * h0) 6 x y with hb'def
  have hS : scsStabDiagV39 scs6I1 i j =
      mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b' := by
    simp only [scsStabDiagV39, scs6I1, mkUnadornedV39, hb'def]
    try rfl
  have hunadS : unadornedV39 (scsStabDiagV39 scs6I1 i j) := by rw [hS]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [unadorned_MMs_concl _ hunadS, hS]
  -- class transport of the required diagonal bound
  have hclsdist : ∀ x y, psort 6 (i, j) = psort 6 (x, y) →
      dist (v x) (v y) ≤ cstab := by
    intro x y hcls
    obtain hc | hc := la1psort_cases hcls
    · rw [la1periodic_mod hper x, la1periodic_mod hper y, ← hc.1, ← hc.2,
        ← la1periodic_mod hper i, ← la1periodic_mod hper j]
      exact hcl
    · rw [la1periodic_mod hper x, la1periodic_mod hper y, ← hc.2, ← hc.1,
        ← la1periodic_mod hper j, ← la1periodic_mod hper i, dist_comm]
      exact hcl
  have hdistle : ∀ x y, dist (v x) (v y) ≤ b' x y := by
    intro x y
    by_cases hcls : psort 6 (i, j) = psort 6 (x, y)
    · simp only [hb'def, if_pos hcls]
      exact hclsdist x y hcls
    · simp only [hb'def, if_neg hcls]
      exact (hBBb x y).2
  have hup : ∀ x y, b' x y ≤ csAdj 6 (2 * h0) 6 x y := by
    intro x y
    by_cases hcls : psort 6 (i, j) = psort 6 (x, y)
    · simp only [hb'def, if_pos hcls]
      obtain hc | hc := la1psort_cases hcls
      · rw [la1csAdj_diag6 (Or.inl ⟨hc.1.symm, hc.2.symm⟩) hdg]
        norm_num [cstab]
      · rw [la1csAdj_diag6 (Or.inr ⟨hc.2.symm, hc.1.symm⟩) hdg]
        norm_num [cstab]
    · simp only [hb'def, if_neg hcls]
      exact le_refl _
  -- taustar pointwise equality (J-free dsv on both sides)
  have htau : ∀ w : ℕ → V3,
      taustarV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') w
        = taustarV39 scs6I1 w := by
    intro w
    simp only [taustarV39]
    rw [dsv_J_empty _ _ rfl, dsv_J_empty _ _ rfl]
    rfl
  have hBBsS : BBsV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') v :=
    ⟨hBBr, hper, fun x y => ⟨(hBBb x y).1, hdistle x y⟩, hBBf⟩
  have hBBw : ∀ w, BBsV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') w →
      BBsV39 scs6I1 w := by
    intro w hw
    refine ⟨hw.1, hw.2.1, fun x y => ⟨(hw.2.2.1 x y).1, le_trans (hw.2.2.1 x y).2 (hup x y)⟩,
      hw.2.2.2⟩
  have hvBS : v ∈ BBprimeV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') :=
    ⟨hBBsS, by
      intro w hw
      rw [htau v, htau w]
      exact hmin w (hBBw w hw),
      by rw [htau v]; exact hneg⟩
  have hle1 := la1bbindexMin_le _ hvBS
  obtain ⟨z, hz, hzval⟩ := la1bbindexMin_attained _ v hvBS
  have hzS : BBsV39 scs6I1 z := hBBw z hz.1
  have htaueq : taustarV39 scs6I1 z = taustarV39 scs6I1 v := by
    have h1 : taustarV39 scs6I1 v ≤ taustarV39 scs6I1 z := hmin z hzS
    have h2 : taustarV39 scs6I1 z ≤ taustarV39 scs6I1 v := by
      rw [← htau z, ← htau v]
      exact hz.2.1 v hBBsS
    exact le_antisymm h2 h1
  have hzprime : z ∈ BBprimeV39 scs6I1 := by
    refine ⟨hzS, ?_, ?_⟩
    · intro w hw
      rw [htaueq]
      exact hmin w hw
    · rw [htaueq]
      exact hneg
  have hidxT : BBindexV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') v
      = BBindexMinV39 (mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) b') := by
    refine le_antisymm ?_ hle1
    have h1 : BBindexMinV39 scs6I1 ≤ BBindexV39 scs6I1 z :=
      la1bbindexMin_le scs6I1 hzprime
    rw [← hzval]
    show BBindexV39 scs6I1 v ≤ BBindexV39 scs6I1 z
    rw [hidx]
    exact h1
  exact ⟨hvBS, hidxT⟩

/-- HOL `PEDSLGV2_concl` (appendix.hl:1385). Discharged 2026-10-08
(LocalAuto1 lane): `scs_6M1` differs from `scs_6I1` only by raising the
non-adjacent lower bounds `2*h0` to `cstab` — exactly the `scsDiag` slots of
the hypothesis — while `d`, `b` and the adjacent slots are unchanged; `dsv` is
`J`-free on both sides, so `taustar` agrees pointwise and the whole `MMs`
membership transports. -/
theorem PEDSLGV2_concl : ∀ v : ℕ → V3, v ∈ MMsV39 scs6I1 →
    (∀ i j, scsDiag 6 i j → cstab ≤ dist (v i) (v j)) → v ∈ MMsV39 scs6M1 := by
  intro v hv hd
  have hunad : unadornedV39 scs6I1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [unadorned_MMs_concl scs6I1 hunad] at hv
  simp only [BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
  obtain ⟨⟨hBBs, hmin, hneg⟩, hidx⟩ := hv
  obtain ⟨hBBr, hBBp, hBBb, hBBf⟩ := hBBs
  have hlowerM : ∀ x y, csAdj 6 2 cstab x y ≤ dist (v x) (v y) := by
    intro x y
    by_cases hd0 : x % 6 = y % 6
    · have hb := (hBBb x y).1
      simp only [scs6I1, mkUnadornedV39, csAdj, if_pos hd0] at hb ⊢
      exact hb
    · by_cases ha : y % 6 = (x + 1) % 6 ∨ (y + 1) % 6 = x % 6
      · have hb := (hBBb x y).1
        simp only [scs6I1, mkUnadornedV39, csAdj, if_neg hd0, if_pos ha] at hb ⊢
        exact hb
      · have hdiag : scsDiag 6 x y :=
          ⟨hd0, fun hc => ha (Or.inl hc.symm), fun hc => ha (Or.inr hc.symm)⟩
        simp only [csAdj, if_neg hd0, if_neg ha]
        exact hd x y hdiag
  have htau : ∀ w : ℕ → V3, taustarV39 scs6M1 w = taustarV39 scs6I1 w := by
    intro w
    simp only [taustarV39]
    rw [dsv_J_empty _ _ rfl, dsv_J_empty _ _ rfl]
    rfl
  have hBBw : ∀ w, BBsV39 scs6M1 w → BBsV39 scs6I1 w := by
    intro w hw
    refine ⟨hw.1, hw.2.1, ?_, hw.2.2.2⟩
    intro x y
    have h1 := (hw.2.2.1 x y).1
    have h2 := (hw.2.2.1 x y).2
    simp only [scs6M1, scs6I1, mkUnadornedV39, csAdj] at h1 h2 ⊢
    by_cases hd0 : x % 6 = y % 6
    · simp only [if_pos hd0] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · by_cases ha : y % 6 = (x + 1) % 6 ∨ (y + 1) % 6 = x % 6
      · simp only [if_neg hd0, if_pos ha] at h1 h2 ⊢
        exact ⟨h1, h2⟩
      · simp only [if_neg hd0, if_neg ha] at h1 h2 ⊢
        exact ⟨le_trans (by norm_num [h0, cstab]) h1, h2⟩
  have hBIeq : ∀ w : ℕ → V3, BBindexV39 scs6M1 w = BBindexV39 scs6I1 w := by
    intro w
    have hval : ∀ i : ℕ, csAdj 6 2 cstab i (i + 1) = csAdj 6 2 (2 * h0) i (i + 1) := by
      intro i
      have hnd : ¬ (i % 6 = (i + 1) % 6) := by omega
      show (if i % 6 = (i + 1) % 6 then (0:ℝ)
            else if (i + 1) % 6 = (i + 1) % 6 ∨ (i + 2) % 6 = i % 6 then 2 else cstab) =
          (if i % 6 = (i + 1) % 6 then (0:ℝ)
            else if (i + 1) % 6 = (i + 1) % 6 ∨ (i + 2) % 6 = i % 6 then 2 else 2 * h0)
      rw [if_neg hnd, if_neg hnd]
      simp
    have seteq : {i : ℕ | i < scs6M1.k ∧ scs6M1.a i (i + 1) = dist (w i) (w (i + 1))} =
        {i : ℕ | i < scs6I1.k ∧ scs6I1.a i (i + 1) = dist (w i) (w (i + 1))} := by
      ext i
      show (i < scs6M1.k ∧ csAdj 6 2 cstab i (i + 1) = dist (w i) (w (i + 1))) ↔
          (i < scs6I1.k ∧ csAdj 6 2 (2 * h0) i (i + 1) = dist (w i) (w (i + 1)))
      rw [hval i]
      exact Iff.rfl
    simp only [BBindexV39]
    rw [seteq]
  have hBBsM : BBsV39 scs6M1 v :=
    ⟨hBBr, hBBp, fun x y => ⟨hlowerM x y, (hBBb x y).2⟩, hBBf⟩
  have hvBM : v ∈ BBprimeV39 scs6M1 :=
    ⟨hBBsM, by
      intro w hw
      rw [htau v, htau w]
      exact hmin w (hBBw w hw),
      by rw [htau v]; exact hneg⟩
  have hle1 := la1bbindexMin_le scs6M1 hvBM
  obtain ⟨z, hz, hzval⟩ := la1bbindexMin_attained scs6M1 v hvBM
  have hzI : BBsV39 scs6I1 z := hBBw z hz.1
  have htaueq : taustarV39 scs6I1 z = taustarV39 scs6I1 v := by
    have h2 : taustarV39 scs6M1 z ≤ taustarV39 scs6M1 v := hz.2.1 v hBBsM
    have h1 : taustarV39 scs6M1 v ≤ taustarV39 scs6M1 z := by
      rw [htau v, htau z]
      exact hmin z (hBBw z hz.1)
    rw [← htau z, ← htau v]
    exact le_antisymm h2 h1
  have hzprime : z ∈ BBprimeV39 scs6I1 := by
    refine ⟨hzI, ?_, ?_⟩
    · intro w hw
      rw [htaueq]
      exact hmin w hw
    · rw [htaueq]
      exact hneg
  have hidxT : BBindexV39 scs6M1 v = BBindexMinV39 scs6M1 := by
    refine le_antisymm ?_ hle1
    have h1 : BBindexMinV39 scs6I1 ≤ BBindexV39 scs6I1 z :=
      la1bbindexMin_le scs6I1 hzprime
    rw [← hzval, hBIeq v, hBIeq z, hidx]
    exact h1
  have hunadM : unadornedV39 scs6M1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [unadorned_MMs_concl scs6M1 hunadM]
  exact ⟨hvBM, hidxT⟩

/-- HOL `AQICLXA_concl` (appendix.hl:1390). Proof pending. -/
theorem AQICLXA_concl :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs5M1, scs3M1} := by
  sorry

/-- HOL `FUNOUYH_concl` (appendix.hl:1392). Proof pending. -/
theorem FUNOUYH_concl :
    scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2} := by
  sorry

/-- HOL `OEHDBEN_concl` (SF-73 真化：改采 corpus 正本 hexagons.hl:2135-2136
形——mnt11 前提 + 尾槽 `scs3M1`（d = 0.103）。appendix.hl:1394 摘要形
尾槽 3T1（d = 0.11）异系且 corpus 无原证；{6I1}→{…3T1} 如需须经
BKOSSGE（{3M1}→{3T1,3T5}）另立名目，不冒名 OEHDBEN。携前提先例
= CUXVZOZ_concl。) -/
theorem OEHDBEN_concl : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs6I1} {scs6T1, scs5M1, scs4M2, scs3M1} := by
  sorry

/-- HOL `OTMTOTJ1_concl` (appendix.hl:1396). Proof pending. -/
theorem OTMTOTJ1_concl :
    scsArrowV39 {scs5I1} {scsStabDiagV39 scs5I1 0 2, scs5M2} := by
  sorry

/-- HOL `OTMTOTJ2_concl` (appendix.hl:1398). Proof pending. -/
theorem OTMTOTJ2_concl :
    scsArrowV39 {scs5I2} {scsStabDiagV39 scs5I2 0 2, scs5M2} := by
  sorry

/-- HOL `OTMTOTJ3_concl` (appendix.hl:1400). Proof pending. -/
theorem OTMTOTJ3_concl :
    scsArrowV39 {scs5I3} {scsStabDiagV39 scs5M1 0 2, scsStabDiagV39 scs5M1 0 3,
      scsStabDiagV39 scs5M1 2 4, scs5M2} := by
  sorry

/-- HOL `OTMTOTJ4_concl` (appendix.hl:1403). Proof pending. -/
theorem OTMTOTJ4_concl :
    scsArrowV39 {scs5M1} {scsStabDiagV39 scs5M1 0 2, scsStabDiagV39 scs5M1 0 3,
      scsStabDiagV39 scs5M1 2 4, scs5M2} := by
  sorry

/-- HOL `HIJQAHA_concl` (appendix.hl:1406). Proof pending. -/
theorem HIJQAHA_concl :
    scsArrowV39 {scs5M2} {scs3T1, scs3T4, scs4M6', scs4M7, scs4M8, scs5T1,
      scsStabDiagV39 scs5I2 0 2, scsStabDiagV39 scs5M1 0 2,
      scsStabDiagV39 scs5M1 0 3, scsStabDiagV39 scs5M1 2 4} := by
  sorry

/-- HOL `CNICGSF1_concl` (appendix.hl:1410). Proof pending. -/
theorem CNICGSF1_concl :
    scsArrowV39 {scsStabDiagV39 scs5I1 0 2} {scs4M2, scs3M1} := by
  sorry

/-- HOL `CNICGSF2_concl` (appendix.hl:1413). Proof pending. -/
theorem CNICGSF2_concl :
    scsArrowV39 {scsStabDiagV39 scs5I2 0 2} {scs4M3', scs3T1} := by
  sorry

/-- HOL `CNICGSF3_concl` (appendix.hl:1416). Proof pending. -/
theorem CNICGSF3_concl :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 2} {scs4M2, scs3T4} := by
  sorry

/-- HOL `CNICGSF4_concl` (appendix.hl:1419). Proof pending. -/
theorem CNICGSF4_concl :
    scsArrowV39 {scsStabDiagV39 scs5M1 0 3} {scs4M4', scs3M1} := by
  sorry

/-- HOL `CNICGSF5_concl` (appendix.hl:1422). Proof pending. -/
theorem CNICGSF5_concl :
    scsArrowV39 {scsStabDiagV39 scs5M1 2 4} {scs4M5', scs3M1} := by
  sorry

/-- HOL `ARDBZYE_concl` (appendix.hl:1425). Proof pending. -/
theorem ARDBZYE_concl : scsArrowV39 {scs4I2} {scs4T1, scs4T2} := by
  sorry

/-- HOL `FYSSVEV_concl` (appendix.hl:1427). Proof pending. -/
theorem FYSSVEV_concl :
    scsArrowV39 {scs4I1} {scs4I2, scsStabDiagV39 scs4I1 0 2} := by
  sorry

/-- HOL `AUEAHEH_concl` (appendix.hl:1429). Proof pending. -/
theorem AUEAHEH_concl :
    scsArrowV39 {scsStabDiagV39 scs4I1 0 2} {scs3M1} := by
  sorry

/-- HOL `ZNLLLDL_concl` (appendix.hl:1431). Proof pending. -/
theorem ZNLLLDL_concl :
    scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scs4T4} := by
  sorry

/-- HOL `VQFYMZY_concl` (appendix.hl:1433). Proof pending. -/
theorem VQFYMZY_concl : scsArrowV39 {scs4I3} {scs4T4, scs4M6'} := by
  sorry

/-- HOL `BNAWVNH_concl` (appendix.hl:1437). Proof pending. -/
theorem BNAWVNH_concl :
    scsArrowV39 {scs4M2} {scs3M1, scs3T4, scs4M6'} := by
  sorry

/-- HOL `RAWZDIB_concl` (appendix.hl:1439). Proof pending. -/
theorem RAWZDIB_concl :
    scsArrowV39 {scs4M3'} {scs3T1, scs3T6', scs4M6'} := by
  sorry

/-- HOL `MFKLVDK_concl` (appendix.hl:1441). Proof pending. -/
theorem MFKLVDK_concl :
    scsArrowV39 {scs4M4'} {scs3M1, scs3T4, scs3T3, scs4M7} := by
  sorry

/-- HOL `RYPDIXT_concl` (appendix.hl:1443). Proof pending. -/
theorem RYPDIXT_concl : scsArrowV39 {scs4M5'} {scs3T4, scs4M8} := by
  sorry

/-- HOL `GSXRFWM_concl` (appendix.hl:1445). Proof pending. -/
theorem GSXRFWM_concl : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → s.k = 4 →
    v ∈ MMsV39 s → scsGeneric v := by
  sorry

/-- HOL `WGDHPPI_concl` (appendix.hl:1448). Proof pending. -/
theorem WGDHPPI_concl : ∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → s.k = 4 →
    v ∈ MMsV39 s → {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ 1 := by
  sorry

/-- HOL `ASSWPOW_concl` (appendix.hl:1452). Proof pending. -/
theorem ASSWPOW_concl : ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → s.k = 4 → scsBasicV39 s →
    s.b i (i + 1) ≤ 2 * h0 → s.b (i + 1) (i + 2) ≤ 2 * h0 →
    xrr (norm (v i)) (norm (v (i + 2))) (dist (v i) (v (i + 2))) ≤ 15.53 := by
  sorry

/-- HOL `YEBWJNG_concl` (appendix.hl:1457). Proof pending. HOL form is
conditional: `main_nonlinear_terminal_v11 ==> (!s v p. …)` (VASYYAU.hl:292). -/
theorem YEBWJNG_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) → s.a p (p + 1) = 2 →
    dist (v p) (v (p + 1)) = 2 := by
  sorry

/-- HOL `TUAPYYU_concl` (appendix.hl:1465). Proof pending. HOL form is
conditional: `main_nonlinear_terminal_v11 ==> (!s v p. …)` (VASYYAU.hl:524-525). -/
theorem TUAPYYU_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) →
    dist (v p) (v (p + 1)) = s.a p (p + 1) ∨
      dist (v p) (v (p + 1)) = s.b p (p + 1) := by
  sorry

/-- HOL `WKZZEEH_concl` (appendix.hl:1473). Proof pending. HOL form is
conditional: `main_nonlinear_terminal_v11 ==> (!s v p. …)` (VASYYAU.hl:720). -/
theorem WKZZEEH_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    ¬scsIsStr s v p → ¬scsIsStr s v (p + 1) → ¬scsIsStr s v (p + 3) →
    ¬(dist (v p) (v (p + 3)) = cstab ∧ dist (v p) (v (p + 1)) = cstab) := by
  sorry

/-- HOL `PWEIWBZ_concl` (appendix.hl:1481). Proof pending. HOL form is
conditional: `main_nonlinear_terminal_v11 ==> (!s v p. …)` (VASYYAU.hl:1126). -/
theorem PWEIWBZ_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    s.a p (p + 1) = 2 → dist (v p) (v (p + 1)) = 2 := by
  sorry

/-- HOL `VASYYAU_concl` (appendix.hl:1489). Proof pending. HOL form is
conditional: `main_nonlinear_terminal_v11 ==> (!s v p. …)` (VASYYAU.hl:2366). -/
theorem VASYYAU_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    scsIsStr s v p →
    (dist (v p) (v (p + 1)) = s.a p (p + 1) ∧
      dist (v p) (v (p + 3)) = s.a p (p + 3)) := by
  sorry

/-- HOL `NWDGKXH_concl` (appendix.hl:1498). Proof pending. -/
theorem NWDGKXH_concl : scsArrowV39 {scs4M6'} {scs4T3, scs4T5} := by
  sorry

/-- HOL `EFLYGAU_concl` (appendix.hl:1500). Proof pending. -/
theorem EFLYGAU_concl :
    (∃ v : ℕ → V3, v ∈ MMsV39 scs4M7 ∧ cstab < dist (v 0) (v 2) ∧
      cstab < dist (v 1) (v 3)) → scsArrowV39 {scs4M7} {scs4M6'} := by
  sorry

/-- HOL `YOBIMPP_concl` (appendix.hl:1504). Proof pending. -/
theorem YOBIMPP_concl :
    scsArrowV39 {scs4M7} {scs3M1, scs3T3, scs3T4, scs4M6'} := by
  sorry

/-- HOL `BJTDWPS_concl` (appendix.hl:1506). Proof pending. -/
theorem BJTDWPS_concl :
    (∃ v : ℕ → V3, v ∈ MMsV39 scs4M8 ∧ cstab < dist (v 0) (v 2) ∧
      cstab < dist (v 1) (v 3)) → scsArrowV39 {scs4M8} {scs4M6', scs3T7} := by
  sorry

/-- HOL `MIQMCSN_concl` (appendix.hl:1510). Proof pending. -/
theorem MIQMCSN_concl :
    scsArrowV39 {scs4M8} {scs4M6', scs3T7, scs3T4} := by
  sorry

/-- HOL `LFLACKU_concl` (SF-74 真化：改采 corpus 正本 JOTSWIX.hl:191-193
形——`mnt11 → scsArrowV39 {scs3I1} ∅`。appendix.hl:1512 摘要形
`{3T1}→{3T2,3T5}` 在 corpus 零出现（疑为 BKOSSGE 行串抄变位），
无原证无孪生。) -/
theorem LFLACKU_concl : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs3I1} ∅ := by
  sorry

/-- HOL `CUXVZOZ_concl` (appendix.hl:1514). Proof pending. -/
theorem CUXVZOZ_concl : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s → scsGeneric v →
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
  sorry

/-- HOL `CJBDXXN_concl` (appendix.hl:1534). Proof pending. -/
theorem CJBDXXN_concl : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s → scsGeneric v →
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
  sorry

/-- HOL `YRTAFYH_concl` (appendix.hl:1554). Discharged 2026-09-30 (LocalAuto1
lane): pure override bookkeeping over `psort` — the diagonal slot of `b` is
replaced by `cstab`, all is_scs constraints transport through the psort toolkit
above. -/
theorem YRTAFYH_concl : ∀ (s : ScsV39) (i j : ℕ), isScsV39 s → scsBasicV39 s →
    3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j) := by
  intro s i j his hbasic hk hdg hac
  obtain ⟨h1, h2, h3, -, -, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -, -,
    h21⟩ := his
  set b' : ℕ → ℕ → ℝ :=
    fun x y => if psort s.k (i, j) = psort s.k (x, y) then cstab else s.b x y with hb'def
  have hts : scsStabDiagV39 s i j = mkUnadornedV39 s.k s.d s.a b' := by
    simp only [scsStabDiagV39, hb'def]
  have hb'periodic : Periodic2 b' s.k := by
    intro x y
    constructor
    · show b' (x + s.k) y = b' x y
      simp only [hb'def, la1psort_add_left, (h11 x y).1]
    · have hps : psort s.k (x, y + s.k) = psort s.k (x, y) := by
        rw [la1psort_symm, la1psort_add_left, la1psort_symm]
      show b' x (y + s.k) = b' x y
      simp only [hb'def, hps, (h11 x y).2]
  have hb'symm : ∀ x y, b' x y = b' y x := by
    intro x y
    by_cases hpxy : psort s.k (i, j) = psort s.k (x, y)
    · have hpyx : psort s.k (i, j) = psort s.k (y, x) := by rw [hpxy, la1psort_symm]
      simp only [hb'def, if_pos hpxy, if_pos hpyx]
    · have hyx : psort s.k (i, j) ≠ psort s.k (y, x) := by
        intro h
        exact hpxy (by rw [h, la1psort_symm])
      simp only [hb'def, if_neg hpxy, if_neg hyx]
      exact (h13 x y).2.2.2.1
  have hb'ge : ∀ x y, s.a x y ≤ b' x y := by
    intro x y
    by_cases hpxy : psort s.k (i, j) = psort s.k (x, y)
    · have hxy : s.a x y = s.a i j := by
        obtain hc | hc := la1psort_cases hpxy
        · rw [la1periodic2_mod h8 x y, hc.1.symm, hc.2.symm, ← la1periodic2_mod h8 i j]
        · rw [la1periodic2_mod h8 x y, hc.2.symm, hc.1.symm, ← la1periodic2_mod h8 j i,
            (h13 i j).1]
      have hbxy : b' x y = cstab := by simp only [hb'def, if_pos hpxy]
      rw [hbxy, hxy]
      exact hac
    · have hbxy : b' x y = s.b x y := by simp only [hb'def, if_neg hpxy]
      rw [hbxy]
      exact (h14 x y).1.trans ((h14 x y).2.1.trans (h14 x y).2.2)
  have hb'adj : ∀ x, psort s.k (i, j) ≠ psort s.k (x, x + 1) :=
    fun x heq => la1psort_diag s.k hdg heq
  have hb'nb : ∀ x, b' x (x + 1) = s.b x (x + 1) := fun x => if_neg (hb'adj x)
  rw [hts]
  refine ⟨⟨h1, h2, h3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, h8, h8,
    hb'periodic, hb'periodic, fun _ _ => ⟨rfl, rfl⟩,
    fun x y => ⟨(h13 x y).1, (h13 x y).1, hb'symm x y, hb'symm x y, rfl⟩,
    fun x y => ⟨le_refl _, hb'ge x y, le_refl _⟩,
    h15, h16, fun x h3' => absurd h3'.symm hk.ne,
    fun x _ => by show b' x (x + 1) ≤ cstab; rw [hb'nb x]; exact h18 x hk,
    fun x y hj => hj.elim, fun x y hj => hj.elim, ?_⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩
  show {x : ℕ | x < s.k ∧ (2 * h0 < b' x (x + 1) ∨ 2 < s.a x (x + 1))}.ncard + s.k ≤ 6
  have seteq : {x : ℕ | x < s.k ∧ (2 * h0 < b' x (x + 1) ∨ 2 < s.a x (x + 1))} =
      {x : ℕ | x < s.k ∧ (2 * h0 < s.b x (x + 1) ∨ 2 < s.a x (x + 1))} := by
    ext x
    simp only [Set.mem_setOf_eq, hb'nb x]
  rw [seteq]
  exact h21


/-- HOL `BKOSSGE_concl` (appendix.hl:1564). Proof pending. -/
theorem BKOSSGE_concl : scsArrowV39 {scs3M1} {scs3T1, scs3T5} := by
  sorry

/-! ## Conclusions, part 5: the QKNVMLB slicing trio (appendix.hl:1055-1084) -/

/-- HOL `QKNVMLB1_concl` (SF-64 真化：索引约定改采 corpus 正本
QKNVMLB.hl:5222-5230 形 `vv (i % s'.k + p % s.k)`——RULING 2026-09-21 IV
判孪生侧忠实；appendix.hl:1055 摘要形在 corpus 无原证)。
SF-87 复核：与孪生 `QKNVMLB1_p35`（LA35）签名逐 token 同形——半片 s' 与
实现 vv' 在本句内联（= corpus `let s' =`/`let vv' =` 绑定的忠实转录），
假设集与结论经内联代换后与 QKNVMLB.hl:5223 正本及孪生逐字一致；本句无需
再改形。 -/
theorem QKNVMLB1_concl : ∀ (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    MMsV39 s vv → s.bm p q < 4 → (s.k = 4 ∨ s.bm p q ≤ cstab) → isScsV39 s →
    d' < 0.9 → scsDiag s.k p q →
    BBsV39 (scsHalfSliceV39 s p q d' mkj)
      (fun i => vv (i % (scsHalfSliceV39 s p q d' mkj).k + p % s.k)) := by
  sorry

/-- HOL `QKNVMLB2_concl` (SF-65 真化：双半片实现约定改采 corpus 正本
QKNVMLB.hl:5525/:5527 形——RULING 2026-09-21 IV 判孪生侧忠实)。
SF-87 真化：半片实现对由 `scsSliceV39` 元组槽改采 corpus 正本双等式形
`scs_half_slice_v39 s p q d' mkj = s'` / `scs_half_slice_v39 s q p d'' mkj
= s''`（QKNVMLB.hl:5523/:5524，孪生 `QKNVMLB2_p35` 的 `hs'`/`hs''` 同向同
形）——元组形与双等式形经 `scsSliceV39` 定义 + `Prod.mk.injEq` 互推，内容
不变；实现仍内联（= corpus `let vv'`/`let vv''` 绑定）。 -/
theorem QKNVMLB2_concl : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    dsvV39 s vv ≤ dsvV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      dsvV39 s'' (fun i => vv (i % s''.k + q % s.k)) := by
  sorry

/-- HOL `QKNVMLB3_concl` (SF-66 真化：双半片实现约定改采 corpus 正本
QKNVMLB.hl:10667/:10669 形——RULING 2026-09-21 IV 判孪生侧忠实；
Eq4/LE4 分支债见 LA35)。
SF-87 真化：半片实现对由 `scsSliceV39` 元组槽改采 corpus 正本双等式形
`scs_half_slice_v39 s p q d' mkj = s'` / `scs_half_slice_v39 s q p d'' mkj
= s''`（QKNVMLB.hl:10665/:10666，孪生 `QKNVMLB3_p35` 的 `hs'`/`hs''` 同向
同形）——元组形与双等式形经 `scsSliceV39` 定义 + `Prod.mk.injEq` 互推，
内容不变；实现仍内联（= corpus `let vv'`/`let vv''` 绑定）。 -/
theorem QKNVMLB3_concl : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    taustarV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      taustarV39 s'' (fun i => vv (i % s''.k + q % s.k)) ≤ taustarV39 s vv := by
  sorry

/-! Coverage note: every appendix.hl item is carried above except the pure
term-level lets that the source itself re-declares or only feeds to other
chapters (the tuple pattern `scs_data` at appendix.hl:214, the terminal-case
quotations at appendix.hl:511-603, `ear_cs` and `terminal_tri_5405130650` at
appendix.hl:635-650).  The 21 mechanical theorems are proved; every other
`*_concl` keeps its `sorry` body pending the later discharge waves. -/
