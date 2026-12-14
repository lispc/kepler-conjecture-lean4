/-
Kepler.Text.Local.LA35.CardFF — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.Qknvmlb2Orbit

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

-- refactor-c1a split marker: end of preamble, verbatim body follows

/-! ### The augmented fan skeleton (HOL PROVE_SLICING_FAN :1378) -/

/-- Both ends of a carrier dart lie in the vertex set (HOL
`ELMS_OF_HYPERMAP_HYP` tail; the `ord_pairs` branch passes through
`⋃₀ E ⊆ V`, the `self_pairs` branch carries `p.1 ∈ V` directly). -/
theorem dartsOfHyp_ends_V_p35 {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (hVE : ⋃₀ E ⊆ V) (hd : (a, b) ∈ dartsOfHyp_p3 E V) : a ∈ V ∧ b ∈ V := by
  rcases hd with hord | hself
  · simp only [ordPairs_p3, Set.mem_setOf_eq] at hord
    exact ⟨hVE (Set.mem_sUnion_of_mem (by simp) hord),
      hVE (Set.mem_sUnion_of_mem (by simp) hord)⟩
  · simp only [selfPairs_p3, Set.mem_setOf_eq] at hself
    have hab : a = b := hself.1
    subst hab
    exact ⟨hself.2.1, hself.2.1⟩

/-- **3-元 expansion kit** — the augmented diagonal-node cyclic table:
at a node `u` whose neighbour set is `{pr, s, a}` (`s`/`pr` the cyclic
successor/predecessor, `a` the diagonal endpoint strictly placed inside the
open sector `0 < azim 0 u s a < azim 0 u s pr`), the cycle on the three
neighbours is `s ↦ a ↦ pr ↦ s` and the `ivsAzimCycle_p3` preimages are read
off the same table.  This is the public re-export of the private
`sigmaTableDiag_p35` root (the azimuth-addition difference
`azim 0 u a pr = azim 0 u s pr - azim 0 u s a` plus the `azim_compl`
complements — the genuinely geometric content, now available to downstream
files). -/
theorem sigmaTable3_p35 (u s pr a : V3)
    (hnc1 : ¬ Collinear3 0 u s) (hncp : ¬ Collinear3 0 u pr) (hspr : pr ≠ s)
    (has : a ≠ s) (hap : a ≠ pr)
    (hnca : ¬ Collinear3 0 u a)
    (hpos : 0 < azim 0 u s a)
    (hlt : azim 0 u s a < azim 0 u s pr) :
    azimCycle_p3 {pr, s, a} 0 u s = a ∧
    azimCycle_p3 {pr, s, a} 0 u a = pr ∧
    azimCycle_p3 {pr, s, a} 0 u pr = s ∧
    ivsAzimCycle_p3 {pr, s, a} 0 u a = s ∧
    ivsAzimCycle_p3 {pr, s, a} 0 u s = pr ∧
    ivsAzimCycle_p3 {pr, s, a} 0 u pr = a :=
  sigmaTableDiag_p35 u s pr a hnc1 hncp hspr has hap hnca hpos hlt

/-! ### The slice neighbour-set characterization (pure set algebra) -/

/-- The slice neighbour set at `x`: the pairs of `fv` touching `x`.  Under
the no-degenerate-dart hypothesis the `self_pairs` branch is dead, so the
slice `EE` is exactly the set of face partners. -/
theorem sliceEE_char_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hnd : ∀ p ∈ fv, p.1 ≠ p.2) (x : V3) :
    EE_p3 x (ePrime_p3 E' fv) = {y | (x, y) ∈ fv ∨ (y, x) ∈ fv} := by
  ext y
  constructor
  · intro hy
    simp only [EE_p3, Set.mem_setOf_eq] at hy
    obtain ⟨a, b, hab, hEab, hfvab⟩ := hy
    have habne : a ≠ b := hnd (a, b) hfvab
    have hamem : (a : V3) ∈ ({x, y} : Set V3) := by
      rw [hab]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
    have hbmem : (b : V3) ∈ ({x, y} : Set V3) := by
      rw [hab]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
    have hax : a = x ∨ a = y := Set.mem_insert_iff.mp hamem
    have hby : b = x ∨ b = y := Set.mem_insert_iff.mp hbmem
    simp only [Set.mem_setOf_eq]
    rcases hax with ha | ha <;> rcases hby with hb | hb
    · exact absurd (ha.trans hb.symm) habne
    · exact Or.inl (by rw [← ha, ← hb]; exact hfvab)
    · exact Or.inr (by rw [← ha, ← hb]; exact hfvab)
    · exact absurd (ha.trans hb.symm) habne
  · intro hy
    simp only [Set.mem_setOf_eq] at hy
    rcases hy with h | h
    · have hxy : x ≠ y := hnd (x, y) h
      rcases hsub h with hord | hself
      · exact ⟨x, y, rfl, hord, h⟩
      · exact absurd hself.1 hxy
    · have hyx : y ≠ x := hnd (y, x) h
      rcases hsub h with hord | hself
      · refine ⟨y, x, ?_, hord, h⟩
        exact pairSwap_p35 x y
      · exact absurd hself.1 hyx

/-! ### The face-cycle parametrization interface (residual W3b2-a) -/

/-- **EJRCFJD chain W3b2** — the face-cycle parametrization interface
(residual W3b2-a in reduced form).  For the slice face `fv` of a carrier
`(V, E')` it packages exactly the half-circle content that HOL chapter 2
(`LOOP_SET_DETER_FIRTS_ELMS` and neighbours, local_lemmas.hl:3100–3160)
derives from the `aff_gt ⊆ wedge_in_fan_gt` slicing premise:

1. no degenerate face darts;
2. the face contains no reversed dart (`fv` is swap-free — each face edge
   carries exactly one oriented face dart);
3. every face dart steps forward: the successor `(p.2, c)` stays in the
   face, is distinct from `p.1`, and the slice neighbour set of `p.2` is
   exactly the two-element set `{p.1, c}` (predecessor + successor);
4. the carrier `ff` step at every face dart has that same face-successor
   value — at interior darts this is the 2-元 kit, at the two
   diagonal-touching darts the `sigmaTable3_p35` table (via the W3a
   `FACE_MAP_*_p35` pieces).

The W3a `FACE_MAP_*_p35` sector-placement hypotheses (`hEE` three-neighbour
form + `hpos`/`hlt` + `hnca`) are the input shape of items 3–4 at the
diagonal nodes; the orbit-cycle bookkeeping around them is chapter 2's
deep water. -/
def faceCycleParam_p35 (V : Set V3) (E' : Set (Set V3)) (fv : Set (V3 × V3)) :
    Prop :=
  (∀ p ∈ fv, p.1 ≠ p.2) ∧
  (∀ q ∈ fv, (q.2, q.1) ∉ fv) ∧
  (∀ p ∈ fv, ∃ c : V3, p.1 ≠ c ∧ (p.2, c) ∈ fv ∧
    EE_p3 p.2 (ePrime_p3 E' fv) = {p.1, c}) ∧
  (∀ p ∈ fv, ∃ c : V3, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ (p.2, c) ∈ fv)

/-- The slice carrier dart of a face dart: an ordered pair (the
`self_pairs` branch is dead under no-degeneracy). -/
theorem param_dart_slice_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hparam : faceCycleParam_p35 V E' fv) {p : V3 × V3}
    (hp : p ∈ fv) : p ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
  obtain ⟨c, hcne, hbc, hEE⟩ := hparam.2.2.1 p hp
  refine Set.mem_union_left _ ?_
  show ({p.1, p.2} : Set V3) ∈ ePrime_p3 E' fv
  rw [pairSwap_p35 p.1 p.2]
  show (p.1 : V3) ∈ EE_p3 p.2 (ePrime_p3 E' fv)
  rw [hEE]
  simp

/-- The reversed dart of a face dart is itself a slice carrier dart. -/
theorem param_revDart_slice_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) {p : V3 × V3} (hp : p ∈ fv) :
    (p.2, p.1) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
  obtain ⟨c, hcne, hbc, hEE⟩ := hparam.2.2.1 p hp
  refine Set.mem_union_left _ ?_
  show ({p.2, p.1} : Set V3) ∈ ePrime_p3 E' fv
  rw [pairSwap_p35 p.2 p.1]
  show (p.2 : V3) ∈ EE_p3 p.1 (ePrime_p3 E' fv)
  rw [sliceEE_char_p35 hsub hparam.1 p.1]
  exact Or.inl hp

/-- **The two-element neighbour form at every face node** — the node's
in-dart and out-dart with the exact slice `EE`, plus both slice carrier
darts through it. -/
theorem param_nodeEE_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {u : V3} (hu : ∃ p ∈ fv, p.1 = u) :
    ∃ a c : V3, a ≠ c ∧ (a, u) ∈ fv ∧ (u, c) ∈ fv ∧
      EE_p3 u (ePrime_p3 E' fv) = {a, c} ∧
      (u, a) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) ∧
      (u, c) ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv) := by
  obtain ⟨p, hp, hpu⟩ := hu
  -- the second-coordinate image equals the first-coordinate image (cards)
  have hinj : ∀ q ∈ fv, ∀ r ∈ fv, q.2 = r.2 → q.1 = r.1 := by
    intro q hq r hr hnd
    obtain ⟨c, hcne, hbc, hEEq⟩ := hparam.2.2.1 q hq
    have hr1 : r.1 ∈ EE_p3 r.2 (ePrime_p3 E' fv) := by
      rw [sliceEE_char_p35 hsub hparam.1 r.2]
      exact Or.inr hr
    rw [hnd] at hEEq
    rw [hEEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr1
    rcases hr1 with hh | hh
    · exact hh.symm
    · have hrc : r = (c, q.2) := Prod.ext hh hnd.symm
      rw [hrc] at hr
      exact absurd hr (hparam.2.1 (q.2, c) hbc)
  have hsndInj : Set.InjOn Prod.snd fv := fun q hq r hr hh =>
    Prod.ext (hinj q hq r hr hh) hh
  have hsndsub : (Prod.snd '' fv) ⊆ (Prod.fst '' fv) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨w, hwne, hwq, -⟩ := hparam.2.2.1 q hq
    exact ⟨(q.2, w), hwq, rfl⟩
  have hsndcard : (Prod.snd '' fv).ncard = fv.ncard := hsndInj.ncard_image
  have hfinF : (Prod.fst '' fv).Finite := Set.Finite.image Prod.fst hfin
  have heq : (Prod.snd '' fv) = (Prod.fst '' fv) := by
    apply Set.eq_of_subset_of_ncard_le hsndsub _ hfinF
    rw [hsndcard]
    exact Set.ncard_image_le (s := fv) hfin
  have huIn : u ∈ (Prod.snd '' fv) := by
    rw [heq]
    exact ⟨p, hp, hpu⟩
  obtain ⟨q, hq, hqu⟩ := huIn
  obtain ⟨c, hcne, hbc, hEE⟩ := hparam.2.2.1 q hq
  rw [hqu] at hbc hEE
  have hqpair : q = (q.1, u) := Prod.ext rfl hqu
  have hdin : (q.1, u) ∈ fv := by rw [← hqpair]; exact hq
  refine ⟨q.1, c, hcne, hdin, hbc, hEE,
    param_revDart_slice_p35 hsub hparam hdin, param_dart_slice_p35 hparam hbc⟩

/-- Face darts starting at the same node coincide (out-dart uniqueness;
the `a`-alternative dies against swap-freeness). -/
theorem param_fstInj_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
    {p q : V3 × V3} (hp : p ∈ fv) (hq : q ∈ fv) (hnd : p.1 = q.1) : p = q := by
  obtain ⟨a, c, hac, hin, hout, hEE, -, -⟩ :=
    param_nodeEE_p35 hsub hparam hfin ⟨p, hp, rfl⟩
  have hp2 : p.2 ∈ ({a, c} : Set V3) := by
    have hm : p.2 ∈ EE_p3 p.1 (ePrime_p3 E' fv) := by
      rw [sliceEE_char_p35 hsub hparam.1 p.1]
      exact Or.inl hp
    rw [hEE] at hm
    exact hm
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp2
  rcases hp2 with h | h
  · rw [← h] at hin
    exact absurd hin (hparam.2.1 p hp)
  · have hq2 : q.2 ∈ ({a, c} : Set V3) := by
      have hm : q.2 ∈ EE_p3 q.1 (ePrime_p3 E' fv) := by
        rw [sliceEE_char_p35 hsub hparam.1 q.1]
        exact Or.inl hq
      rw [← hnd, hEE] at hm
      exact hm
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2
    rcases hq2 with h' | h'
    · rw [← h', hnd] at hin
      exact absurd hin (hparam.2.1 q hq)
    · exact Prod.ext hnd (h.trans h'.symm)

/-- **No-isolated-vertex dart identification**: when every vertex of `V`
carries an edge, the `HYP` dart layer (ord pairs + isolated self pairs)
collapses onto the fan's true darts (`Fan.dart1OfFan = {d | {d.1, d.2} ∈ E}`;
`ordPairs_p3 E` is that set by definition, and a self pair with empty
neighbour set is never an ord pair). -/
theorem dartsOfHypEqDart1_p35 {V : Set V3} {E : Set (Set V3)}
    (hv : ∀ v ∈ V, ∃ w, ({v, w} : Set V3) ∈ E) :
    dartsOfHyp_p3 E V = Fan.dart1OfFan V E := by
  unfold dartsOfHyp_p3 ordPairs_p3 selfPairs_p3 Fan.dart1OfFan
  ext d
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨hEq, hV, hEE⟩)
    · exact h
    · obtain ⟨w, hw⟩ := hv d.1 hV
      have hw' : w ∈ EE_p3 d.1 E := hw
      exact absurd hw' (by rw [hEE]; simp)
  · exact Or.inl


-- (b) cardff delta: LA35_stack35[13553..15460] verbatim


/-! ## CARD_FF counting kit (cardff-w1 2026-10-28)

The `LOFA_IMP_CARD_FF_V_EQ` analog, the ρ-cycle orbit kit (28k-stack kch
chapter adapted; `orbitF` rendered as `rhoOrbit_p35`), the first-hit window,
`CARD_VERTEX_GE_3` (fan-face), the fan-face darts lemma and the conditional
`faceCycleParam` face count — the counting/injectivity face of the LA35
CARD_FF×2 roots.  All items are clean (no sorry).  The residual gate for the
two roots is the azim placement of the diagonal at its two nodes (the
`FACE_MAP_*_p35` premises) plus the per-vertex two-neighbour supply — see
the DISCHARGES notes at the roots and the lane DELIVERY. -/

/-- ρ-轨道集（28k kch 章 `orbitF_p3` 的本栈形）。 -/
private def rhoOrbit_p35 (f : V3 → V3) (x : V3) : Set V3 := {y | ∃ n : ℕ, f^[n] x = y}

/-- 返回周期平移：`f^[q] x = x` 时轨道按 `n·q` 平移不变（纯）。 -/
private theorem kchPeriodAddMul_p35 {α : Type*} {f : α → α} {x : α} {q : ℕ}
    (hq : f^[q] x = x) (a n : ℕ) : f^[a + n * q] x = f^[a] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Function.iterate_add_apply, hq]
    exact ih
namespace LandingKchTwin

/-- 返回周期取模：`f^[q] x = x` 时第 `n` 步只依 `n % q`（纯）。 -/
private theorem kchPeriodMod_p35 {α : Type*} {f : α → α} {x : α} {q : ℕ}
    (hq : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hsplit : n % q + (n / q) * q = n := by
    rw [← Nat.mul_comm q (n / q), Nat.mod_add_div n q]
  conv_lhs => rw [← hsplit]
  exact kchPeriodAddMul_p35 hq _ _
end LandingKchTwin
open Kepler.Text.LandingKchTwin

/-- 函数迭代的单射性（底映射单射）。 -/
private theorem funIterInj_p35 {α : Type*} {f : α → α} (hf : Function.Injective f)
    (n : ℕ) : Function.Injective (f^[n]) := by
  intro x y h
  induction n with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (hf h)

/-- 局部扇的 FF 含于扇 dart 层。 -/
theorem kchFFSubDart1_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) : FF ⊆ Kepler.Text.Fan.dart1OfFan V E := by
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  obtain ⟨hF, x0, hx0, hFF, -, -⟩ := hfan
  have hcoe : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3))
      = Kepler.Text.Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  rw [hFF, ← hcoe]
  exact orbitMap_subset_of_permutesOn
    (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap_permutes hx0

/-- FF 的 dart 两端都在 V。 -/
theorem kchDartInV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) {d : V3 × V3} (hd : d ∈ FF) : d.1 ∈ V ∧ d.2 ∈ V := by
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  have h1 := kchFFSubDart1_p35 hfan hd
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfan
  exact ⟨hF.1 (Set.mem_sUnion_of_mem (by simp) h1),
    hF.1 (Set.mem_sUnion_of_mem (by simp) h1)⟩

/-- FF 的 dart 是 E-边（有向）。 -/
theorem kchDartInE_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) {d : V3 × V3} (hd : d ∈ FF) : ({d.1, d.2} : Set V3) ∈ E :=
  kchFFSubDart1_p35 hfan hd

/-- FF 的 dart 过 0 非共线（fan6）。 -/
theorem kchDartNonColl_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    ¬ Collinear ℝ ({(0:V3), d.1, d.2} : Set V3) :=
  hfan.1.2.2.2.2.1 ({d.1, d.2} : Set V3) (kchDartInE_p35 hfan hd)

/-- ρ-判定：FF 的 dart 尾即首的 ρ-像（`lfUniqueFirst_p35` 唯一性 + ε）。 -/
theorem kchRhoDet_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {a b : V3} (hd : (a, b) ∈ FF) : rhoNode1 FF a = b := by
  have hav : a ∈ V := (kchDartInV_p35 hfan hd).1
  obtain ⟨X, hXFF, hX1, hu⟩ := (lfUniqueFirst_p35 hfan hEE2 hav).1
  have hpa : (fun w => (a, w) ∈ FF) b := hd
  refine epsFixed_p35 (pr := fun w => (a, w) ∈ FF) (a := b) hpa ?_
  intro y hy
  have h1 : (a, y) = X := hu (a, y) hy (by simp [hX1])
  have h2 : (a, b) = X := hu (a, b) hd (by simp [hX1])
  exact congrArg Prod.snd (h1.trans h2.symm)

/-- ρ-迭代留在 V。 -/
theorem kchIterInV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v : V3} (hv : v ∈ V) : ∀ m : ℕ, (rhoNode1 FF)^[m] v ∈ V := by
  intro m
  induction m with
  | zero => exact hv
  | succ k ih =>
    have hd : ((rhoNode1 FF)^[k] v, (rhoNode1 FF)^[k + 1] v) ∈ FF := by
      rw [Function.iterate_succ_apply' (rhoNode1 FF) k v]
      exact (lfVertKit_p35 hfan hEE2 ih).1
    exact (kchDartInV_p35 hfan hd).2

/-- ρ 无不动点且过 0 非共线。 -/
theorem kchCharLite_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) {x : V3}
    (hx : x ∈ V) :
    rhoNode1 FF x ≠ x ∧ ¬ Collinear ℝ ({(0:V3), x, rhoNode1 FF x} : Set V3) := by
  have hdart : (x, rhoNode1 FF x) ∈ FF := (lfVertKit_p35 hfan hEE2 hx).1
  have hnc := kchDartNonColl_p35 hfan hdart
  refine ⟨fun hcon => ?_, hnc⟩
  rw [hcon] at hnc
  exact hnc (by simpa using collinear_pair ℝ (0:V3) x)

/-- FF 内首坐标单射（`lfUniqueFirst_p35` 逐点唯一）。 -/
private theorem kchFstInj_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Set.InjOn Prod.fst FF := by
  intro p hp q hq h
  obtain ⟨X, -, hX1, hu⟩ :=
    (lfUniqueFirst_p35 hfan hEE2 (kchDartInV_p35 hfan hp).1).1
  exact (hu p hp rfl).trans (hu q hq h.symm).symm

/-- HOL `LOFA_IMP_CARD_FF_V_EQ` 的 p35 形：扇 dart 数 = 载体顶点数
（`V = fst '' FF` + 首坐标单射）。 -/
private theorem cardFF_V_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Set.ncard FF = Set.ncard V := by
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfan
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  have hfan : LocalFan V E FF := ⟨hF, x0, hx0, hFF, hdih, hEE2⟩
  have hcoe : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3))
      = Kepler.Text.Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hsub : FF ⊆ ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3)) := by
    rw [hFF]
    exact orbitMap_subset_of_permutesOn
      (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap_permutes hx0
  have hfinFF : FF.Finite :=
    Set.Finite.subset (Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts.finite_toSet hsub
  have hvne : V.Nonempty := by
    have h1 : x0 ∈ Kepler.Text.Fan.dart1OfFan V E := by
      rw [← hcoe]
      exact Finset.mem_coe.mpr hx0
    exact ⟨x0.1, hF.1 (Set.mem_sUnion_of_mem (by simp) h1)⟩
  have himg : V = Prod.fst '' FF := by
    ext z
    constructor
    · intro hz
      exact ⟨(z, rhoNode1 FF z), (lfVertKit_p35 hfan hEE2 hz).1, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (kchDartInV_p35 hfan hd).1
  calc Set.ncard FF = Set.ncard (Prod.fst '' FF) :=
        (Set.InjOn.ncard_image (kchFstInj_p35 hfan hEE2)).symm
    _ = Set.ncard V := by rw [himg]

/-- **ρ-圈轨道包**（28k `kchOrbitMapV_p35` 的 p35 化 + 返回周期 + 窗口单射）：
ρ-轨道 = 全 V、ρ 在 V 上单射、存在首返回周期 `c`（`0 < c`、`ρ^[c] v = v`、
`ncard V = c`、`k ↦ ρ^[k] v` 在 `Iio c` 上单射）。 -/
private theorem kchOrbitKit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v : V3} (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) :
    rhoOrbit_p35 (rhoNode1 FF) v = V ∧
    (∀ u : V3, u ∈ V → rhoOrbit_p35 (rhoNode1 FF) u = V) ∧
    Set.InjOn (rhoNode1 FF) V ∧
    ∃ c : ℕ, 0 < c ∧ (rhoNode1 FF)^[c] v = v ∧ Set.ncard V = c ∧
      Set.InjOn (fun k : ℕ => (rhoNode1 FF)^[k] v) (Set.Iio c) := by
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfan
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  have hfan : LocalFan V E FF := ⟨hF, x0, hx0, hFF, hdih, hEE2⟩
  have hsubD1 : FF ⊆ Kepler.Text.Fan.dart1OfFan V E := kchFFSubDart1_p35 hfan
  have hfaceInj : Function.Injective
      ⇑(Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap := by
    intro x y hxy
    simpa using congrArg (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap.symm hxy
  have hfforb : ∀ d : V3 × V3, d ∈ FF →
      d ∈ orbitMap (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap x0 := by
    intro d hd
    rw [← hFF]
    exact hd
  have hface1 : ∀ d ∈ Kepler.Text.Fan.dart1OfFan V E,
      ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap d).1 = d.2 := by
    intro d hd
    rw [hypermapOfFan_face_apply_p35 hF d, if_pos hd]
  have hdartFF : ∀ d ∈ FF, (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap d ∈ FF := by
    intro d hd
    obtain ⟨n, hn⟩ := hfforb d hd
    rw [Equiv.Perm.coe_pow] at hn
    rw [hFF]
    refine ⟨n + 1, ?_⟩
    rw [Equiv.Perm.coe_pow, ← hn, Function.iterate_succ_apply']
  have hmemFF : ∀ n : ℕ, (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[n] x0 ∈ FF := by
    intro n
    rw [hFF]
    exact ⟨n, rfl⟩
  have hshift0 : ∀ n : ℕ, ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[n] x0).1
      = (rhoNode1 FF)^[n] x0.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hd : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0 ∈ FF := hmemFF k
      have hstep : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k + 1] x0
          = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap
            ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0) :=
        Function.iterate_succ_apply' (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap k x0
      have h2 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap
            ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0)).1
          = ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0).2 :=
        hface1 _ (hsubD1 hd)
      have h3 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0).2
          = rhoNode1 FF ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0).1 :=
        (kchRhoDet_p35 hfan hEE2 hd).symm
      rw [hstep, h2, h3, ih, Function.iterate_succ_apply']
  have hshift : ∀ d ∈ FF, ∀ k : ℕ,
      ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] d).1 = (rhoNode1 FF)^[k] d.1 := by
    intro d hd k
    obtain ⟨j, hj⟩ := hfforb d hd
    rw [Equiv.Perm.coe_pow] at hj
    rw [← hj, ← Function.iterate_add_apply
      (f := ⇑(Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap) k j x0, hshift0 (k + j),
      hshift0 j]
    exact Function.iterate_add_apply (rhoNode1 FF) k j x0.1
  have hOrbFin : (orbitMap (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap x0).Finite :=
    Set.Finite.subset
      (Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts.finite_toSet
      (orbitMap_subset_of_permutesOn
        (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap_permutes hx0)
  set c := (orbitMap (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap x0).ncard with hcdef
  have hc0 : 0 < c := (Set.ncard_pos hOrbFin).mpr ⟨x0, ⟨0, by simp⟩⟩
  have hpow : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[c] x0 = x0 := by
    have h1 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap ^ c) x0
        = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[c] x0 := by
      induction c with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.coe_pow,
          Function.iterate_succ_apply]
    rw [← h1]
    exact
      (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap_permutes.pow_ncard_orbitMap_apply_self x0
  have hrhoper : (rhoNode1 FF)^[c] x0.1 = x0.1 := by
    have h1 := congrArg (fun d : V3 × V3 => d.1) hpow
    rwa [hshift0 c] at h1
  have hVimg : V = (fun d : V3 × V3 => d.1) '' FF := by
    ext z
    constructor
    · intro hz
      exact ⟨(z, rhoNode1 FF z), (lfVertKit_p35 hfan hEE2 hz).1, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (kchDartInV_p35 hfan hd).1
  have hstage : rhoOrbit_p35 (rhoNode1 FF) x0.1 = V := by
    ext y
    constructor
    · rintro ⟨n, hn⟩
      rw [hVimg]
      exact ⟨(Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[n] x0, hmemFF n,
        (hshift0 n).trans hn⟩
    · intro hy
      have hd : (y, rhoNode1 FF y) ∈ FF := (lfVertKit_p35 hfan hEE2 hy).1
      obtain ⟨m, hm⟩ := hfforb _ hd
      rw [Equiv.Perm.coe_pow] at hm
      refine ⟨m, ?_⟩
      have h1 : y = ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[m] x0).1 := by
        rw [hm]
      rw [h1, hshift0 m]
  have hshiftorb : ∀ m : ℕ, rhoOrbit_p35 (rhoNode1 FF) ((rhoNode1 FF)^[m] x0.1)
      = rhoOrbit_p35 (rhoNode1 FF) x0.1 := by
    intro m
    ext y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + m, by rw [Function.iterate_add_apply]; exact hk⟩
    · rintro ⟨n, hn⟩
      have hbig : m ≤ n + m * c := by
        have h1 : m ≤ m * c := Nat.le_mul_of_pos_right m hc0
        omega
      refine ⟨n + m * c - m, ?_⟩
      have hsplit : n + m * c - m + m = n + m * c := by omega
      have hstep : (rhoNode1 FF)^[n + m * c] x0.1 = (rhoNode1 FF)^[n] x0.1 :=
        kchPeriodAddMul_p35 hrhoper n m
      rw [← Function.iterate_add_apply, hsplit, hstep]
      exact hn
  have hcover : ∀ u : V3, u ∈ V → rhoOrbit_p35 (rhoNode1 FF) u = V := by
    intro u hu
    rw [← hstage] at hu
    obtain ⟨m, hm⟩ := hu
    rw [← hm, hshiftorb m]
    exact hstage
  have hfstOrb : Prod.fst '' FF = rhoOrbit_p35 (rhoNode1 FF) x0.1 := by
    ext z
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨n, hn⟩ := hfforb d hd
      rw [Equiv.Perm.coe_pow] at hn
      exact ⟨n, (hshift0 n).symm.trans (congrArg Prod.fst hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨(Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[n] x0, hmemFF n,
        (hshift0 n).trans hn⟩
  have hInjV : Set.InjOn (rhoNode1 FF) V := by
    intro a ha b hb hab
    have hda : (a, rhoNode1 FF a) ∈ FF := (lfVertKit_p35 hfan hEE2 ha).1
    have hdb : (b, rhoNode1 FF b) ∈ FF := (lfVertKit_p35 hfan hEE2 hb).1
    have h1 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap (a, rhoNode1 FF a)).1
        = ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap (b, rhoNode1 FF b)).1 := by
      rw [hface1 _ (hsubD1 hda), hface1 _ (hsubD1 hdb), hab]
    have h2 : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap (a, rhoNode1 FF a)
        = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap (b, rhoNode1 FF b) :=
      kchFstInj_p35 hfan hEE2 (hdartFF _ hda) (hdartFF _ hdb) h1
    exact congrArg Prod.fst
      ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap.injective h2)
  have hretv : (rhoNode1 FF)^[c] v = v := by
    obtain ⟨m, hm⟩ := by rw [← hstage] at hv; exact hv
    have h1 := kchPeriodAddMul_p35 hrhoper m 1
    rw [Nat.one_mul] at h1
    rw [← hm, ← Function.iterate_add_apply, Nat.add_comm, h1]
  -- 窗口单射：同首坐标 dart ⟹ faceMap 返回 ⟹ 鸽笼 c ≤ t < c 矛盾
  have hkey : ∀ k1 k2 : ℕ, k1 < c → k2 < c → k1 < k2 →
      (rhoNode1 FF)^[k1] v ≠ (rhoNode1 FF)^[k2] v := by
    intro k1 k2 hk1 hk2 hlt heq
    have hdv : (v, rhoNode1 FF v) ∈ FF := (lfVertKit_p35 hfan hEE2 hv).1
    have hmemdv : ∀ k : ℕ,
        (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] (v, rhoNode1 FF v) ∈ FF := by
      intro k
      induction k with
      | zero => exact hdv
      | succ k ih =>
        rw [show (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k + 1] (v, rhoNode1 FF v)
            = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap
              ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] (v, rhoNode1 FF v))
          from Function.iterate_succ_apply' _ _ _]
        exact hdartFF _ ih
    have hp1 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k1] (v, rhoNode1 FF v)).1
        = (rhoNode1 FF)^[k1] v := hshift _ hdv k1
    have hp2 : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k2] (v, rhoNode1 FF v)).1
        = (rhoNode1 FF)^[k2] v := hshift _ hdv k2
    have hdeq : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k1] (v, rhoNode1 FF v)
        = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k2] (v, rhoNode1 FF v) :=
      kchFstInj_p35 hfan hEE2 (hmemdv k1) (hmemdv k2) (by rw [hp1, hp2, heq])
    have hcancel : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k2 - k1]
        (v, rhoNode1 FF v) = (v, rhoNode1 FF v) := by
      have hsplit : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k1]
          ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k2 - k1] (v, rhoNode1 FF v))
          = (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k1] (v, rhoNode1 FF v) := by
        rw [← Function.iterate_add_apply, show k1 + (k2 - k1) = k2 from by omega]
        exact hdeq.symm
      exact funIterInj_p35 hfaceInj k1 hsplit
    have hx0 : (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k2 - k1] x0 = x0 := by
      obtain ⟨j, hj⟩ := hfforb _ hdv
      rw [Equiv.Perm.coe_pow] at hj
      rw [← hj] at hcancel
      rw [← Function.iterate_add_apply] at hcancel
      refine funIterInj_p35 hfaceInj j ?_
      rw [← Function.iterate_add_apply, Nat.add_comm j (k2 - k1)]
      exact hcancel
    have hsubOrb : (orbitMap (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap x0)
        ⊆ (fun k : ℕ => (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0)
          '' (Set.Iio (k2 - k1)) := by
      intro d hd
      obtain ⟨n, hn⟩ := hd
      rw [Equiv.Perm.coe_pow] at hn
      refine ⟨n % (k2 - k1), Nat.mod_lt _ (by omega),
        (kchPeriodMod_p35 hx0 n).symm.trans hn⟩
    have hle : c ≤ k2 - k1 := by
      have h1 : (orbitMap (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap x0).ncard
          ≤ ((fun k : ℕ => (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0)
            '' (Set.Iio (k2 - k1))).ncard :=
        Set.ncard_le_ncard hsubOrb ((Set.finite_Iio (k2 - k1)).image
          (fun k : ℕ => (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0))
      have h2 := le_trans h1
        (Set.ncard_image_le (f := fun k : ℕ =>
          (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap^[k] x0) (s := Set.Iio (k2 - k1)))
      rw [show (Set.Iio (k2 - k1)).ncard = k2 - k1 from by simp] at h2
      rw [hcdef]
      exact h2
    omega
  have hwin : Set.InjOn (fun k : ℕ => (rhoNode1 FF)^[k] v) (Set.Iio c) := by
    intro k1 hk1 k2 hk2 heq
    rcases Nat.lt_trichotomy k1 k2 with hlt | heq2 | hgt
    · exact absurd heq (hkey k1 k2 hk1 hk2 hlt)
    · exact heq2
    · exact absurd heq.symm (hkey k2 k1 hk2 hk1 hgt)
  have hceq : Set.ncard V = c := by
    rw [← hstage, ← hfstOrb, Set.InjOn.ncard_image (kchFstInj_p35 hfan hEE2), hFF, hcdef]
  refine ⟨hcover v hv, hcover, hInjV, c, hc0, hretv, hceq, hwin⟩
namespace LandingKchTwin

/-- ρ² ≠ id（2-圈归谬：轨道两点化后 `ivs z` 落不进两点集）。 -/
private theorem kchNoTwoV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {z : V3} (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hz : z ∈ V) : rhoNode1 FF (rhoNode1 FF z) ≠ z := by
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfan
  have hfan : LocalFan V E FF := ⟨hF, x0, hx0, hFF, hdih, hEE2⟩
  have horb := (kchOrbitKit_p35 hfan hEE2 hz).2.1 z hz
  intro hcon
  have hfix : (rhoNode1 FF)^[2] z = z := hcon
  have hane : rhoNode1 FF z ≠ z := (kchCharLite_p35 hfan hEE2 hz).1
  have hmem2 : ∀ k : ℕ, (rhoNode1 FF)^[k] z ∈ ({z, rhoNode1 FF z} : Set V3) := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [kchPeriodMod_p35 hfix k, h]
      exact Set.mem_insert _ _
    · rw [kchPeriodMod_p35 hfix k, h]
      exact Set.mem_insert_of_mem _ rfl
  have hV2 : V = ({z, rhoNode1 FF z} : Set V3) := by
    ext y
    constructor
    · intro hy
      rw [← horb] at hy
      obtain ⟨k, hk⟩ := hy
      rw [← hk]
      exact hmem2 k
    · intro hy
      rw [← horb]
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  have hivs : ivsRhoNode1 FF z ∈ V := (lfVertKit_p35 hfan hEE2 hz).2.2.2.1
  have hEEz : EE_p3 z E = ({rhoNode1 FF z, ivsRhoNode1 FF z} : Set V3) :=
    (lfVertKit_p35 hfan hEE2 hz).2.2.2.2.1
  have hzivs : ivsRhoNode1 FF z ≠ z := by
    intro hzz
    have h1 : ({z, ivsRhoNode1 FF z} : Set V3) ∈ E := by
      show ivsRhoNode1 FF z ∈ EE_p3 z E
      rw [hEEz]
      exact Set.mem_insert_of_mem _ rfl
    rw [hzz] at h1
    exact absurd rfl (graph_ne_diag_p35 hF.2.1 h1)
  rw [hV2] at hivs
  have hne : rhoNode1 FF z ≠ ivsRhoNode1 FF z := (lfVertKit_p35 hfan hEE2 hz).2.2.2.2.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hivs
  rcases hivs with h | h
  · exact hzivs h
  · exact hne h.symm
end LandingKchTwin
open Kepler.Text.LandingKchTwin

/-- 首命中窗口：`v` 沿 ρ 前进首次到达 `w` 的步数 `m`（`0 < m < c`、窗口内
不提前命中、窗口单射）。 -/
private theorem kchWindow_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) :
    ∃ m : ℕ, 0 < m ∧ (rhoNode1 FF)^[m] v = w ∧
      (∀ k : ℕ, k < m → (rhoNode1 FF)^[k] v ≠ w) ∧
      Set.InjOn (fun k : ℕ => (rhoNode1 FF)^[k] v) (Set.Iio m) := by
  obtain ⟨-, hcover, -, c, hc0, hret, -, hwin⟩ := kchOrbitKit_p35 hfan hEE2 hv
  rw [← hcover v hv] at hw
  obtain ⟨k, hk⟩ := hw
  have hne : ∃ n : ℕ, (rhoNode1 FF)^[n] v = w := ⟨k, hk⟩
  set m := Nat.find hne with hmdef
  have hspec : (rhoNode1 FF)^[m] v = w := Nat.find_spec hne
  have hmin : ∀ n : ℕ, n < m → (rhoNode1 FF)^[n] v ≠ w := fun n hn =>
    Nat.find_min hne hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hspec
    exact hwv hspec
  have hmc : m < c := by
    by_contra hge
    have hcm : c ≤ m := le_of_not_gt hge
    have hmodlt : m % c < m := Nat.lt_of_lt_of_le (Nat.mod_lt m hc0) hcm
    have hminc : (rhoNode1 FF)^[m % c] v ≠ w := hmin _ hmodlt
    exact hminc ((kchPeriodMod_p35 hret m).symm.trans hspec)
  refine ⟨m, Nat.pos_of_ne_zero hm0, hspec, hmin, ?_⟩
  exact hwin.mono (fun k hk => lt_of_lt_of_le hk (le_of_lt hmc))

/-- 扇载体至少三顶点（HOL `CARD_VERTEX_GE_3_LOCAL_FAN` 的 2-正则扇形：
`EE u` 两点均落 `V \ {u}`，两点化矛盾）。 -/
private theorem cardVGe3_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    3 ≤ Set.ncard V := by
  obtain ⟨hfanL⟩ := hfan
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfanL
  have hfanL : LocalFan V E FF := ⟨hF, x0, hx0, hFF, hdih, hEE2⟩
  have hG : Kepler.Text.Fan.Graph E := hF.2.1
  have hvne : V.Nonempty := by
    have h1 : x0 ∈ Kepler.Text.Fan.dart1OfFan V E := by
      have hcoe : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3))
          = Kepler.Text.Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
      rw [← hcoe]
      exact Finset.mem_coe.mpr hx0
    exact ⟨x0.1, hF.1 (Set.mem_sUnion_of_mem (by simp) h1)⟩
  obtain ⟨u, huV⟩ := hvne
  have hfinV : V.Finite := by
    have hVimg : V = (fun d : V3 × V3 => d.1) '' FF := by
      ext z
      constructor
      · intro hz
        exact ⟨(z, rhoNode1 FF z), (lfVertKit_p35 hfanL hEE2 hz).1, rfl⟩
      · rintro ⟨d, hd, rfl⟩
        exact (kchDartInV_p35 hfanL hd).1
    have hfinFF : FF.Finite := by
      have hcoe : ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3))
          = Kepler.Text.Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
      have hsub : FF ⊆ ((Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3)) := by
        rw [hFF]
        exact orbitMap_subset_of_permutesOn
          (Kepler.Text.Fan.hypermapOfFan 0 V E hF).faceMap_permutes hx0
      exact Set.Finite.subset
        (Kepler.Text.Fan.hypermapOfFan 0 V E hF).darts.finite_toSet hsub
    rw [hVimg]
    exact hfinFF.image _
  have hru : rhoNode1 FF u ≠ u := (kchCharLite_p35 hfanL hEE2 huV).1
  have hruV : rhoNode1 FF u ∈ V := kchIterInV_p35 hfanL hEE2 huV 1
  have hivV : ivsRhoNode1 FF u ∈ V := (lfVertKit_p35 hfanL hEE2 huV).2.2.2.1
  have hivu : ivsRhoNode1 FF u ≠ u := by
    intro hcc
    have h1 : ({u, ivsRhoNode1 FF u} : Set V3) ∈ E := by
      show ivsRhoNode1 FF u ∈ EE_p3 u E
      rw [(lfVertKit_p35 hfanL hEE2 huV).2.2.2.2.1]
      exact Set.mem_insert_of_mem _ rfl
    rw [hcc] at h1
    exact absurd rfl (graph_ne_diag_p35 hG h1)
  have hvne2 : rhoNode1 FF u ≠ ivsRhoNode1 FF u :=
    (lfVertKit_p35 hfanL hEE2 huV).2.2.2.2.2
  have h2pt : 2 ≤ Set.ncard V := by
    have hpair : ({u, rhoNode1 FF u} : Set V3).ncard = 2 :=
      Set.ncard_eq_two.mpr ⟨u, rhoNode1 FF u, Ne.symm hru, rfl⟩
    have hsub : ({u, rhoNode1 FF u} : Set V3) ⊆ V := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · exact h ▸ huV
      · exact h ▸ hruV
    exact le_trans (le_of_eq hpair.symm) (Set.ncard_le_ncard hsub hfinV)
  rcases Nat.lt_trichotomy (Set.ncard V) 3 with h0 | h1 | h2
  · obtain ⟨a, b, hab, hV2⟩ :=
      Set.ncard_eq_two.mp (le_antisymm (Nat.le_of_lt_succ h0) h2pt)
    rw [hV2] at hruV hivV huV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hruV hivV huV
    rcases huV with hua | hub <;> rcases hruV with h5 | h6 <;> rcases hivV with h7 | h8
    · exact (hivu (h7.trans hua.symm)).elim
    · exact (hru (h5.trans hua.symm)).elim
    · exact (hivu (h7.trans hua.symm)).elim
    · exact (hvne2 (h6.trans h8.symm)).elim
    · exact (hvne2 (h5.trans h7.symm)).elim
    · exact (hivu (h8.trans hub.symm)).elim
    · exact (hru (h6.trans hub.symm)).elim
    · exact (hru (h6.trans hub.symm)).elim
  · exact le_of_eq h1.symm
  · exact le_of_lt h2

/-- 扇面普通 dart 的 ff 步：`ff (u, ρu) = (ρu, ρ²u)`（`dartOther` + `ffDart`
+ ρ² 无不动点）。 -/
private theorem kchFFstep_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : ∀ v ∈ V, ∃ w, ({v, w} : Set V3) ∈ E)
    {u : V3} (hu : u ∈ V) :
    ffOfHyp_p3 0 V E (u, rhoNode1 FF u)
      = (rhoNode1 FF u, rhoNode1 FF (rhoNode1 FF u)) := by
  have hd1 : (u, rhoNode1 FF u) ∈ FF := (lfVertKit_p35 hfan hEE2 hu).1
  have hdeq : dartsOfHyp_p3 E V = Kepler.Text.Fan.dart1OfFan V E :=
    dartsOfHypEqDart1_p35 hv
  have hdart : (u, rhoNode1 FF u) ∈ dartsOfHyp_p3 E V := by
    rw [hdeq]
    exact kchFFSubDart1_p35 hfan hd1
  have hruV : rhoNode1 FF u ∈ V := (kchDartInV_p35 hfan hd1).2
  have hmemEE : u ∈ EE_p3 (rhoNode1 FF u) E := by
    show ({rhoNode1 FF u, u} : Set V3) ∈ E
    rw [Set.pair_comm]
    exact kchDartInE_p35 hfan hd1
  rw [(lfVertKit_p35 hfan hEE2 hruV).2.2.2.2.1] at hmemEE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmemEE
  have huivs : ivsRhoNode1 FF (rhoNode1 FF u) = u := by
    rcases hmemEE with h | h
    · exact absurd h.symm (kchNoTwoV_p35 hfan hEE2 hu)
    · exact h.symm
  have hEE : EE_p3 (rhoNode1 FF u) E
      = ({u, rhoNode1 FF (rhoNode1 FF u)} : Set V3) := by
    rw [(lfVertKit_p35 hfan hEE2 hruV).2.2.2.2.1, huivs, Set.pair_comm _ _]
  rw [ffDart_p35 hdart hEE (kchNoTwoV_p35 hfan hEE2 hu)]

/-- 扇面 dart 的 face 即全 FF（HOL `face (HYP(0,V,E)) d = FF` 的 p35 形，
DETERMINE_FV 轨道刻画 + `kchFFstep` 环走）。 -/
private theorem faceAtFanDart_eq_FF_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : ∀ v ∈ V, ∃ w, ({v, w} : Set V3) ∈ E) (HS : Hypermap (V3 × V3))
    (hHS : IsHypE_p35 V E HS) {d : V3 × V3} (hd : d ∈ FF) :
    HS.face d = FF := by
  have huV : d.1 ∈ V := (kchDartInV_p35 hfan hd).1
  have hstep : ∀ k : ℕ, (ffOfHyp_p3 0 V E)^[k] d
      = ((rhoNode1 FF)^[k] d.1, (rhoNode1 FF)^[k + 1] d.1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_add, Function.iterate_zero, Function.iterate_zero,
        Function.iterate_one, kchRhoDet_p35 hfan hEE2 hd]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact kchFFstep_p35 hfan hEE2 hv
        (kchIterInV_p35 hfan hEE2 (kchDartInV_p35 hfan hd).1 k)
  rw [DETERMINE_FV_p35 HS hHS d]
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, hk⟩
    rw [hstep k] at hk
    rw [← hk, Function.iterate_succ_apply']
    exact (lfVertKit_p35 hfan hEE2
      (kchIterInV_p35 hfan hEE2 (kchDartInV_p35 hfan hd).1 k)).1

  · intro hy
    have horb := (kchOrbitKit_p35 hfan hEE2 huV).1
    have hu : y.1 ∈ rhoOrbit_p35 (rhoNode1 FF) d.1 := by
      rw [horb]
      exact (kchDartInV_p35 hfan hy).1
    obtain ⟨k, hk⟩ := hu
    refine ⟨k, ?_⟩
    rw [hstep k, hk, Function.iterate_succ_apply', hk, kchRhoDet_p35 hfan hEE2 hy]

/-- Combined ray-scale + axis-shift invariance of `AzimSpec`: the azimuth at
vertex `v` about the axis `v → w` only sees the projection of the target
point onto the plane orthogonal to the axis, so moving the target to
`v + c • (w2 - v) + t • (w - v)` with `0 < c` leaves it unchanged. -/
theorem azimSpec_rayShift_p35 {v w w1 w2 : V3} {θ c t : ℝ}
    (hwv : w ≠ v) (hc : 0 < c) (h : AzimSpec v w w1 w2 θ) :
    AzimSpec v w w1 (v + c • (w2 - v) + t • (w - v)) θ := by
  obtain ⟨hb0, hb1, hh1, hh2, hframes⟩ := h
  refine ⟨hb0, hb1, hh1, c * hh2 + t, ?_⟩
  intro e1 e2 e3 hon hax _
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hwv
  refine ⟨ψ, r1, c * r2, hrep1, ?_, hr1, mul_pos hc hr2⟩
  have hpt : v + c • (w2 - v) + t • (w - v) - v = c • (w2 - v) + t • (w - v) := by
    rw [add_assoc, add_sub_cancel_left]
  rw [hpt, hrep2]
  module

/-- Combined ray-scale + axis-shift invariance of node collinearity. -/
private theorem collinear3_rayShift_p35 {v w w2 : V3} {c t : ℝ}
    (hwv : w ≠ v) (hc : c ≠ 0) :
    Collinear3 v w w2 ↔ Collinear3 v w (v + c • (w2 - v) + t • (w - v)) := by
  have hpt : v + c • (w2 - v) + t • (w - v) - v = c • (w2 - v) + t • (w - v) := by
    rw [add_assoc, add_sub_cancel_left]
  have hiff1 := collinear3_iff_smul (v := v) (w := w) (w1 := w2) hwv
  have hiff2 := collinear3_iff_smul (v := v) (w := w)
    (w1 := v + c • (w2 - v) + t • (w - v)) hwv
  rw [hiff1, hiff2]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨c * s + t, ?_⟩
    rw [hpt, hs, smul_smul, ← add_smul]
  · rintro ⟨s, hs⟩
    rw [hpt] at hs
    -- hs : c • (w2 - v) + t • (w - v) = s • (w - v)
    have h4 : c • (w2 - v) = (s - t) • (w - v) := by
      have h5 : c • (w2 - v) + t • (w - v) - t • (w - v) = (s - t) • (w - v) := by
        rw [hs, ← sub_smul]
      rwa [add_sub_cancel_right] at h5
    -- the scalar witness is `(c:ℝ)⁻¹ * (s - t)`; the finish is a purely
    -- syntactic rewrite chain (no `congr 1`/`ring` ever touches a `V3`
    -- term: that smul-tree congr is the whnf loop cardff2-w1 burned on)
    refine ⟨(c:ℝ)⁻¹ * (s - t), ?_⟩
    rw [← smul_smul, ← h4, inv_smul_smul₀ hc]

/-- **R-b (one node)** — the sector placement of the diagonal endpoint at the
fan node `w`: `v` lies strictly inside the open azimuth sector from the fan
successor `rho w` to the fan predecessor `ivs w`.  Route: the strict
`wedge` membership of the diagonal midpoint (via `hsub` at the fan dart and
the strict two-neighbour wedge expansion) + the axis-projection invariance
of the azimuth and of node collinearity (the midpoint is the positive
ray-scale `2 • mid` of `v` up to the axis shift `-w`). -/
theorem diagPlace_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    ¬ Collinear3 0 w v ∧ 0 < azim 0 w (rhoNode1 FF w) v ∧
      azim 0 w (rhoNode1 FF w) v < azim 0 w (rhoNode1 FF w) (ivsRhoNode1 FF w) := by
  have h0V : (0:V3) ∉ V := hfan.1.2.2.2.1
  obtain ⟨hdart, _hpre, _hrhopre, _hivsV, hEEw, hne⟩ := lfVertKit_p35 hfan hEE2 hw
  have hwedge : wedgeInFanGt_p3 (w, rhoNode1 FF w) E
      = Kepler.Geom.wedge 0 w (rhoNode1 FF w) (ivsRhoNode1 FF w) :=
    wedgeInFanGt_two_p35 (d := (w, rhoNode1 FF w)) hEEw hne rfl
  have h0v : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have h0w : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  have hz1 : ((1:ℝ) - 1 / 2 - 1 / 2) = 0 := by norm_num
  have hmem : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ affGt ({0} : Set V3) {v, w} := by
    refine affGt_two_mem_p35 (v0 := 0) (v1 := v) (v2 := w) (c1 := 1/2) (c2 := 1/2)
      (by norm_num) (by norm_num) (by norm_num) ?_ h0v h0w hwv
    rw [hz1, zero_smul, zero_add]
  have hsub' : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ wedgeInFanGt_p3 (w, rhoNode1 FF w) E :=
    hsub _ hdart hmem
  obtain ⟨hncm, hposm, hltm⟩ := wedgeMem_p35 (by rw [← hwedge]; exact hsub')
  have hw0 : w ≠ (0:V3) := Ne.symm h0w
  -- the diagonal midpoint `mid = (1/2) v + (1/2) w` satisfies
  -- `v = 0 + 2 • (mid - 0) + -1 • (w - 0)`: one landed vector identity
  -- (each rewrite on its own line, then the `module` normalizer; nothing
  -- here ever rewrites inside an AzimSpec tree)
  have hshift : ((0:V3) + (2:ℝ) • ((((1:ℝ)/2)•v + ((1:ℝ)/2)•w) - (0:V3))
      + (-1:ℝ) • (w - (0:V3))) = v := by
    rw [zero_add]
    rw [sub_zero]
    rw [sub_zero]
    module
  have hciff : Collinear3 0 w (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ↔ Collinear3 0 w v := by
    have h := collinear3_rayShift_p35 (v := (0:V3)) (w := w)
      (w2 := (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)) (c := 2) (t := (-1:ℝ)) hw0 (by norm_num)
    rw [hshift] at h
    exact h
  have hncv : ¬ Collinear3 0 w v := fun hc => hncm (hciff.mpr hc)
  have h1 : ¬ Collinear3 0 w (rhoNode1 FF w) :=
    kchDartNonColl_p35 (d := (w, rhoNode1 FF w)) hfan hdart
  have h2 : ¬ Collinear3 0 w (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) := hncm
  obtain ⟨θ, hθ⟩ := azimSpec_exists (v := (0:V3)) (w := w) (w1 := rhoNode1 FF w)
    (w2 := (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)) h1 h2
  have haeq : azim 0 w (rhoNode1 FF w) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) = θ :=
    azim_eq_of_spec h1 h2 hθ
  have hrs := azimSpec_rayShift_p35 (v := (0:V3)) (w := w) (w1 := rhoNode1 FF w)
    (w2 := (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)) (θ := θ) (c := 2) (t := (-1:ℝ))
    hw0 (by norm_num) hθ
  rw [hshift] at hrs
  rw [← haeq] at hrs
  have haeqv : azim 0 w (rhoNode1 FF w) v
      = azim 0 w (rhoNode1 FF w) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) :=
    azim_eq_of_spec (v := (0:V3)) (w := w) (w1 := rhoNode1 FF w) (w2 := v) h1 hncv hrs
  exact ⟨hncv, by rw [haeqv]; exact hposm, by rw [haeqv]; exact hltm⟩

/-- The augmented neighbour set away from the two diagonal nodes. -/
theorem eeAugNe_p35 {E : Set (Set V3)} {v w u : V3}
    (huv : u ≠ v) (huw : u ≠ w) :
    EE_p3 u (E ∪ {{v, w}}) = EE_p3 u E := by
  ext z
  show ({u, z} : Set V3) ∈ E ∪ {{v, w}} ↔ ({u, z} : Set V3) ∈ E
  constructor
  · rintro (hz | hz)
    · exact hz
    · have h1 : u ∈ ({u, z} : Set V3) := Set.mem_insert_iff.mpr (Or.inl rfl)
      rw [hz] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h
      · exact absurd h huv
      · exact absurd h huw
  · exact Or.inl

/-- The augmented neighbour set at a diagonal node (the new partner prepends). -/
private theorem eeAugDiag_p35 {E : Set (Set V3)} {a u : V3} (hau : a ≠ u) :
    EE_p3 u (E ∪ {{a, u}}) = insert a (EE_p3 u E) := by
  ext z
  show ({u, z} : Set V3) ∈ E ∪ {{a, u}} ↔ z = a ∨ ({u, z} : Set V3) ∈ E
  have hkey : ({u, z} : Set V3) = ({a, u} : Set V3) ↔ z = a := by
    constructor
    · intro hc
      have h1 : z ∈ ({u, z} : Set V3) := by simp
      rw [hc] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h
      · exact h
      · rw [h] at hc
        have h2 : a ∈ ({a, u} : Set V3) := by simp
        rw [← hc] at h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
        rcases h2 with h3 | h3
        · exact absurd h3 hau
        · exact absurd h3 hau
    · intro hc
      rw [hc]
      exact Set.pair_comm u a
  constructor
  · rintro (hz | hz)
    · exact Or.inr hz
    · exact Or.inl (hkey.mp hz)
  · rintro (h | h)
    · rw [h]
      exact Or.inr (Set.mem_singleton_iff.mpr (Set.pair_comm u a))
    · exact Or.inl h

/-- The three-neighbour set at the diagonal node `w`. -/
theorem eeAugThree_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hw : w ∈ V) (hvw : v ≠ w)
    (hvrw : v ≠ rhoNode1 FF w) (hviw : v ≠ ivsRhoNode1 FF w) :
    EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} := by
  have hEEw : EE_p3 w E = {rhoNode1 FF w, ivsRhoNode1 FF w} :=
    (lfVertKit_p35 hfan hEE2 hw).2.2.2.2.1
  have haug : EE_p3 w (E ∪ {{v, w}}) = insert v (EE_p3 w E) :=
    eeAugDiag_p35 (a := v) (u := w) hvw
  rw [haug, hEEw]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Edge-set membership read off a fan dart. -/
private theorem dartEdge_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) {a b : V3} (hab : (a, b) ∈ FF) : ({a, b} : Set V3) ∈ E :=
  kchDartInE_p35 hfan hab

/-- Non-collinearity of `{0, b, a}` from the fan dart `(a, b)` (the swap of
`kchDartNonColl_p35`). -/
theorem dartNonColl2_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) {a b : V3} (hab : (a, b) ∈ FF) : ¬ Collinear3 0 b a := by
  intro hc
  have h2 : Collinear ℝ ({0, b, a} : Set V3) := hc
  have hset : ({0, b, a} : Set V3) = ({0, a, b} : Set V3) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at h2
  exact kchDartNonColl_p35 hfan hab h2

/-- **R-b (four wiring equations)** — with the diagonal off the edge set, the
carrier face steps at the two diagonal darts cross exactly as the
`FACE_MAP_*_p35` items dictate: entering a node along the fan cycle exits
through the diagonal, and entering through the diagonal exits to the fan
successor. -/
private theorem diagWire_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (v, w) = (w, rhoNode1 FF w) ∧
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (w, v) = (v, rhoNode1 FF v) ∧
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (ivsRhoNode1 FF v, v) = (v, w) ∧
    ffOfHyp_p3 0 V (E ∪ {{v, w}}) (ivsRhoNode1 FF w, w) = (w, v) := by
  have hE' : ((E ∪ {{v, w}}) : Set (Set V3)) = (E ∪ {{w, v}}) := by rw [Set.pair_comm]
  have hdarts : ∀ a b : V3, ({a, b} : Set V3) ∈ E ∪ {{v, w}} →
      (a, b) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
    intro a b hab
    refine Set.mem_union_left _ ?_
    show ({a, b} : Set V3) ∈ E ∪ {{v, w}}
    exact hab
  have hdiag' : ({w, v} : Set V3) ∉ E := by
    intro hc
    refine hdiag ?_
    rw [Set.pair_comm] at hc
    exact hc
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx z hz
    rw [Set.pair_comm] at hz
    exact hsub x hx hz
  -- edge-distinctness of the diagonal endpoint at each node
  have hvrw : v ≠ rhoNode1 FF w := by
    intro hc
    refine hdiag ?_
    rw [hc, Set.pair_comm]
    exact dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hw).1
  have hviw : v ≠ ivsRhoNode1 FF w := by
    intro hc
    refine hdiag ?_
    rw [hc]
    exact dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hw).2.1
  have hvrv : w ≠ rhoNode1 FF v := by
    intro hc
    refine hdiag' ?_
    rw [hc, Set.pair_comm]
    exact dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hv).1
  have hviv : w ≠ ivsRhoNode1 FF v := by
    intro hc
    refine hdiag' ?_
    rw [hc]
    exact dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hv).2.1
  -- the three-neighbour sets
  have hEEw3 : EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} :=
    eeAugThree_p35 hfan hEE2 hw hwv hvrw hviw
  have hEEv3 : EE_p3 v (E ∪ {{v, w}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w} := by
    rw [show ((E ∪ {{v, w}}) : Set (Set V3)) = (E ∪ {{w, v}}) from by rw [Set.pair_comm]]
    exact eeAugThree_p35 hfan hEE2 hv hwv.symm hvrv hviv
  -- the dart members
  have hdvw : (v, w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    hdarts v w (Set.mem_union_right _ (Set.mem_singleton_iff.mpr rfl))
  have hdwv : (w, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    hdarts w v (Set.mem_union_right _ (Set.mem_singleton_iff.mpr (Set.pair_comm w v)))
  have hdiv : (ivsRhoNode1 FF v, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    hdarts _ _ (Set.mem_union_left _ (dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hv).2.1))
  have hdiw : (ivsRhoNode1 FF w, w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    hdarts _ _ (Set.mem_union_left _ (dartEdge_p35 hfan (lfVertKit_p35 hfan hEE2 hw).2.1))
  -- land the two sector placements and the two per-node vert-kits once:
  -- the FACE_MAP items consume the three placement conjuncts separately
  -- (a full `diagPlace` conjunction never enters a FACE_MAP application,
  -- and no `by`-block inside a bullet ever runs against lemma metavars).
  have hkitv := lfVertKit_p35 hfan hEE2 hv
  have hkitw := lfVertKit_p35 hfan hEE2 hw
  obtain ⟨hncWv, hposW, hltW⟩ := diagPlace_p35 hfan hEE2 hv hw hwv hsub hdiag
  obtain ⟨hncVw, hposV, hltV⟩ := diagPlace_p35 hfan hEE2 hw hv hwv.symm hsub' hdiag'
  -- the `{{w, v}}`-convention members for the second/fourth FACE_MAP bullets
  -- (all three landed on closed goals, never against lemma metavars)
  have hdwv' : (w, v) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [← hE']; exact hdwv
  have hdiw' : (ivsRhoNode1 FF w, w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [← hE']; exact hdiw
  have hEEw3s : EE_p3 w (E ∪ {{w, v}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} := by
    rw [← hE']; exact hEEw3
  have hEEv3s : EE_p3 v (E ∪ {{w, v}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w} := by
    rw [← hE']; exact hEEv3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @FACE_MAP_SLICING_HYP_TRANS_POINT_p35 V E FF v w hwv hdvw hEEw3
      (kchDartNonColl_p35 (d := (w, rhoNode1 FF w)) hfan hkitw.1) (dartNonColl2_p35 hfan hkitw.2.1)
      (Ne.symm hkitw.2.2.2.2.2) hvrw hviw hncWv hposW hltW
  · rw [hE']
    exact @FACE_MAP_SLICING_HYP_TRANS_POINT_p35 V E FF w v hwv.symm hdwv' hEEv3s
      (kchDartNonColl_p35 (d := (v, rhoNode1 FF v)) hfan hkitv.1) (dartNonColl2_p35 hfan hkitv.2.1)
      (Ne.symm hkitv.2.2.2.2.2) hvrv hviv hncVw hposV hltV
  · exact @FACE_MAP_AT_TURNING_DART_p35 V E FF v w (ivsRhoNode1 FF v) hwv hdiv rfl hEEv3
      (kchDartNonColl_p35 (d := (v, rhoNode1 FF v)) hfan hkitv.1) (dartNonColl2_p35 hfan hkitv.2.1)
      (Ne.symm hkitv.2.2.2.2.2) hvrv hviv hncVw hposV hltV
  · rw [hE']
    exact @FACE_MAP_AT_TURNING_DART_p35 V E FF w v (ivsRhoNode1 FF w) hwv.symm hdiw' rfl hEEw3s
      (kchDartNonColl_p35 (d := (w, rhoNode1 FF w)) hfan hkitw.1) (dartNonColl2_p35 hfan hkitw.2.1)
      (Ne.symm hkitw.2.2.2.2.2) hvrw hviw hncWv hposW hltW

/-- **R-c** — the window walk-count: the face of the augmented carrier at the
fan dart `(v, rho v)` is the `m + 1`-dart walk `(v, rho v), (rho v, rho^2 v),
…, (ivs w, w), (w, v)` along the fan cycle to the turn at `w` and back
through the diagonal. -/
private theorem sliceFaceCount1_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hwire : ffOfHyp_p3 0 V (E ∪ {{v, w}}) (v, w) = (w, rhoNode1 FF w) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) (w, v) = (v, rhoNode1 FF v) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) (ivsRhoNode1 FF v, v) = (v, w) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) (ivsRhoNode1 FF w, w) = (w, v))
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS) :
    ∃ m : ℕ, 0 < m ∧ m < Set.ncard V ∧ (rhoNode1 FF)^[m] v = w ∧
      Set.ncard (HS.face (v, rhoNode1 FF v)) = m + 1 := by
  obtain ⟨hwx1, hwx2, hwx3, hwx4⟩ := hwire
  obtain ⟨_horr, _hcover, hinjV, c, hc0, hret, hcV, hwinC⟩ := kchOrbitKit_p35 hfan hEE2 hv
  obtain ⟨m, hm0, hmvw, hmin, hwinM⟩ := kchWindow_p35 hfan hEE2 hv hw hwv
  have hmc : m < c := by
    by_contra hge
    have hcm : c ≤ m := le_of_not_gt hge
    have hmodlt : m % c < m := Nat.lt_of_lt_of_le (Nat.mod_lt m hc0) hcm
    exact hmin (m % c) hmodlt ((kchPeriodMod_p35 hret m).symm.trans hmvw)
  rw [hcV]
  have hiterV : ∀ j : ℕ, (rhoNode1 FF)^[j] v ∈ V := kchIterInV_p35 hfan hEE2 hv
  have kitW := lfVertKit_p35 hfan hEE2 hw
  have hrhoIter : ∀ k : ℕ, rhoNode1 FF ((rhoNode1 FF)^[k] v) = (rhoNode1 FF)^[k + 1] v :=
    fun k => (Function.iterate_succ_apply' (rhoNode1 FF) k v).symm
  -- the fan predecessor of a window point
  have hivsPred : ∀ j : ℕ,
      ivsRhoNode1 FF ((rhoNode1 FF)^[j + 1] v) = (rhoNode1 FF)^[j] v := by
    intro j
    have huV : (rhoNode1 FF)^[j + 1] v ∈ V := hiterV (j + 1)
    have hk1 := (lfVertKit_p35 hfan hEE2 huV).2.2.1
    have hk2 : rhoNode1 FF ((rhoNode1 FF)^[j] v) = (rhoNode1 FF)^[j + 1] v :=
      hrhoIter j
    exact hinjV (lfVertKit_p35 hfan hEE2 huV).2.2.2.1 (hiterV j) (hk1.trans hk2.symm)
  -- the augmented step at an interior window dart
  have hnorm : ∀ j : ℕ, j + 2 ≤ m →
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 1] v)
        = ((rhoNode1 FF)^[j + 1] v, (rhoNode1 FF)^[j + 2] v) := by
    intro j hj
    have huV : (rhoNode1 FF)^[j + 1] v ∈ V := hiterV (j + 1)
    have huv : (rhoNode1 FF)^[j + 1] v ≠ v := by
      intro hc
      have : j + 1 = 0 :=
        hwinC (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hc0)
          (by simpa using hc)
      omega
    have huw : (rhoNode1 FF)^[j + 1] v ≠ w := fun hc => hmin (j + 1) (by omega) hc
    have hd : ((rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 1] v)
        ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
      refine Set.mem_union_left _ ?_
      show ({(rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 1] v} : Set V3) ∈ E ∪ {{v, w}}
      have hdFF : ((rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 1] v) ∈ FF := by
        have h1 := (lfVertKit_p35 hfan hEE2 (hiterV j)).1
        rwa [hrhoIter j] at h1
      exact Set.mem_union_left _ (dartEdge_p35 hfan hdFF)
    have hEEn : EE_p3 ((rhoNode1 FF)^[j + 1] v) (E ∪ {{v, w}})
        = EE_p3 ((rhoNode1 FF)^[j + 1] v) E :=
      eeAugNe_p35 (u := (rhoNode1 FF)^[j + 1] v) huv huw
    have hEE : EE_p3 ((rhoNode1 FF)^[j + 1] v) (E ∪ {{v, w}})
        = {(rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 2] v} := by
      rw [hEEn, (lfVertKit_p35 hfan hEE2 huV).2.2.2.2.1, hivsPred j, hrhoIter (j + 1),
        Set.pair_comm (a := (rhoNode1 FF)^[j + 2] v) (b := (rhoNode1 FF)^[j] v)]
    have hne2 : (rhoNode1 FF)^[j + 2] v ≠ (rhoNode1 FF)^[j] v := by
      have q1 : (rhoNode1 FF)^[j + 2] v = rhoNode1 FF ((rhoNode1 FF)^[j + 1] v) :=
        Function.iterate_succ_apply' (rhoNode1 FF) (j + 1) v
      have q2 : (rhoNode1 FF)^[j + 1] v = rhoNode1 FF ((rhoNode1 FF)^[j] v) :=
        Function.iterate_succ_apply' (rhoNode1 FF) j v
      rw [q1, q2]
      exact kchNoTwoV_p35 hfan hEE2 (hiterV j)
    exact ffDart_p35 hd hEE hne2
  -- the walk formula on the window
  have hwalk : ∀ k : ℕ, k ≤ m →
      (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k] (v, rhoNode1 FF v)
        = if k = m then (w, v) else ((rhoNode1 FF)^[k] v, (rhoNode1 FF)^[k + 1] v) := by
    intro k
    induction k with
    | zero =>
      rw [if_neg (by omega : ¬((0:ℕ) = m))]
      simp [Function.iterate_zero]
    | succ j ih =>
      intro hle
      rw [Function.iterate_succ_apply']
      rcases Nat.lt_or_ge (j + 1) m with hlt | hge
      · have hjltm : j < m := Nat.lt_of_succ_lt hlt
        have hjm : ¬(j = m) := Nat.ne_of_lt hjltm
        rw [ih (by omega), if_neg hjm, if_neg (Nat.ne_of_lt hlt), hnorm j (by omega)]
      · have hjm : j + 1 = m := Nat.le_antisymm hle hge
        have hpre : (rhoNode1 FF)^[j + 1] v = w := by rw [hjm]; exact hmvw
        have hturn : ffOfHyp_p3 0 V (E ∪ {{v, w}})
              ((rhoNode1 FF)^[j] v, (rhoNode1 FF)^[j + 1] v) = (w, v) := by
          have hivw : (rhoNode1 FF)^[j] v = ivsRhoNode1 FF w := by
            refine hinjV (hiterV j) kitW.2.2.2.1 ?_
            rw [hrhoIter j, hpre]
            exact (kitW.2.2.1).symm
          rw [hivw, hpre]
          exact hwx4
        rw [Function.iterate_succ_apply', ih (by omega),
          if_neg (by omega : ¬(j = m)), if_pos hjm, hturn]
  -- the walk returns after m + 1 steps
  have hper : (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[m + 1] (v, rhoNode1 FF v)
      = (v, rhoNode1 FF v) := by
    have h1 : (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[m] (v, rhoNode1 FF v) = (w, v) := by
      rw [hwalk m (Nat.le_refl m), if_pos rfl]
    rw [Function.iterate_succ_apply', h1, hwx2]
  -- the face is the window image
  have hfaceeq : HS.face (v, rhoNode1 FF v)
      = (fun k : ℕ => (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k] (v, rhoNode1 FF v))
        '' Set.Iio (m + 1) := by
    rw [DETERMINE_FV_p35 HS hHS (v, rhoNode1 FF v)]
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k % (m + 1), Nat.mod_lt k (by omega),
        (kchPeriodMod_p35 hper k).symm.trans hk⟩
    · rintro ⟨k, -, hk⟩
      exact ⟨k, hk⟩
  -- window injectivity
  have hwin : Set.InjOn
      (fun k : ℕ => (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k] (v, rhoNode1 FF v))
      (Set.Iio (m + 1)) := by
    intro k1 hk1 k2 hk2 heq
    have hb1 : k1 < m + 1 := hk1
    have hb2 : k2 < m + 1 := hk2
    have hf1 : ∀ k : ℕ, k < m →
        (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k] (v, rhoNode1 FF v)
          = ((rhoNode1 FF)^[k] v, (rhoNode1 FF)^[k + 1] v) := by
      intro k hk
      rw [hwalk k (by omega), if_neg (Nat.ne_of_lt hk)]
    have heq' : (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k1] (v, rhoNode1 FF v)
        = (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k2] (v, rhoNode1 FF v) := heq
    rcases Nat.lt_or_ge k2 m with h2m | h2m
    · rcases Nat.lt_or_ge k1 m with h1m | h1m
      · rw [hf1 k1 h1m, hf1 k2 h2m] at heq'
        exact hwinM (Set.mem_Iio.mpr h1m) (Set.mem_Iio.mpr h2m)
          (congrArg Prod.fst heq')
      · have hk1m : k1 = m := Nat.le_antisymm (Nat.le_of_lt_succ hb1) h1m
        rw [hk1m] at heq'
        rw [hwalk m (Nat.le_refl m), if_pos rfl] at heq'
        rw [hf1 k2 h2m] at heq'
        exact False.elim (absurd (congrArg Prod.fst heq').symm (hmin k2 h2m))
    · have hk2m : k2 = m := Nat.le_antisymm (Nat.le_of_lt_succ hb2) h2m
      rw [hk2m] at heq'
      rcases Nat.lt_or_ge k1 m with h1m | h1m
      · rw [hf1 k1 h1m] at heq'
        rw [hwalk m (Nat.le_refl m), if_pos rfl] at heq'
        exact False.elim (absurd (congrArg Prod.fst heq') (hmin k1 h1m))
      · exact (Nat.le_antisymm (Nat.le_of_lt_succ hb1) h1m).trans hk2m.symm
  refine ⟨m, hm0, hmc, hmvw, ?_⟩
  rw [hfaceeq, Set.InjOn.ncard_image hwin]
  rw [show (Set.Iio (m + 1)).ncard = m + 1 from by simp]

/-- **R-c total assembly, EQ root (conditional master)** — every hypothesis
is a root hypothesis except `hEE2` (the R-a residual) and `hdiag` (the
R-e residual: the slicing premise `hsub` must first exclude the diagonal
from the edge set — with `{v, w} ∈ E` the EQ conclusion degenerates to
`Set.ncard V = 2 · Set.ncard V - 2`, which is false for `3 ≤ Set.ncard V`
(cardVGe3), so the diagonal-off-edge fact is a genuine input, not
bookkeeping; its supply from `hsub` is the sector-disjointness geometry
newly surfaced by cardff4-w1 when this branch was first compiled). -/
theorem cardFF_EQ_main_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
    (hfw : fw = HS.face (w, rhoNode1 FF w))
    (hdiag : ({v, w} : Set V3) ∉ E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Set.ncard FF = Set.ncard fv + Set.ncard fw - 2 := by
  subst hfv
  subst hfw
  -- the proper-diagonal route: the window walk-count
  have hfanL : LocalFan V E FF := hfan.1
  have hdiag' : ({w, v} : Set V3) ∉ E := by
    intro hc
    refine hdiag ?_
    rw [Set.pair_comm] at hc
    exact hc
  have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx z hz
    rw [Set.pair_comm] at hz
    exact hsub x hx hz
  have hwire := diagWire_p35 hfanL hEE2 hv hw hwv hsub hdiag
  obtain ⟨m, hm0, hmc, hmvw, hcntv⟩ :=
    sliceFaceCount1_p35 hfanL hEE2 hv hw hwv hwire HS hHS
  have hHS' : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [Set.pair_comm]; exact hHS
  have hwire' : ffOfHyp_p3 0 V (E ∪ {{w, v}}) (w, v) = (v, rhoNode1 FF v) ∧
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) (v, w) = (w, rhoNode1 FF w) ∧
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) (ivsRhoNode1 FF w, w) = (w, v) ∧
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) (ivsRhoNode1 FF v, v) = (v, w) := by
    have hE' : ((E ∪ {{w, v}}) : Set (Set V3)) = (E ∪ {{v, w}}) := by
      rw [Set.pair_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hE']
      exact hwire.2.1
    · rw [hE']
      exact hwire.1
    · rw [hE']
      exact hwire.2.2.2
    · rw [hE']
      exact hwire.2.2.1
  obtain ⟨m', hm0', hm'c, hm'w, hcntw⟩ :=
    sliceFaceCount1_p35 hfanL hEE2 hw hv hwv.symm hwire' HS hHS'
  obtain ⟨-, -, -, c, hc0, hret, hcV, hwinC⟩ := kchOrbitKit_p35 hfanL hEE2 hv
  -- the two windows compose to one full return period
  have hmv : (rhoNode1 FF)^[m + m'] v = v := by
    rw [Nat.add_comm, Function.iterate_add_apply, hmvw, hm'w]
  have heq0 : (rhoNode1 FF)^[((m + m') % c)] v = (rhoNode1 FF)^[0] v := by
    rw [← kchPeriodMod_p35 hret (m + m')]
    exact hmv
  have hmod : (m + m') % c = 0 :=
    hwinC (Set.mem_Iio.mpr (Nat.mod_lt _ hc0)) (Set.mem_Iio.mpr hc0) heq0
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hlt2 : m + m' < 2 * c := by omega
  have hsum : m + m' = c := by
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · have hk0' : k = 0 := by omega
      subst hk0'
      omega
    · rcases Nat.lt_or_ge k 2 with hk1' | hk2
      · have hk1'' : k = 1 := by omega
        subst hk1''
        omega
      · exfalso
        have h2c : c * 2 ≤ c * k := Nat.mul_le_mul_left c hk2
        omega
  have heq : Set.ncard FF = Set.ncard V := cardFF_V_p35 hfanL hEE2
  rw [heq, hcV, hcntv, hcntw]
  omega

/-- **R-c total assembly, LE_3 root (`hEE2`-conditional master)** — the only
non-root input beyond `hEE2`; its diagonal-is-edge branch is directly closed
by `cardVGe3_p35` (both slice faces are the whole fan face, and `3 ≤
Set.ncard V` is exactly the claim), so no `hdiag` premise is needed here. -/
theorem cardFF_LE3_main_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfv : fv = HS.face (v, rhoNode1 FF v))
    (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w))
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    3 ≤ Set.ncard fv ∧ 3 ≤ Set.ncard fw := by
  subst hfv
  subst hfw
  by_cases hdiag : ({v, w} : Set V3) ∈ E
  · have hun : ((E ∪ {{v, w}}) : Set (Set V3)) = E := by
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact h
        · rw [h]
          exact hdiag
      · exact Or.inl
    have hHS' : IsHypE_p35 V E HS := by rw [← hun]; exact hHS
    have hfanL : LocalFan V E FF := hfan.1
    have hfvFF : HS.face (v, rhoNode1 FF v) = FF :=
      faceAtFanDart_eq_FF_p35 hfanL hEE2 hedge HS hHS' (lfVertKit_p35 hfanL hEE2 hv).1
    have hfwFF : HS.face (w, rhoNode1 FF w) = FF :=
      faceAtFanDart_eq_FF_p35 hfanL hEE2 hedge HS hHS' (lfVertKit_p35 hfanL hEE2 hw).1
    rw [hfvFF, hfwFF]
    have heq : Set.ncard FF = Set.ncard V := cardFF_V_p35 hfanL hEE2
    rw [heq]
    exact ⟨cardVGe3_p35 hfan hEE2, cardVGe3_p35 hfan hEE2⟩
  · have hfanL : LocalFan V E FF := hfan.1
    have hdiag' : ({w, v} : Set V3) ∉ E := by
      intro hc
      refine hdiag ?_
      rw [Set.pair_comm] at hc
      exact hc
    have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
      intro x hx z hz
      rw [Set.pair_comm] at hz
      exact hsub x hx hz
    have hwire := diagWire_p35 hfanL hEE2 hv hw hwv hsub hdiag
    obtain ⟨m, hm0, hmc, hmvw, hcntv⟩ :=
      sliceFaceCount1_p35 hfanL hEE2 hv hw hwv hwire HS hHS
    have hHS' : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [Set.pair_comm]; exact hHS
    have hwire' : ffOfHyp_p3 0 V (E ∪ {{w, v}}) (w, v) = (v, rhoNode1 FF v) ∧
        ffOfHyp_p3 0 V (E ∪ {{w, v}}) (v, w) = (w, rhoNode1 FF w) ∧
        ffOfHyp_p3 0 V (E ∪ {{w, v}}) (ivsRhoNode1 FF w, w) = (w, v) ∧
        ffOfHyp_p3 0 V (E ∪ {{w, v}}) (ivsRhoNode1 FF v, v) = (v, w) := by
      have hE' : ((E ∪ {{w, v}}) : Set (Set V3)) = (E ∪ {{v, w}}) := by
        rw [Set.pair_comm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hE']
        exact hwire.2.1
      · rw [hE']
        exact hwire.1
      · rw [hE']
        exact hwire.2.2.2
      · rw [hE']
        exact hwire.2.2.1
    obtain ⟨m', hm0', _hm'c, hm'w, hcntw⟩ :=
      sliceFaceCount1_p35 hfanL hEE2 hw hv hwv.symm hwire' HS hHS'
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have h11 : m = 1 := by omega
        rw [h11] at hmvw
        have hr1 : rhoNode1 FF v = w := by
          simpa [Function.iterate_one] using hmvw
        exact absurd
          (by rw [← hr1]; exact dartEdge_p35 hfanL (lfVertKit_p35 hfanL hEE2 hv).1 :
            ({v, w} : Set V3) ∈ E) hdiag
      · exact h
    have hm'2 : 2 ≤ m' := by
      rcases Nat.lt_or_ge m' 2 with h | h
      · have h11 : m' = 1 := by omega
        rw [h11] at hm'w
        have hr1 : rhoNode1 FF w = v := by
          simpa [Function.iterate_one] using hm'w
        exact absurd
          (by rw [← hr1]; exact dartEdge_p35 hfanL (lfVertKit_p35 hfanL hEE2 hw).1 :
            ({w, v} : Set V3) ∈ E) hdiag'
      · exact h
    exact by rw [hcntv, hcntw]; exact ⟨Nat.succ_le_succ hm2, Nat.succ_le_succ hm'2⟩

end Kepler.Text
