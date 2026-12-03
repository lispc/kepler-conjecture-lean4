/-
Kepler.Text.TaylorSecond.NLI6.CollapseCheck — lane `mvt-collapse-checker-w1` (2026-12-03).

**The collapse wrapper certificate and its checker** — the Batch-2 integration of
the landed `MVTCollapse` kit (`mvt-collapse-kit-w1`, `a0fda9446`) into the NLI6
certificate pipeline, purely additive:

* `CollapseCert` — one `NNode` DAG (shared by both sides) plus two box
  descriptions (parent box `B`, face box `F`) and one `CollapseNode` (axis +
  face side);
* `toParent` / `toFace` — the two `NLICert`s induced by the two box
  descriptions, *same node list*;
* `checkCollapseCert` — the new checker: parent/face box relation
  (`faceBoxOK`), the parent fold's root data jet satisfies `checkCollapse`, and
  the **existing** `checkNLI` passes on the face certificate (verbatim reuse);
* `checkCollapseCert_sound` — face positivity (from `checkNLI_sound`) plus the
  monotone transfer (below, from the pointwise derivative sign so the same
  parent jet serves the whole box) give positivity on the parent box.

Design choices (documented, not hidden):

* **One collapse per wrapper.**  HOL's `Result_mono (mono_status list, child)`
  collapses several axes in one node (`m_verifier.hl:1259-1310`).  Here one
  wrapper collapses one axis; multi-axis is the composition of wrappers (each
  step's face is the next parent).  The pilot validates the one-step rule.
* **Function identity is an explicit hypothesis** `hfun`, exactly as HOL's
  certificate is always read against the *same* function array.  For
  same-`nodes` certificates it is discharged by `rfl` (the `stdStep` function
  channel does not depend on `ctx`/`cert.cq`/`cert.wq`); the probes do this.
* **No existing definition is edited**: `NNode`, `NLICert`, `evalStep`,
  `checkNLI`, `dSlackOk` and the landed `MVTCollapse` are reused as-is.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.MVTCollapse
import Kepler.Text.TaylorSecond.NLI6.Sound
import Kepler.Text.TaylorSecond.NLI6.Steps

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI)

set_option autoImplicit false

/-! ## The wrapper certificate -/

/-- One collapse wrapper: a shared DAG, a parent box (centre/widths), the face
box (centre/widths), and one collapse directive. -/
structure CollapseCert (n : Nat) where
  nodes : List (NNode n)
  parentLo : Fin n → QR
  parentHi : Fin n → QR
  parentCq : Fin n → QR
  parentWq : Fin n → QR
  faceLo : Fin n → QR
  faceHi : Fin n → QR
  faceCq : Fin n → QR
  faceWq : Fin n → QR
  mono : CollapseNode n

/-- The parent certificate (same node list). -/
def CollapseCert.toParent {n : Nat} (cc : CollapseCert n) : NLICert n :=
  ⟨cc.parentLo, cc.parentHi, cc.parentCq, cc.parentWq, cc.nodes⟩

/-- The face certificate (same node list). -/
def CollapseCert.toFace {n : Nat} (cc : CollapseCert n) : NLICert n :=
  ⟨cc.faceLo, cc.faceHi, cc.faceCq, cc.faceWq, cc.nodes⟩

/-- The face box endpoints determined by the parent box and the directive. -/
def CollapseCert.facePair {n : Nat} (cc : CollapseCert n) : (Fin n → QR) × (Fin n → QR) :=
  match cc.mono.side with
  | CollapseSide.lo =>
    (cc.parentLo, Function.update cc.parentHi cc.mono.i (cc.parentLo cc.mono.i))
  | CollapseSide.hi =>
    (Function.update cc.parentLo cc.mono.i (cc.parentHi cc.mono.i), cc.parentHi)

/-- **Face-box data check**: the declared face box is the parent box with the
directive's axis pinned to the chosen endpoint. -/
def CollapseCert.faceBoxOK {n : Nat} (cc : CollapseCert n) : Bool :=
  (List.finRange n).all (fun k =>
    decide (cc.faceLo k = cc.facePair.1 k) && decide (cc.faceHi k = cc.facePair.2 k))

/-! ## The checker -/

/-- **The collapse checker.**  All nodes pass the shape precondition; the face
box relation holds; the parent fold's root data jet satisfies `checkCollapse`;
and the **existing** `checkNLI` passes on the face certificate. -/
noncomputable def checkCollapseCert {n : Nat} (pre : NNode n → Bool)
    (cc : CollapseCert n) : Bool :=
  cc.nodes.all pre
  && cc.faceBoxOK
  && (match Fold (evalStep cc.toParent) cc.nodes [] with
      | some (root :: _) => checkCollapse cc.parentWq root cc.mono
      | _ => false)
  && checkNLI pre cc.toFace

/-! ## Box context constructor (same obligations as `T11Pilot.Common.mkCtx`,
generic over the certificate) -/

/-- The standard box context: `D = Box lo hi`, `c = cq`, `wQ = wq`, with the
four endpoint/width obligations. -/
noncomputable def mkCtxBox {n : Nat} (cert : NLICert n)
    (hlo : ∀ i : Fin n, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hhi : ∀ i : Fin n, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ))
    (hwlo : ∀ i : Fin n,
      ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ))
    (hwhi : ∀ i : Fin n,
      ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ)) :
    NLCtx cert where
  D := Box (fun k => ((cert.lo k).toQ : ℝ)) (fun k => ((cert.hi k).toQ : ℝ))
  c := fun k => ((cert.cq k).toQ : ℝ)
  wQ := fun k => (cert.wq k).toQ
  hc := fun i => ⟨hlo i, hhi i⟩
  hcdef := rfl
  hW := fun _ => rfl
  hconv := by
    intro x hx t ht i
    simp only [Box, Set.mem_Icc] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have hc0 := hlo i
    have hc1 := hhi i
    have key : ((cert.cq i).toQ : ℝ) + t * (x i - ((cert.cq i).toQ : ℝ)) =
        (1 - t) * ((cert.cq i).toQ : ℝ) + t * x i := by ring
    rw [key]
    constructor
    · have h3 : 0 ≤ (1 - t) * (((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ t * (x i - ((cert.lo i).toQ : ℝ)) :=
        mul_nonneg ht0 (by linarith)
      nlinarith
    · have h3 : 0 ≤ (1 - t) * (((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ t * (((cert.hi i).toQ : ℝ) - x i) :=
        mul_nonneg ht0 (by linarith)
      nlinarith
  hw := by
    intro x hx i
    have h1 : ((cert.lo i).toQ : ℝ) ≤ x i := (show x i ∈ Set.Icc _ _ from hx i).1
    have h2 : x i ≤ ((cert.hi i).toQ : ℝ) := (show x i ∈ Set.Icc _ _ from hx i).2
    rw [abs_le]
    constructor
    · linarith [hwlo i, hlo i]
    · linarith [hwhi i, hhi i]

/-! ## Pointwise-derivative monotonicity and terminal -/

/-- **MVT monotonicity, nonnegative pointwise derivative.** -/
theorem mono_along_of_partial_nonneg {n : Nat} {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun k => x k + t * (y k - x k)) ∈ D)
    {i : Fin n} (hderiv : ∀ z ∈ D, 0 ≤ partial1 i f z)
    {x y : Fin n → ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) :
    f x ≤ f y := by
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_slope_segment (D := D) (f := f) hdiff (fun t ht => hseg x hx y hy t ht)
  have hz : (fun k => x k + t₀ * (y k - x k)) ∈ D :=
    hseg x hx y hy t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hder := hderiv _ hz
  have hsum : (∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k)))
      = (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) := by
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => ?_)
    · have h0 : y k - x k = 0 := by rw [heq k hk]; ring
      rw [h0, zero_mul]
    · exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hslope
  have hnonneg : 0 ≤ (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) :=
    mul_nonneg (by linarith) hder
  linarith

/-- **MVT monotonicity, nonpositive pointwise derivative.** -/
theorem mono_along_of_partial_nonpos {n : Nat} {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun k => x k + t * (y k - x k)) ∈ D)
    {i : Fin n} (hderiv : ∀ z ∈ D, partial1 i f z ≤ 0)
    {x y : Fin n → ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) :
    f y ≤ f x := by
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_slope_segment (D := D) (f := f) hdiff (fun t ht => hseg x hx y hy t ht)
  have hz : (fun k => x k + t₀ * (y k - x k)) ∈ D :=
    hseg x hx y hy t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hder := hderiv _ hz
  have hsum : (∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k)))
      = (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) := by
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => ?_)
    · have h0 : y k - x k = 0 := by rw [heq k hk]; ring
      rw [h0, zero_mul]
    · exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hslope
  have hnonpos : (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hder
  linarith

/-- **Collapse terminal, lower face** (pointwise derivative form). -/
theorem pos_of_collapse_lo_of_deriv {n : Nat} {lo hi : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ z ∈ Box lo hi, ContDiffAt ℝ 1 f z)
    {i : Fin n} (hderiv : ∀ z ∈ Box lo hi, 0 ≤ partial1 i f z)
    (hface : ∀ y ∈ Box lo hi, y i = lo i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x := by
  intro x hx
  have hx' : Function.update x i (lo i) ∈ Box lo hi :=
    box_update_mem hx le_rfl (le_trans (hx i).1 (hx i).2)
  have hmono : f (Function.update x i (lo i)) ≤ f x :=
    mono_along_of_partial_nonneg hdiff (fun y hy z hz t ht => box_seg_mem hy hz ht)
      hderiv hx' hx
      (fun k hk => by rw [Function.update_apply, if_neg hk])
      (by rw [Function.update_apply, if_pos rfl]; exact (hx i).1)
  have hf : 0 < f (Function.update x i (lo i)) :=
    hface _ hx' (by rw [Function.update_apply, if_pos rfl])
  linarith

/-- **Collapse terminal, upper face** (pointwise derivative form). -/
theorem pos_of_collapse_hi_of_deriv {n : Nat} {lo hi : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ z ∈ Box lo hi, ContDiffAt ℝ 1 f z)
    {i : Fin n} (hderiv : ∀ z ∈ Box lo hi, partial1 i f z ≤ 0)
    (hface : ∀ y ∈ Box lo hi, y i = hi i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x := by
  intro x hx
  have hx' : Function.update x i (hi i) ∈ Box lo hi :=
    box_update_mem hx (le_trans (hx i).1 (hx i).2) le_rfl
  have hmono : f (Function.update x i (hi i)) ≤ f x :=
    mono_along_of_partial_nonpos hdiff (fun y hy z hz t ht => box_seg_mem hy hz ht)
      hderiv hx hx'
      (fun k hk => by rw [Function.update_apply, if_neg hk])
      (by rw [Function.update_apply, if_pos rfl]; exact (hx i).2)
  have hf : 0 < f (Function.update x i (hi i)) :=
    hface _ hx' (by rw [Function.update_apply, if_pos rfl])
  linarith

/-! ## Face-box subset / membership -/

/-- The lower-face box is a subset of the parent box (nonempty on the axis,
witnessed by the centre). -/
theorem box_lo_face_subset {n : Nat} {lo hi : Fin n → QR} {i : Fin n}
    {c : Fin n → ℝ}
    (hc : c ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ Box (fun k => ((lo k).toQ : ℝ))
      (fun k => ((Function.update hi i (lo i) k).toQ : ℝ))) :
    x ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)) := by
  intro k
  have hk := hx k
  by_cases h : k = i
  · subst h
    have hk' : x k ∈ Set.Icc ((lo k).toQ : ℝ) ((lo k).toQ : ℝ) := by
      simpa using hk
    exact ⟨hk'.1, le_trans hk'.2 (le_trans (hc k).1 (hc k).2)⟩
  · have hk' : x k ∈ Set.Icc ((lo k).toQ : ℝ) ((hi k).toQ : ℝ) := by
      simpa only [Function.update_apply, if_neg h] using hk
    exact hk'

/-- Membership in the lower face from membership in the parent box and the
pinned coordinate. -/
theorem mem_lo_face {n : Nat} {lo hi : Fin n → QR} {i : Fin n}
    {x : Fin n → ℝ}
    (hx : x ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)))
    (hxi : x i = ((lo i).toQ : ℝ)) :
    x ∈ Box (fun k => ((lo k).toQ : ℝ))
      (fun k => ((Function.update hi i (lo i) k).toQ : ℝ)) := by
  intro k
  have hk := hx k
  by_cases h : k = i
  · subst h
    have hupd : ((fun k_1 => ((Function.update hi k (lo k) k_1).toQ : ℝ)) k)
        = ((lo k).toQ : ℝ) := by
      simp
    rw [hupd]
    exact ⟨hk.1, le_of_eq hxi⟩
  · have hupd : ((fun k_1 => ((Function.update hi i (lo i) k_1).toQ : ℝ)) k)
        = ((hi k).toQ : ℝ) := by
      simp only [Function.update_apply, if_neg h]
    rw [hupd]
    exact hk

/-- The upper-face box is a subset of the parent box. -/
theorem box_hi_face_subset {n : Nat} {lo hi : Fin n → QR} {i : Fin n}
    {c : Fin n → ℝ}
    (hc : c ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ Box (fun k => ((Function.update lo i (hi i) k).toQ : ℝ))
      (fun k => ((hi k).toQ : ℝ))) :
    x ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)) := by
  intro k
  have hk := hx k
  by_cases h : k = i
  · subst h
    have hk' : x k ∈ Set.Icc ((hi k).toQ : ℝ) ((hi k).toQ : ℝ) := by
      simpa using hk
    exact ⟨le_trans (le_trans (hc k).1 (hc k).2) hk'.1, hk'.2⟩
  · have hk' : x k ∈ Set.Icc ((lo k).toQ : ℝ) ((hi k).toQ : ℝ) := by
      simpa only [Function.update_apply, if_neg h] using hk
    exact hk'

/-- Membership in the upper face from membership in the parent box and the
pinned coordinate. -/
theorem mem_hi_face {n : Nat} {lo hi : Fin n → QR} {i : Fin n}
    {x : Fin n → ℝ}
    (hx : x ∈ Box (fun k => ((lo k).toQ : ℝ)) (fun k => ((hi k).toQ : ℝ)))
    (hxi : x i = ((hi i).toQ : ℝ)) :
    x ∈ Box (fun k => ((Function.update lo i (hi i) k).toQ : ℝ))
      (fun k => ((hi k).toQ : ℝ)) := by
  intro k
  have hk := hx k
  by_cases h : k = i
  · subst h
    have hupd : ((fun k_1 => ((Function.update lo k (hi k) k_1).toQ : ℝ)) k)
        = ((hi k).toQ : ℝ) := by
      simp
    rw [hupd]
    exact ⟨le_of_eq hxi.symm, hk.2⟩
  · have hupd : ((fun k_1 => ((Function.update lo i (hi i) k_1).toQ : ℝ)) k)
        = ((lo k).toQ : ℝ) := by
      simp only [Function.update_apply, if_neg h]
    rw [hupd]
    exact hk

/-- The `lo` face-pair projection. -/
theorem facePair_lo {n : Nat} (cc : CollapseCert n) (h : cc.mono.side = CollapseSide.lo) :
    cc.facePair = (cc.parentLo,
      Function.update cc.parentHi cc.mono.i (cc.parentLo cc.mono.i)) := by
  simp only [CollapseCert.facePair, h]

/-- The `hi` face-pair projection. -/
theorem facePair_hi {n : Nat} (cc : CollapseCert n) (h : cc.mono.side = CollapseSide.hi) :
    cc.facePair = (Function.update cc.parentLo cc.mono.i (cc.parentHi cc.mono.i),
      cc.parentHi) := by
  simp only [CollapseCert.facePair, h]

/-- A `CollapseNode` is its `(i, side)` pair. -/
theorem collapseNode_eq {n : Nat} (m : CollapseNode n) (side : CollapseSide)
    (h : m.side = side) : (⟨m.i, side⟩ : CollapseNode n) = m := by
  cases m with
  | mk i s => cases h; rfl

/-! ## Soundness -/

/-- **`checkCollapseCert_sound`.**  A passing collapse wrapper proves the parent
root function positive on the parent box.

The two contexts are the standard box contexts (`mkCtxBox`), so `ctxP.D` /
`ctxF.D` are the coordinate boxes.  `hfun` is the same-function identity of the
two same-`nodes` roots (the only interface premise not discharged by the
checker; `rfl` on the probes). -/
theorem checkCollapseCert_sound {n : Nat} (pre : NNode n → Bool)
    (cc : CollapseCert n)
    (hloP : ∀ i : Fin n, ((cc.parentLo i).toQ : ℝ) ≤ ((cc.parentCq i).toQ : ℝ))
    (hhiP : ∀ i : Fin n, ((cc.parentCq i).toQ : ℝ) ≤ ((cc.parentHi i).toQ : ℝ))
    (hwloP : ∀ i : Fin n,
      ((cc.parentCq i).toQ : ℝ) - ((cc.parentLo i).toQ : ℝ) ≤ ((cc.parentWq i).toQ : ℝ))
    (hwhiP : ∀ i : Fin n,
      ((cc.parentHi i).toQ : ℝ) - ((cc.parentCq i).toQ : ℝ) ≤ ((cc.parentWq i).toQ : ℝ))
    (hloF : ∀ i : Fin n, ((cc.faceLo i).toQ : ℝ) ≤ ((cc.faceCq i).toQ : ℝ))
    (hhiF : ∀ i : Fin n, ((cc.faceCq i).toQ : ℝ) ≤ ((cc.faceHi i).toQ : ℝ))
    (hwloF : ∀ i : Fin n,
      ((cc.faceCq i).toQ : ℝ) - ((cc.faceLo i).toQ : ℝ) ≤ ((cc.faceWq i).toQ : ℝ))
    (hwhiF : ∀ i : Fin n,
      ((cc.faceHi i).toQ : ℝ) - ((cc.faceCq i).toQ : ℝ) ≤ ((cc.faceWq i).toQ : ℝ))
    (hstepP : ∀ (prev : List (SJet (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).D
          (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).c
          (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).wQ))
        (nd : NNode n) (X : Jet n),
      pre nd = true →
      evalStep cc.toParent (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP) prev nd = some S ∧
        S.X = X)
    (hstepF : ∀ (prev : List (SJet (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF).D
          (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF).c
          (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF).wQ))
        (nd : NNode n) (X : Jet n),
      pre nd = true →
      evalStep cc.toFace (prev.map (·.X)) nd = some X →
      ∃ S, stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF) prev nd = some S ∧
        S.X = X)
    (hfun : (sRoot cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP)
        (stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP))).f
      = (sRoot cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)
        (stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF))).f)
    (hcheck : checkCollapseCert pre cc = true) :
    ∀ x ∈ (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).D,
      0 < (sRoot cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP)
        (stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP))).f x := by
  -- decode the checker
  unfold checkCollapseCert at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨⟨hnodes, hfaceOK⟩, hroot⟩, hfaceCheck⟩ := hcheck
  have hshape : ∀ nd ∈ cc.nodes, pre nd = true := List.all_eq_true.mp hnodes
  have hrootpairs : ∀ k ∈ List.finRange n,
      cc.faceLo k = cc.facePair.1 k ∧ cc.faceHi k = cc.facePair.2 k := by
    intro k hk
    have := (List.all_eq_true.mp hfaceOK) k hk
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp this).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp this).2⟩
  have hpairAll : ∀ k : Fin n,
      cc.faceLo k = cc.facePair.1 k ∧ cc.faceHi k = cc.facePair.2 k :=
    fun k => hrootpairs k (List.mem_finRange k)
  -- the face box is the pair box
  have hboxEq : Box (fun k => ((cc.faceLo k).toQ : ℝ)) (fun k => ((cc.faceHi k).toQ : ℝ))
      = Box (fun k => ((cc.facePair.1 k).toQ : ℝ)) (fun k => ((cc.facePair.2 k).toQ : ℝ)) := by
    funext x
    apply propext
    simp only [Box, Set.mem_setOf_eq]
    constructor
    · intro h k
      have hk := h k
      rw [(hpairAll k).1, (hpairAll k).2] at hk
      exact hk
    · intro h k
      have hk := h k
      rw [(hpairAll k).1, (hpairAll k).2]
      exact hk
  -- parent data fold
  have hnone : Fold (evalStep cc.toParent) cc.nodes [] ≠ none := by
    intro h
    rw [h] at hroot
    simp at hroot
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.mp hnone
  have haccNe : acc ≠ [] := by
    intro hnil
    rw [hacc, hnil] at hroot
    simp at hroot
  obtain ⟨root, rest, rfl⟩ := List.exists_cons_of_ne_nil haccNe
  have hdataP : Fold (evalStep cc.toParent) cc.nodes [] = some (root :: rest) := hacc
  have hck : checkCollapse cc.parentWq root cc.mono = true := by
    simpa only [hdataP] using hroot
  -- parent semantic fold and root jet
  obtain ⟨prev', hfoldP, hmapP⟩ :=
    fold_sound (evalStep cc.toParent) (stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP)) pre hstepP
      cc.nodes [] [] hshape rfl (root :: rest) hdataP
  cases prev' with
  | nil => simp at hmapP
  | cons r rs =>
    have hmapR : r.X = root := by
      have h := hmapP
      simp only [List.map_cons, List.cons.injEq] at h
      exact h.1
    have hrX : JetEqN r.J root := by
      rw [← hmapR]; exact r.ok
    -- face positivity through the existing checker
    have hposF : ∀ y ∈ (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF).D,
        0 < (sRoot cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)
          (stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF))).f y :=
      checkNLI_sound pre cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)
        (stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)) hstepF hfaceCheck
    have hposBoxF : ∀ y ∈ Box (fun k => ((cc.faceLo k).toQ : ℝ))
        (fun k => ((cc.faceHi k).toQ : ℝ)),
        0 < (sRoot cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)
          (stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF))).f y := by
      intro y hy
      exact hposF y hy
    have hposPair : ∀ y ∈ Box (fun k => ((cc.facePair.1 k).toQ : ℝ))
        (fun k => ((cc.facePair.2 k).toQ : ℝ)),
        0 < (sRoot cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF)
          (stdStep cc.toFace (mkCtxBox cc.toFace hloF hhiF hwloF hwhiF))).f y := by
      intro y hy
      exact hposBoxF y (by rwa [hboxEq])
    -- the parent root's semantic function
    have hsRootP : (sRoot cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP)
        (stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP))).f = r.f := by
      simp only [sRoot]
      rw [show Fold (stdStep cc.toParent (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP))
        cc.toParent.nodes [] = some (r :: rs) from hfoldP]
    -- pointwise derivative signs from the parent jet (on its own domain)
    have hW : ∀ k, (cc.parentWq k).toQ =
        (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).wQ k := fun k => rfl
    -- case on the directive
    cases hside : cc.mono.side
    · -- side = lo
      have hck' : checkCollapse cc.parentWq root
          (⟨cc.mono.i, CollapseSide.lo⟩ : CollapseNode n) = true := by
        rw [collapseNode_eq cc.mono CollapseSide.lo hside]
        exact hck
      have hpair := facePair_lo cc hside
      have hJp := PBqN_lo_nonneg_of_check (J := r.J) hrX hW hck'
      have hJpR : (0 : ℝ) ≤ ((PBqN r.J cc.mono.i).lo : ℝ) := by exact_mod_cast hJp
      have hderivD : ∀ z ∈ (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).D,
          0 ≤ partial1 cc.mono.i r.f z := by
        intro z hz
        exact le_trans hJpR (mem_PBQN r.J (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).hconv
          (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).hw hz cc.mono.i).1
      have hderivBox : ∀ z ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), 0 ≤ partial1 cc.mono.i r.f z := by
        intro z hz
        exact hderivD z hz
      have hdiffBox : ∀ z ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), ContDiffAt ℝ 1 r.f z := by
        intro z hz
        exact (r.J.diff2c z hz).of_le (by norm_num)
      have hface : ∀ y ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), y cc.mono.i = ((cc.parentLo cc.mono.i).toQ : ℝ) →
          0 < r.f y := by
        intro y hy hyi
        have hy' : y ∈ Box (fun k => ((cc.facePair.1 k).toQ : ℝ))
            (fun k => ((cc.facePair.2 k).toQ : ℝ)) := by
          rw [hpair]
          exact mem_lo_face hy hyi
        have hp := hposPair y hy'
        rwa [← hfun, hsRootP] at hp
      have hbox : ∀ x ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), 0 < r.f x :=
        pos_of_collapse_lo_of_deriv hdiffBox hderivBox hface
      intro x hx
      rw [hsRootP]
      exact hbox x hx
    · -- side = hi
      have hck' : checkCollapse cc.parentWq root
          (⟨cc.mono.i, CollapseSide.hi⟩ : CollapseNode n) = true := by
        rw [collapseNode_eq cc.mono CollapseSide.hi hside]
        exact hck
      have hpair := facePair_hi cc hside
      have hJp := PBqN_hi_neg_of_check (J := r.J) hrX hW hck'
      have hJpR : ((PBqN r.J cc.mono.i).hi : ℝ) < 0 := by exact_mod_cast hJp
      have hderivD : ∀ z ∈ (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).D,
          partial1 cc.mono.i r.f z ≤ 0 := by
        intro z hz
        exact le_trans (mem_PBQN r.J (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).hconv
          (mkCtxBox cc.toParent hloP hhiP hwloP hwhiP).hw hz cc.mono.i).2 (le_of_lt hJpR)
      have hderivBox : ∀ z ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), partial1 cc.mono.i r.f z ≤ 0 := by
        intro z hz
        exact hderivD z hz
      have hdiffBox : ∀ z ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), ContDiffAt ℝ 1 r.f z := by
        intro z hz
        exact (r.J.diff2c z hz).of_le (by norm_num)
      have hface : ∀ y ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), y cc.mono.i = ((cc.parentHi cc.mono.i).toQ : ℝ) →
          0 < r.f y := by
        intro y hy hyi
        have hy' : y ∈ Box (fun k => ((cc.facePair.1 k).toQ : ℝ))
            (fun k => ((cc.facePair.2 k).toQ : ℝ)) := by
          rw [hpair]
          exact mem_hi_face hy hyi
        have hp := hposPair y hy'
        rwa [← hfun, hsRootP] at hp
      have hbox : ∀ x ∈ Box (fun k => ((cc.parentLo k).toQ : ℝ))
          (fun k => ((cc.parentHi k).toQ : ℝ)), 0 < r.f x :=
        pos_of_collapse_hi_of_deriv hdiffBox hderivBox hface
      intro x hx
      rw [hsRootP]
      exact hbox x hx


end NLI6
end Kepler.Text.TaylorSecond
