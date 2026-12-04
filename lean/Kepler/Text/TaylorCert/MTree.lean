/-
Kepler.Text.TaylorCert.MTree — lane `ox-mtaylor-mono-glue-pilot-w1` (2026-12-04).

**The HOL `result_tree` checker layer, transplanted.**

`reference/flyspeck/formal_ineqs/verifier/certificate.hl` defines

```
type result_tree =
  | Result_pass of (int * bool)
  | Result_mono of mono_status list * result_tree
  | Result_glue of (int * bool * result_tree * result_tree)
  | Result_pass_ref of int
```

with the verification semantics of `verifier/m_verifier.hl:1242-1360`
(`rec_verify`): a tree node is verified *against a domain* and the recursion
restricts/splits the domain:

* `Result_pass`  — `f < 0` on the whole current box, either by the Taylor
  interval upper bound (`m_taylor_cell_pass`, `m_taylor.hl:285`) or, with
  `f0_flag`, by a raw interval (`m_taylor_cell_pass0`);
* `Result_mono`  — `mono_status` carries a variable `j` and `decr_flag`: if
  `∂_j f` has a definite sign on the box, the extreme value sits on the
  `j`-th face, so it suffices to verify the *face* subtree
  (`M_CELL_INCREASING_PASS_LEMMA` / `M_CELL_DECREASING_PASS_LEMMA`,
  `m_verifier.hl:605/672`, driven by `m_mono_pass_gen:1099`);
* `Result_glue`  — split the domain in two halves along axis `i`
  (`convex_flag = false`, `split_domain:1203`) and verify both, or with
  `convex_flag = true` use `∂²_jj f ≥ 0` and the two faces
  (`M_CELL_CONVEX_PASS_LEMMA:738`, `m_convex_pass:1181`);
* `Result_pass_ref` — reuse a previously verified pass theorem; a positive
  index is the same box, a negative one a *subdomain*
  (`m_cell_pass_subdomain`).

Our Lean leaves are already landed:

* pass  ≙ `tmCheckA` / `tmCheckA_sound` (`TaylorCert/Affine.lean:141`) — the
  `m_taylor_interval` affine + whole-box-Hessian check;
* mono  ≙ `checkCollapse` / `pos_of_collapse_check_lo/hi`
  (`TaylorSecond/NLI6/MVTCollapse.lean:339/349`) — the `dPB` derivative-sign
  face reduction;
* glue  ≙ this file (plain split; the convexity variant needs a `∂²_jj`
  sign channel and is *not* implemented here — see `MTREE-CARD.md`);
* ref   ≙ this file (`MTree.ref`, a subtree verified on a superset box,
  afterwards weakened pointwise).

The checker is data-only and the soundness theorem is

```
MTree.checkTree_sound :
  (∀ (B, d) ∈ t.dataList, ValidA f B d) → t.checkTree Bexp = true →
    ∀ x ∈ Bexp.toSet, 0 < f x
```

i.e. the `ValidA` family is the *trusted data channel* (HOL's `fs.taylor`
function spec), the checker verifies the arithmetic/structural conditions, and
`partial2` sign facts are never derived from point data.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Affine
import Kepler.Text.TaylorSecond.NLI6.MVTCollapse

namespace Kepler.Text.TaylorCert

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-! ## Box faces and half-splits -/

namespace Box

variable {n : Nat}

/-- The `i`-th **lower** face: both endpoints of coordinate `i` are `lo i`
(HOL's `restrict_domain n (i+1) true`). -/
def faceLo (B : Box n) (i : Fin n) : Box n :=
  ⟨B.lo, Function.update B.hi i (B.lo i)⟩

/-- The `i`-th **upper** face. -/
def faceHi (B : Box n) (i : Fin n) : Box n :=
  ⟨Function.update B.lo i (B.hi i), B.hi⟩

/-- The lower half `[lo, hi with i := mid]` (HOL `split_domain`, first child). -/
def halfLo (B : Box n) (i : Fin n) (mid : QR) : Box n :=
  ⟨B.lo, Function.update B.hi i mid⟩

/-- The upper half `[lo with i := mid, hi]`. -/
def halfHi (B : Box n) (i : Fin n) (mid : QR) : Box n :=
  ⟨Function.update B.lo i mid, B.hi⟩

/-- A box point on the lower face lies in the lower-face box. -/
theorem mem_faceLo {B : Box n} {i : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ B.toSet) (hi : x i = (B.lo i).toQ) : x ∈ (B.faceLo i).toSet := by
  intro k
  have h := hx k
  by_cases hk : k = i
  · subst hk
    simp only [faceLo, Function.update_apply]
    exact ⟨h.1, le_of_eq hi⟩
  · simp only [faceLo, Function.update_apply, if_neg hk]
    exact h

/-- A box point on the upper face lies in the upper-face box. -/
theorem mem_faceHi {B : Box n} {i : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ B.toSet) (hi : x i = (B.hi i).toQ) : x ∈ (B.faceHi i).toSet := by
  intro k
  have h := hx k
  by_cases hk : k = i
  · subst hk
    simp only [faceHi, Function.update_apply]
    exact ⟨le_of_eq hi.symm, h.2⟩
  · simp only [faceHi, Function.update_apply, if_neg hk]
    exact h

/-- A box point below the split lies in the lower half. -/
theorem mem_halfLo {B : Box n} {i : Fin n} {mid : QR} {x : Fin n → ℝ}
    (hx : x ∈ B.toSet) (hi : x i ≤ (mid).toQ) : x ∈ (B.halfLo i mid).toSet := by
  intro k
  have h := hx k
  by_cases hk : k = i
  · subst hk
    simp only [halfLo, Function.update_apply]
    exact ⟨h.1, hi⟩
  · simp only [halfLo, Function.update_apply, if_neg hk]
    exact h

/-- A box point above the split lies in the upper half. -/
theorem mem_halfHi {B : Box n} {i : Fin n} {mid : QR} {x : Fin n → ℝ}
    (hx : x ∈ B.toSet) (hi : (mid).toQ ≤ x i) : x ∈ (B.halfHi i mid).toSet := by
  intro k
  have h := hx k
  by_cases hk : k = i
  · subst hk
    simp only [halfHi, Function.update_apply]
    exact ⟨hi, h.2⟩
  · simp only [halfHi, Function.update_apply, if_neg hk]
    exact h

/-- Pointwise box containment as a `Bool` (HOL `SUBSET_INTERVAL_IMP`). -/
def le (Bsub B : Box n) : Bool :=
  (List.finRange n).all (fun i => (B.lo i).le (Bsub.lo i) && (Bsub.hi i).le (B.hi i))

theorem le_eq_true {Bsub B : Box n} :
    Bsub.le B = true ↔ ∀ i, (B.lo i).toQ ≤ (Bsub.lo i).toQ ∧ (Bsub.hi i).toQ ≤ (B.hi i).toQ := by
  simp only [le, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, toQ_le]
  constructor
  · intro h i; exact h i trivial
  · intro h i _; exact h i

theorem toSet_subset_of_le {Bsub B : Box n} (h : Bsub.le B = true) :
    Bsub.toSet ⊆ B.toSet := by
  intro x hx k
  have hk := (le_eq_true.mp h) k
  exact ⟨le_trans (by exact_mod_cast hk.1) (hx k).1,
    le_trans (hx k).2 (by exact_mod_cast hk.2)⟩

end Box

/-! ## The tree -/

/-- **The `result_tree` analogue.**  Every node carries the box it claims (the
checker verifies it against the box the path produces) and, for `pass`/`mono`,
the `m_taylor_interval` data at that box. -/
inductive MTree (n : Nat) where
  /-- `Result_pass`: `f > 0` on the whole carried box, by `tmCheckA`. -/
  | pass (B : Box n) (d : AffineData n)
  /-- `Result_mono`: `∂_j f` sign on the carried box pushes the minimum to the
  `j`-th face; the child is verified there. -/
  | mono (B : Box n) (d : AffineData n) (i : Fin n) (side : CollapseSide) (child : MTree n)
  /-- `Result_glue` (`convex_flag = false`): plain split at `mid`. -/
  | glue (B : Box n) (i : Fin n) (mid : QR) (l r : MTree n)
  /-- `Result_pass_ref` (subdomain form): the child is verified on the witness
  box `Bwit` and reused on every sub-box. -/
  | ref (Bwit : Box n) (child : MTree n)
  deriving Repr

namespace MTree

variable {n : Nat}

/-- The data pairs a tree carries (the `ValidA` obligations). -/
def dataList : MTree n → List (Box n × AffineData n)
  | .pass B d => [(B, d)]
  | .mono B d _ _ c => (B, d) :: c.dataList
  | .glue _ _ _ l r => l.dataList ++ r.dataList
  | .ref _ c => c.dataList

/-- HOL `verify_mono`'s data check: the box is centred, the width covers it,
and `∂_j f`'s enclosure is sign-definite (`checkCollapse`). -/
def monoCheck (B : Box n) (d : AffineData n) (i : Fin n) (side : CollapseSide) : Bool :=
  centerOk B d && widthOk B d && checkCollapse d.w (AffineData.toJet d) ⟨i, side⟩

/-- The split point lies in the coordinate interval. -/
def midOk (B : Box n) (i : Fin n) (mid : QR) : Bool :=
  (B.lo i).le mid && mid.le (B.hi i)

theorem midOk_eq_true {B : Box n} {i : Fin n} {mid : QR} :
    midOk B i mid = true ↔ (B.lo i).toQ ≤ mid.toQ ∧ mid.toQ ≤ (B.hi i).toQ := by
  simp only [midOk, Bool.and_eq_true, toQ_le]

/-- **The data-only checker**: walks the tree and verifies every node's carried
box against the box the path produces, plus the local data condition. -/
def checkTree : MTree n → Box n → Bool
  | .pass B d, Bexp => Bexp.le B && tmCheckA ⟨B, d⟩
  | .mono B d i side c, Bexp =>
      Bexp.le B && monoCheck B d i side && c.checkTree (match side with
        | .lo => B.faceLo i
        | .hi => B.faceHi i)
  | .glue B i mid l r, Bexp =>
      Bexp.le B && midOk B i mid && l.checkTree (B.halfLo i mid) && r.checkTree (B.halfHi i mid)
  | .ref Bwit c, Bexp => Bexp.le Bwit && c.checkTree Bwit

/-! ## The trusted-data carrier (`m_taylor_interval` at a box) -/

/-- The `HOL2JetN` carrier built from a `ValidA` witness (HOL
`m_taylor_interval`: `m_cell_domain` + `diff2c_domain` + `m_lin_approx` +
`second_bounded`). -/
def toHOL2 {n : Nat} {f : (Fin n → ℝ) → ℝ} {B : Box n} {d : AffineData n}
    (hV : ValidA f B d) (hc : d.cR ∈ B.toSet) :
    HOL2JetN B.toSet d.cR (fun i => (d.w i).toQ) f where
  v := d.fint.toQI
  g := fun i => (d.gint i).toQI
  e := fun i j _ => (d.Hint i j).toQI
  hc := hc
  diff2c := hV.diff2c
  v_mem := hV.f_mem
  g_mem := hV.g_mem
  e_mem := hV.h_mem

/-- The carrier's channels are the stored grid values. -/
theorem jetEqN_toJet {n : Nat} {f : (Fin n → ℝ) → ℝ} {B : Box n} {d : AffineData n}
    (hV : ValidA f B d) (hc : d.cR ∈ B.toSet) :
    JetEqN (toHOL2 hV hc) (AffineData.toJet d) :=
  ⟨rfl, fun i => rfl, fun i j => by
    unfold eLN AffineData.toJet Jet.eL
    by_cases h : j ≤ i
    · simp [toHOL2, h]
    · simp [toHOL2, h]⟩

/-- The width leaf: every box point is within the carried `w` of the centre
(HOL `m_cell_domain`'s radius condition, discharged by `widthOk`). -/
theorem width_le {n : Nat} {B : Box n} {d : AffineData n}
    (hW : widthOk B d = true) :
    ∀ x ∈ B.toSet, ∀ i, |x i - d.cR i| ≤ ((d.w i).toQ : ℝ) := by
  intro x hx i
  have hwidthQ := (widthOk_eq_true).mp hW
  have h1 := B.abs_sub_le_width d.c (x := x) hx i
  have h2 : (B.width d.c i).toQ ≤ (d.w i).toQ := (hwidthQ i).2
  have h3 : ((B.width d.c i).toQ : ℝ) ≤ ((d.w i).toQ : ℝ) := by exact_mod_cast h2
  exact le_trans h1 h3

/-! ## Soundness -/

/-- **`checkTree_sound`**: a passing tree plus the trusted data channel
(`ValidA` at every carried (box, data) pair) proves `f > 0` on the root box.
Each node type consumes the landed leaf theorem of its class:
`pass` → `tmCheckA_sound`; `mono` → `pos_of_collapse_check_lo/hi`;
`glue` → the half-cover lemmas; `ref` → pointwise weakening. -/
theorem checkTree_sound {n : Nat} {f : (Fin n → ℝ) → ℝ} :
    ∀ (t : MTree n) (Bexp : Box n),
      (∀ p ∈ t.dataList, ValidA f p.1 p.2) → t.checkTree Bexp = true →
        ∀ x ∈ Bexp.toSet, 0 < f x
  | .pass B d, Bexp, hV, hck => by
      simp only [checkTree, Bool.and_eq_true] at hck
      obtain ⟨hle, hpass⟩ := hck
      have hpos := tmCheckA_sound (hV (B, d) (by simp [dataList])) hpass
      intro x hx
      exact hpos x (Box.toSet_subset_of_le hle hx)
  | .mono B d i side c, Bexp, hV, hck => by
      simp only [checkTree, Bool.and_eq_true] at hck
      obtain ⟨⟨hle, hmc⟩, hchild⟩ := hck
      -- decode the mono data check
      unfold monoCheck at hmc
      simp only [Bool.and_eq_true] at hmc
      obtain ⟨⟨hcenter, hwidth⟩, hcoll⟩ := hmc
      have hcQ := (centerOk_eq_true).mp hcenter
      have hcB : d.cR ∈ B.toSet := AffineData.centerMem hcQ
      let J := toHOL2 (hV (B, d) (by simp [dataList])) hcB
      have ha : JetEqN J (AffineData.toJet d) := jetEqN_toJet _ _
      have hw := width_le (B := B) (d := d) hwidth
      -- the child's positivity on the face
      have hVc : ∀ p ∈ c.dataList, ValidA f p.1 p.2 :=
        fun p hp => hV p (by simp only [dataList]; exact List.mem_cons_of_mem _ hp)
      have hpos := checkTree_sound c _ hVc hchild
      cases side with
      | lo =>
          have hbox : ∀ x ∈ B.toSet, 0 < f x := by
            refine pos_of_collapse_check_lo (lo := fun k => (B.lo k).toQ)
              (hi := fun k => (B.hi k).toQ) (c := d.cR) (wQ := fun k => (d.w k).toQ)
              J hw ha (fun _ => rfl) hcoll ?_
            intro y hy hyi
            exact hpos y (Box.mem_faceLo hy hyi)
          intro x hx
          exact hbox x (Box.toSet_subset_of_le hle hx)
      | hi =>
          have hbox : ∀ x ∈ B.toSet, 0 < f x := by
            refine pos_of_collapse_check_hi (lo := fun k => (B.lo k).toQ)
              (hi := fun k => (B.hi k).toQ) (c := d.cR) (wQ := fun k => (d.w k).toQ)
              J hw ha (fun _ => rfl) hcoll ?_
            intro y hy hyi
            exact hpos y (Box.mem_faceHi hy hyi)
          intro x hx
          exact hbox x (Box.toSet_subset_of_le hle hx)
  | .glue B i mid l r, Bexp, hV, hck => by
      simp only [checkTree, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hle, hmid⟩, hcl⟩, hcr⟩ := hck
      have hmidQ := midOk_eq_true.mp hmid
      have hVl : ∀ p ∈ l.dataList, ValidA f p.1 p.2 :=
        fun p hp => hV p (by simp only [dataList, List.mem_append]; exact Or.inl hp)
      have hVr : ∀ p ∈ r.dataList, ValidA f p.1 p.2 :=
        fun p hp => hV p (by simp only [dataList, List.mem_append]; exact Or.inr hp)
      have hpl := checkTree_sound l _ hVl hcl
      have hpr := checkTree_sound r _ hVr hcr
      have hb := Box.toSet_subset_of_le hle
      intro x hx
      have hxB : x ∈ B.toSet := hb hx
      rcases le_total (x i) ((mid).toQ) with h | h
      · exact hpl x (Box.mem_halfLo hxB h)
      · exact hpr x (Box.mem_halfHi hxB h)
  | .ref Bwit c, Bexp, hV, hck => by
      simp only [checkTree, Bool.and_eq_true] at hck
      obtain ⟨hle, hchild⟩ := hck
      have hVc : ∀ p ∈ c.dataList, ValidA f p.1 p.2 := fun p hp => hV p (by simpa [dataList] using hp)
      have hpos := checkTree_sound c Bwit hVc hchild
      exact fun x hx => hpos x (Box.toSet_subset_of_le hle hx)

end MTree

/-! ## Axiom audit -/

#print axioms MTree.checkTree_sound

end Kepler.Text.TaylorCert
