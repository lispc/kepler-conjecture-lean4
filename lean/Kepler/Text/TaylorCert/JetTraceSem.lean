/-
Kepler.Text.TaylorCert.JetTraceSem — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**Semantics and analytic bricks for the Jet-channel trace.**

* `jfn` / `jfnTag` : the function denoted by a node of the `NLI6.NNode` DAG
  (tag dispatch mirroring the kit's `evalStep`; children by absolute index);
  `jfnAll` folds it over the node list.
* `Encl B X F` : the interval triple `X` encloses the function `F` on the whole
  box, channel by channel, plus whole-box `C²`.
* coordinate partials of the constants/coordinates and of the unary ops
  `neg`, `inv`, `sqrt`, `arctan` (the exact second-order chain rules consumed
  by the local rules).

Everything here is standard three; no `axiom` / `sorry` / `admit` /
`native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.JetTrace
import Kepler.Text.TaylorSecond.Arithmetic

namespace Kepler.Text.TaylorCert
namespace JetTrace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)
open Filter
open scoped Topology

set_option autoImplicit false

/-- Functions on the box domain. -/
abbrev Fn (n : Nat) := (Fin n → ℝ) → ℝ

/-! ## Semantics of the node DAG -/

/-- Child lookup by absolute index (default: the zero function). -/
noncomputable def lk {n : Nat} (pre : List (Fn n)) (a : Nat) : Fn n :=
  pre[a]?.getD (fun _ => 0)

/-- Function of one node, tag-dispatched exactly like the kit's `evalStep`. -/
noncomputable def jfnTag {n : Nat} (pre : List (Fn n)) (tag a b : Nat) (p0 : QR) : Fn n :=
  match tag with
  | 0 => fun _ => (p0.toQ : ℝ)
  | 7 => fun _ => Real.pi
  | 1 => if h : a < n then fun x => x ⟨a, h⟩ else fun _ => 0
  | 2 => fun x => lk pre a x + lk pre b x
  | 3 => fun x => lk pre a x - lk pre b x
  | 4 => fun x => lk pre a x * lk pre b x
  | 5 => fun x => (lk pre a x)⁻¹
  | 6 => fun x => Real.sqrt (lk pre a x)
  | 10 => fun x => Real.arctan (lk pre a x)
  | _ => fun _ => 0

/-- Function of one node. -/
noncomputable def jfn {n : Nat} (pre : List (Fn n)) (nd : NNode n) : Fn n :=
  jfnTag pre nd.op nd.a nd.b nd.p0

@[simp] theorem jfn_const {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 0) :
    jfn pre nd = fun _ => (nd.p0.toQ : ℝ) := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_pi {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 7) :
    jfn pre nd = fun _ => Real.pi := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_coord {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 1) :
    jfn pre nd = if h' : nd.a < n then fun x => x ⟨nd.a, h'⟩ else fun _ => 0 := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_add {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 2) :
    jfn pre nd = fun x => lk pre nd.a x + lk pre nd.b x := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_sub {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 3) :
    jfn pre nd = fun x => lk pre nd.a x - lk pre nd.b x := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_mul {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 4) :
    jfn pre nd = fun x => lk pre nd.a x * lk pre nd.b x := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_inv {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 5) :
    jfn pre nd = fun x => (lk pre nd.a x)⁻¹ := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_sqrt {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 6) :
    jfn pre nd = fun x => Real.sqrt (lk pre nd.a x) := by
  simp only [jfn, jfnTag, h]

@[simp] theorem jfn_atan {n : Nat} {pre : List (Fn n)} {nd : NNode n} (h : nd.op = 10) :
    jfn pre nd = fun x => Real.arctan (lk pre nd.a x) := by
  simp only [jfn, jfnTag, h]

/-- The forward list of node functions. -/
noncomputable def jfnAll {n : Nat} (pre : List (Fn n)) : List (NNode n) → List (Fn n)
  | [] => pre
  | nd :: rest => jfnAll (pre ++ [jfn pre nd]) rest

/-! ## Whole-box enclosure predicate -/

/-- `X` encloses the jet of `F` on the whole box, channel by channel. -/
structure Encl {n : Nat} (B : Box n) (X : JetQI n) (F : Fn n) : Prop where
  v_mem : ∀ x ∈ B.toSet, X.v.toQI.mem (F x)
  g_mem : ∀ i, ∀ x ∈ B.toSet, (X.g i).toQI.mem (partial1 i F x)
  e_mem : ∀ i j (hij : j ≤ i), ∀ x ∈ B.toSet, (X.e i j).toQI.mem (partial2 j i F x)
  diff2c : ∀ x ∈ B.toSet, ContDiffAt ℝ 2 F x



/-! ## Coordinate partials: constants and coordinates -/

theorem partial1_const {n : Nat} (i : Fin n) (q : ℝ) (x : Fin n → ℝ) :
    partial1 i (fun _ => q) x = 0 := by
  unfold partial1
  rw [fderiv_const_apply]
  rfl

theorem partial2_const {n : Nat} (j i : Fin n) (q : ℝ) (x : Fin n → ℝ) :
    partial2 j i (fun _ => q) x = 0 := by
  unfold partial2
  have h : (fun y => partial1 i (fun _ => q) y) = fun _ => (0 : ℝ) := by
    funext y
    exact partial1_const i q y
  rw [h, fderiv_const_apply]
  rfl

theorem partial1_coord {n : Nat} (i m : Fin n) (x : Fin n → ℝ) :
    partial1 i (fun y => y m) x = if m = i then 1 else 0 := by
  unfold partial1
  have h := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) (i := m) x
  rw [h.fderiv]
  simp only [ContinuousLinearMap.proj_apply, coord, Pi.single_apply]

theorem partial2_coord {n : Nat} (j i m : Fin n) (x : Fin n → ℝ) :
    partial2 j i (fun y => y m) x = 0 := by
  unfold partial2
  have h : (fun y => partial1 i (fun z => z m) y) = fun _ => (if m = i then (1 : ℝ) else 0) := by
    funext y
    exact partial1_coord i m y
  rw [h, fderiv_const_apply]
  rfl

/-! ## Negation -/

theorem partial1_neg {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 1 F x) (i : Fin n) :
    partial1 i (fun y => -(F y)) x = -(partial1 i F x) := by
  have hfun : (fun y => -(F y)) = -F := by funext y; rfl
  unfold partial1
  rw [hfun, (hF.differentiableAt one_ne_zero).hasFDerivAt.neg.fderiv]
  rfl

theorem partial2_neg {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (j i : Fin n) :
    partial2 j i (fun y => -(F y)) x = -(partial2 j i F x) := by
  have he : (fun y => partial1 i (fun z => -(F z)) y) =ᶠ[𝓝 x]
      (fun y => -(partial1 i F y)) := by
    filter_upwards [hF.eventually (by norm_num)] with y hy
    exact partial1_neg (hy.of_le (by norm_num)) i
  have hfun : (fun y => -(partial1 i F y)) = -fun y => partial1 i F y := by funext y; rfl
  unfold partial2
  rw [he.fderiv_eq, hfun, (differentiableAt_partial1 hF i).hasFDerivAt.neg.fderiv]
  rfl

/-! ## Reciprocal -/

theorem deriv_deriv_inv {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = 2 * (t ^ 3)⁻¹ := by
  rw [deriv_inv']
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have h2 : HasDerivAt ((fun s : ℝ => s ^ 2)⁻¹) (-(2 * t ^ 1) / (t ^ 2) ^ 2) t :=
    h1.inv (pow_ne_zero 2 ht)
  have h3 : HasDerivAt (-(fun s : ℝ => s ^ 2)⁻¹) (-(-(2 * t ^ 1) / (t ^ 2) ^ 2)) t := h2.neg
  have h4 : (-(fun s : ℝ => s ^ 2)⁻¹) = (fun s : ℝ => -(s ^ 2)⁻¹) := rfl
  rw [h4] at h3
  rw [h3.deriv]
  simp only [pow_one]
  field_simp

theorem partial1_inv {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 1 F x)
    (hx : F x ≠ 0) (i : Fin n) :
    partial1 i (fun y => (F y)⁻¹) x = -((F x) ^ 2)⁻¹ * partial1 i F x := by
  have hu : ContDiffAt ℝ 1 (fun t : ℝ => t⁻¹) (F x) := by
    simpa using contDiffAt_inv (𝕜 := ℝ) (x := F x) hx (n := 1)
  have h := partial1_comp (u := fun t : ℝ => t⁻¹) (f := F) hu hF i
  rw [deriv_inv] at h
  exact h

theorem partial2_inv {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hx : F x ≠ 0) (j i : Fin n) :
    partial2 j i (fun y => (F y)⁻¹) x =
      (2 * ((F x) ^ 3)⁻¹ * partial1 j F x) * partial1 i F x
        + -((F x) ^ 2)⁻¹ * partial2 j i F x := by
  have hu : ContDiffAt ℝ 2 (fun t : ℝ => t⁻¹) (F x) := by
    simpa using contDiffAt_inv (𝕜 := ℝ) (x := F x) hx (n := 2)
  have h := partial2_comp (u := fun t : ℝ => t⁻¹) (f := F) hu hF j i
  rw [deriv_inv, deriv_deriv_inv hx] at h
  exact h

/-! ## Square root -/

theorem deriv_sqrt {t : ℝ} (ht : 0 < t) :
    deriv Real.sqrt t = (2 * Real.sqrt t)⁻¹ := by
  simpa only [one_div] using (Real.hasDerivAt_sqrt ht.ne').deriv

theorem deriv_deriv_sqrt {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -((2 * Real.sqrt t)⁻¹ * (2 * t)⁻¹) := by
  have he : (deriv Real.sqrt) =ᶠ[𝓝 t] (fun s => (2 * Real.sqrt s)⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_sqrt hs
  rw [he.deriv_eq]
  have hfun : (fun s : ℝ => (2 * Real.sqrt s)⁻¹) = (fun s : ℝ => 2 * Real.sqrt s)⁻¹ := by
    funext s; rfl
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s) (2 * Real.sqrt t)⁻¹ t := by
    simpa only [one_div] using Real.hasDerivAt_sqrt ht.ne'
  have h2 : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (2 * Real.sqrt t)⁻¹) t :=
    h1.const_mul 2
  have h3 := h2.inv (by positivity : (2 : ℝ) * Real.sqrt t ≠ 0)
  rw [h3.deriv]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hst : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  field_simp
  rw [hsq]

theorem partial1_sqrt {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 1 F x)
    (hx : 0 < F x) (i : Fin n) :
    partial1 i (fun y => Real.sqrt (F y)) x
      = (2 * Real.sqrt (F x))⁻¹ * partial1 i F x := by
  have hu : ContDiffAt ℝ 1 Real.sqrt (F x) := Real.contDiffAt_sqrt hx.ne'
  have h := partial1_comp (u := Real.sqrt) (f := F) hu hF i
  rw [deriv_sqrt hx] at h
  exact h

theorem partial2_sqrt {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (hx : 0 < F x) (j i : Fin n) :
    partial2 j i (fun y => Real.sqrt (F y)) x =
      (-((2 * Real.sqrt (F x))⁻¹ * (2 * F x)⁻¹) * partial1 j F x) * partial1 i F x
        + (2 * Real.sqrt (F x))⁻¹ * partial2 j i F x := by
  have hu : ContDiffAt ℝ 2 Real.sqrt (F x) := Real.contDiffAt_sqrt hx.ne'
  have h := partial2_comp (u := Real.sqrt) (f := F) hu hF j i
  rw [deriv_sqrt hx, deriv_deriv_sqrt hx] at h
  exact h

/-! ## Arctangent -/

theorem deriv_arctan' (t : ℝ) : deriv Real.arctan t = (1 + t ^ 2)⁻¹ :=
  (Real.hasDerivAt_arctan' t).deriv

theorem deriv_deriv_arctan (t : ℝ) :
    deriv (deriv Real.arctan) t = -2 * t / (1 + t ^ 2) ^ 2 := by
  have he : (deriv Real.arctan) = fun s => (1 + s ^ 2)⁻¹ := by
    funext s
    exact deriv_arctan' s
  rw [he]
  have hfun : (fun s : ℝ => (1 + s ^ 2)⁻¹) = (fun s : ℝ => 1 + s ^ 2)⁻¹ := by
    funext s; rfl
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t ^ 1) t :=
    (hasDerivAt_const (x := t) (c := (1 : ℝ))).add (hasDerivAt_pow 2 t)
  have h2 := h1.inv (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
  rw [h2.deriv]
  simp only [pow_one, add_zero]
  field_simp
  ring

theorem partial1_atan {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 1 F x)
    (i : Fin n) :
    partial1 i (fun y => Real.arctan (F y)) x
      = (1 + (F x) ^ 2)⁻¹ * partial1 i F x := by
  have hu : ContDiffAt ℝ 1 Real.arctan (F x) := Real.contDiff_arctan.contDiffAt
  have h := partial1_comp (u := Real.arctan) (f := F) hu hF i
  rw [deriv_arctan'] at h
  exact h

theorem partial2_atan {n : Nat} {F : Fn n} {x : Fin n → ℝ} (hF : ContDiffAt ℝ 2 F x)
    (j i : Fin n) :
    partial2 j i (fun y => Real.arctan (F y)) x =
      (-2 * F x / (1 + (F x) ^ 2) ^ 2 * partial1 j F x) * partial1 i F x
        + (1 + (F x) ^ 2)⁻¹ * partial2 j i F x := by
  have hu : ContDiffAt ℝ 2 Real.arctan (F x) := Real.contDiff_arctan.contDiffAt
  have h := partial2_comp (u := Real.arctan) (f := F) hu hF j i
  rw [deriv_arctan', deriv_deriv_arctan] at h
  exact h

#print axioms partial2_mul
#print axioms partial1_inv
#print axioms partial2_inv
#print axioms partial2_sqrt
#print axioms partial2_atan

end JetTrace
end Kepler.Text.TaylorCert
