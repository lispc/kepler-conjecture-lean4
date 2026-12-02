/-
Kepler.Text.TaylorCert.PackedJet — lane `taylor-cert-packed-checker-w1` (2026-12-02).

**The packed jet (`PJet`), the `dVB`/`dPB` inflation in packed arithmetic, and
the packed mirrors of the kit's `dMul`/`dInv` rules.**

`PJet n` is the same shape as the kit's `Jet n` (value, gradient, Hessian) with
`QI` replaced by `PQI`; `PJet.toJet` is the exact rational image (`toQR` with
`den = 2^S - 1`), so *data* is lossless and only *operations* round.

All containment lemmas are stated for a **packed child** `X` against the kit
rule evaluated on `X.toJet` (the exact image): this is exactly the shape the
checker needs, because the semantic side of the reduction reads the declared
hints through `toJet`.

`packJet` (outward packing of a whole `Jet`) is the delegation primitive for
the tags whose packed arithmetic is not mirrored (`6/8/9/10/11`:
`sqrt`/`matan`/`atan`), with immediate containment (`coversJet_packJet`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedOps

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorCert.S1Trace (coversJet)
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQI_roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg
   toQ_mul toQ_inv toQ_min toQ_max toQ_dZero dZero dOne dTwo dZeroI dHalf dInvOK dSqrtOK
   invFirst invSecond toQI_invFirst toQI_invSecond dSum2 dErr dInfl dVB dPB dAdd dSub dMul dInv
   toQ_dHalf toQ_dOne toQ_dTwo)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dSum2 dErr dInfl dVB dPB dMul dInv dAdd dSub dZeroJet)

set_option autoImplicit false

/-! ## Packed jets -/

/-- A packed jet: the kit's `Jet n` shape with dyadic-scaled channels. -/
structure PJet (n : Nat) where
  v : PQI
  g : Fin n → PQI
  e : Fin n → Fin n → PQI

namespace PJet

/-- The exact rational image (the same numbers the kit's rules see). -/
def toJet {n : Nat} (X : PJet n) : Jet n :=
  ⟨X.v.toQI, fun i => (X.g i).toQI, fun i j => (X.e i j).toQI⟩

/-- Canonical (symmetric) Hessian accessor, the packed mirror of `Jet.eL`. -/
def eL {n : Nat} (X : PJet n) (i j : Fin n) : PQI :=
  if _ : j ≤ i then X.e i j else X.e j i

theorem toJet_v_lo {n : Nat} (X : PJet n) : X.toJet.v.lo.toQ = X.v.lo.toQ := by
  simp only [PJet.toJet]; exact PQI.toQI_lo X.v

theorem toJet_v_hi {n : Nat} (X : PJet n) : X.toJet.v.hi.toQ = X.v.hi.toQ := by
  simp only [PJet.toJet]; exact PQI.toQI_hi X.v

theorem toJet_g_lo {n : Nat} (X : PJet n) (i : Fin n) :
    (X.toJet.g i).lo.toQ = (X.g i).lo.toQ := by
  simp only [PJet.toJet]; exact PQI.toQI_lo (X.g i)

theorem toJet_g_hi {n : Nat} (X : PJet n) (i : Fin n) :
    (X.toJet.g i).hi.toQ = (X.g i).hi.toQ := by
  simp only [PJet.toJet]; exact PQI.toQI_hi (X.g i)

theorem toJet_eL {n : Nat} (X : PJet n) (i j : Fin n) :
    X.toJet.eL i j = (X.eL i j).toQI := by
  unfold Jet.eL PJet.eL
  by_cases h : j ≤ i
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

end PJet

namespace PQI

/-- Packed containment (`Int`-only): `out.lo ≤ X.lo` and `X.hi ≤ out.hi`. -/
def pCovers (out X : PQI) : Bool := out.lo.le X.lo && X.hi.le out.hi

/-- Packed containment implies `QI` containment of the exact images. -/
theorem covers_toQI {out X : PQI} (h : pCovers out X = true) :
    covers out.toQI X.toQI = true := by
  rw [pCovers, Bool.and_eq_true] at h
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, PQI.toQI_lo, PQI.toQI_lo]
    exact (PInt.toQ_le _ _).mp h.1
  · rw [toQ_le, PQI.toQI_hi, PQI.toQI_hi]
    exact (PInt.toQ_le _ _).mp h.2

end PQI

/-- Channelwise `QI`-containment on packed hints (lower triangle of `e`). -/
def pCoversJet {n : Nat} (out X : PJet n) : Bool :=
  PQI.pCovers out.v X.v
    && (List.finRange n).all (fun i => PQI.pCovers (out.g i) (X.g i))
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => if j ≤ i then PQI.pCovers (out.e i j) (X.e i j) else true))

theorem pCoversJet_fst {n : Nat} {a b : PJet n} (h : pCoversJet a b = true) :
    PQI.pCovers a.v b.v = true := by
  unfold pCoversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

theorem pCoversJet_g {n : Nat} {a b : PJet n} (h : pCoversJet a b = true) (i : Fin n) :
    PQI.pCovers (a.g i) (b.g i) = true := by
  unfold pCoversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact (List.all_eq_true.mp h.1.2 i (List.mem_finRange i))

theorem pCoversJet_e {n : Nat} {a b : PJet n} (h : pCoversJet a b = true) (i j : Fin n)
    (hij : j ≤ i) : PQI.pCovers (a.e i j) (b.e i j) = true := by
  unfold pCoversJet at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rwa [if_pos hij] at h2

/-- Transport of the packed containment to the exact `Jet` images. -/
theorem coversJet_of_pCovers {n : Nat} {a b : PJet n} (h : pCoversJet a b = true) :
    coversJet a.toJet b.toJet = true := by
  unfold coversJet PJet.toJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨PQI.covers_toQI (pCoversJet_fst h), ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ => PQI.covers_toQI (pCoversJet_g h i)
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]; exact PQI.covers_toQI (pCoversJet_e h i j hij)
      · rw [if_neg hij]

/-! ## Well-formedness -/

/-- Packed interval validity. -/
def wfI (I : PQI) : Prop := I.lo.toQ ≤ I.hi.toQ

/-- Packed jet validity (every channel). -/
def wfP {n : Nat} (X : PJet n) : Prop :=
  wfI X.v ∧ (∀ i, wfI (X.g i)) ∧ (∀ i j, wfI (X.e i j))

/-- Validity of a jet's exact image. -/
structure wfJet {n : Nat} (X : Jet n) : Prop where
  v : X.v.lo.toQ ≤ X.v.hi.toQ
  g : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ
  e : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ

theorem wfI_toQI {P : PQI} (h : wfI P) : (P.toQI).lo.toQ ≤ (P.toQI).hi.toQ := by
  unfold wfI at h
  rwa [PQI.toQI_lo, PQI.toQI_hi]

theorem wfJet_toJet {n : Nat} (X : PJet n) (h : wfP X) : wfJet X.toJet where
  v := wfI_toQI h.1
  g := fun i => wfI_toQI (h.2.1 i)
  e := fun i j _ => wfI_toQI (h.2.2 i j)

/-- Packed jet validity as a decidable test (used by the checker). -/
def pjWfB {n : Nat} (X : PJet n) : Bool :=
  (X.v.lo.le X.v.hi) && (List.finRange n).all (fun i => (X.g i).lo.le (X.g i).hi)
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => (X.e i j).lo.le (X.e i j).hi))

theorem pjWfB_sound {n : Nat} {X : PJet n} (h : pjWfB X = true) : wfP X := by
  unfold pjWfB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact (PInt.toQ_le _ _).mp hv
  · intro i
    exact (PInt.toQ_le _ _).mp (List.all_eq_true.mp hg i (List.mem_finRange i))
  · intro i j
    exact (PInt.toQ_le _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp he i (List.mem_finRange i)) j
        (List.mem_finRange j))

/-! ## Packing an exact jet (delegation for `sqrt`/`matan`/`atan`) -/

/-- Packing a whole `QI` (outward). -/
def packQI (I : QI) : PQI := PQI.pack I

theorem pack_lo_cast (I : QI) : ((PQI.pack I).lo.n : ℚ) = ⌊I.lo.toQ * (pS : ℚ)⌋ := by
  have h := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor (I.lo.n * (pS : Int)) I.lo.d
  show ((Int.ediv (I.lo.n * (pS : Int)) ((I.lo.d : Int) + 1) : Int) : ℚ) = _
  rw [h]
  congr 1
  simp only [QR.toQ]
  push_cast
  ring

theorem pack_hi_cast (I : QI) : ((PQI.pack I).hi.n : ℚ) = ⌈I.hi.toQ * (pS : ℚ)⌉ := by
  have h := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor (-(I.hi.n * (pS : Int))) I.hi.d
  show ((-Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1) : Int) : ℚ) = _
  rw [show ((-Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1) : Int) : ℚ)
      = -((Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1) : Int) : ℚ) by
    push_cast; ring]
  rw [h]
  have hc : (↑(-(I.hi.n * (pS : Int))) : ℚ) / ((I.hi.d : ℚ) + 1)
      = -(I.hi.toQ * (pS : ℚ)) := by
    simp only [QR.toQ]; push_cast; ring
  rw [hc]
  rw [Int.floor_neg]
  congr 1
  simp only [QR.toQ]
  push_cast
  ring

theorem covers_packQI (I : QI) : covers (packQI I).toQI I = true := by
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, PQI.toQI_lo]
    simp only [packQI, PInt.toQ]
    rw [pack_lo_cast]
    rw [div_le_iff₀ pS_pos]
    have := Int.floor_le (I.lo.toQ * (pS : ℚ))
    linarith
  · rw [toQ_le, PQI.toQI_hi]
    simp only [packQI, PInt.toQ]
    rw [pack_hi_cast]
    rw [le_div_iff₀ pS_pos]
    have := Int.le_ceil (I.hi.toQ * (pS : ℚ))
    linarith

theorem covers_packQI_round {I : QI} : covers (packQI I).toQI (roundQI I) = true :=
  covers_roundQI_p (covers_packQI I)

/-- Packing a whole jet (each channel outward). -/
def packJet {n : Nat} (X : Jet n) : PJet n :=
  ⟨packQI X.v, fun i => packQI (X.g i), fun i j => packQI (X.e i j)⟩

theorem coversJet_packJet {n : Nat} (X : Jet n) : coversJet (packJet X).toJet X = true := by
  unfold coversJet PJet.toJet packJet
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨covers_packQI X.v, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun i _ => covers_packQI (X.g i)
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]; exact covers_packQI (X.e i j)
      · rw [if_neg hij]

/-! ## The packed inflation -/

/-- Packed `Σ_i w_i |g_i|` (all products rounded up). -/
def pSum2 {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i => acc.add ((w i).mulUp (PInt.iabsUp (X.g i)))) ⟨0⟩

/-- Packed `Σ_i Σ_j w_i w_j |e_ij|`. -/
def pErr {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i =>
    acc.add ((w i).mulUp ((List.finRange n).foldl
      (fun racc j => racc.add ((w j).mulUp (PInt.iabsUp (X.eL i j)))) ⟨0⟩))) ⟨0⟩

/-- Packed inflation `Σ w_i |g_i| + err/2`. -/
def pInfl {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (pSum2 w X).add ((pErr w X).halfUp)

/-- Packed box value `[v.lo − infl, v.hi + infl]`. -/
def pVB {n : Nat} (w : Fin n → PInt) (X : PJet n) : PQI :=
  ⟨X.v.lo.sub (pInfl w X), X.v.hi.add (pInfl w X)⟩

/-- Packed box partial `[g_i.lo − Σ_k w_k |e_ik|, g_i.hi + Σ_k w_k |e_ik|]`. -/
def pPB {n : Nat} (w : Fin n → PInt) (X : PJet n) (i : Fin n) : PQI :=
  let s : PInt := (List.finRange n).foldl
    (fun acc k => acc.add ((w k).mulUp (PInt.iabsUp (X.eL i k)))) ⟨0⟩
  ⟨(X.g i).lo.sub s, (X.g i).hi.add s⟩

/-- `iabsUp` is nonnegative for a valid interval. -/
theorem iabsUp_nonneg {I : PQI} (h : wfI I) : 0 ≤ (PInt.iabsUp I).toQ := by
  rw [PInt.toQ_iabsUp]
  by_cases hle : I.hi.n ≤ -I.lo.n
  · rw [if_pos hle]
    simp only [PInt.toQ]
    rw [← neg_div]
    apply div_nonneg _ (le_of_lt pS_pos)
    have h1 : (I.hi.n : ℚ) ≤ (-I.lo.n : ℚ) := by exact_mod_cast hle
    have h2 : (I.lo.n : ℚ) ≤ (I.hi.n : ℚ) := by
      unfold wfI at h
      simp only [PInt.toQ] at h
      exact (div_le_div_iff_of_pos_right pS_pos).mp h
    push_cast at h1 ⊢
    linarith
  · rw [if_neg hle]
    simp only [PInt.toQ]
    apply div_nonneg _ (le_of_lt pS_pos)
    have h2 : (I.lo.n : ℚ) ≤ (I.hi.n : ℚ) := by
      unfold wfI at h
      simp only [PInt.toQ] at h
      exact (div_le_div_iff_of_pos_right pS_pos).mp h
    have hi2 : I.lo.n ≤ I.hi.n := by exact_mod_cast h2
    have hlt : (-I.lo.n : Int) < I.hi.n := by omega
    have hpos : (0 : Int) < I.hi.n := by omega
    exact_mod_cast (le_of_lt hpos)

/-- `QI.iabs` is nonnegative for a valid interval. -/
theorem iabs_nonneg {I : QI} (h : I.lo.toQ ≤ I.hi.toQ) : 0 ≤ I.iabs.toQ := by
  rw [PInt.toQ_iabs_QI]
  rw [max_def]
  by_cases hle : I.hi.toQ ≤ -I.lo.toQ
  · rw [if_pos hle]; linarith
  · rw [if_neg hle]; linarith

/-! ## Containment: sum folds -/

theorem foldl_add_shift {α : Type} (l : List α) (h : α → ℚ) (x : ℚ) :
    l.foldl (fun s a => s + h a) x = x + l.foldl (fun s a => s + h a) 0 := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [ih (x + h a), ih (0 + h a)]
      ring

/-- Fold a `QR`-accumulator sum and read its value. -/
theorem foldl_QRadd_toQ {α : Type} (l : List α) (g : α → QR) (acc : QR) :
    (l.foldl (fun a x => QR.add a (g x)) acc).toQ
      = acc.toQ + l.foldl (fun s x => s + (g x).toQ) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [ih (QR.add acc (g a)), toQ_add]
      have hs := foldl_add_shift as (fun x => (g x).toQ) (0 + (g a).toQ)
      rw [hs]
      ring

/-- Fold a `PInt`-accumulator sum and read its value. -/
theorem foldl_padd_toQ {α : Type} (l : List α) (g : α → PInt) (acc : PInt) :
    (l.foldl (fun a x => a.add (g x)) acc).toQ
      = acc.toQ + l.foldl (fun s x => s + (g x).toQ) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [ih (acc.add (g a)), PInt.toQ_add]
      have hs := foldl_add_shift as (fun x => (g x).toQ) (0 + (g a).toQ)
      rw [hs]
      ring

theorem foldl_nonneg {α : Type} (l : List α) (f : α → ℚ)
    (h : ∀ a ∈ l, 0 ≤ f a) : ∀ x : ℚ, 0 ≤ x → 0 ≤ l.foldl (fun s a => s + f a) x := by
  induction l with
  | nil => intro x hx; simpa using hx
  | cons a as ih =>
      intro x hx
      simp only [List.foldl_cons]
      exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) (x + f a)
        (by linarith [h a List.mem_cons_self, hx])

theorem foldl_sum_le {α : Type} (l : List α) (f fp : α → ℚ)
    (h : ∀ a ∈ l, f a ≤ fp a) :
    l.foldl (fun acc a => acc + f a) 0 ≤ l.foldl (fun acc a => acc + fp a) 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [foldl_add_shift as f (0 + f a), foldl_add_shift as fp (0 + fp a)]
      have ha := h a List.mem_cons_self
      have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      linarith

theorem pSum2_le {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : ∀ i, wfI (X.g i)) :
    (NLI6.dSum2 w X.toJet).toQ ≤ (pSum2 w_p X).toQ := by
  have h : ∀ i ∈ List.finRange n,
      (QR.mul (w i) (X.toJet.g i).iabs).toQ
        ≤ ((w_p i).mulUp (PInt.iabsUp (X.g i))).toQ := by
    intro i _
    rw [toQ_mul]
    have hP : ((X.toJet.g i).iabs).toQ ≤ (PInt.iabsUp (X.g i)).toQ :=
      PInt.iabs_le_iabsUp (I := X.g i) (A := X.toJet.g i)
        (by rw [PJet.toJet_g_lo]) (by rw [PJet.toJet_g_hi])
    calc (w i).toQ * ((X.toJet.g i).iabs).toQ
        ≤ (w i).toQ * ((PInt.iabsUp (X.g i)).toQ) :=
          mul_le_mul_of_nonneg_left hP (hw i)
      _ = (w_p i).toQ * ((PInt.iabsUp (X.g i)).toQ) := by rw [hW i]
      _ ≤ ((w_p i).mulUp (PInt.iabsUp (X.g i))).toQ := PInt.toQ_mulUp _ _
  unfold NLI6.dSum2 pSum2
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa using foldl_sum_le (List.finRange n)
    (fun i => (QR.mul (w i) (X.toJet.g i).iabs).toQ)
    (fun i => ((w_p i).mulUp (PInt.iabsUp (X.g i))).toQ) h

/-- Packed partial sum `Σ_k w_k |e_ik|` (symmetric `eL` accessor). -/
def pPSum {n : Nat} (w : Fin n → PInt) (X : PJet n) (i : Fin n) : PInt :=
  (List.finRange n).foldl (fun acc k => acc.add ((w k).mulUp (PInt.iabsUp (X.eL i k)))) ⟨0⟩

theorem pPSum_le {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : ∀ i j, wfI (X.e i j)) (i : Fin n) :
    ((List.finRange n).foldl (fun acc k => QR.add acc (QR.mul (w k) ((X.toJet.eL i k).iabs)))
        dZero).toQ ≤ (pPSum w_p X i).toQ := by
  have h : ∀ k ∈ List.finRange n,
      (QR.mul (w k) ((X.toJet.eL i k).iabs)).toQ
        ≤ ((w_p k).mulUp (PInt.iabsUp (X.eL i k))).toQ := by
    intro k _
    rw [toQ_mul]
    have hP : ((X.toJet.eL i k).iabs).toQ ≤ (PInt.iabsUp (X.eL i k)).toQ := by
      rw [PJet.toJet_eL]
      exact PInt.iabs_le_iabsUp (I := X.eL i k) (A := (X.eL i k).toQI)
        (by rw [PQI.toQI_lo]) (by rw [PQI.toQI_hi])
    calc (w k).toQ * ((X.toJet.eL i k).iabs).toQ
        ≤ (w k).toQ * ((PInt.iabsUp (X.eL i k)).toQ) :=
          mul_le_mul_of_nonneg_left hP (hw k)
      _ = (w_p k).toQ * ((PInt.iabsUp (X.eL i k)).toQ) := by rw [hW k]
      _ ≤ ((w_p k).mulUp (PInt.iabsUp (X.eL i k))).toQ := PInt.toQ_mulUp _ _
  unfold pPSum
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa using foldl_sum_le (List.finRange n)
    (fun k => (QR.mul (w k) ((X.toJet.eL i k).iabs)).toQ)
    (fun k => ((w_p k).mulUp (PInt.iabsUp (X.eL i k))).toQ) h

theorem pErr_le {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : ∀ i j, wfI (X.e i j)) :
    (NLI6.dErr w X.toJet).toQ ≤ (pErr w_p X).toQ := by
  have h : ∀ i ∈ List.finRange n,
      (QR.mul (w i) ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero)).toQ
        ≤ ((w_p i).mulUp (pPSum w_p X i)).toQ := by
    intro i _
    rw [toQ_mul]
    have hle : ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero).toQ
        ≤ (pPSum w_p X i).toQ := pPSum_le w w_p X hW hw hX i
    calc (w i).toQ * ((List.finRange n).foldl
          (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero).toQ
        ≤ (w i).toQ * (pPSum w_p X i).toQ := mul_le_mul_of_nonneg_left hle (hw i)
      _ = (w_p i).toQ * (pPSum w_p X i).toQ := by rw [hW i]
      _ ≤ ((w_p i).mulUp (pPSum w_p X i)).toQ := PInt.toQ_mulUp _ _
  unfold NLI6.dErr pErr
  rw [foldl_QRadd_toQ _ _ dZero, foldl_padd_toQ _ _ ⟨0⟩]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((⟨0⟩ : PInt)).toQ = 0 from by simp [PInt.toQ]]
  simpa only [pPSum, zero_add] using foldl_sum_le (List.finRange n)
    (fun i => (QR.mul (w i) ((List.finRange n).foldl
      (fun racc j => QR.add racc (QR.mul (w j) ((X.toJet.eL i j).iabs))) dZero)).toQ)
    (fun i => ((w_p i).mulUp (pPSum w_p X i)).toQ) h

theorem pInfl_le {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : ∀ i j, wfI (X.e i j)) (hg : ∀ i, wfI (X.g i)) :
    (NLI6.dInfl w X.toJet).toQ ≤ (pInfl w_p X).toQ := by
  unfold NLI6.dInfl pInfl
  rw [toQ_add, PInt.toQ_add]
  have h1 := pSum2_le w w_p X hW hw hg
  have h2 : (NLI6.dErr w X.toJet).toQ / 2 ≤ ((pErr w_p X).halfUp).toQ := by
    have h := pErr_le w w_p X hW hw hX
    have h' : (NLI6.dErr w X.toJet).toQ / 2 ≤ (pErr w_p X).toQ / 2 := by linarith
    exact h'.trans (PInt.toQ_halfUp _)
  rw [toQ_mul, toQ_dHalf]
  linarith

/-- `pVB` low end in `toQ` form. -/
theorem pVB_lo_toQ {n : Nat} (w_p : Fin n → PInt) (X : PJet n) :
    (pVB w_p X).toQI.lo.toQ = X.v.lo.toQ - (pInfl w_p X).toQ := by
  simp only [pVB, PQI.toQI_lo, PInt.sub, PInt.toQ]
  push_cast
  ring

/-- `pVB` high end in `toQ` form. -/
theorem pVB_hi_toQ {n : Nat} (w_p : Fin n → PInt) (X : PJet n) :
    (pVB w_p X).toQI.hi.toQ = X.v.hi.toQ + (pInfl w_p X).toQ := by
  simp only [pVB, PQI.toQI_hi, PInt.add, PInt.toQ]
  push_cast
  ring

/-- `pPB` low end in `toQ` form. -/
theorem pPB_lo_toQ {n : Nat} (w_p : Fin n → PInt) (X : PJet n) (i : Fin n) :
    (pPB w_p X i).toQI.lo.toQ = (X.g i).lo.toQ - (pPSum w_p X i).toQ := by
  simp only [pPB, pPSum, PQI.toQI_lo, PInt.sub, PInt.toQ]
  push_cast
  ring

/-- `pPB` high end in `toQ` form. -/
theorem pPB_hi_toQ {n : Nat} (w_p : Fin n → PInt) (X : PJet n) (i : Fin n) :
    (pPB w_p X i).toQI.hi.toQ = (X.g i).hi.toQ + (pPSum w_p X i).toQ := by
  simp only [pPB, pPSum, PQI.toQI_hi, PInt.add, PInt.toQ]
  push_cast
  ring

/-- `dVB` low end in `toQ` form. -/
theorem dVB_lo_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (NLI6.dVB w X).lo.toQ = X.v.lo.toQ - (NLI6.dInfl w X).toQ := by
  simp only [NLI6.dVB, QInterval.lo, QI.toQI]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub]

/-- `dVB` high end in `toQ` form. -/
theorem dVB_hi_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) :
    (NLI6.dVB w X).hi.toQ = X.v.hi.toQ + (NLI6.dInfl w X).toQ := by
  simp only [NLI6.dVB, QInterval.hi, QI.toQI]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]

/-- `dPB` low end in `toQ` form. -/
theorem dPB_lo_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) (i : Fin n) :
    (NLI6.dPB w X i).lo.toQ
      = (X.g i).lo.toQ - ((List.finRange n).foldl
          (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero).toQ := by
  simp only [NLI6.dPB, QInterval.lo, QI.toQI]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub]

/-- `dPB` high end in `toQ` form. -/
theorem dPB_hi_toQ {n : Nat} (w : Fin n → QR) (X : Jet n) (i : Fin n) :
    (NLI6.dPB w X i).hi.toQ
      = (X.g i).hi.toQ + ((List.finRange n).foldl
          (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero).toQ := by
  simp only [NLI6.dPB, QInterval.hi, QI.toQI]
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_add]

/-- The packed box value contains the kit's `dVB`. -/
theorem covers_pVB {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfP X) :
    covers (pVB w_p X).toQI (NLI6.dVB w X.toJet) = true := by
  have h := pInfl_le w w_p X hW hw hX.2.2 hX.2.1
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, pVB_lo_toQ, dVB_lo_toQ, PJet.toJet_v_lo]
    linarith
  · rw [toQ_le, pVB_hi_toQ, dVB_hi_toQ, PJet.toJet_v_hi]
    linarith

/-- The packed partial box contains the kit's `dPB`. -/
theorem covers_pPB {n : Nat} (w : Fin n → QR) (w_p : Fin n → PInt) (X : PJet n)
    (hW : ∀ i, (w i).toQ = (w_p i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfP X) (i : Fin n) :
    covers (pPB w_p X i).toQI (NLI6.dPB w X.toJet i) = true := by
  have hs := pPSum_le w w_p X hW hw hX.2.2 i
  rw [covers, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [toQ_le, pPB_lo_toQ, dPB_lo_toQ, PJet.toJet_g_lo]
    linarith
  · rw [toQ_le, pPB_hi_toQ, dPB_hi_toQ, PJet.toJet_g_hi]
    linarith


/-- The kit's `dSum2` is nonnegative for nonnegative weights (needs `g` validity). -/
theorem dSum2_nonneg {n : Nat} (w : Fin n → QR) (X : Jet n) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ) : 0 ≤ (NLI6.dSum2 w X).toQ := by
  unfold NLI6.dSum2
  rw [foldl_QRadd_toQ (List.finRange n) (fun i => QR.mul (w i) (X.g i).iabs) dZero]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((0:ℚ) + (List.finRange n).foldl
      (fun s i => s + (QR.mul (w i) (X.g i).iabs).toQ) 0)
      = (List.finRange n).foldl (fun s i => s + (QR.mul (w i) (X.g i).iabs).toQ) 0 from by ring]
  refine foldl_nonneg (List.finRange n) (fun i => (QR.mul (w i) (X.g i).iabs).toQ) ?_ 0 (le_refl 0)
  intro i _
  rw [toQ_mul]
  exact mul_nonneg (hw i) (iabs_nonneg (hg i))

/-- The kit's `dErr` is nonnegative for nonnegative weights (needs `e` validity). -/
theorem dErr_nonneg {n : Nat} (w : Fin n → QR) (X : Jet n) (hw : ∀ i, 0 ≤ (w i).toQ)
    (he : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) : 0 ≤ (NLI6.dErr w X).toQ := by
  unfold NLI6.dErr
  rw [foldl_QRadd_toQ (List.finRange n) (fun i => QR.mul (w i)
    ((List.finRange n).foldl (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero)) dZero]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((0:ℚ) + (List.finRange n).foldl (fun s i => s +
      (QR.mul (w i) ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero)).toQ) 0)
      = (List.finRange n).foldl (fun s i => s +
      (QR.mul (w i) ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero)).toQ) 0 from by ring]
  refine foldl_nonneg (List.finRange n) (fun i => (QR.mul (w i)
    ((List.finRange n).foldl (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero)).toQ)
    ?_ 0 (le_refl 0)
  intro i _
  rw [toQ_mul]
  apply mul_nonneg (hw i)
  rw [foldl_QRadd_toQ (List.finRange n) (fun j => QR.mul (w j) ((X.eL i j).iabs)) dZero]
  rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
  rw [show ((0:ℚ) + (List.finRange n).foldl (fun s j => s + (QR.mul (w j) ((X.eL i j).iabs)).toQ) 0)
      = (List.finRange n).foldl (fun s j => s + (QR.mul (w j) ((X.eL i j).iabs)).toQ) 0 from by ring]
  refine foldl_nonneg (List.finRange n) (fun j => (QR.mul (w j) ((X.eL i j).iabs)).toQ) ?_ 0 (le_refl 0)
  intro j _
  rw [toQ_mul]
  apply mul_nonneg (hw j)
  apply iabs_nonneg
  unfold Jet.eL
  by_cases hij : j ≤ i
  · rw [dif_pos hij]; exact he i j hij
  · rw [dif_neg hij]; exact he j i (le_of_lt (lt_of_not_ge hij))

/-- The kit's `dInfl` is nonnegative. -/
theorem dInfl_nonneg {n : Nat} (w : Fin n → QR) (X : Jet n) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hg : ∀ i, (X.g i).lo.toQ ≤ (X.g i).hi.toQ)
    (he : ∀ i j, j ≤ i → (X.e i j).lo.toQ ≤ (X.e i j).hi.toQ) :
    0 ≤ (NLI6.dInfl w X).toQ := by
  unfold NLI6.dInfl
  rw [toQ_add, toQ_mul, toQ_dHalf]
  have h1 := dSum2_nonneg w X hw hg
  have h2 := dErr_nonneg w X hw he
  linarith

/-- The kit's `dVB` is a valid interval. -/
theorem dVB_valid {n : Nat} (w : Fin n → QR) (X : Jet n) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfJet X) : (NLI6.dVB w X).lo.toQ ≤ (NLI6.dVB w X).hi.toQ := by
  rw [dVB_lo_toQ, dVB_hi_toQ]
  have h := dInfl_nonneg w X hw hX.g hX.e
  linarith [hX.v]

/-- The kit's `dPB` is a valid interval. -/
theorem dPB_valid {n : Nat} (w : Fin n → QR) (X : Jet n) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hX : wfJet X) (i : Fin n) : (NLI6.dPB w X i).lo.toQ ≤ (NLI6.dPB w X i).hi.toQ := by
  rw [dPB_lo_toQ, dPB_hi_toQ]
  have hs : 0 ≤ ((List.finRange n).foldl
      (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero).toQ := by
    rw [foldl_QRadd_toQ (List.finRange n) (fun k => QR.mul (w k) ((X.eL i k).iabs)) dZero]
    rw [show dZero.toQ = 0 from by simp [QR.toQ, dZero]]
    rw [show ((0:ℚ) + (List.finRange n).foldl
        (fun s k => s + (QR.mul (w k) ((X.eL i k).iabs)).toQ) 0)
        = (List.finRange n).foldl (fun s k => s + (QR.mul (w k) ((X.eL i k).iabs)).toQ) 0
        from by ring]
    refine foldl_nonneg (List.finRange n) (fun k => (QR.mul (w k) ((X.eL i k).iabs)).toQ)
      ?_ 0 (le_refl 0)
    intro k _
    rw [toQ_mul]
    apply mul_nonneg (hw k)
    apply iabs_nonneg
    unfold Jet.eL
    by_cases hik : k ≤ i
    · rw [dif_pos hik]; exact hX.e i k hik
    · rw [dif_neg hik]; exact hX.e k i (le_of_lt (lt_of_not_ge hik))
  linarith [hX.g i]

end Packed
end Kepler.Text.TaylorCert
