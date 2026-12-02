/-
Kepler.Text.TaylorCert.S1Ox — lane `taylor-cert-oxfamily-ext-w1` (2026-12-02).

**S1 extension to the kit's tags `8`/`9` (`matan` / `matan` arm) and `11`
(wide `atan`).**

The landed S1 checker (`S1Trace.s1check`) accepts tags `0`–`6`, `10`, and the
`π` literal (`7`).  The kit's `evalStep` also has

* tag `8`: `dMatan` (`matan`, arm 1), guarded by `dMatanOK`;
* tag `9`: the same `dMatan` when `nd.b = 1` (arm id), guarded by `dMatanOK`;
* tag `11`: `dAtanWide` (range-reduced reciprocal branch), unconditional.

This module mirrors the extension on the *same* hint format: `s1TagOKX` is
`s1TagOK` plus `8`/`9`/`11`, `s1ruleX` dispatches to `evalStep`, and
`s1checkX_sound` is the same fold induction as `s1check_sound`.  The semantic
content is

* `s1encl_matan` — `dMatan` is the S1 envelope of `matan ∘ f` (all ingredients
  from the landed order-9/11 `matan` kit: `matanBoxOf`, `lk_matan_direct9`,
  `DDp_mem`);
* `s1encl_atanWide` — `dAtanWide` is the S1 envelope of `atan ∘ f` (the
  landed side-condition-free wide boxes);
* `s1step_matan8` / `s1step_matan9` / `s1step_std11` — the per-node steps;
* `sStepOx` — a total semantic step (kit `stdStep` plus `sStepMN` on `8`/`9`
  and the `π` literal on `7`), with `sStepOx_sound` (agreement with
  `evalStep`) and `s1stepOx_holds` (the `hstep` expected by the checker).

Note (audited source): the kit's tag table is `8 = matan`, `9 = matan` arm,
`11 = atan` wide — there is no `flat`/`mud`/`mudLs` tag in `Jet6.lean` /
`Sound.lean`; the Ox y4 AST uses only tags `0`–`5` after constant evaluation.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Sound
import Kepler.Text.TaylorSecond.NLI6.MatanS

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI roundQI toQI_roundQI outer_roundOutK
   toQ_le toQ_lt toQ_dZero dP9 dGM dGMD dGMDD dDP
   toQI_add toQI_sub toQI_mul
   toQI_dP9 toQI_dGM toQI_dGMD toQI_dGMDD toQI_dDP)

set_option autoImplicit false

/-! ## The extended tag predicate, rule, and checker -/

/-- Tags accepted by the extended checker: the landed `0`–`6`/`10` plus
`8`/`9` (`matan`) and `11` (wide `atan`).  Tag `7` is the `π` literal and is
handled before the predicate, as in `s1rule`. -/
def s1TagOKX {n : Nat} (nd : NNode n) : Bool :=
  decide (nd.op ≤ 6) || decide (nd.op = 8) || decide (nd.op = 9) ||
    decide (nd.op = 10) || decide (nd.op = 11)

theorem s1TagOKX_spec {n : Nat} (nd : NNode n) :
    s1TagOKX nd = true ↔
      nd.op ≤ 6 ∨ nd.op = 8 ∨ nd.op = 9 ∨ nd.op = 10 ∨ nd.op = 11 := by
  simp only [s1TagOKX, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- Operand guard for the extended tags.  Tags `8`/`9`/`11` consume only the
child `a`; tag `9`'s `b` is the arm id, not an index (this is the one
difference from the landed catch-all in `s1KidsOK`). -/
def s1KidsOKX {n : Nat} (bound : Nat) (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => true
  | 7 => true
  | 5 => decide (nd.a < bound)
  | 6 => decide (nd.a < bound)
  | 8 => decide (nd.a < bound)
  | 9 => decide (nd.a < bound)
  | 10 => decide (nd.a < bound)
  | 11 => decide (nd.a < bound)
  | _ => decide (nd.a < bound) && decide (nd.b < bound)

/-- The extended local rule: `π` on tag `7`, `evalStep` on the accepted tags. -/
noncomputable def s1ruleX {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then some (dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
  else if s1TagOKX nd then evalStep cert pre nd
  else none

/-- On tags other than `8`/`9`/`11` the extended rule is the landed rule. -/
theorem s1ruleX_eq_s1rule {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) (h8 : nd.op ≠ 8) (h9 : nd.op ≠ 9) (h11 : nd.op ≠ 11) :
    s1ruleX cert pre nd = s1rule cert pre nd := by
  by_cases h7 : nd.op = 7
  · simp [s1ruleX, s1rule, h7]
  · have hok : s1TagOK nd = s1TagOKX nd := by
      simp [s1TagOK, s1TagOKX, h8, h9, h11]
    simp only [s1ruleX, s1rule, h7, hok]

/-- One extended node check. -/
noncomputable def s1checkNodeX {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (Z : Jet n) (nd : NNode n) : Bool :=
  s1KidsOKX pre.length nd &&
    (match s1ruleX cert pre nd with
     | some R => coversJet Z R
     | none => false)

/-- The extended forward-walk checker. -/
noncomputable def s1checkX {n : Nat} (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n × Jet n) → Bool
  | [] => true
  | (nd, Z) :: rest => s1checkNodeX cert pre Z nd && s1checkX cert (Z :: pre) rest

/-- **Fold soundness of the extended checker** (the same induction as the
landed `s1check_sound`, with `s1ruleX`/`s1checkX`). -/
theorem s1checkX_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      s1ruleX cert preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z) :
    ∀ (trace : List (NNode n × Jet n)) (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (preD : List (Jet n)),
      preD.length = preS.length →
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      s1checkX cert preD trace = true →
      ∀ preS', Fold sStep (trace.map (·.1)) preS = some preS' →
        ∃ preD' : List (Jet n),
          preD' = (trace.map (·.2)).reverse ++ preD ∧
          preD'.length = preS'.length ∧
          (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
            idxGetG preS' a = some A' → idxGetG preD' a = some A →
            S1Encl ctx.D ctx.c ctx.wQ A'.f A)
  | [], preS, preD, hlen, hen, _, preS', hfold => by
      simp only [List.map_nil] at hfold
      simp only [Fold, Option.some.injEq] at hfold
      subst hfold
      refine ⟨preD, ?_, hlen, hen⟩
      rw [List.map_nil, List.reverse_nil, List.nil_append]
  | (nd, Z) :: rest, preS, preD, hlen, hen, hck, preS', hfold => by
      simp only [s1checkX] at hck
      rw [Bool.and_eq_true] at hck
      obtain ⟨hhead, htail⟩ := hck
      simp only [s1checkNodeX] at hhead
      rw [Bool.and_eq_true] at hhead
      obtain ⟨_hkids, hhead⟩ := hhead
      cases hrule : s1ruleX cert preD nd with
      | none => rw [hrule] at hhead; cases hhead
      | some R =>
        rw [hrule] at hhead
        simp only [List.map_cons, Fold] at hfold
        split at hfold
        · rename_i S hS
          have hnode : S1Encl ctx.D ctx.c ctx.wQ S.f Z :=
            hstep preS preD nd R Z S hen hrule hS hhead
          have hen' : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
              idxGetG (S :: preS) a = some A' → idxGetG (Z :: preD) a = some A →
              S1Encl ctx.D ctx.c ctx.wQ A'.f A := by
            intro a A' A hA' hA
            rw [idxGetG_cons] at hA'
            rw [idxGetG_cons] at hA
            by_cases ha : a < preS.length
            · have haD : a < preD.length := by omega
              rw [if_pos ha] at hA'
              rw [if_pos haD] at hA
              exact hen a A' A hA' hA
            · rw [if_neg ha] at hA'
              have haD : ¬ a < preD.length := by omega
              rw [if_neg haD] at hA
              injection hA' with hA'eq
              injection hA with hAeq
              subst hA'eq
              subst hAeq
              exact hnode
          have hlen' : (Z :: preD).length = (S :: preS).length := by
            simp only [List.length_cons]; omega
          obtain ⟨preD'', hpreD'', hlen'', hen''⟩ :=
            s1checkX_sound cert ctx sStep hstep rest (S :: preS) (Z :: preD) hlen' hen'
              htail preS' hfold
          refine ⟨preD'', ?_, hlen'', hen''⟩
          rw [hpreD'']
          simp only [List.map_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · cases hfold

/-- Certificate fold stand-in for the extended checker (untrusted generator). -/
noncomputable def s1EvalTraceX {n : Nat} (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n) → Option (List (NNode n × Jet n))
  | [] => some []
  | nd :: rest =>
      if hk : s1KidsOKX pre.length nd then
        match s1ruleX cert pre nd with
        | some R => (s1EvalTraceX cert (R :: pre) rest).map (fun t => (nd, R) :: t)
        | none => none
      else none

/-- A self-consistent extended certificate passes the extended checker. -/
theorem s1checkX_s1Eval {n : Nat} (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (pre : List (Jet n)) (t : List (NNode n × Jet n)),
      s1EvalTraceX cert pre nodes = some t → s1checkX cert pre t = true
  | [], pre, t, h => by
      simp only [s1EvalTraceX, Option.some.injEq] at h
      subst h
      simp only [s1checkX]
  | nd :: rest, pre, t, h => by
      simp only [s1EvalTraceX] at h
      split at h
      · rename_i hk
        split at h
        · rename_i R hR
          cases h2 : s1EvalTraceX cert (R :: pre) rest with
          | none => rw [h2] at h; simp at h
          | some t' =>
            simp only [h2, Option.map_some, Option.some.injEq] at h
            subst h
            have hhd : s1checkNodeX cert pre R nd = true := by
              simp only [s1checkNodeX, hk, hR, coversJet_refl, Bool.true_and]
            rw [s1checkX]
            simp only [hhd, Bool.true_and]
            exact s1checkX_s1Eval cert rest (R :: pre) t' h2
        · exact absurd h (by simp)
      · exact absurd h (by simp)

/-! ## Local S1 soundness: `matan` (tag `8`/`9`) -/

/-- **`dMatan` is the S1 envelope of `matan ∘ f`.**  Mirrors the landed
`matanSJetN` construction with the child's S1 envelope in place of
`A.J`; the four `dMatanOK` facts feed the order-9/11 endpoint brackets. -/
theorem s1encl_matan {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n}
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ))
    (hOK : NLI6.dMatanOK w X = true) :
    S1Encl D cR wQ (fun x => matan (f x)) (NLI6.dMatan w X) := by
  have h1 : (0 : ℚ) < X.v.lo.toQ := (dMatanOK_factsN hOK).1
  have h2 : X.v.lo.toQ ≤ X.v.hi.toQ := (dMatanOK_factsN hOK).2.1
  have h3 : (0 : ℚ) < (NLI6.dVB w X).lo.toQ := (dMatanOK_factsN hOK).2.2.1
  have h4 : (NLI6.dVB w X).lo.toQ ≤ (NLI6.dVB w X).hi.toQ :=
    (dMatanOK_factsN hOK).2.2.2
  let Plo : QInterval := (dP9 X.v.lo).toQI
  let Phi : QInterval := (dP9 X.v.hi).toQI
  let Dl : QI := dDP X.v.lo (dP9 X.v.lo)
  let Dh : QI := dDP X.v.hi (dP9 X.v.hi)
  let PBl : QInterval := (dP9 (NLI6.dVB w X).lo).toQI
  let PBh : QInterval := (dP9 (NLI6.dVB w X).hi).toQI
  let DBl : QI := dDP (NLI6.dVB w X).lo (dP9 (NLI6.dVB w X).lo)
  let DBh : QI := dDP (NLI6.dVB w X).hi (dP9 (NLI6.dVB w X).hi)
  have hPlo : Plo.mem (matan ((X.v.lo.toQ : ℚ) : ℝ)) :=
    lk_matan_direct9 Plo X.v.lo.toQ h1 (toQI_dP9 X.v.lo)
  have hPhi : Phi.mem (matan ((X.v.hi.toQ : ℚ) : ℝ)) :=
    lk_matan_direct9 Phi X.v.hi.toQ (lt_of_lt_of_le h1 h2) (toQI_dP9 X.v.hi)
  have hPBl : PBl.mem (matan (((NLI6.dVB w X).lo.toQ : ℚ) : ℝ)) :=
    lk_matan_direct9 PBl (NLI6.dVB w X).lo.toQ h3 (toQI_dP9 _)
  have hPBh : PBh.mem (matan (((NLI6.dVB w X).hi.toQ : ℚ) : ℝ)) :=
    lk_matan_direct9 PBh (NLI6.dVB w X).hi.toQ (lt_of_lt_of_le h3 h4) (toQI_dP9 _)
  have hDl : Dl.toQI.mem (matanDD ((X.v.lo.toQ : ℚ) : ℝ)) := by
    dsimp only [Dl]; rw [toQI_dDP]; exact DDp_mem h1 hPlo
  have hDh : Dh.toQI.mem (matanDD ((X.v.hi.toQ : ℚ) : ℝ)) := by
    dsimp only [Dh]; rw [toQI_dDP]; exact DDp_mem (lt_of_lt_of_le h1 h2) hPhi
  have hDBl : DBl.toQI.mem (matanDD (((NLI6.dVB w X).lo.toQ : ℚ) : ℝ)) := by
    dsimp only [DBl]; rw [toQI_dDP]; exact DDp_mem h3 hPBl
  have hDBh : DBh.toQI.mem (matanDD (((NLI6.dVB w X).hi.toQ : ℚ) : ℝ)) := by
    dsimp only [DBh]; rw [toQI_dDP]; exact DDp_mem (lt_of_lt_of_le h3 h4) hPBh
  let U : UnaryBox matan X.v.toQI :=
    matanBoxOf X.v.toQI h1 h2 Plo Phi Dl.toQI Dh.toQI hPlo hPhi hDl hDh
  let UB : UnaryBox matan (NLI6.dVB w X).toQI :=
    matanBoxOf (NLI6.dVB w X).toQI h3 h4 PBl PBh DBl.toQI DBh.toQI
      hPBl hPBh hDBl hDBh
  have hfx : ∀ x ∈ D, ((NLI6.dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfx x hx)).comp x (hX.diff2 x hx)
  · change ((roundQI (dGM (dP9 X.v.lo) (dP9 X.v.hi))).toQI).mem (matan (f cR))
    rw [toQI_roundQI, toQI_dGM]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    change ((roundQI (QI.mul
        (dGMD X.v (dGM (dP9 X.v.lo) (dP9 X.v.hi))) (X.g i))).toQI).mem
      (partial1 i (fun x => matan (f x)) cR)
    have hu1 : ContDiffAt ℝ 1 matan (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => matan (f x)) cR =
        U.firstFun (f cR) * partial1 i f cR := by
      have h := partial1_comp (u := matan) hu1 hf1 i
      rw [show (matan ∘ f) = fun x => matan (f x) from rfl] at h
      rw [h, U.first_eq (f cR) hX.v_mem]
    rw [hpc, toQI_roundQI]
    simp only [toQI_mul, toQI_dGMD, toQI_dGM]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    change ((roundQI ((((dGMDD (dDP (NLI6.dVB w X).lo (dP9 (NLI6.dVB w X).lo))
            (dDP (NLI6.dVB w X).hi (dP9 (NLI6.dVB w X).hi))).mul
          (NLI6.dPB w X j)).mul (NLI6.dPB w X i)).add
        ((dGMD (NLI6.dVB w X) (dGM (dP9 (NLI6.dVB w X).lo)
          (dP9 (NLI6.dVB w X).hi))).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => matan (f x)) x)
    have hfx' := hfx x hx
    have hu2 : ContDiffAt ℝ 2 matan (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => matan (f x)) x =
        (UB.secondFun (f x) * partial1 j f x) * partial1 i f x +
          UB.firstFun (f x) * partial2 j i f x := by
      have h := partial2_comp (u := matan) hu2 (hX.diff2 x hx) j i
      rw [show (matan ∘ f) = fun x => matan (f x) from rfl] at h
      rw [h, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [hpc, toQI_roundQI]
    simp only [toQI_add, toQI_mul, toQI_dGMD, toQI_dGMDD, toQI_dGM]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

/-! ## Local S1 soundness: wide `atan` (tag `11`) -/

/-- **`dAtanWide` is the S1 envelope of `atan ∘ f`** (the landed wide boxes are
side-condition free). -/
theorem s1encl_atanWide {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n}
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ)) :
    S1Encl D cR wQ (fun x => Real.arctan (f x)) (dAtanWide w X) := by
  let U : UnaryBox Real.arctan X.v.toQI := atanBoxWideOfC (hX.jetEqN hc)
  let UB : UnaryBox Real.arctan (VBqN (hX.toJetN hc)) :=
    atanBoxWideOfB (V := NLI6.dVB w X) (VBq_eqN (hX.jetEqN hc) hW)
  have hfx : ∀ x ∈ D, ((NLI6.dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  have hfxV : ∀ x ∈ D, (VBqN (hX.toJetN hc)).mem (f x) := by
    intro x hx
    rw [VBq_eqN (hX.jetEqN hc) hW]
    exact hfx x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfxV x hx)).comp x (hX.diff2 x hx)
  · change ((roundQI (atanValueWide X.v)).toQI).mem (Real.arctan (f cR))
    rw [toQI_roundQI]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    change ((roundQI ((atanFirst X.v).mul (X.g i))).toQI).mem
      (partial1 i (fun x => Real.arctan (f x)) cR)
    have hu1 : ContDiffAt ℝ 1 Real.arctan (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => Real.arctan (f x)) cR =
        U.firstFun (f cR) * partial1 i f cR := by
      have h := partial1_comp (u := Real.arctan) hu1 hf1 i
      rw [show (Real.arctan ∘ f) = fun x => Real.arctan (f x) from rfl] at h
      rw [h, U.first_eq (f cR) hX.v_mem]
    rw [hpc, toQI_roundQI]
    simp only [toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    change ((roundQI ((((atanSecondWide (NLI6.dVB w X)).mul
          (NLI6.dPB w X j)).mul (NLI6.dPB w X i)).add
        ((atanFirst (NLI6.dVB w X)).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => Real.arctan (f x)) x)
    have hfx' := hfxV x hx
    have hu2 : ContDiffAt ℝ 2 Real.arctan (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => Real.arctan (f x)) x =
        (UB.secondFun (f x) * partial1 j f x) * partial1 i f x +
          UB.firstFun (f x) * partial2 j i f x := by
      have h := partial2_comp (u := Real.arctan) hu2 (hX.diff2 x hx) j i
      rw [show (Real.arctan ∘ f) = fun x => Real.arctan (f x) from rfl] at h
      rw [h, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [hpc, toQI_roundQI]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

#print axioms s1checkX_sound
#print axioms s1checkX_s1Eval
#print axioms s1encl_matan
#print axioms s1encl_atanWide

end S1Trace
end Kepler.Text.TaylorCert
