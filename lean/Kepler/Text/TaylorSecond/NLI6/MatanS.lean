/-
Kepler.Text.TaylorSecond.NLI6.MatanS — lane `nli-6d-step4-w1` (2026-11-29).

**Step 4a: the `matan` (tag `8`, arm 1) semantic step at `Fin n`** — the
`Fin n` port of `Wt0MatanSound.matanSJet` / `sStepM` / `stepMatan_sound`
(lane `wt0-dmatan-w1`, the order-9/11 bracket variant that the 6D `dMatan`
of `Jet6.lean` implements).

Every ingredient is dimension-free: `lk_matan_direct9` (order-9/11 direct
point enclosure), `DDp_mem` (`gE`/`gDp` through `matanDD`), `matanBoxOf`
(the two unary boxes), `dP9`/`dGM`/`dGMD`/`dGMDD`/`dDP` and their `toQI_*`
transport lemmas.  The only dimension-dependent pieces are
(i) the inflation bridge, which is `VBq_eqN` (not the 3D `VBq_eq` over the
three named channels), and
(ii) the data step, which is `dMatan (w : Fin n → QR)` (not `dMatan w0 w1 w2`).

`sStepMN` is the semantic mirror of `evalStep`'s tag `8`;
`stepMatan_soundN` is the node-level agreement the instance's `hstep` needs.
Specialised aliases at the frozen dimension: `matanSJet6`, `sStepM6`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sound
import Kepler.Text.TaylorSecond.W1aFJet

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond (QInterval UnaryBox gM gMD gMDD
  lk_matan_direct9 DDp_mem matanBoxOf)
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dVB dPB dP9 dGM dGMD dGMDD dDP
  dMatanOK toQ_lt toQ_le toQ_dZero toQI_dP9 toQI_dGM toQI_dGMD toQI_dGMDD toQI_dDP)

set_option autoImplicit false

/-! ## The four facts of the data predicate -/

/-- The four facts of the data predicate `dMatanOK`, at `ℚ` (the `Fin n`
form of `Wt0MatanSound.dMatanOK_facts`). -/
theorem dMatanOK_factsN {n : Nat} {w : Fin n → QR} {X : Jet n}
    (h : dMatanOK w X = true) :
    (0:ℚ) < X.v.lo.toQ ∧ X.v.lo.toQ ≤ X.v.hi.toQ ∧
      (0:ℚ) < (dVB w X).lo.toQ ∧ (dVB w X).lo.toQ ≤ (dVB w X).hi.toQ := by
  simp only [dMatanOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (toQ_lt dZero X.v.lo).mp h1
    rwa [toQ_dZero] at h
  · exact (toQ_le _ _).mp h2
  · have h := (toQ_lt dZero (dVB w X).lo).mp h3
    rwa [toQ_dZero] at h
  · exact (toQ_le _ _).mp h4

/-! ## The semantic `matan` node -/

/-- **The semantic `matan` node**: `hCompN matan` on the child, with both
unary boxes built from the checker's own four endpoint brackets
(`dMatanOK` is the only side condition). -/
noncomputable def matanSJetN {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (A : SJet ctx.D ctx.c ctx.wQ)
    (hOK : dMatanOK cert.wq A.X = true) :
    SJet ctx.D ctx.c ctx.wQ :=
  let VB := dVB cert.wq A.X
  let Plo : QInterval := (dP9 A.X.v.lo).toQI
  let Phi : QInterval := (dP9 A.X.v.hi).toQI
  let PBl : QInterval := (dP9 VB.lo).toQI
  let PBh : QInterval := (dP9 VB.hi).toQI
  let Dlq : QI := dDP A.X.v.lo (dP9 A.X.v.lo)
  let Dhq : QI := dDP A.X.v.hi (dP9 A.X.v.hi)
  let DBlq : QI := dDP VB.lo (dP9 VB.lo)
  let DBhq : QI := dDP VB.hi (dP9 VB.hi)
  let hJv : A.J.v.lo = A.X.v.lo.toQ := by rw [A.ok.v]; rfl
  let hJh : A.J.v.hi = A.X.v.hi.toQ := by rw [A.ok.v]; rfl
  let hBv : (VBqN A.J).lo = VB.lo.toQ := by rw [VBq_eqN A.ok ctx.hW]; rfl
  let hBh : (VBqN A.J).hi = VB.hi.toQ := by rw [VBq_eqN A.ok ctx.hW]; rfl
  let h1 := (dMatanOK_factsN hOK).1
  let h2 := (dMatanOK_factsN hOK).2.1
  let h3 := (dMatanOK_factsN hOK).2.2.1
  let h4 := (dMatanOK_factsN hOK).2.2.2
  let hPlo : Plo.mem (matan ((A.J.v.lo : ℚ) : ℝ)) := by
    rw [hJv]; exact lk_matan_direct9 Plo A.X.v.lo.toQ h1 (toQI_dP9 _)
  let hPhi : Phi.mem (matan ((A.J.v.hi : ℚ) : ℝ)) := by
    rw [hJh]
    exact lk_matan_direct9 Phi A.X.v.hi.toQ (lt_of_lt_of_le h1 h2) (toQI_dP9 _)
  let hPBl : PBl.mem (matan (((VBqN A.J).lo : ℚ) : ℝ)) := by
    rw [hBv]; exact lk_matan_direct9 PBl VB.lo.toQ h3 (toQI_dP9 _)
  let hPBh : PBh.mem (matan (((VBqN A.J).hi : ℚ) : ℝ)) := by
    rw [hBh]
    exact lk_matan_direct9 PBh VB.hi.toQ (lt_of_lt_of_le h3 h4) (toQI_dP9 _)
  let hDl : (Dlq.toQI).mem (matanDD ((A.J.v.lo : ℚ) : ℝ)) := by
    rw [hJv]; dsimp only [Dlq]; rw [toQI_dDP]
    exact DDp_mem h1 (lk_matan_direct9 Plo A.X.v.lo.toQ h1 (toQI_dP9 _))
  let hDh : (Dhq.toQI).mem (matanDD ((A.J.v.hi : ℚ) : ℝ)) := by
    rw [hJh]; dsimp only [Dhq]; rw [toQI_dDP]
    exact DDp_mem (lt_of_lt_of_le h1 h2)
      (lk_matan_direct9 Phi A.X.v.hi.toQ (lt_of_lt_of_le h1 h2) (toQI_dP9 _))
  let hDBl : (DBlq.toQI).mem (matanDD (((VBqN A.J).lo : ℚ) : ℝ)) := by
    rw [hBv]; dsimp only [DBlq]; rw [toQI_dDP]
    exact DDp_mem h3 (lk_matan_direct9 PBl VB.lo.toQ h3 (toQI_dP9 _))
  let hDBh : (DBhq.toQI).mem (matanDD (((VBqN A.J).hi : ℚ) : ℝ)) := by
    rw [hBh]; dsimp only [DBhq]; rw [toQI_dDP]
    exact DDp_mem (lt_of_lt_of_le h3 h4)
      (lk_matan_direct9 PBh VB.hi.toQ (lt_of_lt_of_le h3 h4) (toQI_dP9 _))
  let uC : UnaryBox matan A.J.v :=
    matanBoxOf A.J.v (by rw [hJv]; exact h1) (by rw [hJv, hJh]; exact h2)
      Plo Phi Dlq.toQI Dhq.toQI hPlo hPhi hDl hDh
  let uB : UnaryBox matan (VBqN A.J) :=
    matanBoxOf (VBqN A.J) (by rw [hBv]; exact h3)
      (by rw [hBv, hBh]; exact h4) PBl PBh DBlq.toQI DBhq.toQI hPBl hPBh hDBl hDBh
  { f := fun x => matan (A.f x)
    J := gridJetN (hCompN matan A.J uC uB ctx.hconv ctx.hw)
    X := dMatan cert.wq A.X
    ok := stepMatanBoxN A.ok ctx.hW ctx.hconv ctx.hw uC uB rfl rfl rfl rfl rfl }

/-! ## The semantic mirror of tag `8` -/

/-- The semantic mirror of `evalStep`'s tag `8` (generic in `n`). -/
noncomputable def sStepMN {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ) :=
  fun prev nd =>
    match idxGetG prev nd.a with
    | some A =>
      if hOK : dMatanOK cert.wq A.X = true
      then some (matanSJetN cert ctx A hOK) else none
    | none => none

theorem sStepMN_def {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) :
    sStepMN cert ctx prev nd
      = (match idxGetG prev nd.a with
         | some A =>
           if hOK : dMatanOK cert.wq A.X = true
           then some (matanSJetN cert ctx A hOK) else none
         | none => none) := rfl

/-- **Tag `8` agreement**: the data step `evalStep` at a `matan` node produces
exactly the data of the semantic step `sStepMN`. -/
theorem stepMatan_soundN {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n)
    (hop : nd.op = 8) (h : evalStep cert (prev.map (·.X)) nd = some X) :
    ∃ S, sStepMN cert ctx prev nd = some S ∧ S.X = X := by
  have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev nd.a
  cases hA : idxGetG prev nd.a with
  | none =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) nd.a = none := by rw [hA', hA]; rfl
    simp only [evalStep, hop, hA''] at h
    exact absurd h (by simp)
  | some A =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) nd.a = some A.X := by rw [hA', hA]; rfl
    by_cases hOK : dMatanOK cert.wq A.X = true
    · simp only [evalStep, hop, hA'', dif_pos hOK, Option.some.injEq] at h
      refine ⟨matanSJetN cert ctx A hOK, ?_, ?_⟩
      · rw [sStepMN_def]; simp only [hA]; exact dif_pos hOK
      · exact h
    · simp only [evalStep, hop, hA'', dif_neg hOK] at h
      exact absurd h (by simp)

/-! ## Public names at the frozen dimension -/

/-- The 6D `matan` semantic node. -/
noncomputable def matanSJet6 (cert : NLICert6) (ctx : NLCtx cert)
    (A : SJet ctx.D ctx.c ctx.wQ) (hOK : dMatanOK cert.wq A.X = true) :
    SJet ctx.D ctx.c ctx.wQ :=
  matanSJetN cert ctx A hOK

/-- The 6D semantic mirror of tag `8`. -/
noncomputable def sStepM6 (cert : NLICert6) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ) :=
  sStepMN cert ctx

#print axioms dMatanOK_factsN
#print axioms stepMatan_soundN
#print axioms matanSJetN
#print axioms matanSJet6

end NLI6
end Kepler.Text.TaylorSecond
