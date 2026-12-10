/-
Kepler.Text.TaylorSecond.Hess829.HEval — lane `829-hessian-lean-w1` (2026-12-03).

The interval evaluator for the closed-form ASTs (`HExpr`), with soundness:
`hEval bx e st = some (V, st') → e.denote x ∈ V` for every `x` in the box
where `e.Ok x` holds.  Square-root brackets are certificate data consumed
from a list in evaluation order, verified `dSqrtOK`-style; `.c1` evaluates
to the rational `const1r` bracket of `QitnpeaKit6`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.DihVal

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## ℚ → QR conversion (projections only; kernel-reducible on literals) -/

/-- The exact QR reading of a rational (offset denominator). -/
def qrat (q : ℚ) : QR := ⟨q.num, q.den - 1⟩

theorem qrat_toQ (q : ℚ) : (qrat q).toQ = q := by
  have hd : 0 < q.den := q.den_pos
  have h1 : q.den - 1 + 1 = q.den := Nat.sub_add_cancel hd
  simp only [qrat, QR.toQ]
  rw [show ((q.den - 1 : Nat) : ℚ) + 1 = (q.den : ℚ) by
    have : ((q.den - 1 + 1 : Nat) : ℚ) = (q.den : ℚ) := by exact_mod_cast h1
    push_cast at this
    linarith]
  exact q.num_div_den

theorem mem_qrat (q : ℚ) : (qconst (qrat q)).toQI.mem ((q : ℚ) : ℝ) := by
  have h := mem_qconst (qrat q)
  rwa [qrat_toQ] at h

/-! ## The `const1` bracket -/

/-- `1/√8` upper reading. -/
def dInvSqrt8hi : QR := ⟨10 ^ 16, 28284271247461900 - 1⟩

/-- `1/√8` lower reading. -/
def dInvSqrt8lo : QR := ⟨10 ^ 16, 28284271247461902 - 1⟩

theorem toQ_dInvSqrt8hi : dInvSqrt8hi.toQ = (10 ^ 16 : ℚ) / 28284271247461900 := by
  norm_num [dInvSqrt8hi, QR.toQ]

theorem toQ_dInvSqrt8lo : dInvSqrt8lo.toQ = (10 ^ 16 : ℚ) / 28284271247461902 := by
  norm_num [dInvSqrt8lo, QR.toQ]

/-- `const1` lower bound (expression form of `QitnpeaKit6.const1r_mem`). -/
def dC1lo : QR :=
  (dPIlo2.sub ((atanHiQR dInvSqrt8hi).mul ⟨3, 0⟩)).mul dPIhi20.inv

/-- `const1` upper bound. -/
def dC1hi : QR :=
  (dPIhi2.sub ((atanLoQR dInvSqrt8lo).mul ⟨3, 0⟩)).mul dPIlo20.inv

/-- The `c1` interval. -/
def c1QI : QI := ⟨dC1lo, dC1hi⟩

theorem c1QI_mem : c1QI.toQI.mem HOL26.const1r := by
  have h := HOL26.const1r_mem
  simp only [QInterval.mem] at h
  constructor
  · show ((dC1lo.toQ : ℚ) : ℝ) ≤ HOL26.const1r
    have e : dC1lo.toQ
        = ((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 691872916739745278594442846375464475826796301172889509458269144625360179720838443304495394805032006436773169656414401648650732539334586806997306094789620019901981137107049221431577157503896794788213874999346625378307353260576599171729933687204853634987512605535706665853) := by
      rw [dC1lo, toQ_mul, toQ_sub, toQ_mul, toQ_dPIlo2, atanHiQR_toQ,
        toQ_dInvSqrt8hi, toQ_inv, toQ_dPIhi20]
      norm_num [QR.toQ, HOL26.atanHiQ]
    have h1 := h.1
    rw [e]
    exact_mod_cast h1
  · show HOL26.const1r ≤ ((dC1hi.toQ : ℚ) : ℝ)
    have e : dC1hi.toQ
        = ((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 28842390391751347464451017130690340461509523535495677534448167639044665960476836080057997846785253988674959527072940522978834165737782527609449658885559179568957479950407612941171239779712327579135843732849299977374237915451532593107471220787502424877967945049171117639824409959504127040781541808609828307038673375814142793420518516) := by
      rw [dC1hi, toQ_mul, toQ_sub, toQ_mul, toQ_dPIhi2, atanLoQR_toQ,
        toQ_dInvSqrt8lo, toQ_inv, toQ_dPIlo20]
      norm_num [QR.toQ, HOL26.atanLoQ]
    have h2 := h.2
    rw [e]
    exact_mod_cast h2

/-! ## The evaluator -/

/-- Interval evaluation of an AST over a box; sqrt brackets are searched
from the certificate list (any valid bracket is sound). -/
def hEval (bx : QBox) : HExpr → List QI → Option QI
  | .poly p, brs => some (pevT1 bx p)
  | .xvar j, _ => some ⟨bx.lo j, bx.hi j⟩
  | .const q, _ => some (qconst (qrat q))
  | .c1, _ => some c1QI
  | .add a b, brs =>
      match hEval bx a brs with
      | none => none
      | some A =>
        match hEval bx b brs with
        | none => none
        | some B => some (qadd A B)
  | .sub a b, brs =>
      match hEval bx a brs with
      | none => none
      | some A =>
        match hEval bx b brs with
        | none => none
        | some B => some (qsub A B)
  | .neg a, brs =>
      match hEval bx a brs with
      | none => none
      | some A => some (qneg A)
  | .mul a b, brs =>
      match hEval bx a brs with
      | none => none
      | some A =>
        match hEval bx b brs with
        | none => none
        | some B => some (qmul A B)
  | .sqrt a, brs =>
      match hEval bx a brs with
      | none => none
      | some A =>
        match brs.find? (fun V => dSqrtOK A V) with
        | none => none
        | some V => some V
  | .inv a, brs =>
      match hEval bx a brs with
      | none => none
      | some A => if dPos A.lo then some (qinv A) else none

theorem hEval_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) (e : HExpr) :
    ∀ (brs : List QI) (V : QI), hEval bx e brs = some V →
    ∀ {x : Fin 6 → ℝ}, x ∈ bx.set → V.toQI.mem (e.denote x) := by
  induction e with
  | poly p =>
      intro brs V h x hx
      obtain rfl := Option.some_injective _ h
      exact pevT1_sound bx hpos hne p hx
  | xvar j =>
      intro brs V h x hx
      obtain rfl := Option.some_injective _ h
      exact hx j
  | const q =>
      intro brs V h x hx
      obtain rfl := Option.some_injective _ h
      exact mem_qrat q
  | c1 =>
      intro brs V h x hx
      obtain rfl := Option.some_injective _ h
      exact c1QI_mem
  | add a b iha ihb =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        split at h
        · exact absurd h (by simp)
        · rename_i B hb
          obtain rfl := Option.some_injective _ h
          exact mem_qadd (iha brs A ha hx) (ihb brs B hb hx)
  | sub a b iha ihb =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        split at h
        · exact absurd h (by simp)
        · rename_i B hb
          obtain rfl := Option.some_injective _ h
          exact mem_qsub (iha brs A ha hx) (ihb brs B hb hx)
  | neg a iha =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        obtain rfl := Option.some_injective _ h
        exact mem_qneg (iha brs A ha hx)
  | mul a b iha ihb =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        split at h
        · exact absurd h (by simp)
        · rename_i B hb
          obtain rfl := Option.some_injective _ h
          exact mem_qmul (iha brs A ha hx) (ihb brs B hb hx)
  | sqrt a iha =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        split at h
        · exact absurd h (by simp)
        · rename_i V0 hfind
          obtain rfl := Option.some_injective _ h
          have hA := iha brs A ha hx
          have hok' : dSqrtOK A V0 = true := List.find?_some hfind
          have hside : SqrtSide A V0 := dSqrtOK_sound hok'
          apply sqrtV_mem (I := A.toQI) (V := V0.toQI)
            (by exact_mod_cast hside.lo_pos) (le_of_lt hside.Vlo_pos)
            (hside.Vlo_pos.le.trans hside.Vlo_hi) hside.sq_lo hside.hi_sq
          exact hA
  | inv a iha =>
      intro brs V h x hx
      simp only [hEval] at h
      split at h
      · exact absurd h (by simp)
      · rename_i A ha
        split at h
        · rename_i hpos'
          obtain rfl := Option.some_injective _ h
          have hA := iha brs A ha hx
          exact mem_qinv hA (Or.inl (by exact_mod_cast dPos_sound hpos'))
        · exact absurd h (by simp)

#print axioms c1QI_mem
#print axioms hEval_sound

end Hess829
end Kepler.Text.TaylorSecond
