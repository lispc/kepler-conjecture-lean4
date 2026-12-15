/-
  Phase 4, step 5: the **extended interval expression AST** — the positivity
  checker layer of the planned "branch-and-bound over boxes" certificate
  scheme for Flyspeck nonlinear inequalities (`f(x) > 0` on a box).

  `IExpr` started life in `Kepler.Interval.Basic` with total `+ - × Neg`
  nodes only.  It has moved *here* (and been extended) because the new nodes
  must call the `Div`/`Sqrt`/`Trans` layers, which sit downstream of
  `Basic` — extending in place would be an import cycle.

  ## New node kinds (and how their certificates stay kernel-checkable)

  - `.div e₁ e₂ out`: interval division at output granularity `2^out`
    (`DInterval.div`, `Option`-valued: `none` when the divisor interval
    meets `0` or the granularity has no scaling room).  Soundness via
    `DInterval.div_sound` (division is `I · recip J`, reciprocal floors with
    an explicit one-ulp error).
  - `.sqrt e s₁ s₂`: **certificate-based** square root — the node carries
    the two root mantissas `s₁ s₂ : Int` for the endpoints of the input
    interval (`Nat.sqrt` does not kernel-reduce, so the *generator* computes
    the mantissas off-kernel and the kernel only verifies
    `s² ≤ n < (s+1)²` in `Int`, exactly as in `Kepler.Interval.Sqrt`).
    The result is `⟨(sqrtI I.lo s₁).lo, (sqrtI I.hi s₂).hi⟩`; monotonicity
    of `√` does the rest.  `none` on a negative radicand or bad certificate.
  - `.trans k e N out`: transcendental node tagged by `TKind`
    (`sinK`/`cosK`/`arctanK`), delegating to the interval-level wrappers of
    `Trans.lean` (`sinGen` = `[-1,1]` direct or π-shift reduction, `cosI`,
    `arctanI`), each with internal kernel-decidable range checks and
    `N` Taylor terms outward-rounded at granularity `2^out`.

  ## The `Option` evaluator

  All operations are total-but-failable: `eval : IExpr n → (Fin n →
  DInterval) → Option DInterval` returns `none` whenever a sub-check fails
  (division by an interval meeting `0`, `√` of a negative box, transcendental
  outside its range, …).  Failure is always the *safe* direction — the
  corresponding `checkPos` is `false` — and `eval_mem` keeps the exact
  statement of the old total version: *every* successful interval contains
  the real value.

  ## Core checker theorem

  `checkPos_sound`: if the kernel-decidable check `checkPos e box` passes
  (the interval evaluation of `e` over `box` succeeds and its lower endpoint
  has a positive mantissa), then for every real assignment `ρ` pointwise
  inside `box`, `0 < e.evalReal ρ`.  This is the per-leaf certificate of the
  branch-and-bound scheme; `Kepler.Interval.Cert` builds the trees.

  Checking layer: `Int` only. No `sorry`, no `native_decide`, no new axioms.
-/
import Kepler.Nli.Interval.Trans
import Kepler.Nli.Interval.Sqrt

namespace Kepler.Interval

/-! ## Transcendental kinds and the extended AST -/

/-- Kind tag of the `.trans` AST node.  `atan1K` is the W8 gen-10 **opt-in**
variant of `arctanK`: same real function (`Real.arctan`), but the interval
wrapper returns the precomputed `π/4` box (`Trans.pi4D`) on the exact point
interval `[1, 1]` and falls back to the ordinary `arctanI` everywhere else.
The emitter only produces it behind `--mono-atan1-box`, for closed `atan`
nodes whose argument is the literal `1`; the default `arctanK` path is
unchanged. -/
inductive TKind where
  | sinK : TKind
  | cosK : TKind
  | arctanK : TKind
  | lnK : TKind
  | atan1K : TKind
  deriving Repr, DecidableEq

/-- The real function denoted by a `TKind`. -/
noncomputable def transReal (k : TKind) (x : ℝ) : ℝ :=
  match k with
  | .sinK => Real.sin x
  | .cosK => Real.cos x
  | .arctanK => Real.arctan x
  | .lnK => Real.log x
  | .atan1K => Real.arctan x

/-- The interval-level enclosure denoted by a `TKind` (range checks are
internal to the wrappers; failure gives `none`). -/
def transOn (k : TKind) (I : DInterval) (N : ℕ) (out : Int) : Option DInterval :=
  match k with
  | .sinK => sinGen I N out
  | .cosK => cosI I N out
  | .arctanK => arctanI I N out
  | .lnK => lnI I N out
  | .atan1K =>
      if I.lo = (⟨1, 0⟩ : Dyadic) ∧ I.hi = (⟨1, 0⟩ : Dyadic) then
        some pi4D
      else arctanI I N out

/-- Interval expression AST: constants, variables, `+ - × Neg`, division at
granularity `out`, certificate-based square root (two root mantissas), and
transcendentals (`TKind`, Taylor order `N`, granularity `out`). -/
inductive IExpr (n : ℕ) : Type where
  | const (d : Dyadic) : IExpr n
  | var (i : Fin n) : IExpr n
  | neg (e : IExpr n) : IExpr n
  | abs (e : IExpr n) : IExpr n
  | ite (c t e : IExpr n) : IExpr n
  | add (e₁ e₂ : IExpr n) : IExpr n
  | sub (e₁ e₂ : IExpr n) : IExpr n
  | mul (e₁ e₂ : IExpr n) : IExpr n
  | div (e₁ e₂ : IExpr n) (out : Int) : IExpr n
  | sqrt (e : IExpr n) (s₁ s₂ : Int) : IExpr n
  | trans (k : TKind) (e : IExpr n) (N : ℕ) (out : Int) : IExpr n
  deriving Repr

namespace IExpr

/-- Interval evaluation over a box (`Option`-valued: `none` when a
sub-check — divisor range, radicand sign, transcendental range, scaling
room — fails; failure is always sound).  An `ite` whose guard interval
straddles `0` evaluates BOTH branches and returns their hull (the bb_arb
`ufall` union fallback: the true value lies in one of the two branches, so
the hull is a sound superset); the hull is taken only when both branches
evaluate successfully, matching bb_arb (a failing branch fails the node). -/
def eval {n : ℕ} : IExpr n → (Fin n → DInterval) → Option DInterval
  | .const d, _ => some ⟨d, d⟩
  | .var i, box => some (box i)
  | .neg e, box => (e.eval box).map DInterval.neg
  | .abs e, box => (e.eval box).map DInterval.abs
  | .ite c t e, box =>
      match c.eval box with
      | some C =>
          if C.hi.isNeg then t.eval box
          else if C.lo.isNN then e.eval box
          else
            match t.eval box, e.eval box with
            | some T, some E => some (DInterval.hull T E)
            | _, _ => none
      | none => none
  | .add e₁ e₂, box =>
      match e₁.eval box, e₂.eval box with
      | some I, some J => some (I.add J)
      | _, _ => none
  | .sub e₁ e₂, box =>
      match e₁.eval box, e₂.eval box with
      | some I, some J => some (I.sub J)
      | _, _ => none
  | .mul e₁ e₂, box =>
      match e₁.eval box, e₂.eval box with
      | some I, some J => some (I.mul J)
      | _, _ => none
  | .div e₁ e₂ out, box =>
      match e₁.eval box, e₂.eval box with
      | some I, some J => DInterval.div I J out
      | _, _ => none
  | .sqrt e s₁ s₂, box =>
      match e.eval box with
      | some I =>
          match Dyadic.sqrtI I.lo s₁, Dyadic.sqrtI I.hi s₂ with
          | some Jl, some Jh => some ⟨Jl.lo, Jh.hi⟩
          | _, _ => none
      | none => none
  | .trans k e N out, box =>
      match e.eval box with
      | some I => transOn k I N out
      | none => none

/-- Real evaluation under a real assignment. -/
noncomputable def evalReal {n : ℕ} : IExpr n → (Fin n → ℝ) → ℝ
  | .const d, _ => d.toReal
  | .var i, ρ => ρ i
  | .neg e, ρ => -e.evalReal ρ
  | .abs e, ρ => |e.evalReal ρ|
  | .ite c t e, ρ => if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ
  | .add e₁ e₂, ρ => e₁.evalReal ρ + e₂.evalReal ρ
  | .sub e₁ e₂, ρ => e₁.evalReal ρ - e₂.evalReal ρ
  | .mul e₁ e₂, ρ => e₁.evalReal ρ * e₂.evalReal ρ
  | .div e₁ e₂ _, ρ => e₁.evalReal ρ / e₂.evalReal ρ
  | .sqrt e _ _, ρ => Real.sqrt (e.evalReal ρ)
  | .trans k e _ _, ρ => transReal k (e.evalReal ρ)

/-- Soundness of the transcendental dispatch. -/
theorem transOn_sound (k : TKind) {I : DInterval} {N : ℕ} {out : Int}
    {K : DInterval} {y : ℝ} (hy : I.mem y) (h : transOn k I N out = some K) :
    K.mem (transReal k y) := by
  rcases k with _ | _ | _ | _ | _
  · exact sinGen_sound hy h
  · exact cosI_sound hy h
  · exact arctanI_sound hy h
  · exact lnI_sound hy h
  · -- `.atan1K`: either the exact point `[1, 1]` (π/4 box) or `arctanI`.
    by_cases h1 : I.lo = (⟨1, 0⟩ : Dyadic) ∧ I.hi = (⟨1, 0⟩ : Dyadic)
    · rw [transOn, if_pos h1] at h
      obtain rfl : K = pi4D := (Option.some.inj h).symm
      have hy1 : (1 : ℝ) ≤ y := by
        have := hy.1
        rw [h1.1] at this
        simpa using this
      have hy2 : y ≤ (1 : ℝ) := by
        have := hy.2
        rw [h1.2] at this
        simpa using this
      have hyv : y = 1 := le_antisymm hy2 hy1
      rw [transReal, hyv, Real.arctan_one]
      exact pi4D_mem
    · rw [transOn, if_neg h1] at h
      exact arctanI_sound hy h

/-- **Soundness of interval evaluation**: every *successful* interval value
contains the real value for every assignment pointwise inside the box. -/
theorem eval_mem {n : ℕ} (e : IExpr n) (box : Fin n → DInterval) (ρ : Fin n → ℝ)
    (hρ : ∀ i, (box i).mem (ρ i)) :
    ∀ I, e.eval box = some I → I.mem (e.evalReal ρ) := by
  induction e with
  | const d =>
    intro I h
    obtain rfl : I = ⟨d, d⟩ := (Option.some.inj h).symm
    constructor
    · show d.toReal ≤ d.toReal
      exact le_rfl
    · show d.toReal ≤ d.toReal
      exact le_rfl
  | var i =>
    intro I h
    obtain rfl : I = box i := (Option.some.inj h).symm
    exact hρ i
  | neg e ih =>
    intro I h
    simp only [eval] at h
    cases he : e.eval box with
    | none => rw [he] at h; simp at h
    | some J =>
      rw [he] at h
      simp only [Option.map_some] at h
      obtain rfl : I = DInterval.neg J := (Option.some.inj h).symm
      exact DInterval.mem_neg (ih J he)
  | abs e ih =>
    intro I h
    simp only [eval] at h
    cases he : e.eval box with
    | none => rw [he] at h; simp at h
    | some J =>
      rw [he] at h
      simp only [Option.map_some] at h
      obtain rfl : I = DInterval.abs J := (Option.some.inj h).symm
      exact DInterval.mem_abs (ih J he)
  | ite c t e ihc iht ihe =>
    intro I h
    simp only [eval] at h
    cases hc : c.eval box with
    | none => rw [hc] at h; simp at h
    | some C =>
      rw [hc] at h
      dsimp only at h
      by_cases hneg : C.hi.isNeg = true
      · rw [if_pos hneg] at h
        have hC := ihc C hc
        have hlt : c.evalReal ρ < 0 :=
          lt_of_le_of_lt hC.2 ((Dyadic.isNeg_iff C.hi).mp hneg)
        show I.mem (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
        rw [if_pos hlt]
        exact iht I h
      · rw [if_neg hneg] at h
        by_cases hnn : C.lo.isNN = true
        · rw [if_pos hnn] at h
          have hC := ihc C hc
          have hge : 0 ≤ c.evalReal ρ :=
            le_trans ((Dyadic.isNN_iff C.lo).mp hnn) hC.1
          have hnot : ¬ c.evalReal ρ < 0 := not_lt.mpr hge
          show I.mem (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
          rw [if_neg hnot]
          exact ihe I h
        · rw [if_neg hnn] at h
          -- guard straddles 0: the result is the hull of both branches, and
          -- the true value is one of the two branch values.
          cases ht : t.eval box with
          | none => rw [ht] at h; simp at h
          | some T =>
            rw [ht] at h
            cases he' : e.eval box with
            | none => rw [he'] at h; simp at h
            | some E =>
              rw [he'] at h
              dsimp only at h
              obtain rfl : I = DInterval.hull T E := (Option.some.inj h).symm
              show DInterval.mem (DInterval.hull T E)
                (if c.evalReal ρ < 0 then t.evalReal ρ else e.evalReal ρ)
              by_cases hlt : c.evalReal ρ < 0
              · rw [if_pos hlt]
                exact DInterval.mem_hull_left (iht T ht)
              · rw [if_neg hlt]
                exact DInterval.mem_hull_right (ihe E he')
  | add e₁ e₂ ih₁ ih₂ =>
    intro I h
    simp only [eval] at h
    cases h₁ : e₁.eval box with
    | none => rw [h₁] at h; simp at h
    | some I₁ =>
      rw [h₁] at h
      cases h₂ : e₂.eval box with
      | none => rw [h₂] at h; simp at h
      | some I₂ =>
        rw [h₂] at h
        dsimp only at h
        obtain rfl : I = I₁.add I₂ := (Option.some.inj h).symm
        exact DInterval.mem_add (ih₁ I₁ h₁) (ih₂ I₂ h₂)
  | sub e₁ e₂ ih₁ ih₂ =>
    intro I h
    simp only [eval] at h
    cases h₁ : e₁.eval box with
    | none => rw [h₁] at h; simp at h
    | some I₁ =>
      rw [h₁] at h
      cases h₂ : e₂.eval box with
      | none => rw [h₂] at h; simp at h
      | some I₂ =>
        rw [h₂] at h
        dsimp only at h
        obtain rfl : I = I₁.sub I₂ := (Option.some.inj h).symm
        exact DInterval.mem_sub (ih₁ I₁ h₁) (ih₂ I₂ h₂)
  | mul e₁ e₂ ih₁ ih₂ =>
    intro I h
    simp only [eval] at h
    cases h₁ : e₁.eval box with
    | none => rw [h₁] at h; simp at h
    | some I₁ =>
      rw [h₁] at h
      cases h₂ : e₂.eval box with
      | none => rw [h₂] at h; simp at h
      | some I₂ =>
        rw [h₂] at h
        dsimp only at h
        obtain rfl : I = I₁.mul I₂ := (Option.some.inj h).symm
        exact DInterval.mem_mul (ih₁ I₁ h₁) (ih₂ I₂ h₂)
  | div e₁ e₂ out ih₁ ih₂ =>
    intro I h
    simp only [eval] at h
    cases h₁ : e₁.eval box with
    | none => rw [h₁] at h; simp at h
    | some I₁ =>
      rw [h₁] at h
      cases h₂ : e₂.eval box with
      | none => rw [h₂] at h; simp at h
      | some I₂ =>
        rw [h₂] at h
        dsimp only at h
        have hd : DInterval.div I₁ I₂ out = some I := h
        exact DInterval.div_sound hd (ih₁ I₁ h₁) (ih₂ I₂ h₂)
  | sqrt e s₁ s₂ ih =>
    intro I h
    simp only [eval] at h
    cases he : e.eval box with
    | none => rw [he] at h; simp at h
    | some J =>
      rw [he] at h
      dsimp only at h
      cases hl : Dyadic.sqrtI J.lo s₁ with
      | none => rw [hl] at h; simp at h
      | some Jl =>
        rw [hl] at h
        cases hh : Dyadic.sqrtI J.hi s₂ with
        | none => rw [hh] at h; simp at h
        | some Jh =>
          rw [hh] at h
          dsimp only at h
          obtain rfl : I = ⟨Jl.lo, Jh.hi⟩ := (Option.some.inj h).symm
          -- radicand is nonnegative (certificates only succeed then)
          have hy := ih J he
          obtain ⟨hy1, hy2⟩ := hy
          have hnn : 0 ≤ J.lo.toReal := Dyadic.sqrtI_nonneg hl
          have hy0 : 0 ≤ e.evalReal ρ := le_trans hnn hy1
          obtain ⟨hl1, _⟩ := Dyadic.sqrtI_sound hl
          obtain ⟨_, hh2⟩ := Dyadic.sqrtI_sound hh
          exact ⟨le_trans hl1 (Real.sqrt_le_sqrt hy1),
            le_trans (Real.sqrt_le_sqrt hy2) hh2⟩
  | trans k e N out ih =>
    intro I h
    simp only [eval] at h
    cases he : e.eval box with
    | none => rw [he] at h; simp at h
    | some J =>
      rw [he] at h
      dsimp only at h
      exact transOn_sound k (ih J he) h

/-- No `.var` anywhere: the real semantics is a constant function (used by
the TM layer to give closed `trans` nodes an exact constant model). -/
def isClosed {n : ℕ} : IExpr n → Bool
  | .const _ => true
  | .var _ => false
  | .neg e => e.isClosed
  | .abs e => e.isClosed
  | .ite c t e => c.isClosed && t.isClosed && e.isClosed
  | .add e₁ e₂ => e₁.isClosed && e₂.isClosed
  | .sub e₁ e₂ => e₁.isClosed && e₂.isClosed
  | .mul e₁ e₂ => e₁.isClosed && e₂.isClosed
  | .div e₁ e₂ _ => e₁.isClosed && e₂.isClosed
  | .sqrt e _ _ => e.isClosed
  | .trans _ e _ _ => e.isClosed

/-- **Closed expressions are constant** under real evaluation. -/
theorem evalReal_const_of_isClosed {n : ℕ} {e : IExpr n}
    (h : e.isClosed = true) (ρ σ : Fin n → ℝ) : e.evalReal ρ = e.evalReal σ := by
  induction e with
  | const d => rfl
  | var i => simp [isClosed] at h
  | neg e ih => simp only [isClosed] at h; simp only [evalReal, ih h]
  | abs e ih => simp only [isClosed] at h; simp only [evalReal, ih h]
  | ite c t e ihc iht ihe =>
      simp only [isClosed, Bool.and_eq_true] at h
      obtain ⟨⟨hc, ht⟩, he⟩ := h
      simp only [evalReal, ihc hc, iht ht, ihe he]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [isClosed, Bool.and_eq_true] at h
      simp only [evalReal, ih₁ h.1, ih₂ h.2]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [isClosed, Bool.and_eq_true] at h
      simp only [evalReal, ih₁ h.1, ih₂ h.2]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [isClosed, Bool.and_eq_true] at h
      simp only [evalReal, ih₁ h.1, ih₂ h.2]
  | div e₁ e₂ out ih₁ ih₂ =>
      simp only [isClosed, Bool.and_eq_true] at h
      simp only [evalReal, ih₁ h.1, ih₂ h.2]
  | sqrt e s₁ s₂ ih => simp only [isClosed] at h; simp only [evalReal, ih h]
  | trans k e N out ih => simp only [isClosed] at h; simp only [evalReal, ih h]

end IExpr

/-- The positivity checker: kernel-decidable, all arithmetic in `Int`;
fails (`false`) when the interval evaluation fails. -/
def checkPos {n : ℕ} (e : IExpr n) (box : Fin n → DInterval) : Bool :=
  match e.eval box with
  | some I => I.lo.isPos
  | none => false

/-- **Core checker theorem**: if `checkPos` passes, the expression is
strictly positive at every real assignment pointwise inside the box. -/
theorem checkPos_sound {n : ℕ} (e : IExpr n) (box : Fin n → DInterval)
    (h : checkPos e box = true) (ρ : Fin n → ℝ) (hρ : ∀ i, (box i).mem (ρ i)) :
    0 < e.evalReal ρ := by
  unfold checkPos at h
  cases hE : e.eval box with
  | none => rw [hE] at h; simp at h
  | some I =>
    rw [hE] at h
    exact lt_of_lt_of_le (Dyadic.toReal_pos_of_isPos h) ((IExpr.eval_mem e box ρ hρ) I hE).1

/-! ## Small pilot cases (kernel `decide` only, no `native_decide`) -/

/-- Box `[1,2]²`. -/
def exBoxPos : Fin 2 → DInterval := fun _ => ⟨⟨1, 0⟩, ⟨2, 0⟩⟩

/-- `x·y` on two variables. -/
def exExprMul : IExpr 2 := .mul (.var 0) (.var 1)

/-- Accept: `x·y > 0` on `[1,2]²` (interval evaluation gives `[1,4]`). -/
theorem exMul_accept : checkPos exExprMul exBoxPos = true := by decide

/-- Reject: `x·y` on `[-2,1]²` evaluates to `[-2,4]` — the min-of-four-corners
logic is exercised (corner `(-2)·1 = -2` wins). -/
theorem exMul_reject :
    checkPos exExprMul (fun _ : Fin 2 => ⟨⟨-2, 0⟩, ⟨1, 0⟩⟩) = false := by decide

/-- Conservative reject: `x·x` on `[-1,1]` evaluates to `[-1,1]` although the
true range is `[0,1]` — motivates box refinement (branch and bound). -/
theorem exSquare_conservative :
    checkPos (.mul (.var 0) (.var 0)) (fun _ : Fin 1 => ⟨⟨-1, 0⟩, ⟨1, 0⟩⟩) = false := by
  decide

/-- Accept: `3 - x` on `[0,2]` evaluates to `[1,3]` (sub/neg path). -/
theorem exSub_accept :
    checkPos (.sub (.const ⟨3, 0⟩) (.var 0)) (fun _ : Fin 1 => ⟨⟨0, 0⟩, ⟨2, 0⟩⟩) = true := by
  decide

/-- Box for the dyadic-alignment case: `[1/2, 3/4]`. -/
def exBoxDy : Fin 1 → DInterval := fun _ => ⟨⟨1, -1⟩, ⟨3, -2⟩⟩

/-- `x - 1/4`（二进制有理数，指数为负）。 -/
def exExprDy : IExpr 1 := .sub (.var 0) (.const ⟨1, -2⟩)

/-- Accept: `x - 1/4` on `[1/2, 3/4]` evaluates to `[1/4, 1/2]` —
exercises exponent alignment with negative exponents. -/
theorem exDy_accept : checkPos exExprDy exBoxDy = true := by decide

/-- Precision stress case: `x - 2⁻²⁰` on `[1/2, 1]` (mantissas ~2¹⁹; kernel
`decide` on `Int` handles this trivially). -/
theorem exPrecise_accept :
    checkPos (.sub (.var 0) (.const ⟨1, -20⟩))
      (fun _ : Fin 1 => ⟨⟨1, -1⟩, ⟨1, 0⟩⟩) = true := by decide

/-- The optional box well-formedness check, kernel-verified. -/
theorem exBox_wf : (exBoxPos 0).wf = true := by decide

/-- End-to-end: from the kernel-checked certificate to a real inequality
(`x·y > 0` on `[1,2]²`). -/
theorem exMul_end_to_end (x y : ℝ) (hx0 : 1 ≤ x) (hx1 : x ≤ 2) (hy0 : 1 ≤ y)
    (hy1 : y ≤ 2) : 0 < x * y := by
  have hmem : ∀ i : Fin 2, (exBoxPos i).mem (![x, y] i) := by
    intro i
    fin_cases i
    · exact ⟨by simpa [exBoxPos] using hx0, by simpa [exBoxPos] using hx1⟩
    · exact ⟨by simpa [exBoxPos] using hy0, by simpa [exBoxPos] using hy1⟩
  have h := checkPos_sound exExprMul exBoxPos exMul_accept ![x, y] hmem
  simpa [exExprMul, IExpr.evalReal] using h

/-- End-to-end with genuine dyadic arithmetic: `x - 1/4 > 0` on `[1/2, 3/4]`. -/
theorem exDy_end_to_end (x : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 3 / 4) : 0 < x - 1 / 4 := by
  have hlo : Dyadic.toReal ⟨1, -1⟩ = 1 / 2 := by
    rw [Dyadic.toReal_def]
    norm_num
  have hhi : Dyadic.toReal ⟨3, -2⟩ = 3 / 4 := by
    rw [Dyadic.toReal_def]
    norm_num
  have hconst : Dyadic.toReal ⟨1, -2⟩ = 1 / 4 := by
    rw [Dyadic.toReal_def]
    norm_num
  have hmem : ∀ i : Fin 1, (exBoxDy i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    constructor
    · show Dyadic.toReal ⟨1, -1⟩ ≤ x
      rw [hlo]
      exact hx0
    · show x ≤ Dyadic.toReal ⟨3, -2⟩
      rw [hhi]
      exact hx1
  have h := checkPos_sound exExprDy exBoxDy exDy_accept (fun _ => x) hmem
  simpa [exExprDy, IExpr.evalReal, hconst] using h

/-! ## Pilots for the new node kinds (kernel `decide` only) -/

/-- `1/√x` on `[4, 9]`: the `.sqrt` node's certificates are `⌊√4⌋ = 2` and
`⌊√9⌋ = 3` (mantissas verified in `Int`), giving `√` of the box as
`[2, 4]`; the `.div` node then computes `1/[2,4] = [1/4, 3/4]` at
granularity `2^-2`. -/
def exExprInvSqrt : IExpr 1 :=
  .div (.const ⟨1, 0⟩) (.sqrt (.var 0) 2 3) (-2)

/-- Box `[4, 9]`. -/
def exBoxSqrt : Fin 1 → DInterval := fun _ => ⟨⟨4, 0⟩, ⟨9, 0⟩⟩

/-- Accept: the interval evaluation of `1/√x` on `[4,9]` is `[1/4, 3/4]`
(kernel `decide` runs the whole `Option` pipeline). -/
theorem exInvSqrt_accept : checkPos exExprInvSqrt exBoxSqrt = true := by decide

/-- The full certificate, exposed: `1/√x` evaluates exactly to
`[1/4, 3/4]` on `[4,9]`. -/
theorem exInvSqrt_eval :
    exExprInvSqrt.eval exBoxSqrt = some ⟨⟨1, -2⟩, ⟨3, -2⟩⟩ := by
  decide

/-- End-to-end: `1/√x > 1/5` on `[4,9]` — exercises the `.sqrt` and `.div`
soundness layers over `ℝ`. -/
theorem exInvSqrt_end_to_end (x : ℝ) (hx1 : 4 ≤ x) (hx2 : x ≤ 9) :
    1 / 5 < 1 / Real.sqrt x := by
  have hmem : ∀ i : Fin 1, (exBoxSqrt i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    constructor
    · show Dyadic.toReal ⟨4, 0⟩ ≤ x
      rw [Dyadic.toReal_int]
      exact_mod_cast hx1
    · show x ≤ Dyadic.toReal ⟨9, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hx2
  have h := IExpr.eval_mem exExprInvSqrt exBoxSqrt (fun _ => x) hmem
    ⟨⟨1, -2⟩, ⟨3, -2⟩⟩ exInvSqrt_eval
  have hev : exExprInvSqrt.evalReal (fun _ => x) = 1 / Real.sqrt x := by
    simp [exExprInvSqrt, IExpr.evalReal]
  have h1 : Dyadic.toReal ⟨1, -2⟩ ≤ 1 / Real.sqrt x := by
    rw [← hev]
    exact h.1
  have hlo : Dyadic.toReal ⟨1, -2⟩ = 1 / 4 := by
    rw [Dyadic.toReal_def]
    norm_num
  rw [hlo] at h1
  linarith

/-- `sin x - 1/4` on `[1/2, 1]`: the `.trans sinK` node evaluates `sin` on
the whole box (endpoint monotonicity on `[-1,1]` over the point enclosures
at granularity `2^-20`, 5 Taylor terms), then subtracts `1/4`. -/
def exExprSin : IExpr 1 :=
  .sub (.trans .sinK (.var 0) 5 (-20)) (.const ⟨1, -2⟩)

/-- Box `[1/2, 1]`. -/
def exBoxSin : Fin 1 → DInterval := fun _ => ⟨⟨1, -1⟩, ⟨1, 0⟩⟩

/-- Accept: `sin x − 1/4` evaluates to `[502712·2⁻²⁰ − 1/4, …]` with lower
endpoint `> 0` (kernel `decide`). -/
theorem exSin_accept : checkPos exExprSin exBoxSin = true := by decide

/-- End-to-end: `1/4 < sin x` for every real `x ∈ [1/2, 1]`. -/
theorem exSin_end_to_end (x : ℝ) (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    1 / 4 < Real.sin x := by
  have hmem : ∀ i : Fin 1, (exBoxSin i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    constructor
    · show Dyadic.toReal ⟨1, -1⟩ ≤ x
      rw [Dyadic.toReal_def]
      have h : (((1:ℤ):ℝ)) * (2:ℝ)^((-1:ℤ)) = 1 / 2 := by norm_num
      rw [h]
      exact hx1
    · show x ≤ Dyadic.toReal ⟨1, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hx2
  have h := checkPos_sound exExprSin exBoxSin exSin_accept (fun _ => x) hmem
  have hsimp : exExprSin.evalReal (fun _ => x) = Real.sin x - 1 / 4 := by
    simp only [exExprSin, IExpr.evalReal, transReal, Dyadic.toReal_def]
    norm_num
  rw [hsimp] at h
  linarith

/-! ## `.abs` / `.ite` pilots -/

/-- `|x| - 1/2` on `[-2,-1]`: `.abs` of `[-2,-1]` is `[1,2]`, minus `1/2` gives
`[1/2, 3/2]`. -/
def exExprAbs : IExpr 1 := .sub (.abs (.var 0)) (.const ⟨1, -1⟩)

/-- Box `[-2,-1]`. -/
def exBoxAbs : Fin 1 → DInterval := fun _ => ⟨⟨-2, 0⟩, ⟨-1, 0⟩⟩

/-- Accept: `|x| - 1/2 > 0` on `[-2,-1]` (kernel `decide`). -/
theorem exAbs_accept : checkPos exExprAbs exBoxAbs = true := by decide

/-- End-to-end: `1/2 < |x|` for every real `x ∈ [-2,-1]` (exercises
`DInterval.mem_abs`). -/
theorem exAbs_end_to_end (x : ℝ) (hx1 : -2 ≤ x) (hx2 : x ≤ -1) :
    1 / 2 < |x| := by
  have hmem : ∀ i : Fin 1, (exBoxAbs i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    constructor
    · show Dyadic.toReal ⟨-2, 0⟩ ≤ x
      rw [Dyadic.toReal_int]
      exact_mod_cast hx1
    · show x ≤ Dyadic.toReal ⟨-1, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hx2
  have h := checkPos_sound exExprAbs exBoxAbs exAbs_accept (fun _ => x) hmem
  have hsimp : exExprAbs.evalReal (fun _ => x) = |x| - 1 / 2 := by
    simp only [exExprAbs, IExpr.evalReal, Dyadic.toReal_def]
    norm_num
  rw [hsimp] at h
  linarith

/-- `ite(x - 3, 2 - x, -1)` on `[0,1]`: the guard `x - 3` evaluates to
`[-3,-2]` (strictly negative), so the `then` branch `2 - x` (evaluating to
`[1,2]`) is taken. -/
def exExprIte : IExpr 1 :=
  .ite (.sub (.var 0) (.const ⟨3, 0⟩)) (.sub (.const ⟨2, 0⟩) (.var 0)) (.const ⟨-1, 0⟩)

/-- Box `[0,1]`. -/
def exBoxIte : Fin 1 → DInterval := fun _ => ⟨⟨0, 0⟩, ⟨1, 0⟩⟩

/-- Accept: the guard is decided by interval evaluation and the `then` branch
is positive (kernel `decide`). -/
theorem exIte_accept : checkPos exExprIte exBoxIte = true := by decide

/-- End-to-end: `0 < (if x - 3 < 0 then 2 - x else -1)` for `x ∈ [0,1]`. -/
theorem exIte_end_to_end (x : ℝ) (hx1 : 0 ≤ x) (hx2 : x ≤ 1) :
    0 < (if x - 3 < 0 then 2 - x else -1) := by
  have hmem : ∀ i : Fin 1, (exBoxIte i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    constructor
    · show Dyadic.toReal ⟨0, 0⟩ ≤ x
      rw [Dyadic.toReal_int]
      exact_mod_cast hx1
    · show x ≤ Dyadic.toReal ⟨1, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hx2
  have h := checkPos_sound exExprIte exBoxIte exIte_accept (fun _ => x) hmem
  have hsimp : exExprIte.evalReal (fun _ => x) =
      (if x - 3 < 0 then 2 - x else -1) := by
    simp only [exExprIte, IExpr.evalReal, Dyadic.toReal_def]
    norm_num
  rwa [hsimp] at h

/-! ## `.ln` pilots -/

/-- `log x - 5453/8192` on `[2, 4]`: the `.trans lnK` node (8 `artanh(1/3)`
series terms at granularity `2⁻¹⁶`, `2^k`-reduction via `log2D`), minus the
dyadic constant `5453/8192 ≈ 0.6654 < 2/3`. -/
def exExprLn : IExpr 1 :=
  .sub (.trans .lnK (.var 0) 8 (-16)) (.const ⟨5453, -13⟩)

/-- Box `[2, 4]`. -/
def exBoxLn : Fin 1 → DInterval := fun _ => ⟨⟨2, 0⟩, ⟨4, 0⟩⟩

/-- Accept: `log x - 5453/8192 > 0` on `[2, 4]` (kernel `decide`). -/
theorem exLn_accept : checkPos exExprLn exBoxLn = true := by decide

/-- The evaluated enclosure:
`[4855486394...·2⁻²⁴⁰, 2188007318...·2⁻²⁷⁴]` ≈ `[0.02748, 0.72083]`. -/
theorem exLn_eval : exExprLn.eval exBoxLn
    = some ⟨⟨48554863947538302270195294171722354843220497104995571038467602058838016, -240⟩,
            ⟨21880073182283483966811360749173919189533804515262497370194283916508339591914192910, -274⟩⟩ := by
  have hdivhaccLow0 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 0 + 1))
      ⟨((2 * 0 + 1 : ℕ) : ℤ), 0⟩ ((2 * (0 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -16⟩ := by decide
  have hdivhaccLow1 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 1 + 1))
      ⟨((2 * 1 + 1 : ℕ) : ℤ), 0⟩ ((2 * (1 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -48⟩ := by decide
  have hdivhaccLow2 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 2 + 1))
      ⟨((2 * 2 + 1 : ℕ) : ℤ), 0⟩ ((2 * (2 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -80⟩ := by decide
  have hdivhaccLow3 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 3 + 1))
      ⟨((2 * 3 + 1 : ℕ) : ℤ), 0⟩ ((2 * (3 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -112⟩ := by decide
  have hdivhaccLow4 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 4 + 1))
      ⟨((2 * 4 + 1 : ℕ) : ℤ), 0⟩ ((2 * (4 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -144⟩ := by decide
  have hdivhaccLow5 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 5 + 1))
      ⟨((2 * 5 + 1 : ℕ) : ℤ), 0⟩ ((2 * (5 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -176⟩ := by decide
  have hdivhaccLow6 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 6 + 1))
      ⟨((2 * 6 + 1 : ℕ) : ℤ), 0⟩ ((2 * (6 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -208⟩ := by decide
  have hdivhaccLow7 : Dyadic.divFloorQ ((⟨0, -16⟩ : Dyadic).npow (2 * 7 + 1))
      ⟨((2 * 7 + 1 : ℕ) : ℤ), 0⟩ ((2 * (7 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -240⟩ := by decide
  have haccLow : logAcc (⟨0, -16⟩ : Dyadic) (-16) 8 0 ⟨0, 0⟩ ⟨0, 0⟩
      = some (⟨0, -240⟩, ⟨26959946673427741531515197488526605382048662297355296634326893985793, -240⟩) := by
    calc
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 7 1 ⟨0, -16⟩ ⟨1, -16⟩ := by
        rw [logAcc.eq_2, hdivhaccLow0]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 6 2 ⟨0, -48⟩ ⟨4294967297, -48⟩ := by
        rw [logAcc.eq_2, hdivhaccLow1]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 5 3 ⟨0, -80⟩ ⟨18446744078004518913, -80⟩ := by
        rw [logAcc.eq_2, hdivhaccLow2]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 4 4 ⟨0, -112⟩ ⟨79228162532711081671548469249, -112⟩ := by
        rw [logAcc.eq_2, hdivhaccLow3]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 3 5 ⟨0, -144⟩ ⟨340282367000166625996085689103316680705, -144⟩ := by
        rw [logAcc.eq_2, hdivhaccLow4]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 2 6 ⟨0, -176⟩ ⟨1461501637671185285203851458712368708759249223681, -176⟩ := by
        rw [logAcc.eq_2, hdivhaccLow5]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 1 7 ⟨0, -208⟩ ⟨6277101736848182401506974708411517874814724153223283736577, -208⟩ := by
        rw [logAcc.eq_2, hdivhaccLow6]
        rfl
      _ = logAcc (⟨0, -16⟩ : Dyadic) (-16) 0 8 ⟨0, -240⟩ ⟨26959946673427741531515197488526605382048662297355296634326893985793, -240⟩ := by
        rw [logAcc.eq_2, hdivhaccLow7]
        rfl
  have hdivhaccHigh0 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 0 + 1))
      ⟨((2 * 0 + 1 : ℕ) : ℤ), 0⟩ ((2 * (0 : ℕ) + 1) * (-16) : ℤ) = some ⟨1, -16⟩ := by decide
  have hdivhaccHigh1 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 1 + 1))
      ⟨((2 * 1 + 1 : ℕ) : ℤ), 0⟩ ((2 * (1 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -48⟩ := by decide
  have hdivhaccHigh2 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 2 + 1))
      ⟨((2 * 2 + 1 : ℕ) : ℤ), 0⟩ ((2 * (2 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -80⟩ := by decide
  have hdivhaccHigh3 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 3 + 1))
      ⟨((2 * 3 + 1 : ℕ) : ℤ), 0⟩ ((2 * (3 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -112⟩ := by decide
  have hdivhaccHigh4 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 4 + 1))
      ⟨((2 * 4 + 1 : ℕ) : ℤ), 0⟩ ((2 * (4 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -144⟩ := by decide
  have hdivhaccHigh5 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 5 + 1))
      ⟨((2 * 5 + 1 : ℕ) : ℤ), 0⟩ ((2 * (5 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -176⟩ := by decide
  have hdivhaccHigh6 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 6 + 1))
      ⟨((2 * 6 + 1 : ℕ) : ℤ), 0⟩ ((2 * (6 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -208⟩ := by decide
  have hdivhaccHigh7 : Dyadic.divFloorQ ((⟨1, -16⟩ : Dyadic).npow (2 * 7 + 1))
      ⟨((2 * 7 + 1 : ℕ) : ℤ), 0⟩ ((2 * (7 : ℕ) + 1) * (-16) : ℤ) = some ⟨0, -240⟩ := by decide
  have haccHigh : logAcc (⟨1, -16⟩ : Dyadic) (-16) 8 0 ⟨0, 0⟩ ⟨0, 0⟩
      = some (⟨26959946667150639794667015087019630673637144422540572481103610249216, -240⟩, ⟨53919893340578381326182212575546236055685806719895869115430504235009, -240⟩) := by
    calc
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 7 1 ⟨1, -16⟩ ⟨2, -16⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh0]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 6 2 ⟨4294967296, -48⟩ ⟨8589934593, -48⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh1]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 5 3 ⟨18446744073709551616, -80⟩ ⟨36893488151714070529, -80⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh2]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 4 4 ⟨79228162514264337593543950336, -112⟩ ⟨158456325046975419265092419585, -112⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh3]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 3 5 ⟨340282366920938463463374607431768211456, -144⟩ ⟨680564733921105089459460296535084892161, -144⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh4]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 2 6 ⟨1461501637330902918203684832716283019655932542976, -176⟩ ⟨2923003275002088203407536291428651728415181766657, -176⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh5]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 1 7 ⟨6277101735386680763835789423207666416102355444464034512896, -208⟩ ⟨12554203472234863165342764131619184290917079597687318249473, -208⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh6]
        rfl
      _ = logAcc (⟨1, -16⟩ : Dyadic) (-16) 0 8 ⟨26959946667150639794667015087019630673637144422540572481103610249216, -240⟩ ⟨53919893340578381326182212575546236055685806719895869115430504235009, -240⟩ := by
        rw [logAcc.eq_2, hdivhaccHigh7]
        rfl
  have hchk : Dyadic.ble (⟨1, -16⟩ : Dyadic) ⟨3, -3⟩ = true := by decide
  have hd2 : Dyadic.divFloorQ ((⟨2, -1⟩ : Dyadic).dsub ⟨1, 0⟩) ((⟨2, -1⟩ : Dyadic).add ⟨1, 0⟩) (-16)
      = some ⟨0, -16⟩ := by decide
  have hlog2 : logInterval (⟨2, -1⟩ : Dyadic) 8 (-16) = some ⟨⟨0, -240⟩, ⟨1852673428012738700164557692391128105560532597706638323010163717201225226125326, -274⟩⟩ := by
    unfold logInterval
    rw [hd2]
    dsimp only
    simp only [zero_add]
    rw [hchk, haccLow, haccHigh]
    rfl
  have hd4 : Dyadic.divFloorQ ((⟨4, -2⟩ : Dyadic).dsub ⟨1, 0⟩) ((⟨4, -2⟩ : Dyadic).add ⟨1, 0⟩) (-16)
      = some ⟨0, -16⟩ := by decide
  have hlog4 : logInterval (⟨4, -2⟩ : Dyadic) 8 (-16) = some ⟨⟨0, -240⟩, ⟨1852673428012738700164557692391128105560532597706638323010163717201225226125326, -274⟩⟩ := by
    unfold logInterval
    rw [hd4]
    dsimp only
    simp only [zero_add]
    rw [hchk, haccLow, haccHigh]
    rfl
  have hpos2 : (⟨2, 0⟩ : Dyadic).isPos = true := by decide
  have hpos4 : (⟨4, 0⟩ : Dyadic).isPos = true := by decide
  have hpoint2 : logPoint (⟨2, 0⟩ : Dyadic) 8 (-16) = some ⟨⟨1224655577355317812672749160327866723349967285393905504954131495570636800, -240⟩, ⟨21043591129633111771071483953471157743201782146037909935573242329635175143395295246, -274⟩⟩ := by
    unfold logPoint
    rw [hpos2]
    change (match logInterval (⟨2, -1⟩ : Dyadic) 8 (-16) with
      | some J => some (J.add (iscale log2D 1))
      | none => none) = _
    rw [hlog2]
    rfl
  have hpoint4 : logPoint (⟨4, 0⟩ : Dyadic) 8 (-16) = some ⟨⟨2449311154710635625345498320655733446699934570787811009908262991141273600, -240⟩, ⟨42085329585838210803442803349249924358298003759478113232823474495553149061564465166, -274⟩⟩ := by
    unfold logPoint
    rw [hpos4]
    change (match logInterval (⟨4, -2⟩ : Dyadic) 8 (-16) with
      | some J => some (J.add (iscale log2D 2))
      | none => none) = _
    rw [hlog4]
    rfl
  have hln : lnI (⟨⟨2, 0⟩, ⟨4, 0⟩⟩ : DInterval) 8 (-16)
      = some ⟨⟨1224655577355317812672749160327866723349967285393905504954131495570636800, -240⟩, ⟨42085329585838210803442803349249924358298003759478113232823474495553149061564465166, -274⟩⟩ := by
    unfold lnI
    rw [hpos2, hpoint2, hpoint4]
    rfl
  simp only [exExprLn, exBoxLn, IExpr.eval, transOn]
  rw [hln]
  rfl

set_option linter.constructorNameAsVariable false in

/-- End-to-end: `2/3 < log x` for every real `x ∈ [2, 4]`. -/
theorem exLn_end_to_end (x : ℝ) (hx1 : (2:ℝ) ≤ x) (hx2 : x ≤ 4) :
    2 / 3 < Real.log x := by
  have hmem : ∀ i : Fin 1, (exBoxLn i).mem ((fun _ => x) i) := by
    intro i
    fin_cases i
    show Dyadic.toReal ⟨2, 0⟩ ≤ x ∧ x ≤ Dyadic.toReal ⟨4, 0⟩
    rw [Dyadic.toReal_int, Dyadic.toReal_int]
    exact ⟨hx1, hx2⟩
  have h := IExpr.eval_mem exExprLn exBoxLn (fun _ => x) hmem _ exLn_eval
  obtain ⟨h1, _⟩ := h
  have hsimp : exExprLn.evalReal (fun _ => x) = Real.log x - 5453 / 8192 := by
    simp [exExprLn, IExpr.evalReal, transReal, Dyadic.toReal_def]
    norm_num
  rw [hsimp] at h1
  rw [Dyadic.toReal_def] at h1
  have hkey : (((48554863947538302270195294171722354843220497104995571038467602058838016 : ℤ) : ℝ)
        * (2:ℝ)^(-240:ℤ)) + 5453 / 8192 > 2 / 3 := by
    norm_num
  linarith

#print axioms exLn_accept
#print axioms exLn_eval

end Kepler.Interval
