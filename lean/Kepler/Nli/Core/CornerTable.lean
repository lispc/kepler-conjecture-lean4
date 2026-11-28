/-
Kepler.Nli.Core.CornerTable — the generic **corner table** API.

Lane `nli-corner-table-w1`.  Origin: the sample `TABLE-PROBE` of lane
`qitnpea-table-probe-w1` (`~/c17_backup/lane_snapshots/qitnpea-table-probe-w1/src/T*`),
which showed that a whole corner battery can be discharged by **one rational
table plus one kernel `decide`** (D1 = 3/37 obligations, D5 ≈ 4.9 s / corner).
That sample lived in one namespace `QITNPEATable`; this module keeps the
*reusable* half:

* `RowCert` — one row of a table: a computable `Bool` check on the integer
  corner data, the real-valued quantity it bounds, the rational threshold it
  certifies, and the (once per instance) proof that a passing check yields the
  strict bound;
* `checkRows` / `checkRows_sound` / `checkRows_decide` — the `rows.all check`
  table decision, its **reflection** into the pointwise conjunction (the
  `decide`-to-`Prop` bridge), and its soundness;
* `checkTable` / `checkTable_sound` / `checkTable_decide` — the same for a
  *heterogeneous* table (one certificate per row, the shape every real corner
  battery has: per-corner thresholds differ);
* `cornerLB_two` — the two-row corner bound: two certificates, one `Bool`
  conjunction, both bounds.

What is **not** here, and cannot be: the row-level soundness of the numeric
chain (`rowComp_sound` in the QITNPEA instance).  A generic API can only
consume a proved `check r = true → bound < val r`; producing it needs the
instance's own interval/`dihY`/`gamma4fgcy` development.  The instance module
`Kepler/Nli/Kernels/Qitnpea/QITNPEATable.lean` is the first instantiation and
the template for ox3q1h / ZTG.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.  The table decision is
a plain kernel reduction of a `Bool` (no compiler evaluation).  Measured axiom
profiles (Lean 4.32.2, this lane): the four audited lemmas are all standard
three `[propext, Classical.choice, Quot.sound]` — `[propext, Quot.sound]` from
`List.all_eq_true`, plus `Classical.choice` from the `ℝ` in `RowCert.val` (any
`ℝ`-mentioning statement carries it: probe `probe_real_refl (x : ℝ) : x = x`
= standard three).  `List.all_eq_true` alone, with no `ℝ`, is
`[propext, Quot.sound]` only.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Kepler.Nli

/-- One row of a corner table.

* `check` — the computable check, evaluated in the kernel by `decide`;
* `val`   — the real quantity the row bounds (`gamma4fgcy` at the corner in
  the QITNPEA / ox3q1h / ZTG instances);
* `bound` — the rational threshold the check certifies (a numeral divided by
  a numeral, so the comparison is decidable in `Bool`);
* `sound` — the instance's row-level theorem: a passing check gives the strict
  bound.  Strict (not `≤`) because the check compares dyadic brackets with a
  strict `blt`; use `RowCert.holds_le` where a non-strict bound is wanted. -/
structure RowCert where
  /-- The computable per-row check. -/
  check : List ℤ → Bool
  /-- The real quantity bounded at this row. -/
  val : List ℤ → ℝ
  /-- The certified rational threshold. -/
  bound : ℝ
  /-- Soundness of the check: passing gives the strict bound. -/
  sound : ∀ r : List ℤ, check r = true → bound < val r

namespace RowCert

/-- The bound certified by a passing check (strict form). -/
theorem holds (c : RowCert) {r : List ℤ} (h : c.check r = true) : c.bound < c.val r :=
  c.sound r h

/-- The bound certified by a passing check (non-strict form). -/
theorem holds_le (c : RowCert) {r : List ℤ} (h : c.check r = true) : c.bound ≤ c.val r :=
  le_of_lt (c.sound r h)

end RowCert

/-! ## Tables under a single certificate -/

/-- The whole table under **one** certificate: `rows.all check`. -/
def checkRows (c : RowCert) (rows : List (List ℤ)) : Bool :=
  rows.all c.check

/-- **Reflection** of the table decision: one `Bool` equals the pointwise
conjunction of the row checks.  Instances close the left-hand side with a
single kernel `decide`; this lemma is the bridge to `checkRows_sound`. -/
theorem checkRows_decide (c : RowCert) (rows : List (List ℤ)) :
    checkRows c rows = true ↔ ∀ r ∈ rows, c.check r = true :=
  List.all_eq_true

/-- Soundness of a table decision: all rows pass ⇒ all bounds hold. -/
theorem checkRows_sound (c : RowCert) (rows : List (List ℤ))
    (h : checkRows c rows = true) :
    ∀ r ∈ rows, c.bound < c.val r :=
  fun r hr => c.sound r ((checkRows_decide c rows).mp h r hr)

/-- The two-row table is the pair conjunction (up to the trailing `&& true`). -/
theorem checkRows_pair (c : RowCert) (r₁ r₂ : List ℤ) :
    checkRows c [r₁, r₂] = (c.check r₁ && c.check r₂) := by
  simp [checkRows]

/-- Two-row soundness of a single certificate. -/
theorem checkRows_two_sound (c : RowCert) (r₁ r₂ : List ℤ)
    (h : checkRows c [r₁, r₂] = true) :
    c.bound < c.val r₁ ∧ c.bound < c.val r₂ := by
  rw [checkRows_pair] at h
  cases h₁ : c.check r₁
  · simp [h₁] at h
  · cases h₂ : c.check r₂
    · simp [h₂] at h
    · exact ⟨c.sound r₁ h₁, c.sound r₂ h₂⟩

/-! ## Heterogeneous tables (one certificate per row) -/

/-- A table with a certificate per row — the general corner battery: rows and
thresholds both vary. -/
def checkTable (t : List (RowCert × List ℤ)) : Bool :=
  t.all (fun p : RowCert × List ℤ => p.1.check p.2)

/-- Reflection of a heterogeneous table decision. -/
theorem checkTable_decide (t : List (RowCert × List ℤ)) :
    checkTable t = true ↔ ∀ p ∈ t, p.1.check p.2 = true :=
  List.all_eq_true

/-- Soundness of a heterogeneous table decision. -/
theorem checkTable_sound (t : List (RowCert × List ℤ)) (h : checkTable t = true) :
    ∀ p ∈ t, p.1.bound < p.1.val p.2 :=
  fun p hp => p.1.sound p.2 ((checkTable_decide t).mp h p hp)

/-- A two-entry table is the pair conjunction (up to the trailing `&& true`) —
the bridge that lets an instance keep its own two-row `Bool` and still use
`cornerLB_two`. -/
theorem checkTable_pair (c₁ c₂ : RowCert) (r₁ r₂ : List ℤ) :
    checkTable [(c₁, r₁), (c₂, r₂)] = (c₁.check r₁ && c₂.check r₂) := by
  simp [checkTable]

/-- **The generic two-row corner bound.**  Two certificates, two rows, one
`Bool` conjunction, both bounds.  This is the reusable shape of the sample's
`cornerLB_two`: the kernel cost is the single `c₁.check r₁ && c₂.check r₂`
reduction, the trust is the two `RowCert.sound` proofs. -/
theorem cornerLB_two (c₁ c₂ : RowCert) (r₁ r₂ : List ℤ)
    (h : c₁.check r₁ && c₂.check r₂ = true) :
    c₁.bound < c₁.val r₁ ∧ c₂.bound < c₂.val r₂ := by
  cases h₁ : c₁.check r₁
  · simp [h₁] at h
  · cases h₂ : c₂.check r₂
    · simp [h₂] at h
    · exact ⟨c₁.sound r₁ h₁, c₂.sound r₂ h₂⟩

/-- Table form of `cornerLB_two`, for instances whose `Bool` is `checkTable`. -/
theorem cornerLB_two_table (c₁ c₂ : RowCert) (r₁ r₂ : List ℤ)
    (h : checkTable [(c₁, r₁), (c₂, r₂)] = true) :
    c₁.bound < c₁.val r₁ ∧ c₂.bound < c₂.val r₂ :=
  ⟨checkTable_sound [(c₁, r₁), (c₂, r₂)] h (c₁, r₁) (by simp),
   checkTable_sound [(c₁, r₁), (c₂, r₂)] h (c₂, r₂) (by simp)⟩

end Kepler.Nli

#print axioms Kepler.Nli.checkRows_decide
#print axioms Kepler.Nli.checkRows_sound
#print axioms Kepler.Nli.checkTable_sound
#print axioms Kepler.Nli.cornerLB_two
