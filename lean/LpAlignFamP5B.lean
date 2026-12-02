/-
  LpAlignFamP5B — the shared row templates *are* the semantic literal rows
  (lane `lp-align-share-w1`, generated).

  `litRowP5_eq` is the structural-sharing theorem: every one of the 226
  family rows at precision p equals its shared template (`termsOf*` of the
  slot lists in `LpAlignFamP5A`), definitionally per family (`rfl`).
-/
import LpAlignFamP5A

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

/-- **Shared row template = semantic literal row** at precision p = 5. -/
theorem litRowP5_eq : litRowP5 = fun (f : FamX) (g : GraphData) (i : Nat) =>
    match f with
    | .inl f => liftRow { terms := termsOfF g i (famRowsF5 f), rhs := famRhsF5 f }
    | f => tmplRowX5 f g i := by
  funext f g i
  cases f with
  | inl f => cases f <;> rfl
  | main => rfl
  | RHBHI => rfl
  | RHBLO => rfl
  | azim2_hi => rfl
  | azim2_lo => rfl
  | azim2c => rfl
  | azim2c_neg => rfl
  | azim3_hi => rfl
  | azim3_lo => rfl
  | azim3c => rfl
  | azim3c_neg => rfl
  | crossdiag => rfl
  | perimZ => rfl
  | rhazim2c => rfl
  | rhazim3c => rfl
  | rho_def_neg => rfl
  | sol_hi => rfl
  | sol_lo => rfl
  | tau5h => rfl
  | tau6 => rfl
  | tauB4h => rfl
  | y8_def_neg => rfl
  | y8_hi => rfl
  | y9_def_neg => rfl
  | y9_hi => rfl
  | yapex_sup_flat => rfl
  | yy1 => rfl
  | yy10 => rfl
  | yy11 => rfl
  | yy12 => rfl
  | yy13 => rfl
  | yy14 => rfl
  | yy15 => rfl
  | yy2 => rfl
  | yy3 => rfl
  | yy4 => rfl
  | yy5 => rfl
  | yy6 => rfl
  | yy7 => rfl
  | yy8 => rfl
  | yy9 => rfl
  | ineq0 => rfl
  | ineq1 => rfl
  | ineq2 => rfl
  | ineq3 => rfl
  | ineq4 => rfl
  | ineq5 => rfl
  | ineq6 => rfl
  | ineq7 => rfl
  | ineq8 => rfl
  | ineq9 => rfl
  | ineq10 => rfl
  | ineq11 => rfl
  | ineq12 => rfl
  | ineq13 => rfl
  | ineq14 => rfl
  | ineq15 => rfl
  | ineq16 => rfl
  | ineq17 => rfl
  | ineq18 => rfl
  | ineq19 => rfl
  | ineq20 => rfl
  | ineq21 => rfl
  | ineq22 => rfl
  | ineq23 => rfl
  | ineq24 => rfl
  | ineq25 => rfl
  | ineq26 => rfl
  | ineq27 => rfl
  | ineq28 => rfl
  | ineq29 => rfl
  | ineq30 => rfl
  | ineq31 => rfl
  | ineq32 => rfl
  | ineq33 => rfl
  | ineq34 => rfl
  | ineq35 => rfl
  | ineq36 => rfl
  | ineq37 => rfl
  | ineq38 => rfl
  | ineq39 => rfl
  | ineq40 => rfl
  | ineq41 => rfl
  | ineq42 => rfl
  | ineq43 => rfl
  | ineq44 => rfl
  | ineq45 => rfl
  | ineq46 => rfl
  | ineq47 => rfl
  | ineq48 => rfl
  | ineq49 => rfl
  | ineq50 => rfl
  | ineq51 => rfl
  | ineq52 => rfl
  | ineq53 => rfl
  | ineq54 => rfl
  | ineq55 => rfl
  | ineq56 => rfl
  | ineq57 => rfl
  | ineq58 => rfl
  | ineq59 => rfl
  | ineq60 => rfl
  | ineq61 => rfl
  | ineq62 => rfl
  | ineq63 => rfl
  | ineq64 => rfl
  | ineq65 => rfl
  | ineq66 => rfl
  | ineq67 => rfl
  | ineq68 => rfl
  | ineq69 => rfl
  | ineq70 => rfl
  | ineq73 => rfl
  | ineq74 => rfl
  | ineq75 => rfl
  | ineq76 => rfl
  | ineq77 => rfl
  | ineq78 => rfl
  | ineq79 => rfl
  | ineq80 => rfl
  | ineq81 => rfl
  | ineq82 => rfl
  | ineq83 => rfl
  | ineq84 => rfl
  | ineq85 => rfl
  | ineq86 => rfl
  | ineq88 => rfl
  | ineq89 => rfl
  | ineq90 => rfl
  | ineq91 => rfl
  | ineq92 => rfl
  | ineq93 => rfl
  | ineq94 => rfl
  | ineq95 => rfl
  | ineq96 => rfl
  | ineq97 => rfl
  | ineq98 => rfl
  | ineq99 => rfl
  | ineq100 => rfl
  | ineq101 => rfl
  | ineq102 => rfl
  | ineq103 => rfl
  | ineq104 => rfl
  | ineq105 => rfl
  | ineq116 => rfl
  | ineq117 => rfl
  | ineq118 => rfl

end Kepler.Text.LP.G5
