/-
LocalAuto32 — the ninth micro-file bundle of the appendix-to-Local-Fan
wave (skeleton-first pass). Single source:

  - `scripts/local/MIQMCSN.hl` (3469 ln, 5 defs + 114 thms; the file's
    `SCS_TAC` is a HOL *tactic* (rewrite bag), not a theorem, and is
    absorbed into the Lean `simp [isScsV39, mkUnadornedV39, psort,
    funlistV39, ...]` expansions) — the terminal `MMs`-decay chain:
    the five prime/quasi systems (`scs_3T4_prime2`, `scs_3T3_prime`,
    `scs_3M1_prime`, `scs_4M8_02`, `scs_4M8_13`), their `is_scs` /
    `scs_basic` / `scs_k` / `J`-empty verifications, the
    prime-to-standard `BB`/`MM`/arrow steps for the 3-row systems, the
    `scs_stab_diag` slicing chains for `scs_4M7`/`scs_4M8`, the
    `main_nonlinear_terminal_v11` extremal dichotomies
    (`EXTREMAL_SCS_4M6`, `MIN_NOT_STAND_4M7/4M8`), the 4M6/4M7/4M8
    one-step arrows, and the headline `MIQMCSN`:
    `scs_arrow_v39 {scs_4M8} {scs_4M6', scs_3T7, scs_3T4}`.

Encoding:
- HOL `real^3` <-> `V3` (Kepler.Geom); `dist(v i,v j)` <->
  `dist (v i) (v j)`; `&2` <-> `(2:ℝ)`; `#0.513` <-> `0.513`;
  `#3.62` <-> `3.62`; `F` (HOL false) <-> `False`.
- All toolkit defs (`ScsV39`, `isScsV39`, `unadornedV39`,
  `mkUnadornedV39`, `funlistV39`, `psort`, `BBsV39`, `MMsV39`,
  `scsBasicV39`, `scsDiag`, `scsArrowV39`, `scsStabDiagV39`,
  `scsHalfSliceV39`, `scsPropEquV39`, `scsOppV39`, `peropp`,
  `peropp2`, `main_nonlinear_terminal_v11`, the concrete systems
  `scs4T3..scs4M8`) are already ported in `Kepler.Text.LocalAuto1`
  (camelCase); `h0 = 1.26` lives in `Kepler.Text.PackingAuto2`,
  `cstab = 3.01` in `Kepler.Text.LocalAuto1`.
- HOL `scs_k_v39 s` <-> `s.k`; `scs_a_v39 s i j` <-> `s.a i j`;
  `scs_J_v39 s i j` <-> `s.J i j`; `MMs_v39 s = {}` <->
  `MMsV39 s = ∅`; `MMs_v39 s v` <-> `v ∈ MMsV39 s`.
- HOL set-builders `{f i j | scs_diag 4 i j}` <->
  `{s | ∃ i j, scsDiag 4 i j ∧ s = f i j}`; `{a,b,c}` <-> `{a, b, c}`;
  `UNION` <-> `∪`.
- Same-wave workers own LocalAuto28-31/33 (MIQMCSN neighbours); they
  are NOT imported. `scs_3T4_prime` (HIJQAHA.hl:510, not yet ported by
  any earlier lane) is carried here as the `_p32` copy
  `scs3T4Prime_p32` with a NEEDS marker.
- No `native_decide`; proved items are definitional foldings (`rfl`),
  `psort`/`funlistV39` evaluation, and mod/order arithmetic. The
  `is_scs_v39` verifications, the stability kit (`YRTAFYH` consumers)
  and the `main_nonlinear_terminal_v11` giants are `sorry`.

FILE MAP
  Section 0 (defs): `scs3T4Prime2`, `scs3T3Prime`, `scs3M1Prime`,
    `scs4M8_02`, `scs4M8_13` (MIQMCSN.hl:82-116) plus the foreign
    `scs3T4Prime_p32` copy (HIJQAHA.hl:510).
  Section 1 (arithmetic helpers): `PSORT_5_EXPLICIT_p32` (proved),
    `small_nz_p32` (proved), `mod_prep_p32` (proved),
    `suc_ex_p32` (proved).
  Section 2 (IS_SCS): `SCS_4T3_IS_SCS_p32`,
    `SCS_4M8_02_IS_SCS_p32`, `SCS_4M8_13_IS_SCS_p32`,
    `SCS_3T4_prime2_IS_SCS_p32`, `SCS_3T3_prime_IS_SCS_p32`,
    `SCS_3M1_prime_IS_SCS_p32`, `SCS_3T7_IS_SCS_p32` (all sorry).
  Section 3 (BASIC/K/J kit): `*_BASIC_p32` (proved, definitional),
    `K_SCS_*_p32` (proved, rfl), `J_SCS_*_p32` (proved, rfl);
    3T4-prime/3T3-prime/3M1-prime BB/MM/arrow steps (sorry);
    4M7/4M8 stab-diag BB/MM steps (sorry).
  Section 4 (4M7 slices): `SET_STAB_4M7_p32` (proved),
    `EXPAND_STAB_DIAG_4M7_p32`, `SET_EQ_DIAG_STAB_4M7_p32`,
    `SCS_4M7_SLICE_13_p32`, `SCS_4M7_SLICE_13_ARROW_3T4_p32`,
    `SCS_4M7_SLICE_02_p32`, `SCS_4M7_SLICE_02_ARROW_3T3_3M1_p32`,
    `STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32` (sorry).
  Section 5 (4M8 slices): `SET_STAB_4M8_p32` (proved),
    `EXPAND_STAB_DIAG_4M8_p32` (proved), `PROP_OPP_DIAG_4M8_13_p32`
    (proved, 16-cell reflection sweeps),
    `SET_EQ_DIAG_STAB_4M8_p32`, `STAB_4M8_02_ARROW_4M8_13_p32`,
    `SCS_4M8_SLICE_13_p32`, `SCS_4M8_SLICE_13_ARROW_3T4_p32`,
    `SCS_4M8_SLICE_02_ARROW_3T4_p32`, `SET_STAB_4M8_ARROW_3T4_p32`
    (sorry).
  Section 6 (4M6): `h0_LT_B_SCS_4M6_p32` (proved),
    `SCS_4M6_STAND_OR_PRO_p32` (proved), `SCS_4M6_STAND_p32`
    (proved), `h0_CSTAB_LT_4_p32` (proved), `EXTREMAL_SCS_4M6_p32`,
    `BB_4M6_IMP_scs_4T3_p32`, `MM_4M6_IMP_MM_4T3_p32`,
    `SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32`, `NWDGKXH_p32` (sorry).
  Section 7 (4M7): `h0_LT_B_SCS_4M7_p32` (proved),
    `SCS_4M7_STAND_OR_PRO_p32` (proved), `SCS_4M7_STAND_p32`
    (proved), `MIN_NOT_STAND_4M7_p32` .. `SCS_4M7_ARROW_STAB_4M7_4M6_p32`
    (sorry), `K_SCS_OPP_4M6_p32` (proved),
    `SCS_4M6_OPP_IS_SCS_p32` (proved, 21-conjunct peropp2 sweep),
    `YOBIMPP_p32` (sorry).
  Section 8 (4M8): `h0_LT_B_SCS_4M8_p32` (proved),
    `SCS_4M8_STAND_OR_PRO_p32` (proved), `SCS_4M8_STAND_p32`
    (proved), `MIN_NOT_STAND_4M8_p32` .. `SCS_4M8_ARROW_STEP_ONE_p32`
    (sorry).
  Section 9 (diag + half-slice kit): `SCS_DIAG_SCS_4M8_02_02_p32`,
    `SCS_DIAG_SCS_4M8_02_13_p32`, `SCS_DIAG_SCS_4M8_13_13_p32`
    (proved, decide), `STAB_4M8_02_SCS_p32`, `STAB_4M8_13_SCS_p32`
    (sorry), `BASIC_HALF_SLICE_p32` (proved), `D_HALF_SLICE1_p32`
    (proved), `J_SCS_3T7_OPP_PROP_p32`, `J_SCS_3T7_OPP_p32`
    (proved).
  Section 10 (3T7 chain + MIQMCSN): `SCS_4M8_02_SLICE_02_p32`,
    `SCS_4M8_13_SLICE_13_p32`, `SCS_4M8_13_ARROW_3T7_p32`,
    `K_SCS_OPP_3T7_p32` (proved), `SCS_3T7_OPP_IS_SCS_p32`,
    `SCS_4M8_13_ARROW_3T7_OPP_p32`, `PROP_OPP_4M8_13_p32`,
    `SCS_4M8_02_ARROW_4M8_13_p32`, `SCS_4M8_02_ARROW_3T7_p32`,
    `MIQMCSN_p32` (sorry).

  DISCHARGES: every `sorry` carries a NEEDS note naming the blocking
  HOL input (stability kit / nonlinear terminal / FZIOTEF chains);
  the proved items use definitional folding and arithmetic only.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto23
import Kepler.Text.LocalAuto29
import Kepler.Text.LocalAuto33
import Kepler.Text.Local.Vasyyau.VasMasterKit
import Mathlib

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
set_option linter.unusedVariables false

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Section 0: the five systems (MIQMCSN.hl:82-116) -/

/-- HOL `scs_3T4_prime2` (MIQMCSN.hl:82). -/
noncomputable def scs3T4Prime2 : ScsV39 :=
  mkUnadornedV39 3 0.2759
    (funlistV39 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), 2 * h0)] cstab 3)

/-- HOL `scs_3T3_prime` (MIQMCSN.hl:91). -/
noncomputable def scs3T3Prime : ScsV39 :=
  mkUnadornedV39 3 0.476
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (funlistV39 [] cstab 3)

/-- HOL `scs_3M1_prime` (MIQMCSN.hl:100). -/
noncomputable def scs3M1Prime : ScsV39 :=
  mkUnadornedV39 3 0.103
    (funlistV39 [((0, 1), cstab)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)

/-- HOL `scs_4M8_02` (MIQMCSN.hl:107). -/
noncomputable def scs4M8_02 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 3.62),
      ((1, 3), 6)] 2 4)

/-- HOL `scs_4M8_13` (MIQMCSN.hl:113). -/
noncomputable def scs4M8_13 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6),
      ((1, 3), 3.62)] 2 4)

/-- HOL `scs_3T4_prime` (HIJQAHA.hl:510; `_p32` copy — the Hexagons lane
owns the canonical port; NEEDS Kepler.Text Hijqaha to replace this). -/
noncomputable def scs3T4Prime_p32 : ScsV39 :=
  mkUnadornedV39 3 0.2759
    (funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), 2 * h0)] cstab 3)

/-! ## Section 1: arithmetic helpers (MIQMCSN.hl:120-200) -/

/-- HOL `PSORT_5_EXPLICIT` (MIQMCSN.hl:120). -/
theorem PSORT_5_EXPLICIT_p32 :
    psort 5 (0, 0) = (0, 0) ∧ psort 5 (1, 1) = (1, 1) ∧
    psort 5 (2, 2) = (2, 2) ∧ psort 5 (3, 3) = (3, 3) ∧
    psort 5 (4, 4) = (4, 4) ∧ psort 5 (0, 1) = (0, 1) ∧
    psort 5 (0, 2) = (0, 2) ∧ psort 5 (0, 3) = (0, 3) ∧
    psort 5 (0, 4) = (0, 4) ∧ psort 5 (1, 0) = (0, 1) ∧
    psort 5 (1, 2) = (1, 2) ∧ psort 5 (1, 3) = (1, 3) ∧
    psort 5 (1, 4) = (1, 4) ∧ psort 5 (2, 0) = (0, 2) ∧
    psort 5 (2, 1) = (1, 2) ∧ psort 5 (2, 3) = (2, 3) ∧
    psort 5 (2, 4) = (2, 4) ∧ psort 5 (3, 0) = (0, 3) ∧
    psort 5 (3, 1) = (1, 3) ∧ psort 5 (3, 2) = (2, 3) ∧
    psort 5 (3, 4) = (3, 4) ∧ psort 5 (4, 0) = (0, 4) ∧
    psort 5 (4, 1) = (1, 4) ∧ psort 5 (4, 2) = (2, 4) ∧
    psort 5 (4, 3) = (3, 4) ∧ psort 5 (4, 5) = (0, 4) ∧
    psort 5 (3, 5) = (0, 3) ∧ psort 5 (2, 5) = (0, 2) ∧
    psort 5 (1, 5) = (0, 1) ∧ psort 5 (5, 1) = (0, 1) ∧
    psort 5 (5, 2) = (0, 2) ∧ psort 5 (5, 3) = (0, 3) ∧
    psort 5 (5, 4) = (0, 4) ∧ psort 5 (5, 5) = (0, 0) ∧
    psort 5 (5, 6) = (0, 1) ∧ psort 5 (5, 7) = (0, 2) ∧
    psort 5 (4, 6) = (1, 4) ∧ psort 5 (6, 4) = (1, 4) ∧
    psort 5 (6, 5) = (0, 1) ∧ psort 5 (6, 7) = (1, 2) ∧
    psort 5 (7, 5) = (0, 2) ∧ psort 5 (7, 6) = (1, 2) ∧
    psort 5 (7, 7) = (2, 2) ∧ psort 5 (6, 6) = (1, 1) ∧
    psort 4 (3, 4) = (0, 3) ∧ psort 3 (2, 0) = (0, 2) ∧
    psort 3 (2, 1) = (1, 2) ∧ psort 3 (1, 0) = (0, 1) ∧
    psort 4 (0, 0) = (0, 0) ∧ psort 4 (1, 1) = (1, 1) ∧
    psort 4 (2, 2) = (2, 2) ∧ psort 4 (3, 3) = (3, 3) ∧
    psort 4 (4, 3) = (0, 3) ∧ psort 4 (4, 4) = (0, 0) ∧
    psort 4 (0, 2) = (0, 2) ∧ psort 4 (4, 5) = (0, 1) ∧
    psort 4 (5, 4) = (0, 1) ∧ psort 4 (5, 5) = (1, 1) ∧
    psort 4 (1, 4) = (0, 1) ∧ psort 4 (2, 5) = (1, 2) ∧
    psort 4 (3, 6) = (2, 3) := by
  repeat' constructor

/-- HOL `small_nz` (MIQMCSN.hl:186). -/
theorem small_nz_p32 :
    (1:ℕ) ≠ 0 ∧ (2:ℕ) ≠ 0 ∧ (3:ℕ) ≠ 0 ∧ (4:ℕ) ≠ 0 ∧ (5:ℕ) ≠ 0 ∧ (6:ℕ) ≠ 0 :=
  by decide

/-- HOL `mod_prep` (MIQMCSN.hl:190). -/
theorem mod_prep_p32 (i k : ℕ) :
    i + 3 = 1 * 3 + i ∧ i + 4 = 1 * 4 + i ∧ i + 5 = 1 * 5 + i ∧
    i + 6 = 1 * 6 + i ∧ (1 * k + i + 1) = 1 * k + (i + 1) := by
  constructor <;> omega

/-- HOL `suc_ex` (MIQMCSN.hl:195). -/
theorem suc_ex_p32 :
    (0:ℕ) + 1 = 1 ∧ 1 + 1 = 2 ∧ 2 + 1 = 3 ∧ 3 + 1 = 4 ∧ 4 + 1 = 5 ∧
    5 + 1 = 6 ∧ 6 + 1 = 7 ∧ 7 + 1 = 8 := by
  decide

/-! ### `_p32` substrate: `funlist_v39` mod invariance -/

/-- `funlist_v39` only sees its indices through `psort k`, hence is
mod-`k` invariant in both arguments (HOL `CHANGE_A_SCS_MOD` kit). -/
theorem funlist_mod_p32 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ)
    (hk : k ≠ 0) :
    funlistV39 data d k i j = funlistV39 data d k (i % k) (j % k) := by
  unfold funlistV39
  rw [PSORT_MOD k i j hk, Nat.mod_mod i k, Nat.mod_mod j k]

/-- Mod-`k` invariance along a step edge `(i, i + 1)`. -/
theorem funlist_step_mod_p32 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i : ℕ)
    (hk : k ≠ 0) :
    funlistV39 data d k i (i + 1) = funlistV39 data d k (i % k) (i % k + 1) := by
  unfold funlistV39
  rw [(PSORT_MOD k i (i + 1) hk).symm,
    (Nat.ModEq.add (Nat.mod_modEq i k) (Nat.ModEq.refl 1)).symm,
    (PSORT_MOD k (i % k) (i % k + 1) hk).symm,
    Nat.mod_mod i k]

/-- `peropp2` tables are `Periodic2` (hexagons `OPP_IS_SCS` kit piece). -/
private theorem la32periodic2_peropp2 {α : Sort u} (f : ℕ → ℕ → α) (k : ℕ) :
    Periodic2 (peropp2 f k) k := by
  intro i j
  simp [peropp2, Nat.add_mod_right]

/-! ### `_p32` substrate: `funlist_v39` symmetry, `is_scs_v39` skeleton,
prime-system table comparisons (k7slice-w1, 2026-11-14) -/

/-! ### scratch: prime-region proofs -/

/-- `funlist_v39` table symmetry in its pair argument. -/
private theorem la32funlist_symm (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) :
    funlistV39 data d k i j = funlistV39 data d k j i := by
  unfold funlistV39
  rw [psort_swap_p20 k i j]
  by_cases h : i % k = j % k
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem la32funlist3_symm (la lb : List ((ℕ × ℕ) × ℝ)) (da db : ℝ) :
    ∀ i j, funlistV39 la da 3 i j = funlistV39 la da 3 j i ∧
      funlistV39 lb db 3 i j = funlistV39 lb db 3 j i :=
  fun i j => ⟨la32funlist_symm _ _ _ _ _, la32funlist_symm _ _ _ _ _⟩

/-- Shared 21-conjunct skeleton for funlist-table registries. -/
private theorem la32isScs_mkFunlist {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}
    (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (hd : d < 0.9)
    (hpa : Periodic2 a k) (hpb : Periodic2 b k)
    (hsymm : ∀ i j, a i j = a j i ∧ b i j = b j i)
    (hdom : ∀ i j, a i j ≤ b i j)
    (hdiag0 : ∀ i, a i i = 0)
    (h2a : ∀ i j, i < k ∧ j < k ∧ i ≠ j → 2 ≤ a i j)
    (hb3 : ∀ i, k = 3 → b i (i + 1) < 4)
    (hble : ∀ i, 3 < k → b i (i + 1) ≤ cstab)
    (hcard : {i | i < k ∧ (2 * h0 < b i (i + 1) ∨ 2 < a i (i + 1))}.ncard + k ≤ 6) :
    isScsV39 (mkUnadornedV39 k d a b) := by
  unfold isScsV39
  simp only [mkUnadornedV39]
  refine ⟨hd, hk3, hk6, periodic_empty k, periodic_empty k, periodic_empty k,
    periodic_empty k, hpa, hpa, hpb, hpb, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, hdiag0,
    h2a, hb3, hble, fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, hcard⟩
  · intro i j
    obtain ⟨h1, h2⟩ := hsymm i j
    exact ⟨h1, h1, h2, h2, trivial⟩
  · intro i j
    exact ⟨le_refl _, hdom i j, le_refl _⟩

/-- The edge's residue triple. -/
private theorem la32tri (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega

/-- Cardinality slack: any subset of `{0,1,2}` has `ncard + 3 ≤ 6`. -/
private theorem la32ncard3 (S : Set ℕ) (h : ∀ i, i ∈ S → i < 3) : S.ncard + 3 ≤ 6 := by
  have hsub : S ⊆ ({0, 1, 2} : Set ℕ) := by
    intro i hi
    have h3 := h i hi
    interval_cases i <;> simp
  have hfin : ({0, 1, 2} : Set ℕ).Finite := Set.toFinite _
  have hle := Set.ncard_le_ncard hsub hfin
  have hc : ({0, 1, 2} : Set ℕ).ncard = 3 := by
    have h0 : (0 : ℕ) ∉ ({1, 2} : Set ℕ) := by simp
    have h1 : (1 : ℕ) ∉ ({2} : Set ℕ) := by simp
    rw [show ({0, 1, 2} : Set ℕ) = insert 0 (insert 1 {2}) from rfl,
      Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_singleton]
  omega

/-- Pointwise `a`-table comparison 3T4-prime2 vs 3T4. -/
private theorem la32a3T4p2 (i j : ℕ) : scs3T4.a i j ≤ scs3T4Prime2.a i j := by
  simp only [scs3T4, scs3T4Prime2, mkUnadornedV39]
  show funlistV39 [((0, 1), 2)] (2 * h0) 3 i j ≤
    funlistV39 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3 i j
  rw [funlist_mod_p32 [((0, 1), 2)] (2 * h0) 3 i j (by omega),
    funlist_mod_p32 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3 i j (by omega)]
  rcases la32tri i with hi | hi | hi <;> rcases la32tri j with hj | hj | hj <;>
    simp only [hi, hj] <;>
    simp [funlistV39, psort, assocdV39] <;>
    first | omega | norm_num [h0, cstab]

private theorem la32b3T4p2 (i j : ℕ) : scs3T4.b i j = scs3T4Prime2.b i j := rfl

/-- Pointwise `a`-table comparison 3T3-prime vs 3T3. -/
private theorem la32a3T3p (i j : ℕ) : scs3T3.a i j ≤ scs3T3Prime.a i j := by
  simp only [scs3T3, scs3T3Prime, mkUnadornedV39]
  show funlistV39 ([] : List ((ℕ × ℕ) × ℝ)) (2 * h0) 3 i j ≤
    funlistV39 [((0, 1), cstab)] (2 * h0) 3 i j
  rw [funlist_mod_p32 ([] : List ((ℕ × ℕ) × ℝ)) (2 * h0) 3 i j (by omega),
    funlist_mod_p32 [((0, 1), cstab)] (2 * h0) 3 i j (by omega)]
  rcases la32tri i with hi | hi | hi <;> rcases la32tri j with hj | hj | hj <;>
    simp only [hi, hj] <;>
    simp [funlistV39, psort, assocdV39] <;>
    first | omega | norm_num [h0, cstab]

private theorem la32b3T3p (i j : ℕ) : scs3T3.b i j = scs3T3Prime.b i j := rfl

/-- Pointwise `a`-table comparison 3M1-prime vs 3M1. -/
private theorem la32a3M1p (i j : ℕ) : scs3M1.a i j ≤ scs3M1Prime.a i j := by
  simp only [scs3M1, scs3M1Prime, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0)] 2 3 i j ≤
    funlistV39 [((0, 1), cstab)] 2 3 i j
  rw [funlist_mod_p32 [((0, 1), 2 * h0)] 2 3 i j (by omega),
    funlist_mod_p32 [((0, 1), cstab)] 2 3 i j (by omega)]
  rcases la32tri i with hi | hi | hi <;> rcases la32tri j with hj | hj | hj <;>
    simp only [hi, hj] <;>
    simp [funlistV39, psort, assocdV39] <;>
    first | omega | norm_num [h0, cstab]

private theorem la32b3M1p (i j : ℕ) : scs3M1.b i j = scs3M1Prime.b i j := rfl

/-- BB transfer across a table domination pair. -/
private theorem la32BB_transfer {s t : ScsV39} (v : ℕ → V3)
    (hk : s.k = t.k) (ha : ∀ i j, s.a i j ≤ t.a i j)
    (hb : ∀ i j, s.b i j = t.b i j)
    (h : BBsV39 t v) : BBsV39 s v := by
  obtain ⟨hann, hper, hbnd, hfan⟩ := h
  refine ⟨hann, ?_, ?_, ?_⟩
  · rw [hk]; exact hper
  · intro i j
    obtain ⟨h1, h2⟩ := hbnd i j
    refine ⟨le_trans (ha i j) h1, ?_⟩
    rwa [hb i j]
  · rcases hfan with h3 | h5
    · exact Or.inl (by omega)
    · exact Or.inr h5

theorem la32BB_3T4_prime2_IMP_scs_3T4_p32 (v : ℕ → V3)
    (h : BBsV39 scs3T4Prime2 v) : BBsV39 scs3T4 v :=
  la32BB_transfer (s := scs3T4) (t := scs3T4Prime2) v rfl la32a3T4p2 la32b3T4p2 h

theorem la32BB_3T3_prime_IMP_scs_3T3_p32 (v : ℕ → V3)
    (h : BBsV39 scs3T3Prime v) : BBsV39 scs3T3 v :=
  la32BB_transfer (s := scs3T3) (t := scs3T3Prime) v rfl la32a3T3p la32b3T3p h

theorem la32BB_3M1_prime_IMP_scs_3M1_p32 (v : ℕ → V3)
    (h : BBsV39 scs3M1Prime v) : BBsV39 scs3M1 v :=
  la32BB_transfer (s := scs3M1) (t := scs3M1Prime) v rfl la32a3M1p la32b3M1p h

/-- `is_scs_v39` for the 3T4-prime2 system (MIQMCSN.hl:549). -/
private theorem la32IS_SCS_3T4_prime2 : isScsV39 scs3T4Prime2 := by
  refine la32isScs_mkFunlist (k := 3) (d := 0.2759)
    (a := funlistV39 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3)
    (b := funlistV39 [((0, 1), 2 * h0)] cstab 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (la32funlist3_symm _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      apply la32ncard3
      intro i hi
      exact hi.1)

/-- `is_scs_v39` for the 3T3-prime system (MIQMCSN.hl:621). -/
private theorem la32IS_SCS_3T3_prime : isScsV39 scs3T3Prime := by
  refine la32isScs_mkFunlist (k := 3) (d := 0.476)
    (a := funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (b := funlistV39 ([] : List ((ℕ × ℕ) × ℝ)) cstab 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (la32funlist3_symm _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 ([] : List ((ℕ × ℕ) × ℝ)) cstab 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      apply la32ncard3
      intro i hi
      exact hi.1)

/-- `is_scs_v39` for the 3M1-prime system (MIQMCSN.hl:694). -/
private theorem la32IS_SCS_3M1_prime : isScsV39 scs3M1Prime := by
  refine la32isScs_mkFunlist (k := 3) (d := 0.103)
    (a := funlistV39 [((0, 1), cstab)] 2 3)
    (b := funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (la32funlist3_symm _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      apply la32ncard3
      intro i hi
      exact hi.1)

/-! ## Section 2: `is_scs_v39` verifications (MIQMCSN.hl:213-840) -/

/-- HOL `SCS_4T3_IS_SCS` (MIQMCSN.hl:213). -/
theorem SCS_4T3_IS_SCS_p32 : isScsV39 scs4T3 := by
  refine la32isScs_mkFunlist (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (fun i j => ⟨la32funlist_symm _ _ _ _ _, la32funlist_symm _ _ _ _ _⟩)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4 i (i + 1)
          (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hsub : {i | i < 4 ∧ (2 * h0 <
            funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4
            i (i + 1))} ⊆ ({0} : Set ℕ) := by
        intro i hi
        obtain ⟨h4, hc⟩ := hi
        simp only [Set.mem_singleton_iff]
        by_contra hne
        interval_cases i
        · exact absurd rfl hne
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
      have hfin : ({0} : Set ℕ).Finite := Set.toFinite _
      have hle := Set.ncard_le_ncard hsub hfin
      have hc0 : ({0} : Set ℕ).ncard = 1 := Set.ncard_singleton 0
      omega)
  -- DISCHARGED (k6-finish-w1, 2026-11-14): `la32isScs_mkFunlist` skeleton
  -- (`k = 4`, `d = 0.513`) + 16-cell table sweeps (`hdom`/`h2a`/`hble`)
  -- + card set contained in `{0}` (`ncard + 4 ≤ 6`).

/-- HOL `SCS_4M8_02_IS_SCS` (MIQMCSN.hl:320). -/
theorem SCS_4M8_02_IS_SCS_p32 : isScsV39 scs4M8_02 := by
  refine la32isScs_mkFunlist (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 3.62),
      ((1, 3), 6)] 2 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (fun i j => ⟨la32funlist_symm _ _ _ _ _, la32funlist_symm _ _ _ _ _⟩)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 3.62),
          ((1, 3), 6)] 2 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hsub : {i | i < 4 ∧ (2 * h0 <
            funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 3.62),
              ((1, 3), 6)] 2 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
            ((1, 3), cstab)] 2 4 i (i + 1))} ⊆ ({0, 2} : Set ℕ) := by
        intro i hi
        obtain ⟨h4, hc⟩ := hi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        interval_cases i
        · exact Or.inl rfl
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
        · exact Or.inr rfl
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
      have hfin : ({0, 2} : Set ℕ).Finite := Set.toFinite _
      have hle := Set.ncard_le_ncard hsub hfin
      have hc2 : ({0, 2} : Set ℕ).ncard = 2 := by
        have h0mem : (0 : ℕ) ∉ ({2} : Set ℕ) := by simp
        rw [show ({0, 2} : Set ℕ) = insert 0 {2} from rfl,
          Set.ncard_insert_of_notMem h0mem, Set.ncard_singleton]
      omega)
  -- DISCHARGED (k8slice-w1, 2026-11-14): `la32isScs_mkFunlist` skeleton
  -- (`k = 4`, `d = 0.513`) + 16-cell table sweeps + card set `{0, 2}`
  -- (`ncard + 4 ≤ 6`).

/-- HOL `SCS_4M8_13_IS_SCS` (MIQMCSN.hl:434). -/
theorem SCS_4M8_13_IS_SCS_p32 : isScsV39 scs4M8_13 := by
  refine la32isScs_mkFunlist (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6),
      ((1, 3), 3.62)] 2 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (fun i j => ⟨la32funlist_symm _ _ _ _ _, la32funlist_symm _ _ _ _ _⟩)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6),
          ((1, 3), 3.62)] 2 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hsub : {i | i < 4 ∧ (2 * h0 <
            funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6),
              ((1, 3), 3.62)] 2 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
            ((1, 3), cstab)] 2 4 i (i + 1))} ⊆ ({0, 2} : Set ℕ) := by
        intro i hi
        obtain ⟨h4, hc⟩ := hi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        interval_cases i
        · exact Or.inl rfl
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
        · exact Or.inr rfl
        · simp [funlistV39, psort, assocdV39] at hc
          norm_num [h0, cstab] at hc
      have hfin : ({0, 2} : Set ℕ).Finite := Set.toFinite _
      have hle := Set.ncard_le_ncard hsub hfin
      have hc2 : ({0, 2} : Set ℕ).ncard = 2 := by
        have h0mem : (0 : ℕ) ∉ ({2} : Set ℕ) := by simp
        rw [show ({0, 2} : Set ℕ) = insert 0 {2} from rfl,
          Set.ncard_insert_of_notMem h0mem, Set.ncard_singleton]
      omega)
  -- DISCHARGED (k8slice-w1, 2026-11-14): same skeleton, `3.62` in the
  -- `(1, 3)` slot instead of the `(0, 2)` slot.

/-- HOL `SCS_3T4_prime2_IS_SCS` (MIQMCSN.hl:549). -/
theorem SCS_3T4_prime2_IS_SCS_p32 : isScsV39 scs3T4Prime2 :=
  la32IS_SCS_3T4_prime2
  -- DISCHARGED (k7slice-w1, 2026-11-14): `la32isScs_mkFunlist` skeleton +
  -- 9-cell `k = 3` residue sweep over the `FUNLIST_EXPLICIT` tables.

/-- HOL `SCS_3T3_prime_IS_SCS` (MIQMCSN.hl:621). -/
theorem SCS_3T3_prime_IS_SCS_p32 : isScsV39 scs3T3Prime :=
  la32IS_SCS_3T3_prime
  -- DISCHARGED (k7slice-w1, 2026-11-14): same skeleton, `cstab` edge slot.

/-- HOL `SCS_3M1_prime_IS_SCS` (MIQMCSN.hl:694). -/
theorem SCS_3M1_prime_IS_SCS_p32 : isScsV39 scs3M1Prime :=
  la32IS_SCS_3M1_prime
  -- DISCHARGED (k7slice-w1, 2026-11-14): same skeleton, `2`-edge a-table.

/-- HOL `SCS_3T7_IS_SCS` (MIQMCSN.hl:766). -/
theorem SCS_3T7_IS_SCS_p32 : isScsV39 scs3T7 := by
  refine la32isScs_mkFunlist (k := 3) (d := 0.2565)
    (a := funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3)
    (b := funlistV39 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (la32funlist3_symm _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3
          i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      apply la32ncard3
      intro i hi
      exact hi.1)
  -- DISCHARGED (k8slice-w1, 2026-11-14): `la32isScs_mkFunlist` skeleton
  -- (`k = 3`, `d = 0.2565`) + 9-cell table sweeps; `3.62` edge sits in the
  -- `b (i (i+1)) < 4` residue sweep; card bound is `la32ncard3`.

/-! ## Section 3: BASIC / K / J kit (MIQMCSN.hl:841-916) -/

/-- HOL `SCS_3T4_prime2_BASIC` (MIQMCSN.hl:841). -/
theorem SCS_3T4_prime2_BASIC_p32 : scsBasicV39 scs3T4Prime2 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_3T4_prime2` (MIQMCSN.hl:844). -/
theorem K_SCS_3T4_prime2_p32 : scs3T4Prime2.k = 3 := rfl

/-- HOL `J_SCS_3T4_prime2` (MIQMCSN.hl:847). -/
theorem J_SCS_3T4_prime2_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T4Prime2 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T4_prime2_1` (MIQMCSN.hl:850). -/
theorem J_SCS_3T4_prime2_1_p32 (i1 j : ℕ) :
    scs3T4Prime2.J i1 j = False := rfl

/-- HOL `SCS_3T7_BASIC` (MIQMCSN.hl:853). -/
theorem SCS_3T7_BASIC_p32 : scsBasicV39 scs3T7 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_3T7` (MIQMCSN.hl:856). -/
theorem K_SCS_3T7_p32 : scs3T7.k = 3 := rfl

/-- HOL `J_SCS_3T7` (MIQMCSN.hl:859). -/
theorem J_SCS_3T7_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T7 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T7_1` (MIQMCSN.hl:864). -/
theorem J_SCS_3T7_1_p32 (i1 j : ℕ) :
    scs3T7.J i1 j = False := rfl

/-- HOL `SCS_3T3_prime_BASIC` (MIQMCSN.hl:867). -/
theorem SCS_3T3_prime_BASIC_p32 : scsBasicV39 scs3T3Prime :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_3T3_prime` (MIQMCSN.hl:870). -/
theorem K_SCS_3T3_prime_p32 : scs3T3Prime.k = 3 := rfl

/-- HOL `J_SCS_3T3_prime` (MIQMCSN.hl:873). -/
theorem J_SCS_3T3_prime_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T3Prime i).J i1 j = False := rfl

/-- HOL `SCS_3M1_prime_BASIC` (MIQMCSN.hl:877). -/
theorem SCS_3M1_prime_BASIC_p32 : scsBasicV39 scs3M1Prime :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_3M1_prime` (MIQMCSN.hl:880). -/
theorem K_SCS_3M1_prime_p32 : scs3M1Prime.k = 3 := rfl

/-- HOL `J_SCS_3M1_prime` (MIQMCSN.hl:883). -/
theorem J_SCS_3M1_prime_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs3M1Prime i).J i1 j = False := rfl

/-- HOL `SCS_4T3_BASIC` (MIQMCSN.hl:887). -/
theorem SCS_4T3_BASIC_p32 : scsBasicV39 scs4T3 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4T3` (MIQMCSN.hl:890). -/
theorem K_SCS_4T3_p32 : scs4T3.k = 4 := rfl

/-- HOL `J_SCS_4T3` (MIQMCSN.hl:893). -/
theorem J_SCS_4T3_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs4T3 i).J i1 j = False := rfl

/-- HOL `SCS_4M8_02_BASIC` (MIQMCSN.hl:897). -/
theorem SCS_4M8_02_BASIC_p32 : scsBasicV39 scs4M8_02 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4M8_02` (MIQMCSN.hl:900). -/
theorem K_SCS_4M8_02_p32 : scs4M8_02.k = 4 := rfl

/-- HOL `J_SCS_4M8_02` (MIQMCSN.hl:903). -/
theorem J_SCS_4M8_02_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M8_02 i).J i1 j = False := rfl

/-- HOL `SCS_4M8_13_BASIC` (MIQMCSN.hl:907). -/
theorem SCS_4M8_13_BASIC_p32 : scsBasicV39 scs4M8_13 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `K_SCS_4M8_13` (MIQMCSN.hl:910). -/
theorem K_SCS_4M8_13_p32 : scs4M8_13.k = 4 := rfl

/-- HOL `J_SCS_4M8_13` (MIQMCSN.hl:913). -/
theorem J_SCS_4M8_13_p32 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M8_13 i).J i1 j = False := rfl

/-! ### k7slice-w1 substrate: prime-to-standard BB/MM/arrow steps -/

private theorem la32MM_3T4_prime2 (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3T4Prime2) : MMsV39 scs3T4 ≠ ∅ :=
  XWNHLMD_MM_p33 scs3T4Prime2 scs3T4 v la32IS_SCS_3T4_prime2 SCS_3T4_IS_SCS_p29
    SCS_3T4_prime2_BASIC_p32 SCS_3T4_BASIC
    (by rw [K_SCS_3T4_prime2_p32, K_SCS_3T4])
    h (la32BB_3T4_prime2_IMP_scs_3T4_p32 v (MMs_imp_BBs_p33 h)) (le_refl _)

private theorem la32MM_3T3_prime (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3T3Prime) : MMsV39 scs3T3 ≠ ∅ :=
  XWNHLMD_MM_p33 scs3T3Prime scs3T3 v la32IS_SCS_3T3_prime SCS_3T3_IS_SCS_p33
    SCS_3T3_prime_BASIC_p32 SCS_3T3_BASIC_p33
    (by rw [K_SCS_3T3_prime_p32, K_SCS_3T3_p33])
    h (la32BB_3T3_prime_IMP_scs_3T3_p32 v (MMs_imp_BBs_p33 h)) (le_refl _)

private theorem la32MM_3M1_prime (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3M1Prime) : MMsV39 scs3M1 ≠ ∅ :=
  XWNHLMD_MM_p33 scs3M1Prime scs3M1 v la32IS_SCS_3M1_prime SCS_3M1_IS_SCS
    SCS_3M1_prime_BASIC_p32 SCS_3M1_BASIC
    (by rw [K_SCS_3M1_prime_p32, K_SCS_3M1])
    h (la32BB_3M1_prime_IMP_scs_3M1_p32 v (MMs_imp_BBs_p33 h)) (le_refl _)

private theorem la32ARROW_single {s t : ScsV39} (hs' : isScsV39 t)
    (hMM : ∀ v, v ∈ MMsV39 s → MMsV39 t ≠ ∅) :
    scsArrowV39 {s} {t} := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    exact hs'
  · by_cases hE : MMsV39 s = ∅
    · exact Or.inl (fun u hu => by
        rw [Set.mem_singleton_iff] at hu
        subst hu
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨t, Set.mem_singleton _, hMM v hv⟩

private theorem la32ARROW_3T4_prime2 : scsArrowV39 {scs3T4Prime2} {scs3T4} :=
  la32ARROW_single SCS_3T4_IS_SCS_p29 la32MM_3T4_prime2

private theorem la32ARROW_3T3_prime : scsArrowV39 {scs3T3Prime} {scs3T3} :=
  la32ARROW_single SCS_3T3_IS_SCS_p33 la32MM_3T3_prime

private theorem la32ARROW_3M1_prime : scsArrowV39 {scs3M1Prime} {scs3M1} :=
  la32ARROW_single SCS_3M1_IS_SCS la32MM_3M1_prime

/-! ### 3-row prime-to-standard steps (MIQMCSN.hl:918-1075) -/

/-- HOL `BB_3T4_prime2_IMP_scs_3T4` (MIQMCSN.hl:918). -/
theorem BB_3T4_prime2_IMP_scs_3T4_p32 (v : ℕ → V3)
    (h : BBsV39 scs3T4Prime2 v) : BBsV39 scs3T4 v :=
  la32BB_3T4_prime2_IMP_scs_3T4_p32 v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): `FUNLIST_EXPLICIT` pointwise
  -- re-index; a-table dominated (2*h0 ≤ cstab at the extra (0,2) slot),
  -- b-tables identical.

/-- HOL `MM_3T4_prime2_IMP_MM_3T4` (MIQMCSN.hl:931). -/
theorem MM_3T4_prime2_IMP_MM_3T4_p32 (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3T4Prime2) : MMsV39 scs3T4 ≠ ∅ :=
  la32MM_3T4_prime2 v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): `XWNHLMD_MM_p33` +
  -- `MMs_imp_BBs_p33` + the BB step + IS_SCS/BASIC kit.

/-- HOL `SCS_3T4_prime2_ARROW_MM_3T4` (MIQMCSN.hl:943). -/
theorem SCS_3T4_prime2_ARROW_MM_3T4_p32 :
    scsArrowV39 {scs3T4Prime2} {scs3T4} :=
  la32ARROW_3T4_prime2
  -- DISCHARGED (k7slice-w1, 2026-11-14): IS_SCS target + MM case split.

/-- HOL `BB_3T3_prime_IMP_scs_3T3` (MIQMCSN.hl:973). -/
theorem BB_3T3_prime_IMP_scs_3T3_p32 (v : ℕ → V3)
    (h : BBsV39 scs3T3Prime v) : BBsV39 scs3T3 v :=
  la32BB_3T3_prime_IMP_scs_3T3_p32 v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): a-table dominated (2*h0 ≤ cstab
  -- at the (0,1) slot), b-tables identical.

/-- HOL `MM_3T3_prime_IMP_MM_3T3` (MIQMCSN.hl:985). -/
theorem MM_3T3_prime_IMP_MM_3T3_p32 (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3T3Prime) : MMsV39 scs3T3 ≠ ∅ :=
  la32MM_3T3_prime v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): `XWNHLMD_MM_p33` chain.

/-- HOL `SCS_3T3_prime_ARROW_MM_3T3` (MIQMCSN.hl:996). -/
theorem SCS_3T3_prime_ARROW_MM_3T3_p32 :
    scsArrowV39 {scs3T3Prime} {scs3T3} :=
  la32ARROW_3T3_prime
  -- DISCHARGED (k7slice-w1, 2026-11-14): IS_SCS target + MM case split.

/-- HOL `BB_3M1_prime_IMP_scs_3M1` (MIQMCSN.hl:1024). -/
theorem BB_3M1_prime_IMP_scs_3M1_p32 (v : ℕ → V3)
    (h : BBsV39 scs3M1Prime v) : BBsV39 scs3M1 v :=
  la32BB_3M1_prime_IMP_scs_3M1_p32 v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): a-table dominated (2*h0 ≤ cstab
  -- at the (0,1) slot), b-tables identical.

/-- HOL `MM_3M1_prime_IMP_MM_3M1` (MIQMCSN.hl:1036). -/
theorem MM_3M1_prime_IMP_MM_3M1_p32 (v : ℕ → V3)
    (h : v ∈ MMsV39 scs3M1Prime) : MMsV39 scs3M1 ≠ ∅ :=
  la32MM_3M1_prime v h
  -- DISCHARGED (k7slice-w1, 2026-11-14): `XWNHLMD_MM_p33` chain.

/-- HOL `SCS_3M1_prime_ARROW_MM_3M1` (MIQMCSN.hl:1047). -/
theorem SCS_3M1_prime_ARROW_MM_3M1_p32 :
    scsArrowV39 {scs3M1Prime} {scs3M1} :=
  la32ARROW_3M1_prime
  -- DISCHARGED (k7slice-w1, 2026-11-14): IS_SCS target + MM case split.

/-! ### 4M7 stab-diag BB/MM steps (MIQMCSN.hl:1077-1130) -/

/-- `_p32` substrate (private `la1psort_cases` twin, copied since LA1 keeps
it private): a `psort`-class of two pairs at any `k` is the residue pair
read in one of the two orientations. -/
private theorem la32psort_cases {k i j x y : ℕ}
    (heq : psort k (i, j) = psort k (x, y)) :
    (i % k = x % k ∧ j % k = y % k) ∨ (i % k = y % k ∧ j % k = x % k) := by
  simp only [psort] at heq
  split at heq <;> split at heq <;>
    simp only [Prod.mk.injEq] at heq
  · exact Or.inl heq
  · exact Or.inr heq
  · exact Or.inr ⟨heq.2, heq.1⟩
  · exact Or.inl ⟨heq.2, heq.1⟩

/-- `_p32` substrate: a `scs_diag 4` pair is the "opposite edge" of its
first index (`EXPAND_DIAG_4V` shape). -/
private theorem la32diag4_plus2 {r r' : ℕ} (h : scsDiag 4 r r') :
    r' % 4 = (r + 2) % 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : r % 4 < 4 := Nat.mod_lt r (by omega)
  have hr' : r' % 4 < 4 := Nat.mod_lt r' (by omega)
  have hr1 : (r + 1) % 4 = (r % 4 + 1) % 4 := by rw [Nat.add_mod]
  have hr1' : (r' + 1) % 4 = (r' % 4 + 1) % 4 := by rw [Nat.add_mod]
  have hr2 : (r + 2) % 4 = (r % 4 + 2) % 4 := by rw [Nat.add_mod]
  rw [hr1] at h2
  rw [hr1'] at h3
  rw [hr2]
  interval_cases r % 4 <;> interval_cases r' % 4 <;> simp_all

/-- `_p32` substrate: `BBs_v39` transfers verbatim through
`scs_stab_diag_v39` at `k = 4` — the pointwise content of the HOL
`BB_4M6/4M7/4M8_IMP_BB_STAN_*` twins (`B_EQ_PSORT` slot swap carried by the
periodicity of the realisation; the `ConvexLocalFan`/annulus/periodic
components are unchanged). -/
private theorem la32stabBB4 (s : ScsV39) (v : ℕ → V3) (i j : ℕ) (hk : s.k = 4)
    (h1 : BBsV39 s v) (h3 : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 s i j) v := by
  obtain ⟨hann, hper, hbnd, hfan⟩ := h1
  show BBsV39 (mkUnadornedV39 s.k s.d s.a
      (fun i' j' => if psort s.k (i, j) = psort s.k (i', j') then cstab
        else s.b i' j')) v
  have hper4 : Periodic v 4 := by
    have h := hper
    rw [hk] at h
    exact h
  refine ⟨hann, hper, ?_, hfan⟩
  · intro x y
    obtain ⟨hal, hub⟩ := hbnd x y
    show s.a x y ≤ dist (v x) (v y) ∧
      dist (v x) (v y) ≤
        (if psort s.k (i, j) = psort s.k (x, y) then cstab else s.b x y)
    refine ⟨hal, ?_⟩
    by_cases hps : psort s.k (i, j) = psort s.k (x, y)
    · rw [if_pos hps]
      rcases la32psort_cases hps with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hk] at hx hy
        rw [← periodic_mod_eq_p23 hper4 x, ← periodic_mod_eq_p23 hper4 y, ← hx, ← hy,
          periodic_mod_eq_p23 hper4 i, periodic_mod_eq_p23 hper4 j]
        exact h3
      · rw [hk] at hx hy
        rw [← periodic_mod_eq_p23 hper4 x, ← periodic_mod_eq_p23 hper4 y, ← hx, ← hy,
          periodic_mod_eq_p23 hper4 j, periodic_mod_eq_p23 hper4 i, dist_comm]
        exact h3
    · rw [if_neg hps]
      exact hub

/-- HOL `BB_4M7_IMP_BB_STAN_4M7` (MIQMCSN.hl:1077). -/
theorem BB_4M7_IMP_BB_STAN_4M7_p32 (v : ℕ → V3) (i j : ℕ)
    (h1 : BBsV39 scs4M7 v) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M7 i j) v :=
  la32stabBB4 scs4M7 v i j rfl h1 h3

/-- HOL `MM_4M7_IMP_STAB_4M7` (MIQMCSN.hl:1101). -/
theorem MM_4M7_IMP_STAB_4M7_p32 (v : ℕ → V3) (i j : ℕ)
    (h1 : v ∈ MMsV39 scs4M7) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M7 i j) ≠ ∅ := by
  have hk4 : scs4M7.k = 4 := rfl
  have hd' : scsDiag scs4M7.k i j := by rw [hk4]; exact h2
  exact XWNHLMD_MM_p33 scs4M7 (scsStabDiagV39 scs4M7 i j) v
    SCS_4M7_IS_SCS_p29 (STAB_4M7_SCS_p33 i j hd').1 SCS_4M7_BASIC_p29
    (STAB_4M7_SCS_p33 i j hd').2 rfl h1
    (BB_4M7_IMP_BB_STAN_4M7_p32 v i j (MMS_IMP_BBS_p28 scs4M7 v h1) h2 h3)
    (le_refl _)
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): in-region twin of the K7 private
  -- `la32MM_4M7_IMP_STAB` (:2429; statements verbatim identical, same HOL
  -- `MIQMCSN.hl:1101`). The twin sits below this declaration, so the body is
  -- restated here rather than referenced (Lean has no forward references);
  -- `K_SCS_4M7_p32` (:986, also below) is replaced by the `rfl` `hk4`.
  -- `XWNHLMD_MM` over the proved `BB_4M7_IMP_BB_STAN_4M7_p32`.

/-- `_p32` substrate: `scs_stab_diag_v39` is mod-`k` invariant in its
diagonal indices (HOL `STAB_MOD`). -/
theorem stabDiag_mod_p32 (s : ScsV39) (hk : s.k ≠ 0) (i j : ℕ) :
    scsStabDiagV39 s i j = scsStabDiagV39 s (i % s.k) (j % s.k) := by
  have hps : psort s.k (i, j) = psort s.k (i % s.k, j % s.k) :=
    (PSORT_MOD s.k i j hk).symm
  show mkUnadornedV39 s.k s.d s.a
      (fun i' j' => if psort s.k (i, j) = psort s.k (i', j') then cstab
        else s.b i' j') =
    mkUnadornedV39 s.k s.d s.a
      (fun i' j' => if psort s.k (i % s.k, j % s.k) = psort s.k (i', j') then
        cstab else s.b i' j')
  rw [hps]

/-- HOL `K_SCS_4M7` (hexagons.hl; substrate twin used by the stab-diag
slicing below). -/
theorem K_SCS_4M7_p32 : scs4M7.k = 4 := rfl

/-- HOL `SET_STAB_4M7` (MIQMCSN.hl:1120). -/
theorem SET_STAB_4M7_p32 :
    {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j} =
    {s | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
      s = scsStabDiagV39 scs4M7 (i % 4) (j % 4)} := by
  have h4 : (4:ℕ) ≠ 0 := by omega
  apply Set.ext
  intro s
  constructor
  · rintro ⟨i, j, hd, rfl⟩
    refine ⟨i % 4, j % 4, ?_, ?_⟩
    · have h' := (DIAG_MOD 4 i j h4).mpr hd
      simpa only [Nat.mod_mod] using h'
    · have he := stabDiag_mod_p32 scs4M7 h4 i j
      simp only [Nat.mod_mod, K_SCS_4M7_p32] at he ⊢
      exact he
  · rintro ⟨i, j, hd, rfl⟩
    exact ⟨i % 4, j % 4, hd, rfl⟩
  -- NEEDS: STAB_MOD + DIAG_MOD (both discharged by `stabDiag_mod_p32`
  -- and the hexagons `DIAG_MOD` twin).

/-- HOL `EXPAND_STAB_DIAG_4M7` (MIQMCSN.hl:1124). Residue enumeration
`i % 4 ∈ {0,1,2,3}` collapsing to the two records `(0,2)`/`(1,3)` (the
`(2,0)`/`(3,1)` pairs re-orient by `STAB_SYM`); over the PROVED local
`stabDiag_mod_p32`. -/
theorem EXPAND_STAB_DIAG_4M7_p32 :
    {s | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧
      s = scsStabDiagV39 scs4M7 (i % 4) (j % 4)} =
    {s | ∃ i, i < 4 ∧ s = scsStabDiagV39 scs4M7 (i + 2) i} := by
  have h4 : (4:ℕ) ≠ 0 := by omega
  have hk4 : scs4M7.k = 4 := rfl
  have hmod := fun i j => stabDiag_mod_p32 scs4M7 h4 i j
  rw [hk4] at hmod
  ext x
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    have hzi : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hzj : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4
    · have hj2 : j % 4 = 2 := by omega
      refine ⟨2, by omega, ?_⟩
      rw [hj2, hmod 4 2]
    · have hj2 : j % 4 = 3 := by omega
      refine ⟨1, by omega, ?_⟩
      rw [hj2]
      exact STAB_SYM scs4M7 1 3
    · have hj2 : j % 4 = 0 := by omega
      refine ⟨0, by omega, ?_⟩
      rw [hj2]
    · have hj2 : j % 4 = 1 := by omega
      refine ⟨1, by omega, ?_⟩
      rw [hj2]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i + 2, i, ?_, ?_⟩
    · omega
    · exact hmod (i + 2) i

/-- HOL `SET_EQ_DIAG_STAB_4M7` (MIQMCSN.hl:1131). DISCHARGED: field 1 is
`YRTAFYH_p17` on the two records (`is_scs_4M7_p22` + `h0_LT_B_SCS_4M7_p32`
for the `a i j ≤ cstab` gate); field 2 routes any stabilised member through
`stabDiag_mod_p32`/`la32diag4_plus2` to the residue records
`(0,2)`/`(1,3)` (the `(2,0)`/`(3,1)` orientations re-orient by `STAB_SYM`). -/
theorem SET_EQ_DIAG_STAB_4M7_p32 :
    scsArrowV39 {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}
      {scsStabDiagV39 scs4M7 0 2, scsStabDiagV39 scs4M7 1 3} := by
  have h02 : scsDiag 4 0 2 := by unfold scsDiag; decide
  have h13 : scsDiag 4 1 3 := by unfold scsDiag; decide
  have hbas : scsBasicV39 scs4M7 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hk7 : (3:ℕ) < scs4M7.k := by rw [K_SCS_4M7_p32]; omega
  have hac02 : scs4M7.a 0 2 ≤ cstab := by
    simp [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39]
  have hac13 : scs4M7.a 1 3 ≤ cstab := by
    simp [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39]
  have his02 := (YRTAFYH_p17 scs4M7 0 2 SCS_4M7_IS_SCS_p29 hbas hk7 h02 hac02).1
  have his13 := (YRTAFYH_p17 scs4M7 1 3 SCS_4M7_IS_SCS_p29 hbas hk7 h13 hac13).1
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_insert_iff] at ht
    rcases ht with ht | ht
    · rw [ht]; exact his02
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]; exact his13
  · by_cases hhex :
      ∀ s' ∈ ({s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j} :
        Set ScsV39), MMsV39 s' = ∅
    · exact Or.inl hhex
    · push_neg at hhex
      obtain ⟨t, ⟨i, j, hd, rfl⟩, htne⟩ := hhex
      have h4n : scs4M7.k ≠ 0 := by rw [K_SCS_4M7_p32]; omega
      have hmod : scsStabDiagV39 scs4M7 i j =
          scsStabDiagV39 scs4M7 (i % 4) (j % 4) := by
        have h := stabDiag_mod_p32 scs4M7 h4n i j
        rwa [K_SCS_4M7_p32] at h
      rw [hmod] at htne
      have hd4 : scsDiag 4 (i % 4) (j % 4) := (DIAG_MOD 4 i j (by omega)).mpr hd
      have hdm : j % 4 = (i % 4 + 2) % 4 := by
        have h' := la32diag4_plus2 (r := i % 4) (r' := j % 4) hd4
        simpa using h'
      rw [hdm] at htne
      have hzi : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4
      · refine Or.inr ⟨scsStabDiagV39 scs4M7 0 2, Set.mem_insert _ _, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp htne
      · refine Or.inr ⟨scsStabDiagV39 scs4M7 1 3, by simp, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp htne
      · refine Or.inr ⟨scsStabDiagV39 scs4M7 0 2, Set.mem_insert _ _, ?_⟩
        have h2 : (MMsV39 (scsStabDiagV39 scs4M7 2 0)).Nonempty := htne
        rw [STAB_SYM scs4M7 2 0] at h2
        exact Set.nonempty_iff_ne_empty.mp h2
      · refine Or.inr ⟨scsStabDiagV39 scs4M7 1 3, by simp, ?_⟩
        have h3 : (MMsV39 (scsStabDiagV39 scs4M7 3 1)).Nonempty := htne
        rw [STAB_SYM scs4M7 3 1] at h3
        exact Set.nonempty_iff_ne_empty.mp h3

/-! ### k7slice-w1 substrate: 4M7 half-slice table records, arrow union,
STAB-head composition -/

/-! ### SLICE 13 (scsStabDiagV39 scs4M7 1 3) -/

private theorem la32set02 {a b : ℕ} :
    ({a, b} : Set ℕ) = ({0, 2} : Set ℕ) ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · exact absurd h2 (by rw [← h0]; decide)
    · exact Or.inl ⟨h0.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h0.symm⟩
    · exact absurd h2 (by rw [← h0]; decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext x <;> simp <;> tauto

private theorem la32set02s {a : ℕ} : ({a} : Set ℕ) = ({0, 2} : Set ℕ) ↔ False := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_singleton_iff] at h0 h2
    exact absurd h2 (by rw [← h0]; decide)
  · rintro h
    exact h.elim

private theorem la32slice13_cA (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 1 3 0.2759 False).a i j
      = (scsPropEquV39 scs3T4Prime_p32 2).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T4Prime_p32]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13_cB (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 1 3 0.2759 False).b i j
      = (scsPropEquV39 scs3T4Prime_p32 2).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T4Prime_p32]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
  have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13_cAhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 3 1 0.2759 False).a i j
      = scs3T4Prime2.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13_cBhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 3 1 0.2759 False).b i j
      = scs3T4Prime2.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 _ _ _ i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13_half_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 1 3 0.2759 False
      = scsPropEquV39 scs3T4Prime_p32 2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M7, scs3T4Prime_p32]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13_cA i j
  · funext i j; exact la32slice13_cA i j
  · funext i j; exact la32slice13_cB i j
  · funext i j; exact la32slice13_cB i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la32slice13_half_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M7 1 3) 3 1 0.2759 False
      = scs3T4Prime2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M7, scs3T4Prime2]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13_cAhi i j
  · funext i j; exact la32slice13_cAhi i j
  · funext i j; exact la32slice13_cBhi i j
  · funext i j; exact la32slice13_cBhi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl



/-! ### SLICE 02 (scsStabDiagV39 scs4M7 0 2) -/

private theorem la32slice02_cA (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 0 2 0.476 False).a i j
      = (scsPropEquV39 scs3T3Prime 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T3Prime]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02_cB (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 0 2 0.476 False).b i j
      = (scsPropEquV39 scs3T3Prime 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3T3Prime]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02_cAhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 2 0 0.103 False).a i j
      = (scsPropEquV39 scs3M1Prime 1).a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3M1Prime]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02_cBhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 2 0 0.103 False).b i j
      = (scsPropEquV39 scs3M1Prime 1).b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, la32set02, scs4M7, scs3M1Prime]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02_half_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 0 2 0.476 False
      = scsPropEquV39 scs3T3Prime 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M7, scs3T3Prime]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice02_cA i j
  · funext i j; exact la32slice02_cA i j
  · funext i j; exact la32slice02_cB i j
  · funext i j; exact la32slice02_cB i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la32slice02_half_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M7 0 2) 2 0 0.103 False
      = scsPropEquV39 scs3M1Prime 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M7, scs3M1Prime]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice02_cAhi i j
  · funext i j; exact la32slice02_cAhi i j
  · funext i j; exact la32slice02_cBhi i j
  · funext i j; exact la32slice02_cBhi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl



/-- `{s} → {y}` pair union into a single target. -/
private theorem la32arrow_pair {s t y : ScsV39} (h1 : scsArrowV39 {s} {y})
    (h2 : scsArrowV39 {t} {y}) (hy : isScsV39 y) :
    scsArrowV39 ({s, t} : Set ScsV39) {y} := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hu
    rw [hu]; exact hy
  · by_cases hs : MMsV39 s = ∅
    · by_cases ht : MMsV39 t = ∅
      · refine Or.inl (fun u hu => ?_)
        rw [Set.mem_insert_iff] at hu
        rcases hu with rfl | hu
        · exact hs
        · rw [Set.mem_singleton_iff] at hu
          rw [hu]; exact ht
      · rcases h2.2 with hE | ⟨w, hw, hne⟩
        · exact absurd (hE t (Set.mem_singleton t)) ht
        · exact Or.inr ⟨w, hw, hne⟩
    · rcases h1.2 with hE | ⟨w, hw, hne⟩
      · exact absurd (hE s (Set.mem_singleton s)) hs
      · exact Or.inr ⟨w, hw, hne⟩

/-- `{s,t} → {y,z}` from two singletons. -/
private theorem la32arrow_pair2 {s t y z : ScsV39} (h1 : scsArrowV39 {s} {y})
    (h2 : scsArrowV39 {t} {z}) (hy : isScsV39 y) (hz : isScsV39 z) :
    scsArrowV39 ({s, t} : Set ScsV39) ({y, z} : Set ScsV39) := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [Set.mem_insert_iff] at hu
    rcases hu with rfl | hu
    · exact hy
    · rw [Set.mem_singleton_iff] at hu
      rw [hu]; exact hz
  · by_cases hs : MMsV39 s = ∅
    · by_cases ht : MMsV39 t = ∅
      · refine Or.inl (fun u hu => ?_)
        rw [Set.mem_insert_iff] at hu
        rcases hu with rfl | hu
        · exact hs
        · rw [Set.mem_singleton_iff] at hu
          rw [hu]; exact ht
      · rcases h2.2 with hE | ⟨w, hw, hne⟩
        · exact absurd (hE t (Set.mem_singleton t)) ht
        · exact Or.inr ⟨w, by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
            exact Or.inr hw, hne⟩
    · rcases h1.2 with hE | ⟨w, hw, hne⟩
      · exact absurd (hE s (Set.mem_singleton s)) hs
      · exact Or.inr ⟨w, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          exact Or.inl hw, hne⟩

private theorem la32SLICE_13 :
    scsArrowV39 {scsStabDiagV39 scs4M7 1 3}
      {scsPropEquV39 scs3T4Prime_p32 2, scs3T4Prime2} := by
  have mkjF : (scsPropEquV39 scs3T4Prime_p32 2).J 0
      ((scsPropEquV39 scs3T4Prime_p32 2).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M7 1 3)
      (scsPropEquV39 scs3T4Prime_p32 2) scs3T4Prime2 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la32slice13_half_lo.symm, la32slice13_half_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2759 + 0.2759
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M7 1 3) (scsPropEquV39 scs3T4Prime_p32 2)
    scs3T4Prime2 1 3 0.2759 0.2759 False
    (STAB_4M7_SCS_p33 1 3 SCS_DIAG_SCS_4M7_13_p33).1 SCS_DIAG_SCS_4M7_13_p33 hsl

private theorem la32SLICE_02 :
    scsArrowV39 {scsStabDiagV39 scs4M7 0 2}
      {scsPropEquV39 scs3T3Prime 1, scsPropEquV39 scs3M1Prime 1} := by
  have mkjF : (scsPropEquV39 scs3T3Prime 1).J 0
      ((scsPropEquV39 scs3T3Prime 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M7 0 2)
      (scsPropEquV39 scs3T3Prime 1) (scsPropEquV39 scs3M1Prime 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la32slice02_half_lo.symm, la32slice02_half_hi.symm⟩
    · show (0.476 : ℝ) < 0.9
      norm_num
    · show (0.103 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.476 + 0.103
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs4M7 0 2) (scsPropEquV39 scs3T3Prime 1)
    (scsPropEquV39 scs3M1Prime 1) 0 2 0.476 0.103 False
    (STAB_4M7_SCS_p33 0 2 SCS_DIAG_SCS_4M7_02_p33).1 SCS_DIAG_SCS_4M7_02_p33 hsl


private theorem la32SLICE_13_ARROW :
    scsArrowV39 {scsStabDiagV39 scs4M7 1 3} {scs3T4} :=
  FZIOTEF_TRANS _ _ _ la32SLICE_13
    (la32arrow_pair
      (FZIOTEF_TRANS _ _ _
        (PRO_EQU_INV_p33 scs3T4Prime_p32 SCS_3T4_prime_IS_SCS_p29 rfl 2)
        SCS_3T4_prime_ARROW_MM_3T4_p29)
      la32ARROW_3T4_prime2 SCS_3T4_IS_SCS_p29)

private theorem la32SLICE_02_ARROW :
    scsArrowV39 {scsStabDiagV39 scs4M7 0 2} {scs3T3, scs3M1} :=
  FZIOTEF_TRANS _ _ _ la32SLICE_02
    (la32arrow_pair2
      (FZIOTEF_TRANS _ _ _
        (PRO_EQU_INV_p33 scs3T3Prime la32IS_SCS_3T3_prime rfl 1)
        la32ARROW_3T3_prime)
      (FZIOTEF_TRANS _ _ _
        (PRO_EQU_INV_p33 scs3M1Prime la32IS_SCS_3M1_prime rfl 1)
        la32ARROW_3M1_prime)
      SCS_3T3_IS_SCS_p33 SCS_3M1_IS_SCS)

private theorem la32STAB_HEAD :
    scsArrowV39 {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}
      {scs3T3, scs3M1, scs3T4} := by
  have hU : scsArrowV39
      ({scsStabDiagV39 scs4M7 0 2} ∪ {scsStabDiagV39 scs4M7 1 3})
      (({scs3T3, scs3M1} : Set ScsV39) ∪ {scs3T4}) :=
    FZIOTEF_UNION _ _ _ _ la32SLICE_02_ARROW la32SLICE_13_ARROW
  have e1 : ({scsStabDiagV39 scs4M7 0 2} ∪ {scsStabDiagV39 scs4M7 1 3} : Set ScsV39)
      = {scsStabDiagV39 scs4M7 0 2, scsStabDiagV39 scs4M7 1 3} := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm,
      or_left_comm, or_assoc]
  have e2 : (({scs3T3, scs3M1} : Set ScsV39) ∪ {scs3T4}) = {scs3T3, scs3M1, scs3T4} := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm,
      or_left_comm, or_assoc]
  rw [e1, e2] at hU
  exact FZIOTEF_TRANS _ _ _ SET_EQ_DIAG_STAB_4M7_p32 hU

/-- HOL `SCS_4M7_SLICE_13` (MIQMCSN.hl:1182). -/
theorem SCS_4M7_SLICE_13_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M7 1 3}
      {scsPropEquV39 scs3T4Prime_p32 2, scs3T4Prime2} :=
  la32SLICE_13
  -- DISCHARGED (k7slice-w1, 2026-11-14): `LKGRQUI_p27` instance at (p, q) =
  -- (1, 3); both halves fold to their `prop_equ`/prime records (3×3 sweeps).

/-- HOL `SCS_4M7_SLICE_13_ARROW_3T4` (MIQMCSN.hl:1308). -/
theorem SCS_4M7_SLICE_13_ARROW_3T4_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M7 1 3} {scs3T4} :=
  la32SLICE_13_ARROW
  -- DISCHARGED (k7slice-w1, 2026-11-14): `FZIOTEF_TRANS` +
  -- `FZIOTEF_UNION` over `SCS_4M7_SLICE_13_p32`, `PRO_EQU_INV_p33`
  -- (`PRO_EQU_ID1_p33`/`YXIONXL3_p33`) and the prime arrows.

/-- HOL `SCS_4M7_SLICE_02` (MIQMCSN.hl:1326). -/
theorem SCS_4M7_SLICE_02_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M7 0 2}
      {scsPropEquV39 scs3T3Prime 1, scsPropEquV39 scs3M1Prime 1} :=
  la32SLICE_02
  -- DISCHARGED (k7slice-w1, 2026-11-14): `LKGRQUI_p27` instance at (p, q) =
  -- (0, 2); halves fold to `pe scs_3T3_prime 1` and `pe scs_3M1_prime 1`.

/-- HOL `SCS_4M7_SLICE_02_ARROW_3T3_3M1` (MIQMCSN.hl:1454). -/
theorem SCS_4M7_SLICE_02_ARROW_3T3_3M1_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M7 0 2} {scs3T3, scs3M1} :=
  la32SLICE_02_ARROW
  -- DISCHARGED (k7slice-w1, 2026-11-14): `FZIOTEF_TRANS` +
  -- pairwise union over `SCS_4M7_SLICE_02_p32`, `PRO_EQU_INV_p33` and the
  -- two prime arrows.

/-- HOL `STAB_SCS_4M7_ARROW_3T3_3M1_3T4` (MIQMCSN.hl:1484). -/
theorem STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32 :
    scsArrowV39 {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}
      {scs3T3, scs3M1, scs3T4} :=
  la32STAB_HEAD
  -- DISCHARGED (k7slice-w1, 2026-11-14): `SET_EQ_DIAG_STAB_4M7_p32` +
  -- `FZIOTEF_UNION` of the two slice arrows (set reassociation).

/-! ## Section 5: 4M8 stab-diag slicing (MIQMCSN.hl:1497-1810) -/

/-- HOL `BB_4M8_IMP_BB_STAN_4M8` (MIQMCSN.hl:1497). -/
theorem BB_4M8_IMP_BB_STAN_4M8_p32 (v : ℕ → V3) (i j : ℕ)
    (h1 : BBsV39 scs4M8 v) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    BBsV39 (scsStabDiagV39 scs4M8 i j) v :=
  la32stabBB4 scs4M8 v i j rfl h1 h3

/-- HOL `MM_4M8_IMP_STAB_4M8` (MIQMCSN.hl:1521). In-region twin of the
`la32MM_4M7_IMP_STAB` skeleton on `scs_4M8`: `XWNHLMD_MM` on
`s' = scsStabDiagV39 scs4M8 i j` over `BB_4M8_IMP_BB_STAN_4M8_p32`. -/
theorem MM_4M8_IMP_STAB_4M8_p32 (v : ℕ → V3) (i j : ℕ)
    (h1 : v ∈ MMsV39 scs4M8) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M8 i j) ≠ ∅ := by
  have hk4 : scs4M8.k = 4 := rfl
  have hd' : scsDiag scs4M8.k i j := by rw [hk4]; exact h2
  exact XWNHLMD_MM_p33 scs4M8 (scsStabDiagV39 scs4M8 i j) v
    SCS_4M8_IS_SCS_p29 (STAB_4M8_SCS_p33 i j hd').1 SCS_4M8_BASIC_p29
    (STAB_4M8_SCS_p33 i j hd').2 rfl h1
    (BB_4M8_IMP_BB_STAN_4M8_p32 v i j (MMS_IMP_BBS_p28 scs4M8 v h1) h2 h3)
    (le_refl _)

/-- HOL `SET_STAB_4M8` (MIQMCSN.hl:1539). -/
theorem SET_STAB_4M8_p32 :
    {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j} =
    {s | ∃ i j, scsDiag 4 (i % 4) (j % 4) ∧
      s = scsStabDiagV39 scs4M8 (i % 4) (j % 4)} := by
  have h4 : (4:ℕ) ≠ 0 := by omega
  have hk4 : scs4M8.k = 4 := rfl
  apply Set.ext
  intro s
  constructor
  · rintro ⟨i, j, hd, rfl⟩
    refine ⟨i % 4, j % 4, ?_, ?_⟩
    · have h' := (DIAG_MOD 4 i j h4).mpr hd
      simpa only [Nat.mod_mod] using h'
    · have he := stabDiag_mod_p32 scs4M8 h4 i j
      simp only [Nat.mod_mod, hk4] at he ⊢
      exact he
  · rintro ⟨i, j, hd, rfl⟩
    exact ⟨i % 4, j % 4, hd, rfl⟩

/-- HOL `EXPAND_STAB_DIAG_4M8` (MIQMCSN.hl:1543). As `EXPAND_STAB_DIAG_4M7_p32`
on `scs_4M8`. -/
theorem EXPAND_STAB_DIAG_4M8_p32 :
    {s | ∃ i j, j % 4 = (i % 4 + 2) % 4 ∧
      s = scsStabDiagV39 scs4M8 (i % 4) (j % 4)} =
    {s | ∃ i, i < 4 ∧ s = scsStabDiagV39 scs4M8 (i + 2) i} := by
  have h4 : (4:ℕ) ≠ 0 := by omega
  have hk4 : scs4M8.k = 4 := rfl
  have hmod := fun i j => stabDiag_mod_p32 scs4M8 h4 i j
  rw [hk4] at hmod
  ext x
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    have hzi : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hzj : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4
    · have hj2 : j % 4 = 2 := by omega
      refine ⟨2, by omega, ?_⟩
      rw [hj2, hmod 4 2]
    · have hj2 : j % 4 = 3 := by omega
      refine ⟨1, by omega, ?_⟩
      rw [hj2]
      exact STAB_SYM scs4M8 1 3
    · have hj2 : j % 4 = 0 := by omega
      refine ⟨0, by omega, ?_⟩
      rw [hj2]
    · have hj2 : j % 4 = 1 := by omega
      refine ⟨1, by omega, ?_⟩
      rw [hj2]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i + 2, i, ?_, ?_⟩
    · omega
    · exact hmod (i + 2) i

/-- HOL `SET_EQ_DIAG_STAB_4M8` (MIQMCSN.hl:1550). DISCHARGED as
`SET_EQ_DIAG_STAB_4M7_p32` on `scs_4M8`. -/
theorem SET_EQ_DIAG_STAB_4M8_p32 :
    scsArrowV39 {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}
      {scsStabDiagV39 scs4M8 0 2, scsStabDiagV39 scs4M8 1 3} := by
  have h02 : scsDiag 4 0 2 := by unfold scsDiag; decide
  have h13 : scsDiag 4 1 3 := by unfold scsDiag; decide
  have hbas : scsBasicV39 scs4M8 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hk4 : scs4M8.k = 4 := rfl
  have hk8 : (3:ℕ) < scs4M8.k := by rw [hk4]; omega
  have hac02 : scs4M8.a 0 2 ≤ cstab := by
    simp [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39]
  have hac13 : scs4M8.a 1 3 ≤ cstab := by
    simp [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39]
  have his02 := (YRTAFYH_p17 scs4M8 0 2 SCS_4M8_IS_SCS_p29 hbas hk8 h02 hac02).1
  have his13 := (YRTAFYH_p17 scs4M8 1 3 SCS_4M8_IS_SCS_p29 hbas hk8 h13 hac13).1
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_insert_iff] at ht
    rcases ht with ht | ht
    · rw [ht]; exact his02
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]; exact his13
  · by_cases hhex :
      ∀ s' ∈ ({s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j} :
        Set ScsV39), MMsV39 s' = ∅
    · exact Or.inl hhex
    · push_neg at hhex
      obtain ⟨t, ⟨i, j, hd, rfl⟩, htne⟩ := hhex
      have h4n : scs4M8.k ≠ 0 := by rw [hk4]; omega
      have hmod : scsStabDiagV39 scs4M8 i j =
          scsStabDiagV39 scs4M8 (i % 4) (j % 4) := by
        have h := stabDiag_mod_p32 scs4M8 h4n i j
        rw [hk4] at h
        exact h
      rw [hmod] at htne
      have hd4 : scsDiag 4 (i % 4) (j % 4) := (DIAG_MOD 4 i j (by omega)).mpr hd
      have hdm : j % 4 = (i % 4 + 2) % 4 := by
        have h' := la32diag4_plus2 (r := i % 4) (r' := j % 4) hd4
        simpa using h'
      rw [hdm] at htne
      have hzi : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4
      · refine Or.inr ⟨scsStabDiagV39 scs4M8 0 2, Set.mem_insert _ _, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp htne
      · refine Or.inr ⟨scsStabDiagV39 scs4M8 1 3, by simp, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp htne
      · refine Or.inr ⟨scsStabDiagV39 scs4M8 0 2, Set.mem_insert _ _, ?_⟩
        have h2 : (MMsV39 (scsStabDiagV39 scs4M8 2 0)).Nonempty := htne
        rw [STAB_SYM scs4M8 2 0] at h2
        exact Set.nonempty_iff_ne_empty.mp h2
      · refine Or.inr ⟨scsStabDiagV39 scs4M8 1 3, by simp, ?_⟩
        have h3 : (MMsV39 (scsStabDiagV39 scs4M8 3 1)).Nonempty := htne
        rw [STAB_SYM scs4M8 3 1] at h3
        exact Set.nonempty_iff_ne_empty.mp h3

/-- HOL `PROP_OPP_DIAG_4M8_13` (MIQMCSN.hl:1603). Discharged: both records
re-oriented by `STAB_SYM` to the literal-index classes `(3,1)`/`(2,0)`, then
componentwise `ScsV39.mk.injEq`; the four table components are 16-cell residue
sweeps over the reflection `j ↦ 4 - ((2+j)%4+1)` (the `propEqu 2` after
`peropp2`), which preserves the 4M8 `a`-table and swaps the cstab-classes
`(1,3) ↔ (0,2)`. Minefield: `(2+j)%4` must be `Nat.add_mod`-normalised into
`j % 4`-carrying form BEFORE `interval_cases` (the funlist/psort arguments
`(j, j')` must likewise be pre-normalised via `funlist_mod_p20`/`PSORT_MOD`),
and the cell tactic must not carry `Nat.add_mod` (it re-introduces `j % 4`
after the substitution). -/
theorem PROP_OPP_DIAG_4M8_13_p32 :
    scsStabDiagV39 scs4M8 1 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M8 0 2)) 2 := by
  -- the two records re-oriented to (3,1) resp. (2,0) so that the maps are
  -- literal-index funlist lookups
  rw [STAB_SYM scs4M8 1 3, STAB_SYM scs4M8 0 2]
  simp only [scsStabDiagV39, scs4M8, mkUnadornedV39, scsPropEquV39, scsOppV39, peropp2]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    show (if psort 4 (3, 1) = psort 4 (j, j') then cstab
        else funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
          ((1, 3), 6)] (2 * h0) 4 j j') =
      (if psort 4 (2, 0) = psort 4 (4 - ((2 + j) % 4 + 1), 4 - ((2 + j') % 4 + 1))
        then cstab
        else funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
          ((1, 3), 6)] (2 * h0) 4 (4 - ((2 + j) % 4 + 1)) (4 - ((2 + j') % 4 + 1)))
    rw [← PSORT_MOD 4 j j' (by omega),
      ← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      (2 * h0) 4 j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    show (if psort 4 (3, 1) = psort 4 (j, j') then cstab
        else funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
          ((1, 3), 6)] (2 * h0) 4 j j') =
      (if psort 4 (2, 0) = psort 4 (4 - ((2 + j) % 4 + 1), 4 - ((2 + j') % 4 + 1))
        then cstab
        else funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
          ((1, 3), 6)] (2 * h0) 4 (4 - ((2 + j) % 4 + 1)) (4 - ((2 + j') % 4 + 1)))
    rw [← PSORT_MOD 4 j j' (by omega),
      ← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      (2 * h0) 4 j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]

/-- HOL `STAB_4M8_02_ARROW_4M8_13` (MIQMCSN.hl:1637). -/
theorem STAB_4M8_02_ARROW_4M8_13_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M8 0 2} {scsStabDiagV39 scs4M8 1 3} := by
  have hs02 : isScsV39 (scsStabDiagV39 scs4M8 0 2) :=
    (STAB_4M8_SCS_p33 0 2 SCS_DIAG_SCS_4M8_02_p33).1
  have hk : 3 < (scsStabDiagV39 scs4M8 0 2).k := by
    show 3 < scs4M8.k
    rw [K_SCS_4M8_p33]; norm_num
  have h1 : scsArrowV39 {scsStabDiagV39 scs4M8 0 2}
      {scsOppV39 (scsStabDiagV39 scs4M8 0 2)} :=
    YXIONXL2_p33 _ hs02 hk
  have h2 : scsArrowV39 {scsOppV39 (scsStabDiagV39 scs4M8 0 2)}
      {scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs4M8 0 2)) 2} :=
    YXIONXL3 _ 2 (OPP_IS_SCS_p33 _ hs02)
  rw [← PROP_OPP_DIAG_4M8_13_p32] at h2
  exact FZIOTEF_TRANS _ _ _ h1 h2
  -- DISCHARGED (k8slice-w1, 2026-11-14): `YXIONXL2_p33` (opp arrow) +
  -- `YXIONXL3` (prop-equ arrow) composed by `FZIOTEF_TRANS`, with the
  -- middle record rewritten by `PROP_OPP_DIAG_4M8_13_p32`.

/-! ### k8slice-w1 substrate: `scsStabDiagV39 scs4M8 1 3` half-slice records -/

private theorem la32slice13s_cA (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 1 3 0.2759 False).a i j
      = scs3T4Prime2.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3 i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13s_cB (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 1 3 0.2759 False).b i j
      = scs3T4Prime2.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13s_cAhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 3 1 0.2759 False).a i j
      = scs3T4Prime2.a i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 2), ((0, 2), cstab)] (2 * h0) 3 i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13s_cBhi (i j : ℕ) :
    (scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 3 1 0.2759 False).b i j
      = scs3T4Prime2.b i j := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i j (by omega)]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13s_half_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 1 3 0.2759 False
      = scs3T4Prime2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13s_cA i j
  · funext i j; exact la32slice13s_cA i j
  · funext i j; exact la32slice13s_cB i j
  · funext i j; exact la32slice13s_cB i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la32slice13s_half_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs4M8 1 3) 3 1 0.2759 False
      = scs3T4Prime2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8, scs3T4Prime2]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13s_cAhi i j
  · funext i j; exact la32slice13s_cAhi i j
  · funext i j; exact la32slice13s_cBhi i j
  · funext i j; exact la32slice13s_cBhi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-- HOL `SCS_4M8_SLICE_13` (MIQMCSN.hl:1655). -/
theorem SCS_4M8_SLICE_13_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M8 1 3} {scs3T4Prime2} := by
  have mkjF : scs3T4Prime2.J 0 (scs3T4Prime2.k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs4M8 1 3) scs3T4Prime2
      scs3T4Prime2 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la32slice13s_half_lo.symm, la32slice13s_half_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2759 + 0.2759
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  have h := LKGRQUI_p27 (scsStabDiagV39 scs4M8 1 3) scs3T4Prime2 scs3T4Prime2
    1 3 0.2759 0.2759 False
    (STAB_4M8_SCS_p33 1 3 SCS_DIAG_SCS_4M8_13_p33).1 SCS_DIAG_SCS_4M8_13_p33 hsl
  rw [show ({scs3T4Prime2} : Set ScsV39) = {scs3T4Prime2, scs3T4Prime2}
      from by ext x; simp]
  exact h
  -- DISCHARGED (k8slice-w1, 2026-11-14): `LKGRQUI_p27` at (p, q) = (1, 3) on
  -- the stab system; both halves fold to `scs_3T4_prime2` (the stab's extra
  -- `cstab` strut at `(1, 3)` is exactly the half-slice seam `bm 1 3`).

/-- HOL `SCS_4M8_SLICE_13_ARROW_3T4` (MIQMCSN.hl:1784). -/
theorem SCS_4M8_SLICE_13_ARROW_3T4_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M8 1 3} {scs3T4} := by
  exact FZIOTEF_TRANS _ _ _ SCS_4M8_SLICE_13_p32 la32ARROW_3T4_prime2
  -- DISCHARGED (k8slice-w1, 2026-11-14): `FZIOTEF_TRANS` via
  -- `{scs_3T4_prime2}` + the prime-to-standard arrow.

/-- HOL `SCS_4M8_SLICE_02_ARROW_3T4` (MIQMCSN.hl:1792). -/
theorem SCS_4M8_SLICE_02_ARROW_3T4_p32 :
    scsArrowV39 {scsStabDiagV39 scs4M8 0 2} {scs3T4} := by
  exact FZIOTEF_TRANS _ _ _ STAB_4M8_02_ARROW_4M8_13_p32 SCS_4M8_SLICE_13_ARROW_3T4_p32
  -- DISCHARGED (k8slice-w1, 2026-11-14): `FZIOTEF_TRANS` via
  -- `{scs_stab_diag_v39 scs_4M8 1 3}`.

/-- HOL `SET_STAB_4M8_ARROW_3T4` (MIQMCSN.hl:1799). -/
theorem SET_STAB_4M8_ARROW_3T4_p32 :
    scsArrowV39 {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}
      {scs3T4} := by
  have hU : scsArrowV39
      ({scsStabDiagV39 scs4M8 0 2} ∪ {scsStabDiagV39 scs4M8 1 3})
      ({scs3T4} ∪ {scs3T4} : Set ScsV39) :=
    FZIOTEF_UNION _ _ _ _ SCS_4M8_SLICE_02_ARROW_3T4_p32
      SCS_4M8_SLICE_13_ARROW_3T4_p32
  have e1 : ({scsStabDiagV39 scs4M8 0 2} ∪ {scsStabDiagV39 scs4M8 1 3} :
      Set ScsV39) = {scsStabDiagV39 scs4M8 0 2, scsStabDiagV39 scs4M8 1 3} := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm,
      or_left_comm, or_assoc]
  have e2 : (({scs3T4} ∪ {scs3T4}) : Set ScsV39) = {scs3T4} := by
    ext t; simp
  rw [e1, e2] at hU
  exact FZIOTEF_TRANS _ _ _ SET_EQ_DIAG_STAB_4M8_p32 hU
  -- DISCHARGED (k8slice-w1, 2026-11-14): `SET_EQ_DIAG_STAB_4M8_p32` +
  -- `FZIOTEF_UNION` of the two slice arrows (set reassociation).

/-! ## Section 6: the 4M6 dichotomy (MIQMCSN.hl:1812-2130) -/

/-- HOL `h0_LT_B_SCS_4M6` (MIQMCSN.hl:1812). -/
theorem h0_LT_B_SCS_4M6_p32 :
    (∀ i j, scsDiag 4 i j → 4 * h0 < scs4M6'.b i j) ∧
    (∀ i j, scsDiag 4 i j → scs4M6'.a i j ≤ cstab) := by
  have hb : ∀ i j, scs4M6'.b i j = scs4M6'.b (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
      funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
    exact funlist_mod_p32
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j (by omega)
  have ha : ∀ i j, scs4M6'.a i j = scs4M6'.a (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j =
      funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
    exact funlist_mod_p32
      [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j (by omega)
  constructor
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [hb]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39, h0]
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [ha]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39, cstab]

/-- HOL `SCS_4M6_STAND_OR_PRO` (MIQMCSN.hl:1825). -/
theorem SCS_4M6_STAND_OR_PRO_p32 (i : ℕ) :
    scs4M6'.a i (i + 1) = 2 ∧ scs4M6'.b i (i + 1) = 2 * h0 ∨
    scs4M6'.a i (i + 1) = 2 * h0 ∧ scs4M6'.b i (i + 1) = cstab := by
  have ha : scs4M6'.a i (i + 1) = scs4M6'.a (i % 4) (i % 4 + 1) := by
    show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (i + 1) =
      funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4)
        (i % 4 + 1)
    exact funlist_step_mod_p32
      [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (by omega)
  have hb : scs4M6'.b i (i + 1) = scs4M6'.b (i % 4) (i % 4 + 1) := by
    show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) =
      funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4)
        (i % 4 + 1)
    exact funlist_step_mod_p32
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (by omega)
  rw [ha, hb]
  have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
  interval_cases i % 4 <;> simp [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39]

/-- HOL `SCS_4M6_STAND` (MIQMCSN.hl:1844). -/
theorem SCS_4M6_STAND_p32 :
    scs4M6'.a 1 2 = 2 ∧ scs4M6'.a 2 3 = 2 ∧ scs4M6'.a 3 4 = 2 ∧
    scs4M6'.a 0 1 = 2 * h0 ∧ scs4M6'.a 1 4 = 2 * h0 ∧
    scs4M6'.b 0 1 = cstab := by
  simp [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39]

/-- HOL `h0_CSTAB_LT_4` (MIQMCSN.hl:1850). -/
theorem h0_CSTAB_LT_4_p32 :
    2 < 2 * h0 ∧ cstab < 4 ∧ 2 ≤ 2 * h0 ∧ cstab ≤ 4 ∧ 2 * h0 < 4 ∧
    2 < 4 ∧ 2 * h0 ≠ 2 := by
  norm_num [h0, cstab]

/-- HOL `EXTREMAL_SCS_4M6` (MIQMCSN.hl:1855). -/
theorem EXTREMAL_SCS_4M6_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M6' →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 1) (v 2) = 2 ∧ dist (v 2) (v 3) = 2 ∧
    dist (v 3) (v 0) = 2 ∧ dist (v 0) (v 1) = cstab := by
  intro h v hv hdist
  -- substrate: `SCS` record facts, `MMs` -> `BBs`, periodicity `v 4 = v 0`
  have his : isScsV39 scs4M6' := SCS_4M6_IS_SCS_p29
  have hbas : scsBasicV39 scs4M6' := SCS_4M6_BASIC
  have hk : scs4M6'.k = 4 := K_SCS_4M6
  have hper : Periodic v 4 := by
    have hp := (MMS_IMP_BBS_p28 scs4M6' v hv).2.1
    rw [hk] at hp
    exact hp
  have hv4 : v 4 = v 0 := by simpa using hper 0
  have hdiag : ∀ i j, scsDiag 4 i j →
      scs4M6'.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4 * h0 < scs4M6'.b i j := by
    intro i j hd
    exact ⟨(h0_LT_B_SCS_4M6_p32).2 i j hd, hdist i j hd, (h0_LT_B_SCS_4M6_p32).1 i j hd⟩
  have hval : ∀ i, (scs4M6'.a i (i + 1) = 2 ∧ scs4M6'.b i (i + 1) = 2 * h0) ∨
      (scs4M6'.a i (i + 1) = 2 * h0 ∧ scs4M6'.b i (i + 1) = cstab) :=
    SCS_4M6_STAND_OR_PRO_p32
  obtain ⟨ha12, ha23, ha34, ha01, ha14, hb01⟩ := SCS_4M6_STAND_p32
  -- the three unit edges (HOL: `PWEIWBZ @ 1/2/3`)
  have h12 : dist (v 1) (v 2) = 2 :=
    PWEIWBZ_kit h scs4M6' v 1 his hbas hk hv hdiag hval ha12
  have h23 : dist (v 2) (v 3) = 2 :=
    PWEIWBZ_kit h scs4M6' v 2 his hbas hk hv hdiag hval ha23
  have h34 : dist (v 3) (v 4) = 2 :=
    PWEIWBZ_kit h scs4M6' v 3 his hbas hk hv hdiag hval ha34
  have h30 : dist (v 3) (v 0) = 2 := by
    rw [← hv4]
    exact h34
  refine ⟨h12, h23, h30, ?_⟩
  -- the quad contradiction: `(v 1, v 2, v 3, v 0)` is a `2,2,2,2*h0` quad
  -- with both diagonals above `cstab` (HOL: `quad_nonexist_849`)
  have hd13 : scsDiag 4 1 3 := by unfold scsDiag; decide
  have hd20 : scsDiag 4 2 0 := by unfold scsDiag; decide
  have hquad : dist (v 1) (v 0) = 2 * h0 → False := fun h10 =>
    quad_nonexist_849_p16 h ⟨v 1, v 2, v 3, v 0, h12, h23, h30, h10,
      le_of_lt (hdist 1 3 hd13), le_of_lt (hdist 2 0 hd20)⟩
  -- HOL: `scs_is_str` case split at `0`, then at `1`
  by_cases hs0 : scsIsStr scs4M6' v 0
  · -- `str 0`: `VASYYAU @ 0` pins `dist(v0,v1) = a 0 1 = 2*h0`
    obtain ⟨hd01, -⟩ := VASYYAU_kit h scs4M6' v 0 his hbas hk hv hdiag hval hs0
    exact (hquad (by simpa [dist_comm] using hd01.trans ha01)).elim
  · by_cases hs1 : scsIsStr scs4M6' v 1
    · -- `str 1`: `VASYYAU @ 1` pins `dist(v1,v4) = a 1 4 = 2*h0`
      obtain ⟨-, hd14⟩ := VASYYAU_kit h scs4M6' v 1 his hbas hk hv hdiag hval hs1
      have h14 : dist (v 1) (v 4) = 2 * h0 := hd14.trans ha14
      have h10 : dist (v 1) (v 0) = 2 * h0 := by
        rw [← hv4]
        exact h14
      exact (hquad h10).elim
    · -- `~str 0 ∧ ~str 1`: `TUAPYYU @ 0` splits `a 0 1` vs `b 0 1`
      obtain hd01 | hd01 :=
        TUAPYYU_kit h scs4M6' v 0 his hbas hk hv hdiag hval hs0 hs1
      · exact (hquad (by simpa [dist_comm] using hd01.trans ha01)).elim
      · exact hd01.trans hb01

/-- HOL `BB_4M6_IMP_scs_4T3` (MIQMCSN.hl:1992). -/
theorem BB_4M6_IMP_scs_4T3_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M6' →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    BBsV39 scs4T3 v := by
  intro h v hv hdiag
  obtain ⟨h12, h23, h30, h01⟩ := EXTREMAL_SCS_4M6_p32 h v hv hdiag
  have hBB : BBsV39 scs4M6' v := MMS_IMP_BBS_p28 scs4M6' v hv
  have hk6 : scs4M6'.k = 4 := K_SCS_4M6
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [hk6] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  -- the two `cstab` diagonals and the `6` upper bounds inherited from `scs_4M6'`
  have hd13 : scsDiag 4 1 3 := by unfold scsDiag; decide
  have hd02 : scsDiag 4 0 2 := by unfold scsDiag; decide
  have h13lt : cstab < dist (v 1) (v 3) := hdiag 1 3 hd13
  have h02lt : cstab < dist (v 0) (v 2) := hdiag 0 2 hd02
  have hb02 : dist (v 0) (v 2) ≤ 6 := by
    have h := (hBB.2.2.1 0 2).2
    rwa [show scs4M6'.b 0 2 = 6 from by
      simp [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39]] at h
  have hb13 : dist (v 1) (v 3) ≤ 6 := by
    have h := (hBB.2.2.1 1 3).2
    rwa [show scs4M6'.b 1 3 = 6 from by
      simp [scs4M6', mkUnadornedV39, funlistV39, psort, assocdV39]] at h
  -- both orientations of the extremal corpus
  have hd01' : dist (v 0) (v 1) = cstab := h01
  have hd10' : dist (v 1) (v 0) = cstab := by rw [dist_comm]; exact h01
  have hd12' : dist (v 1) (v 2) = 2 := h12
  have hd21' : dist (v 2) (v 1) = 2 := by rw [dist_comm]; exact h12
  have hd23' : dist (v 2) (v 3) = 2 := h23
  have hd32' : dist (v 3) (v 2) = 2 := by rw [dist_comm]; exact h23
  have hd30' : dist (v 3) (v 0) = 2 := h30
  have hd03' : dist (v 0) (v 3) = 2 := by rw [dist_comm]; exact h30
  have h02lo : cstab ≤ dist (v 0) (v 2) := le_of_lt h02lt
  have h20lo : cstab ≤ dist (v 2) (v 0) := by rw [dist_comm]; exact le_of_lt h02lt
  have h02hi : dist (v 0) (v 2) ≤ 6 := hb02
  have h20hi : dist (v 2) (v 0) ≤ 6 := by rw [dist_comm]; exact hb02
  have h13lo : cstab ≤ dist (v 1) (v 3) := le_of_lt h13lt
  have h31lo : cstab ≤ dist (v 3) (v 1) := by rw [dist_comm]; exact le_of_lt h13lt
  have h13hi : dist (v 1) (v 3) ≤ 6 := hb13
  have h31hi : dist (v 3) (v 1) ≤ 6 := by rw [dist_comm]; exact hb13
  refine ⟨hBB.1, ?_, ?_, ?_⟩
  · simpa [K_SCS_4T3_p32] using hper
  · intro i j
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hamod : scs4T3.a i j = scs4T3.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hbmod : scs4T3.b i j = scs4T3.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hvij : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    rw [hamod, hbmod, hvij]
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      simp [scs4T3, mkUnadornedV39, funlistV39, psort, assocdV39, dist_self,
        hd01', hd10', hd12', hd21', hd23', hd32', hd30', hd03',
        h02lo, h20lo, h02hi, h20hi, h13lo, h31lo, h13hi, h31hi]
  · exact Or.inr ((hBB.2.2.2).resolve_left (by rw [K_SCS_4M6]; norm_num))

/-- HOL `MM_4M6_IMP_MM_4T3` (MIQMCSN.hl:2031). -/
theorem MM_4M6_IMP_MM_4T3_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M6' →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    MMsV39 scs4T3 ≠ ∅ := by
  intro h v hv hdiag
  refine XWNHLMD_MM_p33 scs4M6' scs4T3 v SCS_4M6_IS_SCS_p29 SCS_4T3_IS_SCS_p32
    SCS_4M6_BASIC SCS_4T3_BASIC_p32 (by rw [K_SCS_4M6, K_SCS_4T3_p32]) hv
    (BB_4M6_IMP_scs_4T3_p32 h v hv hdiag) ?_
  rw [show scs4M6'.d = 0.513 from rfl, show scs4T3.d = 0.513 from rfl]
  -- DISCHARGED (k6-finish-w1, 2026-11-14): `XWNHLMD_MM_p33` at
  -- `(s, s') = (scs4M6', scs4T3)`, `BB_4M6_IMP_scs_4T3_p32` for the `BBs`
  -- slot, equal `d = 0.513` for the `d`-monotonicity slot.

/-- HOL `SCS_4M6_ARROW_SCS_4T3_STAB_4M6` (MIQMCSN.hl:2048). -/
theorem SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32 :
    main_nonlinear_terminal_v11 →
    scsArrowV39 {scs4M6'}
      ({scs4T3} ∪ {s | ∃ i j, scsDiag 4 i j ∧
        s = scsStabDiagV39 scs4M6' i j}) := by
  intro h
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with hs | ⟨i, j, hd, rfl⟩
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact SCS_4T3_IS_SCS_p32
    · exact (STAB_4M6_SCS_p33 i j (show scsDiag scs4M6'.k i j from hd)).1
  · by_cases hempty : MMsV39 scs4M6' = ∅
    · left
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hempty
    · right
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      by_cases hd : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · exact ⟨scs4T3, Or.inl rfl, MM_4M6_IMP_MM_4T3_p32 h v hv hd⟩
      · have hex : ∃ i j, scsDiag 4 i j ∧ dist (v i) (v j) ≤ cstab := by
          by_contra hcon
          exact hd fun i j hdij => by
            by_contra hle
            exact hcon ⟨i, j, hdij, le_of_not_gt hle⟩
        obtain ⟨i, j, hdij, hle⟩ := hex
        exact ⟨scsStabDiagV39 scs4M6' i j, Or.inr ⟨i, j, hdij, rfl⟩,
          MM_4M6_IMP_STAB_4M6_p33 i j hv hdij hle⟩
  -- DISCHARGED (k6-finish-w1, 2026-11-14): `scs_arrow_v39` unfolding:
  -- `isScs` face by `SCS_4T3_IS_SCS_p32`/`STAB_4M6_SCS_p33`; `MMs`
  -- dichotomy by `MM_4M6_IMP_MM_4T3_p32` (diag face) or
  -- `MM_4M6_IMP_STAB_4M6_p33` (a diag pair with `dist ≤ cstab`).

/-- HOL `NWDGKXH` (MIQMCSN.hl:2110). -/
theorem NWDGKXH_p32 :
    main_nonlinear_terminal_v11 → scsArrowV39 {scs4M6'} {scs4T3, scs4T5} := by
  intro h
  have h1 := SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32 h
  have hrefl : scsArrowV39 ({scs4T3} : Set ScsV39) {scs4T3} :=
    FZIOTEF_REFL _ (fun t ht => by
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact SCS_4T3_IS_SCS_p32)
  have hunion : scsArrowV39
      ({scs4T3} ∪ {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M6' i j})
      ({scs4T3} ∪ {scs4T5}) :=
    FZIOTEF_UNION _ _ _ _ hrefl SET_STAB_4M6_ARROW_4T5_p33
  have h2 : scsArrowV39
      ({scs4T3} ∪ {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M6' i j})
      ({scs4T3, scs4T5} : Set ScsV39) := by
    rwa [show ({scs4T3} ∪ {scs4T5} : Set ScsV39) = {scs4T3, scs4T5} from by
      rw [Set.singleton_union]] at hunion
  exact FZIOTEF_TRANS _ _ _ h1 h2
  -- DISCHARGED (k6-finish-w1, 2026-11-14): `FZIOTEF_TRANS` via
  -- `SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32` and the union arrow
  -- (`FZIOTEF_UNION` of `FZIOTEF_REFL {scs4T3}` and
  -- `SET_STAB_4M6_ARROW_4T5_p33`).

/-! ## Section 7: the 4M7 dichotomy (MIQMCSN.hl:2130-2490) -/

/-- HOL `h0_LT_B_SCS_4M7` (MIQMCSN.hl:2130). -/
theorem h0_LT_B_SCS_4M7_p32 :
    (∀ i j, scsDiag 4 i j → 4 * h0 < scs4M7.b i j) ∧
    (∀ i j, scsDiag 4 i j → scs4M7.a i j ≤ cstab) := by
  have hb : ∀ i j, scs4M7.b i j = scs4M7.b (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j =
      funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
    exact funlist_mod_p32 _ _ _ _ _ (by omega)
  have ha : ∀ i j, scs4M7.a i j = scs4M7.a (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j =
      funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
    exact funlist_mod_p32 _ _ _ _ _ (by omega)
  constructor
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [hb]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39, h0]
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [ha]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39, cstab]

/-- HOL `SCS_4M7_STAND_OR_PRO` (MIQMCSN.hl:2143). -/
theorem SCS_4M7_STAND_OR_PRO_p32 (i : ℕ) :
    scs4M7.a i (i + 1) = 2 ∧ scs4M7.b i (i + 1) = 2 * h0 ∨
    scs4M7.a i (i + 1) = 2 * h0 ∧ scs4M7.b i (i + 1) = cstab := by
  have ha : scs4M7.a i (i + 1) = scs4M7.a (i % 4) (i % 4 + 1) :=
    funlist_step_mod_p32
      [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      i (by omega)
  have hb : scs4M7.b i (i + 1) = scs4M7.b (i % 4) (i % 4 + 1) :=
    funlist_step_mod_p32
      [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      (2 * h0) 4 i (by omega)
  rw [ha, hb]
  have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
  interval_cases i % 4 <;> simp [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39]

/-- HOL `SCS_4M7_STAND` (MIQMCSN.hl:2160). -/
theorem SCS_4M7_STAND_p32 :
    scs4M7.a 0 1 = 2 * h0 ∧ scs4M7.a 1 2 = 2 * h0 ∧ scs4M7.a 2 5 = 2 * h0 ∧
    scs4M7.b 1 2 = cstab ∧ scs4M7.b 0 1 = cstab := by
  simp [scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39]

/-- `BBs` transfer from a table-dominating system when only the pointwise
`dist`-bounds are available (the `_12`/`_01` retables below differ from
`scs_4M7` on exactly one class, where the pin on `dist` replaces the table
comparison). -/
private theorem la32BB_of_pt {s t : ScsV39} {v : ℕ → V3} (hk : s.k = t.k)
    (hpt : ∀ i j, s.a i j ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ s.b i j)
    (h : BBsV39 t v) : BBsV39 s v := by
  obtain ⟨hann, hper, -, hfan⟩ := h
  refine ⟨hann, ?_, hpt, ?_⟩
  · rw [hk]; exact hper
  · rcases hfan with h3 | h5
    · exact Or.inl (by omega)
    · exact Or.inr h5

/-- HOL `MIN_NOT_STAND_4M7` (MIQMCSN.hl:2166). -/
theorem MIN_NOT_STAND_4M7_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M7 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 1) (v 2) = 2 * h0 ∨ dist (v 0) (v 1) = 2 * h0 := by
  intro h v hv hdist
  -- substrate: `SCS` record facts, `MMs` -> `BBs`, periodicity, table values
  have his : isScsV39 scs4M7 := SCS_4M7_IS_SCS_p29
  have hbas : scsBasicV39 scs4M7 := SCS_4M7_BASIC_p29
  have hk : scs4M7.k = 4 := K_SCS_4M7_p32
  have hBB : BBsV39 scs4M7 v := MMS_IMP_BBS_p28 scs4M7 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [hk] at hp
    exact hp
  have hv5 : v 5 = v 1 := by
    have hp := hper 1
    simpa using hp
  have hv4 : v 4 = v 0 := by
    have hp := hper 0
    simpa using hp
  have hdiag : ∀ i j, scsDiag 4 i j → scs4M7.a i j ≤ cstab ∧
      cstab < dist (v i) (v j) ∧ 4 * h0 < scs4M7.b i j := by
    intro i j hd
    exact ⟨(h0_LT_B_SCS_4M7_p32).2 i j hd, hdist i j hd, (h0_LT_B_SCS_4M7_p32).1 i j hd⟩
  have hval := SCS_4M7_STAND_OR_PRO_p32
  obtain ⟨ha01, ha12, ha25, hb12, hb01⟩ := SCS_4M7_STAND_p32
  -- HOL: `scs_is_str` case split at `0`, then `1`, then `2`
  by_cases hs0 : scsIsStr scs4M7 v 0
  · -- `str 0`: `VASYYAU @ 0` pins `dist(v0,v1) = a 0 1 = 2*h0`
    obtain ⟨hd01, -⟩ := VASYYAU_kit h scs4M7 v 0 his hbas hk hv hdiag hval hs0
    exact Or.inr (hd01.trans ha01)
  · by_cases hs1 : scsIsStr scs4M7 v 1
    · -- `str 1`: `VASYYAU @ 1` pins `dist(v1,v2) = a 1 2 = 2*h0`
      obtain ⟨hd12, -⟩ := VASYYAU_kit h scs4M7 v 1 his hbas hk hv hdiag hval hs1
      exact Or.inl (hd12.trans ha12)
    · by_cases hs2 : scsIsStr scs4M7 v 2
      · -- `str 2`: `VASYYAU @ 2` pins `dist(v2,v5) = a 2 5 = 2*h0`; `v 5 = v 1`
        obtain ⟨-, hd25⟩ := VASYYAU_kit h scs4M7 v 2 his hbas hk hv hdiag hval hs2
        rw [show 2 + 3 = 5 by norm_num] at hd25
        rw [hv5, dist_comm] at hd25
        exact Or.inl (hd25.trans ha25)
      · -- `~str 0/1/2`: `TUAPYYU @ 1`/`@ 0` split `a` vs `b`; `WKZZEEH @ 1`
        -- kills the double-`b` branch (`v 4 = v 0`, `STR_MOD_EQ`)
        have hs4 : ¬scsIsStr scs4M7 v 4 := by
          intro h4
          exact hs0 (by simpa using (STR_MOD_EQ_p25 scs4M7 v 4 his hk hv 4).mpr h4)
        have hwk : ¬(dist (v 1) (v 4) = cstab ∧ dist (v 1) (v 2) = cstab) := by
          have h' := WKZZEEH_kit h scs4M7 v 1 his hbas hk hv hdiag hval hs1 hs2 hs4
          simpa using h'
        obtain hd12 | hd12 := TUAPYYU_kit h scs4M7 v 1 his hbas hk hv hdiag hval hs1 hs2
        · exact Or.inl (hd12.trans ha12)
        · obtain hd01 | hd01 := TUAPYYU_kit h scs4M7 v 0 his hbas hk hv hdiag hval hs0 hs1
          · exact Or.inr (hd01.trans ha01)
          · exact absurd ⟨by rw [hv4, dist_comm]; exact hd01.trans hb01,
              hd12.trans hb12⟩ hwk

/-- HOL `BB_4M7_IMP_4M6_12` (MIQMCSN.hl:2226). -/
theorem BB_4M7_IMP_4M6_12_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M7 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 1) (v 2) = 2 * h0 → BBsV39 scs4M6' v := by
  intro h v hv hdist h12
  have hBB : BBsV39 scs4M7 v := MMS_IMP_BBS_p28 scs4M7 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [K_SCS_4M7_p32] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h12' : dist (v 2) (v 1) = 2 * h0 := by rw [dist_comm]; exact h12
  -- pointwise target bounds: the tables agree except on the class `{1,2}`,
  -- where `4M6'.b = 2*h0` and the pin `h12` supplies the upper bound
  have hpt : ∀ i j, scs4M6'.a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ scs4M6'.b i j := by
    intro i j
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hA7 : scs4M7.a i j = scs4M7.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB7 : scs4M7.b i j = scs4M7.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((1, 2), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hA6 : scs4M6'.a i j = scs4M6'.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4)
          (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB6 : scs4M6'.b i j = scs4M6'.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4)
          (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA7, hB7, hd] at h7
    rw [hA6, hB6, hd]
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scs4M6', scs4M7, mkUnadornedV39, funlistV39, psort, assocdV39, h0]
        at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h12]; norm_num [h0])
        | (rw [h12']; norm_num [h0])
        | linarith
  exact la32BB_of_pt (s := scs4M6') (t := scs4M7) rfl hpt hBB

/-- HOL `MM_4M7_IMP_MM_4M6_12` (MIQMCSN.hl:2262). -/
theorem MM_4M7_IMP_MM_4M6_12_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M7 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 1) (v 2) = 2 * h0 → MMsV39 scs4M6' ≠ ∅ := by
  intro h v hv hdist h12
  exact XWNHLMD_MM_p33 scs4M7 scs4M6' v SCS_4M7_IS_SCS_p29 SCS_4M6_IS_SCS_p29
    SCS_4M7_BASIC_p29 SCS_4M6_BASIC rfl hv
    (BB_4M7_IMP_4M6_12_p32 h v hv hdist h12) (le_refl _)

/-- HOL `BB_4M7_IMP_4M6_01` (MIQMCSN.hl:2283). -/
theorem BB_4M7_IMP_4M6_01_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M7 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = 2 * h0 →
    BBsV39 (scsPropEquV39 (scsOppV39 scs4M6') 1) v := by
  intro h v hv hdist h01
  have hBB : BBsV39 scs4M7 v := MMS_IMP_BBS_p28 scs4M7 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [K_SCS_4M7_p32] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h01' : dist (v 1) (v 0) = 2 * h0 := by rw [dist_comm]; exact h01
  -- mod-4 invariance of the reflected table (`pe (opp 4M6') 1`)
  have hS01 : isScsV39 (scsPropEquV39 (scsOppV39 scs4M6') 1) :=
    PROP_EQU_IS_SCS_p33 (s := scsOppV39 scs4M6') (k := 4) rfl
      (OPP_IS_SCS_p33 scs4M6' SCS_4M6_IS_SCS_p29) 1
  obtain ⟨-, -, -, -, -, -, -, hpa, -, -, hpb, -, -, -, -, -, -, -, -, -, -⟩ := hS01
  have hpa4 : Periodic2 (scsPropEquV39 (scsOppV39 scs4M6') 1).a 4 := hpa
  have hpb4 : Periodic2 (scsPropEquV39 (scsOppV39 scs4M6') 1).b 4 := hpb
  have hA01 := fun i j =>
    periodic2_mod_eq_p26 (by omega) hpa4 i j
  have hB01 := fun i j =>
    periodic2_mod_eq_p26 (by omega) hpb4 i j
  -- pointwise target bounds: the reflected `a`-table is dominated by the
  -- `scs_4M7` one, the `b`-table agrees except on `{0,1}`, where `h01` pins
  have hpt : ∀ i j, (scsPropEquV39 (scsOppV39 scs4M6') 1).a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ (scsPropEquV39 (scsOppV39 scs4M6') 1).b i j := by
    intro i j
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hA7 : scs4M7.a i j = scs4M7.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB7 : scs4M7.b i j = scs4M7.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((1, 2), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA7, hB7, hd] at h7
    rw [hA01 i j, hB01 i j, hd]
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scsPropEquV39, scsOppV39, peropp2, scs4M6', scs4M7, mkUnadornedV39,
        funlistV39, psort, assocdV39, h0] at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h01]; norm_num [h0])
        | (rw [h01']; norm_num [h0])
        | (norm_num [h0, cstab] at h7 ⊢; linarith)
  exact la32BB_of_pt (s := scsPropEquV39 (scsOppV39 scs4M6') 1) (t := scs4M7)
    rfl hpt hBB

/-- HOL `MM_4M7_IMP_MM_4M6_01` (MIQMCSN.hl:2327). -/
theorem MM_4M7_IMP_MM_4M6_01_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M7 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = 2 * h0 →
    MMsV39 (scsPropEquV39 (scsOppV39 scs4M6') 1) ≠ ∅ := by
  intro h v hv hdist h01
  exact XWNHLMD_MM_p33 scs4M7 (scsPropEquV39 (scsOppV39 scs4M6') 1) v
    SCS_4M7_IS_SCS_p29
    (PROP_EQU_IS_SCS_p33 (s := scsOppV39 scs4M6') (k := 4) rfl
      (OPP_IS_SCS_p33 scs4M6' SCS_4M6_IS_SCS_p29) 1)
    SCS_4M7_BASIC_p29 ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl hv
    (BB_4M7_IMP_4M6_01_p32 h v hv hdist h01) (le_refl _)

/-- In-region twin of HOL `MM_4M7_IMP_STAB_4M7` (MIQMCSN.hl:1101): the
stab-diag nonemptiness consumed by `SCS_4M7_ARROW_STAB_4M7_4M6` below (the
public `_p32` skeleton at Section 3 is outside this lane's K7 region and is
left untouched).  `XWNHLMD_MM` on `s' = scsStabDiagV39 scs4M7 i j` over the
proved `BB_4M7_IMP_BB_STAN_4M7_p32`. -/
private theorem la32MM_4M7_IMP_STAB (v : ℕ → V3) (i j : ℕ)
    (h1 : v ∈ MMsV39 scs4M7) (h2 : scsDiag 4 i j)
    (h3 : dist (v i) (v j) ≤ cstab) :
    MMsV39 (scsStabDiagV39 scs4M7 i j) ≠ ∅ := by
  have hd' : scsDiag scs4M7.k i j := by rw [K_SCS_4M7_p32]; exact h2
  exact XWNHLMD_MM_p33 scs4M7 (scsStabDiagV39 scs4M7 i j) v
    SCS_4M7_IS_SCS_p29 (STAB_4M7_SCS_p33 i j hd').1 SCS_4M7_BASIC_p29
    (STAB_4M7_SCS_p33 i j hd').2 rfl h1
    (BB_4M7_IMP_BB_STAN_4M7_p32 v i j (MMS_IMP_BBS_p28 scs4M7 v h1) h2 h3)
    (le_refl _)

/-- HOL `SCS_4M7_ARROW_STAB_4M7_4M6` (MIQMCSN.hl:2361). -/
theorem SCS_4M7_ARROW_STAB_4M7_4M6_p32 :
    main_nonlinear_terminal_v11 →
    scsArrowV39 {scs4M7}
      ({scs4M6', scsPropEquV39 (scsOppV39 scs4M6') 1} ∪
        {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}) := by
  intro h
  refine ⟨?_, ?_⟩
  · -- every target member is an `scs` system
    rintro t (ht | ht)
    · rcases Set.mem_insert_iff.mp ht with ht | ht
      · rw [ht]; exact SCS_4M6_IS_SCS_p29
      · rw [Set.mem_singleton_iff] at ht
        rw [ht]
        exact PROP_EQU_IS_SCS_p33 (s := scsOppV39 scs4M6') (k := 4) rfl
          (OPP_IS_SCS_p33 scs4M6' SCS_4M6_IS_SCS_p29) 1
    · obtain ⟨i, j, hd, rfl⟩ := ht
      exact (STAB_4M7_SCS_p33 i j (by rw [K_SCS_4M7_p32]; exact hd)).1
  · -- the realisation dichotomy: extremal (`MIN_NOT_STAND`) or stab slice
    by_cases hempty : ∀ s ∈ ({scs4M7} : Set ScsV39), MMsV39 s = ∅
    · exact Or.inl hempty
    · push_neg at hempty
      obtain ⟨s, hs, hne⟩ := hempty
      rw [Set.mem_singleton_iff] at hs
      subst hs
      obtain ⟨v, hv⟩ := hne
      by_cases hstr : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · rcases MIN_NOT_STAND_4M7_p32 h v hv hstr with h12 | h01
        · exact Or.inr ⟨scs4M6', by simp,
            MM_4M7_IMP_MM_4M6_12_p32 h v hv hstr h12⟩
        · exact Or.inr ⟨scsPropEquV39 (scsOppV39 scs4M6') 1, by simp,
            MM_4M7_IMP_MM_4M6_01_p32 h v hv hstr h01⟩
      · push_neg at hstr
        obtain ⟨i, j, hd, hle⟩ := hstr
        exact Or.inr ⟨scsStabDiagV39 scs4M7 i j,
          Or.inr ⟨i, j, hd, rfl⟩,
          la32MM_4M7_IMP_STAB v i j hv hd hle⟩

/-- HOL `K_SCS_OPP_4M6` (MIQMCSN.hl:2443). -/
theorem K_SCS_OPP_4M6_p32 : (scsOppV39 scs4M6').k = 4 := rfl

/-- HOL `SCS_4M6_OPP_IS_SCS` (MIQMCSN.hl:2447). Discharged: direct
21-conjunct `is_scs_v39` verification of the `peropp2`-transported tables —
`peropp_periodic`/`la32periodic2_peropp2` for the periodicity pieces, 16-cell
residue sweeps for symmetry/dominance/lower bounds, the edge bound by the
`2*h0 ≤ cstab` window, and the card bound `{2}` (`1 + 4 ≤ 6`) from the
peropp2-reflected edge table. -/
theorem SCS_4M6_OPP_IS_SCS_p32 : isScsV39 (scsOppV39 scs4M6') := by
  unfold isScsV39 scsOppV39 scs4M6' mkUnadornedV39
  dsimp only
  have pa : Periodic2 (peropp2 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4) 4) 4 :=
    la32periodic2_peropp2 _ _
  have pb : Periodic2 (peropp2 (funlistV39 [((0, 1), cstab), ((0, 2), 6),
      ((1, 3), 6)] (2 * h0) 4) 4) 4 :=
    la32periodic2_peropp2 _ _
  refine ⟨by norm_num, by norm_num, by norm_num, peropp_periodic _ _, peropp_periodic _ _,
    peropp_periodic _ _, peropp_periodic _ _, pa, pa, pb, pb, fun _ _ => ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, ?_⟩
  · intro i j
    simp only [peropp2]
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · intro i j
    simp only [peropp2]
    refine ⟨le_refl _, ?_, le_refl _⟩
    have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · intro i; simp [peropp2, funlistV39]
  · rintro i j ⟨hik, hjk, hne⟩
    interval_cases i <;> interval_cases j <;>
      simp_all [peropp2, funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · intro i hk3
    omega
  · intro i hk4
    simp only [peropp2]
    rw [← Nat.mod_add_mod i 4 1]
    have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
    interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · have key : ∀ r : ℕ, r < 4 →
        ((2 * h0 < peropp2 (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)]
              (2 * h0) 4) 4 r ((r + 1) % 4) ∨
            2 < peropp2 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)]
              2 4) 4 r ((r + 1) % 4)) ↔ r = 2) := by
      intro r hr
      interval_cases r <;>
        simp [peropp2, funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
    have p2mod : ∀ (f : ℕ → ℕ → ℝ) (i j : ℕ),
        peropp2 f 4 i j = peropp2 f 4 (i % 4) (j % 4) := by
      intro f i j
      simp only [peropp2, Nat.mod_mod]
    have hS : {i | i < 4 ∧ (2 * h0 < peropp2 (funlistV39 [((0, 1), cstab), ((0, 2), 6),
                ((1, 3), 6)] (2 * h0) 4) 4 i (i + 1) ∨
              2 < peropp2 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)]
                2 4) 4 i (i + 1))} = {2} := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      rw [p2mod _ i (i + 1), p2mod _ i (i + 1), ← Nat.mod_add_mod i 4 1]
      rw [key (i % 4) (Nat.mod_lt i (by omega))]
      omega
    rw [hS]
    simp

/-- HOL `YOBIMPP` (MIQMCSN.hl:2453). -/
theorem YOBIMPP_p32 :
    main_nonlinear_terminal_v11 →
    scsArrowV39 {scs4M7} {scs4M6', scs3T3, scs3M1, scs3T4} := by
  intro h
  -- the intermediate set `{4M6', pe (opp 4M6') 1} ∪ stab-diag`
  have h1 : scsArrowV39 {scs4M7}
      (({scs4M6'} ∪ {scsPropEquV39 (scsOppV39 scs4M6') 1}) ∪
        {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}) := by
    have h0 := SCS_4M7_ARROW_STAB_4M7_4M6_p32 h
    rwa [show ({scs4M6', scsPropEquV39 (scsOppV39 scs4M6') 1} : Set ScsV39)
        = {scs4M6'} ∪ {scsPropEquV39 (scsOppV39 scs4M6') 1} from by
      ext x; simp [or_comm]] at h0
  -- `{4M6'} -> {4M6'}` (reflexivity) and `{pe (opp 4M6') 1} -> {4M6'}` (opp chain)
  have hself : scsArrowV39 ({scs4M6'} : Set ScsV39) {scs4M6'} :=
    FZIOTEF_REFL _ (fun t ht => by
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact SCS_4M6_IS_SCS_p29)
  have hpe : scsArrowV39 {scsPropEquV39 (scsOppV39 scs4M6') 1} {scs4M6'} := by
    have hB : isScsV39 (scsOppV39 scs4M6') := SCS_4M6_OPP_IS_SCS_p32
    have hstep : scsArrowV39 {scsPropEquV39 (scsOppV39 scs4M6') 1}
        {scsPropEquV39 (scsPropEquV39 (scsOppV39 scs4M6') 1) (4 - 1 % 4)} :=
      YXIONXL3_p33 _ (4 - 1 % 4)
        (PROP_EQU_IS_SCS_p33 (s := scsOppV39 scs4M6') (k := 4) rfl hB 1)
    have hid : scsPropEquV39 (scsPropEquV39 (scsOppV39 scs4M6') 1) (4 - 1 % 4)
        = scsOppV39 scs4M6' := (PRO_EQU_ID1_p33 (s := scsOppV39 scs4M6') (k := 4) rfl hB 1).symm
    rw [hid] at hstep
    have hback : scsArrowV39 {scsOppV39 scs4M6'} {scs4M6'} := by
      have h2 := YXIONXL2_p33 (scsOppV39 scs4M6') hB (by
        rw [K_SCS_OPP_4M6_p32]; norm_num)
      rwa [SCS_OPP_REFL_fb scs4M6' SCS_4M6_IS_SCS_p29] at h2
    exact FZIOTEF_TRANS _ _ _ hstep hback
  have hAB : scsArrowV39 ({scs4M6'} ∪ {scsPropEquV39 (scsOppV39 scs4M6') 1})
      {scs4M6'} := by
    have h0 := FZIOTEF_UNION ({scs4M6'} : Set ScsV39) {scs4M6'}
      {scsPropEquV39 (scsOppV39 scs4M6') 1} {scs4M6'} hself hpe
    rwa [show ({scs4M6'} ∪ {scs4M6'} : Set ScsV39) = {scs4M6'} from by
      ext x; simp] at h0
  have h2 : scsArrowV39
      (({scs4M6'} ∪ {scsPropEquV39 (scsOppV39 scs4M6') 1}) ∪
        {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j})
      {scs4M6', scs3T3, scs3M1, scs3T4} := by
    have h0 := FZIOTEF_UNION ({scs4M6'} ∪ {scsPropEquV39 (scsOppV39 scs4M6') 1})
      {scs4M6'} {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M7 i j}
      {scs3T3, scs3M1, scs3T4} hAB STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32
    rwa [show (({scs4M6'} ∪ {scs3T3, scs3M1, scs3T4}) : Set ScsV39)
        = {scs4M6', scs3T3, scs3M1, scs3T4} from by
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]] at h0
  exact FZIOTEF_TRANS _ _ _ h1 h2

/-! ## Section 8: the 4M8 dichotomy (MIQMCSN.hl:2491-3053) -/

/-- HOL `BB_4M8_IMP_4M6_23` (MIQMCSN.hl:2491). As `BB_4M7_IMP_4M6_12_p32`:
the tables agree except on the class `{2,3}`, where `4M6'.b = 2*h0` and the
pin `dist(v2,v3) = 2*h0` supplies the upper bound. -/
theorem BB_4M8_IMP_4M6_23_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 2) (v 3) = 2 * h0 → BBsV39 scs4M6' v := by
  intro h v hv hdist h23
  have hBB : BBsV39 scs4M8 v := MMS_IMP_BBS_p28 scs4M8 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [show scs4M8.k = 4 from rfl] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h23' : dist (v 3) (v 2) = 2 * h0 := by rw [dist_comm]; exact h23
  -- pointwise target bounds: the tables agree except on the class `{2,3}`,
  -- where `4M6'.b = 2*h0` and the pin `h23` supplies the upper bound
  have hpt : ∀ i j, scs4M6'.a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ scs4M6'.b i j := by
    intro i j
    have hA8 : scs4M8.a i j = scs4M8.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB8 : scs4M8.b i j = scs4M8.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hA6 : scs4M6'.a i j = scs4M6'.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4)
          (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB6 : scs4M6'.b i j = scs4M6'.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i j =
        funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4)
          (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA8, hB8, hd] at h7
    rw [hA6, hB6, hd]
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scs4M6', scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, h0]
        at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h23]; norm_num [h0])
        | (rw [h23']; norm_num [h0])
        | linarith
  exact la32BB_of_pt (s := scs4M6') (t := scs4M8) rfl hpt hBB

/-- HOL `MM_4M8_IMP_MM_4M6_23` (MIQMCSN.hl:2527). -/
theorem MM_4M8_IMP_MM_4M6_23_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 2) (v 3) = 2 * h0 → MMsV39 scs4M6' ≠ ∅ := by
  intro h v hv hdist h23
  exact XWNHLMD_MM_p33 scs4M8 scs4M6' v SCS_4M8_IS_SCS_p29 SCS_4M6_IS_SCS_p29
    SCS_4M8_BASIC_p29 SCS_4M6_BASIC rfl hv
    (BB_4M8_IMP_4M6_23_p32 h v hv hdist h23) (le_refl _)

/-- HOL `BB_4M8_IMP_4M6_01` (MIQMCSN.hl:2548). As `BB_4M7_IMP_4M6_01_p32`
on the plain `opp 4M6'` table (`peropp2` reflection): the reflected tables
agree with the `scs_4M8` ones except on the class `{0,1}`, where
`(opp 4M6').b = 2*h0` and the pin `dist(v0,v1) = 2*h0` supplies the upper
bound. -/
theorem BB_4M8_IMP_4M6_01_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = 2 * h0 → BBsV39 (scsOppV39 scs4M6') v := by
  intro h v hv hdist h01
  have hBB : BBsV39 scs4M8 v := MMS_IMP_BBS_p28 scs4M8 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [show scs4M8.k = 4 from rfl] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h01' : dist (v 1) (v 0) = 2 * h0 := by rw [dist_comm]; exact h01
  -- mod-4 invariance of the reflected table (`peropp2` is periodic)
  obtain ⟨-, -, -, -, -, -, -, hpa, -, -, hpb, -⟩ := SCS_4M6_OPP_IS_SCS_p32
  have hpa4 : Periodic2 (scsOppV39 scs4M6').a 4 := hpa
  have hpb4 : Periodic2 (scsOppV39 scs4M6').b 4 := hpb
  have hA01 := fun i j => periodic2_mod_eq_p26 (by omega : 0 < 4) hpa4 i j
  have hB01 := fun i j => periodic2_mod_eq_p26 (by omega : 0 < 4) hpb4 i j
  -- pointwise target bounds: the reflected `a`-table is dominated by the
  -- `scs_4M8` one, the `b`-table agrees except on `{0,1}`, where `h01` pins
  have hpt : ∀ i j, (scsOppV39 scs4M6').a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ (scsOppV39 scs4M6').b i j := by
    intro i j
    have hA8 : scs4M8.a i j = scs4M8.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB8 : scs4M8.b i j = scs4M8.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA8, hB8, hd] at h7
    rw [hA01 i j, hB01 i j, hd]
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scsOppV39, peropp2, scs4M6', scs4M8, mkUnadornedV39, funlistV39,
        psort, assocdV39, h0] at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h01]; norm_num [h0])
        | (rw [h01']; norm_num [h0])
        | (norm_num [h0] at h7 ⊢; linarith)
  exact la32BB_of_pt (s := scsOppV39 scs4M6') (t := scs4M8) rfl hpt hBB

/-- HOL `MM_4M8_IMP_MM_4M6_01` (MIQMCSN.hl:2594). -/
theorem MM_4M8_IMP_MM_4M6_01_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = 2 * h0 → MMsV39 (scsOppV39 scs4M6') ≠ ∅ := by
  intro h v hv hdist h01
  exact XWNHLMD_MM_p33 scs4M8 (scsOppV39 scs4M6') v
    SCS_4M8_IS_SCS_p29 SCS_4M6_OPP_IS_SCS_p32 SCS_4M8_BASIC_p29
    (BASIC_OPP_p16 scs4M6' SCS_4M6_IS_SCS_p29 SCS_4M6_BASIC) rfl hv
    (BB_4M8_IMP_4M6_01_p32 h v hv hdist h01) (le_refl _)

/-- HOL `h0_LT_B_SCS_4M8` (MIQMCSN.hl:2627). -/
theorem h0_LT_B_SCS_4M8_p32 :
    (∀ i j, scsDiag 4 i j → 4 * h0 < scs4M8.b i j) ∧
    (∀ i j, scsDiag 4 i j → scs4M8.a i j ≤ cstab) := by
  have hb : ∀ i j, scs4M8.b i j = scs4M8.b (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j =
      funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
    exact funlist_mod_p32 _ _ _ _ _ (by omega)
  have ha : ∀ i j, scs4M8.a i j = scs4M8.a (i % 4) (j % 4) := by
    intro i j
    show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j =
      funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
    exact funlist_mod_p32 _ _ _ _ _ (by omega)
  constructor
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [hb]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, h0]
  · intro i j hd
    have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4' : j % 4 < 4 := Nat.mod_lt j (by omega)
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hs : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    have hi1 : (i + 1) % 4 = (i % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq i 4) (Nat.ModEq.refl 1)).symm
    have hj1 : (j + 1) % 4 = (j % 4 + 1) % 4 :=
      (Nat.ModEq.add (Nat.mod_modEq j 4) (Nat.ModEq.refl 1)).symm
    obtain ⟨hd1, hd2, hd3⟩ := hd
    rw [ha]
    rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
      simp only [hr, hs, hi1, hj1] at hd1 hd2 hd3 ⊢ <;>
      first
        | exact absurd trivial hd1
        | exact absurd trivial hd2
        | exact absurd trivial hd3
        | norm_num [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, cstab]

/-- HOL `SCS_4M8_STAND_OR_PRO` (MIQMCSN.hl:2640). -/
theorem SCS_4M8_STAND_OR_PRO_p32 (i : ℕ) :
    scs4M8.a i (i + 1) = 2 ∧ scs4M8.b i (i + 1) = 2 * h0 ∨
    scs4M8.a i (i + 1) = 2 * h0 ∧ scs4M8.b i (i + 1) = cstab := by
  have ha : scs4M8.a i (i + 1) = scs4M8.a (i % 4) (i % 4 + 1) :=
    funlist_step_mod_p32
      [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      i (by omega)
  have hb : scs4M8.b i (i + 1) = scs4M8.b (i % 4) (i % 4 + 1) :=
    funlist_step_mod_p32
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      (2 * h0) 4 i (by omega)
  rw [ha, hb]
  have h4 : i % 4 < 4 := Nat.mod_lt i (by omega)
  interval_cases i % 4 <;> simp [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39]

/-- HOL `SCS_4M8_STAND` (MIQMCSN.hl:2659). -/
theorem SCS_4M8_STAND_p32 :
    scs4M8.a 0 1 = 2 * h0 ∧ scs4M8.a 1 2 = 2 ∧ scs4M8.a 2 5 = 2 ∧
    scs4M8.b 1 2 = 2 * h0 ∧ scs4M8.b 0 1 = cstab ∧ scs4M8.a 2 3 = 2 * h0 ∧
    scs4M8.a 3 4 = 2 ∧ scs4M8.b 2 3 = cstab ∧ scs4M8.a 1 4 = 2 * h0 ∧
    scs4M8.a 3 6 = 2 * h0 := by
  simp [scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39]

/-- HOL `MIN_NOT_STAND_4M8` (MIQMCSN.hl:2669). As `MIN_NOT_STAND_4M7_p32`
on `scs_4M8`: `VASYYAU` at the straight index for the four straight leaves;
the all-non-straight leaf splits on `TUAPYYU @ 0` / `@ 2` (the `2*h0` branch
lands in the first two disjuncts, the two `cstab` branches in the third) with
the two remaining unit edges supplied by `YEBWJNG @ 1` / `@ 3`. -/
theorem MIN_NOT_STAND_4M8_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 2) (v 3) = 2 * h0 ∨ dist (v 0) (v 1) = 2 * h0 ∨
    (dist (v 0) (v 1) = cstab ∧ dist (v 1) (v 2) = 2 ∧
      dist (v 2) (v 3) = cstab ∧ dist (v 3) (v 0) = 2) := by
  intro h v hv hdist
  have his : isScsV39 scs4M8 := SCS_4M8_IS_SCS_p29
  have hbas : scsBasicV39 scs4M8 := SCS_4M8_BASIC_p29
  have hk : scs4M8.k = 4 := rfl
  have hBB : BBsV39 scs4M8 v := MMS_IMP_BBS_p28 scs4M8 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [hk] at hp
    exact hp
  have hv4 : v 4 = v 0 := by
    have hp := hper 0
    simpa using hp
  have hv6 : v 6 = v 2 := by
    have hp := hper 2
    simpa using hp
  have hdiag : ∀ i j, scsDiag 4 i j → scs4M8.a i j ≤ cstab ∧
      cstab < dist (v i) (v j) ∧ 4 * h0 < scs4M8.b i j := by
    intro i j hd
    exact ⟨(h0_LT_B_SCS_4M8_p32).2 i j hd, hdist i j hd, (h0_LT_B_SCS_4M8_p32).1 i j hd⟩
  have hval := SCS_4M8_STAND_OR_PRO_p32
  obtain ⟨ha01, ha12, ha25, hb12, hb01, ha23, ha34, hb23, ha14, ha36⟩ :=
    SCS_4M8_STAND_p32
  by_cases hs0 : scsIsStr scs4M8 v 0
  · -- `str 0`: `VASYYAU @ 0` pins `dist(v0,v1) = a 0 1 = 2*h0`
    obtain ⟨hd01, -⟩ := VASYYAU_kit h scs4M8 v 0 his hbas hk hv hdiag hval hs0
    exact Or.inr (Or.inl (hd01.trans ha01))
  · by_cases hs2 : scsIsStr scs4M8 v 2
    · -- `str 2`: `VASYYAU @ 2` pins `dist(v2,v3) = a 2 3 = 2*h0`
      obtain ⟨hd23, -⟩ := VASYYAU_kit h scs4M8 v 2 his hbas hk hv hdiag hval hs2
      exact Or.inl (hd23.trans ha23)
    · by_cases hs1 : scsIsStr scs4M8 v 1
      · -- `str 1`: `VASYYAU @ 1` pins `dist(v1,v4) = a 1 4 = 2*h0`; `v 4 = v 0`
        obtain ⟨-, hd14⟩ := VASYYAU_kit h scs4M8 v 1 his hbas hk hv hdiag hval hs1
        rw [show 1 + 3 = 4 by norm_num, ha14, hv4, dist_comm] at hd14
        exact Or.inr (Or.inl hd14)
      · by_cases hs3 : scsIsStr scs4M8 v 3
        · -- `str 3`: `VASYYAU @ 3` pins `dist(v3,v6) = a 3 6 = 2*h0`; `v 6 = v 2`
          obtain ⟨-, hd36⟩ := VASYYAU_kit h scs4M8 v 3 his hbas hk hv hdiag hval hs3
          rw [show 3 + 3 = 6 by norm_num, ha36, hv6, dist_comm] at hd36
          exact Or.inl hd36
        · -- `~str 0/1/2/3`: `TUAPYYU @ 0`/`@ 2` split `a` vs `b`; the two
          -- `b` branches (`cstab`) are the protruding configuration, whose
          -- unit edges come from `YEBWJNG @ 1`/`@ 3`
          have hs4 : ¬scsIsStr scs4M8 v 4 := by
            intro h4
            exact hs0 (by simpa using (STR_MOD_EQ_p25 scs4M8 v 4 his hk hv 4).mpr h4)
          obtain hd01 | hd01 := TUAPYYU_kit h scs4M8 v 0 his hbas hk hv hdiag hval hs0 hs1
          · exact Or.inr (Or.inl (hd01.trans ha01))
          · obtain hd23 | hd23 := TUAPYYU_kit h scs4M8 v 2 his hbas hk hv hdiag hval hs2 hs3
            · exact Or.inl (hd23.trans ha23)
            · have h12 : dist (v 1) (v 2) = 2 := by
                simpa using YEBWJNG_kit h scs4M8 v 1 his hbas hk hv hdiag hval hs1 hs2 ha12
              have h30 : dist (v 3) (v 0) = 2 := by
                have h34 : dist (v 3) (v 4) = 2 := by
                  simpa using
                    YEBWJNG_kit h scs4M8 v 3 his hbas hk hv hdiag hval hs3 hs4 ha34
                rwa [hv4] at h34
              exact Or.inr (Or.inr ⟨hd01.trans hb01, h12, hd23.trans hb23, h30⟩)

/-- HOL `BB_4M8_IMP_scs_4M8_02` (MIQMCSN.hl:2757). The `scs_4M8_02` tables
differ from the `scs_4M8` ones on the classes `{0,1}`/`{2,3}` (higher `a`,
pinned by the two `cstab` edges), `{0,3}`/`{1,2}` (lower `b = 2`, pinned by
the two unit edges) and `{0,2}` (lower `b = 3.62`, the given bound). -/
theorem BB_4M8_IMP_scs_4M8_02_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = cstab → dist (v 1) (v 2) = 2 →
    dist (v 2) (v 3) = cstab → dist (v 3) (v 0) = 2 →
    dist (v 0) (v 2) ≤ 3.62 → BBsV39 scs4M8_02 v := by
  intro h v hv hdist h01 h12 h23 h30 h02le
  have hBB : BBsV39 scs4M8 v := MMS_IMP_BBS_p28 scs4M8 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [show scs4M8.k = 4 from rfl] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h01' : dist (v 1) (v 0) = cstab := by rw [dist_comm]; exact h01
  have h23' : dist (v 3) (v 2) = cstab := by rw [dist_comm]; exact h23
  have h21 : dist (v 2) (v 1) = 2 := by rw [dist_comm]; exact h12
  have h03 : dist (v 0) (v 3) = 2 := by rw [dist_comm]; exact h30
  have h20le : dist (v 2) (v 0) ≤ 3.62 := by rw [dist_comm]; exact h02le
  have hpt : ∀ i j, scs4M8_02.a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ scs4M8_02.b i j := by
    intro i j
    have hA8 : scs4M8.a i j = scs4M8.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB8 : scs4M8.b i j = scs4M8.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hA2 : scs4M8_02.a i j = scs4M8_02.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB2 : scs4M8_02.b i j = scs4M8_02.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 3.62),
        ((1, 3), 6)] 2 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 3.62), ((1, 3), 6)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA8, hB8, hd] at h7
    rw [hA2, hB2, hd]
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scs4M8_02, scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, h0,
        cstab] at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h01]; norm_num [h0, cstab])
        | (rw [h01']; norm_num [h0, cstab])
        | (rw [h23]; norm_num [h0, cstab])
        | (rw [h23']; norm_num [h0, cstab])
        | (rw [h12]; norm_num [h0, cstab])
        | (rw [h21]; norm_num [h0, cstab])
        | (rw [h30]; norm_num [h0, cstab])
        | (rw [h03]; norm_num [h0, cstab])
        | exact h02le
        | exact h20le
        | (exact ⟨h7.1, by linarith⟩)
        | exact h7.1
        | exact h7.2
        | linarith
  exact la32BB_of_pt (s := scs4M8_02) (t := scs4M8) rfl hpt hBB

/-- HOL `MM_4M8_IMP_MM_4M8_02` (MIQMCSN.hl:2796). -/
theorem MM_4M8_IMP_MM_4M8_02_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = cstab → dist (v 1) (v 2) = 2 →
    dist (v 2) (v 3) = cstab → dist (v 3) (v 0) = 2 →
    dist (v 0) (v 2) ≤ 3.62 → MMsV39 scs4M8_02 ≠ ∅ := by
  intro h v hv hdist h01 h12 h23 h30 h02le
  exact XWNHLMD_MM_p33 scs4M8 scs4M8_02 v SCS_4M8_IS_SCS_p29
    SCS_4M8_02_IS_SCS_p32 SCS_4M8_BASIC_p29 SCS_4M8_02_BASIC_p32 rfl hv
    (BB_4M8_IMP_scs_4M8_02_p32 h v hv hdist h01 h12 h23 h30 h02le) (le_refl _)

/-- HOL `BB_4M8_IMP_scs_4M8_13` (MIQMCSN.hl:2814). As the `_02` twin with the
`{1,3}` `b`-slot lowered to `3.62` (given bound) instead of `{0,2}`. -/
theorem BB_4M8_IMP_scs_4M8_13_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = cstab → dist (v 1) (v 2) = 2 →
    dist (v 2) (v 3) = cstab → dist (v 3) (v 0) = 2 →
    dist (v 1) (v 3) ≤ 3.62 → BBsV39 scs4M8_13 v := by
  intro h v hv hdist h01 h12 h23 h30 h13le
  have hBB : BBsV39 scs4M8 v := MMS_IMP_BBS_p28 scs4M8 v hv
  have hper : Periodic v 4 := by
    have hp := hBB.2.1
    rw [show scs4M8.k = 4 from rfl] at hp
    exact hp
  have hvmod : ∀ i, v (i % 4) = v i := fun i => periodic_mod_eq_p23 hper i
  have h01' : dist (v 1) (v 0) = cstab := by rw [dist_comm]; exact h01
  have h23' : dist (v 3) (v 2) = cstab := by rw [dist_comm]; exact h23
  have h21 : dist (v 2) (v 1) = 2 := by rw [dist_comm]; exact h12
  have h03 : dist (v 0) (v 3) = 2 := by rw [dist_comm]; exact h30
  have h31le : dist (v 3) (v 1) ≤ 3.62 := by rw [dist_comm]; exact h13le
  have hpt : ∀ i j, scs4M8_13.a i j ≤ dist (v i) (v j) ∧
      dist (v i) (v j) ≤ scs4M8_13.b i j := by
    intro i j
    have hA8 : scs4M8.a i j = scs4M8.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB8 : scs4M8.b i j = scs4M8.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
        ((1, 3), 6)] (2 * h0) 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hA2 : scs4M8_13.a i j = scs4M8_13.a (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab),
        ((1, 3), cstab)] 2 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), cstab), ((1, 3), cstab)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hB2 : scs4M8_13.b i j = scs4M8_13.b (i % 4) (j % 4) := by
      show funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6),
        ((1, 3), 3.62)] 2 4 i j = funlistV39 [((0, 1), cstab), ((2, 3), cstab),
        ((0, 2), 6), ((1, 3), 3.62)] 2 4 (i % 4) (j % 4)
      exact funlist_mod_p32 _ _ _ _ _ (by omega)
    have hd : dist (v i) (v j) = dist (v (i % 4)) (v (j % 4)) := by
      rw [← hvmod i, ← hvmod j]
    have h7 := hBB.2.2.1 i j
    rw [hA8, hB8, hd] at h7
    rw [hA2, hB2, hd]
    have h4i : i % 4 < 4 := Nat.mod_lt i (by omega)
    have h4j : j % 4 < 4 := Nat.mod_lt j (by omega)
    interval_cases i % 4 <;> interval_cases j % 4 <;>
      norm_num [scs4M8_13, scs4M8, mkUnadornedV39, funlistV39, psort, assocdV39, h0,
        cstab] at h7 ⊢ <;>
      first
        | exact h7
        | (rw [h01]; norm_num [h0, cstab])
        | (rw [h01']; norm_num [h0, cstab])
        | (rw [h23]; norm_num [h0, cstab])
        | (rw [h23']; norm_num [h0, cstab])
        | (rw [h12]; norm_num [h0, cstab])
        | (rw [h21]; norm_num [h0, cstab])
        | (rw [h30]; norm_num [h0, cstab])
        | (rw [h03]; norm_num [h0, cstab])
        | exact h13le
        | exact h31le
        | (exact ⟨h7.1, by linarith⟩)
        | exact h7.1
        | exact h7.2
        | linarith
  exact la32BB_of_pt (s := scs4M8_13) (t := scs4M8) rfl hpt hBB

/-- HOL `MM_4M8_IMP_MM_4M8_13` (MIQMCSN.hl:2853). -/
theorem MM_4M8_IMP_MM_4M8_13_p32 :
    main_nonlinear_terminal_v11 → ∀ v : ℕ → V3, v ∈ MMsV39 scs4M8 →
    (∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)) →
    dist (v 0) (v 1) = cstab → dist (v 1) (v 2) = 2 →
    dist (v 2) (v 3) = cstab → dist (v 3) (v 0) = 2 →
    dist (v 1) (v 3) ≤ 3.62 → MMsV39 scs4M8_13 ≠ ∅ := by
  intro h v hv hdist h01 h12 h23 h30 h13le
  exact XWNHLMD_MM_p33 scs4M8 scs4M8_13 v SCS_4M8_IS_SCS_p29
    SCS_4M8_13_IS_SCS_p32 SCS_4M8_BASIC_p29 SCS_4M8_13_BASIC_p32 rfl hv
    (BB_4M8_IMP_scs_4M8_13_p32 h v hv hdist h01 h12 h23 h30 h13le) (le_refl _)

/-- HOL `SCS_4M8_ARROW_STEP_ONE` (MIQMCSN.hl:2874). -/
theorem SCS_4M8_ARROW_STEP_ONE_p32 :
    main_nonlinear_terminal_v11 →
    scsArrowV39 {scs4M8}
      ({scs4M6', scsOppV39 scs4M6', scs4M8_02, scs4M8_13} ∪
        {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}) := by
  intro h
  refine ⟨?_, ?_⟩
  · -- every target member is an `scs` system
    rintro t (ht | ⟨i, j, hd, rfl⟩)
    · rcases Set.mem_insert_iff.mp ht with ht | ht
      · rw [ht]; exact SCS_4M6_IS_SCS_p29
      · rcases Set.mem_insert_iff.mp ht with ht | ht
        · rw [ht]; exact OPP_IS_SCS_p33 scs4M6' SCS_4M6_IS_SCS_p29
        · rcases Set.mem_insert_iff.mp ht with ht | ht
          · rw [ht]; exact SCS_4M8_02_IS_SCS_p32
          · rw [Set.mem_singleton_iff] at ht
            rw [ht]; exact SCS_4M8_13_IS_SCS_p32
    · exact (STAB_4M8_SCS_p33 i j (by rw [K_SCS_4M8_p33]; exact hd)).1
  · -- the realisation dichotomy: extremal (`MIN_NOT_STAND_4M8`) or stab slice
    by_cases hempty : ∀ s ∈ ({scs4M8} : Set ScsV39), MMsV39 s = ∅
    · exact Or.inl hempty
    · push_neg at hempty
      obtain ⟨s, hs, hne⟩ := hempty
      rw [Set.mem_singleton_iff] at hs
      subst hs
      obtain ⟨v, hv⟩ := hne
      by_cases hstr : ∀ i j, scsDiag 4 i j → cstab < dist (v i) (v j)
      · rcases MIN_NOT_STAND_4M8_p32 h v hv hstr with h23 | h01 | ⟨h01, h12, h23, h30⟩
        · exact Or.inr ⟨scs4M6', by simp,
            MM_4M8_IMP_MM_4M6_23_p32 h v hv hstr h23⟩
        · exact Or.inr ⟨scsOppV39 scs4M6', by simp,
            MM_4M8_IMP_MM_4M6_01_p32 h v hv hstr h01⟩
        · -- protruding configuration: `quad_diag_362` bounds one of the two diagonals
          rcases quad_diag_362_p16 h (v 1) (v 2) (v 3) (v 0) h12 h23 h30
            (by rw [dist_comm]; exact h01) with h13le | h20le
          · exact Or.inr ⟨scs4M8_13, by simp,
              MM_4M8_IMP_MM_4M8_13_p32 h v hv hstr h01 h12 h23 h30 h13le⟩
          · exact Or.inr ⟨scs4M8_02, by simp,
              MM_4M8_IMP_MM_4M8_02_p32 h v hv hstr h01 h12 h23 h30
                (by rw [dist_comm]; exact h20le)⟩
      · push_neg at hstr
        obtain ⟨i, j, hdij, hle⟩ := hstr
        exact Or.inr ⟨scsStabDiagV39 scs4M8 i j, Or.inr ⟨i, j, hdij, rfl⟩,
          MM_4M8_IMP_STAB_4M8_p32 v i j hv hdij hle⟩
  -- DISCHARGED (miqmcsn-w1, 2026-11-14): HOL `SCS_4M8_ARROW_STEP_ONE` verbatim:
  -- `scs_arrow_v39` unfolding (five `is_scs` leaves: `SCS_4M6_IS_SCS`,
  -- `OPP_IS_SCS` of `scs_4M6'`, `SCS_4M8_02_IS_SCS`, `SCS_4M8_13_IS_SCS`,
  -- `STAB_4M8_SCS`), then the `MMs` dichotomy on `{scs_4M8}`
  -- (`MIN_NOT_STAND_4M8` strict leaf feeding `MM_4M8_IMP_MM_4M6_23` /
  -- `MM_4M8_IMP_MM_4M6_01` / `quad_diag_362` + `MM_4M8_IMP_MM_4M8_13` /
  -- `MM_4M8_IMP_MM_4M8_02`; the non-strict leaf feeding
  -- `MM_4M8_IMP_STAB_4M8`).

/-! ## Section 9: diag + half-slice kit (MIQMCSN.hl:3016-3074) -/

/-- HOL `SCS_DIAG_SCS_4M8_02_02` (MIQMCSN.hl:3016). -/
theorem SCS_DIAG_SCS_4M8_02_02_p32 : scsDiag scs4M8_02.k 0 2 := by
  unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M8_02_13` (MIQMCSN.hl:3020). -/
theorem SCS_DIAG_SCS_4M8_02_13_p32 : scsDiag scs4M8_02.k 1 3 := by
  unfold scsDiag; decide

/-- HOL `SCS_DIAG_SCS_4M8_13_13` (MIQMCSN.hl:3024). -/
theorem SCS_DIAG_SCS_4M8_13_13_p32 : scsDiag scs4M8_13.k 1 3 := by
  unfold scsDiag; decide

/-- Diagonal `a`-table value of `scs_4M8_02` (both diagonal classes). -/
private theorem la32a_diag_4M8_02 (i j : ℕ) (h : scsDiag 4 i j) :
    scs4M8_02.a i j = cstab := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M8_02, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

/-- Diagonal `a`-table value of `scs_4M8_13` (both diagonal classes). -/
private theorem la32a_diag_4M8_13 (i j : ℕ) (h : scsDiag 4 i j) :
    scs4M8_13.a i j = cstab := by
  rcases diag_pair_cases_p33 i j h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  all_goals simp [scs4M8_13, mkUnadornedV39, funlistV39, psort, assocdV39, r1, r2, h.1]

/-- HOL `STAB_4M8_02_SCS` (MIQMCSN.hl:3029). -/
theorem STAB_4M8_02_SCS_p32 (i j : ℕ) (h : scsDiag scs4M8_02.k i j) :
    isScsV39 (scsStabDiagV39 scs4M8_02 i j) ∧
    scsBasicV39 (scsStabDiagV39 scs4M8_02 i j) := by
  exact STAB_SCS_p33 scs4M8_02 SCS_4M8_02_IS_SCS_p32 SCS_4M8_02_BASIC_p32 K_SCS_4M8_02_p32
    (fun i' j' hd => by rw [la32a_diag_4M8_02 i' j' hd]) i j
    (show scsDiag 4 i j from h)
  -- DISCHARGED (k8slice-w1, 2026-11-14): `YRTAFYH_p17` instantiation via
  -- `STAB_SCS_p33`; diagonal `a = cstab` from the 4-class `diag_pair_cases`.

/-- HOL `STAB_4M8_13_SCS` (MIQMCSN.hl:3042). -/
theorem STAB_4M8_13_SCS_p32 (i j : ℕ) (h : scsDiag scs4M8_13.k i j) :
    isScsV39 (scsStabDiagV39 scs4M8_13 i j) ∧
    scsBasicV39 (scsStabDiagV39 scs4M8_13 i j) := by
  exact STAB_SCS_p33 scs4M8_13 SCS_4M8_13_IS_SCS_p32 SCS_4M8_13_BASIC_p32 K_SCS_4M8_13_p32
    (fun i' j' hd => by rw [la32a_diag_4M8_13 i' j' hd]) i j
    (show scsDiag 4 i j from h)
  -- DISCHARGED (k8slice-w1, 2026-11-14): as above, for `scs_4M8_13`.

/-- HOL `BASIC_HALF_SLICE` (MIQMCSN.hl:3054). -/
theorem BASIC_HALF_SLICE_p32 (s : ScsV39) (p q : ℕ) (d' : ℝ)
    (h : scsBasicV39 s) : scsBasicV39 (scsHalfSliceV39 s p q d' False) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro i j
  simp only [scsHalfSliceV39]
  split <;> simp [h.2]

/-- HOL `D_HALF_SLICE1` (MIQMCSN.hl:3059). -/
theorem D_HALF_SLICE1_p32 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop) :
    (scsHalfSliceV39 s p q d' mkj).d = d' := rfl

/-- HOL `J_SCS_3T7_OPP_PROP` (MIQMCSN.hl:3062). -/
theorem J_SCS_3T7_OPP_PROP_p32 (i i1 j : ℕ) :
    (scsPropEquV39 (scsOppV39 scs3T7) i).J i1 j = False := rfl

/-- HOL `J_SCS_3T7_OPP` (MIQMCSN.hl:3068). -/
theorem J_SCS_3T7_OPP_p32 (i1 j : ℕ) :
    (scsOppV39 scs3T7).J i1 j = False := rfl

/-! ## Section 10: the 3T7 chain and MIQMCSN (MIQMCSN.hl:3075-3469) -/

/-! ### k8slice-w1 substrate: 4M8 half-slice table records (`SLICE_02`/`SLICE_13`) -/

private theorem la32slice02M8_cA (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_02 0 2 0.2565 False).a i j
      = (scsPropEquV39 (scsOppV39 scs3T7) 2).a i j := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [Nat.add_mod 2 i 3, Nat.add_mod 2 j 3]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s]

private theorem la32slice02M8_cB (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_02 0 2 0.2565 False).b i j
      = (scsPropEquV39 (scsOppV39 scs3T7) 2).b i j := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [Nat.add_mod 2 i 3, Nat.add_mod 2 j 3]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02M8_cAhi (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_02 2 0 0.2565 False).a i j
      = (scsPropEquV39 (scsOppV39 scs3T7) 2).a i j := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [Nat.add_mod 2 i 3, Nat.add_mod 2 j 3]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02M8_cBhi (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_02 2 0 0.2565 False).b i j
      = (scsPropEquV39 (scsOppV39 scs3T7) 2).b i j := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [Nat.add_mod 2 i 3, Nat.add_mod 2 j 3]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice02M8_half_lo :
    scsHalfSliceV39 scs4M8_02 0 2 0.2565 False
      = scsPropEquV39 (scsOppV39 scs3T7) 2 := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice02M8_cA i j
  · funext i j; exact la32slice02M8_cA i j
  · funext i j; exact la32slice02M8_cB i j
  · funext i j; exact la32slice02M8_cB i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la32slice02M8_half_hi :
    scsHalfSliceV39 scs4M8_02 2 0 0.2565 False
      = scsPropEquV39 (scsOppV39 scs3T7) 2 := by
  simp only [scsHalfSliceV39, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39,
    peropp2, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice02M8_cAhi i j
  · funext i j; exact la32slice02M8_cAhi i j
  · funext i j; exact la32slice02M8_cBhi i j
  · funext i j; exact la32slice02M8_cBhi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-- HOL `SCS_4M8_02_SLICE_02` (MIQMCSN.hl:3075). -/
theorem SCS_4M8_02_SLICE_02_p32 :
    scsArrowV39 {scs4M8_02} {scsPropEquV39 (scsOppV39 scs3T7) 2} := by
  have mkjF : (scsPropEquV39 (scsOppV39 scs3T7) 2).J 0
      ((scsPropEquV39 (scsOppV39 scs3T7) 2).k - 1) = False := rfl
  have hsl : isScsSliceV39 scs4M8_02
      (scsPropEquV39 (scsOppV39 scs3T7) 2)
      (scsPropEquV39 (scsOppV39 scs3T7) 2) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la32slice02M8_half_lo.symm, la32slice02M8_half_hi.symm⟩
    · show (0.2565 : ℝ) < 0.9
      norm_num
    · show (0.2565 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2565 + 0.2565
      norm_num
    · show (3.62 : ℝ) < 4
      norm_num
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  have h := LKGRQUI_p27 scs4M8_02 (scsPropEquV39 (scsOppV39 scs3T7) 2)
    (scsPropEquV39 (scsOppV39 scs3T7) 2) 0 2 0.2565 0.2565 False
    SCS_4M8_02_IS_SCS_p32 SCS_DIAG_SCS_4M8_02_02_p32 hsl
  rw [show ({scsPropEquV39 (scsOppV39 scs3T7) 2} : Set ScsV39)
      = {scsPropEquV39 (scsOppV39 scs3T7) 2, scsPropEquV39 (scsOppV39 scs3T7) 2}
      from by ext x; simp]
  exact h
  -- DISCHARGED (k8slice-w1, 2026-11-14): `LKGRQUI_p27` at (p, q) = (0, 2)
  -- with both halves folded to `pe (opp scs_3T7) 2` (identical targets, so
  -- the HOL `{t} ↦ {t, t}` duplication collapses the pair arrow).

private theorem la32slice13M8_cA (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_13 1 3 0.2565 False).a i j
      = (scsPropEquV39 scs3T7 1).a i j := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3
      (1 + i) (1 + j) (by omega)]
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13M8_cB (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_13 1 3 0.2565 False).b i j
      = (scsPropEquV39 scs3T7 1).b i j := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3
      (1 + i) (1 + j) (by omega)]
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13M8_cAhi (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_13 3 1 0.2565 False).a i j
      = (scsPropEquV39 scs3T7 1).a i j := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3
      (1 + i) (1 + j) (by omega)]
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13M8_cBhi (i j : ℕ) :
    (scsHalfSliceV39 scs4M8_13 3 1 0.2565 False).b i j
      = (scsPropEquV39 scs3T7 1).b i j := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
  rw [← funlist_mod_p20 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3
      (1 + i) (1 + j) (by omega)]
  have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
  have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
  rw [e1, e2]
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
    simp only [h, h'] <;>
    simp [funlistV39, psort, assocdV39, la32set02, la32set02s] <;>
    norm_num [h0, cstab]

private theorem la32slice13M8_half_lo :
    scsHalfSliceV39 scs4M8_13 1 3 0.2565 False
      = scsPropEquV39 scs3T7 1 := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13M8_cA i j
  · funext i j; exact la32slice13M8_cA i j
  · funext i j; exact la32slice13M8_cB i j
  · funext i j; exact la32slice13M8_cB i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la32slice13M8_half_hi :
    scsHalfSliceV39 scs4M8_13 3 1 0.2565 False
      = scsPropEquV39 scs3T7 1 := by
  simp only [scsHalfSliceV39, scs4M8_13, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T7]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; exact la32slice13M8_cAhi i j
  · funext i j; exact la32slice13M8_cAhi i j
  · funext i j; exact la32slice13M8_cBhi i j
  · funext i j; exact la32slice13M8_cBhi i j
  · funext i j; by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-- HOL `SCS_4M8_13_SLICE_13` (MIQMCSN.hl:3207). -/
theorem SCS_4M8_13_SLICE_13_p32 :
    scsArrowV39 {scs4M8_13} {scsPropEquV39 scs3T7 1} := by
  have mkjF : (scsPropEquV39 scs3T7 1).J 0 ((scsPropEquV39 scs3T7 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 scs4M8_13 (scsPropEquV39 scs3T7 1)
      (scsPropEquV39 scs3T7 1) 1 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la32slice13M8_half_lo.symm, la32slice13M8_half_hi.symm⟩
    · show (0.2565 : ℝ) < 0.9
      norm_num
    · show (0.2565 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) ≤ 0.2565 + 0.2565
      norm_num
    · show (3.62 : ℝ) < 4
      norm_num
    · left
      rfl
    · rw [mkjF]
      exact fun hc => False.elim hc
  have h := LKGRQUI_p27 scs4M8_13 (scsPropEquV39 scs3T7 1) (scsPropEquV39 scs3T7 1)
    1 3 0.2565 0.2565 False
    SCS_4M8_13_IS_SCS_p32 SCS_DIAG_SCS_4M8_13_13_p32 hsl
  rw [show ({scsPropEquV39 scs3T7 1} : Set ScsV39)
      = {scsPropEquV39 scs3T7 1, scsPropEquV39 scs3T7 1}
      from by ext x; simp]
  exact h
  -- DISCHARGED (k8slice-w1, 2026-11-14): `LKGRQUI_p27` at (p, q) = (1, 3)
  -- with the `3.62` b-slot; both halves fold to `pe scs_3T7 1`.

/-- HOL `SCS_4M8_13_ARROW_3T7` (MIQMCSN.hl:3336). -/
theorem SCS_4M8_13_ARROW_3T7_p32 :
    scsArrowV39 {scs4M8_13} {scs3T7} := by
  have hm1 : isScsV39 (scsPropEquV39 scs3T7 1) :=
    PROP_EQU_IS_SCS_p33 (s := scs3T7) rfl SCS_3T7_IS_SCS_p32 1
  have hid : scsPropEquV39 (scsPropEquV39 scs3T7 1) 2 = scs3T7 :=
    (PRO_EQU_ID1_p33 (s := scs3T7) (k := 3) rfl SCS_3T7_IS_SCS_p32 1).symm
  have h2 : scsArrowV39 {scsPropEquV39 scs3T7 1} {scs3T7} := by
    have h3 := YXIONXL3_p33 (scsPropEquV39 scs3T7 1) 2 hm1
    rwa [hid] at h3
  exact FZIOTEF_TRANS _ _ _ SCS_4M8_13_SLICE_13_p32 h2
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): HOL chain `FZIOTEF_TRANS` via
  -- `{scs_prop_equ_v39 scs_3T7 1}` — `SCS_4M8_13_SLICE_13` into that set,
  -- then `YXIONXL3` at shift `2` collapsed back to `scs_3T7` by `PRO_EQU_ID1`
  -- (`3 - 1 MOD 3 = 2`, the HOL `ARITH_RULE` slot).

/-- HOL `K_SCS_OPP_3T7` (MIQMCSN.hl:3346). -/
theorem K_SCS_OPP_3T7_p32 : (scsOppV39 scs3T7).k = 3 := rfl

/-- HOL `SCS_3T7_OPP_IS_SCS` (MIQMCSN.hl:3350). -/
theorem SCS_3T7_OPP_IS_SCS_p32 : isScsV39 (scsOppV39 scs3T7) :=
  OPP_IS_SCS_p33 scs3T7 SCS_3T7_IS_SCS_p32
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): HOL applies the generic
  -- `OPP_IS_SCS` to `scs_3T7`; no mod-3 table sweep is needed (the `peropp`
  -- transport is the LA33 `OPP_IS_SCS_p33` kit).

/-- HOL `SCS_4M8_13_ARROW_3T7_OPP` (MIQMCSN.hl:3357). -/
theorem SCS_4M8_13_ARROW_3T7_OPP_p32 :
    scsArrowV39 {scs4M8_02} {scsOppV39 scs3T7} := by
  have hopp : isScsV39 (scsOppV39 scs3T7) := SCS_3T7_OPP_IS_SCS_p32
  have hm2 : isScsV39 (scsPropEquV39 (scsOppV39 scs3T7) 2) :=
    PROP_EQU_IS_SCS_p33 (s := scsOppV39 scs3T7) rfl hopp 2
  have hid : scsPropEquV39 (scsPropEquV39 (scsOppV39 scs3T7) 2) 1
      = scsOppV39 scs3T7 :=
    (PRO_EQU_ID1_p33 (s := scsOppV39 scs3T7) (k := 3) rfl hopp 2).symm
  have h2 : scsArrowV39 {scsPropEquV39 (scsOppV39 scs3T7) 2}
      {scsOppV39 scs3T7} := by
    have h3 := YXIONXL3_p33 (scsPropEquV39 (scsOppV39 scs3T7) 2) 1 hm2
    rwa [hid] at h3
  exact FZIOTEF_TRANS _ _ _ SCS_4M8_02_SLICE_02_p32 h2
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): HOL chain `FZIOTEF_TRANS` via
  -- `{scs_prop_equ_v39 (scs_opp_v39 scs_3T7) 2}` — `SCS_4M8_02_SLICE_02`
  -- into that set, then `YXIONXL3` at shift `1` collapsed back to
  -- `scs_opp_v39 scs_3T7` by `PRO_EQU_ID1` (`3 - 2 MOD 3 = 1`).
  -- The stale NEEDS `+ YXIONXL2` is not usable here: HOL/the LA33 twin carry
  -- the gate `~(k <= 3)` (`3 < s.k`) and `k = 3` for 3T7; the HOL block's
  -- `SCS_OPP_REFL`/`YXIONXL2` tail is a `{s} -> {s}` identity step that the
  -- `PRO_EQU_ID1` collapse above makes unnecessary.

/-- HOL `PROP_OPP_4M8_13` (MIQMCSN.hl:3377). DISCHANGED: componentwise
`ScsV39.mk.injEq`; the four table components are 16-cell residue sweeps —
the `propEqu 2` shift composed with the reflection `j ↦ 3 - (j % 4)` of
`peropp2` preserves the common all-`cstab` 4M8 `a`-table and swaps the
`b`-classes `(0,2) ↔ (1,3)` (`3.62 ↔ 6`). Minefield: normalise the target
lookup via `funlist_mod_p20` and the shifted indices via `Nat.add_mod`
BEFORE `interval_cases` (mirrors `PROP_OPP_DIAG_4M8_13_p32`). -/
theorem PROP_OPP_4M8_13_p32 :
    scs4M8_13 = scsPropEquV39 (scsOppV39 scs4M8_02) 2 := by
  simp only [scs4M8_13, scs4M8_02, mkUnadornedV39, scsPropEquV39, scsOppV39, peropp2]
  rw [ScsV39.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 3.62)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num
  · funext j j'
    have h1 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have h2 : j' % 4 < 4 := Nat.mod_lt j' (by omega)
    rw [← funlist_mod_p20
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 3.62)] 2 4
      j j' (by omega), Nat.add_mod 2 j 4, Nat.add_mod 2 j' 4]
    interval_cases j % 4 <;> interval_cases j' % 4 <;>
      simp [funlistV39, psort, assocdV39] <;> norm_num

/-- HOL `SCS_4M8_02_ARROW_4M8_13` (MIQMCSN.hl:3410). -/
theorem SCS_4M8_02_ARROW_4M8_13_p32 :
    scsArrowV39 {scs4M8_02} {scs4M8_13} := by
  have h1 : scsArrowV39 {scs4M8_02} {scsOppV39 scs4M8_02} :=
    YXIONXL2_p33 scs4M8_02 SCS_4M8_02_IS_SCS_p32
      (by rw [K_SCS_4M8_02_p32]; norm_num)
  have h2 : scsArrowV39 {scsOppV39 scs4M8_02} {scs4M8_13} := by
    have h3 := YXIONXL3_p33 (scsOppV39 scs4M8_02) 2
      (OPP_IS_SCS_p33 scs4M8_02 SCS_4M8_02_IS_SCS_p32)
    rwa [← PROP_OPP_4M8_13_p32] at h3
  exact FZIOTEF_TRANS _ _ _ h1 h2
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): HOL chain `FZIOTEF_TRANS` via
  -- `{scs_opp_v39 (scs_4M8_02)}` — `YXIONXL2` (`k = 4 > 3`) then
  -- `YXIONXL3` at shift `2` against `OPP_IS_SCS`, with the target rewritten by
  -- `PROP_OPP_4M8_13` (`scs_4M8_13 = pe (opp (scs_4M8_02)) 2`).

/-- HOL `SCS_4M8_02_ARROW_3T7` (MIQMCSN.hl:3428). -/
theorem SCS_4M8_02_ARROW_3T7_p32 :
    scsArrowV39 {scs4M8_02} {scs3T7} :=
  FZIOTEF_TRANS _ _ _ SCS_4M8_02_ARROW_4M8_13_p32 SCS_4M8_13_ARROW_3T7_p32
  -- DISCHARGED (k8-arrow-w1, 2026-11-14): HOL `FZIOTEF_TRANS` via
  -- `{scs_4M8_13}` (the two links above).

/-- HOL `MIQMCSN` (MIQMCSN.hl:3436). -/
theorem MIQMCSN_p32 :
    main_nonlinear_terminal_v11 →
    scsArrowV39 {scs4M8} {scs4M6', scs3T7, scs3T4} := by
  intro h
  -- the intermediate set of `SCS_4M8_ARROW_STEP_ONE`
  have h1 := SCS_4M8_ARROW_STEP_ONE_p32 h
  have hisT : ∀ t ∈ ({scs4M6', scs3T7, scs3T4} : Set ScsV39), isScsV39 t := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with ht | ht
    · rw [ht]; exact SCS_4M6_IS_SCS_p29
    · rcases Set.mem_insert_iff.mp ht with ht | ht
      · rw [ht]; exact SCS_3T7_IS_SCS_p32
      · rw [Set.mem_singleton_iff] at ht
        rw [ht]; exact is_scs_3T4_p33
  -- `{4M6'} -> {4M6'}` (reflexivity) and `{opp 4M6'} -> {4M6'}` (opp chain)
  have hself : scsArrowV39 ({scs4M6'} : Set ScsV39) {scs4M6'} :=
    FZIOTEF_REFL _ (fun t ht => by
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact SCS_4M6_IS_SCS_p29)
  have hopp : scsArrowV39 {scsOppV39 scs4M6'} {scs4M6'} := by
    have hB : isScsV39 (scsOppV39 scs4M6') := SCS_4M6_OPP_IS_SCS_p32
    have h2 := YXIONXL2_p33 (scsOppV39 scs4M6') hB (by
      rw [K_SCS_OPP_4M6_p32]; norm_num)
    rwa [SCS_OPP_REFL_fb scs4M6' SCS_4M6_IS_SCS_p29] at h2
  -- the five pieces into the final target set
  have hselfT : scsArrowV39 ({scs4M6'} : Set ScsV39) {scs4M6', scs3T7, scs3T4} :=
    SING_PAD_p33 scs4M6' ({scs4M6', scs3T7, scs3T4} : Set ScsV39) (by simp) hisT
  have hoppT : scsArrowV39 {scsOppV39 scs4M6'} {scs4M6', scs3T7, scs3T4} :=
    FZIOTEF_TRANS _ _ _ hopp hselfT
  have hp02 : scsArrowV39 ({scs4M8_02} : Set ScsV39) {scs4M6', scs3T7, scs3T4} :=
    FZIOTEF_TRANS _ _ _ SCS_4M8_02_ARROW_3T7_p32
      (SING_PAD_p33 scs3T7 ({scs4M6', scs3T7, scs3T4} : Set ScsV39) (by simp) hisT)
  have hp13 : scsArrowV39 ({scs4M8_13} : Set ScsV39) {scs4M6', scs3T7, scs3T4} :=
    FZIOTEF_TRANS _ _ _ SCS_4M8_13_ARROW_3T7_p32
      (SING_PAD_p33 scs3T7 ({scs4M6', scs3T7, scs3T4} : Set ScsV39) (by simp) hisT)
  have hstab : scsArrowV39
      {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}
      {scs4M6', scs3T7, scs3T4} :=
    FZIOTEF_TRANS _ _ _ SET_STAB_4M8_ARROW_3T4_p32
      (SING_PAD_p33 scs3T4 ({scs4M6', scs3T7, scs3T4} : Set ScsV39) (by simp) hisT)
  -- union the five pieces into one arrow out of the singleton union of the source
  have c1 := FZIOTEF_BOTH_p33 ({scs4M6'} : Set ScsV39) {scsOppV39 scs4M6'}
    {scs4M6', scs3T7, scs3T4} hselfT hoppT hisT
  have c2 := FZIOTEF_BOTH_p33 ({scs4M6'} ∪ {scsOppV39 scs4M6'}) {scs4M8_02}
    {scs4M6', scs3T7, scs3T4} c1 hp02 hisT
  have c3 := FZIOTEF_BOTH_p33 (({scs4M6'} ∪ {scsOppV39 scs4M6'}) ∪ {scs4M8_02}) {scs4M8_13}
    {scs4M6', scs3T7, scs3T4} c2 hp13 hisT
  have c4 := FZIOTEF_BOTH_p33 ((({scs4M6'} ∪ {scsOppV39 scs4M6'}) ∪ {scs4M8_02}) ∪ {scs4M8_13})
    {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}
    {scs4M6', scs3T7, scs3T4} c3 hstab hisT
  -- reassociate the source back to the `STEP_ONE` intermediate set
  have hsrc : (((({scs4M6'} ∪ {scsOppV39 scs4M6'}) ∪ {scs4M8_02}) ∪ {scs4M8_13}) ∪
      {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j})
      = ({scs4M6', scsOppV39 scs4M6', scs4M8_02, scs4M8_13} ∪
        {s | ∃ i j, scsDiag 4 i j ∧ s = scsStabDiagV39 scs4M8 i j}) := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc,
      or_left_comm, or_comm]
  rw [hsrc] at c4
  exact FZIOTEF_TRANS _ _ _ h1 c4
  -- DISCHARGED (miqmcsn-w1, 2026-11-14): HOL `MIQMCSN` verbatim:
  -- `FZIOTEF_TRANS` through the `SCS_4M8_ARROW_STEP_ONE` intermediate set,
  -- whose pieces go to `{scs_4M6'}` (`FZIOTEF_REFL` on `scs_4M6'` and the
  -- `YXIONXL2`/`SCS_OPP_REFL` chain on `scs_opp_v39 scs_4M6'`), to
  -- `{scs_3T7}` (`SCS_4M8_02`/`SCS_4M8_13_ARROW_3T7`) and to `{scs_3T4}`
  -- (`SET_STAB_4M8_ARROW_3T4`), merged by `FZIOTEF_BOTH`/`FZIOTEF_UNION`
  -- and padded to the target set `{scs_4M6', scs_3T7, scs_3T4}`.
