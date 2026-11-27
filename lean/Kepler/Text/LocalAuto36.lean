/-
LocalAuto36 — port of `scripts/local/XWITCCN.hl` (8020 ln, 2 defs + 77
theorems incl. the `INEQUALITY_A_B_TAC_*` tactic-helper family): the
CONCRETE `XWITCCN` case machine, i.e. the per-initial-system (`s_init_list_v39`)
realisations of `BBs_v39 s vv → taustar_v39 s vv < 0 → BBprime_v39 s ≠ ∅`
for the eight `k ≤ 6` systems

  3I1 = `mk_unadorned_v39 3 (d_tame 3) (cs_adj 3 2 (2*h0)) (cs_adj 3 (2*h0) 6)`
  4I1 / 5I1 / 6I1 (same shape at k = 4/5/6),
  4_3     = `mk_unadorned_v39 4 #0.467 (cs_adj 4 2 3) (cs_adj 4 (2*h0) 6)`,
  5_sqrt8 = `mk_unadorned_v39 5 #0.616 (cs_adj 5 2 sqrt8) (cs_adj 5 (2*h0) 6)`,
  4_sqrt8 = `mk_unadorned_v39 4 #0.477 (a_pro 4 (2*h0) 2 sqrt8) (a_pro 4 sqrt8 (2*h0) 6)`,
  5_pro_cs= `mk_unadorned_v39 5 #0.616 (a_pro 5 (2*h0) 2 (2*h0)) (a_pro 5 sqrt8 (2*h0) 6)`.

Sections follow source order: kit, k = 3, k = 4, k = 5, k = 6, 5_sqrt8,
5_pro_cs, 4_3, 4_sqrt8, then `XWITCCN_TYPE` / `XWITCCN`.

TACTIC-HELPER REDESIGN. HOL `let T = fun (so:term) ... -> TAC;;` bindings
(the `INEQUALITY_A_B_TAC_*` / `PROVE_*_TAC` / `PROOF_*_TAC` /
`VV_IN_BALL_ANNULUS_TAC_*` / `IN_BALL_*TAC*` families, 92 bindings / 54
distinct names after HOL shadowing) are ALL-CAPS "theorems" that carry a
tactic. They are ported as faithful HELPER LEMMAS: hypotheses = the tactic
preconditions (the `ASM`/`MRESAL` context, e.g. `BBsV39 s vv` or
`Periodic vv k`), conclusion = the tactic postcondition (the goal shape the
tactic discharges: the a/b bound conjuncts of `BBsV39`, the `V_SY`/`E_SY`/
`F_SY` image equalities of the `V_E_FF` conjunct, `ballAnnulus` membership,
witness memberships). Tactic replay is deliberately NOT attempted; where a
helper's goal shape is reconstructed from the family pattern rather than the
verbatim body, the docstring says so.

Encoding (house conventions, cf. LocalAuto24/33):
- HOL `real^3` ↔ `V3`; `vec 0` ↔ `0`; `dist` ↔ `dist`; `#0.616` etc. ↔
  exact decimal literals; `sqrt8` ↔ `Real.sqrt 8`; `h0`/`cstab`/`ballAnnulus`
  from `Kepler.Text` (PackingAuto2/LocalAuto1).
- HOL `real^(M,3)finite_product` with `dimindex(:M) = k` ↔ `FinVec k 3`
  (`Fin (k*3) → ℝ`); `matvec (vector[vv 1;..;vv k;vv 0])` ↔
  `flattenRow_p23 vv k`; `row i (vecmats l)` (1-based) ↔ `rowSy_p23 l (i-1)`;
  the row-decoding hypothesis `!i. vv i = if i MOD k = 0 then row k v ...`
  is carried as `Periodic vv k` plus conditions on `cycRow_p23 vv k`
  (LocalAuto24 rendering of the same UXCKFPE-shaped machine).
- `V_SY`/`E_SY`/`F_SY`/`CONDITION1_SY`/`CONDITION2_SY`/`B_SY1` ↔ the `_p4`
  twins (LocalAuto4); the body set `{matvec v | rows IN ball_annulus /\
  CONDITION1_SY a b v /\ CONDITION2_SY v}` ↔ `B_SY1_p4 aT bT` with the
  1-based scs tables `aT i j = change_type_v3 s.a (i+1, j+1)`.
- `stable_sy`/`tau_star`/`stable_system`/`tri_stable` ↔ `StableSyP23` /
  `tauStar_p23` / `stableSystem_p23` / `triStable_p23` (LocalAuto23 kit;
  the unused HOL reals dummy `d` is `0`); `change_type_v2 (scs_J_v39 s) k`
  is proved equal to `scsJSet_p23 s` in Section 0.
- `card`/`IMAGE vv (:num)` ↔ `Nat.card`/`Set.range vv`; `collinear` ↔
  `Collinear ℝ`.
- `sorry` bodies carry `-- DISCHARGES:` naming the missing HOL inputs.
  Same-wave files LocalAuto34/35 are NOT imported (any overlap is resolved
  at the merge by deleting twins).
- FILL LEDGER (proof-fill wave 2): 48 -> 34 sorries. Filled: the 8
  `SCS_*_IS_TRI_STABLE` (generic cs_adj/a_pro successor-table builders +
  `torsor_succ_mod_p36`; cstab = 3.01 makes every bound numeric),
  `IN_NOT_EMPTY_B1_SY_3`, `NOT_COLLINEAR_BBs_CASE_3`,
  `IN_B_SY1_COLLINEAR_CASE_3`, `TAUSTAR_EQ_TAU_STAR_3` (dTame 3 = 0 +
  `tau3_cycle_p36`).
- FIDELITY-FIX 2026-09-17 (HANDOFF doubts ① + ②, ruled against
  XWITCCN.hl): ① the k >= 4 `TAUSTAR_EQ_TAU_STAR_*` record hypothesis is
  now `s1 = scsToStableSyD_p36 s` — the HOL record carries `scs_d_v39 s`
  (XWITCCN.hl:2772 et seq.), NOT `0`; all 7 fixed and PROVED via
  `taustar_eq_tauStar_gen_p36` (J = ∅ kills `dFun`, `dsv_J_empty` +
  `vecmatsV3_flattenRow_p36` identify the tau_fun arguments).  ② the k = 3
  body set is the CONDITION2-free `B_SY1_nc2_p36` (XWITCCN.hl:1344-1346
  has no `CONDITION2_SY v`);   `IN_NOT_EMPTY_CASE_3`, `NOT_EMPTY_CASE_3`,
  `IN_B_SY1_COLLINEAR_CASE_3`, `HDPLYGY_CASE_3` restated accordingly, the
  first three PROVED. Sorries: 34 -> 26 theorems (+1 placeholder inside
  `scsToStableSyD_p36`, mirroring `scsToStableSy_p23`): `CARD_SLICE_EQ`,
  `HDPLYGY_CASE_3`,
  `XWITCCN_CASE_*` (8, blocked by the k >= 4 IN_NOT_EMPTY_CASE/B1_SY
  twins), the k >= 4 `IN_NOT_EMPTY_CASE/B1_SY` twins (14, blocked by the
  registry-ConvexLocalFan vs `convexLocalFan_p4` def-bridge — azimCycle_p4
  vs sigmaFan; see NEEDS notes), `XWITCCN_TYPE`/`XWITCCN`.
- FILL WAVE 3 (2026-09-20, AzimBridge-fuelled): the 14 k >= 4
  `IN_NOT_EMPTY_CASE/B1_SY` twins are PROVED.  The former family blocker —
  the registry `ConvexLocalFan` (LA1: sigmaFan vocabulary) vs
  `convexLocalFan_p4` (LA4: azimCycle_p4 vocabulary) def-bridge — is now
  Section 0.6 (`convexLocalFan_p4_of_ConvexLocalFan_p36` + converse):
  `hyp_p4`'s `Hypermap (V3 × V3)` instance, pinned in LocalAuto4 (which
  does not import LocalAuto3), is Mathlib's `instDecidableEqProd`, i.e.
  under `FAN 0 V E` it IS the `hypermapOfFan` hypermap, so `face_p4`/
  `dih2k_p4`/`localFan_p4` are pointwise-convertible to the LA1 registry
  data with no `dartDecEq3` clash, and the azim/wedge renderings merge
  through the AzimBridge §4 FAN-conditional bridges (`azimCycle_p4`/`EE_p4`
  = `_p3` twins are rfl).  Section 0.7 adds the table-independent generic
  cores `inNotEmpty_core_p36`/`inB1_core_p36` (CONDITION1 needs no cs_adj
  ladder: the `_p4` body tables are `change_type_v3 s.a (i+1, j+1)` and the
  `BBsV39` a/b conjunct is exactly that bound at the periodic rows).
  Sorries: 26 -> 12 theorems (+1 placeholder in `scsToStableSyD_p36`):
  `CARD_SLICE_EQ`, `HDPLYGY_CASE_3`, `XWITCCN_CASE_*` (8), `XWITCCN_TYPE`,
  `XWITCCN` — all now blocked by the single HDPLYGY kit
  (`CONTINUOUS_ON_TAU_STAR` + `MINIMUM_IN_B_SY`, HDPLYGY.hl:1831), an
  independent analysis giant with no AzimBridge input.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto8
import Kepler.Text.LocalAuto23
import Kepler.Text.AzimBridge
import Kepler.Text.XwitccnKernel
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Section 0: shared kit -/

/-- HOL `change_type_v3` (XWITCCN.hl:322): uncurry a curried table to the
pair-indexed `CONDITION1_SY` shape. -/
def change_type_v3 (a : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ := a p.1 p.2

/-- HOL `change_type_v2` (XWITCCN.hl:326): the `J`-table as the set of
`k`-residue edges `{i MOD k, j MOD k}` with `a i j`. -/
def change_type_v2 (a : ℕ → ℕ → Prop) (k : ℕ) : Set (Set ℕ) :=
  {e | ∃ i j, a i j ∧ e = {(i : ℕ) % k, j % k}}

/-- HOL `a_pro` (the `let a_pro = ...` of the `upperbd = &6` blocks; also a
local of `sInitListV39`). -/
noncomputable def aPro (k : ℕ) (p a1 a2 : ℝ) (i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else if ({i % k, j % k} : Set ℕ) = {0, 1} then p
  else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2

/-- HOL `PERIODIC_PROPERTY` (XWITCCN.hl:330) — twin of the PROVED
PackingAuto3 lemma over the LocalAuto1 `Periodic`. -/
theorem PERIODIC_PROPERTY_p36 {vv : ℕ → V3} {k : ℕ} (_hk : k ≠ 0)
    (hper : Periodic vv k) (i : ℕ) : vv (i % k) = vv i :=
  periodic_mod_eq_p23 hper i

/-- `change_type_v2 s.J s.k` is the `scsJSet_p23 s` of the LocalAuto23 kit
(the residue bounds supply the `i < k ∧ j < k` side conditions). -/
theorem change_type_v2_eq {s : ScsV39} (hk : 0 < s.k) (hJp : Periodic2 s.J s.k) :
    change_type_v2 s.J s.k = scsJSet_p23 s := by
  unfold change_type_v2 scsJSet_p23
  ext e
  constructor
  · rintro ⟨i, j, hJ, rfl⟩
    refine ⟨i % s.k, j % s.k, Nat.mod_lt _ hk, Nat.mod_lt _ hk, ?_, rfl⟩
    have e1 : ∀ i j : ℕ, s.J (i % s.k) j = s.J i j := by
      intro i j
      have hp : Periodic (fun x => s.J x j) s.k := fun t => (hJp t j).1
      simpa using periodic_mod_eq_p23 hp i
    have e2 : ∀ i j : ℕ, s.J i (j % s.k) = s.J i j := by
      intro i j
      have hp : Periodic (fun x => s.J i x) s.k := fun t => (hJp i t).2
      simpa using periodic_mod_eq_p23 hp j
    have key : s.J (i % s.k) (j % s.k) = s.J i j :=
      (e1 i (j % s.k)).trans (e2 i j)
    rw [key]
    exact hJ
  · rintro ⟨i, j, hi, hj, hJ, rfl⟩
    exact ⟨i, j, hJ, by rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]⟩

/-- `csAdj` reads only residues. -/
theorem csAdj_mod_p36 (k : ℕ) (a1 a2 : ℝ) (i j : ℕ) :
    csAdj k a1 a2 i j = csAdj k a1 a2 (i % k) (j % k) := by
  simp only [csAdj, Nat.mod_mod, Nat.add_mod]

/-- `aPro` reads only residues. -/
theorem aPro_mod_p36 (k : ℕ) (p a1 a2 : ℝ) (i j : ℕ) :
    aPro k p a1 a2 i j = aPro k p a1 a2 (i % k) (j % k) := by
  simp only [aPro, Nat.mod_mod, Nat.add_mod]

/-- HOL `VECTOR_3_3` (XWITCCN.hl:1291): the rows of the k = 3 cyclic
`vector[vv 1; vv 2; vv 0]`. -/
theorem VECTOR_3_3 (vv : ℕ → V3) :
    cycRow_p23 vv 3 0 = vv 1 ∧ cycRow_p23 vv 3 1 = vv 2 ∧ cycRow_p23 vv 3 2 = vv 0 :=
  ⟨rfl, rfl, rfl⟩

/-- HOL `VECTOR_3_4` (XWITCCN.hl:2429). -/
theorem VECTOR_3_4 (vv : ℕ → V3) :
    cycRow_p23 vv 4 0 = vv 1 ∧ cycRow_p23 vv 4 1 = vv 2 ∧ cycRow_p23 vv 4 2 = vv 3 ∧
      cycRow_p23 vv 4 3 = vv 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- HOL `VECTOR_3_5` (XWITCCN.hl:3232). -/
theorem VECTOR_3_5 (vv : ℕ → V3) :
    cycRow_p23 vv 5 0 = vv 1 ∧ cycRow_p23 vv 5 1 = vv 2 ∧ cycRow_p23 vv 5 2 = vv 3 ∧
      cycRow_p23 vv 5 3 = vv 4 ∧ cycRow_p23 vv 5 4 = vv 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `VECTOR_3_6` (XWITCCN.hl:4072). -/
theorem VECTOR_3_6 (vv : ℕ → V3) :
    cycRow_p23 vv 6 0 = vv 1 ∧ cycRow_p23 vv 6 1 = vv 2 ∧ cycRow_p23 vv 6 2 = vv 3 ∧
      cycRow_p23 vv 6 3 = vv 4 ∧ cycRow_p23 vv 6 4 = vv 5 ∧ cycRow_p23 vv 6 5 = vv 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HOL `stable_sy_explicit` (XWITCCN.hl:1271): the projections of the
`stable_sy (k,d,s,a,b,J,f)` record. The unused HOL reals dummy `d` is the
`0` of the LocalAuto23 kit. -/
theorem stable_sy_explicit {k : ℕ} {I : Set ℕ} {a b : ℕ → ℕ → ℝ}
    {J : Set (Set ℕ)} {f : ℕ → ℕ} (hs : stableSystem_p23 k 0 I a b J f) :
    (StableSyP23.k ⟨k, 0, I, a, b, J, f, hs⟩ : ℕ) = k ∧
    (StableSyP23.d ⟨k, 0, I, a, b, J, f, hs⟩ : ℝ) = 0 ∧
    (StableSyP23.I ⟨k, 0, I, a, b, J, f, hs⟩ : Set ℕ) = I ∧
    (StableSyP23.a ⟨k, 0, I, a, b, J, f, hs⟩) = a ∧
    (StableSyP23.b ⟨k, 0, I, a, b, J, f, hs⟩) = b ∧
    (StableSyP23.J ⟨k, 0, I, a, b, J, f, hs⟩ : Set (Set ℕ)) = J ∧
    (StableSyP23.f ⟨k, 0, I, a, b, J, f, hs⟩) = f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Mod bookkeeping: `(n % k + 1) % k = (n + 1) % k`. -/
theorem mod_add_one_mod_p36 (k n : ℕ) : (n % k + 1) % k = (n + 1) % k :=
  Nat.mod_add_mod n k 1

/-- The cyclic predecessor `r + k - 1` shifts back to `r` after one `+1 MOD k`. -/
theorem modShift_p36 (k r : ℕ) (hrk : r < k) :
    ((r + k - 1) % k + 1) % k = r % k := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    rw [show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      show k - 1 + 1 = k by omega, Nat.mod_self, Nat.zero_mod]
  · rw [show r + k - 1 = r - 1 + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r - 1 < k), show r - 1 + 1 = r by omega]

/-- The `V_SY = range vv` conjunct of `V_E_FF_CASE_k` (proved core; the
cyclic shift `i ↦ i+1` is a bijection `Fin k → Fin k` up to `Periodic`). -/
theorem vSy_eq_range_p36 {k : ℕ} (hk : 0 < k) {vv : ℕ → V3} (hper : Periodic vv k) :
    V_SY_p4 (cycRow_p23 vv k) = Set.range vv := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨i, rfl⟩
    exact ⟨(i : ℕ) + 1, (periodic_mod_eq_p23 hper ((i : ℕ) + 1)).symm⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨⟨(n % k + k - 1) % k, Nat.mod_lt _ hk⟩, ?_⟩
    show vv (((n % k + k - 1) % k + 1) % k) = vv n
    rw [modShift_p36 _ _ (Nat.mod_lt n hk), Nat.mod_mod]
    exact periodic_mod_eq_p23 hper n

/-- The cyclic index that decodes `vv n` as row `i` (and `vv (n+1)` as its
`finNext` row). -/
theorem cycRow_shift_p36 {k : ℕ} (hk : 0 < k) {vv : ℕ → V3} (hper : Periodic vv k)
    (n : ℕ) : ∃ i : Fin k, cycRow_p23 vv k i = vv n ∧
      cycRow_p23 vv k (finNext i) = vv (n + 1) := by
  have e1 : ((n % k + k - 1) % k + 1) % k = n % k := by
    rw [modShift_p36 _ _ (Nat.mod_lt n hk), Nat.mod_mod]
  have e2 : (((n % k + k - 1) % k + 1) % k + 1) % k = (n + 1) % k := by
    rw [e1]
    exact mod_add_one_mod_p36 k n
  refine ⟨⟨(n % k + k - 1) % k, Nat.mod_lt _ hk⟩, ?_, ?_⟩
  · have h1 : cycRow_p23 vv k (⟨(n % k + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k)
        = vv (((n % k + k - 1) % k + 1) % k) := rfl
    rw [h1, e1]
    exact periodic_mod_eq_p23 hper n
  · have h2 : cycRow_p23 vv k
        (finNext (⟨(n % k + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k))
        = vv ((((n % k + k - 1) % k + 1) % k + 1) % k) := rfl
    rw [h2, e2]
    exact periodic_mod_eq_p23 hper (n + 1)

/-- The `E_SY = range (fun i => {vv i, vv (i+1)})` conjunct (proved core). -/
theorem eSy_eq_range_p36 {k : ℕ} (hk : 0 < k) {vv : ℕ → V3} (hper : Periodic vv k) :
    E_SY_p4 (cycRow_p23 vv k) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨i, -, rfl⟩
    refine ⟨(i : ℕ) + 1, ?_⟩
    simp only [cycRow_p23, finNext]
    rw [periodic_mod_eq_p23 hper ((i : ℕ) + 1), mod_add_one_mod_p36,
      periodic_mod_eq_p23 hper ((i : ℕ) + 1 + 1)]
  · rintro _ ⟨n, rfl⟩
    obtain ⟨i, hi1, hi2⟩ := cycRow_shift_p36 hk hper n
    exact ⟨i, Set.mem_univ i, by simp only; rw [hi1, hi2]⟩

/-- The `F_SY = range (fun i => (vv i, vv (i+1)))` conjunct (proved core). -/
theorem fSy_eq_range_p36 {k : ℕ} (hk : 0 < k) {vv : ℕ → V3} (hper : Periodic vv k) :
    F_SY_p4 (cycRow_p23 vv k) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨i, -, rfl⟩
    refine ⟨(i : ℕ) + 1, ?_⟩
    simp only [cycRow_p23, finNext]
    rw [periodic_mod_eq_p23 hper ((i : ℕ) + 1), mod_add_one_mod_p36,
      periodic_mod_eq_p23 hper ((i : ℕ) + 1 + 1)]
  · rintro _ ⟨n, rfl⟩
    obtain ⟨i, hi1, hi2⟩ := cycRow_shift_p36 hk hper n
    exact ⟨i, Set.mem_univ i, by simp only; rw [hi1, hi2]⟩


/-! ## Section 0.5: shared helpers (succ-torsor kit, table symm, concrete
stable-system builders for the eight `s_init_list_v39` tables) -/

theorem succ_mod_ne_p36 {k : ℕ} (hk : 1 < k) (n : ℕ) : n % k ≠ (n + 1) % k := by
  have e1 : (n + 1) % k = (n % k + 1) % k := by simp [Nat.add_mod]
  have h1 : n % k < k := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge (n % k + 1) k with h | h
  · rw [e1, Nat.mod_eq_of_lt (by omega : n % k + 1 < k)]
    omega
  · have hk1 : n % k + 1 = k := by omega
    rw [e1, hk1, Nat.mod_self]
    omega

theorem succModIter_p36 (k : ℕ) (hk : 0 < k) {j : ℕ} (hj : j < k) (n : ℕ) :
    (fun i => (1 + i) % k)^[n] j = (j + n) % k := by
  induction n with
  | zero =>
      show j = j % k
      exact (Nat.mod_eq_of_lt hj).symm
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Nat.add_comm]
      exact Nat.ModEq.add_right (c := 1) (Nat.mod_modEq (j + m) k)

theorem succModIter_pos_p36 (k : ℕ) (hk : 0 < k) (j n : ℕ) (hn : 0 < n) :
    (fun i => (1 + i) % k)^[n] j = (j + n) % k := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst m
        show (1 + j) % k = (j + 1) % k
        rw [Nat.add_comm]
      · rw [Function.iterate_succ_apply', ih hm, Nat.add_comm 1 ((j + m) % k)]
        exact Nat.ModEq.add_right (c := 1) (Nat.mod_modEq (j + m) k)

theorem torsor_succ_mod_p36 {k : ℕ} (hk : 0 < k) :
    torsor_p23 (Set.Iic (k - 1)) k (fun i => (1 + i) % k) := by
  have hxl : ∀ x ∈ Set.Iic (k - 1), x < k := fun x hx => by
    rw [Set.mem_Iic] at hx
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxl : x < k := hxl x hx
    show (1 + x) % k ≤ k - 1
    rcases Nat.lt_or_ge (1 + x) k with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · intro x1 hx1 x2 hx2 heq
    have h1 : x1 < k := hxl x1 hx1
    have h2 : x2 < k := hxl x2 hx2
    have hme : Nat.ModEq k (1 + x1) (1 + x2) := heq
    have hme' : Nat.ModEq k (x1 + 1) (x2 + 1) := by
      rw [Nat.add_comm x1 1, Nat.add_comm x2 1]; exact hme
    have hc : x1 % k = x2 % k := Nat.ModEq.add_right_cancel' 1 hme'
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hc
    exact hc
  · intro i x hi hik hxi
    have hxl : x < k := hxl x hxi
    rw [succModIter_p36 k hk hxl i]
    intro heq
    have h1 : (x + i) % k = x % k := by rw [heq, Nat.mod_eq_of_lt hxl]
    have hdvd : k ∣ (x + i) - x := (Nat.modEq_iff_dvd' (by omega)).mp h1.symm
    rw [Nat.add_sub_cancel_left] at hdvd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd (by omega)) (by omega)
  · intro x hx
    have hxlt : x < k := hxl x hx
    show (fun i => (1 + i) % k)^[k] x = x
    rw [succModIter_p36 k hk hxlt k, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
  · rw [Nat.card_coe_set_eq, Set.ncard_Iic_nat]
    omega

theorem csAdj_symm_p36 {k : ℕ} {a1 a2 : ℝ} {i j : ℕ} :
    csAdj k a1 a2 i j = csAdj k a1 a2 j i := by
  simp only [csAdj]
  by_cases h1 : i % k = j % k
  · simp [h1]
  · rw [if_neg h1, if_neg (Ne.symm h1)]
    by_cases h2 : (j % k = (i + 1) % k ∨ (j + 1) % k = i % k)
    · have h2' : (i % k = (j + 1) % k ∨ (i + 1) % k = j % k) := by
        rcases h2 with h | h
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (i % k = (j + 1) % k ∨ (i + 1) % k = j % k) := by
        rintro (h | h)
        · exact h2 (Or.inr h.symm)
        · exact h2 (Or.inl h.symm)
      rw [if_neg h2, if_neg h2']

theorem aPro_symm_p36 {k : ℕ} {p a1 a2 : ℝ} {i j : ℕ} :
    aPro k p a1 a2 i j = aPro k p a1 a2 j i := by
  simp only [aPro]
  by_cases h1 : i % k = j % k
  · simp [h1]
  · rw [if_neg h1, if_neg (Ne.symm h1)]
    by_cases h2 : ({i % k, j % k} : Set ℕ) = {0, 1}
    · have h2' : ({j % k, i % k} : Set ℕ) = {0, 1} := by
        rw [← h2]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ ({j % k, i % k} : Set ℕ) = {0, 1} := by
        intro he
        rw [← he] at h2
        exact h2 (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
      rw [if_neg h2, if_neg h2']
      by_cases h3 : (j % k = (i + 1) % k ∨ (j + 1) % k = i % k)
      · have h3' : (i % k = (j + 1) % k ∨ (i + 1) % k = j % k) := by
          rcases h3 with h | h
          · exact Or.inr h.symm
          · exact Or.inl h.symm
        rw [if_pos h3, if_pos h3']
      · have h3' : ¬ (i % k = (j + 1) % k ∨ (i + 1) % k = j % k) := by
          rintro (h | h)
          · exact h3 (Or.inr h.symm)
          · exact h3 (Or.inl h.symm)
        rw [if_neg h3, if_neg h3']

theorem change_type_v2_mkUnadorned_p36 {k : ℕ} (d : ℝ) (a b : ℕ → ℕ → ℝ) :
    change_type_v2 (mkUnadornedV39 k d a b).J k = ∅ := by
  show change_type_v2 (fun _ _ => False) k = ∅
  ext e
  simp [change_type_v2]

/-- `scsJSet_p23` of an unadorned system is empty (`mk_unadorned_v39` has
`J = fun _ _ => False`). -/
theorem scsJSet_mkUnadorned_p36 {k : ℕ} (d : ℝ) (a b : ℕ → ℕ → ℝ) :
    scsJSet_p23 (mkUnadornedV39 k d a b) = ∅ := by
  ext e
  simp only [scsJSet_p23, Set.mem_setOf_eq, Set.mem_empty_iff_false]
  constructor
  · rintro ⟨i, j, -, -, hJ, -⟩
    exact hJ
  · intro h
    exact absurd h (by simp)

/-- HOL `stable_sy ((scs_k_v39 s),(scs_d_v39 s),(0..scs_k_v39 s - 1),
(change_type_v3 (scs_a_v39 s)),(change_type_v3 (scs_b_v39 s)),
(change_type_v2 (scs_J_v39 s) (scs_k_v39 s)),(\i. (1 + i) MOD scs_k_v39 s))`
— the record carried by the `TAUSTAR_EQ_TAU_STAR_*` hypotheses
(XWITCCN.hl:2771-2774 et seq.).

FIDELITY-FIX 2026-09-17: the HOL record's `d` slot is `scs_d_v39 s`
(XWITCCN.hl:2772), NOT `0`.  The earlier rendering via `scsToStableSy_p23`
(which fixes `d := 0`) made every `k ≥ 4` `TAUSTAR_EQ_TAU_STAR_*` false,
since `taustar_v39` subtracts `dsv_v39 = scs_d_v39 s` while
`tau_star s1` subtracted `0 ≠ d_tame k`.

SF-81 案①: the `stable` field is fed from `IS_SCS_STABLE_SYSTEM_p23` via
explicit evidence parameters — the def-body `sorry` placeholder is gone and
the taint is carried by that TRACKED M0 theorem instead. -/
noncomputable def scsToStableSyD_p36 (s : ScsV39) (hs : isScsV39 s)
    (hk : 3 < s.k) : StableSyP23 where
  k := s.k
  d := s.d
  I := Set.Iic (s.k - 1)
  a := s.a
  b := s.b
  J := scsJSet_p23 s
  f := fun i => (1 + i) % s.k
  stable := IS_SCS_STABLE_SYSTEM_p23 s hs hk

/-- `setSum` over the empty set is `0`. -/
private theorem setSum_empty_p36 {α : Type*} (f : α → ℝ) : setSum (∅ : Set α) f = 0 := by
  classical
  rw [setSum, dif_pos (Set.finite_empty : Set.Finite (∅ : Set α))]
  simp

/-- `MATVEC_VECMATS_ID` for `real^3` rows: the `flattenRow_p23` flattening
decodes back to the cyclic row vector. -/
theorem vecmatsV3_flattenRow_p36 {k : ℕ} (vv : ℕ → V3) :
    vecmatsV3_p4 (flattenRow_p23 vv k) = cycRow_p23 vv k := by
  funext j
  have h1 : flattenRow_p23 vv k
      = matvec_p4 (fun j : Fin k => (cycRow_p23 vv k j : Fin 3 → ℝ)) := by
    funext i
    simp only [flattenRow_p23, matvec_p4]
  have h2 : vecmats_p4 (flattenRow_p23 vv k) j = (cycRow_p23 vv k j : Fin 3 → ℝ) := by
    rw [h1, VECMATS_MATVEC_ID]
  show (WithLp.toLp 2 (vecmats_p4 (flattenRow_p23 vv k) j) : V3) = cycRow_p23 vv k j
  rw [h2, WithLp.toLp_ofLp]

/-- The `CONDITION2`-free k = 3 body set of the HOL case machine: HOL
`{matvec v | (!i. 1<=i /\ i <= dimindex(:M) ==> row i v IN ball_annulus) /\
CONDITION1_SY (change_type_v3 (scs_a_v39 s)) (change_type_v3 (scs_b_v39 s))
v}` — verbatim in `IN_NOT_EMPTY_CASE_3` (XWITCCN.hl:1344-1346),
`NOT_EMPTY_CASE_3` (:1383-1384), `IN_B_SY1_COLLINEAR_CASE_3` (:2033-2035)
and `HDPLYGY_CASE_3` (:2101-2116).  Unlike the `k ≥ 4` bodies (rendered by
`B_SY1_p4`), the k = 3 statements carry NO `CONDITION2_SY v` conjunct.

FIDELITY-FIX 2026-09-17: the earlier port stated the k = 3 case machine
over `B_SY1_p4`, injecting a spurious `CONDITION2_SY_p4` conjunct that
`BBsV39` cannot supply at `k = 3` (only the vacuous `s.k ≤ 3` disjunct). -/
def B_SY1_nc2_p36 {m : ℕ} (a b : Fin m → Fin m → ℝ) : Set (FinVec m 3) :=
  (fun v : Fin m → V3 =>
      fun i : Fin (m * 3) =>
        (v ⟨(i : ℕ) / 3, (Nat.div_lt_iff_lt_mul (k := 3) (by norm_num)).mpr i.isLt⟩ :
              Fin 3 → ℝ) ⟨(i : ℕ) % 3, Nat.mod_lt (i : ℕ) (by norm_num : 0 < 3)⟩)
    '' {v | (∀ i : Fin m, v i ∈ ballAnnulus) ∧ CONDITION1_SY_p4 a b v}

/-- Core of the `k ≥ 4` `TAUSTAR_EQ_TAU_STAR_*` family (XWITCCN.hl:2763 et
seq.): with `J = ∅`, `taustar_v39 = tau_fun(...) - scs_d_v39 s` and
`tau_star s1 = tau_fun(...) - d_fun s1` where `d_fun s1 = s1.d` because
`J1_SY s1 = ∅`. -/
private theorem taustar_eq_tauStar_gen_p36 {k : ℕ} (hk3 : ¬(k ≤ 3)) (s : ScsV39)
    (s1 : StableSyP23) (vv : ℕ → V3) (l : FinVec k 3)
    (hJ : s.J = fun _ _ => False) (hk : s.k = k)
    (hVEF : V_SY_p4 (cycRow_p23 vv k) = Set.range vv ∧
      E_SY_p4 (cycRow_p23 vv k) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
      F_SY_p4 (cycRow_p23 vv k) = Set.range (fun i : ℕ => (vv i, vv (i + 1))))
    (hsS : isScsV39 s) (h3k : 3 < s.k)
    (hs1 : s1 = scsToStableSyD_p36 s hsS h3k) (hl : flattenRow_p23 vv k = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  subst hs1
  subst hl
  obtain ⟨hV, hE, hF⟩ := hVEF
  have hn3 : ¬(s.k ≤ 3) := by omega
  have hvb : vecmatsV3_p4 (flattenRow_p23 vv k) = cycRow_p23 vv k :=
    vecmatsV3_flattenRow_p36 vv
  have hJs : (scsToStableSyD_p36 s hsS h3k).J = (∅ : Set (Set ℕ)) := by
    show scsJSet_p23 s = ∅
    ext e
    simp only [scsJSet_p23, Set.mem_setOf_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨i, j, -, -, hJm, -⟩
      rw [hJ] at hJm
      exact hJm
    · intro h
      exact absurd h (by simp)
  have hJ1 : J1_SY_p23 (scsToStableSyD_p36 s hsS h3k) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [J1_SY_p23, Set.mem_setOf_eq] at hx
    obtain ⟨i, hm, -, -⟩ := hx
    rw [hJs] at hm
    exact absurd hm (by simp)
  unfold taustarV39
  rw [if_neg hn3, dsv_J_empty s vv hJ]
  unfold tauStar_p23 dFun_p23
  rw [hvb, hV, hE, hF, hJ1, setSum_empty_p36, mul_zero, add_zero]
  rfl


/-! ## Section 0.6: the registry-`ConvexLocalFan` ↔ `convexLocalFan_p4`
def-bridge (AzimBridge-fuelled).  Under `Fan.FAN x V E` the LA4 `hyp_p4 x V E`
IS the instProd-baked `Fan.hypermapOfFan x V E` (`hyp_p4`'s `Hypermap (V3 × V3)`
instance, pinned in LocalAuto4, is Mathlib's `instDecidableEqProd` — LA4
does not import LocalAuto3's `dartDecEq3`), so `face_p4`/`dih2k_p4`/
`localFan_p4` are pointwise-convertible to the LA1 registry data with NO
instance clash, and the azim/wedge renderings merge through the AzimBridge
§4 FAN-conditional bridges plus the `azimCycle_p4`/`EE_p4` = `_p3` rfl-twins.
All `Hypermap` projections are written `@`-explicitly (AzimBridge §0 note):
dot-projections of instProd-typed terms would synthesize `dartDecEq3` here. -/

/-- `face_p4` is the faceMap orbit on the dart set (pure `Hypermap`
conversion at the instProd instance; `hypermap.hl` `face`). -/
theorem face_p4_eq_orbitMap_p36
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b)) (p : V3 × V3)
    (hp : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
      Finset (V3 × V3))) :
    face_p4 H p = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) H) p := by
  unfold face_p4 orbitMap
  ext y
  constructor
  · rintro ⟨hy, n, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨?_, n, hn⟩
    have h2 := (@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b)
      H).pow_apply_mem n hp
    rw [← hn]
    exact Finset.mem_coe.mp h2

/-- The faceMap orbit of a dart stays in the dart set (`PermutesOn.pow_apply_mem`). -/
theorem orbit_mem_darts_p36
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b)) (p q : V3 × V3)
    (hp : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
      Finset (V3 × V3)))
    (hq : q ∈ orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) H) p) :
    q ∈ ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
      Finset (V3 × V3)) : Set (V3 × V3)) := by
  simp only [orbitMap, Set.mem_setOf_eq] at hq
  obtain ⟨n, hn⟩ := hq
  have h2 := (@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b)
    H).pow_apply_mem n hp
  rw [hn] at h2
  exact Finset.mem_coe.mp h2

/-- LA4's `dih2k_p4` and LA1's `Dih2k` are the same data at the instProd
instance (orders via AzimBridge `hasOrders_iff_hasOrders_p4`). -/
theorem dih2k_p4_iff_Dih2k_p36 (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b))
    (k : ℕ) : dih2k_p4 H k ↔ @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b) H k := by
  constructor
  · rintro ⟨hcard, horb, hof, hoe, hon⟩
    refine ⟨hcard, ?_, (@hasOrders_iff_hasOrders_p4 (V3 × V3)
        (fun a b => instDecidableEqProd a b) _ _).mpr hof,
      (@hasOrders_iff_hasOrders_p4 (V3 × V3) (fun a b => instDecidableEqProd a b) _ _).mpr hoe,
      (@hasOrders_iff_hasOrders_p4 (V3 × V3) (fun a b => instDecidableEqProd a b) _ _).mpr hon⟩
    intro d hd
    have h2 : ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
          Finset (V3 × V3)) : Set (V3 × V3)) = face_p4 H d ∪
        (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b) H :
          V3 × V3 → V3 × V3) '' face_p4 H d := horb d hd
    rw [face_p4_eq_orbitMap_p36 H d hd] at h2
    exact h2.symm
  · rintro ⟨hcard, horb, hof, hoe, hon⟩
    refine ⟨hcard, ?_, (@hasOrders_iff_hasOrders_p4 (V3 × V3)
        (fun a b => instDecidableEqProd a b) _ _).mp hof,
      (@hasOrders_iff_hasOrders_p4 (V3 × V3) (fun a b => instDecidableEqProd a b) _ _).mp hoe,
      (@hasOrders_iff_hasOrders_p4 (V3 × V3) (fun a b => instDecidableEqProd a b) _ _).mp hon⟩
    intro p hp
    rw [face_p4_eq_orbitMap_p36 H p hp]
    exact (horb p hp).symm

/-- Under `Fan.FAN x V E` the LA4 junk-dite `hyp_p4` picks the fan hypermap. -/
theorem hyp_p4_of_fan_p36 {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : Fan.FAN x V E) :
    hyp_p4 x V E = Fan.hypermapOfFan x V E hfan := by
  unfold hyp_p4
  exact dif_pos hfan

/-- Registry → `_p4`: LA1's `LocalFan` gives LA4's `localFan_p4`. -/
theorem localFan_p4_of_LocalFan_p36 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : localFan_p4 V E FF := by
  -- α2: the trailing ψ slot is bound by NAME (a `-` pattern here makes rcases
  -- whnf-unfold `Dih2k` and mis-bind `hD`, cf. the AzimBridge §6 note).
  obtain ⟨hfan, x, hx, hFF, hD, htwo⟩ := h
  clear htwo
  have hhp := hyp_p4_of_fan_p36 hfan
  refine ⟨hfan, ⟨x, ?_, ?_⟩, ?_⟩
  · rw [hhp]; exact hx
  · rw [hhp, hFF, face_p4_eq_orbitMap_p36 (Fan.hypermapOfFan 0 V E hfan) x hx]
  · rw [hhp]
    exact (dih2k_p4_iff_Dih2k_p36 (Fan.hypermapOfFan 0 V E hfan) FF.ncard).mpr hD

/-! **α2-W2 resolution (lf-alpha-w2)**: the α2 `LocalFan` conjunct
`∀ u ∈ V, (ee u E).ncard = 2` is NOT closable from `_p4` data alone — under
`FAN`, `hyp_p4` is `hypermapOfFan` (`hyp_p4_of_fan_p36`), whose dart layer
carries no self-pairs, so isolated vertices are invisible to `localFan_p4`
(lf-alpha-w1 counterexample: triangle + isolated point satisfies every
`_p4` condition while ψ fails at the isolated point).  Solution (a) of the
w1 BLOCKER note: add the premise `V ⊆ ⋃₀ E`, which (with `FAN`'s
`⋃₀ E ⊆ V` conjunct and `Graph E`) gives the no-isolated form
`∀ v ∈ V, ∃ w, {v, w} ∈ E` and closes ψ through the AzimBridge core lemma. -/

/-- No-isolated in its natural form from `V ⊆ ⋃₀ E`: `hsub` gives an edge
through each `v ∈ V`, and `Graph E` (a `FAN` conjunct: every edge is a
2-element set) makes that edge literally `{v, w}`. -/
theorem noIsolated_of_hsub_p36 {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) (hsub : V ⊆ ⋃₀ E) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  obtain ⟨e, heE, hev⟩ := Set.mem_sUnion.mp (hsub hv)
  obtain ⟨hfin, h2⟩ := hfan.2.1 e heE
  have hw : ∃ w ∈ hfin.toFinset, w ≠ v := by
    by_contra hcon
    push_neg at hcon
    have hle : hfin.toFinset.card ≤ 1 :=
      (Finset.card_le_card (fun x hx => Finset.mem_singleton.mpr (hcon x hx))).trans
        (Finset.card_singleton v).le
    omega
  obtain ⟨w, hws, hwv⟩ := hw
  have hwe : w ∈ e := hfin.mem_toFinset.mp hws
  have hsubVW : ({v, w} : Set V3) ⊆ e := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hev
    · rw [Set.mem_singleton_iff.mp hx]; exact hwe
  have hncVW : ({v, w} : Set V3).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (a := v) (s := {w})
      (fun hm => hwv (Set.mem_singleton_iff.mp hm).symm), Set.ncard_singleton]
  have hncE : e.ncard = 2 := by
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    omega
  have hEq : ({v, w} : Set V3) = e :=
    Set.eq_of_subset_of_ncard_le hsubVW (by omega) hfin
  refine ⟨w, ?_⟩
  rw [hEq]
  exact heE

/-- **W2 helper**: LA4's `localFan_p4` assembles the packaged `localFan_p3`
provided no vertex of `V` is isolated.  The witness hypermap is the HYP
hypermap of the fan (`exists_hypHyp_of_fan`), whose components are the raw
of-hyp maps by construction; the dart layer matches through
`hno_of_no_isolated` (fed by `noIsolated_of_hsub_p36`), and LA1's `Dih2k`
(at the instProd-baked `hypermapOfFan`, reached from `dih2k_p4` by
`dih2k_p4_iff_Dih2k_p36`) transports to `dih2k_p3` conjunct by conjunct —
the mirror of AzimBridge's `LocalFan.of_localFan_p3` transport. -/
theorem localFan_p3_of_localFan_p4_p36 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p4 V E FF) (hsub : V ⊆ ⋃₀ E) : localFan_p3 V E FF := by
  obtain ⟨hfan, ⟨p, hp, hFF⟩, hD⟩ := h
  have hhp := hyp_p4_of_fan_p36 hfan
  have hedge := noIsolated_of_hsub_p36 hfan hsub
  have hno := hno_of_no_isolated hedge
  obtain ⟨H, hdarts, hedgeF, hnodeF, hfaceF⟩ := exists_hypHyp_of_fan hfan
  have hDartF : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan) = H.darts :=
    Finset.coe_injective ((dartsLA1 0 V E hfan).trans (hno.symm.trans hdarts.symm))
  have hm : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan) : Finset (V3 × V3)) := by
    rw [← hhp]; exact hp
  have hcoF : (H.faceMap : V3 × V3 → V3 × V3) =
      ⇑(@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) := hfaceF.trans (ffOfHyp_p3_eq_faceMapLA1_fun hfan)
  have hcoN : (H.nodeMap : V3 × V3 → V3 × V3) =
      ⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) := hnodeF.trans (nnOfHyp_p3_eq_nodeMapLA1_fun hfan)
  have hcoE : (H.edgeMap : V3 × V3 → V3 × V3) =
      ⇑(@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) := hedgeF.trans (eeOfHyp_p3_eq_edgeMapLA1_fun hfan)
  rw [hhp] at hFF hD
  have heq : FF = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) p := by
    rw [hFF]
    exact face_p4_eq_orbitMap_p36 (Fan.hypermapOfFan 0 V E hfan) p hm
  have hd : @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan) FF.ncard :=
    (dih2k_p4_iff_Dih2k_p36 (Fan.hypermapOfFan 0 V E hfan) FF.ncard).mp hD
  -- the `localFan_p3` face-orbit congruence (mirror of
  -- `LocalFan.of_localFan_p3`'s `hfaceOrb`)
  have hfaceOrb : ∀ y : V3 × V3, H.face y = orbitF_p3 (ffOfHyp_p3 0 V E) y := by
    intro y
    show orbitMap H.faceMap y = orbitF_p3 (ffOfHyp_p3 0 V E) y
    unfold orbitMap orbitF_p3
    ext z
    simp only [Equiv.Perm.coe_pow, hfaceF]
  have hpD : p ∈ (↑H.darts : Set (V3 × V3)) := by
    rw [hdarts, hno, ← dartsLA1 0 V E hfan]
    exact Finset.mem_coe.mp hm
  refine ⟨H, hdarts, hedgeF, hnodeF, hfaceF, hfan, ⟨p, Finset.mem_coe.mpr hpD, ?_⟩, ?_⟩
  · rw [heq, orbitMap_LA1faceMap_eq_orbitF hfan p]
    exact (hfaceOrb p).symm
  -- `dih2k_p3 H FF.ncard`: conjunct-by-conjunct transport of `hd`
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hDartF]; exact hd.1
  · intro d hdD
    have hdD' : d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan) := by rw [hDartF]; exact hdD
    have hb := hd.2.1 d hdD'
    rw [hDartF] at hb
    show (↑H.darts : Set (V3 × V3)) = orbitMap H.faceMap d ∪
      (H.nodeMap : V3 × V3 → V3 × V3) '' orbitMap H.faceMap d
    rw [orbitMap_congr hcoF d, hcoN]
    exact hb.symm
  · rw [hcoF]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hd.2.2.1
  · rw [hcoE]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hd.2.2.2.1
  · rw [hcoN]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hd.2.2.2.2

/-- `_p4` → registry: LA4's `localFan_p4` gives LA1's `LocalFan`.  The α2
2-regularity conjunct rides on the AzimBridge receipt `localFanEquiv_p35`
via the W2 helper above; the added premise `hsub : V ⊆ ⋃₀ E` is exactly the
no-isolated input the `_p4` dart layer cannot see (see the α2-W2 resolution
note above).  Conclusion shape frozen (lf-alpha-w1 α2); only the premise is
added. -/
theorem LocalFan_of_localFan_p4_p36 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p4 V E FF) (hsub : V ⊆ ⋃₀ E) : LocalFan V E FF :=
  localFanEquiv_p35.mpr (localFan_p3_of_localFan_p4_p36 h hsub)

/-- The `azim_in_fan` renderings merge on fan darts: `azimInFan_p4` =
`azimInFan_p3` (rfl) and the sigmaFan-vs-azimCycle bodies merge through the
AzimBridge §4 bridge. -/
theorem azimInFan_p4_eq_azimInFan_p36 {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) {d : V3 × V3} (hd : d ∈ Fan.dart1OfFan V E) :
    azimInFan_p4 d E = azimInFan d E := by
  rw [show azimInFan_p4 d E = azimInFan_p3 d E from rfl,
    azimInFan_eq_azimInFan_p3 hfan hd]

/-- The matching `wedge_in_fan_ge` merge. -/
theorem wedgeInFanGe_p4_eq_wedgeInFanGe_p36 {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) {d : V3 × V3} (hd : d ∈ Fan.dart1OfFan V E) :
    wedgeInFanGe_p4 d E = wedgeInFanGe d E := by
  rw [show wedgeInFanGe_p4 d E = wedgeInFanGe_p3 d E from rfl,
    wedgeInFanGe_eq_wedgeInFanGe_p3 hfan hd]

/-- **MASTER (registry → `_p4`)**: the LA1 `ConvexLocalFan` gives LA4's
`convexLocalFan_p4` verbatim (the fan conjunct of `BBsV39 s vv` yields the
`CONDITION2_SY_p4` conjunct of `B_SY1_p4`). -/
theorem convexLocalFan_p4_of_ConvexLocalFan_p36 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : ConvexLocalFan V E FF) : convexLocalFan_p4 V E FF := by
  obtain ⟨hl, haw⟩ := h
  have hlf : LocalFan V E FF := hl
  obtain ⟨hfan, x0, hx0, hFF, hD0, htwo⟩ := hl
  clear hD0 htwo
  refine ⟨localFan_p4_of_LocalFan_p36 hlf, ?_⟩
  intro x hxFF
  have hdart : x ∈ Fan.dart1OfFan V E := by
    have h1 : x ∈ orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hfan)) x0 := by rwa [hFF] at hxFF
    have h2 := orbit_mem_darts_p36 (Fan.hypermapOfFan 0 V E hfan) x0 x hx0 h1
    rw [dartsLA1 0 V E hfan] at h2
    exact h2
  exact ⟨by rw [azimInFan_p4_eq_azimInFan_p36 hfan hdart]; exact (haw x hxFF).1,
    by rw [wedgeInFanGe_p4_eq_wedgeInFanGe_p36 hfan hdart]; exact (haw x hxFF).2⟩

/-- **MASTER (`_p4` → registry)**: the converse direction (used by the
`IN_NOT_EMPTY_B1_SY_*` row-decoding twins to lift `CONDITION2_SY_p4` to the
`BBsV39` fan conjunct). -/
theorem ConvexLocalFan_of_convexLocalFan_p4_p36 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : convexLocalFan_p4 V E FF) (hsub : V ⊆ ⋃₀ E) :
    ConvexLocalFan V E FF := by
  obtain ⟨hl, haw⟩ := h
  have hlf : localFan_p4 V E FF := hl
  obtain ⟨hfan, ⟨p, hp, hFF⟩, hD⟩ := hl
  have hhp := hyp_p4_of_fan_p36 hfan
  have hm : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan) : Finset (V3 × V3)) := by
    rw [← hhp]; exact hp
  have hFF' : FF = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hfan)) p := by
    rw [hhp] at hFF
    rw [hFF, face_p4_eq_orbitMap_p36 (Fan.hypermapOfFan 0 V E hfan) p hm]
  refine ⟨LocalFan_of_localFan_p4_p36 hlf hsub, ?_⟩
  intro x hxFF
  have hdart : x ∈ Fan.dart1OfFan V E := by
    rw [hFF'] at hxFF
    have h2 := orbit_mem_darts_p36 (Fan.hypermapOfFan 0 V E hfan) p x hm hxFF
    rw [dartsLA1 0 V E hfan] at h2
    exact h2
  exact ⟨by rw [← azimInFan_p4_eq_azimInFan_p36 hfan hdart]; exact (haw x hxFF).1,
    by rw [← wedgeInFanGe_p4_eq_wedgeInFanGe_p36 hfan hdart]; exact (haw x hxFF).2⟩

/-! ## Section 0.7: the generic k ≥ 4 `B_SY1_p4` cores.  CONDITION1 needs no
table ladder at all: the `_p4` body tables are `change_type_v3 s.a (i+1, j+1)`
and the `BBsV39` a/b conjunct is exactly that bound at the periodic rows. -/

/-- Generic core of the k ≥ 4 `IN_NOT_EMPTY_CASE_*` family: `BBsV39 s vv` at
`s.k = k ≥ 4` puts the flattening of the cyclic rows in `B_SY1_p4` (the
`CONDITION2` conjunct via the Section 0.6 bridge). -/
theorem inNotEmpty_core_p36 {k : ℕ} (hk : 4 ≤ k) {s : ScsV39} {vv : ℕ → V3}
    (hksk : s.k = k) (hBB : BBsV39 s vv) :
    flattenRow_p23 vv k ∈ B_SY1_p4
      (fun (i j : Fin k) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin k) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) := by
  have hper : Periodic vv k := by rw [← hksk]; exact hBB.2.1
  have hconv : ConvexLocalFan (Set.range vv)
      (Set.range fun i : ℕ => {vv i, vv (i + 1)})
      (Set.range fun i : ℕ => (vv i, vv (i + 1))) := by
    rcases hBB.2.2.2 with h3 | hc
    · have h3k : k ≤ 3 := hksk ▸ h3
      omega
    · exact hc
  refine ⟨cycRow_p23 vv k, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro i
    show vv (((i : ℕ) + 1) % k) ∈ ballAnnulus
    rw [periodic_mod_eq_p23 hper ((i : ℕ) + 1)]
    exact hBB.1 (Set.mem_range_self ((i : ℕ) + 1))
  · intro i j
    have e1 : cycRow_p23 vv k i = vv ((i : ℕ) + 1) :=
      periodic_mod_eq_p23 hper ((i : ℕ) + 1)
    have e2 : cycRow_p23 vv k j = vv ((j : ℕ) + 1) :=
      periodic_mod_eq_p23 hper ((j : ℕ) + 1)
    have hb := hBB.2.2.1 ((i : ℕ) + 1) ((j : ℕ) + 1)
    rw [dist_eq_norm] at hb
    simp only [change_type_v3]
    rw [e1, e2]
    exact hb
  · show convexLocalFan_p4 (V_SY_p4 (cycRow_p23 vv k)) (E_SY_p4 (cycRow_p23 vv k))
      (F_SY_p4 (cycRow_p23 vv k))
    rw [vSy_eq_range_p36 (by omega) hper, eSy_eq_range_p36 (by omega) hper,
      fSy_eq_range_p36 (by omega) hper]
    exact convexLocalFan_p4_of_ConvexLocalFan_p36 hconv

/-- Generic core of the k ≥ 4 `IN_NOT_EMPTY_B1_SY_*` twins: the body
conditions on the cyclic rows decode back to `BBsV39 s vv` (the fan
conjunct via the converse Section 0.6 bridge).  `hmod` is the residue
periodicity of the value tables — in HOL discharged by `EXPAND_TAC s`
(the concrete `cs_adj`/`a_pro` ladders); here instantiate it with the
proved `SCS_A_B__EQ_MOD_k` twins. -/
theorem inB1_core_p36 {k : ℕ} (hk : 4 ≤ k) {s : ScsV39} {vv : ℕ → V3}
    (hksk : s.k = k) (hper : Periodic vv k)
    (hmod : ∀ i j : ℕ, s.a i j = s.a (i % k) (j % k) ∧ s.b i j = s.b (i % k) (j % k))
    (hball : ∀ i : Fin k, cycRow_p23 vv k i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin k) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin k) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv k))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv k)) :
    BBsV39 s vv := by
  -- α2-W2: the vv-world `V ⊆ ⋃₀ E` for the converse fan bridge — a periodic
  -- row puts every vertex on a cyclic edge (`k ≥ 1` suffices).  Stated in the
  -- `V_SY_p4`/`E_SY_p4` world to match the rewritten goal below.
  have hvsub : V_SY_p4 (cycRow_p23 vv k) ⊆ ⋃₀ E_SY_p4 (cycRow_p23 vv k) := by
    rw [vSy_eq_range_p36 (by omega) hper, eSy_eq_range_p36 (by omega) hper]
    rintro y ⟨n, rfl⟩
    exact Set.mem_sUnion_of_mem
      (Set.mem_insert_iff.mpr (Or.inl (periodic_mod_eq_p23 hper n).symm))
      (Set.mem_range_self (n % k))
  have hc : ConvexLocalFan (Set.range vv)
      (Set.range fun i : ℕ => {vv i, vv (i + 1)})
      (Set.range fun i : ℕ => (vv i, vv (i + 1))) := by
    rw [← vSy_eq_range_p36 (by omega) hper, ← eSy_eq_range_p36 (by omega) hper,
      ← fSy_eq_range_p36 (by omega) hper]
    exact ConvexLocalFan_of_convexLocalFan_p4_p36 hC2 hvsub
  refine ⟨?_, by rw [hksk]; exact hper, ?_, Or.inr hc⟩
  · rintro y ⟨n, rfl⟩
    have hrow : cycRow_p23 vv k ⟨(n % k + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        = vv (n % k) := by
      show vv ((((n % k + k - 1) % k + 1) % k : ℕ)) = vv (n % k)
      rw [modShift_p36 k (n % k) (Nat.mod_lt n (by omega)), Nat.mod_mod]
    rw [← periodic_mod_eq_p23 hper n, ← hrow]
    exact hball _
  · intro i j
    have hik : i % k < k := Nat.mod_lt i (by omega)
    have hjk : j % k < k := Nat.mod_lt j (by omega)
    have hik' : (i % k + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hjk' : (j % k + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hi : cycRow_p23 vv k ⟨(i % k + k - 1) % k, hik'⟩ = vv (i % k) := by
      show vv ((((i % k + k - 1) % k + 1) % k : ℕ)) = vv (i % k)
      rw [modShift_p36 k (i % k) hik, Nat.mod_mod]
    have hj : cycRow_p23 vv k ⟨(j % k + k - 1) % k, hjk'⟩ = vv (j % k) := by
      show vv ((((j % k + k - 1) % k + 1) % k : ℕ)) = vv (j % k)
      rw [modShift_p36 k (j % k) hjk, Nat.mod_mod]
    have hb := hC1 ⟨(i % k + k - 1) % k, hik'⟩ ⟨(j % k + k - 1) % k, hjk'⟩
    simp only [change_type_v3] at hb
    rw [hi, hj] at hb
    have hii : ((i % k + k - 1) % k + 1) % k = i % k := by
      rw [modShift_p36 k (i % k) hik, Nat.mod_mod]
    have hjj : ((j % k + k - 1) % k + 1) % k = j % k := by
      rw [modShift_p36 k (j % k) hjk, Nat.mod_mod]
    rw [(hmod i j).1, (hmod i j).2, ← periodic_mod_eq_p23 hper i,
      ← periodic_mod_eq_p23 hper j, dist_eq_norm]
    have hb1 := hb.1
    have hb2 := hb.2
    rw [(hmod ((i % k + k - 1) % k + 1) ((j % k + k - 1) % k + 1)).1, hii, hjj] at hb1
    rw [(hmod ((i % k + k - 1) % k + 1) ((j % k + k - 1) % k + 1)).2, hii, hjj] at hb2
    exact ⟨hb1, hb2⟩


/-! ## Section 1: the k = 3 system (XWITCCN.hl:63-2428) -/

/-- HOL `wedge_in_fan_gt` (localization.hl:79) — statement-level twin.
LocalAuto2 (`wedgeInFanGt_p2`) is NOT importable here (PackingAuto18/20
`atn2` clash); body = the LocalAuto3 rendering `wedgeInFanGt_p3` (same
shape, proved def); NEEDS dedup at merge. -/
noncomputable def wedgeInFanGt_p36 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  wedgeInFanGt_p3 d E

/-- HOL `slicev` (localization.hl:149) — statement-level twin of
LocalAuto2 `slicev_p2` (same import caveat); body = the LocalAuto8
rendering `slicev_p8` (same shape); NEEDS dedup at merge. -/
noncomputable def slicev_p36 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set V3 :=
  slicev_p8 E FF v w

/-- HOL `CARD_SLICE_EQ` (XWITCCN.hl:63). -/
theorem CARD_SLICE_EQ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hvw : v ≠ w) (hv : v ∈ V) (hw : w ∈ V)
    (hcol : ∀ u ∈ ({v, w} : Set V3), ∀ u1 ∈ V, u ≠ u1 → ¬Collinear ℝ {0, u, u1})
    (hwedge : ∀ e ∈ FF, affGt {0} {v, w} ⊆ wedgeInFanGt_p36 e E) :
    Nat.card V = Nat.card (slicev_p36 E FF v w) + Nat.card (slicev_p36 E FF w v) - 2 := by
  sorry
  -- DISCHARGES: HOL Localization `CARD_SLICE_EQ` proof (rhoNode1 walk split
  -- at v, w); NEEDS the slicev card kit + `ConvexLocalFan` nondegeneracy.

/-! ### Value-table/case disjunction for `cs_adj` and `a_pro` (def-order
precedence: diagonal, then `{0,1}` pair, then cyclic adjacency, then far). -/

private theorem csAdj_values_p36 {k : ℕ} {a1 a2 : ℝ} {i j : ℕ} :
    (i % k = j % k ∧ csAdj k a1 a2 i j = 0) ∨
      (i % k ≠ j % k ∧ (j % k = (i + 1) % k ∨ (j + 1) % k = i % k) ∧
        csAdj k a1 a2 i j = a1) ∨
      (i % k ≠ j % k ∧ ¬(j % k = (i + 1) % k ∨ (j + 1) % k = i % k) ∧
        csAdj k a1 a2 i j = a2) := by
  unfold csAdj
  by_cases h1 : i % k = j % k
  · exact Or.inl ⟨h1, if_pos h1⟩
  · rw [if_neg h1]
    by_cases h2 : j % k = (i + 1) % k ∨ (j + 1) % k = i % k
    · exact Or.inr (Or.inl ⟨h1, h2, if_pos h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, if_neg h2⟩)

private theorem aPro_values_p36 {k : ℕ} {p a1 a2 : ℝ} {i j : ℕ} :
    (i % k = j % k ∧ aPro k p a1 a2 i j = 0) ∨
      (i % k ≠ j % k ∧ ({i % k, j % k} : Set ℕ) = {0, 1} ∧ aPro k p a1 a2 i j = p) ∨
      (i % k ≠ j % k ∧ ({i % k, j % k} : Set ℕ) ≠ {0, 1} ∧
        (j % k = (i + 1) % k ∨ (j + 1) % k = i % k) ∧ aPro k p a1 a2 i j = a1) ∨
      (i % k ≠ j % k ∧ ({i % k, j % k} : Set ℕ) ≠ {0, 1} ∧
        ¬(j % k = (i + 1) % k ∨ (j + 1) % k = i % k) ∧ aPro k p a1 a2 i j = a2) := by
  unfold aPro
  by_cases h1 : i % k = j % k
  · exact Or.inl ⟨h1, if_pos h1⟩
  · rw [if_neg h1]
    by_cases h2 : ({i % k, j % k} : Set ℕ) = {0, 1}
    · exact Or.inr (Or.inl ⟨h1, h2, if_pos h2⟩)
    · rw [if_neg h2]
      by_cases h3 : j % k = (i + 1) % k ∨ (j + 1) % k = i % k
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, if_pos h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, if_neg h3⟩))

private theorem csAdj_diag_p36 {k : ℕ} {a1 a2 : ℝ} (i : ℕ) :
    csAdj k a1 a2 i i = 0 := by
  unfold csAdj; exact if_pos rfl

private theorem csAdj_shift_p36 {k : ℕ} {a1 a2 : ℝ} (i j : ℕ) :
    csAdj k a1 a2 i j = csAdj k a1 a2 i (j % k) := by
  rw [csAdj_mod_p36 k a1 a2 i j, csAdj_mod_p36 k a1 a2 i (j % k),
    show (j % k) % k = j % k from Nat.mod_mod j k]

private theorem aPro_diag_p36 {k : ℕ} {p a1 a2 : ℝ} (i : ℕ) :
    aPro k p a1 a2 i i = 0 := by
  unfold aPro; exact if_pos rfl

private theorem aPro_shift_p36 {k : ℕ} {p a1 a2 : ℝ} (i j : ℕ) :
    aPro k p a1 a2 i j = aPro k p a1 a2 i (j % k) := by
  rw [aPro_mod_p36 k p a1 a2 i j, aPro_mod_p36 k p a1 a2 i (j % k),
    show (j % k) % k = j % k from Nat.mod_mod j k]

/-- `cs_adj k (2*h0) b2 i ((1+i)%k) = 2*h0`: the successor pair is never
diagonal and always cyclically adjacent. -/
private theorem csAdj_fi_p36 {k : ℕ} {b2 : ℝ} (hk : 1 < k) (i : ℕ) :
    csAdj k (2 * h0) b2 i ((1 + i) % k) = 2 * h0 := by
  have e1 : ((1 + i) % k) % k = (i + 1) % k := by
    rw [Nat.mod_mod, Nat.add_comm 1 i]
  have hne : i % k ≠ ((1 + i) % k) % k := fun he => succ_mod_ne_p36 hk i (he.trans e1)
  rcases csAdj_values_p36 (k := k) (a1 := 2 * h0) (a2 := b2) (i := i)
    (j := (1 + i) % k) with h | ⟨-, -, hv⟩ | ⟨-, hneg, -⟩
  · exact absurd h.1 hne
  · exact hv
  · exact absurd (Or.inl e1) hneg

/-- `a_pro k p' a1' a2' i ((1+i)%k)` is `p'` (the `{0,1}` band, only at
`i % k = 0`) or `a1'` (cyclic adjacency). -/
private theorem aPro_fi_p36 {k : ℕ} {p' a1' a2' : ℝ} (hk : 1 < k) (i : ℕ) :
    aPro k p' a1' a2' i ((1 + i) % k) = p' ∨
      aPro k p' a1' a2' i ((1 + i) % k) = a1' := by
  have e1 : ((1 + i) % k) % k = (i + 1) % k := by
    rw [Nat.mod_mod, Nat.add_comm 1 i]
  have hne : i % k ≠ ((1 + i) % k) % k := fun he => succ_mod_ne_p36 hk i (he.trans e1)
  rcases aPro_values_p36 (k := k) (p := p') (a1 := a1') (a2 := a2') (i := i)
    (j := (1 + i) % k) with h | ⟨-, -, hv⟩ | ⟨-, -, -, hv⟩ | ⟨-, -, hneg, -⟩
  · exact absurd h.1 hne
  · exact Or.inl hv
  · exact Or.inr hv
  · exact absurd (Or.inl e1) hneg

/-! ### Generic stable/tri-stable builders for the successor-cycling
unadorned systems on `0..k-1` (torsor from `torsor_succ_mod_p36`, `J = ∅`;
value tables are `cs_adj`/`a_pro` ladders). The `a ≤ b` conjunct is a same
pair case walk: both tables read the same case, so only the four aligned
cases occur and the others die on the case witnesses. -/

private theorem constraintSystem_succ_empty_p36 {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    (aT bT : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, aT i j = aT j i ∧ bT i j = bT j i ∧ aT i j ≤ bT i j)
    (hshift : ∀ i j, aT i j = aT i (j % k) ∧ bT i j = bT i (j % k)) :
    constraintSystem_p23 k 0 (Set.Iic (k - 1)) aT bT ∅ (fun i => (1 + i) % k) := by
  refine ⟨hk3, hk6, torsor_succ_mod_p36 (k := k) (by omega), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨(hsym i j).1, (hsym i j).2.1, (hsym i j).2.2⟩
  · intro i j
    have hfk : (fun i => (1 + i) % k)^[k] j = (j + k) % k :=
      succModIter_pos_p36 k (by omega) j k (by omega)
    rw [hfk, Nat.add_mod_right]
    exact hshift i j
  · intro e he
    exact absurd he (by simp)
  · simpa using hk6

private theorem stableSystem_csAdj_succ_p36 {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    (a2 b2 : ℝ) (ha2 : 2 ≤ a2) (ha2b2 : a2 ≤ b2) :
    stableSystem_p23 k 0 (Set.Iic (k - 1)) (csAdj k 2 a2) (csAdj k (2 * h0) b2)
      ∅ (fun i => (1 + i) % k) := by
  have hk1 : (1 : ℕ) < k := by have := hk3; omega
  have hnum : (2 : ℝ) ≤ 2 * h0 := by rw [h0]; norm_num
  refine ⟨constraintSystem_succ_empty_p36 hk3 hk6 _ _ ?_ ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨csAdj_symm_p36, csAdj_symm_p36, ?_⟩
    rcases csAdj_values_p36 (k := k) (a1 := 2) (a2 := a2) (i := i) (j := j) with
      h | ⟨hne, hadj, hv⟩ | ⟨hne, hneg, hv⟩
    · rcases csAdj_values_p36 (k := k) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', -, -⟩ | ⟨hne', -, -⟩
      · rw [h.2, h'.2]
      · exact absurd h.1 hne'
      · exact absurd h.1 hne'
    · rcases csAdj_values_p36 (k := k) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', hadj', hv'⟩ | ⟨hne', hneg', hv'⟩
      · exact absurd h'.1 hne
      · rw [hv, hv']; rw [h0]; norm_num
      · exact absurd hadj hneg'
    · rcases csAdj_values_p36 (k := k) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', hadj', hv'⟩ | ⟨hne', hneg', hv'⟩
      · exact absurd h'.1 hne
      · exact absurd hadj' hneg
      · rw [hv, hv']; exact ha2b2
  · intro i j
    exact ⟨csAdj_shift_p36 i j, csAdj_shift_p36 i j⟩
  · intro i hi j hj hne
    have hik : i < k := by have := Set.mem_Iic.mp hi; omega
    have hjk : j < k := by have := Set.mem_Iic.mp hj; omega
    rcases csAdj_values_p36 (k := k) (a1 := 2) (a2 := a2) (i := i) (j := j) with
      h | ⟨-, -, hv⟩ | ⟨-, -, hv⟩
    · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk] at h; exact absurd h.1 hne
    · rw [hv]
    · rw [hv]; exact ha2
  · intro i _
    refine ⟨csAdj_diag_p36 i, ?_⟩
    rw [csAdj_fi_p36 (k := k) (b2 := b2) hk1 i, h0, cstab]
    norm_num
  · intro i j hj
    exact absurd hj (by simp)

private theorem triStable_csAdj_succ_p36 (a2 b2 : ℝ) (ha2 : 2 ≤ a2) (ha2b2 : a2 ≤ b2) :
    triStable_p23 3 0 (Set.Iic (3 - 1)) (csAdj 3 2 a2) (csAdj 3 (2 * h0) b2)
      ∅ (fun i => (1 + i) % 3) := by
  have hk1 : (1 : ℕ) < 3 := by norm_num
  have hnum : (2 : ℝ) ≤ 2 * h0 := by rw [h0]; norm_num
  have hk36 : (3 : ℕ) ≤ 6 := by norm_num
  refine ⟨constraintSystem_succ_empty_p36 (by norm_num : (3:ℕ) ≤ 3)
    (by norm_num : (3:ℕ) ≤ 6) _ _ ?_ ?_, rfl, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨csAdj_symm_p36, csAdj_symm_p36, ?_⟩
    rcases csAdj_values_p36 (k := 3) (a1 := 2) (a2 := a2) (i := i) (j := j) with
      h | ⟨hne, hadj, hv⟩ | ⟨hne, hneg, hv⟩
    · rcases csAdj_values_p36 (k := 3) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', -, -⟩ | ⟨hne', -, -⟩
      · rw [h.2, h'.2]
      · exact absurd h.1 hne'
      · exact absurd h.1 hne'
    · rcases csAdj_values_p36 (k := 3) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', hadj', hv'⟩ | ⟨hne', hneg', hv'⟩
      · exact absurd h'.1 hne
      · rw [hv, hv']; rw [h0]; norm_num
      · exact absurd hadj hneg'
    · rcases csAdj_values_p36 (k := 3) (a1 := 2 * h0) (a2 := b2) (i := i) (j := j) with
        h' | ⟨hne', hadj', hv'⟩ | ⟨hne', hneg', hv'⟩
      · exact absurd h'.1 hne
      · exact absurd hadj' hneg
      · rw [hv, hv']; exact ha2b2
  · intro i j
    exact ⟨csAdj_shift_p36 i j, csAdj_shift_p36 i j⟩
  · intro i hi j hj hne
    have hik : i < 3 := by have := Set.mem_Iic.mp hi; omega
    have hjk : j < 3 := by have := Set.mem_Iic.mp hj; omega
    rcases csAdj_values_p36 (k := 3) (a1 := 2) (a2 := a2) (i := i) (j := j) with
      h | ⟨-, -, hv⟩ | ⟨-, -, hv⟩
    · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk] at h; exact absurd h.1 hne
    · rw [hv]
    · rw [hv]; exact ha2
  · intro i _
    refine ⟨csAdj_diag_p36 i, ?_⟩
    rw [csAdj_fi_p36 (k := 3) (b2 := b2) hk1 i, h0]
    norm_num
  · intro i j hj
    exact absurd hj (by simp)

private theorem stableSystem_aPro_succ_p36 {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    (p a1 a2 p' a1' a2' : ℝ)
    (hge_p : 2 ≤ p) (hle_p : p ≤ p') (hge_a1 : 2 ≤ a1) (hle_a1 : a1 ≤ a1')
    (hle_a2 : a2 ≤ a2') (hbound : p' ≤ cstab ∧ a1' ≤ cstab) (hge_a2 : 2 ≤ a2) :
    stableSystem_p23 k 0 (Set.Iic (k - 1)) (aPro k p a1 a2) (aPro k p' a1' a2')
      ∅ (fun i => (1 + i) % k) := by
  have hk1 : (1 : ℕ) < k := by have := hk3; omega
  refine ⟨constraintSystem_succ_empty_p36 hk3 hk6 _ _ ?_ ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨aPro_symm_p36, aPro_symm_p36, ?_⟩
    rcases aPro_values_p36 (k := k) (p := p) (a1 := a1) (a2 := a2) (i := i) (j := j) with
      h | ⟨hne, h01, hv⟩ | ⟨hne, h01, hadj, hv⟩ | ⟨hne, h01, hneg, hv⟩
    · rcases aPro_values_p36 (k := k) (p := p') (a1 := a1') (a2 := a2') (i := i)
        (j := j) with h' | ⟨hne', -, -⟩ | ⟨hne', -, -⟩ | ⟨hne', -, -⟩
      · rw [h.2, h'.2]
      · exact absurd h.1 hne'
      · exact absurd h.1 hne'
      · exact absurd h.1 hne'
    · rcases aPro_values_p36 (k := k) (p := p') (a1 := a1') (a2 := a2') (i := i)
        (j := j) with h' | ⟨hne', h01', hv'⟩ | ⟨hne', h01', hadj', hv'⟩ |
        ⟨hne', h01', hneg', hv'⟩
      · exact absurd h'.1 hne
      · rw [hv, hv']; exact hle_p
      · exact absurd h01 h01'
      · exact absurd h01 h01'
    · rcases aPro_values_p36 (k := k) (p := p') (a1 := a1') (a2 := a2') (i := i)
        (j := j) with h' | ⟨hne', h01', hv'⟩ | ⟨hne', h01', hadj', hv'⟩ |
        ⟨hne', h01', hneg', hv'⟩
      · exact absurd h'.1 hne
      · exact absurd h01' h01
      · rw [hv, hv']; exact hle_a1
      · exact absurd hadj hneg'
    · rcases aPro_values_p36 (k := k) (p := p') (a1 := a1') (a2 := a2') (i := i)
        (j := j) with h' | ⟨hne', h01', hv'⟩ | ⟨hne', h01', hadj', hv'⟩ |
        ⟨hne', h01', hneg', hv'⟩
      · exact absurd h'.1 hne
      · exact absurd h01' h01
      · exact absurd hadj' hneg
      · rw [hv, hv']; exact hle_a2
  · intro i j
    exact ⟨aPro_shift_p36 i j, aPro_shift_p36 i j⟩
  · intro i hi j hj hne
    have hik : i < k := by have := Set.mem_Iic.mp hi; omega
    have hjk : j < k := by have := Set.mem_Iic.mp hj; omega
    rcases aPro_values_p36 (k := k) (p := p) (a1 := a1) (a2 := a2) (i := i) (j := j) with
      h | ⟨-, -, hv⟩ | ⟨-, -, -, hv⟩ | ⟨-, -, -, hv⟩
    · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk] at h; exact absurd h.1 hne
    · rw [hv]; exact hge_p
    · rw [hv]; exact hge_a1
    · rw [hv]; exact hge_a2
  · intro i _
    refine ⟨aPro_diag_p36 i, ?_⟩
    rcases aPro_fi_p36 (k := k) (p' := p') (a1' := a1') (a2' := a2') hk1 i with hv | hv
    · rw [hv]; exact hbound.1
    · rw [hv]; exact hbound.2
  · intro i j hj
    exact absurd hj (by simp)

theorem SCS_3_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)) :
    triStable_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 3 := by rw [hs]; rfl
  have ha : s.a = csAdj 3 2 (2 * h0) := by rw [hs]; rfl
  have hb : s.b = csAdj 3 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 3 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    triStable_csAdj_succ_p36 (a2 := 2 * h0) (b2 := 6)
      (by rw [h0]; norm_num) (by rw [h0]; norm_num)

/-- HOL `ROW_IN_BALL_ANNULUS_3` (XWITCCN.hl:1303) as a lemma: the
`fun th -> ...` tactic proves `vv th IN ball_annulus` from `IMAGE vv (:num)
SUBSET ball_annulus`. -/
theorem ROW_IN_BALL_ANNULUS_3 (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
    (th : ℕ) : vv th ∈ ballAnnulus :=
  hsub (Set.mem_range_self th)

/-- HOL `INEQUALITY_A_B_SCS_TAC_30` (XWITCCN.hl:1315) as a lemma: the
a/b bound conjunct of `BBsV39 s vv` in `change_type_v3` form. -/
theorem INEQUALITY_A_B_SCS_TAC_30 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) :
    change_type_v3 s.a (i, j) ≤ dist (vv i) (vv j) ∧
      dist (vv i) (vv j) ≤ change_type_v3 s.b (i, j) :=
  hBB.2.2.1 i j

/-- HOL `INEQUALITY_A_B_SCS_TAC_3` (XWITCCN.hl:1322): the case machine
`i = 1 ∨ i = 2 ∨ i = 0` collapses to the same bound conjunct. -/
theorem INEQUALITY_A_B_SCS_TAC_3 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) :
    change_type_v3 s.a (i, j) ≤ dist (vv i) (vv j) ∧
      dist (vv i) (vv j) ≤ change_type_v3 s.b (i, j) :=
  INEQUALITY_A_B_SCS_TAC_30 s vv hBB i j

/-- HOL `IN_NOT_EMPTY_CASE_3` (XWITCCN.hl:1335).
FIDELITY-FIX 2026-09-17: restated over the CONDITION2-free `B_SY1_nc2_p36`
(HOL body XWITCCN.hl:1344-1346 has no `CONDITION2_SY v`); now PROVED. -/
theorem IN_NOT_EMPTY_CASE_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 3) :
    flattenRow_p23 vv 3 ∈ B_SY1_nc2_p36
      (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) := by
  have hper : Periodic vv 3 := by rw [← hk]; exact hBB.2.1
  have hsa : s.a = csAdj 3 2 (2 * h0) := by rw [hs]; rfl
  have hsb : s.b = csAdj 3 (2 * h0) 6 := by rw [hs]; rfl
  refine ⟨cycRow_p23 vv 3, ⟨?_, ?_⟩, rfl⟩
  · intro i
    show vv (((i : ℕ) + 1) % 3) ∈ ballAnnulus
    rw [periodic_mod_eq_p23 hper ((i : ℕ) + 1)]
    exact hBB.1 (Set.mem_range_self ((i : ℕ) + 1))
  · intro i j
    obtain ⟨hc1, hc2⟩ := hBB.2.2.1 ((i : ℕ) + 1) ((j : ℕ) + 1)
    rw [hsa, csAdj_mod_p36 3 2 (2 * h0) ((i : ℕ) + 1) ((j : ℕ) + 1)] at hc1
    rw [hsb, csAdj_mod_p36 3 (2 * h0) 6 ((i : ℕ) + 1) ((j : ℕ) + 1)] at hc2
    rw [dist_eq_norm] at hc1 hc2
    simp only [change_type_v3]
    rw [hsa, csAdj_mod_p36 3 2 (2 * h0) ((i : ℕ) + 1) ((j : ℕ) + 1), hsb,
      csAdj_mod_p36 3 (2 * h0) 6 ((i : ℕ) + 1) ((j : ℕ) + 1)]
    simp only [cycRow_p23]
    rw [periodic_mod_eq_p23 hper ((i : ℕ) + 1), periodic_mod_eq_p23 hper ((j : ℕ) + 1)]
    exact ⟨hc1, hc2⟩

/-- HOL `NOT_EMPTY_CASE_3` (XWITCCN.hl:1383).
FIDELITY-FIX 2026-09-17: restated over the CONDITION2-free `B_SY1_nc2_p36`
(HOL body XWITCCN.hl:1383-1384). -/
theorem NOT_EMPTY_CASE_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 3) :
    B_SY1_nc2_p36
      (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 3, IN_NOT_EMPTY_CASE_3 s vv hs hBB hk⟩ :
      (B_SY1_nc2_p36
        (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `SCS_A_B__EQ_MOD_3` (XWITCCN.hl:1408). -/
theorem SCS_A_B__EQ_MOD_3 (s : ScsV39)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 3) (j % 3) ∧ s.b i j = s.b (i % 3) (j % 3) := by
  subst hs
  exact ⟨csAdj_mod_p36 3 2 (2 * h0) i j, csAdj_mod_p36 3 (2 * h0) 6 i j⟩

/-- HOL `VV_IN_BALL_ANNULUS_TAC_3` (XWITCCN.hl:1430) as a lemma. -/
theorem VV_IN_BALL_ANNULUS_TAC_3 (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
    (i : ℕ) : vv i ∈ ballAnnulus :=
  hsub (Set.mem_range_self i)

/-- HOL `PROVE_INEQUALITY_TAC_30` (XWITCCN.hl:1436) as a lemma: the a/b
bound conjunct of `BBsV39 s vv` (raw table form). -/
theorem PROVE_INEQUALITY_TAC_30 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `PROVE_INEQUALITY_TAC_3` (XWITCCN.hl:1460): the `j MOD 3` case
machine collapses to the same bound conjunct. -/
theorem PROVE_INEQUALITY_TAC_3 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  PROVE_INEQUALITY_TAC_30 s vv hBB i j

/-! ### Annulus-norm/collinearity kit for the k = 3 case machine (a pair of
annulus points at table distance `2..2*h0` is never collinear with `0`). -/

private theorem ballAnnulus_norm_p36 {x : V3} (hx : x ∈ ballAnnulus) :
    (2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * h0 := by
  unfold ballAnnulus at hx
  obtain ⟨hcb, hnb⟩ := hx
  have h1 : dist x (0 : V3) ≤ 2 * h0 := hcb
  have h2 : ¬ dist x (0 : V3) < 2 := fun hd => hnb (Metric.mem_ball.mpr hd)
  rw [dist_zero_right] at h1 h2
  exact ⟨le_of_not_gt h2, h1⟩

private theorem notCollinear_annulus_pair_p36 {p q : V3} (hp : p ∈ ballAnnulus)
    (hq : q ∈ ballAnnulus) (hlo : (2 : ℝ) ≤ dist p q) (hhi : dist p q ≤ 2 * h0) :
    ¬ Collinear ℝ ({0, p, q} : Set V3) := by
  intro hcol
  obtain ⟨p0, w, hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨r0, hr0⟩ := hw 0 (by simp)
  obtain ⟨r1, hr1⟩ := hw p (by simp)
  obtain ⟨r2, hr2⟩ := hw q (by simp)
  have hp0 : p ≠ 0 := fun he => ballAnnulus_ne_0_p23 _ hp he
  simp only [vadd_eq_add] at hr0 hr1 hr2
  have hp0neg : p0 = -(r0 • w) := by
    have h := eq_neg_of_add_eq_zero_left hr0.symm
    calc p0 = -(-p0) := (neg_neg p0).symm
      _ = -(r0 • w) := by rw [h]
  have hc1 : p = (r1 - r0) • w := by rw [hr1, hp0neg]; module
  have hc2 : q = (r2 - r0) • w := by rw [hr2, hp0neg]; module
  have hc10 : r1 - r0 ≠ 0 := by
    intro he
    rw [hc1, he, zero_smul] at hp0
    exact hp0 rfl
  have hvdef : w = (r1 - r0)⁻¹ • p := by
    rw [hc1, inv_smul_smul₀ hc10]
  have hqeq : q = ((r2 - r0) / (r1 - r0)) • p := by
    rw [hc2, hvdef, smul_smul, div_eq_inv_mul, mul_comm]
  obtain ⟨hplo, hphi⟩ := ballAnnulus_norm_p36 hp
  obtain ⟨hqlo, hqhi⟩ := ballAnnulus_norm_p36 hq
  simp only [h0] at hphi hqhi hhi
  set t := (r2 - r0) / (r1 - r0) with ht
  have hnormq : ‖q‖ = |t| * ‖p‖ := by
    rw [hqeq, norm_smul, Real.norm_eq_abs]
  have hsub : p - t • p = (1 - t) • p := by module
  have hd : dist p q = |1 - t| * ‖p‖ := by
    rw [dist_eq_norm, hqeq, hsub, norm_smul, Real.norm_eq_abs]
  have habst : |t| = t ∨ |t| = -t := by
    rcases le_or_gt 0 t with h | h
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_neg h)
  have habs1 : |1 - t| = 1 - t ∨ |1 - t| = t - 1 := by
    rcases le_or_gt t 1 with h | h
    · exact Or.inl (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)])
    · exact Or.inr (by rw [abs_of_neg (by linarith : (1 : ℝ) - t < 0)]; ring)
  rcases habst with h2 | h2
  · rw [h2] at hnormq
    rcases habs1 with h1 | h1
    · rw [h1] at hd
      have hsum : dist p q + ‖q‖ = ‖p‖ := by rw [hd, hnormq]; ring
      linarith
    · rw [h1] at hd
      have hsum : dist p q + ‖p‖ = ‖q‖ := by rw [hd, hnormq]; ring
      linarith
  · rw [h2] at hnormq
    rcases habs1 with h1 | h1
    · rw [h1] at hd
      have hsum : dist p q = ‖p‖ + ‖q‖ := by rw [hd, hnormq]; ring
      linarith
    · rw [h1] at hd
      have hsum : dist p q + ‖p‖ + ‖q‖ = (0 : ℝ) := by rw [hd, hnormq]; ring
      linarith

/-- `tau3` is cyclically invariant (verbatim twin of LocalAuto12's private
`tau3_cycle`, re-derived here because that lane keeps it `private`). -/
private theorem tau3_cycle_p36 (a b c : V3) : tau3 a b c = tau3 b c a := by
  unfold tau3
  ring

/-- The `B_SY1_p4` flattening map at `m = 3` (verbatim body copy of the
anonymous lambda in `LocalAuto4.B_SY1_p4`'s image). -/
private def bFlat3_p36 (v : Fin 3 → V3) : FinVec 3 3 :=
  fun i : Fin (3 * 3) =>
    (v ⟨(i : ℕ) / 3, (Nat.div_lt_iff_lt_mul (k := 3) (by norm_num)).mpr i.isLt⟩ :
          Fin 3 → ℝ) ⟨(i : ℕ) % 3, Nat.mod_lt (i : ℕ) (by norm_num : 0 < 3)⟩

private theorem rowSy_bFlat3_p36 (v : Fin 3 → V3) (i : Fin 3) :
    rowSy_p23 (bFlat3_p36 v) i = v i := by
  have hv : vecmats_p4 (bFlat3_p36 v) ⟨(i : ℕ), i.isLt⟩ = (v i : Fin 3 → ℝ) := by
    funext k
    simp only [vecmats_p4, bFlat3_p36]
    have hX : (finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) = (i : ℕ) * 3 + (k : ℕ) :=
      finProdEquiv_val _ _
    have hlt : (finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) < 3 * 3 := by rw [hX]; omega
    have hdiv : (finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) / 3 = (i : ℕ) := by
      rw [hX]; omega
    have hmod : (finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) % 3 = (k : ℕ) := by
      rw [hX]; omega
    have eA : (⟨(finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) / 3,
        Nat.div_lt_iff_lt_mul (k := 3) (by norm_num) |>.mpr hlt⟩ : Fin 3) = i :=
      Fin.ext hdiv
    have eB : (⟨(finProdEquiv 3 3 (⟨(i : ℕ), i.isLt⟩, k) : ℕ) % 3,
        Nat.mod_lt _ (by norm_num : (0 : ℕ) < 3)⟩ : Fin 3) = k :=
      Fin.ext hmod
    rw [eA, eB]
  rw [rowSy_p23, dif_pos i.isLt, vecmatsV3_p4, hv, WithLp.toLp_ofLp]

/-- HOL `IN_NOT_EMPTY_B1_SY_3` (XWITCCN.hl:1470): the row-decoding converse.
The HOL hypothesis `!i. vv i = if i MOD k = 0 then row 3 v else if ...`
is carried as `Periodic vv 3` plus the body conditions on `cycRow_p23 vv 3`
(LocalAuto24 rendering). -/
theorem IN_NOT_EMPTY_B1_SY_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hk : s.k = 3) (hper : Periodic vv 3)
    (hball : ∀ i : Fin 3, cycRow_p23 vv 3 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 3)) :
    BBsV39 s vv := by
  subst hs
  have hdisj : (mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0))
      (csAdj 3 (2 * h0) 6)).k ≤ 3 := by
    simp only [mkUnadornedV39]; exact le_refl 3
  refine ⟨?_, hper, ?_, Or.inl hdisj⟩
  · rintro _ ⟨n, rfl⟩
    rw [← periodic_mod_eq_p23 hper n]
    have hrow : cycRow_p23 vv 3 ⟨(n % 3 + 2) % 3, by omega⟩ = vv (n % 3) := by
      show vv ((((n % 3 + 2) % 3 + 1) % 3 : ℕ)) = vv (n % 3)
      rw [show (((n % 3 + 2) % 3 + 1) % 3 : ℕ) = n % 3 by omega]
    rw [← hrow]
    exact hball ⟨(n % 3 + 2) % 3, by omega⟩
  · intro i j
    have e1 : (((i % 3 + 2) % 3 + 1) % 3 : ℕ) = i % 3 := by omega
    have e2 : (((j % 3 + 2) % 3 + 1) % 3 : ℕ) = j % 3 := by omega
    have hi3 : (i % 3 + 2) % 3 < 3 := by omega
    have hj3 : (j % 3 + 2) % 3 < 3 := by omega
    obtain ⟨hc1, hc2⟩ := hC1 ⟨(i % 3 + 2) % 3, hi3⟩ ⟨(j % 3 + 2) % 3, hj3⟩
    simp only [change_type_v3] at hc1 hc2
    have hri : cycRow_p23 vv 3 ⟨(i % 3 + 2) % 3, hi3⟩ = vv (i % 3) := by
      show vv ((((i % 3 + 2) % 3 + 1) % 3 : ℕ)) = vv (i % 3)
      rw [e1]
    have hqi : cycRow_p23 vv 3 ⟨(j % 3 + 2) % 3, hj3⟩ = vv (j % 3) := by
      show vv ((((j % 3 + 2) % 3 + 1) % 3 : ℕ)) = vv (j % 3)
      rw [e2]
    rw [hri, hqi] at hc1 hc2
    rw [← periodic_mod_eq_p23 hper i, ← periodic_mod_eq_p23 hper j, dist_eq_norm]
    have hL : csAdj 3 2 (2 * h0) ((i % 3 + 2) % 3 + 1) ((j % 3 + 2) % 3 + 1)
        = csAdj 3 2 (2 * h0) (i % 3) (j % 3) := by
      rw [csAdj_mod_p36 3 2 (2 * h0), e1, e2]
    have hR : csAdj 3 (2 * h0) 6 ((i % 3 + 2) % 3 + 1) ((j % 3 + 2) % 3 + 1)
        = csAdj 3 (2 * h0) 6 (i % 3) (j % 3) := by
      rw [csAdj_mod_p36 3 (2 * h0) 6, e1, e2]
    simp only [mkUnadornedV39] at hc1 hc2
    rw [hL] at hc1
    rw [hR] at hc2
    refine ⟨?_, ?_⟩
    · simp only [mkUnadornedV39]
      rw [csAdj_mod_p36 3 2 (2 * h0) i j]
      exact hc1
    · simp only [mkUnadornedV39]
      rw [csAdj_mod_p36 3 (2 * h0) 6 i j]
      exact hc2

/-- HOL `TRI_STABLE_K_EQ_3` (XWITCCN.hl:1554). -/
theorem TRI_STABLE_K_EQ_3 {k : ℕ} {a b : ℕ → ℕ → ℝ} {J : Set (Set ℕ)}
    (ht : triStable_p23 k 0 (Set.Iic (k - 1)) a b J (fun i => (1 + i) % k)) :
    k = 3 ∧ 2 < k :=
  ⟨ht.2.1, by have := ht.2.1; omega⟩

/-- HOL `POINT_IN_BBS_IS_NOT_0_3` (XWITCCN.hl:1563). -/
theorem POINT_IN_BBS_IS_NOT_0_3 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv) :
    ¬(vv 1 = 0) ∧ ¬(vv 2 = 0) ∧ ¬(vv 0 = 0) :=
  ⟨fun h1 => ballAnnulus_ne_0_p23 _ (hBB.1 (Set.mem_range_self 1)) h1,
   fun h2 => ballAnnulus_ne_0_p23 _ (hBB.1 (Set.mem_range_self 2)) h2,
   fun h0 => ballAnnulus_ne_0_p23 _ (hBB.1 (Set.mem_range_self 0)) h0⟩

/-- HOL `NOT_COLLINEAR_BBs_CASE_3` (XWITCCN.hl:1618). -/
theorem NOT_COLLINEAR_BBs_CASE_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hBB : BBsV39 s vv) :
    ¬Collinear ℝ {0, vv 1, vv 2} ∧ ¬Collinear ℝ {0, vv 1, vv 0} ∧
      ¬Collinear ℝ {0, vv 2, vv 0} := by
  subst hs
  have hb := hBB.2.2.1
  simp only [mkUnadornedV39, csAdj] at hb
  exact ⟨
    notCollinear_annulus_pair_p36 (hBB.1 (Set.mem_range_self 1))
      (hBB.1 (Set.mem_range_self 2)) (hb 1 2).1 (hb 1 2).2,
    notCollinear_annulus_pair_p36 (hBB.1 (Set.mem_range_self 1))
      (hBB.1 (Set.mem_range_self 0)) (hb 1 0).1 (hb 1 0).2,
    notCollinear_annulus_pair_p36 (hBB.1 (Set.mem_range_self 2))
      (hBB.1 (Set.mem_range_self 0)) (hb 2 0).1 (hb 2 0).2⟩

/-- HOL `IN_B_SY1_COLLINEAR_CASE_3` (XWITCCN.hl:2027).
FIDELITY-FIX 2026-09-17: restated over the CONDITION2-free `B_SY1_nc2_p36`
(HOL body XWITCCN.hl:2033-2035); the proof is unchanged (it reads only the
ball-annulus and CONDITION1 conjuncts). -/
theorem IN_B_SY1_COLLINEAR_CASE_3 (s : ScsV39)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hk : s.k = 3) :
    ∀ l ∈ B_SY1_nc2_p36
      (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)),
      ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 1} ∧
      ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 2} ∧
      ¬Collinear ℝ {0, rowSy_p23 l 1, rowSy_p23 l 2} := by
  subst hs
  intro l hl
  simp only [B_SY1_nc2_p36, Set.mem_image, Set.mem_setOf_eq] at hl
  obtain ⟨v, ⟨hvball, hvC1⟩, hvfl⟩ := hl
  subst hvfl
  have b0 := hvball ⟨0, by norm_num⟩
  have b1 := hvball ⟨1, by norm_num⟩
  have b2 := hvball ⟨2, by norm_num⟩
  have h01 := hvC1 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have h02 := hvC1 ⟨0, by norm_num⟩ ⟨2, by norm_num⟩
  have h12 := hvC1 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
  simp only [change_type_v3, mkUnadornedV39, csAdj] at h01 h02 h12
  have d01 : (2 : ℝ) ≤ dist (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩) ∧
      dist (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩) ≤ 2 * h0 :=
    ⟨by rw [dist_eq_norm]; exact h01.1, by rw [dist_eq_norm]; exact h01.2⟩
  have d02 : (2 : ℝ) ≤ dist (v ⟨0, by norm_num⟩) (v ⟨2, by norm_num⟩) ∧
      dist (v ⟨0, by norm_num⟩) (v ⟨2, by norm_num⟩) ≤ 2 * h0 :=
    ⟨by rw [dist_eq_norm]; exact h02.1, by rw [dist_eq_norm]; exact h02.2⟩
  have d12 : (2 : ℝ) ≤ dist (v ⟨1, by norm_num⟩) (v ⟨2, by norm_num⟩) ∧
      dist (v ⟨1, by norm_num⟩) (v ⟨2, by norm_num⟩) ≤ 2 * h0 :=
    ⟨by rw [dist_eq_norm]; exact h12.1, by rw [dist_eq_norm]; exact h12.2⟩
  refine ⟨?_, ?_, ?_⟩
  · show ¬Collinear ℝ ({0, rowSy_p23 (bFlat3_p36 v) (0 : ℕ),
      rowSy_p23 (bFlat3_p36 v) (1 : ℕ)} : Set V3)
    rw [rowSy_bFlat3_p36 v ⟨0, by norm_num⟩, rowSy_bFlat3_p36 v ⟨1, by norm_num⟩]
    exact notCollinear_annulus_pair_p36 b0 b1 d01.1 d01.2
  · show ¬Collinear ℝ ({0, rowSy_p23 (bFlat3_p36 v) (0 : ℕ),
      rowSy_p23 (bFlat3_p36 v) (2 : ℕ)} : Set V3)
    rw [rowSy_bFlat3_p36 v ⟨0, by norm_num⟩, rowSy_bFlat3_p36 v ⟨2, by norm_num⟩]
    exact notCollinear_annulus_pair_p36 b0 b2 d02.1 d02.2
  · show ¬Collinear ℝ ({0, rowSy_p23 (bFlat3_p36 v) (1 : ℕ),
      rowSy_p23 (bFlat3_p36 v) (2 : ℕ)} : Set V3)
    rw [rowSy_bFlat3_p36 v ⟨1, by norm_num⟩, rowSy_bFlat3_p36 v ⟨2, by norm_num⟩]
    exact notCollinear_annulus_pair_p36 b1 b2 d12.1 d12.2

/-- HOL `HDPLYGY_CASE_3` (XWITCCN.hl:2098): the `B_SY1` minimiser.
FIDELITY-FIX 2026-09-17: restated over the CONDITION2-free `B_SY1_nc2_p36`
(HOL body XWITCCN.hl:2101-2116). -/
theorem HDPLYGY_CASE_3 (k : ℕ) (a b : ℕ → ℕ → ℝ) (J : Set (Set ℕ))
    (ht : triStable_p23 k 0 (Set.Iic (k - 1)) a b J (fun i => (1 + i) % k))
    (hk : k = 3) (h2k : 2 < k)
    (hne : B_SY1_nc2_p36 (fun (i j : Fin k) => a ((i : ℕ) + 1) ((j : ℕ) + 1))
      (fun (i j : Fin k) => b ((i : ℕ) + 1) ((j : ℕ) + 1)) ≠ ∅)
    (hcol : ∀ l ∈ B_SY1_nc2_p36 (fun (i j : Fin k) => a ((i : ℕ) + 1) ((j : ℕ) + 1))
      (fun (i j : Fin k) => b ((i : ℕ) + 1) ((j : ℕ) + 1)),
      ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 1} ∧
      ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 2} ∧
      ¬Collinear ℝ {0, rowSy_p23 l 1, rowSy_p23 l 2}) :
    ∃ x ∈ B_SY1_nc2_p36 (fun (i j : Fin k) => a ((i : ℕ) + 1) ((j : ℕ) + 1))
      (fun (i j : Fin k) => b ((i : ℕ) + 1) ((j : ℕ) + 1)),
      ∀ y ∈ B_SY1_nc2_p36 (fun (i j : Fin k) => a ((i : ℕ) + 1) ((j : ℕ) + 1))
        (fun (i j : Fin k) => b ((i : ℕ) + 1) ((j : ℕ) + 1)),
        tau3 (rowSy_p23 x 0) (rowSy_p23 x 1) (rowSy_p23 x 2) ≤
          tau3 (rowSy_p23 y 0) (rowSy_p23 y 1) (rowSy_p23 y 2) := by
  sorry
  -- DISCHARGES: HOL HDPLYGY.hdplygy (XWITCCN.hl:2098) — the tau3-minimiser
  -- existence over the finite-rendered body set; NEEDS the HDPLYGY kit
  -- (scripts/local/HDPLYGY.hl:1831): `CONTINUOUS_ON_TAU_STAR` (tau_star
  -- continuous on B_SY1) + `MINIMUM_IN_B_SY` (minimiser existence); both
  -- are untouched analysis giants (no bridge input from AzimBridge).

/-- HOL `TAUSTAR_EQ_TAU_STAR_3` (XWITCCN.hl:2283): at `k = 3` the taustar is
the plain `tau3` of rows 1, 2, 0. -/
theorem TAUSTAR_EQ_TAU_STAR_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hBB : BBsV39 s vv) :
    taustarV39 s vv = tau3 (vv 1) (vv 2) (vv 0) := by
  have hk : s.k = 3 := by rw [hs]; rfl
  have hd : s.d = dTame 3 := by rw [hs]; rfl
  have hJ : s.J = fun _ _ => False := by rw [hs]; rfl
  unfold taustarV39
  rw [hk, if_pos (le_refl 3), dsv_J_empty s vv hJ, hd]
  have hd3 : dTame 3 = 0 := by unfold dTame; rfl
  rw [hd3, sub_zero]
  exact tau3_cycle_p36 (vv 0) (vv 1) (vv 2)

/-- HOL `XWITCCN_CASE_3` (XWITCCN.hl:2322). -/
theorem XWITCCN_CASE_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 3) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer: the generic `isScsV39`-level case (XwitccnKernel) is
  -- stronger than the concrete-table statement.
  apply XWITCCN_CASE_3_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 2: the k = 4 system `4I1` (XWITCCN.hl:2429-3231) -/

/-- HOL `PROVE_V_SY_EQ_TAC` (XWITCCN.hl:2446) as a lemma: the `V_SY` image
equality of the `V_E_FF` conjunct at k = 4. -/
theorem PROVE_V_SY_EQ_TAC (vv : ℕ → V3) (hper : Periodic vv 4) :
    V_SY_p4 (cycRow_p23 vv 4) = Set.range vv :=
  vSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_E_SY_EQ_TAC` (XWITCCN.hl:2456) as a lemma: the `E_SY` image
equality at k = 4. -/
theorem PROVE_E_SY_EQ_TAC (vv : ℕ → V3) (hper : Periodic vv 4) :
    E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) :=
  eSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_EQ_V_SY_TAC_4` (XWITCCN.hl:2464) as a lemma: the inverse
`range vv = V_SY` form. -/
theorem PROVE_EQ_V_SY_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4) :
    Set.range vv = V_SY_p4 (cycRow_p23 vv 4) :=
  (vSy_eq_range_p36 (by norm_num) hper).symm

/-- HOL `PROVE_F_SY_EQ_TAC` (XWITCCN.hl:2474) as a lemma: the `F_SY` image
equality at k = 4. -/
theorem PROVE_F_SY_EQ_TAC (vv : ℕ → V3) (hper : Periodic vv 4) :
    F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) :=
  fSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROOF_E_EQ_IMAGE_4` (XWITCCN.hl:2481) as a lemma. -/
theorem PROOF_E_EQ_IMAGE_4 (vv : ℕ → V3) (hper : Periodic vv 4) (x : Set V3)
    (hx : x ∈ E_SY_p4 (cycRow_p23 vv 4)) :
    x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)}) := by
  rw [eSy_eq_range_p36 (by norm_num) hper] at hx
  exact hx

/-- HOL `V_E_FF_CASE_4` (XWITCCN.hl:2496): the three image equalities of the
`BBsV39` fan conjunct (proved; periodicity comes from `BBsV39` itself). -/
theorem V_E_FF_CASE_4 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 4 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_BALL_ANNULUS_ROW_TAC_4` (XWITCCN.hl:2631) as a lemma: row `i` of
the k = 4 cyclic matrix lies in the annulus. -/
theorem IN_BALL_ANNULUS_ROW_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4)
    (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 4) :
    cycRow_p23 vv 4 i ∈ ballAnnulus := by
  have h : cycRow_p23 vv 4 i = vv ((i : ℕ) + 1) := periodic_mod_eq_p23 hper _
  rw [h]
  exact hsub (Set.mem_range_self ((i : ℕ) + 1))

/-- HOL `INEQUALITY_PROOF_TAC40` (XWITCCN.hl:2645) as a lemma: the a/b bound
conjunct (one residue case). -/
theorem INEQUALITY_PROOF_TAC40 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `INEQUALITY_PROOF_TAC4` (XWITCCN.hl:2657): the `j MOD 4` case
machine. -/
theorem INEQUALITY_PROOF_TAC4 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  INEQUALITY_PROOF_TAC40 s vv hBB i j

/-- HOL `IN_NOT_EMPTY_CASE_4` (XWITCCN.hl:2671). -/
theorem IN_NOT_EMPTY_CASE_4 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    flattenRow_p23 vv 4 ∈ B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3, AzimBridge): generic core `inNotEmpty_core_p36`.
  -- The former family blocker (registry `ConvexLocalFan` vs `convexLocalFan_p4`
  -- def-bridge, azimCycle_p4 vs sigmaFan) is Section 0.6; CONDITION1 needs no
  -- cs_adj ladder — it reads the `BBsV39` a/b conjunct at the periodic rows.

/-- HOL `NOT_EMPTY_CASE_4` (XWITCCN.hl:2737). -/
theorem NOT_EMPTY_CASE_4 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 4, IN_NOT_EMPTY_CASE_4 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_4` (XWITCCN.hl:2763). The HOL record equation
`stable_sy ((scs_k_v39 s),(scs_d_v39 s),(0..scs_k_v39 s - 1), change_type_v3
(scs_a_v39 s), ..., (\i. (1+i) MOD k)) = s1` is carried as
`s1 = scsToStableSyD_p36 s` (the change_type bookkeeping collapses to the
kit fields, cf. `change_type_v2_eq`).

FIDELITY-FIX 2026-09-17: the HOL record's `d` slot is `scs_d_v39 s`
(XWITCCN.hl:2772); the earlier rendering `s1 = scsToStableSy_p23 s` fixed
`d := 0`, contradicting `taustar_v39`'s `dsv_v39` subtraction of
`d_tame 4 = 0.206`.  Statement corrected (not weakened: `taustar_v39` and
`tau_star` now subtract the same quantity, as in HOL) and PROVED. -/
theorem TAUSTAR_EQ_TAU_STAR_4 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 4 3)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_4 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `VV_IN_BALL_ANNULUS_TAC_4` (XWITCCN.hl:2836) as a lemma. -/
theorem VV_IN_BALL_ANNULUS_TAC_4 (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
    (i : ℕ) : vv i ∈ ballAnnulus :=
  hsub (Set.mem_range_self i)

/-- HOL `SCS_A_B__EQ_MOD_4` (XWITCCN.hl:2848). -/
theorem SCS_A_B__EQ_MOD_4 (s : ScsV39)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4) := by
  subst hs
  exact ⟨csAdj_mod_p36 4 2 (2 * h0) i j, csAdj_mod_p36 4 (2 * h0) 6 i j⟩

/-- HOL `PROVE_INEQUALITY_TAC_40` (XWITCCN.hl:2868) as a lemma. -/
theorem PROVE_INEQUALITY_TAC_40 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `PROVE_INEQUALITY_TAC_4` (XWITCCN.hl:2893): the `j MOD 4` case
machine. -/
theorem PROVE_INEQUALITY_TAC_4 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  PROVE_INEQUALITY_TAC_40 s vv hBB i j

/-- HOL `V_SY_EQ_IMAGE_VV_TAC4` (XWITCCN.hl:2905) as a lemma: `V_SY`
membership by witness (the `fun th -> EXISTS_TAC th` tactic). -/
theorem V_SY_EQ_IMAGE_VV_TAC4 (vv : ℕ → V3) (hper : Periodic vv 4) (x : V3)
    (hx : x ∈ Set.range vv) : x ∈ V_SY_p4 (cycRow_p23 vv 4) := by
  rw [vSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `PROVE_E_SY_EQ_MOD_TAC_4` (XWITCCN.hl:2913) as a lemma: edge
membership by witness index. -/
theorem PROVE_E_SY_EQ_MOD_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 4) := by
  obtain ⟨j, hj1, hj2⟩ := cycRow_shift_p36 (by norm_num) hper i
  exact ⟨j, Set.mem_univ j, by simp only; rw [hj1, hj2]⟩

/-- HOL `PROVE_E_SY_EQ_IMAGE_VV_4` (XWITCCN.hl:2921) as a lemma. -/
theorem PROVE_E_SY_EQ_IMAGE_VV_4 (vv : ℕ → V3) (hper : Periodic vv 4) (x : Set V3)
    (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})) :
    x ∈ E_SY_p4 (cycRow_p23 vv 4) := by
  rw [eSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `PROOF_E_EQ_TAC_4` (XWITCCN.hl:2933) as a lemma: edge membership by
witness (`fun th -> EXISTS_TAC th`). -/
theorem PROOF_E_EQ_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 4) :=
  PROVE_E_SY_EQ_MOD_TAC_4 vv hper i

/-- HOL `IN_NOT_EMPTY_B1_SY_4` (XWITCCN.hl:2941): row-decoding converse. -/
theorem IN_NOT_EMPTY_B1_SY_4 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hk : s.k = 4) (hper : Periodic vv 4)
    (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 4))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_4 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3, AzimBridge): generic core `inB1_core_p36` — the
  -- fan conjunct lifts `CONDITION2_SY_p4` through
  -- `ConvexLocalFan_of_convexLocalFan_p4_p36` (Section 0.6); the table
  -- residue-periodicity hypothesis is `SCS_A_B__EQ_MOD_4`.

/-- HOL `XWITCCN_CASE_4` (XWITCCN.hl:3118). -/
theorem XWITCCN_CASE_4 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 4) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer: the generic `isScsV39`-level case (XwitccnKernel) is
  -- stronger than the concrete-table statement.
  apply XWITCCN_CASE_4_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 3: the k = 5 system `5I1` (XWITCCN.hl:3232-4071) -/

/-- HOL `EQUALITY_V_SY_TAC_5` (XWITCCN.hl:3247) as a lemma. -/
theorem EQUALITY_V_SY_TAC_5 (vv : ℕ → V3) (hper : Periodic vv 5) :
    V_SY_p4 (cycRow_p23 vv 5) = Set.range vv :=
  vSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_V_SY_EQ_5_TAC` (XWITCCN.hl:3258) as a lemma. -/
theorem PROVE_V_SY_EQ_5_TAC (vv : ℕ → V3) (hper : Periodic vv 5) :
    V_SY_p4 (cycRow_p23 vv 5) = Set.range vv :=
  vSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_E_SY_EQ_5_TAC` (XWITCCN.hl:3266) as a lemma. -/
theorem PROVE_E_SY_EQ_5_TAC (vv : ℕ → V3) (hper : Periodic vv 5) :
    E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) :=
  eSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_E_SY_EQ_INV_5_TAC` (XWITCCN.hl:3290, shadowing the :3279
copy) as a lemma: the inverse `range = E_SY` form. -/
theorem PROVE_E_SY_EQ_INV_5_TAC (vv : ℕ → V3) (hper : Periodic vv 5) :
    Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 5) :=
  (eSy_eq_range_p36 (by norm_num) hper).symm

/-- HOL `V_E_FF_CASE_5` (XWITCCN.hl:3306) — proved. -/
theorem V_E_FF_CASE_5 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 5 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_BALL_ANNUUS_TAC_5` (XWITCCN.hl:3434) as a lemma. -/
theorem IN_BALL_ANNUUS_TAC_5 (vv : ℕ → V3) (hper : Periodic vv 5)
    (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 5) :
    cycRow_p23 vv 5 i ∈ ballAnnulus := by
  have h : cycRow_p23 vv 5 i = vv ((i : ℕ) + 1) := periodic_mod_eq_p23 hper _
  rw [h]
  exact hsub (Set.mem_range_self ((i : ℕ) + 1))

/-- HOL `INEQUALITY_A_B_TAC_50` (XWITCCN.hl:3448) as a lemma. -/
theorem INEQUALITY_A_B_TAC_50 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `INEQUALITY_A_B_TAC_5` (XWITCCN.hl:3461): the `j MOD 5` case
machine. -/
theorem INEQUALITY_A_B_TAC_5 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  INEQUALITY_A_B_TAC_50 s vv hBB i j

/-- HOL `IN_NOT_EMPTY_CASE_5` (XWITCCN.hl:3476). -/
theorem IN_NOT_EMPTY_CASE_5 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    flattenRow_p23 vv 5 ∈ B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 5 (annulus rows,
  -- CONDITION1 from the BBsV39 a/b conjunct, CONDITION2 via Section 0.6).

/-- HOL `NOT_EMPTY_CASE_5` (XWITCCN.hl:3543). -/
theorem NOT_EMPTY_CASE_5 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 5, IN_NOT_EMPTY_CASE_5 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_5` (XWITCCN.hl:3577).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:3586); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_5 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 5 3)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_5 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `VV_IN_BALL_ANNULUS_TAC_5` (XWITCCN.hl:3654) as a lemma. -/
theorem VV_IN_BALL_ANNULUS_TAC_5 (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
    (i : ℕ) : vv i ∈ ballAnnulus :=
  hsub (Set.mem_range_self i)

/-- HOL `SCS_A_B__EQ_MOD_5` (XWITCCN.hl:3636). -/
theorem SCS_A_B__EQ_MOD_5 (s : ScsV39)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5) := by
  subst hs
  exact ⟨csAdj_mod_p36 5 2 (2 * h0) i j, csAdj_mod_p36 5 (2 * h0) 6 i j⟩

/-- HOL `PROVE_INEQUALITY_TAC_50` (XWITCCN.hl:3661) as a lemma. -/
theorem PROVE_INEQUALITY_TAC_50 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `PROVE_INEQUALITY_TAC_5` (XWITCCN.hl:3689): the `j MOD 5` case
machine. -/
theorem PROVE_INEQUALITY_TAC_5 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  PROVE_INEQUALITY_TAC_50 s vv hBB i j

/-- HOL `V_SY_EQ_IMAGE_VV_TAC5` (XWITCCN.hl:3703) as a lemma. -/
theorem V_SY_EQ_IMAGE_VV_TAC5 (vv : ℕ → V3) (hper : Periodic vv 5) (x : V3)
    (hx : x ∈ Set.range vv) : x ∈ V_SY_p4 (cycRow_p23 vv 5) := by
  rw [vSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `PROVE_E_SY_EQ_MOD_TAC_5` (XWITCCN.hl:3713) as a lemma. -/
theorem PROVE_E_SY_EQ_MOD_TAC_5 (vv : ℕ → V3) (hper : Periodic vv 5) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 5) := by
  obtain ⟨j, hj1, hj2⟩ := cycRow_shift_p36 (by norm_num) hper i
  exact ⟨j, Set.mem_univ j, by simp only; rw [hj1, hj2]⟩

/-- HOL `PROOF_E_EQ_TAC_5` (XWITCCN.hl:3725) as a lemma. -/
theorem PROOF_E_EQ_TAC_5 (vv : ℕ → V3) (hper : Periodic vv 5) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 5) :=
  PROVE_E_SY_EQ_MOD_TAC_5 vv hper i

/-- HOL `PROVE_E_SY_EQ_IMAGE_VV_5` (XWITCCN.hl:3734) as a lemma. -/
theorem PROVE_E_SY_EQ_IMAGE_VV_5 (vv : ℕ → V3) (hper : Periodic vv 5) (x : Set V3)
    (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})) :
    x ∈ E_SY_p4 (cycRow_p23 vv 5) := by
  rw [eSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `IN_NOT_EMPTY_B1_SY_5` (XWITCCN.hl:3750): row-decoding converse. -/
theorem IN_NOT_EMPTY_B1_SY_5 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hk : s.k = 5) (hper : Periodic vv 5)
    (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 5))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_5 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 5 (fan conjunct via
  -- Section 0.6; table periodicity `SCS_A_B__EQ_MOD_5`).

/-- HOL `XWITCCN_CASE_5` (XWITCCN.hl:3954). -/
theorem XWITCCN_CASE_5 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 5) :
    BBprimeV39 s ≠ ∅ := by
  apply XWITCCN_CASE_5_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 3.5: the remaining `IS_TRI_STABLE` statements (source lines
471-1270, grouped; each is the k-wise twin of `SCS_3_IS_TRI_STABLE`) -/

/- Numeric yardsticks of the eight concrete tables (h0 = 1.26, cstab = 3.01). -/
private theorem two_le_2h0_p36 : (2 : ℝ) ≤ 2 * h0 := by rw [h0]; norm_num
private theorem twoh0_le_cstab_p36 : 2 * h0 ≤ cstab := by rw [h0, cstab]; norm_num
private theorem twoh0_le_six_p36 : 2 * h0 ≤ 6 := by rw [h0]; norm_num
private theorem two_le_sqrt8_p36 : (2 : ℝ) ≤ Real.sqrt 8 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem sqrt8_le_six_p36 : Real.sqrt 8 ≤ 6 :=
  (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
private theorem sqrt8_le_cstab_p36 : Real.sqrt 8 ≤ cstab := by
  rw [cstab]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
private theorem twoh0_le_sqrt8_p36 : 2 * h0 ≤ Real.sqrt 8 := by
  rw [h0]; exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- HOL `SCS_4_IS_TRI_STABLE` (XWITCCN.hl:471): `4I1` is `stable_system`. -/
theorem SCS_4_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 4 := by rw [hs]; rfl
  have ha : s.a = csAdj 4 2 (2 * h0) := by rw [hs]; rfl
  have hb : s.b = csAdj 4 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 4 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_csAdj_succ_p36 (k := 4) (by norm_num) (by norm_num) (2 * h0) 6
      two_le_2h0_p36 (by rw [h0]; norm_num)

/-- HOL `SCS_5_IS_TRI_STABLE` (XWITCCN.hl:577). -/
theorem SCS_5_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 5 := by rw [hs]; rfl
  have ha : s.a = csAdj 5 2 (2 * h0) := by rw [hs]; rfl
  have hb : s.b = csAdj 5 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 5 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_csAdj_succ_p36 (k := 5) (by norm_num) (by norm_num) (2 * h0) 6
      two_le_2h0_p36 (by rw [h0]; norm_num)

/-- HOL `SCS_6_IS_TRI_STABLE` (XWITCCN.hl:685). -/
theorem SCS_6_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 6 := by rw [hs]; rfl
  have ha : s.a = csAdj 6 2 (2 * h0) := by rw [hs]; rfl
  have hb : s.b = csAdj 6 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 6 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_csAdj_succ_p36 (k := 6) (by norm_num) (by norm_num) (2 * h0) 6
      two_le_2h0_p36 (by rw [h0]; norm_num)

/-- HOL `SCS_4_3_IS_TRI_STABLE` (XWITCCN.hl:797): the `4_3` system. -/
theorem SCS_4_3_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 4 := by rw [hs]; rfl
  have ha : s.a = csAdj 4 2 3 := by rw [hs]; rfl
  have hb : s.b = csAdj 4 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 4 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_csAdj_succ_p36 (k := 4) (by norm_num) (by norm_num) 3 6
      (by norm_num) (by norm_num)

/-- HOL `SCS_5_sqrt8_IS_TRI_STABLE` (XWITCCN.hl:905): the `5_sqrt8` system. -/
theorem SCS_5_sqrt8_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 5 := by rw [hs]; rfl
  have ha : s.a = csAdj 5 2 (Real.sqrt 8) := by rw [hs]; rfl
  have hb : s.b = csAdj 5 (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 5 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_csAdj_succ_p36 (k := 5) (by norm_num) (by norm_num) (Real.sqrt 8) 6
      two_le_sqrt8_p36 sqrt8_le_six_p36

/-- HOL `SCS_4_sqrt8_IS_TRI_STABLE` (XWITCCN.hl:1024): the `4_sqrt8` system
(`a_pro` tables). -/
theorem SCS_4_sqrt8_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 4 := by rw [hs]; rfl
  have ha : s.a = aPro 4 (2 * h0) 2 (Real.sqrt 8) := by rw [hs]; rfl
  have hb : s.b = aPro 4 (Real.sqrt 8) (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 4 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_aPro_succ_p36 (k := 4) (by norm_num) (by norm_num) (2 * h0) 2
      (Real.sqrt 8) (Real.sqrt 8) (2 * h0) 6
      two_le_2h0_p36 twoh0_le_sqrt8_p36 le_rfl two_le_2h0_p36 sqrt8_le_six_p36
      ⟨sqrt8_le_cstab_p36, twoh0_le_cstab_p36⟩ two_le_sqrt8_p36

/-- HOL `SCS_5_pro_cs_IS_TRI_STABLE` (XWITCCN.hl:1147): the `5_pro_cs`
system (`a_pro` tables). -/
theorem SCS_5_pro_cs_IS_TRI_STABLE (s : ScsV39)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6)) :
    stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
      (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
      (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k) := by
  have hk : s.k = 5 := by rw [hs]; rfl
  have ha : s.a = aPro 5 (2 * h0) 2 (2 * h0) := by rw [hs]; rfl
  have hb : s.b = aPro 5 (Real.sqrt 8) (2 * h0) 6 := by rw [hs]; rfl
  have hJ : change_type_v2 s.J 5 = ∅ := by
    rw [hs]; exact change_type_v2_mkUnadorned_p36 _ _ _
  rw [hk, ha, hb, hJ]
  simpa only [change_type_v3] using
    stableSystem_aPro_succ_p36 (k := 5) (by norm_num) (by norm_num) (2 * h0) 2
      (2 * h0) (Real.sqrt 8) (2 * h0) 6
      two_le_2h0_p36 twoh0_le_sqrt8_p36 le_rfl two_le_2h0_p36 twoh0_le_six_p36
      ⟨sqrt8_le_cstab_p36, twoh0_le_cstab_p36⟩ two_le_2h0_p36

/-! ## Section 3.6: the `4_sqrt8`-tail tactic helpers (source lines
7176-7261; new names only — the shadowed copies of `VV_IN_BALL_ANNULUS_TAC_4`,
`PROVE_INEQUALITY_TAC_40/4`, `V_SY_EQ_IMAGE_VV_TAC4`, `PROVE_E_SY_EQ_MOD_TAC_4`,
`PROVE_E_SY_EQ_IMAGE_VV_4`, `PROOF_E_EQ_TAC_4`, `PROVE_V_SY_EQ_TAC`,
`PROVE_E_SY_EQ_TAC` are the lemmas above) -/

/-- HOL `EQ_V_SY_TAC_4` (XWITCCN.hl:7222) as a lemma. -/
theorem EQ_V_SY_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4) :
    Set.range vv = V_SY_p4 (cycRow_p23 vv 4) :=
  (vSy_eq_range_p36 (by norm_num) hper).symm

/-- HOL `PROVE_E_SY_INV_TAC_4` (XWITCCN.hl:7252) as a lemma: the inverse
`range = E_SY` form at k = 4. -/
theorem PROVE_E_SY_INV_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4) :
    Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 4) :=
  (eSy_eq_range_p36 (by norm_num) hper).symm

/-- HOL `IN_BALL_ANNULUS_TAC_4` (XWITCCN.hl:7176) as a lemma. -/
theorem IN_BALL_ANNULUS_TAC_4 (vv : ℕ → V3) (hper : Periodic vv 4)
    (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 4) :
    cycRow_p23 vv 4 i ∈ ballAnnulus :=
  IN_BALL_ANNULUS_ROW_TAC_4 vv hper hsub i

/-- HOL `INEQUALITY_A_B_TAC_40` (XWITCCN.hl:7195) as a lemma (the shadowed
copies for `4I1` / `4_3` / `4_sqrt8` collapse to this one lemma). -/
theorem INEQUALITY_A_B_TAC_40 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `INEQUALITY_A_B_TAC_4` (XWITCCN.hl:7209): the `j MOD 4` case
machine (shadowed copies likewise collapsed). -/
theorem INEQUALITY_A_B_TAC_4 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  INEQUALITY_A_B_TAC_40 s vv hBB i j

/-! ## Section 4: the k = 6 system `6I1` (XWITCCN.hl:4072-4972) -/

/-- HOL `EQUALITY_V_SY_TAC_6` (XWITCCN.hl:4125) as a lemma. -/
theorem EQUALITY_V_SY_TAC_6 (vv : ℕ → V3) (hper : Periodic vv 6) :
    V_SY_p4 (cycRow_p23 vv 6) = Set.range vv :=
  vSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_V_SY_EQ_6_TAC` (XWITCCN.hl:4136) as a lemma. -/
theorem PROVE_V_SY_EQ_6_TAC (vv : ℕ → V3) (hper : Periodic vv 6) :
    V_SY_p4 (cycRow_p23 vv 6) = Set.range vv :=
  vSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_E_SY_EQ_6_TAC` (XWITCCN.hl:4146) as a lemma. -/
theorem PROVE_E_SY_EQ_6_TAC (vv : ℕ → V3) (hper : Periodic vv 6) :
    E_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) :=
  eSy_eq_range_p36 (by norm_num) hper

/-- HOL `PROVE_E_SY_EQ_INV_6_TAC` (XWITCCN.hl:4160) as a lemma. -/
theorem PROVE_E_SY_EQ_INV_6_TAC (vv : ℕ → V3) (hper : Periodic vv 6) :
    Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 6) :=
  (eSy_eq_range_p36 (by norm_num) hper).symm

/-- HOL `V_E_FF_CASE_6` (XWITCCN.hl:4173) — proved. -/
theorem V_E_FF_CASE_6 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 6) :
    V_SY_p4 (cycRow_p23 vv 6) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 6 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_BALL_ANNUUS_TAC_6` (XWITCCN.hl:4086) as a lemma. -/
theorem IN_BALL_ANNUUS_TAC_6 (vv : ℕ → V3) (hper : Periodic vv 6)
    (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 6) :
    cycRow_p23 vv 6 i ∈ ballAnnulus := by
  have h : cycRow_p23 vv 6 i = vv ((i : ℕ) + 1) := periodic_mod_eq_p23 hper _
  rw [h]
  exact hsub (Set.mem_range_self ((i : ℕ) + 1))

/-- HOL `INEQUALITY_A_B_TAC_60` (XWITCCN.hl:4099) as a lemma. -/
theorem INEQUALITY_A_B_TAC_60 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `INEQUALITY_A_B_TAC_6` (XWITCCN.hl:4112): the `j MOD 6` case
machine. -/
theorem INEQUALITY_A_B_TAC_6 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  INEQUALITY_A_B_TAC_60 s vv hBB i j

/-- HOL `IN_NOT_EMPTY_CASE_6` (XWITCCN.hl:4309). -/
theorem IN_NOT_EMPTY_CASE_6 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 6) :
    flattenRow_p23 vv 6 ∈ B_SY1_p4
      (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 6 (as k = 4/5).

/-- HOL `NOT_EMPTY_CASE_6` (XWITCCN.hl:4378). -/
theorem NOT_EMPTY_CASE_6 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 6) :
    B_SY1_p4
      (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 6, IN_NOT_EMPTY_CASE_6 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_6` (XWITCCN.hl:4402).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:4410); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_6 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 6 3)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 6)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 6 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_6 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `VV_IN_BALL_ANNULUS_TAC_6` (XWITCCN.hl:4495) as a lemma. -/
theorem VV_IN_BALL_ANNULUS_TAC_6 (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
    (i : ℕ) : vv i ∈ ballAnnulus :=
  hsub (Set.mem_range_self i)

/-- HOL `SCS_A_B__EQ_MOD_6` (XWITCCN.hl:4476). -/
theorem SCS_A_B__EQ_MOD_6 (s : ScsV39)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 6) (j % 6) ∧ s.b i j = s.b (i % 6) (j % 6) := by
  subst hs
  exact ⟨csAdj_mod_p36 6 2 (2 * h0) i j, csAdj_mod_p36 6 (2 * h0) 6 i j⟩

/-- HOL `PROVE_INEQUALITY_TAC_60` (XWITCCN.hl:4505) as a lemma. -/
theorem PROVE_INEQUALITY_TAC_60 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  hBB.2.2.1 i j

/-- HOL `PROVE_INEQUALITY_TAC_6` (XWITCCN.hl:4536): the `j MOD 6` case
machine. -/
theorem PROVE_INEQUALITY_TAC_6 (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    (i j : ℕ) : s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j :=
  PROVE_INEQUALITY_TAC_60 s vv hBB i j

/-- HOL `V_SY_EQ_IMAGE_VV_TAC6` (XWITCCN.hl:4552) as a lemma. -/
theorem V_SY_EQ_IMAGE_VV_TAC6 (vv : ℕ → V3) (hper : Periodic vv 6) (x : V3)
    (hx : x ∈ Set.range vv) : x ∈ V_SY_p4 (cycRow_p23 vv 6) := by
  rw [vSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `PROVE_E_SY_EQ_MOD_TAC_6` (XWITCCN.hl:4568) as a lemma. -/
theorem PROVE_E_SY_EQ_MOD_TAC_6 (vv : ℕ → V3) (hper : Periodic vv 6) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 6) := by
  obtain ⟨j, hj1, hj2⟩ := cycRow_shift_p36 (by norm_num) hper i
  exact ⟨j, Set.mem_univ j, by simp only; rw [hj1, hj2]⟩

/-- HOL `PROOF_E_EQ_TAC_6` (XWITCCN.hl:4583) as a lemma. -/
theorem PROOF_E_EQ_TAC_6 (vv : ℕ → V3) (hper : Periodic vv 6) (i : ℕ) :
    {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 6) :=
  PROVE_E_SY_EQ_MOD_TAC_6 vv hper i

/-- HOL `PROVE_E_SY_EQ_IMAGE_VV_6` (XWITCCN.hl:4598) as a lemma. -/
theorem PROVE_E_SY_EQ_IMAGE_VV_6 (vv : ℕ → V3) (hper : Periodic vv 6) (x : Set V3)
    (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})) :
    x ∈ E_SY_p4 (cycRow_p23 vv 6) := by
  rw [eSy_eq_range_p36 (by norm_num) hper]
  exact hx

/-- HOL `IN_NOT_EMPTY_B1_SY_6` (XWITCCN.hl:4618): row-decoding converse. -/
theorem IN_NOT_EMPTY_B1_SY_6 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hk : s.k = 6) (hper : Periodic vv 6)
    (hball : ∀ i : Fin 6, cycRow_p23 vv 6 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 6))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 6)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_6 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 6 (as k = 4/5; table
  -- periodicity `SCS_A_B__EQ_MOD_6`).

/-- HOL `XWITCCN_CASE_6` (XWITCCN.hl:4826). -/
theorem XWITCCN_CASE_6 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 6) :
    BBprimeV39 s ≠ ∅ := by
  apply XWITCCN_CASE_6_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 5: the `5_sqrt8` system (XWITCCN.hl:4973-5670) -/

/-- HOL `V_E_FF_CASE_5_sqrt8` (XWITCCN.hl:4973) — proved. -/
theorem V_E_FF_CASE_5_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 5 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_NOT_EMPTY_CASE_5_sqrt8` (XWITCCN.hl:5102). -/
theorem IN_NOT_EMPTY_CASE_5_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    flattenRow_p23 vv 5 ∈ B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 5 over the
  -- `5_sqrt8` tables (table-independent core).

/-- HOL `NOT_EMPTY_CASE_5_sqrt8` (XWITCCN.hl:5181). -/
theorem NOT_EMPTY_CASE_5_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 5, IN_NOT_EMPTY_CASE_5_sqrt8 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_5_sqrt8` (XWITCCN.hl:5205).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:5214); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_5_sqrt8 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 5 3)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_5_sqrt8 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `SCS_A_B__EQ_MOD_5_sqrt8` (XWITCCN.hl:5267). -/
theorem SCS_A_B__EQ_MOD_5_sqrt8 (s : ScsV39)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5) := by
  subst hs
  exact ⟨csAdj_mod_p36 5 2 (Real.sqrt 8) i j, csAdj_mod_p36 5 (2 * h0) 6 i j⟩

/-- HOL `IN_NOT_EMPTY_B1_SY_5_sqrt8` (XWITCCN.hl:5381): row-decoding
converse. -/
theorem IN_NOT_EMPTY_B1_SY_5_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hk : s.k = 5) (hper : Periodic vv 5)
    (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 5))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_5_sqrt8 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 5 over the `5_sqrt8`
  -- system (table periodicity `SCS_A_B__EQ_MOD_5_sqrt8`).

/-- HOL `XWITCCN_CASE_5_sqrt8` (XWITCCN.hl:5549). -/
theorem XWITCCN_CASE_5_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 5) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer: the generic `isScsV39`-level case (XwitccnKernel) is
  -- stronger than the concrete-table statement.
  apply XWITCCN_CASE_5_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 6: the `5_pro_cs` system (XWITCCN.hl:5671-6450) -/

/-- HOL `V_E_FF_CASE_5_pro_cs` (XWITCCN.hl:5764) — proved. -/
theorem V_E_FF_CASE_5_pro_cs (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 5 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_NOT_EMPTY_CASE_5_pro_cs` (XWITCCN.hl:5893). -/
theorem IN_NOT_EMPTY_CASE_5_pro_cs (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    flattenRow_p23 vv 5 ∈ B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 5 over the
  -- `a_pro 5` tables (table-independent core).

/-- HOL `NOT_EMPTY_CASE_5_pro_cs` (XWITCCN.hl:5968). -/
theorem NOT_EMPTY_CASE_5_pro_cs (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5) :
    B_SY1_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 5, IN_NOT_EMPTY_CASE_5_pro_cs s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_5_pro_cs` (XWITCCN.hl:5992).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:6001); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_5_pro_cs (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 5 3)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 5)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_5_pro_cs s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `SCS_A_B__EQ_MOD_5_pro_cs` (XWITCCN.hl:6053). -/
theorem SCS_A_B__EQ_MOD_5_pro_cs (s : ScsV39)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5) := by
  subst hs
  exact ⟨aPro_mod_p36 5 (2 * h0) 2 (2 * h0) i j,
    aPro_mod_p36 5 (Real.sqrt 8) (2 * h0) 6 i j⟩

/-- HOL `IN_NOT_EMPTY_B1_SY_5_pro_cs` (XWITCCN.hl:6167): row-decoding
converse. -/
theorem IN_NOT_EMPTY_B1_SY_5_pro_cs (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hk : s.k = 5) (hper : Periodic vv 5)
    (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 5))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_5_pro_cs s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 5 over the `5_pro_cs`
  -- system (table periodicity `SCS_A_B__EQ_MOD_5_pro_cs`).

/-- HOL `XWITCCN_CASE_5_pro_cs` (XWITCCN.hl:6338). -/
theorem XWITCCN_CASE_5_pro_cs (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 5) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer through the `aPro` bridge: unfold `aPro` to the literal
  -- lambda and rewrite with the kernel's entry-7 tables, then apply the
  -- generic `isScsV39`-level case.
  apply XWITCCN_CASE_5_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    have hA : aPro 5 (2 * h0) 2 (2 * h0) =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
          ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 := by
      change (fun i j => if i % 5 = j % 5 then 0
        else if ({i % 5, j % 5} : Set ℕ) = {0, 1} then 2 * h0
        else if j % 5 = (i + 1) % 5 ∨ (j + 1) % 5 = i % 5 then 2 else 2 * h0) = _
      exact init7a_xw6
    have hB : aPro 5 (Real.sqrt 8) (2 * h0) 6 =
        funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6),
          ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 := by
      change (fun i j => if i % 5 = j % 5 then 0
        else if ({i % 5, j % 5} : Set ℕ) = {0, 1} then Real.sqrt 8
        else if j % 5 = (i + 1) % 5 ∨ (j + 1) % 5 = i % 5 then 2 * h0 else 6) = _
      exact init7b_xw6
    rw [hA, hB]
    exact SCS_5I3_IS_SCS_xw6
  · subst hs; rfl

/-! ## Section 7: the `4_3` system (XWITCCN.hl:6451-7175) -/

/-- HOL `V_E_FF_CASE_4_3` (XWITCCN.hl:6451) — proved. -/
theorem V_E_FF_CASE_4_3 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 4 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_NOT_EMPTY_CASE_4_3` (XWITCCN.hl:6584). -/
theorem IN_NOT_EMPTY_CASE_4_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    flattenRow_p23 vv 4 ∈ B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 4 over the
  -- `cs_adj 4 2 3` tables (table-independent core).

/-- HOL `NOT_EMPTY_CASE_4_3` (XWITCCN.hl:6664). -/
theorem NOT_EMPTY_CASE_4_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 4, IN_NOT_EMPTY_CASE_4_3 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_4_3` (XWITCCN.hl:6688).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:6697); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_4_3 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 4 3)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_4_3 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `SCS_A_B__EQ_MOD_4_3` (XWITCCN.hl:6773). -/
theorem SCS_A_B__EQ_MOD_4_3 (s : ScsV39)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4) := by
  subst hs
  exact ⟨csAdj_mod_p36 4 2 3 i j, csAdj_mod_p36 4 (2 * h0) 6 i j⟩

/-- HOL `IN_NOT_EMPTY_B1_SY_4_3` (XWITCCN.hl:6866): row-decoding converse. -/
theorem IN_NOT_EMPTY_B1_SY_4_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hk : s.k = 4) (hper : Periodic vv 4)
    (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 4))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_4_3 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 4 over the `4_3` system
  -- (table periodicity `SCS_A_B__EQ_MOD_4_3`).

/-- HOL `XWITCCN_CASE_4_3` (XWITCCN.hl:7045). -/
theorem XWITCCN_CASE_4_3 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 4) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer: the generic `isScsV39`-level case (XwitccnKernel) is
  -- stronger than the concrete-table statement.
  apply XWITCCN_CASE_4_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    exact s_init_scs_xw6 _ (by simp [sInitListV39])
  · subst hs; rfl

/-! ## Section 8: the `4_sqrt8` system (XWITCCN.hl:7262-7940) -/

/-- HOL `V_E_FF_CASE_4_sqrt8` (XWITCCN.hl:7262) — proved. -/
theorem V_E_FF_CASE_4_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (_hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
    E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
    F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1))) := by
  have hper : Periodic vv 4 := by rw [← hk]; exact hBB.2.1
  exact ⟨vSy_eq_range_p36 (by norm_num) hper, eSy_eq_range_p36 (by norm_num) hper,
    fSy_eq_range_p36 (by norm_num) hper⟩

/-- HOL `IN_NOT_EMPTY_CASE_4_sqrt8` (XWITCCN.hl:7387). -/
theorem IN_NOT_EMPTY_CASE_4_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    flattenRow_p23 vv 4 ∈ B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) :=
  inNotEmpty_core_p36 (by omega) hk hBB
  -- DISCHARGED (fill wave 3): `inNotEmpty_core_p36` at k = 4 over the
  -- `a_pro 4` tables (table-independent core).

/-- HOL `NOT_EMPTY_CASE_4_sqrt8` (XWITCCN.hl:7461). -/
theorem NOT_EMPTY_CASE_4_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4) :
    B_SY1_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp
    (⟨flattenRow_p23 vv 4, IN_NOT_EMPTY_CASE_4_sqrt8 s vv hs hBB hk⟩ :
      (B_SY1_p4
        (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
        (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))).Nonempty)

/-- HOL `TAUSTAR_EQ_TAU_STAR_4_sqrt8` (XWITCCN.hl:7485).
FIDELITY-FIX 2026-09-17: `s1 = scsToStableSyD_p36 s` (HOL record
`d`-slot `scs_d_v39 s`, XWITCCN.hl:7494); proved. -/
theorem TAUSTAR_EQ_TAU_STAR_4_sqrt8 (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
    (l : FinVec 4 3)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hk : s.k = 4)
    (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l) :
    taustarV39 s vv = tauStar_p23 s1 l := by
  refine taustar_eq_tauStar_gen_p36 (by omega) s s1 vv l ?_ hk
    (V_E_FF_CASE_4_sqrt8 s vv hs hBB hk) hsS (by omega) hs1 hl
  rw [hs]
  rfl

/-- HOL `SCS_A_B__EQ_MOD_4_sqrt8` (XWITCCN.hl:7557). -/
theorem SCS_A_B__EQ_MOD_4_sqrt8 (s : ScsV39)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (i j : ℕ) :
    s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4) := by
  subst hs
  exact ⟨aPro_mod_p36 4 (2 * h0) 2 (Real.sqrt 8) i j,
    aPro_mod_p36 4 (Real.sqrt 8) (2 * h0) 6 i j⟩

/-- HOL `IN_NOT_EMPTY_B1_SY_4_sqrt8` (XWITCCN.hl:7650): row-decoding
converse. -/
theorem IN_NOT_EMPTY_B1_SY_4_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hk : s.k = 4) (hper : Periodic vv 4)
    (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
    (hC1 : CONDITION1_SY_p4
      (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
      (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
      (cycRow_p23 vv 4))
    (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)) :
    BBsV39 s vv :=
  inB1_core_p36 (by omega) hk hper (fun i j => SCS_A_B__EQ_MOD_4_sqrt8 s hs i j) hball hC1 hC2
  -- DISCHARGED (fill wave 3): `inB1_core_p36` at k = 4 over the `4_sqrt8`
  -- system (table periodicity `SCS_A_B__EQ_MOD_4_sqrt8`).

/-- HOL `XWITCCN_CASE_4_sqrt8` (XWITCCN.hl:7827). -/
theorem XWITCCN_CASE_4_sqrt8 (s : ScsV39) (vv : ℕ → V3)
    (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) 6))
    (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0) (hk : s.k = 4) :
    BBprimeV39 s ≠ ∅ := by
  -- Kernel transfer through the `aPro` bridge: unfold `aPro` to the literal
  -- lambda and rewrite with the kernel's entry-8 tables, then apply the
  -- generic `isScsV39`-level case.
  apply XWITCCN_CASE_4_IS_SCS_xw6 s vv _ hBB _ hta
  · rw [hs]
    have hA : aPro 4 (2 * h0) 2 (Real.sqrt 8) =
        funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4 := by
      change (fun i j => if i % 4 = j % 4 then 0
        else if ({i % 4, j % 4} : Set ℕ) = {0, 1} then 2 * h0
        else if j % 4 = (i + 1) % 4 ∨ (j + 1) % 4 = i % 4 then 2 else Real.sqrt 8) = _
      exact init8a_xw6
    have hB : aPro 4 (Real.sqrt 8) (2 * h0) 6 =
        funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 := by
      change (fun i j => if i % 4 = j % 4 then 0
        else if ({i % 4, j % 4} : Set ℕ) = {0, 1} then Real.sqrt 8
        else if j % 4 = (i + 1) % 4 ∨ (j + 1) % 4 = i % 4 then 2 * h0 else 6) = _
      exact init8b_xw6
    rw [hA, hB]
    exact init8_isScs_xw6
  · subst hs; rfl

/-! ## Section 9: the master conclusions (XWITCCN.hl:7941-8020) -/

/-- HOL `XWITCCN_TYPE` (XWITCCN.hl:7941): `XWITCCN` relativised to an index
type `M` with `scs_k_v39 s = dimindex(:M)`; the `k` is explicit here. -/
theorem XWITCCN_TYPE (k : ℕ) (s : ScsV39) (vv : ℕ → V3)
    (hmem : s ∈ sInitListV39) (hBB : BBsV39 s vv) (hta : taustarV39 s vv < 0)
    (hk : s.k = k) : BBprimeV39 s ≠ ∅ := by
  exact XWITCCN_xw6 s vv hmem hBB hta
  -- The kernel capstone `XWITCCN_xw6` already quantifies over all of
  -- `sInitListV39` (via `s_init_scs_xw6` + `UXCKFPE_xw6`), so the explicit
  -- eight-way `k` split is not needed here.

/-- HOL `XWITCCN` (XWITCCN.hl:7980): the master conclusion. Twin of the
`XWITCCN_concl` statement of LocalAuto1 (that lane is `sorry`; here the
`INST_TYPE` instantiations `k = 3, 2+2, 2+3, 3+3` are carried explicitly). -/
theorem XWITCCN : ∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅ :=
  XWITCCN_xw6
  -- PROVED upstream: `Kepler.Text.XwitccnKernel.XWITCCN_xw6` (the strictly
  -- upstream copy of the UXCKFPE case bank + `s_init_scs`; see that module).
