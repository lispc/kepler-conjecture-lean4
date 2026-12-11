/-
Kepler 2.0 `S7` Exact `fgraph`-Level Archive Filter (`Kepler.Text.LP.DenseCore.S7Filter`).

Defines:
- `isTameTightS7Fgraph : fgraph ℕ → Bool` — fast pure-Nat bitmask greedy 1-cover &
  2-cover refuter of `admissibleS7 w` on any `fgraph ℕ` (prunes 16,576 / 19,715 = 84.1%
  of `tameArchiveLists`, leaving 3,139 graphs = 2,674 M3 + 449 M2.5 + 16 Mixed16).
- `tameArchiveListsS7 : List (fgraph ℕ) := tameArchiveLists.filter isTameTightS7Fgraph`.

Proves (True Standard Three, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`):
1. `allGoodList_filter` / `goodListArchiveS7 : AllGoodList tameArchiveListsS7`.
2. `isTameTightS7Fgraph_of_iso : PlaneGraphs g → tameTightS7 g → GoodList y →
    iso_fgraph g.fgraph y → isTameTightS7Fgraph y = true`.
3. `tameTightS7_iso_mem_s7 : ∀ g, PlaneGraphs g → tameTightS7 g →
    inIso g.fgraph {y | y ∈ tameArchiveLists} → inIso g.fgraph {y | y ∈ tameArchiveListsS7}`.
-/
import Kepler.Graphs.TameTight.Defs
import Kepler.Graphs.RelativeCompleteness
import Kepler.Assembly.GoodListAll

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore

open Kepler.Graphs
open Kepler.Graphs.TameTight
open Kepler.Assembly (listPairs listOfDarts GoodList AllGoodList tameArchiveLists goodListArchiveAll)

/-! ## §1 Pure-Nat `isTameTightS7Fgraph` Executable Filter -/

/-- Unique vertex list of an `fgraph ℕ` (order-preserving dedup). -/
def fgraphVertsAux : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | v :: vs, acc =>
      if acc.contains v then fgraphVertsAux vs acc
      else fgraphVertsAux vs (v :: acc)

def fgraphVerts (y : fgraph ℕ) : List Nat :=
  fgraphVertsAux y.flatten []

/-- Scan all faces of `y` incident to vertex `v`, returning
`(t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ)` where `m*` are face-index bitmasks. -/
def scanVertS7 (v : Nat) : Nat → fgraph ℕ →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | _, [], t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ =>
      (t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ)
  | fi, f :: fs, t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ =>
      if f.contains v then
        let fl := f.length
        let bit := 1 <<< fi
        let mAll' := mAll ||| bit
        let bsAll' := bsAll + squanderFace fl
        if fl == 3 then
          scanVertS7 v (fi + 1) fs (t + 1) q r5 r6 mAll' (mTri ||| bit) (mTQ ||| bit) bsAll' bsTQ
        else if fl == 4 then
          scanVertS7 v (fi + 1) fs t (q + 1) r5 r6 mAll' mTri (mTQ ||| bit) bsAll' (bsTQ + 2058)
        else if fl == 5 then
          scanVertS7 v (fi + 1) fs t q (r5 + 1) r6 mAll' mTri mTQ bsAll' bsTQ
        else if fl == 6 then
          scanVertS7 v (fi + 1) fs t q r5 (r6 + 1) mAll' mTri mTQ bsAll' bsTQ
        else
          scanVertS7 v (fi + 1) fs t q r5 r6 mAll' mTri mTQ bsAll' bsTQ
      else
        scanVertS7 v (fi + 1) fs t q r5 r6 mAll mTri mTQ bsAll bsTQ

/-- Collect all positive excess S7 constraints `(faceMask, excess)` for vertex `v`. -/
def vertReqsS7 (y : fgraph ℕ) (v : Nat) : List (Nat × Nat) :=
  let (t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ) := scanVertS7 v 0 y 0 0 0 0 0 0 0 0 0
  let r := r5 + r6
  let sv := squanderVertexS7 t q r5 r6
  let r0 : List (Nat × Nat) := if bsAll < sv then [(mAll, sv - bsAll)] else []
  let r1 : List (Nat × Nat) :=
    if t == 5 && q == 0 && r == 1 then (mTri, excessTCount) :: r0
    else if t == 2 && q == 0 && r == 1 then (mTri, 1734) :: r0
    else if t == 4 && q == 0 && r == 1 then (mTri, 535) :: r0
    else r0
  let r2 : List (Nat × Nat) :=
    if t == 3 && q == 1 && r == 1 && bsTQ < 3164 then (mTQ, 3164 - bsTQ) :: r1
    else if t == 2 && q == 2 && r == 1 && bsTQ < 7667 then (mTQ, 7667 - bsTQ) :: r1
    else if t == 2 && q == 1 && r == 2 && bsTQ < 2664 then (mTQ, 2664 - bsTQ) :: r1
    else r1
  r2

/-- Insert `(m, e)` into a list sorted descending by `e`. -/
def insertDesc (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if y.2 ≤ x.2 then x :: y :: ys else y :: insertDesc x ys

def sortReqsDesc : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertDesc x (sortReqsDesc xs)

/-- Greedy 1-cover (disjoint face masks) starting from initial `(used, s1)`. -/
def greedy1Cover : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, s1 => s1
  | (m, e) :: rest, used, s1 =>
      if (used &&& m) == 0 then
        greedy1Cover rest (used ||| m) (s1 + e)
      else
        greedy1Cover rest used s1

/-- Try greedy 1-cover seeded by each of the first `k` elements of `seeds`. -/
def anySeed1CoverExceeds (baseSum : Nat) (allReqs : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → Bool
  | 0, _ => false
  | _, [] => false
  | k + 1, (m0, e0) :: rest =>
      let s1 := greedy1Cover allReqs m0 e0
      if squanderTarget ≤ baseSum + s1 then true
      else anySeed1CoverExceeds baseSum allReqs k rest

/-- Greedy 2-cover using two face-index bitmasks `(c1, c2)` where `c2 ⊆ c1`:
every face in `c1` is covered ≥ 1 time, every face in `c2` is covered ≥ 2 times,
and adding `m` requires `(m &&& c2) == 0`, guaranteeing every face is covered ≤ 2 times. -/
def greedy2Cover : List (Nat × Nat) → Nat → Nat → Nat → Nat
  | [], _, _, s2 => s2
  | (m, e) :: rest, c1, c2, s2 =>
      if (m &&& c2) == 0 then
        greedy2Cover rest (c1 ||| m) (c2 ||| (c1 &&& m)) (s2 + e)
      else
        greedy2Cover rest c1 c2 s2

/-- Sum of base face squander lower bounds `∑ f ∈ y, squanderFace f.length`. -/
def baseSquanderSum (y : fgraph ℕ) : Nat :=
  (y.map (fun f => squanderFace f.length)).sum

/-- Computable `fgraph`-level S7 survival filter: returns `false` ONLY when
a 1-cover or 2-cover of `S7` vertex constraints proves no `admissibleS7` weight
assignment with total `< 15410` can exist on any `PlaneGraph` isomorphic to `y`. -/
def isTameTightS7Fgraph (y : fgraph ℕ) : Bool :=
  let baseSum := baseSquanderSum y
  if squanderTarget ≤ baseSum then false
  else
    let reqs := sortReqsDesc ((fgraphVerts y).flatMap (vertReqsS7 y))
    if anySeed1CoverExceeds baseSum reqs 8 reqs then false
    else
      let s2 := greedy2Cover reqs 0 0 0
      if 2 * squanderTarget ≤ 2 * baseSum + s2 then false
      else true

/-- Tightened `S7` tame archive list (`3,139` graphs: `2,674` M3 + `449` M2.5 + `16` Mixed16). -/
def tameArchiveListsS7 : List (fgraph ℕ) :=
  tameArchiveLists.filter isTameTightS7Fgraph

/-! ## §2 `AllGoodList` Inheritance (1-liner) -/

theorem allGoodList_filter {a : List (fgraph ℕ)} {p : fgraph ℕ → Bool}
    (h : AllGoodList a) : AllGoodList (a.filter p) :=
  fun L hL => h L (List.mem_of_mem_filter hL)

theorem goodListArchiveS7 : AllGoodList tameArchiveListsS7 :=
  allGoodList_filter goodListArchiveAll

/-! ## §3 Soundness of Bitmask 1-Cover and 2-Cover -/

section BitmaskCovers

/-- Sum of `d i` over all `i < n` whose bit `i` is set in `mask`. -/
def maskSum (n : Nat) (d : Nat → Nat) (mask : Nat) : Nat :=
  ((List.range n).map (fun i => if mask.testBit i then d i else 0)).sum

private theorem maskSum_le_total (n : Nat) (d : Nat → Nat) (mask : Nat) :
    maskSum n d mask ≤ ((List.range n).map d).sum := by
  unfold maskSum
  induction List.range n with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

private theorem maskSum_disjoint_union (n : Nat) (d : Nat → Nat) (m1 m2 : Nat)
    (hdisj : (m1 &&& m2) = 0) :
    maskSum n d (m1 ||| m2) = maskSum n d m1 + maskSum n d m2 := by
  unfold maskSum
  have hpt : ∀ i : Nat,
      (if (m1 ||| m2).testBit i then d i else 0) =
      (if m1.testBit i then d i else 0) + (if m2.testBit i then d i else 0) := by
    intro i
    have h0 : (m1 &&& m2).testBit i = false := by rw [hdisj]; simp
    rw [Nat.testBit_and] at h0
    rw [Nat.testBit_or]
    cases hm1 : m1.testBit i <;> cases hm2 : m2.testBit i <;> simp_all
  induction List.range n with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, hpt a]
    omega

private theorem greedy1Cover_sound (n : Nat) (d : Nat → Nat)
    (reqs : List (Nat × Nat))
    (hreqs : ∀ r ∈ reqs, r.2 ≤ maskSum n d r.1) :
    ∀ (used s1 : Nat), s1 ≤ maskSum n d used →
      greedy1Cover reqs used s1 ≤ ((List.range n).map d).sum := by
  induction reqs with
  | nil =>
    intro used s1 hs1
    exact le_trans hs1 (maskSum_le_total n d used)
  | cons r rest ih =>
    rcases r with ⟨m, e⟩
    intro used s1 hs1
    unfold greedy1Cover
    have he : e ≤ maskSum n d m := hreqs (m, e) (List.mem_cons_self ..)
    have hrest : ∀ r' ∈ rest, r'.2 ≤ maskSum n d r'.1 :=
      fun r' hr' => hreqs r' (List.mem_cons_of_mem _ hr')
    by_cases h0 : ((used &&& m) == 0) = true
    · rw [if_pos h0]
      have hdisj : (used &&& m) = 0 := beq_iff_eq.mp h0
      apply ih hrest (used ||| m) (s1 + e)
      rw [maskSum_disjoint_union n d used m hdisj]
      omega
    · rw [if_neg h0]
      exact ih hrest used s1 hs1

private theorem anySeed1CoverExceeds_false (n baseSum : Nat) (d : Nat → Nat)
    (allReqs : List (Nat × Nat))
    (hall : ∀ r ∈ allReqs, r.2 ≤ maskSum n d r.1)
    (hlt : baseSum + ((List.range n).map d).sum < squanderTarget) :
    ∀ (k : Nat) (seeds : List (Nat × Nat)),
      (∀ r ∈ seeds, r.2 ≤ maskSum n d r.1) →
      anySeed1CoverExceeds baseSum allReqs k seeds = false := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro seeds hseeds
    cases seeds with
    | nil => rfl
    | cons r rest =>
      rcases r with ⟨m0, e0⟩
      unfold anySeed1CoverExceeds
      have he0 : e0 ≤ maskSum n d m0 := hseeds (m0, e0) (List.mem_cons_self ..)
      have hs1 : greedy1Cover allReqs m0 e0 ≤ ((List.range n).map d).sum :=
        greedy1Cover_sound n d allReqs hall m0 e0 he0
      rw [if_neg (by omega)]
      exact ih rest (fun r' hr' => hseeds r' (List.mem_cons_of_mem _ hr'))

private theorem maskSum2_step (n : Nat) (d : Nat → Nat) (c1 c2 m : Nat)
    (hsub : ∀ i, c2.testBit i = true → c1.testBit i = true)
    (hdisj : (m &&& c2) = 0) :
    maskSum n d (c1 ||| m) + maskSum n d (c2 ||| (c1 &&& m)) =
      maskSum n d c1 + maskSum n d c2 + maskSum n d m := by
  unfold maskSum
  have hpt : ∀ i : Nat,
      (if (c1 ||| m).testBit i then d i else 0) +
        (if (c2 ||| (c1 &&& m)).testBit i then d i else 0) =
      (if c1.testBit i then d i else 0) + (if c2.testBit i then d i else 0) +
        (if m.testBit i then d i else 0) := by
    intro i
    have h0 : (m &&& c2).testBit i = false := by rw [hdisj]; simp
    rw [Nat.testBit_and] at h0
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    have hs := hsub i
    cases hc1 : c1.testBit i <;> cases hc2 : c2.testBit i <;> cases hm : m.testBit i <;> simp_all <;> omega
  induction List.range n with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hpt a
    omega

private theorem greedy2Cover_sound (n : Nat) (d : Nat → Nat)
    (reqs : List (Nat × Nat))
    (hreqs : ∀ r ∈ reqs, r.2 ≤ maskSum n d r.1) :
    ∀ (c1 c2 s2 : Nat),
      (∀ i, c2.testBit i = true → c1.testBit i = true) →
      s2 ≤ maskSum n d c1 + maskSum n d c2 →
      greedy2Cover reqs c1 c2 s2 ≤ 2 * ((List.range n).map d).sum := by
  induction reqs with
  | nil =>
    intro c1 c2 s2 _ hs2
    have h1 := maskSum_le_total n d c1
    have h2 := maskSum_le_total n d c2
    simp only [greedy2Cover]
    omega
  | cons r rest ih =>
    rcases r with ⟨m, e⟩
    intro c1 c2 s2 hsub hs2
    unfold greedy2Cover
    have he : e ≤ maskSum n d m := hreqs (m, e) (List.mem_cons_self ..)
    have hrest : ∀ r' ∈ rest, r'.2 ≤ maskSum n d r'.1 :=
      fun r' hr' => hreqs r' (List.mem_cons_of_mem _ hr')
    by_cases h0 : ((m &&& c2) == 0) = true
    · rw [if_pos h0]
      have hdisj : (m &&& c2) = 0 := beq_iff_eq.mp h0
      apply ih hrest (c1 ||| m) (c2 ||| (c1 &&& m)) (s2 + e)
      · intro i hi
        rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hi
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases hi with hc2 | ⟨hc1, _⟩
        · exact Or.inl (hsub i hc2)
        · exact Or.inl hc1
      · rw [maskSum2_step n d c1 c2 m hsub hdisj]
        omega
    · rw [if_neg h0]
      exact ih hrest c1 c2 s2 hsub hs2

private theorem mem_insertDesc {x r : Nat × Nat} {l : List (Nat × Nat)}
    (h : r ∈ insertDesc x l) : r = x ∨ r ∈ l := by
  induction l with
  | nil =>
    simp only [insertDesc, List.mem_singleton] at h
    exact Or.inl h
  | cons y ys ih =>
    unfold insertDesc at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr hm
    · rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm')

private theorem mem_sortReqsDesc {r : Nat × Nat} {l : List (Nat × Nat)}
    (h : r ∈ sortReqsDesc l) : r ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases mem_insertDesc h with rfl | hm
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hm)

end BitmaskCovers

/-! ## §4 `GoodList` Implies `Nodup` and `noncong` -/

private theorem mem_listPairs_of_rotate {l : List Nat} (hne : l ≠ []) :
    ∀ n d, d ∈ listPairs l → d ∈ listPairs (l.rotate n) := by
  have step1 : ∀ (xs : List Nat) (d : Nat × Nat), xs ≠ [] →
      d ∈ listPairs xs → d ∈ listPairs (xs.rotate 1) := by
    intro xs d hne' hd
    rcases xs with _ | ⟨a, tl⟩
    · exact absurd rfl hne'
    · cases tl with
      | nil => simpa [listPairs, List.rotate] using hd
      | cons b rest =>
        simp only [listPairs, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
          List.take_zero, List.cons_append, List.zip_cons_cons, List.mem_cons] at hd
        have hrot : (a :: b :: rest).rotate 1 = b :: (rest ++ [a]) := by
          simp [List.rotate]
        rw [hrot]
        unfold listPairs
        simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
        have hzip : List.zip (b :: (rest ++ [a])) (rest ++ [a] ++ [b]) =
            List.zip (b :: rest) (rest ++ [a]) ++ [(a, b)] := by
          rw [List.append_assoc]
          have h1 : b :: (rest ++ [a]) = (b :: rest) ++ [a] := rfl
          have h2 : rest ++ ([a] ++ [b]) = (rest ++ [a]) ++ [b] := by simp [List.append_assoc]
          rw [h1, h2, List.zip_append (by simp)]
          rfl
        rw [hzip, List.mem_append, List.mem_singleton]
        rcases hd with rfl | htl
        · exact Or.inr rfl
        · exact Or.inl htl
  intro n
  induction n with
  | zero => intro d hd; simpa using hd
  | succ k ih =>
    intro d hd
    rw [show k + 1 = k + 1 from rfl, ← List.rotate_rotate]
    exact step1 (l.rotate k) d (by simp [hne]) (ih d hd)

private theorem listPairs_ne_nil {l : List Nat} (hne : l ≠ []) : listPairs l ≠ [] := by
  rcases l with _ | ⟨a, tl⟩
  · exact absurd rfl hne
  · unfold listPairs
    cases tl <;> simp

private theorem noncong_and_nodup_of_goodList {y : fgraph ℕ} (hgl : GoodList y) :
    y.Nodup ∧ noncong y := by
  obtain ⟨hnd, hne, _⟩ := hgl
  have hinj : ∀ {i j : Nat} (hi : i < y.length) (hj : j < y.length),
      cong y[i] y[j] → i = j := by
    intro i j hi hj ⟨k, hk⟩
    by_contra hne_ij
    have hne_i : y[i] ≠ [] := hne y[i] (List.getElem_mem hi)
    have hp_ne : listPairs y[i] ≠ [] := listPairs_ne_nil hne_i
    obtain ⟨d, hd_i⟩ := List.exists_mem_of_ne_nil _ hp_ne
    have hd_j : d ∈ listPairs y[j] := by
      rw [hk]; exact mem_listPairs_of_rotate hne_i k d hd_i
    -- Show two distinct elements of `y.map listPairs` cannot share `d` when flatten is Nodup
    have hdisj : ∀ (ls : List (List (Nat × Nat))), ls.flatten.Nodup →
        ∀ {a b : Nat} (ha : a < ls.length) (hb : b < ls.length),
          a ≠ b → d ∈ ls[a] → d ∈ ls[b] → False := by
      intro ls
      induction ls with
      | nil => intro _ _ _ ha; simp at ha
      | cons x xs ih =>
        intro hfl a b ha hb hab hda hdb
        rw [List.flatten_cons, List.nodup_append] at hfl
        cases a with
        | zero =>
          cases b with
          | zero => exact hab rfl
          | succ b' =>
            have hb' : b' < xs.length := by simpa using hb
            have hm : d ∈ xs.flatten := List.mem_flatten.mpr ⟨xs[b'], List.getElem_mem hb', hdb⟩
            exact hfl.2.2 d hda d hm rfl
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < xs.length := by simpa using ha
            have hm : d ∈ xs.flatten := List.mem_flatten.mpr ⟨xs[a'], List.getElem_mem ha', hda⟩
            exact hfl.2.2 d hdb d hm rfl
          | succ b' =>
            exact ih hfl.2.1 (by simpa using ha) (by simpa using hb) (by omega) hda hdb
    exact hdisj (y.map listPairs) hnd (by simpa using hi) (by simpa using hj) hne_ij
      (by simpa using hd_i) (by simpa using hd_j)
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    exact Fin.ext (hinj i.2 j.2 (heq ▸ cong_refl _))
  · intro F1 hF1 F2 hF2 hcg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hF2
    have hij := hinj hi hj hcg
    subst hij; rfl

/-! ## §5 Face Bijection & `scanVertS7` Specification -/

private theorem scanVertS7_spec (v : Nat) (y : fgraph ℕ) :
    ∀ (fi : Nat) (fs : fgraph ℕ) (t q r5 r6 mAll mTri mTQ bsAll bsTQ : Nat),
      (∀ k, mAll.testBit k = true → k < fi) →
      (∀ k, mTri.testBit k = true → k < fi) →
      (∀ k, mTQ.testBit k = true → k < fi) →
      (fs = y.drop fi) →
      let res := scanVertS7 v fi fs t q r5 r6 mAll mTri mTQ bsAll bsTQ
      res.1 = t + (fs.filter (fun f => f.contains v && f.length == 3)).length ∧
      res.2.1 = q + (fs.filter (fun f => f.contains v && f.length == 4)).length ∧
      res.2.2.1 = r5 + (fs.filter (fun f => f.contains v && f.length == 5)).length ∧
      res.2.2.2.1 = r6 + (fs.filter (fun f => f.contains v && f.length == 6)).length ∧
      (∀ k, res.2.2.2.2.1.testBit k = true ↔
        mAll.testBit k = true ∨ (fi ≤ k ∧ ∃ hk : k < y.length, y[k].contains v = true)) ∧
      (∀ k, res.2.2.2.2.2.1.testBit k = true ↔
        mTri.testBit k = true ∨ (fi ≤ k ∧ ∃ hk : k < y.length, y[k].contains v = true ∧ y[k].length = 3)) ∧
      (∀ k, res.2.2.2.2.2.2.1.testBit k = true ↔
        mTQ.testBit k = true ∨ (fi ≤ k ∧ ∃ hk : k < y.length, y[k].contains v = true ∧ (y[k].length = 3 ∨ y[k].length = 4))) ∧
      res.2.2.2.2.2.2.2.1 = bsAll + ((fs.filter (fun f => f.contains v)).map (fun f => squanderFace f.length)).sum ∧
      res.2.2.2.2.2.2.2.2 = bsTQ + ((fs.filter (fun f => f.contains v && (f.length == 3 || f.length == 4))).map (fun f => squanderFace f.length)).sum := by
  intro fi fs
  induction fs generalizing fi with
  | nil =>
    intro t q r5 r6 mAll mTri mTQ bsAll bsTQ _ _ _ hdrop
    have hge : y.length ≤ fi := List.drop_eq_nil_iff.mp hdrop.symm
    refine ⟨by simp [scanVertS7], by simp [scanVertS7], by simp [scanVertS7], by simp [scanVertS7],
      ?_, ?_, ?_, by simp [scanVertS7], by simp [scanVertS7]⟩
    · intro k; simp only [scanVertS7]; constructor
      · exact Or.inl
      · rintro (h | ⟨h1, hk, _⟩); exact h; omega
    · intro k; simp only [scanVertS7]; constructor
      · exact Or.inl
      · rintro (h | ⟨h1, hk, _⟩); exact h; omega
    · intro k; simp only [scanVertS7]; constructor
      · exact Or.inl
      · rintro (h | ⟨h1, hk, _⟩); exact h; omega
  | cons f rest ih =>
    intro t q r5 r6 mAll mTri mTQ bsAll bsTQ hmA hmT hmQ hdrop
    have hfi : fi < y.length := by
      by_contra h
      have hn : y.drop fi = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h)
      rw [hn] at hdrop; cases hdrop
    have hyfi : y[fi] = f := by
      have := congrArg List.head? hdrop
      rw [List.head?_drop, List.getElem?_eq_getElem hfi] at this
      exact (Option.some.inj this).symm
    have hdrop' : rest = y.drop (fi + 1) := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    have hbit_lt : ∀ (m : Nat), (∀ k, m.testBit k = true → k < fi) →
        ∀ k, (m ||| (1 <<< fi)).testBit k = true → k < fi + 1 := by
      intro m hm k hk
      rw [Nat.testBit_or, Bool.or_eq_true] at hk
      rcases hk with h1 | h2
      · have := hm k h1; omega
      · rw [Nat.testBit_shiftLeft] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have h1 : (1 : Nat).testBit (k - fi) = true := h2.2
        have hk0 : k - fi = 0 := by
          cases h : k - fi with
          | zero => rfl
          | succ m' => rw [h] at h1; simp [Nat.testBit_succ] at h1
        omega
    have hbit_eq : ∀ k, ((1 : Nat) <<< fi).testBit k = true ↔ k = fi := by
      intro k
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        cases h : k - fi with
        | zero => omega
        | succ m' => rw [h] at h2; simp [Nat.testBit_succ] at h2
      · rintro rfl; simp
    have hlift : ∀ (k : Nat) (P : List Nat → Prop),
        (k = fi ∧ P f) ∨ (fi + 1 ≤ k ∧ ∃ hk : k < y.length, P y[k]) ↔
        (fi ≤ k ∧ ∃ hk : k < y.length, P y[k]) := by
      intro k P; constructor
      · rintro (⟨rfl, hp⟩ | ⟨hle, hk, hp⟩)
        · exact ⟨Nat.le_refl _, hfi, hyfi.symm ▸ hp⟩
        · exact ⟨by omega, hk, hp⟩
      · rintro ⟨hle, hk, hp⟩
        by_cases he : k = fi
        · subst he; exact Or.inl ⟨rfl, hyfi ▸ hp⟩
        · exact Or.inr ⟨by omega, hk, hp⟩
    have hbit_add : ∀ (m k : Nat) (P : List Nat → Prop), P f →
        ((m.testBit k = true ∨ k = fi ∨ (fi + 1 ≤ k ∧ ∃ hk : k < y.length, P y[k])) ↔
         (m.testBit k = true ∨ (fi ≤ k ∧ ∃ hk : k < y.length, P y[k]))) := by
      intro m k P hpf
      have hl := hlift k P
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (hl.mp (Or.inl ⟨h, hpf⟩))
        · exact Or.inr (hl.mp (Or.inr h))
      · rintro (h | h)
        · exact Or.inl h
        · rcases hl.mpr h with ⟨heq, _⟩ | hgt
          · exact Or.inr (Or.inl heq)
          · exact Or.inr (Or.inr hgt)
    have hbit_keep : ∀ (m k : Nat) (P : List Nat → Prop), ¬P f →
        ((m.testBit k = true ∨ (fi + 1 ≤ k ∧ ∃ hk : k < y.length, P y[k])) ↔
         (m.testBit k = true ∨ (fi ≤ k ∧ ∃ hk : k < y.length, P y[k]))) := by
      intro m k P hnpf
      have hl := hlift k P
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (hl.mp (Or.inr h))
      · rintro (h | h)
        · exact Or.inl h
        · rcases hl.mpr h with ⟨_, hpf⟩ | hgt
          · exact absurd hpf hnpf
          · exact Or.inr hgt
    let PA : List Nat → Prop := fun g => g.contains v = true
    let PT : List Nat → Prop := fun g => g.contains v = true ∧ g.length = 3
    let PQ : List Nat → Prop := fun g => g.contains v = true ∧ (g.length = 3 ∨ g.length = 4)
    unfold scanVertS7
    by_cases hc : f.contains v = true
    · rw [if_pos hc]
      by_cases h3 : (f.length == 3) = true
      · have hf3 : f.length = 3 := beq_iff_eq.mp h3
        rw [if_pos h3]
        have hrec := ih (fi + 1) (t + 1) q r5 r6 (mAll ||| (1 <<< fi)) (mTri ||| (1 <<< fi))
          (mTQ ||| (1 <<< fi)) (bsAll + squanderFace f.length) bsTQ
          (hbit_lt mAll hmA) (hbit_lt mTri hmT) (hbit_lt mTQ hmQ) hdrop'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrec.1, List.filter_cons, if_pos (by rw [hc, hf3]; rfl), List.length_cons]; omega
        · rw [hrec.2.1, List.filter_cons, if_neg (by rw [hc, hf3]; decide)]
        · rw [hrec.2.2.1, List.filter_cons, if_neg (by rw [hc, hf3]; decide)]
        · rw [hrec.2.2.2.1, List.filter_cons, if_neg (by rw [hc, hf3]; decide)]
        · intro k; rw [hrec.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
          exact hbit_add mAll k PA hc
        · intro k; rw [hrec.2.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
          exact hbit_add mTri k PT ⟨hc, hf3⟩
        · intro k; rw [hrec.2.2.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
          exact hbit_add mTQ k PQ ⟨hc, Or.inl hf3⟩
        · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_pos hc, List.map_cons, List.sum_cons]; omega
        · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_pos (by rw [hc, hf3]; rfl), List.map_cons, List.sum_cons, hf3]
          simp [squanderFace]
      · rw [if_neg h3]
        have hne3 : f.length ≠ 3 := fun h => h3 (beq_iff_eq.mpr h)
        by_cases h4 : (f.length == 4) = true
        · have hf4 : f.length = 4 := beq_iff_eq.mp h4
          rw [if_pos h4]
          have hrec := ih (fi + 1) t (q + 1) r5 r6 (mAll ||| (1 <<< fi)) mTri
            (mTQ ||| (1 <<< fi)) (bsAll + squanderFace f.length) (bsTQ + 2058)
            (hbit_lt mAll hmA) (fun k hk => by have := hmT k hk; omega) (hbit_lt mTQ hmQ) hdrop'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrec.1, List.filter_cons, if_neg (by rw [hc, hf4]; decide)]
          · rw [hrec.2.1, List.filter_cons, if_pos (by rw [hc, hf4]; rfl), List.length_cons]; omega
          · rw [hrec.2.2.1, List.filter_cons, if_neg (by rw [hc, hf4]; decide)]
          · rw [hrec.2.2.2.1, List.filter_cons, if_neg (by rw [hc, hf4]; decide)]
          · intro k; rw [hrec.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
            exact hbit_add mAll k PA hc
          · intro k; rw [hrec.2.2.2.2.2.1]
            exact hbit_keep mTri k PT (fun h => hne3 h.2)
          · intro k; rw [hrec.2.2.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
            exact hbit_add mTQ k PQ ⟨hc, Or.inr hf4⟩
          · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_pos hc, List.map_cons, List.sum_cons]; omega
          · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_pos (by rw [hc, hf4]; rfl), List.map_cons, List.sum_cons, hf4]
            have hsf4 : squanderFace 4 = 2058 := rfl
            rw [hsf4]; omega
        · rw [if_neg h4]
          have hne4 : f.length ≠ 4 := fun h => h4 (beq_iff_eq.mpr h)
          by_cases h5 : (f.length == 5) = true
          · have hf5 : f.length = 5 := beq_iff_eq.mp h5
            rw [if_pos h5]
            have hrec := ih (fi + 1) t q (r5 + 1) r6 (mAll ||| (1 <<< fi)) mTri mTQ
              (bsAll + squanderFace f.length) bsTQ
              (hbit_lt mAll hmA) (fun k hk => by have := hmT k hk; omega)
              (fun k hk => by have := hmQ k hk; omega) hdrop'
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hrec.1, List.filter_cons, if_neg (by rw [hc, hf5]; decide)]
            · rw [hrec.2.1, List.filter_cons, if_neg (by rw [hc, hf5]; decide)]
            · rw [hrec.2.2.1, List.filter_cons, if_pos (by rw [hc, hf5]; rfl), List.length_cons]; omega
            · rw [hrec.2.2.2.1, List.filter_cons, if_neg (by rw [hc, hf5]; decide)]
            · intro k; rw [hrec.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
              exact hbit_add mAll k PA hc
            · intro k; rw [hrec.2.2.2.2.2.1]; exact hbit_keep mTri k PT (fun h => hne3 h.2)
            · intro k; rw [hrec.2.2.2.2.2.2.1]; exact hbit_keep mTQ k PQ (fun h => h.2.elim hne3 hne4)
            · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_pos hc, List.map_cons, List.sum_cons]; omega
            · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_neg (by rw [hc, hf5]; decide)]
          · rw [if_neg h5]
            have hne5 : f.length ≠ 5 := fun h => h5 (beq_iff_eq.mpr h)
            by_cases h6 : (f.length == 6) = true
            · have hf6 : f.length = 6 := beq_iff_eq.mp h6
              rw [if_pos h6]
              have hrec := ih (fi + 1) t q r5 (r6 + 1) (mAll ||| (1 <<< fi)) mTri mTQ
                (bsAll + squanderFace f.length) bsTQ
                (hbit_lt mAll hmA) (fun k hk => by have := hmT k hk; omega)
                (fun k hk => by have := hmQ k hk; omega) hdrop'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hrec.1, List.filter_cons, if_neg (by rw [hc, hf6]; decide)]
              · rw [hrec.2.1, List.filter_cons, if_neg (by rw [hc, hf6]; decide)]
              · rw [hrec.2.2.1, List.filter_cons, if_neg (by rw [hc, hf6]; decide)]
              · rw [hrec.2.2.2.1, List.filter_cons, if_pos (by rw [hc, hf6]; rfl), List.length_cons]; omega
              · intro k; rw [hrec.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
                exact hbit_add mAll k PA hc
              · intro k; rw [hrec.2.2.2.2.2.1]; exact hbit_keep mTri k PT (fun h => hne3 h.2)
              · intro k; rw [hrec.2.2.2.2.2.2.1]; exact hbit_keep mTQ k PQ (fun h => h.2.elim hne3 hne4)
              · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_pos hc, List.map_cons, List.sum_cons]; omega
              · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_neg (by rw [hc, hf6]; decide)]
            · rw [if_neg h6]
              have hne6 : f.length ≠ 6 := fun h => h6 (beq_iff_eq.mpr h)
              have hrec := ih (fi + 1) t q r5 r6 (mAll ||| (1 <<< fi)) mTri mTQ
                (bsAll + squanderFace f.length) bsTQ
                (hbit_lt mAll hmA) (fun k hk => by have := hmT k hk; omega)
                (fun k hk => by have := hmQ k hk; omega) hdrop'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hrec.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hne3 h.2)]
              · rw [hrec.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hne4 h.2)]
              · rw [hrec.2.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hne5 h.2)]
              · rw [hrec.2.2.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hne6 h.2)]
              · intro k; rw [hrec.2.2.2.2.1, Nat.testBit_or, Bool.or_eq_true, hbit_eq, or_assoc]
                exact hbit_add mAll k PA hc
              · intro k; rw [hrec.2.2.2.2.2.1]; exact hbit_keep mTri k PT (fun h => hne3 h.2)
              · intro k; rw [hrec.2.2.2.2.2.2.1]; exact hbit_keep mTQ k PQ (fun h => h.2.elim hne3 hne4)
              · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_pos hc, List.map_cons, List.sum_cons]; omega
              · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_neg (by simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; rintro ⟨_, h | h⟩; exact hne3 h; exact hne4 h)]
    · rw [if_neg hc]
      have hrec := ih (fi + 1) t q r5 r6 mAll mTri mTQ bsAll bsTQ
        (fun k hk => by have := hmA k hk; omega)
        (fun k hk => by have := hmT k hk; omega)
        (fun k hk => by have := hmQ k hk; omega) hdrop'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrec.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; exact fun h => hc h.1)]
      · rw [hrec.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; exact fun h => hc h.1)]
      · rw [hrec.2.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; exact fun h => hc h.1)]
      · rw [hrec.2.2.2.1, List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; exact fun h => hc h.1)]
      · intro k; rw [hrec.2.2.2.2.1]; exact hbit_keep mAll k PA hc
      · intro k; rw [hrec.2.2.2.2.2.1]; exact hbit_keep mTri k PT (fun h => hc h.1)
      · intro k; rw [hrec.2.2.2.2.2.2.1]; exact hbit_keep mTQ k PQ (fun h => hc h.1)
      · rw [hrec.2.2.2.2.2.2.2.1, List.filter_cons, if_neg hc]
      · rw [hrec.2.2.2.2.2.2.2.2, List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; exact fun h => hc h.1)]

private theorem mem_fgraphVertsAux {vs acc : List Nat} {u : Nat}
    (hu : u ∈ fgraphVertsAux vs acc) : u ∈ vs ∨ u ∈ acc := by
  induction vs generalizing acc with
  | nil =>
    simp only [fgraphVertsAux, List.mem_reverse] at hu
    exact Or.inr hu
  | cons a tl ih =>
    unfold fgraphVertsAux at hu
    split at hu
    · rcases ih hu with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h2
    · rcases ih hu with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h3

private theorem mem_fgraphVerts {y : fgraph ℕ} {u : Nat}
    (hu : u ∈ fgraphVerts y) : ∃ F ∈ y, u ∈ F := by
  rcases mem_fgraphVertsAux hu with h1 | h2
  · exact List.mem_flatten.mp h1
  · cases h2

/-! ## §6 Main Isomorphism Invariance Theorem (`isTameTightS7Fgraph_of_iso`) -/

private theorem inv_of_planeGraphs {g : Graph} (hpg : PlaneGraphs g) :
    inv g ∧ g.final = true := by
  obtain ⟨p, hr, hfin⟩ := hpg
  have hstep : ∀ {g1 g2}, RTranCl (next_plane p) g1 g2 → inv g1 → inv g2 := by
    intro g1 g2 hr'; induction hr' with
    | refl => exact id
    | succs h _ ih => exact fun h1 => ih (inv_inv_next_plane _ _ h h1)
  exact ⟨hstep hr (inv_Seed (p := p)), hfin⟩

private theorem list_sum_map_eq_range_sum {α : Type*} (l : List α) (f : α → Nat) :
    (l.map f).sum = ((List.range l.length).map (fun i => if h : i < l.length then f l[i] else 0)).sum := by
  have hgen : ∀ (k : Nat) (l' : List α),
      (l'.map f).sum = ((List.range' k l'.length).map (fun i => if h : i - k < l'.length then f l'[i - k] else 0)).sum := by
    intro k l'
    induction l' generalizing k with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]
      have h0 : k - k < tl.length + 1 := by omega
      rw [dif_pos h0]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [ih (k + 1)]
      congr 2
      apply List.map_congr_left
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
      have h1 : k + 1 + 1 * j - (k + 1) = j := by omega
      have h2 : k + 1 + 1 * j - k = j + 1 := by omega
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [h1, h2, List.getElem_cons_succ]
  simpa [List.range_eq_range'] using hgen 0 l

/-- Transport a face-weight function `w` on `g` across `iso_fgraph g.fgraph y` to
face-index weights `wy : Nat → Nat` on `y`, proving `isTameTightS7Fgraph y = true`. -/
theorem isTameTightS7Fgraph_of_iso {g : Graph} {y : fgraph ℕ}
    (hpg : PlaneGraphs g) (ht : tameTightS7 g) (hgl : GoodList y)
    (hiso : iso_fgraph g.fgraph y) :
    isTameTightS7Fgraph y = true := by
  obtain ⟨hinv, hfin⟩ := inv_of_planeGraphs hpg
  have hmgp : minGraphProps g := inv_mgp hinv
  have hpre_g : pre_iso_test g.fgraph := mgp_pre_iso_test hmgp
  have hnc_g : noncong g.fgraph := noncong_of_pre_iso_test hpre_g
  obtain ⟨hy_nd, hy_nc⟩ := noncong_and_nodup_of_goodList hgl
  -- Extract tame13aS7 witness `w` and tame9a length bounds
  obtain ⟨w, ⟨⟨hadm1, hadm2, hadm3⟩, hadmTri, hadmTQ, hadmTot⟩, hwsum⟩ := ht.2.2.2.2.2
  have hlen_g : ∀ f ∈ g.faces, 3 ≤ f.vertices.length ∧ f.vertices.length ≤ 6 := by
    intro f hf
    have h9 := ht.1
    unfold tame9a at h9
    rw [List.all_eq_true] at h9
    simpa using h9 f hf
  -- Unify proper and improper iso via `orient : List Nat → List Nat` (id or reverse)
  obtain ⟨φ, hφ_cases⟩ := hiso
  suffices hmain : ∀ (rev : Bool),
      is_pr_Iso φ {F | F ∈ g.fgraph} (if rev then List.reverse '' {F | F ∈ y} else {F | F ∈ y}) →
      isTameTightS7Fgraph y = true by
    rcases hφ_cases with hp | hr
    · exact hmain false hp
    · exact hmain true hr
  intro rev ⟨⟨hHom1, hHom2⟩, hInj⟩
  let orient : List Nat → List Nat := fun F => if rev then F.reverse else F
  have horient_len : ∀ F, (orient F).length = F.length := by
    intro F; cases rev <;> simp [orient]
  have horient_mem : ∀ F x, x ∈ orient F ↔ x ∈ F := by
    intro F x; cases rev <;> simp [orient]
  have hHom1' : ∀ f ∈ g.faces, ∃ F ∈ y, cong (f.vertices.map φ) (orient F) := by
    intro f hf
    have hmem : f.vertices ∈ {F | F ∈ g.fgraph} := List.mem_map_of_mem hf
    obtain ⟨T, hT, hcg⟩ := hHom1 f.vertices hmem
    cases rev with
    | false => exact ⟨T, hT, hcg⟩
    | true =>
      obtain ⟨F, hF, rfl⟩ := hT
      exact ⟨F, hF, hcg⟩
  have hHom2' : ∀ F ∈ y, ∃ f ∈ g.faces, cong (f.vertices.map φ) (orient F) := by
    intro F hF
    have hT : orient F ∈ (if rev then List.reverse '' {F | F ∈ y} else {F | F ∈ y}) := by
      cases rev with
      | false => exact hF
      | true => exact ⟨F, hF, rfl⟩
    obtain ⟨V, hV, hcg⟩ := hHom2 (orient F) hT
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hV
    exact ⟨f, hf, hcg⟩
  -- Uniqueness in `g.faces` for each `F ∈ y`
  have huniq_g : ∀ {f1 f2 : Face}, f1 ∈ g.faces → f2 ∈ g.faces →
      ∀ {F : List Nat}, cong (f1.vertices.map φ) (orient F) → cong (f2.vertices.map φ) (orient F) →
      f1 = f2 := by
    intro f1 f2 hf1 hf2 F hc1 hc2
    have hc12 : cong (f1.vertices.map φ) (f2.vertices.map φ) := cong_trans hc1 (cong_sym hc2)
    have hcg_v : cong f1.vertices f2.vertices := by
      refine (cong_map_eq_iff ?_).mp hc12
      intro a1 ha1 a2 ha2 heq
      apply hInj
      · exact Set.mem_biUnion (List.mem_map_of_mem hf1) ha1
      · exact Set.mem_biUnion (List.mem_map_of_mem hf2) ha2
      · exact heq
    have hveq : f1.vertices = f2.vertices :=
      hnc_g f1.vertices (List.mem_map_of_mem hf1) f2.vertices (List.mem_map_of_mem hf2) hcg_v
    have hfin1 : f1.isFinal = true := finalGraph_face hfin hf1
    have hfin2 : f2.isFinal = true := finalGraph_face hfin hf2
    cases f1; cases f2; simp_all
  -- Uniqueness in `y` for each `f ∈ g.faces`
  have huniq_y : ∀ {F1 F2 : List Nat}, F1 ∈ y → F2 ∈ y →
      ∀ {f : Face}, cong (f.vertices.map φ) (orient F1) → cong (f.vertices.map φ) (orient F2) →
      F1 = F2 := by
    intro F1 F2 hF1 hF2 f hc1 hc2
    have hc12 : cong (orient F1) (orient F2) := cong_trans (cong_sym hc1) hc2
    have hc : cong F1 F2 := by
      cases rev with
      | false => exact hc12
      | true => exact list_cong_rev_iff.mp hc12
    exact hy_nc F1 hF1 F2 hF2 hc
  -- Choose the inverse map `preF : List Nat → Face` via Classical.choose
  classical
  let preF (F : List Nat) : Face :=
    if h : F ∈ y then Classical.choose (hHom2' F h) else default
  have hpreF_mem : ∀ {F : List Nat} (h : F ∈ y), preF F ∈ g.faces := by
    intro F h; simp only [preF, dif_pos h]; exact (Classical.choose_spec (hHom2' F h)).1
  have hpreF_cong : ∀ {F : List Nat} (h : F ∈ y), cong ((preF F).vertices.map φ) (orient F) := by
    intro F h; simp only [preF, dif_pos h]; exact (Classical.choose_spec (hHom2' F h)).2
  have hpreF_len : ∀ {F : List Nat} (h : F ∈ y), (preF F).vertices.length = F.length := by
    intro F h
    have hc := cong_length (hpreF_cong h)
    rw [List.length_map, horient_len] at hc; exact hc
  -- `y.map preF` is a permutation of `g.faces`!
  have hperm_faces : (y.map preF).Perm g.faces := by
    apply (List.perm_ext_iff_of_nodup ?_ (minGraphProps11' hmgp)).mpr
    · intro f; constructor
      · intro hf
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
        exact hpreF_mem hF
      · intro hf
        obtain ⟨F, hF, hcg⟩ := hHom1' f hf
        exact List.mem_map.mpr ⟨F, hF, huniq_g (hpreF_mem hF) hf (hpreF_cong hF) hcg⟩
    · refine List.Nodup.map_on ?_ hy_nd
      intro F1 hF1 F2 hF2 heq
      exact huniq_y hF1 hF2 (hpreF_cong hF1) (heq ▸ hpreF_cong hF2)
  -- Face-indexed weight `wy i` and excess `d i = wy i - base i`
  let wy (i : Nat) : Nat := if h : i < y.length then w (preF y[i]) else 0
  let base (i : Nat) : Nat := if h : i < y.length then squanderFace y[i].length else 0
  let d (i : Nat) : Nat := wy i - base i
  have hbase_le_wy : ∀ i, base i ≤ wy i := by
    intro i
    by_cases h : i < y.length
    · simp only [base, wy, dif_pos h]
      rw [← hpreF_len (List.getElem_mem h)]
      exact hadm1 _ (hpreF_mem (List.getElem_mem h))
    · simp [base, wy, dif_neg h]
  have hwy_sum : ((List.range y.length).map wy).sum = (g.faces.map w).sum := by
    rw [← (hperm_faces.map w).sum_eq, List.map_map, list_sum_map_eq_range_sum y (w ∘ preF)]
    rfl
  have hbase_sum_eq : baseSquanderSum y = ((List.range y.length).map base).sum := by
    unfold baseSquanderSum
    rw [list_sum_map_eq_range_sum]
  have hd_sum_eq : baseSquanderSum y + ((List.range y.length).map d).sum = (g.faces.map w).sum := by
    rw [hbase_sum_eq, ← hwy_sum]
    have hadd : ∀ l : List Nat, (l.map base).sum + (l.map d).sum = (l.map wy).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hbase_le_wy a
        have hd_a : d a = wy a - base a := rfl
        omega
    exact hadd (List.range y.length)
  have htotal_lt : baseSquanderSum y + ((List.range y.length).map d).sum < squanderTarget := by
    rw [hd_sum_eq]; exact hwsum
  -- Prove every requirement in `vertReqsS7 y u` is valid for `d`
  have hreq_valid : ∀ u ∈ fgraphVerts y, ∀ r ∈ vertReqsS7 y u, r.2 ≤ maskSum y.length d r.1 := by
    intro u hu
    obtain ⟨F0, hF0, huF0⟩ := mem_fgraphVerts hu
    -- Find unique `v ∈ g.vertices` with `φ v = u`
    have hu_mem_map : u ∈ (preF F0).vertices.map φ :=
      (cong_mem (hpreF_cong hF0)).mpr ((horient_mem F0 u).mpr huF0)
    obtain ⟨v, hv_f0, hφv⟩ := List.mem_map.mp hu_mem_map
    have hv_g : v ∈ g.vertices := minGraphProps9 hmgp (hpreF_mem hF0) hv_f0
    -- For any `F ∈ y`, `F.contains u = true ↔ preF F ∈ g.facesAt v`!
    have hinc_iff : ∀ {F : List Nat} (hF : F ∈ y),
        F.contains u = true ↔ preF F ∈ g.facesAt v := by
      intro F hF
      have hmem_fa : preF F ∈ g.facesAt v ↔ preF F ∈ g.faces ∧ v ∈ (preF F).vertices :=
        Set.ext_iff.mp (minGraphProps_facesAt_eq hmgp hv_g) (preF F)
      rw [List.contains_iff_mem, hmem_fa]
      constructor
      · intro huF
        have hm : u ∈ (preF F).vertices.map φ :=
          (cong_mem (hpreF_cong hF)).mpr ((horient_mem F u).mpr huF)
        obtain ⟨v', hv', hφv'⟩ := List.mem_map.mp hm
        have hvv' : v' = v := hInj
          (Set.mem_biUnion (List.mem_map_of_mem (hpreF_mem hF)) hv')
          (Set.mem_biUnion (List.mem_map_of_mem (hpreF_mem hF0)) hv_f0)
          (hφv'.trans hφv.symm)
        subst hvv'
        exact ⟨hpreF_mem hF, hv'⟩
      · rintro ⟨_, hvF⟩
        have hm : φ v ∈ (preF F).vertices.map φ := List.mem_map_of_mem hvF
        rw [hφv] at hm
        exact (horient_mem F u).mp ((cong_mem (hpreF_cong hF)).mp hm)
    -- Therefore `(y.filter (fun F => F.contains u)).map preF` is a permutation of `g.facesAt v`!
    have hperm_at : ((y.filter (fun F => F.contains u)).map preF).Perm (g.facesAt v) := by
      apply (List.perm_ext_iff_of_nodup ?_ (mgp_dist_facesAt hmgp hv_g)).mpr
      · intro f; constructor
        · intro hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
          obtain ⟨hFy, hFu⟩ := List.mem_filter.mp hF
          exact (hinc_iff hFy).mp hFu
        · intro hf
          have hfg : f ∈ g.faces := minGraphProps5 hmgp hv_g hf
          obtain ⟨F, hFy, hcg⟩ := hHom1' f hfg
          have hpf : preF F = f := huniq_g (hpreF_mem hFy) hfg (hpreF_cong hFy) hcg
          refine List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hFy, (hinc_iff hFy).mpr (hpf.symm ▸ hf)⟩, hpf⟩
      · refine List.Nodup.map_on ?_ (hy_nd.filter _)
        intro F1 hF1 F2 hF2 heq
        exact huniq_y (List.mem_of_mem_filter hF1) (List.mem_of_mem_filter hF2)
          (hpreF_cong (List.mem_of_mem_filter hF1)) (heq ▸ hpreF_cong (List.mem_of_mem_filter hF2))
    -- Helper: relate filtered counts and sums on `y` to `g.facesAt v`
    have hfilt_perm : ∀ (P : Nat → Bool),
        ((y.filter (fun F => F.contains u && P F.length)).map preF).Perm
          ((g.facesAt v).filter (fun f => P f.vertices.length)) := by
      intro P
      have h1 : (y.filter (fun F => F.contains u && P F.length)) =
          (y.filter (fun F => F.contains u)).filter (fun F => P F.length) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro F _; simp [Bool.and_comm]
      rw [h1]
      have h2 : ((y.filter (fun F => F.contains u)).filter (fun F => P F.length)).map preF =
          ((y.filter (fun F => F.contains u)).map preF).filter (fun f => P f.vertices.length) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro F hF
        simp only [Function.comp_apply]
        rw [hpreF_len (List.mem_of_mem_filter hF)]
      rw [h2]
      exact hperm_at.filter _
    -- Use `scanVertS7_spec` at `fi = 0`
    have hsc := scanVertS7_spec u y 0 y 0 0 0 0 0 0 0 0 0
      (by simp) (by simp) (by simp) rfl
    set res := scanVertS7 u 0 y 0 0 0 0 0 0 0 0 0
    have hfin_at : ∀ f ∈ g.facesAt v, f.final = true :=
      fun f hf => plane_final_facesAt hinv hfin hv_g hf
    -- Match `t, q, r5, r6` with `tri g v, quad g v, pent g v, hex g v`
    have ht_eq : res.1 = tri g v := by
      have hlen1 := (hfilt_perm (fun n => n == 3)).length_eq
      rw [List.length_map] at hlen1
      rw [hsc.1, Nat.zero_add, hlen1]
      unfold tri
      congr 1; apply List.filter_congr
      intro f hf; simp [hfin_at f hf]
    have hq_eq : res.2.1 = quad g v := by
      have hlen1 := (hfilt_perm (fun n => n == 4)).length_eq
      rw [List.length_map] at hlen1
      rw [hsc.2.1, Nat.zero_add, hlen1]
      unfold quad
      congr 1; apply List.filter_congr
      intro f hf; simp [hfin_at f hf]
    have hr5_eq : res.2.2.1 = pent g v := by
      have hlen1 := (hfilt_perm (fun n => n == 5)).length_eq
      rw [List.length_map] at hlen1
      rw [hsc.2.2.1, Nat.zero_add, hlen1]
      unfold pent
      congr 1; apply List.filter_congr
      intro f hf; simp [hfin_at f hf]
    have hr6_eq : res.2.2.2.1 = hex g v := by
      have hlen1 := (hfilt_perm (fun n => n == 6)).length_eq
      rw [List.length_map] at hlen1
      rw [hsc.2.2.2.1, Nat.zero_add, hlen1]
      unfold hex
      congr 1; apply List.filter_congr
      intro f hf; simp [hfin_at f hf]
    have hr_eq : res.2.2.1 + res.2.2.2.1 = except g v := by
      rw [hr5_eq, hr6_eq]
      unfold pent hex except
      have hall : ∀ f ∈ g.facesAt v, 3 ≤ f.vertices.length ∧ f.vertices.length ≤ 6 :=
        fun f hf => hlen_g f (minGraphProps5 hmgp hv_g hf)
      have hfin' := hfin_at
      generalize g.facesAt v = fs at hall hfin'
      induction fs with
      | nil => simp
      | cons f tl ih =>
        have hf := hall f (List.mem_cons_self ..)
        have hff := hfin' f (List.mem_cons_self ..)
        have ihtl := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (fun x hx => hfin' x (List.mem_cons_of_mem _ hx))
        simp only [List.filter_cons, hff, Bool.true_and]
        have hcases : f.vertices.length = 3 ∨ f.vertices.length = 4 ∨
            f.vertices.length = 5 ∨ f.vertices.length = 6 := by omega
        rcases hcases with h | h | h | h <;> simp [h] <;> omega
    -- Helper: relate `maskSum y.length d mask` to `((g.facesAt v).filter Q).map w`
    have hmask_sum_eq : ∀ (mask : Nat) (P : Nat → Bool),
        (∀ k, mask.testBit k = true ↔ ∃ hk : k < y.length, y[k].contains u = true ∧ P y[k].length = true) →
        ((y.filter (fun F => F.contains u && P F.length)).map (fun F => squanderFace F.length)).sum +
          maskSum y.length d mask =
        (((g.facesAt v).filter (fun f => P f.vertices.length)).map w).sum := by
      intro mask P hm
      rw [← (hfilt_perm P).map w |>.sum_eq, List.map_map]
      have hfilter_sum : ∀ (f : List Nat → Nat),
          ((y.filter (fun F => F.contains u && P F.length)).map f).sum =
          ((List.range y.length).map (fun i =>
            if h : i < y.length then
              if y[i].contains u && P y[i].length then f y[i] else 0
            else 0)).sum := by
        intro f
        have hgen : ∀ (l : List (List Nat)) (p : List Nat → Bool),
            ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
          intro l p; induction l with
          | nil => simp
          | cons a tl ih =>
            by_cases hp : p a = true <;> simp [List.filter_cons, hp, ih]
        rw [hgen, list_sum_map_eq_range_sum]
      rw [hfilter_sum, hfilter_sum]
      unfold maskSum
      have hcombine : ∀ (l : List Nat),
          (∀ i ∈ l, i < y.length) →
          (l.map (fun i => if h : i < y.length then if y[i].contains u && P y[i].length then squanderFace y[i].length else 0 else 0)).sum +
          (l.map (fun i => if mask.testBit i then d i else 0)).sum =
          (l.map (fun i => if h : i < y.length then if y[i].contains u && P y[i].length then w (preF y[i]) else 0 else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have ha : a < y.length := hl a (List.mem_cons_self ..)
          have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, dif_pos ha]
          have hbit : mask.testBit a = (y[a].contains u && P y[a].length) := by
            cases hb : (y[a].contains u && P y[a].length) with
            | true =>
              simp only [Bool.and_eq_true] at hb
              exact (hm a).mpr ⟨ha, hb.1, hb.2⟩
            | false =>
              cases hmb : mask.testBit a with
              | false => rfl
              | true =>
                obtain ⟨_, h1, h2⟩ := (hm a).mp hmb
                rw [h1, h2] at hb; cases hb
          rw [hbit]
          by_cases hcond : (y[a].contains u && P y[a].length) = true
          · rw [if_pos hcond, if_pos hcond, if_pos hcond]
            have hle : squanderFace y[a].length ≤ w (preF y[a]) := by
              simpa only [wy, base, dif_pos ha] using hbase_le_wy a
            have hd_a : d a = w (preF y[a]) - squanderFace y[a].length := by
              simp only [d, wy, base, dif_pos ha]
            omega
          · rw [if_neg hcond, if_neg hcond, if_neg hcond]
            omega
      exact hcombine (List.range y.length) (fun i hi => List.mem_range.mp hi)
    -- Specialize `hmask_sum_eq` to all 3 masks (`mAll`, `mTri`, `mTQ`)
    have hmAll_sum : res.2.2.2.2.2.2.2.1 + maskSum y.length d res.2.2.2.2.1 =
        ((g.facesAt v).map w).sum := by
      have h := hmask_sum_eq res.2.2.2.2.1 (fun _ => true) (by
        intro k; rw [hsc.2.2.2.2.1]; simp)
      simpa [hsc.2.2.2.2.2.2.2.1] using h
    have hmTri_sum : maskSum y.length d res.2.2.2.2.2.1 =
        (((g.facesAt v).filter triangle).map w).sum := by
      have h := hmask_sum_eq res.2.2.2.2.2.1 (fun n => n == 3) (by
        intro k; rw [hsc.2.2.2.2.2.1]; simp [beq_iff_eq])
      have hzero : ((y.filter (fun F => F.contains u && (F.length == 3))).map (fun F => squanderFace F.length)).sum = 0 := by
        have : ∀ l : List (List Nat), (∀ F ∈ l, F.length = 3) → (l.map (fun F => squanderFace F.length)).sum = 0 := by
          intro l hl; induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons, hl a (List.mem_cons_self ..)]
            rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]; rfl
        exact this _ (fun F hF => beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hF).2).2)
      rw [hzero, Nat.zero_add] at h
      exact h
    have hmTQ_sum : res.2.2.2.2.2.2.2.2 + maskSum y.length d res.2.2.2.2.2.2.1 =
        (((g.facesAt v).filter triOrQuad).map w).sum := by
      have h := hmask_sum_eq res.2.2.2.2.2.2.1 (fun n => n == 3 || n == 4) (by
        intro k; rw [hsc.2.2.2.2.2.2.1]; simp [Bool.or_eq_true, beq_iff_eq])
      have hfilt_eq : (g.facesAt v).filter (fun f => f.vertices.length == 3 || f.vertices.length == 4) =
          (g.facesAt v).filter triOrQuad := by
        apply List.filter_congr
        intro f hf
        have := hlen_g f (minGraphProps5 hmgp hv_g hf)
        unfold triOrQuad; cases h3 : (f.vertices.length == 3) <;> cases h4 : (f.vertices.length == 4) <;> simp_all <;> omega
      rw [hfilt_eq] at h
      simpa [hsc.2.2.2.2.2.2.2.2] using h
    -- Now verify every element of `vertReqsS7 y u`!
    intro r hr
    unfold vertReqsS7 at hr
    change r ∈ (let (t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ) := res; _) at hr
    dsimp only at hr
    set r0 := if res.2.2.2.2.2.2.2.1 < squanderVertexS7 res.1 res.2.1 res.2.2.1 res.2.2.2.1
        then [(res.2.2.2.2.1, squanderVertexS7 res.1 res.2.1 res.2.2.1 res.2.2.2.1 - res.2.2.2.2.2.2.2.1)] else []
    have hr0_ok : ∀ r' ∈ r0, r'.2 ≤ maskSum y.length d r'.1 := by
      intro r' hr'
      change r' ∈ (if _ then _ else _) at hr'
      split at hr'
      · simp only [List.mem_singleton] at hr'; subst hr'
        have htot := hadmTot v hv_g
        rw [← ht_eq, ← hq_eq, ← hr5_eq, ← hr6_eq, ← hmAll_sum] at htot
        dsimp only; omega
      · cases hr'
    have hvt : vertextype g v = (res.1, res.2.1, res.2.2.1 + res.2.2.2.1) := by
      unfold vertextype; rw [ht_eq, hq_eq, hr_eq]
    -- Peel r2 -> r1 -> r0
    set r1 := if res.1 == 5 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1 then (res.2.2.2.2.2.1, excessTCount) :: r0
        else if res.1 == 2 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1 then (res.2.2.2.2.2.1, 1734) :: r0
        else if res.1 == 4 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1 then (res.2.2.2.2.2.1, 535) :: r0
        else r0
    have hr1_ok : ∀ r' ∈ r1, r'.2 ≤ maskSum y.length d r'.1 := by
      intro r' hr'
      change r' ∈ (if _ then _ else _) at hr'
      by_cases c1 : (res.1 == 5 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1) = true
      · rw [if_pos c1] at hr'
        rcases List.mem_cons.mp hr' with rfl | hm
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          rw [hmTri_sum]; exact hadm3 v hv_g (by rw [hvt, c1.1.1, c1.1.2, c1.2])
        · exact hr0_ok r' hm
      · rw [if_neg c1] at hr'
        by_cases c2 : (res.1 == 2 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1) = true
        · rw [if_pos c2] at hr'
          rcases List.mem_cons.mp hr' with rfl | hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at c2
            rw [hmTri_sum]; exact hadmTri.1 v hv_g (by rw [hvt, c2.1.1, c2.1.2, c2.2])
          · exact hr0_ok r' hm
        · rw [if_neg c2] at hr'
          by_cases c3 : (res.1 == 4 && res.2.1 == 0 && res.2.2.1 + res.2.2.2.1 == 1) = true
          · rw [if_pos c3] at hr'
            rcases List.mem_cons.mp hr' with rfl | hm
            · simp only [Bool.and_eq_true, beq_iff_eq] at c3
              rw [hmTri_sum]; exact hadmTri.2 v hv_g (by rw [hvt, c3.1.1, c3.1.2, c3.2])
            · exact hr0_ok r' hm
          · rw [if_neg c3] at hr'
            exact hr0_ok r' hr'
    by_cases d1 : (res.1 == 3 && res.2.1 == 1 && res.2.2.1 + res.2.2.2.1 == 1 && decide (res.2.2.2.2.2.2.2.2 < 3164)) = true
    · rw [if_pos d1] at hr
      rcases List.mem_cons.mp hr with rfl | hm
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d1
        have h := hadmTQ.1 v hv_g (by rw [hvt, d1.1.1.1, d1.1.1.2, d1.1.2])
        rw [← hmTQ_sum] at h; exact Nat.sub_le_iff_le_add'.mpr h
      · exact hr1_ok r hm
    · rw [if_neg d1] at hr
      by_cases d2 : (res.1 == 2 && res.2.1 == 2 && res.2.2.1 + res.2.2.2.1 == 1 && decide (res.2.2.2.2.2.2.2.2 < 7667)) = true
      · rw [if_pos d2] at hr
        rcases List.mem_cons.mp hr with rfl | hm
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d2
          have h := hadmTQ.2.1 v hv_g (by rw [hvt, d2.1.1.1, d2.1.1.2, d2.1.2])
          rw [← hmTQ_sum] at h; exact Nat.sub_le_iff_le_add'.mpr h
        · exact hr1_ok r hm
      · rw [if_neg d2] at hr
        by_cases d3 : (res.1 == 2 && res.2.1 == 1 && res.2.2.1 + res.2.2.2.1 == 2 && decide (res.2.2.2.2.2.2.2.2 < 2664)) = true
        · rw [if_pos d3] at hr
          rcases List.mem_cons.mp hr with rfl | hm
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d3
            have h := hadmTQ.2.2 v hv_g (by rw [hvt, d3.1.1.1, d3.1.1.2, d3.1.2])
            rw [← hmTQ_sum] at h; exact Nat.sub_le_iff_le_add'.mpr h
          · exact hr1_ok r hm
        · rw [if_neg d3] at hr
          exact hr1_ok r hr
  -- Combine with `greedy1Cover_sound` and `greedy2Cover_sound`!
  unfold isTameTightS7Fgraph
  dsimp only
  rw [if_neg (by omega)]
  set reqs := sortReqsDesc ((fgraphVerts y).flatMap (vertReqsS7 y))
  have hall_reqs : ∀ r ∈ reqs, r.2 ≤ maskSum y.length d r.1 := by
    intro r hr
    have hm := mem_sortReqsDesc hr
    obtain ⟨u, hu, hru⟩ := List.mem_flatMap.mp hm
    exact hreq_valid u hu r hru
  rw [anySeed1CoverExceeds_false y.length (baseSquanderSum y) d reqs hall_reqs htotal_lt 8 reqs hall_reqs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs2 := greedy2Cover_sound y.length d reqs hall_reqs 0 0 0 (by simp) (by simp [maskSum])
  rw [if_neg (by omega)]

/-- **Exact S7 Archive Filter Bridge**: any `PlaneGraph` satisfying `tameTightS7 g`
that is isomorphic to a graph in `tameArchiveLists` is ALREADY isomorphic to a graph
in the 84%-smaller `tameArchiveListsS7`! -/
theorem tameTightS7_iso_mem_s7 :
    ∀ g : Graph, PlaneGraphs g → tameTightS7 g →
      inIso g.fgraph {y | y ∈ tameArchiveLists} →
      inIso g.fgraph {y | y ∈ tameArchiveListsS7} := by
  intro g hpg ht ⟨y, hy, hiso⟩
  refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, hiso⟩
  exact isTameTightS7Fgraph_of_iso hpg ht (goodListArchiveAll y hy) hiso

end Kepler.Text.LP.DenseCore
