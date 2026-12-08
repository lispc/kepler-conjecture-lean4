/-
T11 B-farm entry `4680581274_1x` NLI6 leaf `Leaf1014` (lane `t11-cayley-geom-land-w1`,
2026-12-01). Disjunct 0, atan pattern , box depth 25,
nodes 84. Python-side slack: 0.00572599416.
Packed re-emission (lane `cayley-1x-packed-reemit-w1`, 2026-12-08):
`leafCheck` now goes through the K2 base packed walk
(`Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2.checkNLI6_of_packedK2`);
every statement, the certificate data and the module path are byte-identical
to the landed unpacked leaf (commit 3cb853b84). Cost-only change.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP4680581274_1x
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4680581274_1x
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L4680581274_1x
namespace Leaf1014

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(119663 : Int), 19999⟩, ⟨(321469 : Int), 79999⟩, ⟨(81469 : Int), 19999⟩, ⟨(1249181 : Int), 124999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafHi : Fin 6 → QR := ![⟨(480121 : Int), 79999⟩, ⟨(161469 : Int), 39999⟩, ⟨(164407 : Int), 39999⟩, ⟨(2505889 : Int), 249999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafCq : Fin 6 → QR := ![⟨(958773 : Int), 159999⟩, ⟨(644407 : Int), 159999⟩, ⟨(65469 : Int), 15999⟩, ⟨(5004251 : Int), 499999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 159999⟩, ⟨(1469 : Int), 159999⟩, ⟨(1469 : Int), 79999⟩, ⟨(7527 : Int), 499999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(-7 : Int), 249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 2, 0, dZero, dZero, dZero, dZero, 0, 0, sol0Lit⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 3, 0, ⟨(2447923865237 : Int), 999999999999⟩, ⟨(1223961932619 : Int), 499999999999⟩, ⟨(2446047832729 : Int), 999999999999⟩, ⟨(2449798461099 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 4, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(25 : Int), 12⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 15, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 17, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 12, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 25, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 36, 37, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 35, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 16, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 49, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 53, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 54, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 55, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 11, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 57, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 58, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 59, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 60, 0, ⟨(531657677093 : Int), 199999999999⟩, ⟨(1329144192733 : Int), 499999999999⟩, ⟨(1997350310877 : Int), 999999999999⟩, ⟨(1592449843499 : Int), 499999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(3 : Int), 249⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(7 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(63 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 65, 0, ⟨(2447923865237 : Int), 999999999999⟩, ⟨(1223961932619 : Int), 499999999999⟩, ⟨(2446047832729 : Int), 999999999999⟩, ⟨(2449798461099 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 64, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 63, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 62, 68, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 99⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(126 : Int), 24⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 72, 0, ⟨(250859265513 : Int), 124999999999⟩, ⟨(401374824821 : Int), 199999999999⟩, ⟨(1002292684299 : Int), 499999999999⟩, ⟨(2009160272353 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 71, 73, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 75, 0, ⟨(404564580753 : Int), 199999999999⟩, ⟨(1011411451883 : Int), 499999999999⟩, ⟨(403655793963 : Int), 199999999999⟩, ⟨(2027356653379 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨3, 74, 76, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 70, 77, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 69, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 61, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 81, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 82, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_low (i : Fin 6) : ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, QR.toQ]

theorem cq_high (i : Fin 6) : ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, leafWq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, leafWq, QR.toQ]

noncomputable def ctxC : NLCtx cert := mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

theorem hwP : ∀ i, 0 ≤ (cert.wq i).toQ := by
  intro i
  fin_cases i <;> norm_num [cert, leafWq, QR.toQ]

theorem hpreAll : cert.nodes.all preC = true := by
  decide +kernel

theorem hboxOK : NLI6.dBoxOK cert = true := by
  decide +kernel

theorem hpacked : pCheckFuseSymK2 lit7P755 (wp755 cert) cert = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC cert = true :=
  checkNLI6_of_packedK2 cert hwP hpreAll hboxOK hpacked

theorem leafShape : cert.nodes.map nodeShape = AlignP4680581274_1x.templateShapes0_ := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT4680581274_1x.leafB ⟨1014, by decide⟩).mem x) : SB4680581274_1x.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB4680581274_1x.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB4680581274_1x.rootBox, leafHi, QR.toQ]; norm_num
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT4680581274_1x.leafB ⟨1014, by decide⟩).mem x) : SB4680581274_1x.bankP x := by
  have hm := mem_root hx
  refine Or.inl (SB4680581274_1x.disj_ok_0 hm ?_)
  exact AlignP4680581274_1x.leaf_target_pos0_ cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf1014
end L4680581274_1x
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
