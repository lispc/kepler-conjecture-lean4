/-
Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Bridge — lane `ixpotpa-e1-close-w1` (2026-12-08).

End-to-end assembly proving `bank_IXPOTPA`:
* Assembles the four 3D zone theorems (`zone_m1_z0`, `zone_m1_z1`, `zone_m0_z0`, `zone_m0_z1`)
  from the 12 self-contained packed K2 shards (`G3Shard00..11`, 164 certified leaves +
  37 eta-pruned + 19 sym-pruned);
* Proves the algebraic `b3` corner-kill lemma (`b3_kill_of_corner`) for both bands
  (`Band_m1`: `y1 ≥ 2.4635, R = 2.047`; `Band_m0`: `y1 ≥ 2.52, R = 2.064`);
* Combines 2-Band 2×2 pairing, `a ↔ b` symmetry (`g3Fun_symm`), the exact 6D→3D reduction
  (`gamma23Full8X_eq_split` + `gamma3_sub_dih_eq_g3Fun`), and the decoupled `dihY` lower bound
  (`dihY_ge_of_not_b234`) into `bank_IXPOTPA_proved : bank_IXPOTPA`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.IxpotpaGlue126
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard00
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard01
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard02
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard03
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard04
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard05
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard06
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard07
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard08
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard09
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard10
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Shard11

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace IxpotpaE1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Four 3D zone trees assembled from `G3Shard00..11` -/

def topTreeM1Z0 : PosTree3 (zoneProp 1 ⟨(-1 : Int), 999⟩) :=
  (PosTree3.leaf G3Shard00.shardBox G3Shard00.shardShi G3Shard00.shard_pos)

def topTreeM1Z1 : PosTree3 (zoneProp 1 ⟨(13 : Int), 4999⟩) :=
  (PosTree3.node ⟨![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(2047 : Int), 999⟩], ![⟨(63 : Int), 24⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ ![false, false, false] 1 ⟨(27897 : Int), 12499⟩ (PosTree3.node ⟨![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(2047 : Int), 999⟩], ![⟨(63 : Int), 24⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]⟩ ![false, true, false] 2 ⟨(112763 : Int), 49999⟩ (PosTree3.node ⟨![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(2047 : Int), 999⟩], ![⟨(63 : Int), 24⟩, ⟨(27897 : Int), 12499⟩, ⟨(112763 : Int), 49999⟩]⟩ ![false, true, true] 1 ⟨(52897 : Int), 24999⟩ (PosTree3.node ⟨![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(2047 : Int), 999⟩], ![⟨(63 : Int), 24⟩, ⟨(52897 : Int), 24999⟩, ⟨(112763 : Int), 49999⟩]⟩ ![false, true, true] 2 ⟨(215113 : Int), 99999⟩ (PosTree3.leaf G3Shard02.sub0Box G3Shard02.sub0Shi G3Shard02.sub0_pos) (PosTree3.leaf G3Shard03.sub1Box G3Shard03.sub1Shi G3Shard03.sub1_pos)) (PosTree3.leaf G3Shard03.sub0Box G3Shard03.sub0Shi G3Shard03.sub0_pos)) (PosTree3.node ⟨![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(112763 : Int), 49999⟩], ![⟨(63 : Int), 24⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]⟩ ![false, true, false] 2 ⟨(235939 : Int), 99999⟩ (PosTree3.leaf G3Shard01.sub0Box G3Shard01.sub0Shi G3Shard01.sub0_pos) (PosTree3.leaf G3Shard02.sub1Box G3Shard02.sub1Shi G3Shard02.sub1_pos))) (PosTree3.leaf G3Shard01.sub1Box G3Shard01.sub1Shi G3Shard01.sub1_pos))

def topTreeM0Z0 : PosTree3 (zoneProp 0 ⟨(-7 : Int), 1999⟩) :=
  (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩], ![⟨(6627 : Int), 2499⟩, ⟨(258 : Int), 124⟩, ⟨(258 : Int), 124⟩]⟩ ![false, false, false] 0 ⟨(12927 : Int), 4999⟩ (PosTree3.leaf G3Shard04.shardBox G3Shard04.shardShi G3Shard04.shard_pos) (PosTree3.leaf G3Shard05.shardBox G3Shard05.shardShi G3Shard05.shard_pos))

def topTreeM0Z1 : PosTree3 (zoneProp 0 ⟨(51 : Int), 9999⟩) :=
  (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]⟩ ![false, false, false] 1 ⟨(27897 : Int), 12499⟩ (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]⟩ ![false, true, false] 2 ⟨(28297 : Int), 12499⟩ (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(28297 : Int), 12499⟩]⟩ ![false, true, true] 1 ⟨(52897 : Int), 24999⟩ (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(28297 : Int), 12499⟩]⟩ ![false, true, true] 2 ⟨(54097 : Int), 24999⟩ (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(54097 : Int), 24999⟩]⟩ ![false, true, true] 0 ⟨(12927 : Int), 4999⟩ (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(12927 : Int), 4999⟩, ⟨(52897 : Int), 24999⟩, ⟨(54097 : Int), 24999⟩]⟩ ![true, true, true] 1 ⟨(102897 : Int), 49999⟩ (PosTree3.leaf G3Shard07.shardBox G3Shard07.shardShi G3Shard07.shard_pos) (PosTree3.leaf G3Shard11.sub1Box G3Shard11.sub1Shi G3Shard11.sub1_pos)) (PosTree3.node ⟨![⟨(12927 : Int), 4999⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(54097 : Int), 24999⟩]⟩ ![false, true, true] 1 ⟨(102897 : Int), 49999⟩ (PosTree3.node ⟨![⟨(12927 : Int), 4999⟩, ⟨(2 : Int), 0⟩, ⟨(258 : Int), 124⟩], ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(54097 : Int), 24999⟩]⟩ ![false, true, true] 2 ⟨(105697 : Int), 49999⟩ (PosTree3.leaf G3Shard10.sub0Box G3Shard10.sub0Shi G3Shard10.sub0_pos) (PosTree3.leaf G3Shard10.sub1Box G3Shard10.sub1Shi G3Shard10.sub1_pos)) (PosTree3.leaf G3Shard11.sub0Box G3Shard11.sub0Shi G3Shard11.sub0_pos))) (PosTree3.node ⟨![⟨(63 : Int), 24⟩, ⟨(2 : Int), 0⟩, ⟨(54097 : Int), 24999⟩], ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(28297 : Int), 12499⟩]⟩ ![false, true, true] 0 ⟨(12927 : Int), 4999⟩ (PosTree3.leaf G3Shard06.shardBox G3Shard06.shardShi G3Shard06.shard_pos) (PosTree3.leaf G3Shard09.sub1Box G3Shard09.sub1Shi G3Shard09.sub1_pos))) (PosTree3.leaf G3Shard08.sub0Box G3Shard08.sub0Shi G3Shard08.sub0_pos)) (PosTree3.leaf G3Shard09.sub0Box G3Shard09.sub0Shi G3Shard09.sub0_pos)) (PosTree3.leaf G3Shard08.sub1Box G3Shard08.sub1Shi G3Shard08.sub1_pos))

theorem topM1Z0_covers : topTreeM1Z0.coversB = true := by decide +kernel
theorem topM1Z1_covers : topTreeM1Z1.coversB = true := by decide +kernel
theorem topM0Z0_covers : topTreeM0Z0.coversB = true := by decide +kernel
theorem topM0Z1_covers : topTreeM0Z1.coversB = true := by decide +kernel

private theorem zone_eval {m : ℝ} {cTgt : QR} {t : PosTree3 (zoneProp m cTgt)}
    (hcov : t.coversB = true) (hshi : t.shi = ![false, false, false])
    {y1 a b : ℝ}
    (h0l : ((t.box.lo 0).toQ : ℝ) ≤ y1) (h0h : y1 ≤ ((t.box.hi 0).toQ : ℝ))
    (h1l : ((t.box.lo 1).toQ : ℝ) ≤ a) (h1h : a ≤ ((t.box.hi 1).toQ : ℝ))
    (h2l : ((t.box.lo 2).toQ : ℝ) ≤ b) (h2h : b ≤ ((t.box.hi 2).toQ : ℝ))
    (hle : a ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ ((cTgt.toQ : ℚ) : ℝ) < g3Fun m y1 a b := by
  have hmem : t.box.memS t.shi ![y1, a, b] := by
    rw [hshi]
    intro i
    fin_cases i
    · exact ⟨h0l, h0h⟩
    · exact ⟨h1l, h1h⟩
    · exact ⟨h2l, h2h⟩
  exact PosTree3.covers_point t hcov hmem hle

/-- Unordered `(a, b)` wrapper via `g3Fun_symm` and `etaY` symmetry. -/
private theorem etaY_symm23 (y1 a b : ℝ) : etaY y1 a b = etaY y1 b a := by
  unfold etaY etaX
  rw [upsX_symm23]
  congr 1; ring

private theorem zone_symm {m : ℝ} {cTgt : QR} {y1_lo y1_hi Rlo Rhi : ℝ}
    (hord : ∀ y1 u v : ℝ, y1_lo ≤ y1 → y1 ≤ y1_hi → 2 ≤ u → u ≤ Rhi →
      Rlo ≤ v → v ≤ Rhi → u ≤ v →
      etaY y1 u v ^ 2 > (4489 : ℝ) / 2500 ∨ ((cTgt.toQ : ℚ) : ℝ) < g3Fun m y1 u v)
    {y1 a b : ℝ} (hy1l : y1_lo ≤ y1) (hy1h : y1 ≤ y1_hi)
    (hal : 2 ≤ a) (hah : a ≤ Rhi) (hbl : 2 ≤ b) (hbh : b ≤ Rhi)
    (hmax : Rlo ≤ a ∨ Rlo ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ ((cTgt.toQ : ℚ) : ℝ) < g3Fun m y1 a b := by
  by_cases hab : a ≤ b
  · have hbr : Rlo ≤ b := by rcases hmax with h | h <;> linarith
    exact hord y1 a b hy1l hy1h hal hah hbr hbh hab
  · have hba : b ≤ a := le_of_not_ge hab
    have har : Rlo ≤ a := by rcases hmax with h | h <;> linarith
    have h := hord y1 b a hy1l hy1h hbl hbh har hah hba
    rw [etaY_symm23 y1 a b, g3Fun_symm m y1 a b]
    exact h

theorem g3_m1_z0 {y1 a b : ℝ}
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.52)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.047) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.047) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (-10 / 10000 : ℝ) < g3Fun 1 y1 a b := by
  have h := zone_symm (m := 1) (cTgt := ⟨-1, 999⟩) (y1_lo := 2.4635) (y1_hi := 2.52)
    (Rlo := 2) (Rhi := 2.047) (fun y1 u v h1 h2 h3 h4 h5 h6 hle =>
      zone_eval topM1Z0_covers rfl
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z0, G3Shard00.shardBox, PosTree3.box]; norm_num [QR.toQ]; linarith) hle)
    hy1l hy1h hal hah hbl hbh (Or.inl hal)
  have hc : ((⟨(-1 : Int), 999⟩ : QR).toQ : ℝ) = -10 / 10000 := by norm_num [QR.toQ]
  rwa [hc] at h

theorem g3_m1_z1 {y1 a b : ℝ}
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.52)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (hmax : (2.047 : ℝ) ≤ a ∨ (2.047 : ℝ) ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (26 / 10000 : ℝ) < g3Fun 1 y1 a b := by
  have h := zone_symm (m := 1) (cTgt := ⟨13, 4999⟩) (y1_lo := 2.4635) (y1_hi := 2.52)
    (Rlo := 2.047) (Rhi := 2.46352) (fun y1 u v h1 h2 h3 h4 h5 h6 hle =>
      zone_eval topM1Z1_covers rfl
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM1Z1, PosTree3.box]; norm_num [QR.toQ]; linarith) hle)
    hy1l hy1h hal hah hbl hbh hmax
  have hc : ((⟨(13 : Int), 4999⟩ : QR).toQ : ℝ) = 26 / 10000 := by norm_num [QR.toQ]
  rwa [hc] at h

theorem g3_m0_z0 {y1 a b : ℝ}
    (hy1l : (2.52 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.064) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.064) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (-35 / 10000 : ℝ) < g3Fun 0 y1 a b := by
  have h := zone_symm (m := 0) (cTgt := ⟨-7, 1999⟩) (y1_lo := 2.52) (y1_hi := 2.6508)
    (Rlo := 2) (Rhi := 2.064) (fun y1 u v h1 h2 h3 h4 h5 h6 hle =>
      zone_eval topM0Z0_covers rfl
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z0, PosTree3.box]; norm_num [QR.toQ]; linarith) hle)
    hy1l hy1h hal hah hbl hbh (Or.inl hal)
  have hc : ((⟨(-7 : Int), 1999⟩ : QR).toQ : ℝ) = -35 / 10000 := by norm_num [QR.toQ]
  rwa [hc] at h

theorem g3_m0_z1 {y1 a b : ℝ}
    (hy1l : (2.52 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (hmax : (2.064 : ℝ) ≤ a ∨ (2.064 : ℝ) ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (51 / 10000 : ℝ) < g3Fun 0 y1 a b := by
  have h := zone_symm (m := 0) (cTgt := ⟨51, 9999⟩) (y1_lo := 2.52) (y1_hi := 2.6508)
    (Rlo := 2.064) (Rhi := 2.46352) (fun y1 u v h1 h2 h3 h4 h5 h6 hle =>
      zone_eval topM0Z1_covers rfl
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith)
        (by dsimp [topTreeM0Z1, PosTree3.box]; norm_num [QR.toQ]; linarith) hle)
    hy1l hy1h hal hah hbl hbh hmax
  have hc : ((⟨(51 : Int), 9999⟩ : QR).toQ : ℝ) = 51 / 10000 := by norm_num [QR.toQ]
  rwa [hc] at h

/-! ## 2. Pure rational `b3` corner-kill lemma (Band `m=1` & Band `m=0`) -/

private theorem b3_kill_of_corner {x1_lo R2 : ℝ}
    (hx1_lo : 4 ≤ x1_lo) (hR2_hi : R2 ≤ 5)
    (hd_pos : 0 < 16 + x1_lo - 4 * R2)
    (hu_pos : 0 < 4 * R2 - x1_lo)
    (hkey : 100 * (4 * R2 - x1_lo) ^ 2 < 407 * (16 + x1_lo - 4 * R2) ^ 2)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hx1 : x1_lo ≤ y1 * y1)
    (hx2l : 4 ≤ y2 * y2) (hx2h : y2 * y2 ≤ R2)
    (hx3l : 4 ≤ y3 * y3) (hx3h : y3 * y3 ≤ R2)
    (hx4 : 8 ≤ y4 * y4)
    (hx5l : 4 ≤ y5 * y5) (hx5h : y5 * y5 ≤ R2)
    (hx6l : 4 ≤ y6 * y6) (hx6h : y6 * y6 ≤ R2)
    (hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1_pos : 0 < x1 := by linarith
  set a := R2 - x2; set b := R2 - x6; set c := R2 - x3; set d := R2 - x5
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hba_le : (b - a) * (c - d) ≤ (a + b) * 1 := by
    have hcd_hi : c - d ≤ 1 := by linarith
    have hcd_lo : -1 ≤ c - d := by linarith
    nlinarith
  have hd4_id : -deltaX4 x1 x2 x3 x4 x5 x6 - x1 * (16 + x1_lo - 4 * R2) =
      x1 * (2 * (x4 - 8) + (x1 - x1_lo) + (a + b + c + d)) - (b - a) * (c - d) := by
    dsimp only [a, b, c, d]; unfold deltaX4; ring
  have hd4_lb : x1 * (16 + x1_lo - 4 * R2) ≤ -deltaX4 x1 x2 x3 x4 x5 x6 := by
    nlinarith [hd4_id, hba_le]
  have hu1_id : upsX x1 x2 x6 = x1 * (4 * R2 - x1 - 2 * (a + b)) - (x2 - x6) ^ 2 := by
    dsimp only [a, b]; unfold upsX; ring
  have hu2_id : upsX x1 x3 x5 = x1 * (4 * R2 - x1 - 2 * (c + d)) - (x3 - x5) ^ 2 := by
    dsimp only [c, d]; unfold upsX; ring
  have hu1_ub : upsX x1 x2 x6 ≤ x1 * (4 * R2 - x1_lo) := by
    nlinarith [hu1_id, sq_nonneg (x2 - x6)]
  have hu2_ub : upsX x1 x3 x5 ≤ x1 * (4 * R2 - x1_lo) := by
    nlinarith [hu2_id, sq_nonneg (x3 - x5)]
  have hU_ub : upsX x1 x2 x6 * upsX x1 x3 x5 ≤ x1 ^ 2 * (4 * R2 - x1_lo) ^ 2 := by
    have hmul := mul_le_mul hu1_ub hu2_ub (le_of_lt hups2) (by nlinarith)
    nlinarith
  have hd4_sq : x1 ^ 2 * (16 + x1_lo - 4 * R2) ^ 2 ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    have hd_nn : 0 ≤ x1 * (16 + x1_lo - 4 * R2) := mul_nonneg (le_of_lt hx1_pos) (le_of_lt hd_pos)
    have h1 : (x1 * (16 + x1_lo - 4 * R2)) ^ 2 ≤ (-deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 := by
      nlinarith [hd4_lb, hd_nn]
    nlinarith
  have hstrict : 100 * (upsX x1 x2 x6 * upsX x1 x3 x5) < 407 * deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    have hsq_pos : 0 < x1 ^ 2 := sq_pos_of_pos hx1_pos
    have hmid : 100 * (x1 ^ 2 * (4 * R2 - x1_lo) ^ 2) <
        407 * (x1 ^ 2 * (16 + x1_lo - 4 * R2) ^ 2) := by nlinarith
    nlinarith
  have hid := four_x1_delta_add_d4_sq x1 x2 x3 x4 x5 x6
  simp only [yOfX, x1DeltaX, delta4SquaredX]
  linarith

private theorem b3_kill_m1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (2.4635 : ℝ) ≤ y1) (hy2l : (2 : ℝ) ≤ y2) (hy2h : y2 ≤ 2.047)
    (hy3l : (2 : ℝ) ≤ y3) (hy3h : y3 ≤ 2.047) (hy4 : Real.sqrt 8 ≤ y4)
    (hy5l : (2 : ℝ) ≤ y5) (hy5h : y5 ≤ 2.047) (hy6l : (2 : ℝ) ≤ y6) (hy6h : y6 ≤ 2.047)
    (hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  have hx4 : (8 : ℝ) ≤ y4 * y4 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    have hsq := mul_le_mul hy4 hy4 h0 (le_trans h0 hy4)
    rw [Real.mul_self_sqrt (by norm_num)] at hsq; exact hsq
  exact b3_kill_of_corner (x1_lo := 2.4635 * 2.4635) (R2 := 2.047 * 2.047)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    hx4 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hups1 hups2

private theorem b3_kill_m0 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (2.52 : ℝ) ≤ y1) (hy2l : (2 : ℝ) ≤ y2) (hy2h : y2 ≤ 2.064)
    (hy3l : (2 : ℝ) ≤ y3) (hy3h : y3 ≤ 2.064) (hy4 : Real.sqrt 8 ≤ y4)
    (hy5l : (2 : ℝ) ≤ y5) (hy5h : y5 ≤ 2.064) (hy6l : (2 : ℝ) ≤ y6) (hy6h : y6 ≤ 2.064)
    (hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  have hx4 : (8 : ℝ) ≤ y4 * y4 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    have hsq := mul_le_mul hy4 hy4 h0 (le_trans h0 hy4)
    rw [Real.mul_self_sqrt (by norm_num)] at hsq; exact hsq
  exact b3_kill_of_corner (x1_lo := 2.52 * 2.52) (R2 := 2.064 * 2.064)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    hx4 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hups1 hups2

/-! ## 3. Main theorem: `bank_IXPOTPA_proved : bank_IXPOTPA` -/

/-- **Complete zero-sorry proof of `bank_IXPOTPA`** via E1 6D→3D Möbius reduction. -/
theorem bank_IXPOTPA_proved : bank_IXPOTPA := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l _h4h h5l h5h h6l h6h
  have hs126 := bank_proj_slab y1 y2 y6 h1l h1h h2l h2h h6l h6h
  have hs135 := bank_proj_slab y1 y3 y5 h1l h1h h3l h3h h5l h5h
  have hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_slab y1 y2 y6 hs126.1 hs126.2.1 hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1 hs126.2.2.2.2.2
  have hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    upsX_pos_slab y1 y3 y5 hs135.1 hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2
  by_cases hb1 : deltaY y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inl hb1
  by_cases hb2 : delta4Y y1 y2 y3 y4 y5 y6 > 0
  · exact Or.inr (Or.inl hb2)
  by_cases hb3 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inl hb3))
  by_cases hb4 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 >
      6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inr (Or.inl hb4)))
  by_cases hb5 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb5))))
  by_cases hb6 : eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb6)))))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
  have he5 : ¬ (etaY y1 y2 y6 ^ 2 > 1.34 ^ 2) := hb5
  have he6 : ¬ (etaY y1 y3 y5 ^ 2 > 1.34 ^ 2) := hb6
  have he5q : ¬ (etaY y1 y2 y6 ^ 2 > (4489 : ℝ) / 2500) := by
    have e : (1.34 : ℝ) ^ 2 = 4489 / 2500 := by norm_num
    rwa [← e]
  have he6q : ¬ (etaY y1 y3 y5 ^ 2 > (4489 : ℝ) / 2500) := by
    have e : (1.34 : ℝ) ^ 2 = 4489 / 2500 := by norm_num
    rwa [← e]
  have hdom1 := g3_domain_pos y1 y2 y6 hs126.1 hs126.2.1 hs126.2.2.1 hs126.2.2.2.1
    hs126.2.2.2.2.1 hs126.2.2.2.2.2 he5
  have hdom2 := g3_domain_pos y1 y3 y5 hs135.1 hs135.2.1 hs135.2.2.1 hs135.2.2.2.1
    hs135.2.2.2.2.1 hs135.2.2.2.2.2 he6
  have hdih := dihY_ge_of_not_b234 y1 y2 y3 y4 y5 y6 (mul_pos hups1 hups2) hb2 hb3 hb4
  have hsplit : yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      g3Fun (h0cut y1) y1 y2 y6 + g3Fun (h0cut y1) y1 y3 y5 +
        0.008 * dihY y1 y2 y3 y4 y5 y6 := by
    unfold yOfX dihY
    rw [gamma23Full8X_eq_split,
      gamma3_sub_dih_eq_g3Fun (h0cut y1) y1 y2 y6 (by linarith) (by linarith) (by linarith)
        hdom1.1 hdom1.2.1 hdom1.2.2.1 hdom1.2.2.2.1 hdom1.2.2.2.2,
      gamma3_sub_dih_eq_g3Fun (h0cut y1) y1 y3 y5 (by linarith) (by linarith) (by linarith)
        hdom2.1 hdom2.2.1 hdom2.2.2.1 hdom2.2.2.2.1 hdom2.2.2.2.2]
  rw [hsplit]
  by_cases hcut : y1 ≤ 2.52
  · have hm : h0cut y1 = 1 := by
      unfold h0cut h0; rw [if_pos (by linarith)]
    rw [hm]
    by_cases h1in : y2 ≤ 2.047 ∧ y6 ≤ 2.047
    · by_cases h2in : y3 ≤ 2.047 ∧ y5 ≤ 2.047
      · exact absurd (b3_kill_m1 hs126.1 h2l h1in.1 h3l h2in.1 h4l h5l h2in.2 h6l h1in.2 hups1 hups2) hb3
      · have hg1 := (g3_m1_z0 hs126.1 hcut h2l h1in.1 h6l h1in.2).resolve_left he5q
        have h2out : (2.047 : ℝ) ≤ y3 ∨ (2.047 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.047
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m1_z1 hs135.1 hcut hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith
    · have h1out : (2.047 : ℝ) ≤ y2 ∨ (2.047 : ℝ) ≤ y6 := by
        by_cases h : y2 ≤ 2.047
        · exact Or.inr (le_of_not_ge (fun h6' => h1in ⟨h, h6'⟩))
        · exact Or.inl (le_of_not_ge h)
      have hg1 := (g3_m1_z1 hs126.1 hcut hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1 hs126.2.2.2.2.2 h1out).resolve_left he5q
      by_cases h2in : y3 ≤ 2.047 ∧ y5 ≤ 2.047
      · have hg2 := (g3_m1_z0 hs135.1 hcut h3l h2in.1 h5l h2in.2).resolve_left he6q
        linarith
      · have h2out : (2.047 : ℝ) ≤ y3 ∨ (2.047 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.047
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m1_z1 hs135.1 hcut hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith
  · have hy1_ge : (2.52 : ℝ) ≤ y1 := le_of_not_ge hcut
    have hm : h0cut y1 = 0 := by
      unfold h0cut h0; rw [if_neg (by linarith)]
    rw [hm]
    by_cases h1in : y2 ≤ 2.064 ∧ y6 ≤ 2.064
    · by_cases h2in : y3 ≤ 2.064 ∧ y5 ≤ 2.064
      · exact absurd (b3_kill_m0 hy1_ge h2l h1in.1 h3l h2in.1 h4l h5l h2in.2 h6l h1in.2 hups1 hups2) hb3
      · have hg1 := (g3_m0_z0 hy1_ge hs126.2.1 h2l h1in.1 h6l h1in.2).resolve_left he5q
        have h2out : (2.064 : ℝ) ≤ y3 ∨ (2.064 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.064
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m0_z1 hy1_ge hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith
    · have h1out : (2.064 : ℝ) ≤ y2 ∨ (2.064 : ℝ) ≤ y6 := by
        by_cases h : y2 ≤ 2.064
        · exact Or.inr (le_of_not_ge (fun h6' => h1in ⟨h, h6'⟩))
        · exact Or.inl (le_of_not_ge h)
      have hg1 := (g3_m0_z1 hy1_ge hs126.2.1 hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1 hs126.2.2.2.2.2 h1out).resolve_left he5q
      by_cases h2in : y3 ≤ 2.064 ∧ y5 ≤ 2.064
      · have hg2 := (g3_m0_z0 hy1_ge hs135.2.1 h3l h2in.1 h5l h2in.2).resolve_left he6q
        linarith
      · have h2out : (2.064 : ℝ) ≤ y3 ∨ (2.064 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.064
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m0_z1 hy1_ge hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith

#print axioms g3_m1_z0
#print axioms g3_m1_z1
#print axioms g3_m0_z0
#print axioms g3_m0_z1
#print axioms bank_IXPOTPA_proved

end IxpotpaE1
end NLI6
end Kepler.Text.TaylorSecond
