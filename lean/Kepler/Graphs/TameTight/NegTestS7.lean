/-
Pure-kernel negative controls and `#print axioms` audit for
`Kepler.Graphs.TameTight.{Defs,CheckerS7,SoundS7}`.

Verifies:
1. NegControl 1: `checkPackedIsoDagS7` REJECTS bogus B1 pruning on `Seed 2` (Pent seed).
2. NegControl 2: `checkPackedIsoDagS7` REJECTS bogus B2 single-vertex pruning on `Seed 2` (`v = 0`).
3. NegControl 3: `checkPackedIsoDagS7` REJECTS invalid denominator `D = 0` in `b2FarkasCheckS7`.
4. NegControl 4: `b2FarkasCheckS7` REJECTS out-of-range vertex dual `v = 99` on `Seed 2`.
5. NegControl 5: `checkPackedIsoDagS7` REJECTS bogus final-archive claim on non-final `Seed 2`.
6. Standalone `#print axioms` on `tameTightS7_imp_tame`, `b2RowInfoS7_sound`,
   `b2FarkasCheckS7_sound_plane0`, `same_p_tame_tight_of_packed_isodag_s7`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Graphs.TameTight.SoundS7

namespace Kepler.Graphs.TameTight.NegTestS7
open Kepler.Graphs Kepler.Graphs.TameTight

theorem neg1_reject_bogus_b1_seed2 :
    pruneB1S7 (Seed 2) = false := by decide +kernel

theorem neg2_reject_bogus_b2_single_seed2 :
    b2SingleFastS7 2 (Seed 2) 0 = false := by decide +kernel

theorem neg3_reject_zero_denom_farkas :
    b2FarkasCheckS7 2 (Seed 2) 0 [(0, 1)] = false := by decide +kernel

theorem neg4_reject_oob_vertex_farkas :
    b2FarkasCheckS7 2 (Seed 2) 1 [(99, 1)] = false := by decide +kernel

theorem neg5_reject_bogus_final_word_seed2 :
    checkPackedIsoDagS7 2 [] [] (Seed 2) [6] = false := by decide +kernel

theorem pos_table_s7_spotchecks :
    squanderVertexS7Fast 4 0 1 0 = 5915 ∧
    squanderVertexS7Fast 3 1 1 0 = 8963 ∧
    squanderVertexS7Fast 3 0 2 0 = 11819 ∧
    squanderVertexS7Fast 2 0 3 0 = 15410 ∧
    squanderVertexS7Fast 1 3 1 0 = 15410 ∧
    squanderVertexS7Fast 2 1 1 1 = 15410 := by decide +kernel

#print axioms Kepler.Graphs.TameTight.tameTightS7_imp_tame
#print axioms Kepler.Graphs.TameTight.b2RowInfoS7_sound
#print axioms Kepler.Graphs.TameTight.b2FarkasCheckS7_sound_plane0
#print axioms Kepler.Graphs.TameTight.same_p_tame_tight_of_packed_isodag_s7
#print axioms neg1_reject_bogus_b1_seed2

end Kepler.Graphs.TameTight.NegTestS7
