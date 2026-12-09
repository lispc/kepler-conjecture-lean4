/-
Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5.NRoot — lane `lp-batchA-close-w2` (2026-12-09).

End-to-end assembly for 161 num1 pinY5 (1611600345x): all 20 certified
leaves in 1 inlined shard block(s) via the top PosTree6, then the
exit theorem `num1cert` on the full y-box (leaves cover 100% of the box,
n_pruned = 0, so no domain hypothesis is needed).

Generated whole-file by `emit_num1.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5.NCommon

namespace Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)

set_option autoImplicit false

namespace Shard00

def shardBox : Box6 := (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6)

private theorem l0 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l1 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l2 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l3 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l4 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1057 : Int), 399⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l5 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(231 : Int), 79⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l6 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1057 : Int), 399⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l7 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(231 : Int), 79⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l8 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1057 : Int), 399⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l9 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(231 : Int), 79⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l10 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(1057 : Int), 399⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l11 : ∀ x, (Box6.mk ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩] ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(231 : Int), 79⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 399⟩] (by decide +kernel) (by decide +kernel)
private theorem l12 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l13 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l14 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l15 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l16 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l17 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l18 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(213 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)
private theorem l19 : ∀ x, (Box6.mk ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]).mem x → 0 < Ncert x :=
  leafBank0 ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩] ![⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(239 : Int), 99⟩, ⟨(113 : Int), 49⟩, ⟨(553 : Int), 199⟩] ![⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 99⟩, ⟨(13 : Int), 49⟩, ⟨(49 : Int), 199⟩] (by decide +kernel) (by decide +kernel)

def shardTree : PosTree6 (fun x => 0 < Ncert x) :=
  PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 0 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l0)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l1))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l2)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l3)))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 5 ⟨(553 : Int), 199⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]⟩ : Box6) l4)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l5))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 5 ⟨(553 : Int), 199⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]⟩ : Box6) l6)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩], ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l7)))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 5 ⟨(553 : Int), 199⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]⟩ : Box6) l8)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l9))
    (PosTree6.node (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 5 ⟨(553 : Int), 199⟩
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(553 : Int), 199⟩]⟩ : Box6) l10)
    (PosTree6.leaf (⟨![⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(553 : Int), 199⟩], ![⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l11)))))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 2 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l12)
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l13))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l14)
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l15)))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 1 ⟨(113 : Int), 49⟩
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l16)
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l17))
    (PosTree6.node (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) 3 ⟨(113 : Int), 49⟩
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(113 : Int), 49⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l18)
    (PosTree6.leaf (⟨![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩], ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]⟩ : Box6) l19))))

theorem shard_covers : shardTree.coversB = true := by rfl

theorem shard_pos (x : Fin 6 → ℝ) (hx : shardBox.mem x) : 0 < Ncert x :=
  PosTree6.covers_point shardTree shard_covers hx

end Shard00

def topTree : PosTree6 (fun x => 0 < Ncert x) :=
  PosTree6.leaf Shard00.shardBox Shard00.shard_pos

theorem topTree_covers : topTree.coversB = true := by rfl

/-- The exit box (exact QR literals: `[2, 2.52]` per slot, `y4 ≤ 2.1771` for c50_2). -/
def rootBox : Box6 where
  lo := ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(63 : Int), 24⟩]
  hi := ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(301 : Int), 99⟩]

theorem hleaf_full (x : Fin 6 → ℝ) (hx : rootBox.mem x) : 0 < Ncert x :=
  PosTree6.covers_point topTree topTree_covers hx

set_option maxHeartbeats 1600000 in
theorem num1cert_161_y5 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      (((2:ℝ)) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      (((2:ℝ)) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      (((2:ℝ)) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      (((2:ℝ)) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      (((2:ℝ)) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      (((63:ℝ)/25) ≤ y6 ∧ y6 ≤ (3.01 : ℝ)) →
    0 < num1 (rho y1 + aC) (rho y2) (rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have hy0 : (0:ℝ) < y1 := by linarith
  have hy1 : (0:ℝ) < y2 := by linarith
  have hy2 : (0:ℝ) < y3 := by linarith
  have hymem : rootBox.mem ![y1, y2, y3, y4, y5, y6] := by
    intro i
    fin_cases i
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h1.1, h1.2]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h2.1, h2.2]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h3.1, h3.2]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h4.1, h4.2]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h5.1, h5.2]
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      norm_num [QR.toQ]
      constructor <;> linarith [h6.1, h6.2]
  have hN : (0:ℝ) < Ncert ![y1, y2, y3, y4, y5, y6] := hleaf_full _ hymem
  rw [Ncert_eq_Zt] at hN
  rw [Zt_eq_target ![y1, y2, y3, y4, y5, y6] (ne_of_gt hy0) (ne_of_gt hy1) (ne_of_gt hy2)] at hN
  have hP12 : (0:ℝ) < y1 * y2 := by nlinarith
  have hP : (0:ℝ) < y1 * y2 * y3 := by nlinarith
  have hP2 : (0:ℝ) < (![y1, y2, y3, y4, y5, y6] 0 * ![y1, y2, y3, y4, y5, y6] 1 * ![y1, y2, y3, y4, y5, y6] 2) ^ 2 := pow_pos hP 2
  have h4 : (0:ℝ) < 4 := by norm_num
  have hkey : (0:ℝ) < 4 * (((![y1, y2, y3, y4, y5, y6] 0 * ![y1, y2, y3, y4, y5, y6] 1 * ![y1, y2, y3, y4, y5, y6] 2) ^ 2 * num1 (ee1 ![y1, y2, y3, y4, y5, y6]) (ee2 ![y1, y2, y3, y4, y5, y6]) (ee3 ![y1, y2, y3, y4, y5, y6]) (xrr (y2) (y3) (y4)) (xrr (y1) (y3) (y5)) (xrr (y1) (y2) (y6))) / 4) := mul_pos h4 hN
  rw [← mul_div_assoc] at hkey
  rw [mul_div_cancel_left₀ _ h4.ne'] at hkey
  -- extract num1 > 0 from `0 < P² · num1` with `0 < P²`
  have hgoal : (0:ℝ) < num1 (ee1 ![y1, y2, y3, y4, y5, y6]) (ee2 ![y1, y2, y3, y4, y5, y6]) (ee3 ![y1, y2, y3, y4, y5, y6]) (xrr (y2) (y3) (y4)) (xrr (y1) (y3) (y5)) (xrr (y1) (y2) (y6)) := by
    by_contra hcon
    push_neg at hcon
    have hc2 : (![y1, y2, y3, y4, y5, y6] 0 * ![y1, y2, y3, y4, y5, y6] 1 * ![y1, y2, y3, y4, y5, y6] 2) ^ 2 * num1 (ee1 ![y1, y2, y3, y4, y5, y6]) (ee2 ![y1, y2, y3, y4, y5, y6]) (ee3 ![y1, y2, y3, y4, y5, y6]) (xrr (y2) (y3) (y4)) (xrr (y1) (y3) (y5)) (xrr (y1) (y2) (y6)) ≤ 0 := by nlinarith [hP2, hcon]
    linarith [hkey, hc2]
  unfold ee1 ee2 ee3 at hgoal
  exact hgoal

#print axioms num1cert_161_y5

end Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5
