/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT5557288534 — lane `t11-fastwin-fleet-w1` (2026-12-01).

End-to-end assembly for T11 B-farm `5557288534`: `mainEstimate_5557288534_proved`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT5557288534
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf0
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf1
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf2
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf3
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf4
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf5
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf7
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf9
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf10
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf13
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf14
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf15
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf16
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf17
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf18
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf20
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf21
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf22
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf23
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf29
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf30
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf35
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf37
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf38
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf39
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.L5557288534.Leaf41

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace RT5557288534

open Kepler.Text

set_option autoImplicit false

private theorem chunkPos0 (j : Fin 42) (hlo : 0 ≤ j.val) (hhi : j.val < 16) (x : Fin 6 → ℝ) (hx : (CT5557288534.leafB j).mem x) : SB5557288534.bankP x := by
  if h0 : j.val = 0 then
    have hj : j = ⟨0, by decide⟩ := Fin.ext h0
    subst hj; exact L5557288534.Leaf0.target_pos x hx
  else
  if h1 : j.val = 1 then
    have hj : j = ⟨1, by decide⟩ := Fin.ext h1
    subst hj; exact L5557288534.Leaf1.target_pos x hx
  else
  if h2 : j.val = 2 then
    have hj : j = ⟨2, by decide⟩ := Fin.ext h2
    subst hj; exact L5557288534.Leaf2.target_pos x hx
  else
  if h3 : j.val = 3 then
    have hj : j = ⟨3, by decide⟩ := Fin.ext h3
    subst hj; exact L5557288534.Leaf3.target_pos x hx
  else
  if h4 : j.val = 4 then
    have hj : j = ⟨4, by decide⟩ := Fin.ext h4
    subst hj; exact L5557288534.Leaf4.target_pos x hx
  else
  if h5 : j.val = 5 then
    have hj : j = ⟨5, by decide⟩ := Fin.ext h5
    subst hj; exact L5557288534.Leaf5.target_pos x hx
  else
  if h6 : j.val = 6 then
    have hj : j = ⟨6, by decide⟩ := Fin.ext h6
    subst hj; exact L5557288534.Leaf6.target_pos x hx
  else
  if h7 : j.val = 7 then
    have hj : j = ⟨7, by decide⟩ := Fin.ext h7
    subst hj; exact L5557288534.Leaf7.target_pos x hx
  else
  if h8 : j.val = 8 then
    have hj : j = ⟨8, by decide⟩ := Fin.ext h8
    subst hj; exact L5557288534.Leaf8.target_pos x hx
  else
  if h9 : j.val = 9 then
    have hj : j = ⟨9, by decide⟩ := Fin.ext h9
    subst hj; exact L5557288534.Leaf9.target_pos x hx
  else
  if h10 : j.val = 10 then
    have hj : j = ⟨10, by decide⟩ := Fin.ext h10
    subst hj; exact L5557288534.Leaf10.target_pos x hx
  else
  if h11 : j.val = 11 then
    have hj : j = ⟨11, by decide⟩ := Fin.ext h11
    subst hj; exact L5557288534.Leaf11.target_pos x hx
  else
  if h12 : j.val = 12 then
    have hj : j = ⟨12, by decide⟩ := Fin.ext h12
    subst hj; exact L5557288534.Leaf12.target_pos x hx
  else
  if h13 : j.val = 13 then
    have hj : j = ⟨13, by decide⟩ := Fin.ext h13
    subst hj; exact L5557288534.Leaf13.target_pos x hx
  else
  if h14 : j.val = 14 then
    have hj : j = ⟨14, by decide⟩ := Fin.ext h14
    subst hj; exact L5557288534.Leaf14.target_pos x hx
  else
  if h15 : j.val = 15 then
    have hj : j = ⟨15, by decide⟩ := Fin.ext h15
    subst hj; exact L5557288534.Leaf15.target_pos x hx
  else
    omega

private theorem chunkPos1 (j : Fin 42) (hlo : 16 ≤ j.val) (hhi : j.val < 32) (x : Fin 6 → ℝ) (hx : (CT5557288534.leafB j).mem x) : SB5557288534.bankP x := by
  if h16 : j.val = 16 then
    have hj : j = ⟨16, by decide⟩ := Fin.ext h16
    subst hj; exact L5557288534.Leaf16.target_pos x hx
  else
  if h17 : j.val = 17 then
    have hj : j = ⟨17, by decide⟩ := Fin.ext h17
    subst hj; exact L5557288534.Leaf17.target_pos x hx
  else
  if h18 : j.val = 18 then
    have hj : j = ⟨18, by decide⟩ := Fin.ext h18
    subst hj; exact L5557288534.Leaf18.target_pos x hx
  else
  if h19 : j.val = 19 then
    have hj : j = ⟨19, by decide⟩ := Fin.ext h19
    subst hj; exact L5557288534.Leaf19.target_pos x hx
  else
  if h20 : j.val = 20 then
    have hj : j = ⟨20, by decide⟩ := Fin.ext h20
    subst hj; exact L5557288534.Leaf20.target_pos x hx
  else
  if h21 : j.val = 21 then
    have hj : j = ⟨21, by decide⟩ := Fin.ext h21
    subst hj; exact L5557288534.Leaf21.target_pos x hx
  else
  if h22 : j.val = 22 then
    have hj : j = ⟨22, by decide⟩ := Fin.ext h22
    subst hj; exact L5557288534.Leaf22.target_pos x hx
  else
  if h23 : j.val = 23 then
    have hj : j = ⟨23, by decide⟩ := Fin.ext h23
    subst hj; exact L5557288534.Leaf23.target_pos x hx
  else
  if h24 : j.val = 24 then
    have hj : j = ⟨24, by decide⟩ := Fin.ext h24
    subst hj; exact L5557288534.Leaf24.target_pos x hx
  else
  if h25 : j.val = 25 then
    have hj : j = ⟨25, by decide⟩ := Fin.ext h25
    subst hj; exact L5557288534.Leaf25.target_pos x hx
  else
  if h26 : j.val = 26 then
    have hj : j = ⟨26, by decide⟩ := Fin.ext h26
    subst hj; exact L5557288534.Leaf26.target_pos x hx
  else
  if h27 : j.val = 27 then
    have hj : j = ⟨27, by decide⟩ := Fin.ext h27
    subst hj; exact L5557288534.Leaf27.target_pos x hx
  else
  if h28 : j.val = 28 then
    have hj : j = ⟨28, by decide⟩ := Fin.ext h28
    subst hj; exact L5557288534.Leaf28.target_pos x hx
  else
  if h29 : j.val = 29 then
    have hj : j = ⟨29, by decide⟩ := Fin.ext h29
    subst hj; exact L5557288534.Leaf29.target_pos x hx
  else
  if h30 : j.val = 30 then
    have hj : j = ⟨30, by decide⟩ := Fin.ext h30
    subst hj; exact L5557288534.Leaf30.target_pos x hx
  else
  if h31 : j.val = 31 then
    have hj : j = ⟨31, by decide⟩ := Fin.ext h31
    subst hj; exact L5557288534.Leaf31.target_pos x hx
  else
    omega

private theorem chunkPos2 (j : Fin 42) (hlo : 32 ≤ j.val) (hhi : j.val < 42) (x : Fin 6 → ℝ) (hx : (CT5557288534.leafB j).mem x) : SB5557288534.bankP x := by
  if h32 : j.val = 32 then
    have hj : j = ⟨32, by decide⟩ := Fin.ext h32
    subst hj; exact L5557288534.Leaf32.target_pos x hx
  else
  if h33 : j.val = 33 then
    have hj : j = ⟨33, by decide⟩ := Fin.ext h33
    subst hj; exact L5557288534.Leaf33.target_pos x hx
  else
  if h34 : j.val = 34 then
    have hj : j = ⟨34, by decide⟩ := Fin.ext h34
    subst hj; exact L5557288534.Leaf34.target_pos x hx
  else
  if h35 : j.val = 35 then
    have hj : j = ⟨35, by decide⟩ := Fin.ext h35
    subst hj; exact L5557288534.Leaf35.target_pos x hx
  else
  if h36 : j.val = 36 then
    have hj : j = ⟨36, by decide⟩ := Fin.ext h36
    subst hj; exact L5557288534.Leaf36.target_pos x hx
  else
  if h37 : j.val = 37 then
    have hj : j = ⟨37, by decide⟩ := Fin.ext h37
    subst hj; exact L5557288534.Leaf37.target_pos x hx
  else
  if h38 : j.val = 38 then
    have hj : j = ⟨38, by decide⟩ := Fin.ext h38
    subst hj; exact L5557288534.Leaf38.target_pos x hx
  else
  if h39 : j.val = 39 then
    have hj : j = ⟨39, by decide⟩ := Fin.ext h39
    subst hj; exact L5557288534.Leaf39.target_pos x hx
  else
  if h40 : j.val = 40 then
    have hj : j = ⟨40, by decide⟩ := Fin.ext h40
    subst hj; exact L5557288534.Leaf40.target_pos x hx
  else
  if h41 : j.val = 41 then
    have hj : j = ⟨41, by decide⟩ := Fin.ext h41
    subst hj; exact L5557288534.Leaf41.target_pos x hx
  else
    omega

theorem all_leaves (j : Fin 42) (x : Fin 6 → ℝ) (hx : (CT5557288534.leafB j).mem x) : SB5557288534.bankP x := by
  if h0 : j.val < 16 then exact chunkPos0 j (by omega) h0 x hx else
  if h1 : j.val < 32 then exact chunkPos1 j (by omega) h1 x hx else
  exact chunkPos2 j (by omega) j.isLt x hx

/-- **End-to-end kernel proof of `LocalAuto1.mainEstimate_5557288534`**. -/
theorem mainEstimate_5557288534_proved : mainEstimate_5557288534 :=
  SB5557288534.bank_bridge_5557288534 (fun x hx => CT5557288534.coverTree_covers all_leaves x hx)

#print axioms mainEstimate_5557288534_proved

end RT5557288534
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
