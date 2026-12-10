import Kepler.Text.TaylorSecond.NLI6.MeasureBase

namespace Kepler.Text.TaylorSecond
namespace NLI6
open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI dOne dTwo dHalf)
set_option autoImplicit false

def tinyM6 : NLICert6 where
  lo := fun _ => ⟨(1 : Int), 3⟩
  hi := fun _ => dHalf
  cq := fun _ => ⟨(3 : Int), 7⟩
  wq := fun _ => ⟨(1 : Int), 7⟩
  nodes := [
    ⟨0, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, dOne, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, dTwo, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, dHalf, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 3⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 7⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 15⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 63⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(3 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 10, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 11, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 12, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 13, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 14, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 15, 4, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 16, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 18, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 19, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 20, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 21, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 23, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 29, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 27, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 34, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 32, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 1, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨8, 40, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 47, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 44, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 50, 45, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 52, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
  ]
theorem tinyM6Check : checkNLI6 pre6 tinyM6 = true := by decide +kernel
#print axioms tinyM6Check
end NLI6
end Kepler.Text.TaylorSecond
