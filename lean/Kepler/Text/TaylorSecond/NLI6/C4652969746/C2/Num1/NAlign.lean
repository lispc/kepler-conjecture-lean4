/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1.NAlign — lane `lp-batchA-close-w2` (2026-12-09).

Shape-generic positional fold over the 64-node polynomial DAG
(single combo: no atan nodes, hence a single fixed shape list).

Generated whole-file by `emit_num1.py`. Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignKit
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1.N

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
  (PShape6 Shape6 posOkS posOkSB posOkS_of_posOkSB FoldPS FoldPS_step fStepPS nodeShape)

set_option autoImplicit false

def ps0 : PShape6 := ⟨⟨0, 0, 0, ⟨(0 : Int), 0⟩⟩, 0, 0⟩
def ps1 : PShape6 := ⟨⟨1, 0, 0, dZero⟩, 0, 0⟩
def ps2 : PShape6 := ⟨⟨1, 1, 0, dZero⟩, 0, 1⟩
def ps3 : PShape6 := ⟨⟨1, 2, 0, dZero⟩, 0, 2⟩
def ps4 : PShape6 := ⟨⟨1, 3, 0, dZero⟩, 0, 3⟩
def ps5 : PShape6 := ⟨⟨1, 4, 0, dZero⟩, 0, 4⟩
def ps6 : PShape6 := ⟨⟨1, 5, 0, dZero⟩, 0, 5⟩
def ps7 : PShape6 := ⟨⟨7, 1, 0, dZero⟩, 5, 6⟩
def ps8 : PShape6 := ⟨⟨0, 0, 0, ⟨(2 : Int), 0⟩⟩, 7, 7⟩
def ps9 : PShape6 := ⟨⟨0, 0, 0, ⟨(25 : Int), 12⟩⟩, 8, 8⟩
def ps10 : PShape6 := ⟨⟨4, 9, 7, dZero⟩, 0, 2⟩
def ps11 : PShape6 := ⟨⟨0, 0, 0, ⟨(1 : Int), 0⟩⟩, 10, 10⟩
def ps12 : PShape6 := ⟨⟨3, 1, 8, dZero⟩, 10, 3⟩
def ps13 : PShape6 := ⟨⟨4, 10, 12, dZero⟩, 2, 0⟩
def ps14 : PShape6 := ⟨⟨2, 11, 13, dZero⟩, 2, 0⟩
def ps15 : PShape6 := ⟨⟨0, 0, 0, ⟨(-39 : Int), 124⟩⟩, 14, 14⟩
def ps16 : PShape6 := ⟨⟨2, 14, 15, dZero⟩, 1, 0⟩
def ps17 : PShape6 := ⟨⟨3, 2, 8, dZero⟩, 14, 8⟩
def ps18 : PShape6 := ⟨⟨4, 10, 17, dZero⟩, 7, 0⟩
def ps19 : PShape6 := ⟨⟨2, 11, 18, dZero⟩, 7, 0⟩
def ps20 : PShape6 := ⟨⟨3, 3, 8, dZero⟩, 16, 11⟩
def ps21 : PShape6 := ⟨⟨4, 10, 20, dZero⟩, 10, 0⟩
def ps22 : PShape6 := ⟨⟨2, 11, 21, dZero⟩, 10, 0⟩
def ps23 : PShape6 := ⟨⟨4, 1, 2, dZero⟩, 21, 20⟩
def ps24 : PShape6 := ⟨⟨4, 23, 3, dZero⟩, 0, 20⟩
def ps25 : PShape6 := ⟨⟨3, 2, 3, dZero⟩, 22, 21⟩
def ps26 : PShape6 := ⟨⟨0, 0, 0, ⟨(4 : Int), 0⟩⟩, 25, 25⟩
def ps27 : PShape6 := ⟨⟨4, 26, 1, dZero⟩, 0, 25⟩
def ps28 : PShape6 := ⟨⟨4, 4, 4, dZero⟩, 23, 23⟩
def ps29 : PShape6 := ⟨⟨4, 25, 25, dZero⟩, 3, 3⟩
def ps30 : PShape6 := ⟨⟨3, 28, 29, dZero⟩, 1, 0⟩
def ps31 : PShape6 := ⟨⟨4, 27, 30, dZero⟩, 3, 0⟩
def ps32 : PShape6 := ⟨⟨3, 1, 3, dZero⟩, 30, 28⟩
def ps33 : PShape6 := ⟨⟨4, 26, 2, dZero⟩, 6, 30⟩
def ps34 : PShape6 := ⟨⟨4, 5, 5, dZero⟩, 28, 28⟩
def ps35 : PShape6 := ⟨⟨4, 32, 32, dZero⟩, 2, 2⟩
def ps36 : PShape6 := ⟨⟨3, 34, 35, dZero⟩, 1, 0⟩
def ps37 : PShape6 := ⟨⟨4, 33, 36, dZero⟩, 3, 0⟩
def ps38 : PShape6 := ⟨⟨3, 1, 2, dZero⟩, 36, 35⟩
def ps39 : PShape6 := ⟨⟨4, 26, 3, dZero⟩, 12, 35⟩
def ps40 : PShape6 := ⟨⟨4, 6, 6, dZero⟩, 33, 33⟩
def ps41 : PShape6 := ⟨⟨4, 38, 38, dZero⟩, 2, 2⟩
def ps42 : PShape6 := ⟨⟨3, 40, 41, dZero⟩, 1, 0⟩
def ps43 : PShape6 := ⟨⟨4, 39, 42, dZero⟩, 3, 0⟩
def ps44 : PShape6 := ⟨⟨0, 0, 0, ⟨(8 : Int), 0⟩⟩, 43, 43⟩
def ps45 : PShape6 := ⟨⟨4, 44, 24, dZero⟩, 0, 20⟩
def ps46 : PShape6 := ⟨⟨0, 0, 0, ⟨(16 : Int), 0⟩⟩, 45, 45⟩
def ps47 : PShape6 := ⟨⟨4, 46, 24, dZero⟩, 0, 22⟩
def ps48 : PShape6 := ⟨⟨4, 47, 19, dZero⟩, 0, 28⟩
def ps49 : PShape6 := ⟨⟨3, 43, 45, dZero⟩, 5, 3⟩
def ps50 : PShape6 := ⟨⟨4, 49, 22, dZero⟩, 0, 27⟩
def ps51 : PShape6 := ⟨⟨3, 31, 45, dZero⟩, 19, 5⟩
def ps52 : PShape6 := ⟨⟨4, 51, 16, dZero⟩, 0, 35⟩
def ps53 : PShape6 := ⟨⟨2, 48, 50, dZero⟩, 4, 2⟩
def ps54 : PShape6 := ⟨⟨2, 53, 52, dZero⟩, 0, 1⟩
def ps55 : PShape6 := ⟨⟨4, 37, 54, dZero⟩, 17, 0⟩
def ps56 : PShape6 := ⟨⟨4, 37, 37, dZero⟩, 18, 18⟩
def ps57 : PShape6 := ⟨⟨4, 19, 56, dZero⟩, 37, 0⟩
def ps58 : PShape6 := ⟨⟨3, 43, 31, dZero⟩, 14, 26⟩
def ps59 : PShape6 := ⟨⟨4, 45, 58, dZero⟩, 13, 0⟩
def ps60 : PShape6 := ⟨⟨3, 22, 16, dZero⟩, 37, 43⟩
def ps61 : PShape6 := ⟨⟨4, 59, 60, dZero⟩, 1, 0⟩
def ps62 : PShape6 := ⟨⟨2, 57, 61, dZero⟩, 4, 0⟩
def ps63 : PShape6 := ⟨⟨3, 55, 62, dZero⟩, 7, 0⟩

def sp63 : List PShape6 := [ps63]
def sp62 : List PShape6 := [ps62, ps63]
def sp61 : List PShape6 := [ps61, ps62, ps63]
def sp60 : List PShape6 := [ps60, ps61, ps62, ps63]
def sp59 : List PShape6 := [ps59, ps60, ps61, ps62, ps63]
def sp58 : List PShape6 := [ps58, ps59, ps60, ps61, ps62, ps63]
def sp57 : List PShape6 := [ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp56 : List PShape6 := [ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp55 : List PShape6 := [ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp54 : List PShape6 := [ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp53 : List PShape6 := [ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp52 : List PShape6 := [ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp51 : List PShape6 := [ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp50 : List PShape6 := [ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp49 : List PShape6 := [ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp48 : List PShape6 := [ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp47 : List PShape6 := [ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp46 : List PShape6 := [ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp45 : List PShape6 := [ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp44 : List PShape6 := [ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp43 : List PShape6 := [ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp42 : List PShape6 := [ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp41 : List PShape6 := [ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp40 : List PShape6 := [ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp39 : List PShape6 := [ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp38 : List PShape6 := [ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp37 : List PShape6 := [ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp36 : List PShape6 := [ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp35 : List PShape6 := [ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp34 : List PShape6 := [ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp33 : List PShape6 := [ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp32 : List PShape6 := [ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp31 : List PShape6 := [ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp30 : List PShape6 := [ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp29 : List PShape6 := [ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp28 : List PShape6 := [ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp27 : List PShape6 := [ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp26 : List PShape6 := [ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp25 : List PShape6 := [ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp24 : List PShape6 := [ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp23 : List PShape6 := [ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp22 : List PShape6 := [ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp21 : List PShape6 := [ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp20 : List PShape6 := [ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp19 : List PShape6 := [ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp18 : List PShape6 := [ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp17 : List PShape6 := [ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp16 : List PShape6 := [ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp15 : List PShape6 := [ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp14 : List PShape6 := [ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp13 : List PShape6 := [ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp12 : List PShape6 := [ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp11 : List PShape6 := [ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp10 : List PShape6 := [ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp9 : List PShape6 := [ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp8 : List PShape6 := [ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp7 : List PShape6 := [ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp6 : List PShape6 := [ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp5 : List PShape6 := [ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp4 : List PShape6 := [ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp3 : List PShape6 := [ps3, ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp2 : List PShape6 := [ps2, ps3, ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp1 : List PShape6 := [ps1, ps2, ps3, ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def sp0 : List PShape6 := [ps0, ps1, ps2, ps3, ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13, ps14, ps15, ps16, ps17, ps18, ps19, ps20, ps21, ps22, ps23, ps24, ps25, ps26, ps27, ps28, ps29, ps30, ps31, ps32, ps33, ps34, ps35, ps36, ps37, ps38, ps39, ps40, ps41, ps42, ps43, ps44, ps45, ps46, ps47, ps48, ps49, ps50, ps51, ps52, ps53, ps54, ps55, ps56, ps57, ps58, ps59, ps60, ps61, ps62, ps63]
def templateShapes0 : List Shape6 := sp0.map PShape6.src
theorem hposB0 : posOkSB 0 sp0 = true := by decide +kernel
theorem hpos0 : posOkS 0 sp0 := posOkS_of_posOkSB 0 sp0 hposB0

noncomputable def fTail : List ((Fin 6 → ℝ) → ℝ) := [f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]

theorem hstp0 : fStepPS [] ps0 = some f0 := rfl
theorem hstp1 : fStepPS [f0] ps1 = some f1 := rfl
theorem hstp2 : fStepPS [f1, f0] ps2 = some f2 := rfl
theorem hstp3 : fStepPS [f2, f1, f0] ps3 = some f3 := rfl
theorem hstp4 : fStepPS [f3, f2, f1, f0] ps4 = some f4 := rfl
theorem hstp5 : fStepPS [f4, f3, f2, f1, f0] ps5 = some f5 := rfl
theorem hstp6 : fStepPS [f5, f4, f3, f2, f1, f0] ps6 = some f6 := rfl
theorem hstp7 : fStepPS [f6, f5, f4, f3, f2, f1, f0] ps7 = some f7 := rfl
theorem hstp8 : fStepPS [f7, f6, f5, f4, f3, f2, f1, f0] ps8 = some f8 := rfl
theorem hstp9 : fStepPS [f8, f7, f6, f5, f4, f3, f2, f1, f0] ps9 = some f9 := rfl
theorem hstp10 : fStepPS [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps10 = some f10 := rfl
theorem hstp11 : fStepPS [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps11 = some f11 := rfl
theorem hstp12 : fStepPS [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps12 = some f12 := rfl
theorem hstp13 : fStepPS [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps13 = some f13 := rfl
theorem hstp14 : fStepPS [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps14 = some f14 := rfl
theorem hstp15 : fStepPS [f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps15 = some f15 := rfl
theorem hstp16 : fStepPS [f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps16 = some f16 := rfl
theorem hstp17 : fStepPS [f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps17 = some f17 := rfl
theorem hstp18 : fStepPS [f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps18 = some f18 := rfl
theorem hstp19 : fStepPS [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps19 = some f19 := rfl
theorem hstp20 : fStepPS [f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps20 = some f20 := rfl
theorem hstp21 : fStepPS [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps21 = some f21 := rfl
theorem hstp22 : fStepPS [f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps22 = some f22 := rfl
theorem hstp23 : fStepPS [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps23 = some f23 := rfl
theorem hstp24 : fStepPS [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps24 = some f24 := rfl
theorem hstp25 : fStepPS [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps25 = some f25 := rfl
theorem hstp26 : fStepPS [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps26 = some f26 := rfl
theorem hstp27 : fStepPS [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps27 = some f27 := rfl
theorem hstp28 : fStepPS [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps28 = some f28 := rfl
theorem hstp29 : fStepPS [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps29 = some f29 := rfl
theorem hstp30 : fStepPS [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps30 = some f30 := rfl
theorem hstp31 : fStepPS [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps31 = some f31 := rfl
theorem hstp32 : fStepPS [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps32 = some f32 := rfl
theorem hstp33 : fStepPS [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps33 = some f33 := rfl
theorem hstp34 : fStepPS [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps34 = some f34 := rfl
theorem hstp35 : fStepPS [f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps35 = some f35 := rfl
theorem hstp36 : fStepPS [f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps36 = some f36 := rfl
theorem hstp37 : fStepPS [f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps37 = some f37 := rfl
theorem hstp38 : fStepPS [f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps38 = some f38 := rfl
theorem hstp39 : fStepPS [f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps39 = some f39 := rfl
theorem hstp40 : fStepPS [f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps40 = some f40 := rfl
theorem hstp41 : fStepPS [f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps41 = some f41 := rfl
theorem hstp42 : fStepPS [f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps42 = some f42 := rfl
theorem hstp43 : fStepPS [f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps43 = some f43 := rfl
theorem hstp44 : fStepPS [f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps44 = some f44 := rfl
theorem hstp45 : fStepPS [f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps45 = some f45 := rfl
theorem hstp46 : fStepPS [f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps46 = some f46 := rfl
theorem hstp47 : fStepPS [f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps47 = some f47 := rfl
theorem hstp48 : fStepPS [f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps48 = some f48 := rfl
theorem hstp49 : fStepPS [f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps49 = some f49 := rfl
theorem hstp50 : fStepPS [f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps50 = some f50 := rfl
theorem hstp51 : fStepPS [f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps51 = some f51 := rfl
theorem hstp52 : fStepPS [f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps52 = some f52 := rfl
theorem hstp53 : fStepPS [f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps53 = some f53 := rfl
theorem hstp54 : fStepPS [f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps54 = some f54 := rfl
theorem hstp55 : fStepPS [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps55 = some f55 := rfl
theorem hstp56 : fStepPS [f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps56 = some f56 := rfl
theorem hstp57 : fStepPS [f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps57 = some f57 := rfl
theorem hstp58 : fStepPS [f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps58 = some f58 := rfl
theorem hstp59 : fStepPS [f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps59 = some f59 := rfl
theorem hstp60 : fStepPS [f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps60 = some f60 := rfl
theorem hstp61 : fStepPS [f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps61 = some f61 := rfl
theorem hstp62 : fStepPS [f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps62 = some f62 := rfl
theorem hstp63 : fStepPS [f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ps63 = some f63 := rfl

theorem g0_0 : FoldPS fStepPS sp0 [] = FoldPS fStepPS sp1 [f0] :=
  FoldPS_step fStepPS ps0 sp1 [] f0 hstp0
theorem g0_1 : FoldPS fStepPS sp1 [f0] = FoldPS fStepPS sp2 [f1, f0] :=
  FoldPS_step fStepPS ps1 sp2 [f0] f1 hstp1
theorem g0_2 : FoldPS fStepPS sp2 [f1, f0] = FoldPS fStepPS sp3 [f2, f1, f0] :=
  FoldPS_step fStepPS ps2 sp3 [f1, f0] f2 hstp2
theorem g0_3 : FoldPS fStepPS sp3 [f2, f1, f0] = FoldPS fStepPS sp4 [f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps3 sp4 [f2, f1, f0] f3 hstp3
theorem g0_4 : FoldPS fStepPS sp4 [f3, f2, f1, f0] = FoldPS fStepPS sp5 [f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps4 sp5 [f3, f2, f1, f0] f4 hstp4
theorem g0_5 : FoldPS fStepPS sp5 [f4, f3, f2, f1, f0] = FoldPS fStepPS sp6 [f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps5 sp6 [f4, f3, f2, f1, f0] f5 hstp5
theorem g0_6 : FoldPS fStepPS sp6 [f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp7 [f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps6 sp7 [f5, f4, f3, f2, f1, f0] f6 hstp6
theorem g0_7 : FoldPS fStepPS sp7 [f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp8 [f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps7 sp8 [f6, f5, f4, f3, f2, f1, f0] f7 hstp7
theorem g0_8 : FoldPS fStepPS sp8 [f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp9 [f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps8 sp9 [f7, f6, f5, f4, f3, f2, f1, f0] f8 hstp8
theorem g0_9 : FoldPS fStepPS sp9 [f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp10 [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps9 sp10 [f8, f7, f6, f5, f4, f3, f2, f1, f0] f9 hstp9
theorem g0_10 : FoldPS fStepPS sp10 [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp11 [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps10 sp11 [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f10 hstp10
theorem g0_11 : FoldPS fStepPS sp11 [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp12 [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps11 sp12 [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f11 hstp11
theorem g0_12 : FoldPS fStepPS sp12 [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp13 [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps12 sp13 [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f12 hstp12
theorem g0_13 : FoldPS fStepPS sp13 [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp14 [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps13 sp14 [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f13 hstp13
theorem g0_14 : FoldPS fStepPS sp14 [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp15 [f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps14 sp15 [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f14 hstp14
theorem g0_15 : FoldPS fStepPS sp15 [f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp16 [f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps15 sp16 [f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f15 hstp15
theorem g0_16 : FoldPS fStepPS sp16 [f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp17 [f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps16 sp17 [f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f16 hstp16
theorem g0_17 : FoldPS fStepPS sp17 [f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp18 [f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps17 sp18 [f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f17 hstp17
theorem g0_18 : FoldPS fStepPS sp18 [f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp19 [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps18 sp19 [f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f18 hstp18
theorem g0_19 : FoldPS fStepPS sp19 [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp20 [f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps19 sp20 [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f19 hstp19
theorem g0_20 : FoldPS fStepPS sp20 [f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp21 [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps20 sp21 [f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f20 hstp20
theorem g0_21 : FoldPS fStepPS sp21 [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp22 [f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps21 sp22 [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f21 hstp21
theorem g0_22 : FoldPS fStepPS sp22 [f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp23 [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps22 sp23 [f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f22 hstp22
theorem g0_23 : FoldPS fStepPS sp23 [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp24 [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps23 sp24 [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f23 hstp23
theorem g0_24 : FoldPS fStepPS sp24 [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp25 [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps24 sp25 [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f24 hstp24
theorem g0_25 : FoldPS fStepPS sp25 [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp26 [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps25 sp26 [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f25 hstp25
theorem g0_26 : FoldPS fStepPS sp26 [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp27 [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps26 sp27 [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f26 hstp26
theorem g0_27 : FoldPS fStepPS sp27 [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp28 [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps27 sp28 [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f27 hstp27
theorem g0_28 : FoldPS fStepPS sp28 [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp29 [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps28 sp29 [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f28 hstp28
theorem g0_29 : FoldPS fStepPS sp29 [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp30 [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps29 sp30 [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f29 hstp29
theorem g0_30 : FoldPS fStepPS sp30 [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp31 [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps30 sp31 [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f30 hstp30
theorem g0_31 : FoldPS fStepPS sp31 [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp32 [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps31 sp32 [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f31 hstp31
theorem g0_32 : FoldPS fStepPS sp32 [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp33 [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps32 sp33 [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f32 hstp32
theorem g0_33 : FoldPS fStepPS sp33 [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp34 [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps33 sp34 [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f33 hstp33
theorem g0_34 : FoldPS fStepPS sp34 [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp35 [f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps34 sp35 [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f34 hstp34
theorem g0_35 : FoldPS fStepPS sp35 [f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp36 [f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps35 sp36 [f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f35 hstp35
theorem g0_36 : FoldPS fStepPS sp36 [f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp37 [f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps36 sp37 [f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f36 hstp36
theorem g0_37 : FoldPS fStepPS sp37 [f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp38 [f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps37 sp38 [f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f37 hstp37
theorem g0_38 : FoldPS fStepPS sp38 [f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp39 [f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps38 sp39 [f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f38 hstp38
theorem g0_39 : FoldPS fStepPS sp39 [f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp40 [f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps39 sp40 [f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f39 hstp39
theorem g0_40 : FoldPS fStepPS sp40 [f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp41 [f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps40 sp41 [f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f40 hstp40
theorem g0_41 : FoldPS fStepPS sp41 [f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp42 [f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps41 sp42 [f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f41 hstp41
theorem g0_42 : FoldPS fStepPS sp42 [f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp43 [f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps42 sp43 [f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f42 hstp42
theorem g0_43 : FoldPS fStepPS sp43 [f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp44 [f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps43 sp44 [f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f43 hstp43
theorem g0_44 : FoldPS fStepPS sp44 [f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp45 [f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps44 sp45 [f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f44 hstp44
theorem g0_45 : FoldPS fStepPS sp45 [f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp46 [f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps45 sp46 [f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f45 hstp45
theorem g0_46 : FoldPS fStepPS sp46 [f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp47 [f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps46 sp47 [f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f46 hstp46
theorem g0_47 : FoldPS fStepPS sp47 [f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp48 [f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps47 sp48 [f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f47 hstp47
theorem g0_48 : FoldPS fStepPS sp48 [f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp49 [f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps48 sp49 [f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f48 hstp48
theorem g0_49 : FoldPS fStepPS sp49 [f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp50 [f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps49 sp50 [f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f49 hstp49
theorem g0_50 : FoldPS fStepPS sp50 [f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp51 [f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps50 sp51 [f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f50 hstp50
theorem g0_51 : FoldPS fStepPS sp51 [f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp52 [f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps51 sp52 [f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f51 hstp51
theorem g0_52 : FoldPS fStepPS sp52 [f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp53 [f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps52 sp53 [f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f52 hstp52
theorem g0_53 : FoldPS fStepPS sp53 [f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp54 [f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps53 sp54 [f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f53 hstp53
theorem g0_54 : FoldPS fStepPS sp54 [f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp55 [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps54 sp55 [f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f54 hstp54
theorem g0_55 : FoldPS fStepPS sp55 [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp56 [f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps55 sp56 [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f55 hstp55
theorem g0_56 : FoldPS fStepPS sp56 [f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp57 [f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps56 sp57 [f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f56 hstp56
theorem g0_57 : FoldPS fStepPS sp57 [f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp58 [f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps57 sp58 [f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f57 hstp57
theorem g0_58 : FoldPS fStepPS sp58 [f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp59 [f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps58 sp59 [f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f58 hstp58
theorem g0_59 : FoldPS fStepPS sp59 [f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp60 [f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps59 sp60 [f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f59 hstp59
theorem g0_60 : FoldPS fStepPS sp60 [f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp61 [f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps60 sp61 [f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f60 hstp60
theorem g0_61 : FoldPS fStepPS sp61 [f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp62 [f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps61 sp62 [f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f61 hstp61
theorem g0_62 : FoldPS fStepPS sp62 [f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS sp63 [f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps62 sp63 [f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f62 hstp62
theorem g0_63 : FoldPS fStepPS sp63 [f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] = FoldPS fStepPS [] [f63, f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] :=
  FoldPS_step fStepPS ps63 [] [f62, f61, f60, f59, f58, f57, f56, f55, f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39, f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] f63 hstp63
theorem hfoldPS0 : FoldPS fStepPS sp0 [] = some (f63 :: fTail) := by
  have h_t0_0_2 := Eq.trans g0_0 g0_1
  have h_t0_2_4 := Eq.trans g0_2 g0_3
  have h_t0_0_4 := Eq.trans h_t0_0_2 h_t0_2_4
  have h_t0_4_6 := Eq.trans g0_4 g0_5
  have h_t0_6_8 := Eq.trans g0_6 g0_7
  have h_t0_4_8 := Eq.trans h_t0_4_6 h_t0_6_8
  have h_t0_0_8 := Eq.trans h_t0_0_4 h_t0_4_8
  have h_t0_8_10 := Eq.trans g0_8 g0_9
  have h_t0_10_12 := Eq.trans g0_10 g0_11
  have h_t0_8_12 := Eq.trans h_t0_8_10 h_t0_10_12
  have h_t0_12_14 := Eq.trans g0_12 g0_13
  have h_t0_14_16 := Eq.trans g0_14 g0_15
  have h_t0_12_16 := Eq.trans h_t0_12_14 h_t0_14_16
  have h_t0_8_16 := Eq.trans h_t0_8_12 h_t0_12_16
  have h_t0_0_16 := Eq.trans h_t0_0_8 h_t0_8_16
  have h_t0_16_18 := Eq.trans g0_16 g0_17
  have h_t0_18_20 := Eq.trans g0_18 g0_19
  have h_t0_16_20 := Eq.trans h_t0_16_18 h_t0_18_20
  have h_t0_20_22 := Eq.trans g0_20 g0_21
  have h_t0_22_24 := Eq.trans g0_22 g0_23
  have h_t0_20_24 := Eq.trans h_t0_20_22 h_t0_22_24
  have h_t0_16_24 := Eq.trans h_t0_16_20 h_t0_20_24
  have h_t0_24_26 := Eq.trans g0_24 g0_25
  have h_t0_26_28 := Eq.trans g0_26 g0_27
  have h_t0_24_28 := Eq.trans h_t0_24_26 h_t0_26_28
  have h_t0_28_30 := Eq.trans g0_28 g0_29
  have h_t0_30_32 := Eq.trans g0_30 g0_31
  have h_t0_28_32 := Eq.trans h_t0_28_30 h_t0_30_32
  have h_t0_24_32 := Eq.trans h_t0_24_28 h_t0_28_32
  have h_t0_16_32 := Eq.trans h_t0_16_24 h_t0_24_32
  have h_t0_0_32 := Eq.trans h_t0_0_16 h_t0_16_32
  have h_t0_32_34 := Eq.trans g0_32 g0_33
  have h_t0_34_36 := Eq.trans g0_34 g0_35
  have h_t0_32_36 := Eq.trans h_t0_32_34 h_t0_34_36
  have h_t0_36_38 := Eq.trans g0_36 g0_37
  have h_t0_38_40 := Eq.trans g0_38 g0_39
  have h_t0_36_40 := Eq.trans h_t0_36_38 h_t0_38_40
  have h_t0_32_40 := Eq.trans h_t0_32_36 h_t0_36_40
  have h_t0_40_42 := Eq.trans g0_40 g0_41
  have h_t0_42_44 := Eq.trans g0_42 g0_43
  have h_t0_40_44 := Eq.trans h_t0_40_42 h_t0_42_44
  have h_t0_44_46 := Eq.trans g0_44 g0_45
  have h_t0_46_48 := Eq.trans g0_46 g0_47
  have h_t0_44_48 := Eq.trans h_t0_44_46 h_t0_46_48
  have h_t0_40_48 := Eq.trans h_t0_40_44 h_t0_44_48
  have h_t0_32_48 := Eq.trans h_t0_32_40 h_t0_40_48
  have h_t0_48_50 := Eq.trans g0_48 g0_49
  have h_t0_50_52 := Eq.trans g0_50 g0_51
  have h_t0_48_52 := Eq.trans h_t0_48_50 h_t0_50_52
  have h_t0_52_54 := Eq.trans g0_52 g0_53
  have h_t0_54_56 := Eq.trans g0_54 g0_55
  have h_t0_52_56 := Eq.trans h_t0_52_54 h_t0_54_56
  have h_t0_48_56 := Eq.trans h_t0_48_52 h_t0_52_56
  have h_t0_56_58 := Eq.trans g0_56 g0_57
  have h_t0_58_60 := Eq.trans g0_58 g0_59
  have h_t0_56_60 := Eq.trans h_t0_56_58 h_t0_58_60
  have h_t0_60_62 := Eq.trans g0_60 g0_61
  have h_t0_62_64 := Eq.trans g0_62 g0_63
  have h_t0_60_64 := Eq.trans h_t0_60_62 h_t0_62_64
  have h_t0_56_64 := Eq.trans h_t0_56_60 h_t0_60_64
  have h_t0_48_64 := Eq.trans h_t0_48_56 h_t0_56_64
  have h_t0_32_64 := Eq.trans h_t0_32_48 h_t0_48_64
  have h_t0_0_64 := Eq.trans h_t0_0_32 h_t0_32_64
  exact h_t0_0_64

theorem leaf_target_pos0 (cert : NLICert6) (ctx : NLCtx cert)
    (hchk : checkNLI6 T11Pilot.preC cert = true)
    (hshape : cert.nodes.map nodeShape = templateShapes0) :
    ∀ x ∈ ctx.D, 0 < Ncert x := by
  have h := T11Pilot.leaf_ff_pos cert ctx hchk sp0 hshape hpos0 f63 fTail hfoldPS0
  intro x hx
  exact h x hx

#print axioms leaf_target_pos0

end Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.Num1