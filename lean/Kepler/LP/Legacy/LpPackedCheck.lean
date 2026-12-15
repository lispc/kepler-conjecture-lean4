/-
  LpPackedCheck — single-`Nat` packed certificate data + one-pass decoder
  (lane `lp-sparse-packed-checker-w1`, 2026-12-02).

  Motivation (measured in `certkit-pilot-w1` / this lane): a Lean `List Nat` /
  `List Int` literal costs ~1.4–2.0 KB of olean **per element**; a single large
  `Nat` literal costs ~1.15–1.3× its binary size.  A terminal's sparse
  certificate data is therefore packed into **one `Nat`** and decoded in one pass.

  Format (LSB first; per-terminal field widths chosen by the generator):

    nrows : 16 bit        ncols : 16 bit
    per column j = 0…ncols-1:
        count : 16 bit
        count × ( row : 16 bit, coef : `cw`-bit zigzag )
    nrows × rhs : `rw`-bit zigzag
    nrows × mult : `mw`-bit unsigned   (chunked into 32s by the decoder)

  The decoder takes the *divisors* `Wc = 2^cw`, `Wr = 2^rw`, `Wm = 2^mw` as
  explicit arguments, so the per-terminal widths are literals in the leaf and no
  header parsing of widths is needed.  `chunkGet` in `LpSparseCheck` reads
  multipliers from `List (List Nat)` chunks of 32 (last chunk zero-padded).

  `decodePacked` is structural over the count fields and touches every field
  exactly once.  Data equality against the literal sparse reference is checked
  per terminal in lane probes by kernel `decide` (not part of the landed leaf).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions only.
-/
module

public import Kepler.LP.Legacy.LpSparseCheck

@[expose] public section

namespace LpPackedCheck

open LpSparseCheck

/-- Zigzag decode: `2k ↦ k`, `2k+1 ↦ -(k+1)`. -/
def unzig (u : Nat) : Int :=
  if u % 2 = 0 then Int.ofNat (u / 2) else Int.negSucc (u / 2)

/-- One-pass entry decoder: `k × (row, coef)` (`Wc = 2^coef-width`). -/
def decEntries (Wc : Nat) (s : Nat) (k : Nat) : List (Nat × Int) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let r := s % 65536
      let s1 := s / 65536
      let u := s1 % Wc
      let s2 := s1 / Wc
      let (rest, s3) := decEntries Wc s2 k
      ((r, unzig u) :: rest, s3)

/-- One-pass column decoder: `k` columns of `count × (row, coef)`. -/
def decCols (Wc : Nat) (s : Nat) (k : Nat) : List (List (Nat × Int)) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := decEntries Wc s1 c
      let (rest, s3) := decCols Wc s2 k
      (es :: rest, s3)

/-- One-pass rhs decoder (`k` zigzag fields, `Wr = 2^rhs-width`). -/
def decRhss (Wr : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let u := s % Wr
      let s1 := s / Wr
      let (rest, s2) := decRhss Wr s1 k
      (unzig u :: rest, s2)

/-- One-pass multiplier decoder into **chunks of 32** (last chunk padded with 0);
    `k` fields of `Wm = 2^mult-width`, `acc` reversed current chunk, `n` its size. -/
def decMults (Wm : Nat) (s : Nat) (k : Nat) (acc : List Nat) (n : Nat) :
    List (List Nat) × Nat :=
  match k with
  | 0 =>
      if n = 0 then ([], s)
      else ([acc.reverse ++ List.replicate (32 - n) 0], s)
  | k + 1 =>
      let m := s % Wm
      let s1 := s / Wm
      if n + 1 = 32 then
        let (rest, s2) := decMults Wm s1 k [] 0
        ((m :: acc).reverse :: rest, s2)
      else
        decMults Wm s1 k (m :: acc) (n + 1)

/-- **Packed certificate decoder**: header, columns, rhs, multiplier chunks. -/
def decodePacked (Wc Wr Wm : Nat) (s : Nat) : LpFarkasCoreSp :=
  let nr := s % 65536
  let s1 := s / 65536
  let nc := s1 % 65536
  let s2 := s1 / 65536
  let (cols, s3) := decCols Wc s2 nc
  let (rhs, s4) := decRhss Wr s3 nr
  let (mults, _) := decMults Wm s4 nr [] 0
  ⟨cols, rhs, mults⟩

/-- **Packed checker**: decode + the O(nnz) sparse checker. -/
def farkasCheckPacked (Wc Wr Wm : Nat) (s : Nat) : Bool :=
  farkasCheckSp (decodePacked Wc Wr Wm s)

/-- Soundness of the packed check (the decoded sparse system is infeasible). -/
theorem farkasCheckPacked_sound (Wc Wr Wm : Nat) (s : Nat)
    (h : farkasCheckPacked Wc Wr Wm s = true) (w : Nat → ℚ) :
    ¬ ∀ j < (decodePacked Wc Wr Wm s).rhs.length,
      spRowSum (decodePacked Wc Wr Wm s) j w
        ≤ ((decodePacked Wc Wr Wm s).rhs.getD j 0 : ℚ) :=
  farkasCheckSp_sound (decodePacked Wc Wr Wm s) h w

end LpPackedCheck
