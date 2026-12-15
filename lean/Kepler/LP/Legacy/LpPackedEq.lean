/-
  LpPackedEq — WO-2 packed-route wiring (lane `lp-wo2-packed-landing-w1`,
  2026-12-08).  Composes the landed batch `packedEq` theorems (672 batch
  modules `Kepler.LP.M05.Packed.*`, 42,889 records, kernel `decide`,
  axiom-free: `pin.packedC/B/M = LlC/B/LlM`) into the Phase A terminal
  layer (`LpTermB` / `LpTermBBound`), so `TermBound.sound` consumes
  packed-route certificates unchanged.

  Faces of the Phase A payload slot `pin.lp = T.coreOfLit` (the binding
  argument of `TermB.ofPin`), on the packed route:

  1. **decode face** (kernel, per record `rfl`): a pin's `lp` is the
     generic decode `pinLpOf` of its packed bytes (dual vector: `pinYOf`);
  2. **packed face** (kernel, per record `decide`, landed in the batch
     modules): those bytes are the batch's recipe-re-encoded literals
     `LlC/LlB/LlM` — byte-level data identity including `Y`/mults;
  3. **assembly face** (trust basis, user 2026-12-07): the decoded recipe
     bytes form the definitional `.dat` LP — carried by the generator
     SELFCHECK (42,889/42,889 rows bit-equal + full payload sha, see
     `verify_full_manifest.py` and `S2-PACKED-REPORT.md`), stated here as
     the explicit `hasm` slot so nothing is silently assumed;
  4. **literal-row chain** (kernel, landed): `TermB.litRowB_spec` (the
     `litRowP{p}_spec` dispatch — reused, not rewritten) converts the
     definitional LP `coreOfData` into the literal-row LP `coreOfLit`
     via `coreOfLit_eq_coreOfData`.

  The known `litRowB` tie limitation (term order of `.ineq107` rows,
  CONCRETE-KEYS-REPORT §2.6) is deliberately not used: no per-record
  `pin.lp = T.coreOfLit` decide is claimed on the packed route.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions
  and generic lemmas only, zero per-record data in this module.
-/
module

public import Kepler.LP.Legacy.LpTermBBound
public import Kepler.LP.Legacy.LpSemR
public import Kepler.LP.M05.PinKit
public import Kepler.LP.Legacy.LpPackedCheck

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.G5

open Kepler.LP

/-! ## §1 The generic decode of a pin-shaped packed triple -/

/-- Column-major LP decoded from a `(packedC, packedB)` pair (the M-05
pin layout: two 16-bit header words stripped, then `PinKit`'s direct
decoders; mirrors every `Kepler.LP.M05.T<id>t<k>` module's `lp` body). -/
def pinLpOf (Wc Wr lnStart lnLen ncols nrows : Nat) (C B : Nat) :
    Kepler.LP.LPCM :=
  { cs := (Kepler.LP.M05.decCsObj Wc lnStart lnLen 0 (C / 65536 / 65536) ncols).1,
    b := (LpPackedCheck.decRhss Wr (B / 65536) nrows).1 }

/-- The decoded integer dual vector from a packed multiplier payload. -/
def pinYOf (Wm nrows : Nat) (M : Nat) : List Int :=
  (Kepler.LP.M05.decMultsI Wm (M / 65536) nrows).1

/-- Decode face, congruence form: equal packed bytes decode to equal
LPs (per-record cost ≈0 — pure congruence, no decoder re-run). -/
theorem pinLpOf_congr {Wc Wr ls ll nC nR C B C' B' : Nat}
    (hC : C = C') (hB : B = B') :
    pinLpOf Wc Wr ls ll nC nR C B = pinLpOf Wc Wr ls ll nC nR C' B' := by
  rw [hC, hB]

/-- Decode face, dual-vector form. -/
theorem pinYOf_congr {Wm nR M M' : Nat} (hM : M = M') :
    pinYOf Wm nR M = pinYOf Wm nR M' := by
  rw [hM]

/-! ## §2 The payload slot on the packed route -/

/-- **Packed-route payload decomposition** (WO-2 wiring).  The Phase A
payload slot `pin.lp = T.coreOfLit` is produced from

* `hdec` — the per-record decode face (`rfl` in the pin module),
* `hC`/`hB` — the per-record packed face (the landed batch `packedEq`
  decide),
* `hasm` — the assembly face (generator SELFCHECK per the 2026-12-07
  trust basis; explicit hypothesis, never silent),
* `hp` — the archived precision, firing the landed `litRowP{p}_spec`
  chain (`coreOfLit_eq_coreOfData`). -/
theorem payload_of_packedEq {T : TermB} {id : String}
    (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) :
    pin.lp = T.coreOfLit := by
  rw [hdec, hC, hB, hasm]
  exact (coreOfLit_eq_coreOfData T hp).symm

/-- Package a landed pin + the packed chain into the Phase A `TermBound`
(`TermB.ofPin` at the packed route), so `TermBound.sound` consumes it
unchanged.  `PC`/`PB` are the pin module's `packedC`/`packedB` defs (the
`LpTerminalPin` structure carries only the decoded payload; the packed
bytes live in the record namespace), `hasm` is the generator-carried
assembly slot (see §0 face 3). -/
def TermB.ofPinPacked (id : String) (T : TermB)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData) :
    TermBound T :=
  { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
    check := pin.check, bound := pin.bound,
    payload := payload_of_packedEq pin hdec hC hB hasm hp }

/-- **Terminal soundness, packed-route packaging**: `TermBound.sound`
applied to `TermB.ofPinPacked`, stated directly on the chain facts so a
WO-3 consumer needs nothing else. -/
theorem TermBound.sound_packed {T : TermB} {id : String}
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False :=
  TermBound.sound T (TermB.ofPinPacked id T hp pin hdec hC hB hasm) hp
    P hpos hpre hcols hln hmain

end Kepler.Text.LP.G5
