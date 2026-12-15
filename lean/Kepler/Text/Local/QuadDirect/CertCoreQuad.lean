/-
Kepler.Text.Local.QuadDirect.CertCoreQuad — Zero-Mathlib Tag-Guarded Adapters.

Imports ONLY `Kepler.Text.Local.QuadDirect.CertCore` (zero Mathlib).
Guards `mkIneq2G`, `mkIneq4aG`, `mkIneq4bG`, `mkIneq3G`, `mkIneq5G` with `tagsOkQuad`:
  - slot 0 (`dih1`, opposite long diagonal `y4`): `t0 ∈ {0, 2}` (only plain or `shift_hi`, valid for `t0 > -1`)
  - slots 1, 2 (`dih2`, `dih3`, opposite short edges `y5, y6`): `t1, t2 ∈ {0, 1}` (only plain or `shift_lo`, valid for `t1, t2 < 1`).
This eliminates impossible global `shift_lo` on `k=0` (where `t0 > 1`) and `shift_hi` on `k=1,2` (where `t1, t2 < -1`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCore

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Nli.Engines.OxCompact (vec6)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

def tagsOkQuad (sig : Nat) : Bool :=
  (sig % 4 == 0 || sig % 4 == 2) &&
  ((sig / 4) % 4 == 0 || (sig / 4) % 4 == 1) &&
  ((sig / 16) % 4 == 0 || (sig / 16) % 4 == 1)

def mkIneq2G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq2 tags sqrts else []

def mkIneq4aG (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq4a tags sqrts else []

def mkIneq4bG (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq4b tags sqrts else []

def mkIneq3G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq3 tags sqrts else []

def mkIneq5G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq5 tags sqrts else []

end Kepler.Text.Local.QuadDirect
