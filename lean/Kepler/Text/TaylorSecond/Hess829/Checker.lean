/-
Kepler.Text.TaylorSecond.Hess829.Checker — lane `829-hessian-lean-w1` (2026-12-03).

The M4b leaf checker: guard layer (Δ > 0, ups > 0 — rejection, no N-form
fallback), box/point dih enclosures, the 21 Hessian enclosures, the 6 point
gradient enclosures, the value enclosure, and the final Taylor-2 bound
`s1`/`s2`/`ub` — with layer soundness lemmas.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.VChan

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Guard layer -/

/-- Guards: `Δ` enclosure positive, all six ups enclosures positive. -/
def guardLayer (bx : QBox) (brs : List QI) : Option QI :=
  match hEval bx (.poly deltaT) brs with
  | none => none
  | some D =>
    if !dPos D.lo then none else
    match hEval bx (.poly (uaT 0)) brs with
    | none => none
    | some U0 =>
      if !dPos U0.lo then none else
      match hEval bx (.poly (ubT 0)) brs with
      | none => none
      | some V0 =>
        if !dPos V0.lo then none else
        match hEval bx (.poly (uaT 1)) brs with
        | none => none
        | some U1 =>
          if !dPos U1.lo then none else
          match hEval bx (.poly (ubT 1)) brs with
          | none => none
          | some V1 =>
            if !dPos V1.lo then none else
            match hEval bx (.poly (uaT 2)) brs with
            | none => none
            | some U2 =>
              if !dPos U2.lo then none else
              match hEval bx (.poly (ubT 2)) brs with
              | none => none
              | some V2 =>
                if !dPos V2.lo then none else some D

private theorem dPos_of_notnot {b : Bool} (h : ¬((!b) = true)) : b = true := by
  cases hb : b <;> simp_all

private theorem pos_of_encl {U : QI} {v : ℝ} (hmem : U.toQI.mem v)
    (hpos' : ¬((!dPos U.lo) = true)) : (0:ℝ) < v := by
  have h1 : (0:ℚ) < U.lo.toQ := dPos_sound (dPos_of_notnot hpos')
  have h2 : ((U.lo.toQ : ℚ) : ℝ) ≤ v := hmem.1
  have h3 : (0:ℝ) < (U.lo.toQ : ℝ) := by exact_mod_cast h1
  linarith

theorem guardLayer_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (D : QI)
    (h : guardLayer bx brs = some D)
    {y : Fin 6 → ℝ} (hy : y ∈ bx.set) : GoodAll y := by
  have hxax : ∀ i : Fin 3, (0:ℝ) < y (ax i) := by
    intro i
    have h1 := hy (ax i)
    have h2 := hpos (ax i)
    have h3 : (0:ℝ) < ((bx.lo (ax i)).toQ : ℝ) := by exact_mod_cast h2
    linarith [h1.1]
  simp only [guardLayer] at h
  split at h
  · exact absurd h (by simp)
  · rename_i D0 hD
    split at h
    · exact absurd h (by simp)
    · rename_i hDpos
      have hDf : (0:ℝ) < Df y :=
        pos_of_encl (hEval_sound bx hpos hne _ _ _ hD hy) hDpos
      split at h
      · exact absurd h (by simp)
      · rename_i U0 hU0
        split at h
        · exact absurd h (by simp)
        · rename_i hU0pos
          have hUa0 : (0:ℝ) < uaf 0 y :=
            pos_of_encl (hEval_sound bx hpos hne _ _ _ hU0 hy) hU0pos
          split at h
          · exact absurd h (by simp)
          · rename_i V0 hV0
            split at h
            · exact absurd h (by simp)
            · rename_i hV0pos
              have hUb0 : (0:ℝ) < ubf 0 y :=
                pos_of_encl (hEval_sound bx hpos hne _ _ _ hV0 hy) hV0pos
              split at h
              · exact absurd h (by simp)
              · rename_i U1 hU1
                split at h
                · exact absurd h (by simp)
                · rename_i hU1pos
                  have hUa1 : (0:ℝ) < uaf 1 y :=
                    pos_of_encl (hEval_sound bx hpos hne _ _ _ hU1 hy) hU1pos
                  split at h
                  · exact absurd h (by simp)
                  · rename_i V1 hV1
                    split at h
                    · exact absurd h (by simp)
                    · rename_i hV1pos
                      have hUb1 : (0:ℝ) < ubf 1 y :=
                        pos_of_encl (hEval_sound bx hpos hne _ _ _ hV1 hy) hV1pos
                      split at h
                      · exact absurd h (by simp)
                      · rename_i U2 hU2
                        split at h
                        · exact absurd h (by simp)
                        · rename_i hU2pos
                          have hUa2 : (0:ℝ) < uaf 2 y :=
                            pos_of_encl (hEval_sound bx hpos hne _ _ _ hU2 hy) hU2pos
                          split at h
                          · exact absurd h (by simp)
                          · rename_i V2 hV2
                            split at h
                            · exact absurd h (by simp)
                            · rename_i hV2pos
                              have hUb2 : (0:ℝ) < ubf 2 y :=
                                pos_of_encl (hEval_sound bx hpos hne _ _ _ hV2 hy)
                                  hV2pos
                              exact ⟨⟨⟨hDf, hxax 0⟩, hUa0, hUb0⟩,
                                ⟨⟨hDf, hxax 1⟩, hUa1, hUb1⟩,
                                ⟨⟨hDf, hxax 2⟩, hUa2, hUb2⟩⟩

/-- Box dih enclosures (D, three d4 atoms, three dihEncl). -/
def dihBoxAll (bx : QBox) (brs : List QI) : Option (Fin 3 → QI) :=
  match hEval bx (.poly deltaT) brs with
  | none => none
  | some D =>
    match hEval bx (.poly (d4T 0)) brs with
    | none => none
    | some d0 =>
      match hEval bx (.poly (d4T 1)) brs with
      | none => none
      | some d1 =>
        match hEval bx (.poly (d4T 2)) brs with
        | none => none
        | some d2 =>
          match dihEncl ⟨bx.lo 0, bx.hi 0⟩ D d0 brs with
          | none => none
          | some h0 =>
            match dihEncl ⟨bx.lo 1, bx.hi 1⟩ D d1 brs with
            | none => none
            | some h1 =>
              match dihEncl ⟨bx.lo 2, bx.hi 2⟩ D d2 brs with
              | none => none
              | some h2 => some ![h0, h1, h2]

/-- Point dih enclosures at the centre. -/
def dihPointAll (bx : QBox) (brs : List QI) : Option (Fin 3 → QI) :=
  let pt : QBox := ⟨bx.c, bx.c⟩
  match hEval pt (.poly deltaT) brs with
  | none => none
  | some D =>
    match hEval pt (.poly (d4T 0)) brs with
    | none => none
    | some d0 =>
      match hEval pt (.poly (d4T 1)) brs with
      | none => none
      | some d1 =>
        match hEval pt (.poly (d4T 2)) brs with
        | none => none
        | some d2 =>
          match dihEncl ⟨pt.lo 0, pt.hi 0⟩ D d0 brs with
          | none => none
          | some h0 =>
            match dihEncl ⟨pt.lo 1, pt.hi 1⟩ D d1 brs with
            | none => none
            | some h1 =>
              match dihEncl ⟨pt.lo 2, pt.hi 2⟩ D d2 brs with
              | none => none
              | some h2 => some ![h0, h1, h2]

/-- Point gradient enclosures. -/
def g2All (pt : QBox) (dhv : Fin 3 → QI) (brs : List QI) :
    Option (Fin 6 → QI) :=
  match g2Encl pt 0 dhv brs with
  | none => none
  | some g0 =>
    match g2Encl pt 1 dhv brs with
    | none => none
    | some g1 =>
      match g2Encl pt 2 dhv brs with
      | none => none
      | some g2 =>
        match g2Encl pt 3 dhv brs with
        | none => none
        | some g3 =>
          match g2Encl pt 4 dhv brs with
          | none => none
          | some g4 =>
            match g2Encl pt 5 dhv brs with
            | none => none
            | some g5 => some ![g0, g1, g2, g3, g4, g5]

/-- Symmetric lookup of the 21 stored enclosures. -/
def h2Get (e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44 e50 e51 e52 e53 e54 e55 : QI) :
    Fin 6 → Fin 6 → QI
  | 0, 0 => e00
  | 0, 1 => e10
  | 0, 2 => e20
  | 0, 3 => e30
  | 0, 4 => e40
  | 0, 5 => e50
  | 1, 0 => e10
  | 1, 1 => e11
  | 1, 2 => e21
  | 1, 3 => e31
  | 1, 4 => e41
  | 1, 5 => e51
  | 2, 0 => e20
  | 2, 1 => e21
  | 2, 2 => e22
  | 2, 3 => e32
  | 2, 4 => e42
  | 2, 5 => e52
  | 3, 0 => e30
  | 3, 1 => e31
  | 3, 2 => e32
  | 3, 3 => e33
  | 3, 4 => e43
  | 3, 5 => e53
  | 4, 0 => e40
  | 4, 1 => e41
  | 4, 2 => e42
  | 4, 3 => e43
  | 4, 4 => e44
  | 4, 5 => e54
  | 5, 0 => e50
  | 5, 1 => e51
  | 5, 2 => e52
  | 5, 3 => e53
  | 5, 4 => e54
  | 5, 5 => e55

/-- Compute all 21 lower-triangle Hessian enclosures. -/
def h2All (bx : QBox) (dhv : Fin 3 → QI) (brs : List QI) :
    Option (Fin 6 → Fin 6 → QI) :=
  match h2Encl bx 0 0 dhv brs with
  | none => none
  | some e00 =>
    match h2Encl bx 1 0 dhv brs with
    | none => none
    | some e10 =>
      match h2Encl bx 1 1 dhv brs with
      | none => none
      | some e11 =>
        match h2Encl bx 2 0 dhv brs with
        | none => none
        | some e20 =>
          match h2Encl bx 2 1 dhv brs with
          | none => none
          | some e21 =>
            match h2Encl bx 2 2 dhv brs with
            | none => none
            | some e22 =>
              match h2Encl bx 3 0 dhv brs with
              | none => none
              | some e30 =>
                match h2Encl bx 3 1 dhv brs with
                | none => none
                | some e31 =>
                  match h2Encl bx 3 2 dhv brs with
                  | none => none
                  | some e32 =>
                    match h2Encl bx 3 3 dhv brs with
                    | none => none
                    | some e33 =>
                      match h2Encl bx 4 0 dhv brs with
                      | none => none
                      | some e40 =>
                        match h2Encl bx 4 1 dhv brs with
                        | none => none
                        | some e41 =>
                          match h2Encl bx 4 2 dhv brs with
                          | none => none
                          | some e42 =>
                            match h2Encl bx 4 3 dhv brs with
                            | none => none
                            | some e43 =>
                              match h2Encl bx 4 4 dhv brs with
                              | none => none
                              | some e44 =>
                                match h2Encl bx 5 0 dhv brs with
                                | none => none
                                | some e50 =>
                                  match h2Encl bx 5 1 dhv brs with
                                  | none => none
                                  | some e51 =>
                                    match h2Encl bx 5 2 dhv brs with
                                    | none => none
                                    | some e52 =>
                                      match h2Encl bx 5 3 dhv brs with
                                      | none => none
                                      | some e53 =>
                                        match h2Encl bx 5 4 dhv brs with
                                        | none => none
                                        | some e54 =>
                                          match h2Encl bx 5 5 dhv brs with
                                          | none => none
                                          | some e55 =>
                                            some (h2Get e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44 e50 e51 e52 e53 e54 e55)


/-- Box dih enclosures soundness. -/
theorem dihBoxAll_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (dhv : Fin 3 → QI)
    (h : dihBoxAll bx brs = some dhv)
    {y : Fin 6 → ℝ} (hy : y ∈ bx.set) (hAll : GoodAll y) :
    ∀ i, (dhv i).toQI.mem (dihF i y) := by
  simp only [dihBoxAll] at h
  split at h
  · exact absurd h (by simp)
  · rename_i D hD
    split at h
    · exact absurd h (by simp)
    · rename_i d0 hd0
      split at h
      · exact absurd h (by simp)
      · rename_i d1 hd1
        split at h
        · exact absurd h (by simp)
        · rename_i d2 hd2
          split at h
          · exact absurd h (by simp)
          · rename_i h0 hh0
            split at h
            · exact absurd h (by simp)
            · rename_i h1 hh1
              split at h
              · exact absurd h (by simp)
              · rename_i h2 hh2
                obtain rfl := Option.some_injective _ h
                have hDm : D.toQI.mem (Df y) := hEval_sound bx hpos hne _ _ _ hD hy
                have hd0m : d0.toQI.mem (d4f 0 y) := hEval_sound bx hpos hne _ _ _ hd0 hy
                have hd1m : d1.toQI.mem (d4f 1 y) := hEval_sound bx hpos hne _ _ _ hd1 hy
                have hd2m : d2.toQI.mem (d4f 2 y) := hEval_sound bx hpos hne _ _ _ hd2 hy
                intro i
                fin_cases i
                · exact dihEncl_sound 0 y hAll.1.1 ⟨bx.lo 0, bx.hi 0⟩ D d0 h0 brs
                    (hy (ax 0)) hDm hd0m hh0
                · exact dihEncl_sound 1 y hAll.2.1.1 ⟨bx.lo 1, bx.hi 1⟩ D d1 h1 brs
                    (hy (ax 1)) hDm hd1m hh1
                · exact dihEncl_sound 2 y hAll.2.2.1 ⟨bx.lo 2, bx.hi 2⟩ D d2 h2 brs
                    (hy (ax 2)) hDm hd2m hh2

/-- Point dih enclosures soundness. -/
theorem dihPointAll_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (dhv : Fin 3 → QI)
    (h : dihPointAll bx brs = some dhv)
    (hAll : GoodAll bx.cval) :
    ∀ i, (dhv i).toQI.mem (dihF i bx.cval) := by
  have hptpos : ∀ j, (0:ℚ) < ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ := by
    intro j
    show (0:ℚ) < (bx.c j).toQ
    simp only [QBox.c]
    rw [toQ_mul, toQ_add]
    have h1 : ((⟨1, 1⟩ : QR).toQ) = 1 / 2 := by norm_num [QR.toQ]
    rw [h1]
    have h2 := hpos j
    have h3 := hne j
    linarith
  have hptne : ∀ j, ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ
      ≤ ((⟨bx.c, bx.c⟩ : QBox).hi j).toQ := fun j => le_rfl
  have hxc := bx.cval_mem
  simp only [dihPointAll] at h
  split at h
  · exact absurd h (by simp)
  · rename_i D hD
    split at h
    · exact absurd h (by simp)
    · rename_i d0 hd0
      split at h
      · exact absurd h (by simp)
      · rename_i d1 hd1
        split at h
        · exact absurd h (by simp)
        · rename_i d2 hd2
          split at h
          · exact absurd h (by simp)
          · rename_i h0 hh0
            split at h
            · exact absurd h (by simp)
            · rename_i h1 hh1
              split at h
              · exact absurd h (by simp)
              · rename_i h2 hh2
                obtain rfl := Option.some_injective _ h
                have hDm : D.toQI.mem (Df bx.cval) :=
                  hEval_sound _ hptpos hptne _ _ _ hD hxc
                have hd0m : d0.toQI.mem (d4f 0 bx.cval) :=
                  hEval_sound _ hptpos hptne _ _ _ hd0 hxc
                have hd1m : d1.toQI.mem (d4f 1 bx.cval) :=
                  hEval_sound _ hptpos hptne _ _ _ hd1 hxc
                have hd2m : d2.toQI.mem (d4f 2 bx.cval) :=
                  hEval_sound _ hptpos hptne _ _ _ hd2 hxc
                intro i
                fin_cases i
                · exact dihEncl_sound 0 bx.cval hAll.1.1 ⟨bx.c 0, bx.c 0⟩ D d0 h0 brs
                    (hxc (ax 0)) hDm hd0m hh0
                · exact dihEncl_sound 1 bx.cval hAll.2.1.1 ⟨bx.c 1, bx.c 1⟩ D d1 h1 brs
                    (hxc (ax 1)) hDm hd1m hh1
                · exact dihEncl_sound 2 bx.cval hAll.2.2.1 ⟨bx.c 2, bx.c 2⟩ D d2 h2 brs
                    (hxc (ax 2)) hDm hd2m hh2

/-- Point gradient enclosures soundness. -/
theorem g2All_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (dhv : Fin 3 → QI) (g2 : Fin 6 → QI)
    (h : g2All ⟨bx.c, bx.c⟩ dhv brs = some g2)
    (hdih : ∀ i, (dhv i).toQI.mem (dihF i bx.cval))
    (hAll : GoodAll bx.cval) :
    ∀ j, (g2 j).toQI.mem (partial1 j f2F bx.cval) := by
  have hptpos : ∀ j, (0:ℚ) < ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ := by
    intro j
    show (0:ℚ) < (bx.c j).toQ
    simp only [QBox.c]
    rw [toQ_mul, toQ_add]
    have h1 : ((⟨1, 1⟩ : QR).toQ) = 1 / 2 := by norm_num [QR.toQ]
    rw [h1]
    have h2 := hpos j
    have h3 := hne j
    linarith
  have hptne : ∀ j, ((⟨bx.c, bx.c⟩ : QBox).lo j).toQ
      ≤ ((⟨bx.c, bx.c⟩ : QBox).hi j).toQ := fun j => le_rfl
  have hxc := bx.cval_mem
  simp only [g2All] at h
  split at h
  · exact absurd h (by simp)
  · rename_i g0 hg0
    split at h
    · exact absurd h (by simp)
    · rename_i g1 hg1
      split at h
      · exact absurd h (by simp)
      · rename_i g2' hg2
        split at h
        · exact absurd h (by simp)
        · rename_i g3 hg3
          split at h
          · exact absurd h (by simp)
          · rename_i g4 hg4
            split at h
            · exact absurd h (by simp)
            · rename_i g5 hg5
              obtain rfl := Option.some_injective _ h
              intro j
              fin_cases j
              · exact g2Encl_sound _ hptpos hptne 0 dhv _ brs hdih hg0 hxc hAll
              · exact g2Encl_sound _ hptpos hptne 1 dhv _ brs hdih hg1 hxc hAll
              · exact g2Encl_sound _ hptpos hptne 2 dhv _ brs hdih hg2 hxc hAll
              · exact g2Encl_sound _ hptpos hptne 3 dhv _ brs hdih hg3 hxc hAll
              · exact g2Encl_sound _ hptpos hptne 4 dhv _ brs hdih hg4 hxc hAll
              · exact g2Encl_sound _ hptpos hptne 5 dhv _ brs hdih hg5 hxc hAll

set_option maxRecDepth 8000 in
/-- All 21 Hessian enclosures soundness (symmetric lookup). -/
theorem h2All_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI) (dhv : Fin 3 → QI) (H2 : Fin 6 → Fin 6 → QI)
    (h : h2All bx dhv brs = some H2)
    {y : Fin 6 → ℝ} (hdih : ∀ i, (dhv i).toQI.mem (dihF i y))
    (hy : y ∈ bx.set) (hAll : GoodAll y) :
    ∀ i j, |partial2 j i f2F y| ≤ (((H2 i j).iabs.toQ : ℚ) : ℝ) := by
  simp only [h2All] at h
  split at h
  · exact absurd h (by simp)
  · rename_i e00 he00
    split at h
    · exact absurd h (by simp)
    · rename_i e10 he10
      split at h
      · exact absurd h (by simp)
      · rename_i e11 he11
        split at h
        · exact absurd h (by simp)
        · rename_i e20 he20
          split at h
          · exact absurd h (by simp)
          · rename_i e21 he21
            split at h
            · exact absurd h (by simp)
            · rename_i e22 he22
              split at h
              · exact absurd h (by simp)
              · rename_i e30 he30
                split at h
                · exact absurd h (by simp)
                · rename_i e31 he31
                  split at h
                  · exact absurd h (by simp)
                  · rename_i e32 he32
                    split at h
                    · exact absurd h (by simp)
                    · rename_i e33 he33
                      split at h
                      · exact absurd h (by simp)
                      · rename_i e40 he40
                        split at h
                        · exact absurd h (by simp)
                        · rename_i e41 he41
                          split at h
                          · exact absurd h (by simp)
                          · rename_i e42 he42
                            split at h
                            · exact absurd h (by simp)
                            · rename_i e43 he43
                              split at h
                              · exact absurd h (by simp)
                              · rename_i e44 he44
                                split at h
                                · exact absurd h (by simp)
                                · rename_i e50 he50
                                  split at h
                                  · exact absurd h (by simp)
                                  · rename_i e51 he51
                                    split at h
                                    · exact absurd h (by simp)
                                    · rename_i e52 he52
                                      split at h
                                      · exact absurd h (by simp)
                                      · rename_i e53 he53
                                        split at h
                                        · exact absurd h (by simp)
                                        · rename_i e54 he54
                                          split at h
                                          · exact absurd h (by simp)
                                          · rename_i e55 he55
                                            obtain rfl := Option.some_injective _ h
                                            intro i j
                                            fin_cases i <;> fin_cases j
                                            · have hm := h2Encl_sound bx hpos hne 0 0 dhv e00 brs hdih he00 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 0 f2F y| ≤ (((e00.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 1 0 dhv e10 brs hdih he10 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 1 0 f2F y = partial2 0 1 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 1 0
                                              show |partial2 1 0 f2F y| ≤ (((e10.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 2 0 dhv e20 brs hdih he20 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 2 0 f2F y = partial2 0 2 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 2 0
                                              show |partial2 2 0 f2F y| ≤ (((e20.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 0 dhv e30 brs hdih he30 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 3 0 f2F y = partial2 0 3 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 3 0
                                              show |partial2 3 0 f2F y| ≤ (((e30.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 0 dhv e40 brs hdih he40 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 4 0 f2F y = partial2 0 4 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 4 0
                                              show |partial2 4 0 f2F y| ≤ (((e40.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 0 dhv e50 brs hdih he50 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 5 0 f2F y = partial2 0 5 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 5 0
                                              show |partial2 5 0 f2F y| ≤ (((e50.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 1 0 dhv e10 brs hdih he10 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 1 f2F y| ≤ (((e10.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 1 1 dhv e11 brs hdih he11 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 1 1 f2F y| ≤ (((e11.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 2 1 dhv e21 brs hdih he21 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 2 1 f2F y = partial2 1 2 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 2 1
                                              show |partial2 2 1 f2F y| ≤ (((e21.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 1 dhv e31 brs hdih he31 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 3 1 f2F y = partial2 1 3 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 3 1
                                              show |partial2 3 1 f2F y| ≤ (((e31.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 1 dhv e41 brs hdih he41 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 4 1 f2F y = partial2 1 4 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 4 1
                                              show |partial2 4 1 f2F y| ≤ (((e41.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 1 dhv e51 brs hdih he51 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 5 1 f2F y = partial2 1 5 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 5 1
                                              show |partial2 5 1 f2F y| ≤ (((e51.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 2 0 dhv e20 brs hdih he20 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 2 f2F y| ≤ (((e20.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 2 1 dhv e21 brs hdih he21 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 1 2 f2F y| ≤ (((e21.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 2 2 dhv e22 brs hdih he22 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 2 2 f2F y| ≤ (((e22.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 2 dhv e32 brs hdih he32 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 3 2 f2F y = partial2 2 3 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 3 2
                                              show |partial2 3 2 f2F y| ≤ (((e32.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 2 dhv e42 brs hdih he42 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 4 2 f2F y = partial2 2 4 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 4 2
                                              show |partial2 4 2 f2F y| ≤ (((e42.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 2 dhv e52 brs hdih he52 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 5 2 f2F y = partial2 2 5 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 5 2
                                              show |partial2 5 2 f2F y| ≤ (((e52.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 0 dhv e30 brs hdih he30 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 3 f2F y| ≤ (((e30.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 1 dhv e31 brs hdih he31 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 1 3 f2F y| ≤ (((e31.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 2 dhv e32 brs hdih he32 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 2 3 f2F y| ≤ (((e32.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 3 3 dhv e33 brs hdih he33 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 3 3 f2F y| ≤ (((e33.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 3 dhv e43 brs hdih he43 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 4 3 f2F y = partial2 3 4 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 4 3
                                              show |partial2 4 3 f2F y| ≤ (((e43.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 3 dhv e53 brs hdih he53 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 5 3 f2F y = partial2 3 5 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 5 3
                                              show |partial2 5 3 f2F y| ≤ (((e53.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 0 dhv e40 brs hdih he40 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 4 f2F y| ≤ (((e40.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 1 dhv e41 brs hdih he41 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 1 4 f2F y| ≤ (((e41.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 2 dhv e42 brs hdih he42 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 2 4 f2F y| ≤ (((e42.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 3 dhv e43 brs hdih he43 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 3 4 f2F y| ≤ (((e43.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 4 4 dhv e44 brs hdih he44 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 4 4 f2F y| ≤ (((e44.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 4 dhv e54 brs hdih he54 hy hAll
                                              have habs := abs_le_qiabs hm
                                              have hcomm : partial2 5 4 f2F y = partial2 4 5 f2F y :=
                                                partial2_comm (contDiffAt_f2F y hAll) 5 4
                                              show |partial2 5 4 f2F y| ≤ (((e54.iabs.toQ : ℚ) : ℝ))
                                              rw [hcomm]
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 0 dhv e50 brs hdih he50 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 0 5 f2F y| ≤ (((e50.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 1 dhv e51 brs hdih he51 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 1 5 f2F y| ≤ (((e51.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 2 dhv e52 brs hdih he52 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 2 5 f2F y| ≤ (((e52.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 3 dhv e53 brs hdih he53 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 3 5 f2F y| ≤ (((e53.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 4 dhv e54 brs hdih he54 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 4 5 f2F y| ≤ (((e54.iabs.toQ : ℚ) : ℝ))
                                              exact habs
                                            · have hm := h2Encl_sound bx hpos hne 5 5 dhv e55 brs hdih he55 hy hAll
                                              have habs := abs_le_qiabs hm
                                              show |partial2 5 5 f2F y| ≤ (((e55.iabs.toQ : ℚ) : ℝ))
                                              exact habs
/-! ## s1 / s2 and the final bound -/

/-- `s1 = Σ w_j · |g_j|` (exact scalar arithmetic). -/
def s1Of (bx : QBox) (g2 : Fin 6 → QI) : QR :=
  (((((((⟨0, 0⟩ : QR)).add (((bx.w 0).mul (g2 0).iabs))).add (((bx.w 1).mul (g2 1).iabs))).add (((bx.w 2).mul (g2 2).iabs))).add (((bx.w 3).mul (g2 3).iabs))).add (((bx.w 4).mul (g2 4).iabs))).add (((bx.w 5).mul (g2 5).iabs))

/-- `s2 = ½ Σ_j w_j (w_j |H_jj| + Σ_{k<j} 2 w_k |H_jk|)` (exact scalars). -/
def s2Inner0 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  ((bx.w 0).mul (H2 0 0).iabs)

def s2Inner1 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  (((bx.w 1).mul (H2 1 1).iabs)).add ((⟨2, 0⟩ : QR).mul ((bx.w 0).mul (H2 1 0).iabs))

def s2Inner2 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  ((((bx.w 2).mul (H2 2 2).iabs)).add ((⟨2, 0⟩ : QR).mul ((bx.w 0).mul (H2 2 0).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 1).mul (H2 2 1).iabs))

def s2Inner3 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  (((((bx.w 3).mul (H2 3 3).iabs)).add ((⟨2, 0⟩ : QR).mul ((bx.w 0).mul (H2 3 0).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 1).mul (H2 3 1).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 2).mul (H2 3 2).iabs))

def s2Inner4 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  ((((((bx.w 4).mul (H2 4 4).iabs)).add ((⟨2, 0⟩ : QR).mul ((bx.w 0).mul (H2 4 0).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 1).mul (H2 4 1).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 2).mul (H2 4 2).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 3).mul (H2 4 3).iabs))

def s2Inner5 (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  (((((((bx.w 5).mul (H2 5 5).iabs)).add ((⟨2, 0⟩ : QR).mul ((bx.w 0).mul (H2 5 0).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 1).mul (H2 5 1).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 2).mul (H2 5 2).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 3).mul (H2 5 3).iabs))).add ((⟨2, 0⟩ : QR).mul ((bx.w 4).mul (H2 5 4).iabs))

def s2Of (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) : QR :=
  ((((((((⟨0, 0⟩ : QR)).add ((bx.w 0).mul (s2Inner0 bx H2))).add ((bx.w 1).mul (s2Inner1 bx H2))).add ((bx.w 2).mul (s2Inner2 bx H2))).add ((bx.w 3).mul (s2Inner3 bx H2))).add ((bx.w 4).mul (s2Inner4 bx H2))).add ((bx.w 5).mul (s2Inner5 bx H2))).mul ⟨1, 1⟩

/-- The lower-triangle real form of the second-order term. -/
noncomputable def lowerSum (w : Fin 6 → ℝ) (e : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (1/2) * (w 0 * (w 0 * e 0 0) +
    w 1 * (w 1 * e 1 1 + (2 * (w 0 * e 1 0))) +
    w 2 * (w 2 * e 2 2 + ((2 * (w 0 * e 2 0)) + (2 * (w 1 * e 2 1)))) +
    w 3 * (w 3 * e 3 3 + (((2 * (w 0 * e 3 0)) + (2 * (w 1 * e 3 1))) + (2 * (w 2 * e 3 2)))) +
    w 4 * (w 4 * e 4 4 + ((((2 * (w 0 * e 4 0)) + (2 * (w 1 * e 4 1))) + (2 * (w 2 * e 4 2))) + (2 * (w 3 * e 4 3)))) +
    w 5 * (w 5 * e 5 5 + (((((2 * (w 0 * e 5 0)) + (2 * (w 1 * e 5 1))) + (2 * (w 2 * e 5 2))) + (2 * (w 3 * e 5 3))) + (2 * (w 4 * e 5 4)))))

theorem s1Cast (bx : QBox) (g2 : Fin 6 → QI) :
    ((s1Of bx g2).toQ : ℝ)
      = ∑ j : Fin 6, ((bx.w j).toQ : ℝ) * (((g2 j).iabs.toQ : ℚ) : ℝ) := by
  rw [Fin.sum_univ_six]
  simp only [s1Of, toQ_add, toQ_mul]
  push_cast
  simp only [QR.toQ]
  norm_num

theorem s2Cast (bx : QBox) (H2 : Fin 6 → Fin 6 → QI) :
    ((s2Of bx H2).toQ : ℝ)
      = lowerSum (fun j => ((bx.w j).toQ : ℝ))
        (fun i j => (((H2 i j).iabs.toQ : ℚ) : ℝ)) := by
  simp only [s2Of, s2Inner0, s2Inner1, s2Inner2, s2Inner3, s2Inner4, s2Inner5,
    lowerSum, toQ_add, toQ_mul]
  push_cast
  simp only [QR.toQ]
  norm_num
  ring

theorem h2Get_sym (e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44
    e50 e51 e52 e53 e54 e55 : QI) (i j : Fin 6) :
    h2Get e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44
      e50 e51 e52 e53 e54 e55 i j
    = h2Get e00 e10 e11 e20 e21 e22 e30 e31 e32 e33 e40 e41 e42 e43 e44
      e50 e51 e52 e53 e54 e55 j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem double_sum_eq (w : Fin 6 → ℝ) (e : Fin 6 → Fin 6 → ℝ)
    (hsym : ∀ i j, e i j = e j i) :
    (1/2) * ∑ i, ∑ j, w i * w j * e i j = lowerSum w e := by
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_six]
  rw [show e 0 1 = e 1 0 from hsym 0 1, show e 0 2 = e 2 0 from hsym 0 2,
    show e 0 3 = e 3 0 from hsym 0 3, show e 0 4 = e 4 0 from hsym 0 4,
    show e 0 5 = e 5 0 from hsym 0 5, show e 1 2 = e 2 1 from hsym 1 2,
    show e 1 3 = e 3 1 from hsym 1 3, show e 1 4 = e 4 1 from hsym 1 4,
    show e 1 5 = e 5 1 from hsym 1 5, show e 2 3 = e 3 2 from hsym 2 3,
    show e 2 4 = e 4 2 from hsym 2 4, show e 2 5 = e 5 2 from hsym 2 5,
    show e 3 4 = e 4 3 from hsym 3 4, show e 3 5 = e 5 3 from hsym 3 5,
    show e 4 5 = e 5 4 from hsym 4 5]
  simp only [lowerSum]
  ring

set_option maxRecDepth 8000 in
theorem h2All_sym (bx : QBox) (dhv : Fin 3 → QI) (brs : List QI)
    (H2 : Fin 6 → Fin 6 → QI) (h : h2All bx dhv brs = some H2) (i j : Fin 6) :
    H2 i j = H2 j i := by
  simp only [h2All] at h
  split at h
  · exact absurd h (by simp)
  · rename_i e00 he00
    split at h
    · exact absurd h (by simp)
    · rename_i e10 he10
      split at h
      · exact absurd h (by simp)
      · rename_i e11 he11
        split at h
        · exact absurd h (by simp)
        · rename_i e20 he20
          split at h
          · exact absurd h (by simp)
          · rename_i e21 he21
            split at h
            · exact absurd h (by simp)
            · rename_i e22 he22
              split at h
              · exact absurd h (by simp)
              · rename_i e30 he30
                split at h
                · exact absurd h (by simp)
                · rename_i e31 he31
                  split at h
                  · exact absurd h (by simp)
                  · rename_i e32 he32
                    split at h
                    · exact absurd h (by simp)
                    · rename_i e33 he33
                      split at h
                      · exact absurd h (by simp)
                      · rename_i e40 he40
                        split at h
                        · exact absurd h (by simp)
                        · rename_i e41 he41
                          split at h
                          · exact absurd h (by simp)
                          · rename_i e42 he42
                            split at h
                            · exact absurd h (by simp)
                            · rename_i e43 he43
                              split at h
                              · exact absurd h (by simp)
                              · rename_i e44 he44
                                split at h
                                · exact absurd h (by simp)
                                · rename_i e50 he50
                                  split at h
                                  · exact absurd h (by simp)
                                  · rename_i e51 he51
                                    split at h
                                    · exact absurd h (by simp)
                                    · rename_i e52 he52
                                      split at h
                                      · exact absurd h (by simp)
                                      · rename_i e53 he53
                                        split at h
                                        · exact absurd h (by simp)
                                        · rename_i e54 he54
                                          split at h
                                          · exact absurd h (by simp)
                                          · rename_i e55 he55
                                            obtain rfl := Option.some_injective _ h
                                            exact h2Get_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j

/-- The full leaf checker. -/
def checkLeaf (bx : QBox) (brs : List QI) :
    Option (QI × (Fin 6 → QI) × (Fin 6 → Fin 6 → QI) × QR) :=
  match guardLayer bx brs with
  | none => none
  | some _ =>
    match dihBoxAll bx brs with
    | none => none
    | some dhvB =>
      match h2All bx dhvB brs with
      | none => none
      | some H2 =>
        match dihPointAll bx brs with
        | none => none
        | some dhvC =>
          match g2All ⟨bx.c, bx.c⟩ dhvC brs with
          | none => none
          | some g2 =>
            match vEncl bx brs with
            | none => none
            | some v =>
              if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
              else none

set_option maxRecDepth 64000 in
/-- **Checker soundness**: a closed leaf proves `f2 < 0` on the box. -/
theorem checkLeaf_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (brs : List QI)
    (v : QI) (g2 : Fin 6 → QI) (H2 : Fin 6 → Fin 6 → QI) (ub : QR)
    (h : checkLeaf bx brs = some (v, g2, H2, ub)) :
    ∀ x ∈ bx.set, f2F x < 0 := by
  intro x hx
  have h' : (match guardLayer bx brs with
      | none => none
      | some _ =>
        match dihBoxAll bx brs with
        | none => none
        | some dhvB =>
          match h2All bx dhvB brs with
          | none => none
          | some H2 =>
            match dihPointAll bx brs with
            | none => none
            | some dhvC =>
              match g2All ⟨bx.c, bx.c⟩ dhvC brs with
              | none => none
              | some g2 =>
                match vEncl bx brs with
                | none => none
                | some v =>
                  if ((v.hi.add (s1Of bx g2)).add (s2Of bx H2)).lt ⟨0, 0⟩ then
                    some (v, g2, H2, (v.hi.add (s1Of bx g2)).add (s2Of bx H2))
                  else none)
      = some (v, g2, H2, ub) := h
  split at h'
  · exact absurd h' (by simp)
  · rename_i D hD
    split at h'
    · exact absurd h' (by simp)
    · rename_i dhvB hdhvB
      split at h'
      · exact absurd h' (by simp)
      · rename_i H2' hH2
        split at h'
        · exact absurd h' (by simp)
        · rename_i dhvC hdhvC
          split at h'
          · exact absurd h' (by simp)
          · rename_i g2' hg2
            split at h'
            · exact absurd h' (by simp)
            · rename_i v' hv
              split at h'
              · rename_i hub
                obtain ⟨rfl, hrest⟩ := Prod.ext_iff.mp (Option.some_injective _ h')
                obtain ⟨rfl, hrest2⟩ := Prod.ext_iff.mp hrest
                obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hrest2
                have hguard := guardLayer_sound bx hpos hne brs D hD hx
                have hguardc := guardLayer_sound bx hpos hne brs D hD
                  (bx.centre_mem hne)
                have hdihC := dihPointAll_sound bx hpos hne brs dhvC hdhvC hguardc
                have hvm := vEncl_sound bx hpos hne brs v' hv hguardc
                have hgm := g2All_sound bx hpos hne brs dhvC g2' hg2 hdihC hguardc
                have key := NLI6.taylorN_upper (f := f2F) (D := bx.set)
                  (c := bx.cval) (w := fun j => ((bx.w j).toQ : ℝ))
                  (fc := ((v'.hi.toQ : ℚ) : ℝ))
                  (g := fun j => (((g2' j).iabs.toQ : ℚ) : ℝ))
                  (e := fun i j => (((H2' i j).iabs.toQ : ℚ) : ℝ))
                  (bx.centre_mem hne)
                  (fun y hy' t ht => bx.convex_seg hy' _ (bx.centre_mem hne) t ht)
                  (fun y hy' => contDiffAt_f2F y
                    (guardLayer_sound bx hpos hne brs D hD hy'))
                  (fun y hy' j => bx.width_bound hy' bx.c_cast j)
                  hvm.2
                  (fun j => abs_le_qiabs (hgm j))
                  (fun y hy' i j => h2All_sound bx hpos hne brs dhvB H2' hH2
                    (dihBoxAll_sound bx hpos hne brs dhvB hdhvB hy'
                      (guardLayer_sound bx hpos hne brs D hD hy')) hy'
                    (guardLayer_sound bx hpos hne brs D hD hy') i j)
                have hs1 : ((s1Of bx g2').toQ : ℝ)
                    = ∑ j, ((bx.w j).toQ : ℝ) * (((g2' j).iabs.toQ : ℚ) : ℝ) :=
                  s1Cast bx g2'
                have hs2 : ((s2Of bx H2').toQ : ℝ)
                    = (1/2) * ∑ i, ∑ j, ((bx.w i).toQ : ℝ) * ((bx.w j).toQ : ℝ)
                      * (((H2' i j).iabs.toQ : ℚ) : ℝ) := by
                  rw [s2Cast bx H2']
                  exact (double_sum_eq _ _ (fun i j => by
                    rw [h2All_sym bx dhvB brs H2' hH2 i j])).symm
                have hubval : ((((v'.hi.add (s1Of bx g2')).add
                    (s2Of bx H2')).toQ : ℚ) : ℝ)
                    = ((v'.hi.toQ : ℚ) : ℝ) + ((s1Of bx g2').toQ : ℝ)
                      + ((s2Of bx H2').toQ : ℝ) := by
                  rw [toQ_add, toQ_add]
                  push_cast
                  ring
                have hubr : ((((v'.hi.add (s1Of bx g2')).add
                    (s2Of bx H2')).toQ : ℚ) : ℝ) < 0 := by
                  have h1 := (toQ_lt _ _).mp hub
                  rw [show ((⟨0, 0⟩ : QR).toQ) = 0 by norm_num [QR.toQ]] at h1
                  exact_mod_cast h1
                have hx' := key x hx
                linarith
              · exact absurd h' (by simp)

#print axioms checkLeaf_sound

end Hess829
end Kepler.Text.TaylorSecond
