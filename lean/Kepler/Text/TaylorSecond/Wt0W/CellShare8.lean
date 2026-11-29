/-
Cell-level sharing kit for the wt0 80-pass cell, lane `wt0-cell-pilot-w1`.

The 264-node DAG *shape* (ops, operand indices, tag-0 constants, tag-7 literal
payloads) and the function-level alignment fold are cell-shared; only the nine
`sqrt` literal pairs and the per-pass `(lo, hi, cQ, wQ)` differ between passes
(measured: sharing the pass-0 sqrt literals fails the sibling at node 44; a
union over the 80 passes fails 61/80; a cell-wide single pass fails slack).

This file provides:

* `PKey`/`pkey` — the function-level key of a `PNode2` (the fields `fStepP`
  and `posOk`/`pre0` actually read);
* `fStepP_key` — `fStepP` depends only on the key;
* `FoldP_key_congr` — a generic positional-fold congruence along key-equal
  lists (a *named* theorem: instantiating it per pass never re-evaluates the
  shared fold);
* `posOk_key`/`all_pre_key` — position and shape preconditions transfer along
  key-equal lists;
* `MatanOracleG`/`seedG`/`litCstG`/`hypStepG`/`sStepG` — the semantic step
  made generic over the certificate and its context;
* `sStepG_sound` / `hfPG` — the data-step and function-step agreements,
  transported verbatim from `Wt0Instance.hstep0` / `Wt0AlignP.hfP` (the only
  changes are the generic `cert`/`ctx`/`MatanOracleG` types);
* `sRoot_f263_share` — one application of `AlignKit2.sRoot_f_eqP` at an
  arbitrary pass, reusing the shared `Wt0AlignP.hfoldP263`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no limit changes.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0AlignP

namespace Kepler.Text.TaylorSecond
namespace Wt0Cell

open Kepler.Text
open HOL2
open Wt0Jet
open NLI2
open Wt0GI
open Wt0GILeaf

set_option autoImplicit false

/-! ## The function-level key -/

/-- The fields of a `PNode2` that the function-level mirror and the shape
preconditions read.  Everything else (the `sqrt` literal pairs and the other
stored channels) is data the checker verifies but the `.f` mirror never sees. -/
structure PKey where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  pa : Nat
  pb : Nat
  lit : JetD
  deriving DecidableEq, Repr

/-- The key stores `p0` only for constant nodes: every other tag's `p0` is
data that the checker verifies but the `.f` mirror never reads. -/
def pkey (pn : PNode2) : PKey :=
  { op := pn.src.op, a := pn.src.a, b := pn.src.b,
    p0 := if pn.src.op = 6 then dZero else pn.src.p0,
    pa := pn.pa, pb := pn.pb, lit := pn.src.lit }

theorem pkey_op {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.src.op = pn'.src.op :=
  congrArg PKey.op h

theorem pkey_a {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.src.a = pn'.src.a :=
  congrArg PKey.a h

theorem pkey_b {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.src.b = pn'.src.b :=
  congrArg PKey.b h

theorem pkey_p0 {pn pn' : PNode2} (h : pkey pn = pkey pn') :
    (pkey pn).p0 = (pkey pn').p0 :=
  congrArg PKey.p0 h

theorem pkey_pa {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.pa = pn'.pa :=
  congrArg PKey.pa h

theorem pkey_pb {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.pb = pn'.pb :=
  congrArg PKey.pb h

theorem pkey_lit {pn pn' : PNode2} (h : pkey pn = pkey pn') : pn.src.lit = pn'.src.lit :=
  congrArg PKey.lit h

/-- **`fStepP` reads only the key.** -/
theorem fStepP_key {prev : List ((Fin 3 → ℝ) → ℝ)} {pn pn' : PNode2}
    (h : pkey pn = pkey pn') : fStepP prev pn = fStepP prev pn' := by
  obtain ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ := pn
  obtain ⟨⟨op', a', b', p0', p1', p2', p3', lit'⟩, pa', pb'⟩ := pn'
  have h1 : op = op' := pkey_op h
  have h2 : a = a' := pkey_a h
  have h3 : b = b' := pkey_b h
  have h5 : pa = pa' := pkey_pa h
  have h6 : pb = pb' := pkey_pb h
  have h7 : lit = lit' := pkey_lit h
  subst h1 h2 h3 h5 h6 h7
  have hp0 : p0 = p0' ∨ op = 6 := by
    have hp := pkey_p0 h
    simp only [pkey] at hp
    by_cases h6 : op = 6
    · exact Or.inr h6
    · left
      simpa only [if_neg h6] using hp
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | op
  · rcases hp0 with h4 | h6
    · subst h4; rfl
    · omega
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases hp0 with h4 | h6
    · subst h4; rfl
    · omega

/-- **Fold congruence along key-equal lists.**  This is the theorem that lets a
per-pass certificate reuse the shared function-level fold without ever
re-evaluating `fStepP` on the concrete 264-node accumulator. -/
theorem FoldP_key_congr {α : Type} (step : List α → PNode2 → Option α)
    (hstep : ∀ (prev : List α) (pn pn' : PNode2), pkey pn = pkey pn' → step prev pn = step prev pn') :
    ∀ (l l' : List PNode2), l.map pkey = l'.map pkey → ∀ acc : List α,
      FoldP step l acc = FoldP step l' acc
  | [], l', h, acc => by
    have h' : l' = [] := by
      cases l' with
      | nil => rfl
      | cons p ps => simp at h
    subst h'
    rfl
  | pn :: rest, l', h, acc => by
    cases l' with
    | nil => simp at h
    | cons pn' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hk, hrest⟩ := h
      rw [FoldP_cons, FoldP_cons, hstep acc pn pn' hk]
      cases hs : step acc pn' with
      | none => rfl
      | some x =>
        simp only [Option.bind_some]
        exact FoldP_key_congr step hstep rest rest' hrest (x :: acc)

/-! ## Shape-precondition transfer -/

/-- `pre0` reads only the key (op, a, lit). -/
theorem pre0_key {pn pn' : PNode2} (h : pkey pn = pkey pn') :
    pre0 pn.src = pre0 pn'.src := by
  have h1 : pn.src.op = pn'.src.op := pkey_op h
  have h2 : pn.src.a = pn'.src.a := pkey_a h
  have h3 : pn.src.lit = pn'.src.lit := pkey_lit h
  unfold pre0 nodeOK litOK opOK
  simp only [h1, h2, h3]

/-! ## The per-pass sqrt-literal table -/

/-- The nine `sqrt` nodes' literal pairs (`V1`, `V2`), keyed by their child
index.  This is the only node data that varies between passes of a cell. -/
structure SqrtTab where
  a43 : QI × QI
  a1 : QI × QI
  a5 : QI × QI
  a101 : QI × QI
  a7 : QI × QI
  a152 : QI × QI
  a189 : QI × QI
  a213 : QI × QI
  a237 : QI × QI

/-- Replace the stored literals of every `sqrt` node by the table's pair. -/
def replaceSqrt (tab : SqrtTab) (pn : PNode2) : PNode2 :=
  if pn.src.op = 6 then
    let v : QI × QI :=
      match pn.src.a with
      | 43 => tab.a43
      | 1 => tab.a1
      | 5 => tab.a5
      | 101 => tab.a101
      | 7 => tab.a7
      | 152 => tab.a152
      | 189 => tab.a189
      | 213 => tab.a213
      | 237 => tab.a237
      | _ => (⟨pn.src.p0, pn.src.p1⟩, ⟨pn.src.p2, pn.src.p3⟩)
    ⟨{ pn.src with p0 := v.1.lo, p1 := v.1.hi, p2 := v.2.lo, p3 := v.2.hi }, pn.pa, pn.pb⟩
  else pn

/-- The replacement does not move the key. -/
theorem pkey_replace (tab : SqrtTab) (pn : PNode2) : pkey (replaceSqrt tab pn) = pkey pn := by
  unfold replaceSqrt
  by_cases h6 : pn.src.op = 6
  · cases pn with
    | mk src pa pb =>
      cases src with
      | mk op a b p0 p1 p2 p3 lit =>
        have h6' : op = 6 := h6
        subst h6'
        rfl
  · simp only [h6, if_false]

theorem map_congr_mem {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    rw [h a (by simp)]
    exact congrArg (fun t => _ :: t) (ih (fun x hx => h x (by simp [hx])))

/-- **Key invariance of a per-pass node list.** -/
theorem hkeys_replace (tab : SqrtTab) :
    (pnodes.map (replaceSqrt tab)).map pkey = pnodes.map pkey := by
  rw [List.map_map]
  exact map_congr_mem (fun a _ => pkey_replace tab a)

/-! ## The per-pass `matan` sqrt table (w-form `t > 1`) -/

/-- The six `matan` nodes' rational `√` brackets `(ql, qh)` for the child slot
`A.v` (`ql² ≤ A.v.lo ≤ A.v.hi ≤ qh²`), keyed by the node's **child index**
`src.a` (`67,121,171,205,228,252` — the only operand a `matan` node reads; the
table is per-pass anyway).  The bracketed node payload is `p1 = ql`,
`p2 = qh`; `p0`/`p3` stay `dZero` (`p0` is part of `PKey` for non-`sqrt` tags,
`p1`/`p2` are not). -/
structure MatanTab where
  a67 : QR × QR
  a121 : QR × QR
  a171 : QR × QR
  a205 : QR × QR
  a228 : QR × QR
  a252 : QR × QR

/-- Replace the w-form payload of every `matan` node by the table's pair
(`p1 := ql`, `p2 := qh`; every other field untouched). -/
def replaceMatan (tab : MatanTab) (pn : PNode2) : PNode2 :=
  if pn.src.op = 8 then
    let v : QR × QR :=
      match pn.src.a with
      | 67 => tab.a67
      | 121 => tab.a121
      | 171 => tab.a171
      | 205 => tab.a205
      | 228 => tab.a228
      | 252 => tab.a252
      | _ => (dZero, dZero)
    ⟨{ pn.src with p1 := v.1, p2 := v.2 }, pn.pa, pn.pb⟩
  else pn

/-- The `matan` payload does not move the key: `pkey` stores `p0` only (and
`p0` is untouched); `p1`/`p2`/`p3` are never read by `PKey`. -/
theorem pkey_replaceM (tab : MatanTab) (pn : PNode2) :
    pkey (replaceMatan tab pn) = pkey pn := by
  unfold replaceMatan
  by_cases h8 : pn.src.op = 8
  · cases pn with
    | mk src pa pb =>
      cases src with
      | mk op a b p0 p1 p2 p3 lit =>
        have h8' : op = 8 := h8
        subst h8'
        rfl
  · simp only [h8, if_false]

/-- The per-pass node list of the w-form cells: `sqrt` literals then `matan`
payloads. -/
def replaceNodes (tab : SqrtTab) (mtab : MatanTab) (pn : PNode2) : PNode2 :=
  replaceMatan mtab (replaceSqrt tab pn)

/-- **Key invariance of the composed replacement** (the shared function-level
fold is reused verbatim). -/
theorem hkeys_replaceMW (tab : SqrtTab) (mtab : MatanTab) :
    (pnodes.map (replaceNodes tab mtab)).map pkey = pnodes.map pkey := by
  rw [List.map_map]
  simp only [Function.comp_def, replaceNodes]
  exact map_congr_mem
    (fun a _ => (pkey_replaceM mtab (replaceSqrt tab a)).trans (pkey_replace tab a))

/-- **`posOk` transfers along key-equal lists.** -/
theorem posOk_key {l l' : List PNode2} (h : l.map pkey = l'.map pkey) :
    ∀ k, posOk k l → posOk k l' := by
  induction l generalizing l' with
  | nil =>
    intro k _
    have h' : l' = [] := by
      cases l' with
      | nil => rfl
      | cons p ps => simp at h
    subst h'
    trivial
  | cons pn rest ih =>
    intro k hp
    cases l' with
    | nil => simp at h
    | cons pn' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨hpa, hpb, hpos⟩ := hp
      have h2 : pn.src.a = pn'.src.a := pkey_a hk
      have h1 : pn.src.op = pn'.src.op := pkey_op hk
      have h3 : pn.src.b = pn'.src.b := pkey_b hk
      have h5 : pn.pa = pn'.pa := pkey_pa hk
      have h6 : pn.pb = pn'.pb := pkey_pb hk
      refine ⟨?_, ?_, ih hrest (k + 1) hpos⟩
      · rw [← h5, hpa]
        simp only [opIdx]
        rw [h1, h2]
      · rw [← h6, hpb, h3]

/-- **The shape precondition transfers along key-equal lists.** -/
theorem all_pre_key {l l' : List PNode2} (h : l.map pkey = l'.map pkey)
    (hl : ∀ x ∈ l, pre0 x.src = true) : ∀ x ∈ l', pre0 x.src = true := by
  induction l generalizing l' with
  | nil =>
    have h' : l' = [] := by
      cases l' with
      | nil => rfl
      | cons p ps => simp at h
    subst h'
    intro x hx
    simp at hx
  | cons pn rest ih =>
    cases l' with
    | nil => simp at h
    | cons pn' rest' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hk, hrest⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← pre0_key hk]
        exact hl pn (by simp)
      · exact ih hrest (fun y hy => hl y (by simp [hy])) x hx

/-! ## The semantic step, generic in the certificate and its context

This is the `tag 8` (`dMatan`) cell kit: tag `7` is the four proved literal
constants, tag `8` is the real checker `matan` step (`sStepM`), tags `0`-`6`
are `stdStep`.  No oracle hypothesis remains. -/

/-- The default seed jet at an arbitrary box. -/
noncomputable def seedG (cert : NLICert2) (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => (((0 : ℚ)) : ℝ), gridJetK (hRat 0 ctx.D ctx.c ctx.wQ ctx.hc), dRat dZero,
   stepRat dZero 0 (by norm_num [QR.toQ, dZero]) ctx.hc⟩

/-! ### The four proved literal constants at an arbitrary box -/

theorem dCst_X52 : dCst X52.v = X52 := by decide
theorem dCst_X176 : dCst X176.v = X176 := by decide
theorem dCst_X179 : dCst X179.v = X179 := by decide
theorem dCst_X258 : dCst X258.v = X258 := by decide

noncomputable def lit52G (cert : NLICert2) (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.sqrt 2,
   gridJetK (hCst (Real.sqrt 2) X52.v.toQI hmem52 ctx.D ctx.c ctx.wQ ctx.hc), X52,
   JetEq.of_eq (stepCst (Real.sqrt 2) X52.v hmem52 ctx.hc) dCst_X52⟩

noncomputable def lit176G (cert : NLICert2) (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => mm1,
   gridJetK (hCst mm1 X176.v.toQI hmem176 ctx.D ctx.c ctx.wQ ctx.hc), X176,
   JetEq.of_eq (stepCst mm1 X176.v hmem176 ctx.hc) dCst_X176⟩

noncomputable def lit179G (cert : NLICert2) (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.pi,
   gridJetK (hCst Real.pi X179.v.toQI hmem179 ctx.D ctx.c ctx.wQ ctx.hc), X179,
   JetEq.of_eq (stepCst Real.pi X179.v hmem179 ctx.hc) dCst_X179⟩

noncomputable def lit258G (cert : NLICert2) (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => mm2,
   gridJetK (hCst mm2 X258.v.toQI hmem258 ctx.D ctx.c ctx.wQ ctx.hc), X258,
   JetEq.of_eq (stepCst mm2 X258.v hmem258 ctx.hc) dCst_X258⟩

/-- Tag-`7` dispatch: the four proved literal constants. -/
noncomputable def hypStepG (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  match n.a with
  | 52 => some (lit52G cert ctx)
  | 176 => some (lit176G cert ctx)
  | 179 => some (lit179G cert ctx)
  | 258 => some (lit258G cert ctx)
  | _ => none

/-- The semantic step: tag `7` literals, tag `8` `dMatan`, tags `0`-`6` `stdStep`. -/
noncomputable def sStepG (cert : NLICert2) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if n.op = 7 then hypStepG cert ctx prev n
  else if n.op = 8 then sStepM cert ctx prev n
  else stdStep cert ctx prev n

/-- **Step agreement**, generic in `(cert, ctx)`: tags `7`, `8` and `0`-`6`. -/
theorem sStepG_sound (cert : NLICert2) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD),
      pre0 n = true → evalStep2 cert (prev.map (·.X)) n = some X →
      ∃ S, sStepG cert ctx prev n = some S ∧ S.X = X := by
  intro prev n X hpre h
  obtain ⟨op, a, b, p0, p1, p2, p3, lit⟩ := n
  obtain ⟨h1, hop⟩ := Bool.and_eq_true_iff.mp hpre
  obtain ⟨hok, hlit⟩ := Bool.and_eq_true_iff.mp h1
  have hop' : op ≤ 6 ∨ op = 7 ∨ op = 8 := of_decide_eq_true hop
  by_cases h7 : op = 7
  · have hX : X = lit := by
      have hh := h
      simp only [evalStep2, h7, Option.some.injEq] at hh
      exact hh.symm
    have hd := of_decide_eq_true (by simpa only [litOK, h7, if_true] using hlit)
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨lit52G cert ctx, ?_, ?_⟩
      · simp only [sStepG, h7, if_true, hypStepG]
      · exact hX.symm
    · refine ⟨lit176G cert ctx, ?_, ?_⟩
      · simp only [sStepG, h7, if_true, hypStepG]
      · exact hX.symm
    · refine ⟨lit179G cert ctx, ?_, ?_⟩
      · simp only [sStepG, h7, if_true, hypStepG]
      · exact hX.symm
    · refine ⟨lit258G cert ctx, ?_, ?_⟩
      · simp only [sStepG, h7, if_true, hypStepG]
      · exact hX.symm
  · by_cases h8 : op = 8
    · obtain ⟨S, hS, hSX⟩ :=
        stepMatan_sound cert ctx prev ⟨op, a, b, p0, p1, p2, p3, lit⟩ X h8 h
      refine ⟨S, ?_, hSX⟩
      simp only [sStepG]
      rw [if_neg h7, if_pos h8]
      exact hS
    · have hop6 : op ≤ 6 := by omega
      obtain ⟨S, hS, hSX⟩ :=
        stdStep_sound cert ctx prev ⟨op, a, b, p0, p1, p2, p3, lit⟩ X hok hop6 h
      refine ⟨S, ?_, hSX⟩
      simp only [sStepG]
      rw [if_neg h7, if_neg h8]
      exact hS

/-- **Function-level agreement**, generic in `(cert, ctx)`. -/
theorem hfPG (cert : NLICert2) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ))
      (pn : PNode2) (k : Nat),
      pre0 pn.src = true → prev.map (·.f) = prevF → prev.length = k →
      pn.pa = k - 1 - opIdx pn.src → pn.pb = k - 1 - pn.src.b →
      ∀ S, sStepG cert ctx prev pn.src = some S →
      ∃ sf, fStepP prevF pn = some sf ∧ S.f = sf := by
  intro prev prevF pn k hpre hmap hlen hpa hpb S hS
  obtain ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ := pn
  simp only [pre0] at hpre
  obtain ⟨h1, hop⟩ := Bool.and_eq_true_iff.mp hpre
  obtain ⟨hok, hlit⟩ := Bool.and_eq_true_iff.mp h1
  have hop' : op ≤ 6 ∨ op = 7 ∨ op = 8 := of_decide_eq_true hop
  have hlenF : prevF.length = k := by rw [← hmap, List.length_map]; exact hlen
  have hpaN : pa = k - 1 - (if op = 7 then a - 1 else a) := hpa
  have hpbN : pb = k - 1 - b := hpb
  rcases hop' with hop6 | hop7 | hop8
  · -- tags 0-6
    have hne : op ≠ 7 := by omega
    have hne8 : op ≠ 8 := by omega
    have hif : (if op = 7 then a - 1 else a) = a := by rw [if_neg hne]
    have hpa6 : pa = k - 1 - a := by rw [hpaN, hif]
    have hSs : stdStep cert ctx prev ⟨op, a, b, p0, p1, p2, p3, lit⟩ = some S := by
      have h := hS
      simp only [sStepG] at h
      rw [if_neg hne, if_neg hne8] at h
      exact h
    obtain ⟨sf, hsf, hSf⟩ :=
      stdStep_f cert ctx prev prevF ⟨op, a, b, p0, p1, p2, p3, lit⟩ hmap S hSs
    refine ⟨sf, ?_, hSf⟩
    have hP : fStepP prevF ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩
        = fStepPStd wt0Cert prevF ⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ := by
      simp only [fStepP, hne, if_false]
    have hpa2 : (⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).pa
        = prevF.length - 1 - opIdx (⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).src := by
      simp only [opIdx, hne, if_false, hlenF]
      exact hpa6
    have hpb2 : (⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).pb
        = prevF.length - 1 - (⟨⟨op, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).src.b := by
      simp only [hlenF]
      exact hpbN
    rw [hP, fStepPStd_eq_fStepStd wt0Cert prevF _ hpa2 hpb2 hop6]
    exact hsf
  · -- tag 7: the four literal shapes
    have hlit' : litOK (⟨7, a, b, p0, p1, p2, p3, lit⟩ : NNode2) = true := by
      have h := hlit
      simp only [litOK, hop7, if_true] at h
      exact h
    have hd := of_decide_eq_true hlit'
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hSeq : S = lit52G cert ctx := by
        have h := hS
        simp only [sStepG, hop7, if_true, hypStepG] at h
        exact (Option.some.inj h).symm
      rw [hSeq]
      exact ⟨fun _ => Real.sqrt 2, by simp only [fStepP, hop7, if_true], rfl⟩
    · have hSeq : S = lit176G cert ctx := by
        have h := hS
        simp only [sStepG, hop7, if_true, hypStepG] at h
        exact (Option.some.inj h).symm
      rw [hSeq]
      exact ⟨fun _ => mm1, by simp only [fStepP, hop7, if_true], rfl⟩
    · have hSeq : S = lit179G cert ctx := by
        have h := hS
        simp only [sStepG, hop7, if_true, hypStepG] at h
        exact (Option.some.inj h).symm
      rw [hSeq]
      exact ⟨fun _ => Real.pi, by simp only [fStepP, hop7, if_true], rfl⟩
    · have hSeq : S = lit258G cert ctx := by
        have h := hS
        simp only [sStepG, hop7, if_true, hypStepG] at h
        exact (Option.some.inj h).symm
      rw [hSeq]
      exact ⟨fun _ => mm2, by simp only [fStepP, hop7, if_true], rfl⟩
  · -- tag 8: `matan`, the generic `dMatan` case
    subst hop8
    have hSs : sStepM cert ctx prev ⟨8, a, b, p0, p1, p2, p3, lit⟩ = some S := by
      have h := hS
      simp only [sStepG, if_true] at h
      exact h
    have hpaF : (⟨⟨8, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).pa
        = prevF.length - 1 - opIdx (⟨⟨8, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ : PNode2).src := by
      simp only [opIdx, hlenF]
      have h : pa = k - 1 - a := by
        rw [hpaN]
        simp only [if_neg (by omega : ¬ ((8 : Nat) = 7))]
      omega
    obtain ⟨sf, hsf, hSf⟩ :=
      fStepPStd8_f cert ctx prev prevF
        ⟨⟨8, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ rfl hmap hpaF S hSs
    refine ⟨sf, ?_, hSf⟩
    have hP : fStepP prevF ⟨⟨8, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩
        = fStepPStd wt0Cert prevF ⟨⟨8, a, b, p0, p1, p2, p3, lit⟩, pa, pb⟩ := by
      simp only [fStepP]
      rw [if_neg (by omega : ¬ ((8 : Nat) = 7))]
    rw [hP]
    exact hsf

/-! ## The shared alignment at an arbitrary pass -/

/-- **The shared `f263` alignment** (tag-8 kit): a passing per-pass certificate
whose positional node list is key-equal to the pass-0 list pins the semantic
root's function to the emitter's `f263`, reusing `Wt0AlignP.hfoldP263`. -/
theorem sRoot_f263_share (cert : NLICert2) (ctx : NLCtx cert)
    (hcheck : checkNLI2 pre0 cert = true)
    (pn : List PNode2) (hsrc : pn.map PNode2.src = cert.nodes)
    (hkeys : pn.map pkey = pnodes.map pkey)
    (hpos : posOk 0 pn) (hpre : ∀ x ∈ pn, pre0 x.src = true) :
    (sRoot cert ctx (sStepG cert ctx)).f = f263 := by
  have hfold : FoldP fStepP pn [] = some (f263 :: fTail) := by
    rw [FoldP_key_congr fStepP (fun prev pn pn' h => fStepP_key h) pn pnodes hkeys []]
    exact hfoldP263
  exact sRoot_f_eqP pre0 cert ctx (sStepG cert ctx) fStepP
    (sStepG_sound cert ctx)
    (hfPG cert ctx)
    hcheck pn hsrc hpos hpre f263 fTail hfold

end Wt0Cell
end Kepler.Text.TaylorSecond
