/-
Zero-sorry, True Standard Three soundness for `Kepler.Graphs.TameTight.CheckerS7`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Graphs.TameTight.CheckerS7
import Kepler.Graphs.ProdCert.V2.Sound

namespace Kepler.Graphs.TameTight
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag
open Kepler.Graphs.ProdCert
open Kepler.Graphs.ProdCert.V2
open Classical

private theorem natBlt_false_iff (a b : Nat) : Nat.blt a b = false ↔ b ≤ a := by
  cases h : Nat.blt a b
  · simp; by_contra hc; have := Nat.blt_eq.mpr (show a < b by omega); rw [h] at this; cases this
  · simp; have := Nat.blt_eq.mp h; omega

private theorem natBle_false_iff (a b : Nat) : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp; by_contra hc; have := Nat.ble_eq.mpr (show a ≤ b by omega); rw [h] at this; cases this
  · simp; have := Nat.ble_eq.mp h; omega

private def finSqS7 (f : Face) : Nat :=
  if f.isFinal then squanderFace f.vertices.length else 0

private theorem sum_finSqS7_faces {g : Graph} (pl : inv g) :
    ∑ f ∈ g.faces.toFinset, finSqS7 f = faceSquanderLowerBound g := by
  rw [← KernCert.sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl))]
  unfold faceSquanderLowerBound finals
  induction g.faces with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, finSqS7]
    cases hf : f.isFinal with
    | false => have hfl : f.final = false := hf; simp [hf, hfl, ih]
    | true => have hfl : f.final = true := hf; simp [hf, hfl, ih]

private theorem sum_finSqS7_triOrNf (fs : List Face) :
    ∑ f ∈ (fs.filter isTriOrNf).toFinset, finSqS7 f = 0 := by
  apply Finset.sum_eq_zero
  intro f hf
  rw [List.mem_toFinset, List.mem_filter] at hf
  unfold finSqS7
  cases hff : f.isFinal with
  | false => simp
  | true =>
    have h3 : f.vertices.length = 3 := by
      have := hf.2; unfold isTriOrNf at this; rw [hff] at this; simpa using this
    simp [h3, squanderFace]

private theorem triPlusNf3_eq_tri_add_nNf3_s7 (g : Graph) (v : Vertex) :
    ((g.facesAt v).filter (fun f => f.vertices.length == 3)).length =
      tri g v + nNf3Spec (g.facesAt v) := by
  unfold tri nNf3Spec
  induction g.facesAt v with
  | nil => simp
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases hf : f.isFinal <;> (have hfl : f.final = _ := hf) <;> cases h3 : (f.vertices.length == 3) <;> simp [hf, hfl, h3] <;> omega

private theorem triPlusNf3_eq_tri_of_final_s7 {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    ((g.facesAt v).filter (fun f => f.vertices.length == 3)).length = tri g v := by
  unfold tri
  congr 1
  apply List.filter_congr
  intro f hf
  rw [plane_final_facesAt pl hfin hv hf, Bool.true_and]

private theorem maxDegIncSpec_eq_zero_of_final_s7 {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    maxDegIncSpec (g.facesAt v) = 0 := by
  have hall : ∀ f ∈ g.facesAt v, f.isFinal = true := fun f hf => plane_final_facesAt pl hfin hv hf
  unfold maxDegIncSpec
  generalize g.facesAt v = fs at hall
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hf := hall f List.mem_cons_self
    simp [hf, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem maxDegInc_zero_of_all_nf3_s7 (fs : List Face)
    (h : (fs.filter (fun f => !f.isFinal)).length = nNf3Spec fs) :
    maxDegIncSpec fs = 0 := by
  have hall : ∀ f ∈ fs, f.isFinal = false → f.vertices.length = 3 := by
    induction fs with
    | nil => simp
    | cons f rest ih =>
      simp only [List.filter_cons, nNf3Spec] at h
      cases hf : f.isFinal with
      | true =>
        simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
        intro x hx hxf
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hf] at hxf; cases hxf
        · exact ih h x hx hxf
      | false =>
        simp only [hf, Bool.not_false, Bool.true_and, ↓reduceIte, List.length_cons] at h
        have hle : nNf3Spec rest ≤ (rest.filter (fun f => !f.isFinal)).length := by
          unfold nNf3Spec; clear * -
          induction rest with
          | nil => simp
          | cons a as iha => simp only [List.filter_cons]; cases a.isFinal <;> cases (a.vertices.length == 3) <;> simp <;> omega
        cases h3 : (f.vertices.length == 3) with
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          change (rest.filter (fun f => !f.isFinal)).length + 1 = nNf3Spec rest at h
          omega
        | true =>
          simp only [h3, ↓reduceIte, List.length_cons] at h
          intro x hx hxf
          rcases List.mem_cons.mp hx with rfl | hx
          · exact beq_iff_eq.mp h3
          · exact ih (by dsimp only [nNf3Spec] at *; omega) x hx hxf
  clear * - hall
  unfold maxDegIncSpec
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases hfin : f.isFinal with
    | true => simp [ih (fun x hx hxf => hall x (List.mem_cons_of_mem _ hx) hxf)]
    | false =>
      have h3 := hall f List.mem_cons_self hfin
      simp [h3, ih (fun x hx hxf => hall x (List.mem_cons_of_mem _ hx) hxf)]

private theorem deg_eq_t_q_e_nf_s7 (g : Graph) (v : Vertex) (pl : inv g) (hv : v ∈ g.vertices) :
    degree g v = tri g v + quad g v + except g v + ((g.facesAt v).filter (fun f => !f.isFinal)).length := by
  have hge3 : ∀ f ∈ g.facesAt v, 3 ≤ f.vertices.length := fun f hf =>
    minGraphProps2 (inv_mgp pl) (minGraphProps5 (inv_mgp pl) hv hf)
  unfold degree tri quad except
  generalize g.facesAt v = fs at hge3
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hf3 := hge3 f List.mem_cons_self
    have hih := ih (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.filter_cons]
    cases hf : f.isFinal with
    | false =>
      have hfl : f.final = false := hf
      simp [hf, hfl]; omega
    | true =>
      have hfl : f.final = true := hf
      by_cases h3 : f.vertices.length = 3
      · simp [hf, hfl, h3]; omega
      · by_cases h4 : f.vertices.length = 4
        · simp [hf, hfl, h4]; omega
        · have h5 : 5 ≤ f.vertices.length := by omega
          simp [hf, hfl, beq_false_of_ne h3, beq_false_of_ne h4, h5]; omega

/-! ### 1. Basic Equivalence & Monotonicity Lemmas -/

theorem squanderVertexS7Fast_eq (t q r5 r6 : Nat) :
    squanderVertexS7Fast t q r5 r6 = squanderVertexS7 t q r5 r6 := by
  unfold squanderVertexS7Fast squanderVertexS7
  simp only [squanderVertexFast_eq, squanderTarget,
    Nat.beq_eq, Nat.blt_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, natBeq_false_iff]
  have hnot : (t ≠ 5 ∨ q ≠ 0 ∨ r5 + r6 ≠ 1) ↔ ¬(t = 5 ∧ q = 0 ∧ r5 + r6 = 1) := by
    constructor <;> intro h <;> omega
  simp only [or_assoc, hnot, and_assoc]

theorem faceStatsS7Aux_spec (fs : List Face) (deg0 : Nat) (fin0 : Bool)
    (t0 q0 r50 r60 e0 maxNf0 nf30 inc0 : Nat) :
    let s := faceStatsS7Aux fs deg0 fin0 t0 q0 r50 r60 e0 maxNf0 nf30 inc0
    s.deg = deg0 + fs.length ∧
    s.finV = (fin0 && fs.all Face.final) ∧
    s.t = t0 + (fs.filter (fun f => f.final && f.vertices.length == 3)).length ∧
    s.q = q0 + (fs.filter (fun f => f.final && f.vertices.length == 4)).length ∧
    s.r5 = r50 + (fs.filter (fun f => f.final && f.vertices.length == 5)).length ∧
    s.r6 = r60 + (fs.filter (fun f => f.final && f.vertices.length == 6)).length ∧
    s.e = e0 + (fs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length ∧
    s.maxNfLen = max maxNf0 (maxNfLenSpec fs) ∧
    s.nNf3 = nf30 + nNf3Spec fs ∧
    s.maxDegInc = inc0 + maxDegIncSpec fs := by
  induction fs generalizing deg0 fin0 t0 q0 r50 r60 e0 maxNf0 nf30 inc0 with
  | nil =>
    simp [faceStatsS7Aux, maxNfLenSpec, nNf3Spec, maxDegIncSpec]
  | cons f rest ih =>
    unfold faceStatsS7Aux
    dsimp only
    cases hf : f.isFinal with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfl : f.final = false := hf
      have hlen3 : (f.vertices.length == 3) = Nat.beq f.vertices.length 3 := by
        cases h : Nat.beq f.vertices.length 3 <;> simp [beq_iff_eq, Nat.beq_eq, natBeq_false_iff] at h ⊢ <;> omega
      cases h3b : Nat.beq f.vertices.length 3 with
      | true =>
        simp only [↓reduceIte]
        have hih := ih (deg0 + 1) false t0 q0 r50 r60 e0
          (natMax maxNf0 f.vertices.length) (nf30 + 1) (inc0 + (f.vertices.length - 3))
        simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, Bool.false_and,
          Bool.and_false, maxNfLenSpec, nNf3Spec, maxDegIncSpec, hf, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, Bool.true_and, natMax_eq_max, hlen3, h3b, List.map_cons, List.sum_cons] at hih ⊢
        refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
          by rw [hih.2.2.2.2.2.2.2.1, Nat.max_assoc], by omega, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := ih (deg0 + 1) false t0 q0 r50 r60 e0
          (natMax maxNf0 f.vertices.length) nf30 (inc0 + (f.vertices.length - 3))
        simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, Bool.false_and,
          Bool.and_false, maxNfLenSpec, nNf3Spec, maxDegIncSpec, hf, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, Bool.true_and, natMax_eq_max, hlen3, h3b, List.map_cons, List.sum_cons] at hih ⊢
        refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
          by rw [hih.2.2.2.2.2.2.2.1, Nat.max_assoc], by omega, by omega⟩
    | true =>
      simp only [↓reduceIte]
      have hfl : f.final = true := hf
      have hmn : maxNfLenSpec (f :: rest) = maxNfLenSpec rest := by simp [maxNfLenSpec, hf]
      have hnf : nNf3Spec (f :: rest) = nNf3Spec rest := by simp [nNf3Spec, hf]
      have hinc : maxDegIncSpec (f :: rest) = maxDegIncSpec rest := by simp [maxDegIncSpec, hf]
      rw [hmn, hnf, hinc]
      by_cases h3 : f.vertices.length = 3
      · rw [if_pos (Nat.beq_eq.mpr h3)]
        have hih := ih (deg0 + 1) fin0 (t0 + 1) q0 r50 r60 e0 maxNf0 nf30 inc0
        simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, h3, Bool.true_and,
          Bool.and_true, beq_self_eq_true, show (3 == 4) = false by decide,
          show (3 == 5) = false by decide, show (3 == 6) = false by decide,
          show decide (5 ≤ 3) = false by decide, ↓reduceIte, Bool.false_eq_true] at hih ⊢
        refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
          hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
      · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h3])]
        by_cases h4 : f.vertices.length = 4
        · rw [if_pos (Nat.beq_eq.mpr h4)]
          have hih := ih (deg0 + 1) fin0 t0 (q0 + 1) r50 r60 e0 maxNf0 nf30 inc0
          simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, h4, Bool.true_and,
            Bool.and_true, beq_self_eq_true, show (4 == 3) = false by decide,
            show (4 == 5) = false by decide, show (4 == 6) = false by decide,
            show decide (5 ≤ 4) = false by decide, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
            hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
        · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h4])]
          by_cases h5 : f.vertices.length = 5
          · rw [if_pos (Nat.beq_eq.mpr h5)]
            have hih := ih (deg0 + 1) fin0 t0 q0 (r50 + 1) r60 (e0 + 1) maxNf0 nf30 inc0
            simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, h5, Bool.true_and,
              Bool.and_true, beq_self_eq_true, show (5 == 3) = false by decide,
              show (5 == 4) = false by decide, show (5 == 6) = false by decide,
              show decide (5 ≤ 5) = true by decide, ↓reduceIte, Bool.false_eq_true] at hih ⊢
            refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
              hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
          · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h5])]
            by_cases h6 : f.vertices.length = 6
            · rw [if_pos (Nat.beq_eq.mpr h6)]
              have hih := ih (deg0 + 1) fin0 t0 q0 r50 (r60 + 1) (e0 + 1) maxNf0 nf30 inc0
              simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, h6, Bool.true_and,
                Bool.and_true, beq_self_eq_true, show (6 == 3) = false by decide,
                show (6 == 4) = false by decide, show (6 == 5) = false by decide,
                show decide (5 ≤ 6) = true by decide, ↓reduceIte, Bool.false_eq_true] at hih ⊢
              refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
                hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
            · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h6])]
              by_cases h7 : 7 ≤ f.vertices.length
              · rw [if_pos (Nat.ble_eq.mpr h7)]
                have hih := ih (deg0 + 1) fin0 t0 q0 r50 r60 (e0 + 1) maxNf0 nf30 inc0
                have hb3 : (f.vertices.length == 3) = false := beq_false_of_ne h3
                have hb4 : (f.vertices.length == 4) = false := beq_false_of_ne h4
                have hb5 : (f.vertices.length == 5) = false := beq_false_of_ne h5
                have hb6 : (f.vertices.length == 6) = false := beq_false_of_ne h6
                have hd5 : decide (5 ≤ f.vertices.length) = true := decide_eq_true (by omega)
                simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, Bool.true_and,
                  Bool.and_true, hb3, hb4, hb5, hb6, hd5, ↓reduceIte, Bool.false_eq_true] at hih ⊢
                refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
                  hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
              · rw [if_neg (by simp [Nat.ble_eq]; omega)]
                have hih := ih (deg0 + 1) fin0 t0 q0 r50 r60 e0 maxNf0 nf30 inc0
                have hb3 : (f.vertices.length == 3) = false := beq_false_of_ne h3
                have hb4 : (f.vertices.length == 4) = false := beq_false_of_ne h4
                have hb5 : (f.vertices.length == 5) = false := beq_false_of_ne h5
                have hb6 : (f.vertices.length == 6) = false := beq_false_of_ne h6
                have hd5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
                simp only [List.length_cons, List.all_cons, List.filter_cons, hfl, Bool.true_and,
                  Bool.and_true, hb3, hb4, hb5, hb6, hd5, ↓reduceIte, Bool.false_eq_true] at hih ⊢
                refine ⟨by omega, hih.2.1, by omega, by omega, by omega, by omega, by omega,
                  hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩

theorem faceStatsS7_graph (g : Graph) (v : Vertex) :
    let s := faceStatsS7 (faceListGet g.faceListAt v)
    s.deg = degree g v ∧
    s.finV = finalVertex g v ∧
    s.t = tri g v ∧
    s.q = quad g v ∧
    s.r5 = pent g v ∧
    s.r6 = hex g v ∧
    s.e = except g v ∧
    s.maxNfLen = maxNfLenSpec (g.facesAt v) ∧
    s.nNf3 = nNf3Spec (g.facesAt v) ∧
    s.maxDegInc = maxDegIncSpec (g.facesAt v) := by
  have h := faceStatsS7Aux_spec (g.facesAt v) 0 true 0 0 0 0 0 0 0 0
  simp only [faceStatsS7, faceListGet_eq_getD, Nat.zero_add, Bool.true_and, Nat.zero_max] at h ⊢
  exact h

theorem pent_add_hex_le_except (g : Graph) (v : Vertex) :
    pent g v + hex g v ≤ except g v := by
  unfold pent hex except
  induction g.facesAt v with
  | nil => simp
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases f.final with
    | false => simp; omega
    | true =>
      by_cases h5 : f.vertices.length = 5
      · simp [h5]; omega
      · by_cases h6 : f.vertices.length = 6
        · simp [h6]; omega
        · have hb5 : (f.vertices.length == 5) = false := beq_false_of_ne h5
          have hb6 : (f.vertices.length == 6) = false := beq_false_of_ne h6
          simp only [Bool.true_and, hb5, hb6, Bool.false_eq_true, ↓reduceIte]
          cases decide (5 ≤ f.vertices.length) <;> simp <;> omega

theorem rtrancl_pent_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    pent g v ≤ pent g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_filter_final (fun f => f.vertices.length == 5) hstep pl hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem rtrancl_hex_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    hex g v ≤ hex g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_filter_final (fun f => f.vertices.length == 6) hstep pl hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem except_eq_pent_add_hex_of_tame9a {g : Graph} {v : Vertex}
    (pl : inv g) (h9 : tame9a g = true) (hv : v ∈ g.vertices) :
    except g v = pent g v + hex g v := by
  have hlen : ∀ f ∈ g.facesAt v, 3 ≤ f.vertices.length ∧ f.vertices.length ≤ 6 := by
    intro f hf
    have hfg := minGraphProps5 (inv_mgp pl) hv hf
    unfold tame9a at h9
    exact of_decide_eq_true ((List.all_eq_true.mp h9) f hfg)
  unfold except pent hex
  generalize g.facesAt v = fs at hlen ⊢
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hf := hlen f List.mem_cons_self
    have hrest := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases f.final with
    | false => simp [hrest]
    | true =>
      have hcases : f.vertices.length = 3 ∨ f.vertices.length = 4 ∨
          f.vertices.length = 5 ∨ f.vertices.length = 6 := by omega
      rcases hcases with h | h | h | h <;> simp [h] <;> omega

theorem hex_eq_zero_of_maxFinalLen_le2 {p : Nat} {g : Graph} {v : Vertex}
    (pl : inv g) (hm : maxFinalLen p g) (hp : p ≤ 2) (hv : v ∈ g.vertices) :
    hex g v = 0 := by
  unfold hex
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro f hf
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hfin h6
  have hfg := minGraphProps5 (inv_mgp pl) hv hf
  have hle := hm f (List.mem_filter.mpr ⟨hfg, hfin⟩)
  unfold maxGon at hle
  omega

theorem pent_eq_zero_of_maxFinalLen_le1 {p : Nat} {g : Graph} {v : Vertex}
    (pl : inv g) (hm : maxFinalLen p g) (hp : p ≤ 1) (hv : v ∈ g.vertices) :
    pent g v = 0 := by
  unfold pent
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro f hf
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hfin h5
  have hfg := minGraphProps5 (inv_mgp pl) hv hf
  have hle := hm f (List.mem_filter.mpr ⟨hfg, hfin⟩)
  unfold maxGon at hle
  omega

theorem rtrancl_final_facesAt_subset {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    ∀ f ∈ g.facesAt v, f.final = true → f ∈ g'.facesAt v := by
  induction hr with
  | refl => intro f hf _; exact hf
  | @succs a b c hab hbc ih =>
    intro f hf hfin
    have plb : inv b := inv_inv_next_plane0 a b hab pl
    have hvb : v ∈ b.vertices := next_plane0_vertices_subset hab (inv_mgp pl) v hv
    have hfb : f ∈ b.facesAt v := by
      have hfg := minGraphProps5 (inv_mgp pl) hv hf
      have hvf := minGraphProps6 (inv_mgp pl) hv hf
      have hfb_faces : f ∈ b.faces :=
        next_plane0_final_mono hab hfg hfin
      exact minGraphProps7 (inv_mgp plb) hfb_faces hvf
    exact ih plb hvb f hfb hfin

theorem rtrancl_final_facesAt_filter_eq {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices)
    (P : Face → Bool)
    (hlen : ((g'.facesAt v).filter (fun f => f.final && P f)).length =
            ((g.facesAt v).filter (fun f => f.final && P f)).length) :
    ((g'.facesAt v).filter (fun f => f.final && P f)).toFinset =
    ((g.facesAt v).filter (fun f => f.final && P f)).toFinset := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hsub : ((g.facesAt v).filter (fun f => f.final && P f)).toFinset ⊆
      ((g'.facesAt v).filter (fun f => f.final && P f)).toFinset := by
    intro f hf
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hf ⊢
    exact ⟨rtrancl_final_facesAt_subset pl hr hv f hf.1 hf.2.1, hf.2⟩
  have hcard : ((g.facesAt v).filter (fun f => f.final && P f)).toFinset.card =
      ((g'.facesAt v).filter (fun f => f.final && P f)).toFinset.card := by
    rw [List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl) hv).filter _),
        List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl') hv').filter _), hlen]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem tame_final_no_new_exc_gen {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g') (hv : v ∈ g.vertices)
    (hno : (Nat.ble p 1 || Nat.ble 10591 (faceSquanderLowerBound g)) = true) :
    except g' v = except g v := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hm' : maxFinalLen p g' := rtrancl_maxFinalLen pl hr hm
  have he_le : except g v ≤ except g' v := rtrancl_except_mono pl hr hv
  by_contra hne
  have hlt : except g v < except g' v := by omega
  set S := ((g.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).toFinset
  set S' := ((g'.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).toFinset
  have hsub : S ⊆ S' := by
    intro f hf
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hf ⊢
    exact ⟨rtrancl_final_facesAt_subset pl hr hv f hf.1 hf.2.1, hf.2⟩
  have hcard_lt : S.card < S'.card := by
    rw [List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl) hv).filter _),
        List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl') hv').filter _)]
    exact hlt
  obtain ⟨f, hfS', hfnotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hfS'
  obtain ⟨hfAt', hffin, hf5⟩ := hfS'
  have hfg' : f ∈ g'.faces := minGraphProps5 (inv_mgp pl') hv' hfAt'
  have hvf : v ∈ f.vertices := minGraphProps6 (inv_mgp pl') hv' hfAt'
  have hffin' : f ∈ finals g' := List.mem_filter.mpr ⟨hfg', hffin⟩
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hno
  rcases hno with hp1 | hfsq
  · have hle := hm' f hffin'
    unfold maxGon at hle
    omega
  · have hnotg : f ∉ finals g := by
      intro hfg
      have hfg0 : f ∈ g.faces := (List.mem_filter.mp hfg).1
      have hfat : f ∈ g.facesAt v := minGraphProps7 (inv_mgp pl) hfg0 hvf
      exact hfnotS (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfat, by simp [hffin, hf5]⟩))
    have hsub_fin : (finals g).toFinset ⊆ (finals g').toFinset := fun x hx =>
      List.mem_toFinset.mpr (rtrancl_finals_subset hr x (List.mem_toFinset.mp hx))
    have hfg'_mem : f ∈ (finals g').toFinset := List.mem_toFinset.mpr hffin'
    have hfg_not : f ∉ (finals g).toFinset := fun h => hnotg (List.mem_toFinset.mp h)
    have hsub2 : insert f (finals g).toFinset ⊆ (finals g').toFinset :=
      Finset.insert_subset_iff.mpr ⟨hfg'_mem, hsub_fin⟩
    have hd_g : (finals g).Nodup := (minGraphProps11' (inv_mgp pl)).filter _
    have hd_g' : (finals g').Nodup := (minGraphProps11' (inv_mgp pl')).filter _
    have hsum_le : squanderFace f.vertices.length + faceSquanderLowerBound g ≤ faceSquanderLowerBound g' := by
      unfold faceSquanderLowerBound
      rw [KernCert.sum_map_eq_finset_sum hd_g, KernCert.sum_map_eq_finset_sum hd_g']
      rw [← Finset.sum_insert (f := fun x : Face => squanderFace x.vertices.length) hfg_not]
      exact Finset.sum_le_sum_of_subset hsub2
    have hsq5 : 4819 ≤ squanderFace f.vertices.length := by
      unfold squanderFace squanderTarget
      split <;> try omega
      split <;> try omega
      split <;> try omega
      split <;> omega
    obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht.2.2.2.2.2
    have hlb := faceSquander_le_total_weight hfin adm1
    unfold squanderTarget at hwsum
    omega

/-! ### 2. `minBS7` Soundness (Structural Induction) -/

private theorem minBS7R6_le (t2 q2 r5_2 loD hiD fuel r6_0 best : Nat) :
    minBS7R6 t2 q2 r5_2 loD hiD fuel r6_0 best ≤ best ∧
    ∀ r6', r6_0 ≤ r6' → r6' < r6_0 + fuel →
      loD ≤ t2 + q2 + r5_2 + r6' → t2 + q2 + r5_2 + r6' ≤ hiD →
      minBS7R6 t2 q2 r5_2 loD hiD fuel r6_0 best ≤ squanderVertexS7 t2 q2 r5_2 r6' := by
  induction fuel generalizing r6_0 best with
  | zero => exact ⟨le_refl _, fun _ h1 h2 _ _ => by omega⟩
  | succ fuel ih =>
    unfold minBS7R6; dsimp only
    set cond := Nat.ble loD (t2 + q2 + r5_2 + r6_0) && Nat.ble (t2 + q2 + r5_2 + r6_0) hiD
    set best' := if cond then natMin best (squanderVertexS7Fast t2 q2 r5_2 r6_0) else best
    obtain ⟨h1, h2⟩ := ih (r6_0 + 1) best'
    have hbest'_le : best' ≤ best := by
      dsimp only [best']; split
      · rw [KernCertFast.natMin_eq_min]; exact Nat.min_le_left _ _
      · exact le_refl _
    refine ⟨le_trans h1 hbest'_le, fun r6' hlo hhi hdlo hdhi => ?_⟩
    by_cases heq : r6' = r6_0
    · subst heq
      have hc : cond = true := by
        simp only [cond, Bool.and_eq_true, Nat.ble_eq]; exact ⟨hdlo, hdhi⟩
      have hb : best' ≤ squanderVertexS7 t2 q2 r5_2 r6' := by
        dsimp only [best']; rw [if_pos hc, KernCertFast.natMin_eq_min, squanderVertexS7Fast_eq]
        exact Nat.min_le_right _ _
      exact le_trans h1 hb
    · exact h2 r6' (by omega) (by omega) hdlo hdhi

private theorem minBS7R5_le (t2 q2 r6 loD hiD : Nat) (allow6 : Bool) (fuel r5_0 best : Nat) :
    minBS7R5 t2 q2 r6 loD hiD allow6 fuel r5_0 best ≤ best ∧
    ∀ r5' r6', r5_0 ≤ r5' → r5' < r5_0 + fuel → r6 ≤ r6' →
      (allow6 = false → r6' = r6) →
      loD ≤ t2 + q2 + r5' + r6' → t2 + q2 + r5' + r6' ≤ hiD →
      minBS7R5 t2 q2 r6 loD hiD allow6 fuel r5_0 best ≤ squanderVertexS7 t2 q2 r5' r6' := by
  induction fuel generalizing r5_0 best with
  | zero => exact ⟨le_refl _, fun _ _ h1 h2 _ _ _ _ => by omega⟩
  | succ fuel ih =>
    unfold minBS7R5; dsimp only
    set best' :=
      if Nat.ble (t2 + q2 + r5_0 + r6) hiD then
        let r6Span := if allow6 then hiD - (t2 + q2 + r5_0) - r6 + 1 else 1
        minBS7R6 t2 q2 r5_0 loD hiD r6Span r6 best
      else best
    obtain ⟨h1, h2⟩ := ih (r5_0 + 1) best'
    have hbest'_le : best' ≤ best := by
      dsimp only [best']; split
      · exact (minBS7R6_le _ _ _ _ _ _ _ _).1
      · exact le_refl _
    refine ⟨le_trans h1 hbest'_le, fun r5' r6' hlo hhi hr6 ha6 hdlo hdhi => ?_⟩
    by_cases heq : r5' = r5_0
    · subst heq
      have hble : Nat.ble (t2 + q2 + r5' + r6) hiD = true := Nat.ble_eq.mpr (by omega)
      have hlt_span : r6' < r6 + (if allow6 then hiD - (t2 + q2 + r5') - r6 + 1 else 1) := by
        cases allow6 with
        | false => have := ha6 rfl; simp; omega
        | true => simp; omega
      have hb : best' ≤ squanderVertexS7 t2 q2 r5' r6' := by
        dsimp only [best']; rw [if_pos hble]
        exact (minBS7R6_le _ _ _ _ _ _ _ _).2 r6' hr6 hlt_span hdlo hdhi
      exact le_trans h1 hb
    · exact h2 r5' r6' (by omega) (by omega) hr6 ha6 hdlo hdhi

private theorem minBS7Q_le (t2 r5 r6 loD hiD : Nat) (allow5 allow6 : Bool) (fuel q0 best : Nat) :
    minBS7Q t2 r5 r6 loD hiD allow5 allow6 fuel q0 best ≤ best ∧
    ∀ q' r5' r6', q0 ≤ q' → q' < q0 + fuel → r5 ≤ r5' → r6 ≤ r6' →
      (allow5 = false → r5' = r5) → (allow6 = false → r6' = r6) →
      loD ≤ t2 + q' + r5' + r6' → t2 + q' + r5' + r6' ≤ hiD →
      minBS7Q t2 r5 r6 loD hiD allow5 allow6 fuel q0 best ≤ squanderVertexS7 t2 q' r5' r6' := by
  induction fuel generalizing q0 best with
  | zero => exact ⟨le_refl _, fun _ _ _ h1 h2 _ _ _ _ _ _ => by omega⟩
  | succ fuel ih =>
    unfold minBS7Q; dsimp only
    set best' :=
      if Nat.ble (t2 + q0 + r5 + r6) hiD then
        let r5Span := if allow5 then hiD - (t2 + q0) - r5 + 1 else 1
        minBS7R5 t2 q0 r6 loD hiD allow6 r5Span r5 best
      else best
    obtain ⟨h1, h2⟩ := ih (q0 + 1) best'
    have hbest'_le : best' ≤ best := by
      dsimp only [best']; split
      · exact (minBS7R5_le _ _ _ _ _ _ _ _ _).1
      · exact le_refl _
    refine ⟨le_trans h1 hbest'_le, fun q' r5' r6' hlo hhi hr5 hr6 ha5 ha6 hdlo hdhi => ?_⟩
    by_cases heq : q' = q0
    · subst heq
      have hble : Nat.ble (t2 + q' + r5 + r6) hiD = true := Nat.ble_eq.mpr (by omega)
      have hlt_span : r5' < r5 + (if allow5 then hiD - (t2 + q') - r5 + 1 else 1) := by
        cases allow5 with
        | false => have := ha5 rfl; simp; omega
        | true => simp; omega
      have hb : best' ≤ squanderVertexS7 t2 q' r5' r6' := by
        dsimp only [best']; rw [if_pos hble]
        exact (minBS7R5_le _ _ _ _ _ _ _ _ _).2 r5' r6' hr5 hlt_span hr6 ha6 hdlo hdhi
      exact le_trans h1 hb
    · exact h2 q' r5' r6' (by omega) (by omega) hr5 hr6 ha5 ha6 hdlo hdhi

private theorem minBS7T_le (q r5 r6 loD hiD : Nat) (allow5 allow6 : Bool) (fuel t0 best : Nat) :
    minBS7T q r5 r6 loD hiD allow5 allow6 fuel t0 best ≤ best ∧
    ∀ t' q' r5' r6', t0 ≤ t' → t' < t0 + fuel → q ≤ q' → r5 ≤ r5' → r6 ≤ r6' →
      (allow5 = false → r5' = r5) → (allow6 = false → r6' = r6) →
      loD ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ hiD →
      minBS7T q r5 r6 loD hiD allow5 allow6 fuel t0 best ≤ squanderVertexS7 t' q' r5' r6' := by
  induction fuel generalizing t0 best with
  | zero => exact ⟨le_refl _, fun _ _ _ _ h1 h2 _ _ _ _ _ _ _ => by omega⟩
  | succ fuel ih =>
    unfold minBS7T; dsimp only
    set best' :=
      if Nat.ble (t0 + q + r5 + r6) hiD then
        let qSpan := hiD - t0 - q + 1
        minBS7Q t0 r5 r6 loD hiD allow5 allow6 qSpan q best
      else best
    obtain ⟨h1, h2⟩ := ih (t0 + 1) best'
    have hbest'_le : best' ≤ best := by
      dsimp only [best']; split
      · exact (minBS7Q_le _ _ _ _ _ _ _ _ _ _).1
      · exact le_refl _
    refine ⟨le_trans h1 hbest'_le, fun t' q' r5' r6' hlo hhi hq hr5 hr6 ha5 ha6 hdlo hdhi => ?_⟩
    by_cases heq : t' = t0
    · subst heq
      have hble : Nat.ble (t' + q + r5 + r6) hiD = true := Nat.ble_eq.mpr (by omega)
      have hb : best' ≤ squanderVertexS7 t' q' r5' r6' := by
        dsimp only [best']; rw [if_pos hble]
        exact (minBS7Q_le _ _ _ _ _ _ _ _ _ _).2 q' r5' r6' hq (by omega) hr5 hr6 ha5 ha6 hdlo hdhi
      exact le_trans h1 hb
    · exact h2 t' q' r5' r6' (by omega) (by omega) hq hr5 hr6 ha5 ha6 hdlo hdhi

theorem minBS7_le {p t q r5 r6 deg hiDeg t' q' r5' r6' : Nat} {vNoNewExc : Bool}
    (ht : t ≤ t') (hq : q ≤ q') (hr5 : r5 ≤ r5') (hr6 : r6 ≤ r6')
    (ha5 : (vNoNewExc = true ∨ p < 2) → r5' = r5)
    (ha6 : (vNoNewExc = true ∨ p < 3) → r6' = r6)
    (hdlo : max 3 deg ≤ t' + q' + r5' + r6') (hdhi : t' + q' + r5' + r6' ≤ hiDeg) :
    minBS7 p t q r5 r6 deg hiDeg vNoNewExc ≤ squanderVertexS7 t' q' r5' r6' := by
  unfold minBS7
  dsimp only
  rw [natMax_eq_max]
  have hbad : (Nat.blt hiDeg (max 3 deg) || Nat.blt hiDeg (t + q + r5 + r6)) = false := by
    rw [Bool.or_eq_false_iff, natBlt_false_iff, natBlt_false_iff]
    omega
  rw [hbad]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine (minBS7T_le q r5 r6 (max 3 deg) hiDeg (!vNoNewExc && Nat.ble 2 p)
    (!vNoNewExc && Nat.ble 3 p) (hiDeg - t + 1) t 15410).2 t' q' r5' r6'
    ht (by omega) hq hr5 hr6 ?_ ?_ hdlo hdhi
  · intro hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · exact ha5 (Or.inl (by cases vNoNewExc <;> simp_all))
    · exact ha5 (Or.inr (by rw [natBle_false_iff] at h2; omega))
  · intro hf
    rw [Bool.and_eq_false_iff] at hf
    rcases hf with h1 | h2
    · exact ha6 (Or.inl (by cases vNoNewExc <;> simp_all))
    · exact ha6 (Or.inr (by rw [natBle_false_iff] at h2; omega))

/-! ### 3. `b2RowInfoS7_sound`, Mode-3 Pullback, & Face-Squander Accounting -/

def isTQOrNf (f : Face) : Bool := !f.isFinal || decide (f.vertices.length ≤ 4)

theorem countsFaceS7_spec (mode : Nat) (f : Face) :
    (mode = 1 → countsFaceS7 mode f = true) ∧
    (mode = 2 → countsFaceS7 mode f = isTriOrNf f) ∧
    (mode = 3 → countsFaceS7 mode f = isTQOrNf f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; unfold countsFaceS7; cases f.isFinal <;> rfl
  · rintro rfl; unfold countsFaceS7 isTriOrNf
    cases f.isFinal with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases h : Nat.beq f.vertices.length 3
      · have hne : f.vertices.length ≠ 3 := (natBeq_false_iff _ _).mp h
        exact (beq_false_of_ne hne).symm
      · have heq : f.vertices.length = 3 := Nat.beq_eq.mp h
        simp [heq]
  · rintro rfl; unfold countsFaceS7 isTQOrNf
    cases f.isFinal with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases h : Nat.ble f.vertices.length 4
      · have hgt : 4 < f.vertices.length := (natBle_false_iff _ _).mp h
        exact (decide_eq_false (by omega)).symm
      · have hle : f.vertices.length ≤ 4 := Nat.ble_eq.mp h
        exact (decide_eq_true hle).symm

private theorem filter_isTQOrNf_eq_triOrQuad_of_final {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    (g.facesAt v).filter isTQOrNf = (g.facesAt v).filter triOrQuad := by
  apply List.filter_congr
  intro f hf
  have hff : f.isFinal = true := plane_final_facesAt pl hfin hv hf
  simp [isTQOrNf, triOrQuad, hff]

private theorem b2RowInfoS7_mode_props {p maxDeg nVert mode rhs : Nat} {noNewExc : Bool}
    {s : VStatsS7} (hre : s.r5 + s.r6 ≤ s.e)
    (h : b2RowInfoS7 p maxDeg noNewExc nVert s = (mode, rhs)) :
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3) ∧
    (mode = 1 → s.r5 + s.r6 = s.e) := by
  unfold b2RowInfoS7 at h
  dsimp only at h
  set isN15Nf := Nat.beq nVert 15 && !s.finV
  set finV_eff := if isN15Nf then Nat.beq ((s.deg - s.t - s.q - s.e) - s.nNf3) 0 else s.finV
  set t_eff := if isN15Nf then s.t + s.nNf3 else s.t
  have hpair :
      (if Nat.beq nVert 15 && !s.finV then
        let nfRem := (s.deg - s.t - s.q - s.e) - s.nNf3
        (Nat.beq nfRem 0, s.t + s.nNf3)
      else (s.finV, s.t)) = (finV_eff, t_eff) := by
    by_cases hx : isN15Nf = true <;> simp [finV_eff, t_eff, isN15Nf, hx]
  rw [hpair] at h; dsimp only at h
  cases hfe : finV_eff with
  | true =>
    rw [hfe] at h; simp only [↓reduceIte] at h
    split at h
    · rename_i he0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have := Nat.beq_eq.mp he0; exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
    · split at h
      · rename_i h6
        split at h
        · rename_i hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          simp only [Bool.and_eq_true, Nat.beq_eq] at h6 hr5
          exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun hc => by cases hc⟩
      · split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun hc => by cases hc⟩
        · split at h
          · rename_i h31
            split at h
            · rename_i hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              simp only [Bool.and_eq_true, Nat.beq_eq] at h31 hr5
              exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun hc => by cases hc⟩
          · split at h
            · rename_i h22
              split at h
              · rename_i hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                simp only [Bool.and_eq_true, Nat.beq_eq] at h22 hr5
                exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun hc => by cases hc⟩
            · split at h
              · rename_i h21
                split at h
                · rename_i hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                  simp only [Bool.and_eq_true, Nat.beq_eq] at h21 hr5
                  exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun hc => by cases hc⟩
              · split at h
                · rename_i h40
                  split at h
                  · rename_i hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    simp only [Bool.and_eq_true, Nat.beq_eq] at h40 hr5
                    exact ⟨Or.inr (Or.inl rfl), fun _ => by omega⟩
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun hc => by cases hc⟩
                · split at h
                  · rename_i hre_b
                    split at h
                    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                      exact ⟨Or.inr (Or.inl rfl), fun _ => Nat.beq_eq.mp hre_b⟩
                    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inl rfl, fun hc => by cases hc⟩
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inl rfl, fun hc => by cases hc⟩
  | false =>
    rw [hfe] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h601 : (Nat.beq s.deg 6 && Nat.beq s.q 0 && Nat.beq s.e 1) = true
    · rw [if_pos h601] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun hc => by cases hc⟩
    · rw [if_neg h601] at h
      by_cases hre_b : Nat.beq (s.r5 + s.r6) s.e = true
      · rw [if_pos hre_b] at h
        set vNoNewExc := noNewExc || Nat.blt (s.maxNfLen + (15 - nVert)) 5
        set hiDeg :=
          if Nat.beq nVert 15 && Nat.blt (s.deg + s.maxDegInc) maxDeg then
            s.deg + s.maxDegInc
          else maxDeg
        set rhs' := minBS7 p t_eff s.q s.r5 s.r6 s.deg hiDeg vNoNewExc
        set base := 2058 * s.q + 4819 * s.r5 + 7120 * s.r6
        by_cases hlt : Nat.blt base rhs' = true
        · rw [if_pos hlt] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨Or.inr (Or.inl rfl), fun _ => Nat.beq_eq.mp hre_b⟩
        · rw [if_neg hlt] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inl rfl, fun hc => by cases hc⟩
      · rw [if_neg hre_b] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Or.inl rfl, fun hc => by cases hc⟩

private theorem sum_finSq_list_s7 {fs : List Face}
    (h56 : ∀ f ∈ fs, f.final = true → 3 ≤ f.vertices.length → 5 ≤ f.vertices.length →
      f.vertices.length = 5 ∨ f.vertices.length = 6)
    (hge3 : ∀ f ∈ fs, f.final = true → 3 ≤ f.vertices.length) :
    (fs.map finSqS7).sum =
      2058 * (fs.filter (fun f => f.final && f.vertices.length == 4)).length +
      4819 * (fs.filter (fun f => f.final && f.vertices.length == 5)).length +
      7120 * (fs.filter (fun f => f.final && f.vertices.length == 6)).length := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hih := ih (fun x hx => h56 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hf : f.isFinal with
    | false =>
      have hfl : f.final = false := hf
      simp only [finSqS7, hf, hfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hih
    | true =>
      have hfl : f.final = true := hf
      have h3 := hge3 f List.mem_cons_self hfl
      by_cases hl3 : f.vertices.length = 3
      · simp only [finSqS7, hf, hfl, hl3, squanderFace, Bool.true_and, ↓reduceIte, show (3 == 4) = false by decide, show (3 == 5) = false by decide, show (3 == 6) = false by decide, Bool.false_eq_true, Nat.zero_add]; exact hih
      · by_cases hl4 : f.vertices.length = 4
        · simp only [finSqS7, hf, hfl, hl4, show squanderFace 4 = 2058 by decide, Bool.true_and, ↓reduceIte, beq_self_eq_true, show (4 == 5) = false by decide, show (4 == 6) = false by decide, Bool.false_eq_true, List.length_cons]; omega
        · have hl56 := h56 f List.mem_cons_self hfl h3 (by omega)
          rcases hl56 with hl5 | hl6
          · simp only [finSqS7, hf, hfl, hl5, show squanderFace 5 = 4819 by decide, Bool.true_and, ↓reduceIte, beq_self_eq_true, show (5 == 4) = false by decide, show (5 == 6) = false by decide, Bool.false_eq_true, List.length_cons]; omega
          · simp only [finSqS7, hf, hfl, hl6, show squanderFace 6 = 7120 by decide, Bool.true_and, ↓reduceIte, beq_self_eq_true, show (6 == 4) = false by decide, show (6 == 5) = false by decide, Bool.false_eq_true, List.length_cons]; omega

private theorem sum_finSq_facesAt_s7 {g : Graph} {v : Vertex}
    (pl : inv g) (hv : v ∈ g.vertices)
    (hre : pent g v + hex g v = except g v) :
    ∑ f ∈ (g.facesAt v).toFinset, finSqS7 f =
      2058 * quad g v + 4819 * pent g v + 7120 * hex g v := by
  rw [← KernCert.sum_map_eq_finset_sum (mgp_dist_facesAt (inv_mgp pl) hv)]
  have hge3 : ∀ f ∈ g.facesAt v, f.final = true → 3 ≤ f.vertices.length := fun f hf _ =>
    minGraphProps2 (inv_mgp pl) (minGraphProps5 (inv_mgp pl) hv hf)
  have h56 : ∀ f ∈ g.facesAt v, f.final = true → 3 ≤ f.vertices.length → 5 ≤ f.vertices.length →
      f.vertices.length = 5 ∨ f.vertices.length = 6 := by
    intro f hf hfin _ h5
    by_contra hnot
    have hne5 : f.vertices.length ≠ 5 := fun h => hnot (Or.inl h)
    have hne6 : f.vertices.length ≠ 6 := fun h => hnot (Or.inr h)
    have hlt : pent g v + hex g v < except g v := by
      unfold pent hex except
      clear hre hge3
      generalize g.facesAt v = fs at hf ⊢
      induction fs with
      | nil => cases hf
      | cons x xs ihx =>
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hf with rfl | hmem
        · have hb5 : (f.vertices.length == 5) = false := beq_false_of_ne hne5
          have hb6 : (f.vertices.length == 6) = false := beq_false_of_ne hne6
          have hd5 : decide (5 ≤ f.vertices.length) = true := decide_eq_true h5
          simp only [hfin, Bool.true_and, hb5, hb6, hd5, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hrest : (xs.filter (fun f => f.final && f.vertices.length == 5)).length +
              (xs.filter (fun f => f.final && f.vertices.length == 6)).length ≤
              (xs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length := by
            clear * -
            induction xs with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.filter_cons]
              cases y.final with
              | false => simp; omega
              | true =>
                by_cases h5' : y.vertices.length = 5
                · simp [h5']; omega
                · by_cases h6' : y.vertices.length = 6
                  · simp [h6']; omega
                  · simp only [Bool.true_and, beq_false_of_ne h5', beq_false_of_ne h6', Bool.false_eq_true, ↓reduceIte]
                    cases decide (5 ≤ y.vertices.length) <;> simp <;> omega
          omega
        · have hsub := ihx hmem
          cases x.final with
          | false => simp; omega
          | true =>
            by_cases h5' : x.vertices.length = 5
            · simp [h5']; omega
            · by_cases h6' : x.vertices.length = 6
              · simp [h6']; omega
              · simp only [Bool.true_and, beq_false_of_ne h5', beq_false_of_ne h6', Bool.false_eq_true, ↓reduceIte]
                cases decide (5 ≤ x.vertices.length) <;> simp <;> omega
    omega
  exact sum_finSq_list_s7 h56 hge3

private theorem sum_finSq_tqOrNf {g : Graph} {v : Vertex}
    (pl : inv g) (hv : v ∈ g.vertices) :
    ∑ f ∈ ((g.facesAt v).filter isTQOrNf).toFinset, finSqS7 f = 2058 * quad g v := by
  rw [← KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl) hv).filter _)]
  have hge3 : ∀ f ∈ g.facesAt v, 3 ≤ f.vertices.length := fun f hf =>
    minGraphProps2 (inv_mgp pl) (minGraphProps5 (inv_mgp pl) hv hf)
  unfold quad
  generalize g.facesAt v = fs at hge3 ⊢
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hf3 := hge3 f List.mem_cons_self
    have hih := ih (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases hf : f.isFinal with
    | false =>
      have hfl : f.final = false := hf
      simp only [isTQOrNf, finSqS7, hf, hfl, Bool.not_false, Bool.true_or, Bool.false_and, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, Nat.zero_add]; exact hih
    | true =>
      have hfl : f.final = true := hf
      by_cases hl3 : f.vertices.length = 3
      · simp only [isTQOrNf, finSqS7, hf, hfl, hl3, squanderFace, Bool.not_true, Bool.false_or, Bool.true_and, show decide (3 ≤ 4) = true by decide, show (3 == 4) = false by decide, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, Nat.zero_add]; exact hih
      · by_cases hl4 : f.vertices.length = 4
        · simp only [isTQOrNf, finSqS7, hf, hfl, hl4, show squanderFace 4 = 2058 by decide, Bool.not_true, Bool.false_or, Bool.true_and, show decide (4 ≤ 4) = true by decide, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]; omega
        · have hgt4 : ¬ (f.vertices.length ≤ 4) := by omega
          simp only [isTQOrNf, hf, hfl, decide_eq_false hgt4, beq_false_of_ne hl4, Bool.not_true, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; exact hih

private theorem pullback_isTQOrNf_of_quad_eq {p : Nat} {g g' : Graph} {v : Vertex} {w W : Face → Nat}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hfin : g'.final = true)
    (hv : v ∈ g.vertices)
    (hW_fin : ∀ f ∈ g.faces, f.final = true → f ∈ g'.faces ∧ W f = w f)
    (hW_tri : (((g'.facesAt v).filter isTriOrNf).map w).sum ≤ (((g.facesAt v).filter isTriOrNf).map W).sum)
    (hqeq : quad g' v = quad g v) :
    (((g'.facesAt v).filter isTQOrNf).map w).sum ≤ (((g.facesAt v).filter isTQOrNf).map W).sum := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hsplit : ∀ (H : Graph) (u : Vertex) (plH : inv H) (hu : u ∈ H.vertices) (wt : Face → Nat),
      (((H.facesAt u).filter isTQOrNf).map wt).sum =
        (((H.facesAt u).filter isTriOrNf).map wt).sum +
        (((H.facesAt u).filter (fun f => f.final && f.vertices.length == 4)).map wt).sum := by
    intro H u plH hu wt
    have hge3 : ∀ f ∈ H.facesAt u, 3 ≤ f.vertices.length := fun f hf =>
      minGraphProps2 (inv_mgp plH) (minGraphProps5 (inv_mgp plH) hu hf)
    generalize H.facesAt u = fs at hge3 ⊢
    induction fs with
    | nil => simp
    | cons f rest ih =>
      have hf3 := hge3 f List.mem_cons_self
      have hih := ih (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
      simp only [List.filter_cons]
      cases hf : f.isFinal with
      | false =>
        have hfl : f.final = false := hf
        simp [isTQOrNf, isTriOrNf, hf, hfl, hih]; omega
      | true =>
        have hfl : f.final = true := hf
        by_cases hl3 : f.vertices.length = 3
        · simp [isTQOrNf, isTriOrNf, hf, hfl, hl3, hih]; omega
        · by_cases hl4 : f.vertices.length = 4
          · simp [isTQOrNf, isTriOrNf, hf, hfl, hl4, hih]; omega
          · have hgt4 : ¬ (f.vertices.length ≤ 4) := by omega
            simp [isTQOrNf, isTriOrNf, hf, hfl, hgt4, beq_false_of_ne hl3, beq_false_of_ne hl4, hih]
  rw [hsplit g' v pl' hv' w, hsplit g v pl hv W]
  have hq_eq_sum : (((g'.facesAt v).filter (fun f => f.final && f.vertices.length == 4)).map w).sum =
      (((g.facesAt v).filter (fun f => f.final && f.vertices.length == 4)).map W).sum := by
    rw [KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl') hv').filter _),
        KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl) hv).filter _)]
    have hfeq := rtrancl_final_facesAt_filter_eq pl hr hv (fun f => f.vertices.length == 4) hqeq
    rw [hfeq]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hf
    have hfg := minGraphProps5 (inv_mgp pl) hv hf.1
    exact (hW_fin f hfg hf.2.1).2.symm
  omega

theorem b2RowInfoS7_sound {p : Nat} {g g' : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tameTightS7 g') (admS7 : admissibleS7 w g')
    (_hwsum : (g'.faces.map w).sum < squanderTarget) (hv : v ∈ g.vertices) :
    let fsq := faceSquanderLowerBound g
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let st := faceStatsS7 (faceListGet g.faceListAt v)
    let (mode, rhs) := b2RowInfoS7 p maxDeg noNewExc g.countVertices st
    (mode = 1 → rhs ≤ ((g'.facesAt v).map w).sum) ∧
    (mode = 2 → rhs ≤ (((g'.facesAt v).filter isTriOrNf).map w).sum) ∧
    (mode = 3 → rhs ≤ (((g'.facesAt v).filter isTQOrNf).map w).sum ∧ quad g' v = quad g v) := by
  have ht0 : tame g' := tameTightS7_imp_tame ht
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hfsq_le : faceSquanderLowerBound g ≤ faceSquanderLowerBound g' := rtrancl_faceSquander_mono pl hr
  have hdeg_le_max : degree g' v ≤ maxDegOfFsq (faceSquanderLowerBound g) :=
    tame_final_deg_le_maxDeg pl' hfin ht0 hv' hfsq_le
  have hdeg_mono : degree g v ≤ degree g' v := rtrancl_degree_mono pl hr hv
  have ht_mono : tri g v ≤ tri g' v := rtrancl_tri_mono pl hr hv
  have hq_mono : quad g v ≤ quad g' v := rtrancl_quad_mono pl hr hv
  have hr5_mono : pent g v ≤ pent g' v := rtrancl_pent_mono pl hr hv
  have hr6_mono : hex g v ≤ hex g' v := rtrancl_hex_mono pl hr hv
  have he_mono : except g v ≤ except g' v := rtrancl_except_mono pl hr hv
  have hdeg_eq' : degree g' v = tri g' v + quad g' v + except g' v := degree_eq pl' hfin hv'
  have he_eq' : except g' v = pent g' v + hex g' v := except_eq_pent_add_hex_of_tame9a pl' ht.1 hv'
  have h3' : 3 ≤ degree g' v := tame11a_at ht0 hv'
  have h11b' := tame11b_at ht0 hv'
  have h10' : 13 ≤ g'.countVertices ∧ g'.countVertices ≤ 15 := of_decide_eq_true ht.2.1
  have hcnt_mono : g.countVertices ≤ g'.countVertices := rtrancl_countVertices_mono pl hr
  obtain ⟨⟨adm1, adm2, adm3⟩, admTri, admTQ, admTot⟩ := admS7
  have hst := faceStatsS7_graph g v
  set st := faceStatsS7 (faceListGet g.faceListAt v)
  obtain ⟨hs_deg, hs_fin, hs_t, hs_q, hs_r5, hs_r6, hs_e, hs_maxNf, hs_nf3, hs_inc⟩ := hst
  set fsq := faceSquanderLowerBound g
  set maxDeg := maxDegOfFsq fsq
  set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
  dsimp only
  unfold b2RowInfoS7
  set isN15Nf := Nat.beq g.countVertices 15 && !st.finV
  set finV_eff := if isN15Nf then Nat.beq ((st.deg - st.t - st.q - st.e) - st.nNf3) 0 else st.finV
  set t_eff := if isN15Nf then st.t + st.nNf3 else st.t
  have hpair_eq :
      (if Nat.beq g.countVertices 15 && !st.finV then
        let nfRem := (st.deg - st.t - st.q - st.e) - st.nNf3
        (Nat.beq nfRem 0, st.t + st.nNf3)
      else (st.finV, st.t)) = (finV_eff, t_eff) := by
    by_cases h : isN15Nf = true <;> simp [finV_eff, t_eff, isN15Nf, h]
  rw [hpair_eq]; dsimp only
  have ht_eff_le : t_eff ≤ tri g' v := by
    dsimp only [t_eff]
    by_cases h15 : isN15Nf = true
    · rw [if_pos h15]
      have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h15).1
      have heqn : g'.countVertices = g.countVertices := by omega
      have hinv : ((g.facesAt v).filter (fun f => f.vertices.length == 3)).length ≤ ((g'.facesAt v).filter (fun f => f.vertices.length == 3)).length := (n15_rtrancl_invariants pl hr hv heqn).1
      rw [triPlusNf3_eq_tri_add_nNf3_s7, triPlusNf3_eq_tri_of_final_s7 pl' hfin hv'] at hinv
      omega
    · rw [if_neg h15]; omega
  have hfin_eff_eq : finV_eff = true →
      degree g' v = st.deg ∧ tri g' v = t_eff ∧ quad g' v = st.q ∧ except g' v = st.e := by
    intro hfe
    dsimp only [finV_eff] at hfe
    by_cases h15 : isN15Nf = true
    · rw [if_pos h15] at hfe
      have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h15).1
      have heqn : g'.countVertices = g.countVertices := by omega
      have hpot : degree g' v + maxDegIncSpec (g'.facesAt v) ≤ degree g v + maxDegIncSpec (g.facesAt v) := (n15_rtrancl_invariants pl hr hv heqn).2
      rw [maxDegIncSpec_eq_zero_of_final_s7 pl' hfin hv', Nat.add_zero] at hpot
      have hnf_eq : ((g.facesAt v).filter (fun f => !f.isFinal)).length = nNf3Spec (g.facesAt v) := by
        have hdeg_split := deg_eq_t_q_e_nf_s7 g v pl hv
        have hrem0 : (st.deg - st.t - st.q - st.e) - st.nNf3 = 0 := Nat.beq_eq.mp hfe
        have hle_nf : nNf3Spec (g.facesAt v) ≤ ((g.facesAt v).filter (fun f => !f.isFinal)).length := by
          unfold nNf3Spec
          clear * -
          induction g.facesAt v with
          | nil => simp
          | cons a as iha =>
            simp only [List.filter_cons]
            cases a.isFinal <;> cases (a.vertices.length == 3) <;> simp <;> omega
        omega
      have hinc0 : maxDegIncSpec (g.facesAt v) = 0 := maxDegInc_zero_of_all_nf3_s7 _ hnf_eq
      rw [hinc0, Nat.add_zero] at hpot
      have hdeq : degree g' v = degree g v := by omega
      have hteq_eff : t_eff = tri g v + nNf3Spec (g.facesAt v) := by
        dsimp only [t_eff]; rw [if_pos h15]; omega
      have hdeg_split := deg_eq_t_q_e_nf_s7 g v pl hv
      refine ⟨by omega, by omega, by omega, by omega⟩
    · rw [if_neg h15] at hfe
      have hfv : finalVertex g v = true := hs_fin.symm.trans hfe
      obtain ⟨hdeq, hteq, hqeq, heeq⟩ := rtrancl_finalVertex_stats_eq pl hr hv hfv
      have hte_eq : t_eff = st.t := by dsimp only [t_eff]; rw [if_neg h15]
      refine ⟨by omega, by omega, by omega, by omega⟩
  cases hfe : finV_eff with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hdeq, hteq, hqeq, heeq⟩ := hfin_eff_eq hfe
    by_cases he0 : st.e = 0
    · rw [if_pos (Nat.beq_eq.mpr he0)]
      refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
      rw [squanderVertexFast_eq, ← hteq, ← hqeq]
      exact adm2 v hv' (by omega)
    · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr he0])]
      by_cases h501 : (Nat.beq st.deg 6 && Nat.beq t_eff 5 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
      · rw [if_pos h501]
        simp only [Bool.and_eq_true, Nat.beq_eq] at h501
        have hvt' : vertextype g' v = (5, 0, 1) := by
          unfold vertextype; rw [hteq, hqeq, heeq, h501.1.1.2, h501.1.2, h501.2]
        by_cases hr51 : (Nat.beq st.r5 1 && Nat.beq st.r6 0) = true
        · rw [if_pos hr51]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hr51
          refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
          have hr5' : pent g' v = 1 := by omega
          have hr6' : hex g' v = 0 := by omega
          have htot := admTot v hv'
          rw [hteq, hqeq, h501.1.1.2, h501.1.2, hr5', hr6'] at htot
          exact le_trans (by decide : 12160 ≤ squanderVertexS7 5 0 1 0) htot
        · rw [if_neg hr51]
          refine ⟨(fun h => by cases h), fun _ => ?_, (fun h => by cases h)⟩
          rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
          exact adm3 v hv' hvt'
      · rw [if_neg h501]
        by_cases h201 : (Nat.beq t_eff 2 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
        · rw [if_pos h201]
          simp only [Bool.and_eq_true, Nat.beq_eq] at h201
          refine ⟨(fun h => by cases h), fun _ => ?_, (fun h => by cases h)⟩
          have hvt' : vertextype g' v = (2, 0, 1) := by
            unfold vertextype; rw [hteq, hqeq, heeq, h201.1.1, h201.1.2, h201.2]
          rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
          exact admTri.1 v hv' hvt'
        · rw [if_neg h201]
          by_cases h311 : (Nat.beq t_eff 3 && Nat.beq st.q 1 && Nat.beq st.e 1) = true
          · rw [if_pos h311]
            simp only [Bool.and_eq_true, Nat.beq_eq] at h311
            have hvt' : vertextype g' v = (3, 1, 1) := by
              unfold vertextype; rw [hteq, hqeq, heeq, h311.1.1, h311.1.2, h311.2]
            by_cases hr51 : (Nat.beq st.r5 1 && Nat.beq st.r6 0) = true
            · rw [if_pos hr51]
              simp only [Bool.and_eq_true, Nat.beq_eq] at hr51
              refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
              have hr5' : pent g' v = 1 := by omega
              have hr6' : hex g' v = 0 := by omega
              have htot := admTot v hv'
              rw [hteq, hqeq, h311.1.1, h311.1.2, hr5', hr6'] at htot
              exact le_trans (by decide : 8963 ≤ squanderVertexS7 3 1 1 0) htot
            · rw [if_neg hr51]
              refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ?_⟩
              rw [filter_isTQOrNf_eq_triOrQuad_of_final pl' hfin hv']
              exact ⟨admTQ.1 v hv' hvt', by omega⟩
          · rw [if_neg h311]
            by_cases h221 : (Nat.beq t_eff 2 && Nat.beq st.q 2 && Nat.beq st.e 1) = true
            · rw [if_pos h221]
              simp only [Bool.and_eq_true, Nat.beq_eq] at h221
              have hvt' : vertextype g' v = (2, 2, 1) := by
                unfold vertextype; rw [hteq, hqeq, heeq, h221.1.1, h221.1.2, h221.2]
              by_cases hr51 : (Nat.beq st.r5 1 && Nat.beq st.r6 0) = true
              · rw [if_pos hr51]
                simp only [Bool.and_eq_true, Nat.beq_eq] at hr51
                refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
                have hr5' : pent g' v = 1 := by omega
                have hr6' : hex g' v = 0 := by omega
                have htot := admTot v hv'
                rw [hteq, hqeq, h221.1.1, h221.1.2, hr5', hr6'] at htot
                exact le_trans (by decide : 13466 ≤ squanderVertexS7 2 2 1 0) htot
              · rw [if_neg hr51]
                refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ?_⟩
                rw [filter_isTQOrNf_eq_triOrQuad_of_final pl' hfin hv']
                exact ⟨admTQ.2.1 v hv' hvt', by omega⟩
            · rw [if_neg h221]
              by_cases h212 : (Nat.beq t_eff 2 && Nat.beq st.q 1 && Nat.beq st.e 2) = true
              · rw [if_pos h212]
                simp only [Bool.and_eq_true, Nat.beq_eq] at h212
                have hvt' : vertextype g' v = (2, 1, 2) := by
                  unfold vertextype; rw [hteq, hqeq, heeq, h212.1.1, h212.1.2, h212.2]
                by_cases hr52 : (Nat.beq st.r5 2 && Nat.beq st.r6 0) = true
                · rw [if_pos hr52]
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hr52
                  refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
                  have hr5' : pent g' v = 2 := by omega
                  have hr6' : hex g' v = 0 := by omega
                  have htot := admTot v hv'
                  rw [hteq, hqeq, h212.1.1, h212.1.2, hr5', hr6'] at htot
                  exact le_trans (by decide : 14392 ≤ squanderVertexS7 2 1 2 0) htot
                · rw [if_neg hr52]
                  refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ?_⟩
                  rw [filter_isTQOrNf_eq_triOrQuad_of_final pl' hfin hv']
                  exact ⟨admTQ.2.2 v hv' hvt', by omega⟩
              · rw [if_neg h212]
                by_cases h401 : (Nat.beq t_eff 4 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
                · rw [if_pos h401]
                  simp only [Bool.and_eq_true, Nat.beq_eq] at h401
                  have hvt' : vertextype g' v = (4, 0, 1) := by
                    unfold vertextype; rw [hteq, hqeq, heeq, h401.1.1, h401.1.2, h401.2]
                  by_cases hr51 : (Nat.beq st.r5 1 && Nat.beq st.r6 0) = true
                  · rw [if_pos hr51]
                    simp only [Bool.and_eq_true, Nat.beq_eq] at hr51
                    refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
                    have hr5' : pent g' v = 1 := by omega
                    have hr6' : hex g' v = 0 := by omega
                    have htot := admTot v hv'
                    rw [hteq, hqeq, h401.1.1, h401.1.2, hr5', hr6'] at htot
                    exact le_trans (by decide : 5915 ≤ squanderVertexS7 4 0 1 0) htot
                  · rw [if_neg hr51]
                    refine ⟨(fun h => by cases h), fun _ => ?_, (fun h => by cases h)⟩
                    rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
                    exact admTri.2 v hv' hvt'
                · rw [if_neg h401]
                  by_cases hre_b : Nat.beq (st.r5 + st.r6) st.e = true
                  · rw [if_pos hre_b]
                    have hre_eq : st.r5 + st.r6 = st.e := Nat.beq_eq.mp hre_b
                    have hr5' : pent g' v = st.r5 := by omega
                    have hr6' : hex g' v = st.r6 := by omega
                    split
                    · refine ⟨fun _ => ?_, (fun h => by cases h), (fun h => by cases h)⟩
                      rw [squanderVertexS7Fast_eq, ← hteq, ← hqeq, ← hr5', ← hr6']
                      exact admTot v hv'
                    · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
                  · rw [if_neg hre_b]
                    exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h601 : (Nat.beq st.deg 6 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
    · rw [if_pos h601]
      refine ⟨(fun h => by cases h), fun _ => ?_, (fun h => by cases h)⟩
      simp only [Bool.and_eq_true, Nat.beq_eq] at h601
      have hne0' : except g' v ≠ 0 := by omega
      have hdeg6' : degree g' v = 6 := by rw [if_neg hne0'] at h11b'; omega
      have hvt' : vertextype g' v = (5, 0, 1) := tame12o_at ht0 hv' hne0' hdeg6'
      rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
      exact adm3 v hv' hvt'
    · rw [if_neg h601]
      by_cases hre_b : Nat.beq (st.r5 + st.r6) st.e = true
      · rw [if_pos hre_b]
        have hre_eq : st.r5 + st.r6 = st.e := Nat.beq_eq.mp hre_b
        set vNoNewExc := noNewExc || Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5
        set hiDeg :=
          if Nat.beq g.countVertices 15 && Nat.blt (st.deg + st.maxDegInc) maxDeg then
            st.deg + st.maxDegInc
          else maxDeg
        have hdeg_le_hi : degree g' v ≤ hiDeg := by
          dsimp only [hiDeg]
          split
          · rename_i hc15
            have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hc15).1
            have heqn : g'.countVertices = g.countVertices := by omega
            have hpot : degree g' v + maxDegIncSpec (g'.facesAt v) ≤ degree g v + maxDegIncSpec (g.facesAt v) := (n15_rtrancl_invariants pl hr hv heqn).2
            rw [maxDegIncSpec_eq_zero_of_final_s7 pl' hfin hv', Nat.add_zero] at hpot
            omega
          · exact hdeg_le_max
        have ha5 : (vNoNewExc = true ∨ p < 2) → pent g' v = st.r5 := by
          intro hcond
          rcases hcond with hvno | hp2
          · rw [Bool.or_eq_true] at hvno
            have heq_e : except g' v = except g v := by
              rcases hvno with hno | hlt5
              · exact tame_final_no_new_exc_gen pl hm hr hfin ht0 hv hno
              · have h5 : maxNfLenSpec (g.facesAt v) + (15 - g.countVertices) < 5 := by
                  have := Nat.blt_eq.mp hlt5; omega
                exact vNoNewExc_rtrancl pl hr hv h10'.2 h5
            omega
          · have hm' : maxFinalLen p g' := rtrancl_maxFinalLen pl hr hm
            have hp0' := pent_eq_zero_of_maxFinalLen_le1 pl' hm' (by omega) hv'
            omega
        have ha6 : (vNoNewExc = true ∨ p < 3) → hex g' v = st.r6 := by
          intro hcond
          rcases hcond with hvno | hp3
          · rw [Bool.or_eq_true] at hvno
            have heq_e : except g' v = except g v := by
              rcases hvno with hno | hlt5
              · exact tame_final_no_new_exc_gen pl hm hr hfin ht0 hv hno
              · have h5 : maxNfLenSpec (g.facesAt v) + (15 - g.countVertices) < 5 := by
                  have := Nat.blt_eq.mp hlt5; omega
                exact vNoNewExc_rtrancl pl hr hv h10'.2 h5
            omega
          · have hm' : maxFinalLen p g' := rtrancl_maxFinalLen pl hr hm
            have hh0' := hex_eq_zero_of_maxFinalLen_le2 pl' hm' (by omega) hv'
            omega
        have hmin_le : minBS7 p t_eff st.q st.r5 st.r6 st.deg hiDeg vNoNewExc ≤
            squanderVertexS7 (tri g' v) (quad g' v) (pent g' v) (hex g' v) :=
          minBS7_le ht_eff_le (by omega) (by omega) (by omega) ha5 ha6 (by omega) (by omega)
        split
        · refine ⟨fun _ => le_trans hmin_le (admTot v hv'), (fun h => by cases h), (fun h => by cases h)⟩
        · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      · rw [if_neg hre_b]
        exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-! ### 4. `b2SingleFastS7`, `b2PairFastS7`, `b2FarkasCheckS7`, `b2FarkasCheckForPolyS7` Soundness -/

theorem b2SingleFastS7_sound {p : Nat} {g : Graph} {v : Nat}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2SingleFastS7 p g v = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tameTightS7 g' := by
  intro g' hr hfin ht
  obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2SingleFastS7 at hchk
  cases hge : Nat.ble g.countVertices v with
  | true => rw [hge] at hchk; simp at hchk
  | false =>
    rw [hge] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hv_lt : v < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hge] at this; cases this
    have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    set st := faceStatsS7 (faceListGet g.faceListAt v)
    obtain ⟨_, _, _, hs_q, hs_r5, hs_r6, hs_e, _, _, _⟩ := faceStatsS7_graph g v
    have hre_le : st.r5 + st.r6 ≤ st.e := by rw [hs_r5, hs_r6, hs_e]; exact pent_add_hex_le_except g v
    cases hrow_eq : b2RowInfoS7 p maxDeg noNewExc g.countVertices st with
    | mk mode rhs =>
      rw [hrow_eq] at hchk; dsimp only at hchk
      cases hm0 : Nat.beq mode 0 with
      | true => rw [hm0] at hchk; simp at hchk
      | false =>
        rw [hm0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        have hbound : 15410 + rowFaceSubS7 mode st ≤ fsq + rhs := Nat.ble_eq.mp hchk
        have hm_nz : mode ≠ 0 := (natBeq_false_iff _ _).mp hm0
        have hprops := b2RowInfoS7_mode_props hre_le hrow_eq
        have hm_123 : mode = 1 ∨ mode = 2 ∨ mode = 3 := by
          rcases hprops.1 with h0 | h123; exact absurd h0 hm_nz; exact h123
        have hrow := b2RowInfoS7_sound pl hm hr hfin ht admS7 hwsum hv
        dsimp only at hrow; rw [hrow_eq] at hrow
        have hd_g : g.faces.Nodup := minGraphProps11' (inv_mgp pl)
        have hd_at : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
        have hd_le_W : ∀ f ∈ g.faces, finSqS7 f ≤ W f := by
          intro f hf; unfold finSqS7
          cases hff : f.isFinal with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hfg', hWf⟩ := hW_fin f hf hff
            rw [hWf]; exact admS7.1.1 f hfg'
        have hW_finset : ∑ f ∈ g.faces.toFinset, W f = (g'.faces.map w).sum := by
          rw [← KernCert.sum_map_eq_finset_sum hd_g, hW_sum]
        have hfsq_finset : ∑ f ∈ g.faces.toFinset, finSqS7 f = fsq := sum_finSqS7_faces pl
        set S : Finset Face := ((g.facesAt v).filter (countsFaceS7 mode)).toFinset
        have hS_sub : S ⊆ g.faces.toFinset := fun f hf =>
          List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv
            (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
        have hS_W : rhs ≤ ∑ f ∈ S, W f := by
          dsimp only [S]
          rw [← KernCert.sum_map_eq_finset_sum (hd_at.filter _)]
          rcases hm_123 with rfl | rfl | rfl
          · have hfc : (g.facesAt v).filter (countsFaceS7 1) = g.facesAt v := by
              rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
            rw [hfc]; exact le_trans (hrow.1 rfl) (hW_at v hv).1
          · have hfc : (g.facesAt v).filter (countsFaceS7 2) = (g.facesAt v).filter isTriOrNf :=
              List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
            rw [hfc]; exact le_trans (hrow.2.1 rfl) (hW_at v hv).2
          · have hfc : (g.facesAt v).filter (countsFaceS7 3) = (g.facesAt v).filter isTQOrNf :=
              List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
            rw [hfc]
            obtain ⟨h3r, hqeq⟩ := hrow.2.2 rfl
            exact le_trans h3r (pullback_isTQOrNf_of_quad_eq pl hr hfin hv hW_fin (hW_at v hv).2 hqeq)
        have hS_sq : ∑ f ∈ S, finSqS7 f = rowFaceSubS7 mode st := by
          dsimp only [S]
          rcases hm_123 with rfl | rfl | rfl
          · have hfc : (g.facesAt v).filter (countsFaceS7 1) = g.facesAt v := by
              rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
            rw [hfc]
            have hre_eq : pent g v + hex g v = except g v := by have := hprops.2 rfl; rw [hs_r5, hs_r6, hs_e] at this; exact this
            rw [sum_finSq_facesAt_s7 pl hv hre_eq]
            unfold rowFaceSubS7; rw [hs_q, hs_r5, hs_r6]; rfl
          · have hfc : (g.facesAt v).filter (countsFaceS7 2) = (g.facesAt v).filter isTriOrNf :=
              List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
            rw [hfc, sum_finSqS7_triOrNf]; rfl
          · have hfc : (g.facesAt v).filter (countsFaceS7 3) = (g.facesAt v).filter isTQOrNf :=
              List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
            rw [hfc, sum_finSq_tqOrNf pl hv]; unfold rowFaceSubS7; rw [hs_q]; rfl
        have hpart1 : fsq = (∑ f ∈ S, finSqS7 f) + (∑ f ∈ g.faces.toFinset \ S, finSqS7 f) := by
          rw [← hfsq_finset, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
        have hpart2 : ∑ f ∈ g.faces.toFinset, W f = (∑ f ∈ S, W f) + (∑ f ∈ g.faces.toFinset \ S, W f) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub]
        have hrest : ∑ f ∈ g.faces.toFinset \ S, finSqS7 f ≤ ∑ f ∈ g.faces.toFinset \ S, W f :=
          Finset.sum_le_sum fun f hf => hd_le_W f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1)
        unfold squanderTarget at hwsum
        omega

private theorem anyFaceContainsS7_false_spec {targetV m1 m2 : Nat} {fs : List Face}
    (h : anyFaceContainsS7 targetV m1 m2 fs = false) :
    ∀ f ∈ fs, countsFaceS7 m1 f = true → countsFaceS7 m2 f = true → targetV ∉ f.vertices := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    unfold anyFaceContainsS7 at h
    cases hc : (countsFaceS7 m1 f && countsFaceS7 m2 f && natContains targetV f.vertices) with
    | true => rw [hc] at h; simp at h
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro x hx hm1 hm2 hmem
      rcases List.mem_cons.mp hx with rfl | hx
      · have hnc : natContains targetV x.vertices = true := (natContains_iff targetV x.vertices).mpr hmem
        rw [hm1, hm2, hnc] at hc; cases hc
      · exact ih h x hx hm1 hm2 hmem

theorem b2PairFastS7_sound {p : Nat} {g : Graph} {u v : Nat}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2PairFastS7 p g u v = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tameTightS7 g' := by
  intro g' hr hfin ht
  obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2PairFastS7 at hchk
  cases hbad : (Nat.ble g.countVertices u || Nat.ble g.countVertices v || Nat.beq u v) with
  | true => rw [hbad] at hchk; simp at hchk
  | false =>
    rw [hbad] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hbad1, _⟩ := Bool.or_eq_false_iff.mp hbad
    obtain ⟨hu_b, hv_b⟩ := Bool.or_eq_false_iff.mp hbad1
    have hu_lt : u < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ u by omega); rw [hu_b] at this; cases this
    have hv_lt : v < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hv_b] at this; cases this
    have hu : u ∈ g.vertices := List.mem_range.mpr hu_lt
    have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    set s1 := faceStatsS7 (faceListGet g.faceListAt u)
    set s2 := faceStatsS7 (faceListGet g.faceListAt v)
    obtain ⟨_, _, _, hs1_q, hs1_r5, hs1_r6, hs1_e, _, _, _⟩ := faceStatsS7_graph g u
    obtain ⟨_, _, _, hs2_q, hs2_r5, hs2_r6, hs2_e, _, _, _⟩ := faceStatsS7_graph g v
    have hre1 : s1.r5 + s1.r6 ≤ s1.e := by rw [hs1_r5, hs1_r6, hs1_e]; exact pent_add_hex_le_except g u
    have hre2 : s2.r5 + s2.r6 ≤ s2.e := by rw [hs2_r5, hs2_r6, hs2_e]; exact pent_add_hex_le_except g v
    cases hr1_eq : b2RowInfoS7 p maxDeg noNewExc g.countVertices s1 with
    | mk m1 r1 =>
      cases hr2_eq : b2RowInfoS7 p maxDeg noNewExc g.countVertices s2 with
      | mk m2 r2 =>
        rw [hr1_eq, hr2_eq] at hchk; dsimp only at hchk
        cases hm0 : (Nat.beq m1 0 || Nat.beq m2 0) with
        | true => rw [hm0] at hchk; simp at hchk
        | false =>
          rw [hm0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          obtain ⟨hm1_nz_b, hm2_nz_b⟩ := Bool.or_eq_false_iff.mp hm0
          have hm1_nz : m1 ≠ 0 := (natBeq_false_iff _ _).mp hm1_nz_b
          have hm2_nz : m2 ≠ 0 := (natBeq_false_iff _ _).mp hm2_nz_b
          have hp1 := b2RowInfoS7_mode_props hre1 hr1_eq
          have hp2 := b2RowInfoS7_mode_props hre2 hr2_eq
          have hm1_123 : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by rcases hp1.1 with h0 | h; exact absurd h0 hm1_nz; exact h
          have hm2_123 : m2 = 1 ∨ m2 = 2 ∨ m2 = 3 := by rcases hp2.1 with h0 | h; exact absurd h0 hm2_nz; exact h
          cases hany : anyFaceContainsS7 v m1 m2 (faceListGet g.faceListAt u) with
          | true => rw [hany] at hchk; simp at hchk
          | false =>
            rw [hany] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            rw [faceListGet_eq_getD] at hany
            have hdisj_spec := anyFaceContainsS7_false_spec hany
            have hbound : 15410 + rowFaceSubS7 m1 s1 + rowFaceSubS7 m2 s2 ≤ fsq + r1 + r2 := Nat.ble_eq.mp hchk
            set S1 : Finset Face := ((g.facesAt u).filter (countsFaceS7 m1)).toFinset
            set S2 : Finset Face := ((g.facesAt v).filter (countsFaceS7 m2)).toFinset
            have hS1_sub : S1 ⊆ g.faces.toFinset := fun f hf =>
              List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hu (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
            have hS2_sub : S2 ⊆ g.faces.toFinset := fun f hf =>
              List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro f hf1 hf2
              have h1 := List.mem_filter.mp (List.mem_toFinset.mp hf1)
              have h2 := List.mem_filter.mp (List.mem_toFinset.mp hf2)
              exact hdisj_spec f h1.1 h1.2 h2.2 (minGraphProps6 (inv_mgp pl) hv h2.1)
            have hrow1 := b2RowInfoS7_sound pl hm hr hfin ht admS7 hwsum hu
            dsimp only at hrow1; rw [hr1_eq] at hrow1
            have hrow2 := b2RowInfoS7_sound pl hm hr hfin ht admS7 hwsum hv
            dsimp only at hrow2; rw [hr2_eq] at hrow2
            have hW1 : r1 ≤ ∑ f ∈ S1, W f := by
              dsimp only [S1]; rw [← KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl) hu).filter _)]
              rcases hm1_123 with rfl | rfl | rfl
              · have hfc : (g.facesAt u).filter (countsFaceS7 1) = g.facesAt u := by
                  rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
                rw [hfc]; exact le_trans (hrow1.1 rfl) (hW_at u hu).1
              · have hfc : (g.facesAt u).filter (countsFaceS7 2) = (g.facesAt u).filter isTriOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
                rw [hfc]; exact le_trans (hrow1.2.1 rfl) (hW_at u hu).2
              · have hfc : (g.facesAt u).filter (countsFaceS7 3) = (g.facesAt u).filter isTQOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
                rw [hfc]; obtain ⟨h3r, hqeq⟩ := hrow1.2.2 rfl
                exact le_trans h3r (pullback_isTQOrNf_of_quad_eq pl hr hfin hu hW_fin (hW_at u hu).2 hqeq)
            have hW2 : r2 ≤ ∑ f ∈ S2, W f := by
              dsimp only [S2]; rw [← KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl) hv).filter _)]
              rcases hm2_123 with rfl | rfl | rfl
              · have hfc : (g.facesAt v).filter (countsFaceS7 1) = g.facesAt v := by
                  rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
                rw [hfc]; exact le_trans (hrow2.1 rfl) (hW_at v hv).1
              · have hfc : (g.facesAt v).filter (countsFaceS7 2) = (g.facesAt v).filter isTriOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
                rw [hfc]; exact le_trans (hrow2.2.1 rfl) (hW_at v hv).2
              · have hfc : (g.facesAt v).filter (countsFaceS7 3) = (g.facesAt v).filter isTQOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
                rw [hfc]; obtain ⟨h3r, hqeq⟩ := hrow2.2.2 rfl
                exact le_trans h3r (pullback_isTQOrNf_of_quad_eq pl hr hfin hv hW_fin (hW_at v hv).2 hqeq)
            have hsq1 : ∑ f ∈ S1, finSqS7 f = rowFaceSubS7 m1 s1 := by
              dsimp only [S1]
              rcases hm1_123 with rfl | rfl | rfl
              · have hfc : (g.facesAt u).filter (countsFaceS7 1) = g.facesAt u := by
                  rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
                rw [hfc]
                have hre_eq : pent g u + hex g u = except g u := by have := hp1.2 rfl; rw [hs1_r5, hs1_r6, hs1_e] at this; exact this
                rw [sum_finSq_facesAt_s7 pl hu hre_eq]; unfold rowFaceSubS7; rw [hs1_q, hs1_r5, hs1_r6]; rfl
              · have hfc : (g.facesAt u).filter (countsFaceS7 2) = (g.facesAt u).filter isTriOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
                rw [hfc, sum_finSqS7_triOrNf]; rfl
              · have hfc : (g.facesAt u).filter (countsFaceS7 3) = (g.facesAt u).filter isTQOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
                rw [hfc, sum_finSq_tqOrNf pl hu]; unfold rowFaceSubS7; rw [hs1_q]; rfl
            have hsq2 : ∑ f ∈ S2, finSqS7 f = rowFaceSubS7 m2 s2 := by
              dsimp only [S2]
              rcases hm2_123 with rfl | rfl | rfl
              · have hfc : (g.facesAt v).filter (countsFaceS7 1) = g.facesAt v := by
                  rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
                rw [hfc]
                have hre_eq : pent g v + hex g v = except g v := by have := hp2.2 rfl; rw [hs2_r5, hs2_r6, hs2_e] at this; exact this
                rw [sum_finSq_facesAt_s7 pl hv hre_eq]; unfold rowFaceSubS7; rw [hs2_q, hs2_r5, hs2_r6]; rfl
              · have hfc : (g.facesAt v).filter (countsFaceS7 2) = (g.facesAt v).filter isTriOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
                rw [hfc, sum_finSqS7_triOrNf]; rfl
              · have hfc : (g.facesAt v).filter (countsFaceS7 3) = (g.facesAt v).filter isTQOrNf :=
                  List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
                rw [hfc, sum_finSq_tqOrNf pl hv]; unfold rowFaceSubS7; rw [hs2_q]; rfl
            have hUsub : S1 ∪ S2 ⊆ g.faces.toFinset := Finset.union_subset hS1_sub hS2_sub
            have hfsq_part : fsq = (∑ f ∈ S1, finSqS7 f) + (∑ f ∈ S2, finSqS7 f) +
                (∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), finSqS7 f) := by
              dsimp only [fsq]
              rw [← sum_finSqS7_faces pl, ← Finset.sum_union hdisj,
                  ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUsub]
            have hW_part : ∑ f ∈ g.faces.toFinset, W f = (∑ f ∈ S1, W f) + (∑ f ∈ S2, W f) +
                (∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), W f) := by
              rw [← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff,
                  Finset.union_sdiff_of_subset hUsub]
            have hrest : ∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), finSqS7 f ≤
                ∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), W f := by
              apply Finset.sum_le_sum
              intro f hf
              have hfg := List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
              unfold finSqS7
              cases hff : f.isFinal with
              | false => simp
              | true =>
                simp only [↓reduceIte]
                obtain ⟨hfg', hWf⟩ := hW_fin f hfg hff
                rw [hWf]; exact admS7.1.1 f hfg'
            have hW_tot : ∑ f ∈ g.faces.toFinset, W f = (g'.faces.map w).sum := by
              rw [← KernCert.sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl)), hW_sum]
            unfold squanderTarget at hwsum
            omega

private theorem faceDualSumS7_add (f : Face) (active : List (Nat × Nat × Nat)) (acc : Nat) :
    faceDualSumS7 f active acc = acc + faceDualSumS7 f active 0 := by
  induction active generalizing acc with
  | nil => simp [faceDualSumS7]
  | cons a rest ih =>
    rcases a with ⟨v, y, mode⟩
    unfold faceDualSumS7; dsimp only
    rw [ih, ih (if countsFaceS7 mode f && natContains v f.vertices then 0 + y else 0)]
    split <;> omega

private theorem double_sum_active_eq_s7 {g : Graph} (mgp : minGraphProps g) (W : Face → Nat)
    (active : List (Nat × Nat × Nat)) (hact_v : ∀ a ∈ active, a.1 ∈ g.vertices) :
    (active.map (fun a => a.2.1 * (((g.facesAt a.1).filter (countsFaceS7 a.2.2)).map W).sum)).sum =
      (g.faces.map (fun f => faceDualSumS7 f active 0 * W f)).sum := by
  induction active with
  | nil =>
    simp only [List.map_nil, List.sum_nil, faceDualSumS7, Nat.zero_mul]
    clear * -; induction g.faces with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons a rest ih =>
    rcases a with ⟨v, y, mode⟩
    have hv : v ∈ g.vertices := hact_v (v, y, mode) List.mem_cons_self
    have hrest := ih (fun x hx => hact_v x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    rw [hrest]
    have hsingle : y * (((g.facesAt v).filter (countsFaceS7 mode)).map W).sum =
        (g.faces.map (fun f => (if countsFaceS7 mode f && natContains v f.vertices then y else 0) * W f)).sum := by
      have hd_g : g.faces.Nodup := minGraphProps11' mgp
      have hd_at : (g.facesAt v).Nodup := mgp_dist_facesAt mgp hv
      have hmul_sum : ∀ (S : Finset Face), y * ∑ f ∈ S, W f = ∑ f ∈ S, y * W f := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ihs]
      rw [KernCert.sum_map_eq_finset_sum (hd_at.filter _), KernCert.sum_map_eq_finset_sum hd_g, hmul_sum]
      have hsub : ((g.facesAt v).filter (countsFaceS7 mode)).toFinset ⊆ g.faces.toFinset := fun f hf =>
        List.mem_toFinset.mpr (minGraphProps5 mgp hv (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun f hf => ?_
        rw [List.mem_toFinset, List.mem_filter] at hf
        have hnc : natContains v f.vertices = true := (natContains_iff v f.vertices).mpr (minGraphProps6 mgp hv hf.1)
        simp [hf.2, hnc]
      · intro f hfg hfnot
        have hfg' : f ∈ g.faces := List.mem_toFinset.mp hfg
        by_cases hc : (countsFaceS7 mode f && natContains v f.vertices) = true
        · exfalso
          obtain ⟨hcm, hnc⟩ := Bool.and_eq_true_iff.mp hc
          have hv_in : v ∈ f.vertices := (natContains_iff v f.vertices).mp hnc
          have hfat : f ∈ g.facesAt v := minGraphProps7 mgp hfg' hv_in
          exact hfnot (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfat, hcm⟩))
        · simp [hc]
    rw [hsingle]
    have hadd_sum : ∀ (fs : List Face) (f1 f2 : Face → Nat),
        (fs.map f1).sum + (fs.map f2).sum = (fs.map (fun f => f1 f + f2 f)).sum := by
      intro fs f1 f2; induction fs with | nil => simp | cons x xs ihx => simp; omega
    rw [hadd_sum]
    congr 1; apply List.map_congr_left
    intro f _
    change _ = faceDualSumS7 f rest (if countsFaceS7 mode f && natContains v f.vertices then 0 + y else 0) * W f
    cases hcond : (countsFaceS7 mode f && natContains v f.vertices) with
    | false => simp [hcond]
    | true => simp only [hcond, ↓reduceIte, Nat.zero_add]; rw [faceDualSumS7_add f rest y, Nat.add_mul]

private theorem checkFacesDualS7_sound (D : Nat) (active : List (Nat × Nat × Nat))
    (fs : List Face) (lhs0 lhs : Nat)
    (h : checkFacesDualS7 D active fs lhs0 = some lhs) :
    (∀ f ∈ fs, faceDualSumS7 f active 0 ≤ D) ∧
    lhs = lhs0 + (fs.map (fun f => if f.isFinal then (D - faceDualSumS7 f active 0) * squanderFace f.vertices.length else 0)).sum := by
  induction fs generalizing lhs0 with
  | nil =>
    simp only [checkFacesDualS7, Option.some.injEq] at h
    subst h; simp
  | cons f rest ih =>
    unfold checkFacesDualS7 at h; dsimp only at h
    cases hgt : Nat.blt D (faceDualSumS7 f active 0) with
    | true => rw [hgt] at h; simp at h
    | false =>
      rw [hgt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hle : faceDualSumS7 f active 0 ≤ D := (natBlt_false_iff _ _).mp hgt
      obtain ⟨hrest_le, hrest_eq⟩ := ih _ h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact hle; exact hrest_le x hx
      · rw [hrest_eq]; simp only [List.map_cons, List.sum_cons, squanderFaceFast_eq]
        cases f.isFinal <;> simp <;> omega

private theorem checkFacesDualPolyS7_sound (D : Nat) (active : List (Nat × Nat × Nat))
    (targetVs : List Vertex) (extraW : Nat) (fs : List Face) (lhs0 lhs : Nat)
    (h : checkFacesDualPolyS7 D active targetVs extraW fs lhs0 = some lhs) :
    (∀ f ∈ fs, faceDualSumS7 f active 0 ≤ D) ∧
    lhs = lhs0 + (fs.map (fun f =>
      if f.isFinal then (D - faceDualSumS7 f active 0) * squanderFace f.vertices.length
      else if listNatEqFast f.vertices targetVs then (D - faceDualSumS7 f active 0) * extraW
      else 0)).sum := by
  induction fs generalizing lhs0 with
  | nil =>
    simp only [checkFacesDualPolyS7, Option.some.injEq] at h
    subst h; simp
  | cons f rest ih =>
    unfold checkFacesDualPolyS7 at h; dsimp only at h
    cases hgt : Nat.blt D (faceDualSumS7 f active 0) with
    | true => rw [hgt] at h; simp at h
    | false =>
      rw [hgt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hle : faceDualSumS7 f active 0 ≤ D := (natBlt_false_iff _ _).mp hgt
      obtain ⟨hrest_le, hrest_eq⟩ := ih _ h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact hle; exact hrest_le x hx
      · rw [hrest_eq]; simp only [List.map_cons, List.sum_cons, squanderFaceFast_eq]
        cases f.isFinal with
        | true => simp; omega
        | false =>
          cases listNatEqFast f.vertices targetVs <;> simp <;> omega

private theorem buildActiveDualsS7_sound {p maxDeg : Nat} {noNewExc : Bool} {g : Graph} {W : Face → Nat}
    (hrow : ∀ v ∈ g.vertices,
      let st := faceStatsS7 (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoS7 p maxDeg noNewExc g.countVertices st
      mode ≠ 0 → rhs ≤ (((g.facesAt v).filter (countsFaceS7 mode)).map W).sum)
    (duals : List (Nat × Nat)) (acc : List (Nat × Nat × Nat)) (lhs0 : Nat)
    (active : List (Nat × Nat × Nat)) (lhs : Nat)
    (hacc_v : ∀ a ∈ acc, a.1 ∈ g.vertices)
    (hacc_le : lhs0 ≤ (acc.map (fun a => a.2.1 * (((g.facesAt a.1).filter (countsFaceS7 a.2.2)).map W).sum)).sum)
    (hbuild : buildActiveDualsS7 p maxDeg noNewExc g duals acc lhs0 = some (active, lhs)) :
    (∀ a ∈ active, a.1 ∈ g.vertices) ∧
    lhs ≤ (active.map (fun a => a.2.1 * (((g.facesAt a.1).filter (countsFaceS7 a.2.2)).map W).sum)).sum := by
  induction duals generalizing acc lhs0 with
  | nil =>
    simp only [buildActiveDualsS7, Option.some.injEq, Prod.mk.injEq] at hbuild
    obtain ⟨rfl, rfl⟩ := hbuild
    exact ⟨hacc_v, hacc_le⟩
  | cons pr rest ih =>
    obtain ⟨v, y⟩ := pr
    unfold buildActiveDualsS7 at hbuild; dsimp only at hbuild
    cases hge : Nat.ble g.countVertices v with
    | true => rw [hge] at hbuild; simp at hbuild
    | false =>
      rw [hge] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
      have hv_lt : v < g.countVertices := by
        by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hge] at this; cases this
      have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
      have hrv := hrow v hv; dsimp only at hrv
      cases hbr : b2RowInfoS7 p maxDeg noNewExc g.countVertices (faceStatsS7 (faceListGet g.faceListAt v)) with
      | mk mode rhs =>
        rw [hbr] at hbuild hrv; dsimp only at hbuild hrv
        cases hm0 : Nat.beq mode 0 with
        | true =>
          rw [hm0] at hbuild; simp only [↓reduceIte] at hbuild
          exact ih acc lhs0 hacc_v hacc_le hbuild
        | false =>
          rw [hm0] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
          have hmnz : mode ≠ 0 := (natBeq_false_iff _ _).mp hm0
          refine ih ((v, y, mode) :: acc) (lhs0 + y * rhs) ?_ ?_ hbuild
          · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hv; exact hacc_v a ha
          · simp only [List.map_cons, List.sum_cons]
            have h1 := Nat.mul_le_mul_left y (hrv hmnz)
            omega

private theorem b2Row_to_W_s7 {p : Nat} {g g' : Graph} {w W : Face → Nat}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tameTightS7 g') (admS7 : admissibleS7 w g')
    (hwsum : (g'.faces.map w).sum < squanderTarget)
    (hW_fin : ∀ f ∈ g.faces, f.final = true → f ∈ g'.faces ∧ W f = w f)
    (hW_at : ∀ v ∈ g.vertices,
      ((g'.facesAt v).map w).sum ≤ ((g.facesAt v).map W).sum ∧
      (((g'.facesAt v).filter isTriOrNf).map w).sum ≤ (((g.facesAt v).filter isTriOrNf).map W).sum) :
    ∀ v ∈ g.vertices,
      let fsq := faceSquanderLowerBound g
      let maxDeg := maxDegOfFsq fsq
      let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
      let st := faceStatsS7 (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoS7 p maxDeg noNewExc g.countVertices st
      mode ≠ 0 → rhs ≤ (((g.facesAt v).filter (countsFaceS7 mode)).map W).sum := by
  intro v hv
  dsimp only
  set fsq := faceSquanderLowerBound g
  set maxDeg := maxDegOfFsq fsq
  set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
  set st := faceStatsS7 (faceListGet g.faceListAt v)
  obtain ⟨_, _, _, _, hs_r5, hs_r6, hs_e, _, _, _⟩ := faceStatsS7_graph g v
  have hre_le : st.r5 + st.r6 ≤ st.e := by rw [hs_r5, hs_r6, hs_e]; exact pent_add_hex_le_except g v
  have hri := b2RowInfoS7_sound pl hm hr hfin ht admS7 hwsum hv
  dsimp only at hri
  cases hbr : b2RowInfoS7 p maxDeg noNewExc g.countVertices st with
  | mk mode rhs =>
    rw [hbr] at hri; dsimp only at hri ⊢
    intro hmnz
    have h123 : mode = 1 ∨ mode = 2 ∨ mode = 3 := by
      rcases (b2RowInfoS7_mode_props hre_le hbr).1 with h0 | h; exact absurd h0 hmnz; exact h
    rcases h123 with rfl | rfl | rfl
    · have hfc : (g.facesAt v).filter (countsFaceS7 1) = g.facesAt v := by
        rw [List.filter_eq_self]; intro f _; exact (countsFaceS7_spec 1 f).1 rfl
      rw [hfc]; exact le_trans (hri.1 rfl) (hW_at v hv).1
    · have hfc : (g.facesAt v).filter (countsFaceS7 2) = (g.facesAt v).filter isTriOrNf :=
        List.filter_congr fun f _ => (countsFaceS7_spec 2 f).2.1 rfl
      rw [hfc]; exact le_trans (hri.2.1 rfl) (hW_at v hv).2
    · have hfc : (g.facesAt v).filter (countsFaceS7 3) = (g.facesAt v).filter isTQOrNf :=
        List.filter_congr fun f _ => (countsFaceS7_spec 3 f).2.2 rfl
      rw [hfc]; obtain ⟨h3r, hqeq⟩ := hri.2.2 rfl
      exact le_trans h3r (pullback_isTQOrNf_of_quad_eq pl hr hfin hv hW_fin (hW_at v hv).2 hqeq)

theorem b2FarkasCheckS7_sound_plane0 {p : Nat} {g : Graph} {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2FarkasCheckS7 p g D duals = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tameTightS7 g' := by
  intro g' hr hfin ht
  obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2FarkasCheckS7 at hchk
  cases hD0 : Nat.beq D 0 with
  | true => rw [hD0] at hchk; simp at hchk
  | false =>
    have hDpos : 0 < D := by have := (natBeq_false_iff _ _).mp hD0; omega
    rw [hD0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDualsS7 p maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk; dsimp only at hchk
      cases hfaces : checkFacesDualS7 D active g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk; dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow := b2Row_to_W_s7 pl hm hr hfin ht admS7 hwsum hW_fin hW_at
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDualsS7_sound hrow duals [] 0 active lhs0
          (by simp) (by simp) hbuild
        have hswap := double_sum_active_eq_s7 (inv_mgp pl) W active hact_v
        have hvert : lhs0 ≤ (g.faces.map (fun f => faceDualSumS7 f active 0 * W f)).sum :=
          hswap ▸ hlhs0_le
        obtain ⟨hc_le, hlhs_eq⟩ := checkFacesDualS7_sound D active g.faces lhs0 lhs hfaces
        have hd_le : ∀ f ∈ g.faces,
            (if f.isFinal then squanderFace f.vertices.length else 0) ≤ W f := by
          intro f hf
          cases hff : f.isFinal with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hfg', hWf⟩ := hW_fin f hf hff
            rw [hWf]; exact admS7.1.1 f hfg'
        have hmap_eq : (g.faces.map (fun f =>
            if f.isFinal then (D - faceDualSumS7 f active 0) * squanderFace f.vertices.length else 0)) =
            (g.faces.map (fun f =>
            (D - faceDualSumS7 f active 0) * (if f.isFinal then squanderFace f.vertices.length else 0))) := by
          apply List.map_congr_left; intro f _; cases f.isFinal <;> simp
        rw [hmap_eq] at hlhs_eq
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        rw [hW_sum] at htarget; unfold squanderTarget at hwsum htarget; omega

theorem b2FarkasCheckForPolyS7_sound_plane0 {p k k0 : Nat} {g c g' : Graph} {f : Face} {v : Vertex}
    {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk0 : 3 ≤ k0) (hkk0 : k0 ≤ k)
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_np0 : c ∈ next_plane0 p g)
    (hr_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tameTightS7 g') :
    b2FarkasCheckForPolyS7 p g f (squanderFaceFast k0) D duals = false := by
  by_contra htrue
  have hchk : b2FarkasCheckForPolyS7 p g f (squanderFaceFast k0) D duals = true := by
    cases h : b2FarkasCheckForPolyS7 p g f (squanderFaceFast k0) D duals
    · exact absurd h htrue
    · rfl
  have mgp := inv_mgp pl
  have plc : inv c := inv_inv_next_plane0 g c hc_np0 pl
  have hr_gg' : RTranCl (next_plane0 p) g g' := RTranCl.succs hc_np0 hr_cg'
  obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨f_new, hf_new_in, hf_new_not, hf_new_len⟩ :=
    genPoly_new_face hc_gen mgp (List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩) hv (by omega)
  have hf_new_faces : f_new ∈ c.faces := (List.mem_filter.mp hf_new_in).1
  have hf_new_fin : f_new.final = true := (List.mem_filter.mp hf_new_in).2
  have hf_new_not_g : f_new ∉ g.faces := fun hmem =>
    hf_new_not (List.mem_filter.mpr ⟨hmem, hf_new_fin⟩)
  obtain ⟨W1, hW1_sum, hW1_fin, hW1_at⟩ := weight_pullback_rtrancl plc hr_cg' w
  have hc_gen_mem := hc_gen
  simp only [generatePolygon, List.mem_map, List.mem_filter] at hc_gen_mem
  obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hc_eq⟩ := hc_gen_mem
  have hd := minGraphProps3 mgp hf
  have hf2 := minGraphProps2 mgp hf
  have hlen_is : is.length = k := enumerator_length2 his (by omega)
  have hincr : incrIndexList is is.length f.vertices.length := by
    have h := enumerator_correctness (by omega) (by omega) his; rwa [← hlen_is] at h
  have hndup' : containsDuplicateEdge g f v is ≠ true := by
    intro h; rw [h] at hndup; simp at hndup
  have hf_nf : f ∈ nonFinals g := List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩
  have hpre_full : pre_subdivFace g f v (indexToVertexList f v is) :=
    pre_subdivFace_indexToVertexList mgp hf_nf hv his hndup' (by omega)
  have hpre_sf' : pre_subdivFace' g f v (indexToVertexList f v is).head!.get! 0
      (indexToVertexList f v is).tail := by
    obtain ⟨hne, hhd0, _, _⟩ := incrIndexList_props hincr
    cases is with
    | nil => exact absurd rfl hne
    | cons i0 ks =>
      simp only [List.head!_cons] at hhd0; subst hhd0
      have h1 : pre_subdivFace g f v (some (f.nextVertices 0 v) ::
          hideDupsRec (f.nextVertices 0 v) (ks.map (fun k => f.nextVertices k v))) := by
        simpa [indexToVertexList, hideDups] using hpre_full
      have h2 := pre_subdivFace_pre_subdivFace' hv h1
      simpa [indexToVertexList, hideDups, Face.nextVertices] using h2
  obtain ⟨W, hW_sum_c, hW_other, hW_at_c⟩ :=
    PullbackRel_subdivFace_exact_other mgp hpre_sf' hf W1
  rw [← subdivFace, hc_eq] at hW_sum_c hW_other hW_at_c
  have hWf_ge : W1 f_new ≤ W f := by
    have hnd_g := minGraphProps11' mgp
    have hnd_c := minGraphProps11' (inv_mgp plc)
    rw [KernCert.sum_map_eq_finset_sum hnd_g, KernCert.sum_map_eq_finset_sum hnd_c] at hW_sum_c
    set S := g.faces.toFinset.erase f
    have hsub : insert f_new S ⊆ c.faces.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_toFinset.mpr hf_new_faces
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
        exact List.mem_toFinset.mpr (hW_other x (List.mem_toFinset.mp hmem) hne).1
    have hf_new_not_S : f_new ∉ S := fun hm =>
      hf_new_not_g (List.mem_toFinset.mp (Finset.mem_erase.mp hm).2)
    have hsum_le : ∑ x ∈ insert f_new S, W1 x ≤ ∑ x ∈ c.faces.toFinset, W1 x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hf_new_not_S] at hsum_le
    have hS_eq : ∑ x ∈ S, W1 x = ∑ x ∈ S, W x := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      exact (hW_other x (List.mem_toFinset.mp hmem) hne).2.symm
    have hg_split : ∑ x ∈ S, W x + W f = ∑ x ∈ g.faces.toFinset, W x :=
      Finset.sum_erase_add g.faces.toFinset W (List.mem_toFinset.mpr hf)
    omega
  have hW_sum : (g.faces.map W).sum = (g'.faces.map w).sum := hW_sum_c.trans hW1_sum
  have hW_fin : ∀ x ∈ g.faces, x.final = true → x ∈ g'.faces ∧ W x = w x := by
    intro x hx hxfin
    have hne : x ≠ f := fun heq => by subst heq; simp [Face.final, hfin] at hxfin
    obtain ⟨hxc, hWx⟩ := hW_other x hx hne
    obtain ⟨hxg', hW1x⟩ := hW1_fin x hxc hxfin
    exact ⟨hxg', hWx.trans hW1x⟩
  have hW_at : ∀ u ∈ g.vertices,
      ((g'.facesAt u).map w).sum ≤ ((g.facesAt u).map W).sum ∧
      (((g'.facesAt u).filter isTriOrNf).map w).sum ≤ (((g.facesAt u).filter isTriOrNf).map W).sum := by
    intro u hu
    have h1 := hW_at_c u hu
    have h2 := hW1_at u (rtrancl_vertices_subset pl (RTranCl.succs hc_np0 .refl) u hu)
    exact ⟨le_trans h2.1 h1.1, le_trans h2.2 h1.2⟩
  have hWf_ge_k0 : squanderFace k0 ≤ W f := by
    obtain ⟨hfn_g', hW1_fn⟩ := hW1_fin f_new hf_new_faces hf_new_fin
    have h2 : squanderFace f_new.vertices.length ≤ W1 f_new := hW1_fn ▸ admS7.1.1 f_new hfn_g'
    have h3 : squanderFace k0 ≤ squanderFace f_new.vertices.length :=
      squanderFace_mono hk0 (by omega)
    omega
  unfold b2FarkasCheckForPolyS7 at hchk
  cases hD0 : Nat.beq D 0 with
  | true => rw [hD0] at hchk; simp at hchk
  | false =>
    have hDpos : 0 < D := by have := (natBeq_false_iff _ _).mp hD0; omega
    rw [hD0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDualsS7 p maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk; dsimp only at hchk
      cases hfaces : checkFacesDualPolyS7 D active f.vertices (squanderFaceFast k0) g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk; dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow := b2Row_to_W_s7 pl hm hr_gg' hg'fin ht admS7 hwsum hW_fin hW_at
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDualsS7_sound hrow duals [] 0 active lhs0
          (by simp) (by simp) hbuild
        have hswap := double_sum_active_eq_s7 mgp W active hact_v
        have hvert : lhs0 ≤ (g.faces.map (fun x => faceDualSumS7 x active 0 * W x)).sum :=
          hswap ▸ hlhs0_le
        obtain ⟨hc_le, hlhs_eq⟩ := checkFacesDualPolyS7_sound D active f.vertices (squanderFaceFast k0) g.faces lhs0 lhs hfaces
        have hd_le : ∀ x ∈ g.faces,
            (if x.isFinal then squanderFace x.vertices.length
             else if listNatEqFast x.vertices f.vertices then squanderFaceFast k0 else 0) ≤ W x := by
          intro x hx
          cases hxf : x.isFinal with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hxg', hWx⟩ := hW_fin x hx hxf
            rw [hWx]; exact admS7.1.1 x hxg'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases heq_vs : listNatEqFast x.vertices f.vertices with
            | false => simp
            | true =>
              simp only [↓reduceIte, squanderFaceFast_eq]
              have hvs_eq : x.vertices = f.vertices := (listNatEqFast_iff x.vertices f.vertices).mp heq_vs
              have hx_eq_f : x = f := by
                cases x with | mk xvs xfin =>
                  cases f with | mk fvs ffin =>
                    simp only at hvs_eq hxf hfin
                    subst hvs_eq; rw [hxf, hfin]
              rw [hx_eq_f]; exact hWf_ge_k0
        have hmap_eq : (g.faces.map (fun x =>
            if x.isFinal then (D - faceDualSumS7 x active 0) * squanderFace x.vertices.length
            else if listNatEqFast x.vertices f.vertices then (D - faceDualSumS7 x active 0) * squanderFaceFast k0
            else 0)) =
            (g.faces.map (fun x =>
            (D - faceDualSumS7 x active 0) * (if x.isFinal then squanderFace x.vertices.length
              else if listNatEqFast x.vertices f.vertices then squanderFaceFast k0 else 0))) := by
          apply List.map_congr_left; intro x _; cases x.isFinal <;> [cases listNatEqFast x.vertices f.vertices <;> simp; simp]
        rw [hmap_eq] at hlhs_eq
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        rw [hW_sum] at htarget; unfold squanderTarget at hwsum htarget; omega

/-! ### 5. `pruneB1S7` & `isTameFastS7` Soundness -/

private theorem facesAt_sum_le_faces_sum {g : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hv : v ∈ g.vertices) :
    ((g.facesAt v).map w).sum ≤ (g.faces.map w).sum := by
  rw [KernCert.sum_map_eq_finset_sum (mgp_dist_facesAt (inv_mgp pl) hv),
      KernCert.sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl))]
  exact Finset.sum_le_sum_of_subset fun f hf =>
    List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv (List.mem_toFinset.mp hf))

private theorem pruneB1S7Verts_sound {p : Nat} {g g' : Graph} {k : Nat}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hfin : g'.final = true)
    (ht : tameTightS7 g') (hk : k ≤ g.countVertices)
    (hchk : pruneB1S7Verts (maxDegOfFsq (faceSquanderLowerBound g)) g k = true) : False := by
  have ht0 := tameTightS7_imp_tame ht
  have pl' := rtrancl_inv pl hr
  induction k with
  | zero => simp [pruneB1S7Verts] at hchk
  | succ v ih =>
    unfold pruneB1S7Verts at hchk; dsimp only at hchk
    have hv : v ∈ g.vertices := List.mem_range.mpr (by omega)
    have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
    set st := faceStatsS7 (faceListGet g.faceListAt v) with hst_def
    have hsg := faceStatsS7_graph g v
    rw [← hst_def] at hsg
    obtain ⟨hs_deg, hs_fin, hs_t, hs_q, hs_r5, hs_r6, hs_e, _, _, _⟩ := hsg
    have hfsq_le : faceSquanderLowerBound g ≤ faceSquanderLowerBound g' := rtrancl_faceSquander_mono pl hr
    have hdeg_le_max := tame_final_deg_le_maxDeg pl' hfin ht0 hv' hfsq_le
    have hdeg_mono := rtrancl_degree_mono pl hr hv
    have he_mono := rtrancl_except_mono pl hr hv
    have hq_mono := rtrancl_quad_mono pl hr hv
    have h11b' := tame11b_at ht0 hv'
    set lim := if Nat.beq st.e 0 then maxDegOfFsq (faceSquanderLowerBound g) else natMin 6 (maxDegOfFsq (faceSquanderLowerBound g))
    by_cases hblt : Nat.blt lim st.deg = true
    · have hgt : lim < st.deg := Nat.blt_eq.mp hblt
      by_cases he0 : st.e = 0
      · dsimp only [lim] at hgt; rw [if_pos (Nat.beq_eq.mpr he0)] at hgt; omega
      · dsimp only [lim] at hgt
        rw [if_neg (by simp [(natBeq_false_iff _ _).mpr he0]), KernCertFast.natMin_eq_min] at hgt
        have hne0' : except g' v ≠ 0 := by omega
        rw [if_neg hne0'] at h11b'; omega
    · rw [if_neg hblt] at hchk
      by_cases h12 : ((!Nat.beq st.e 0) && Nat.beq st.deg 6 && ((!Nat.beq st.q 0) || Nat.ble 2 st.e)) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Nat.beq_eq, Nat.ble_eq, natBeq_false_iff] at h12
        have hne0' : except g' v ≠ 0 := by omega
        have hdeg6' : degree g' v = 6 := by rw [if_neg hne0'] at h11b'; omega
        have hvt' := tame12o_at ht0 hv' hne0' hdeg6'
        unfold vertextype at hvt'
        have hq0'' : quad g' v = 0 := (Prod.mk.inj (Prod.mk.inj hvt').2).1
        have he1'' : except g' v = 1 := (Prod.mk.inj (Prod.mk.inj hvt').2).2
        rcases h12.2 with hqnz | he2 <;> omega
      · rw [if_neg h12] at hchk
        by_cases hfv_bad : (st.finV &&
            (Nat.blt st.deg 3 ||
             (Nat.beq st.e 0 && Nat.ble 15410 (squanderVertexFast st.t st.q)) ||
             (!Nat.beq st.e 0 && Nat.beq st.deg 6 && !(Nat.beq st.t 5 && Nat.beq st.q 0 && Nat.beq st.e 1)) ||
             (!Nat.beq st.e 0 && Nat.beq (st.r5 + st.r6) st.e &&
              Nat.ble 15410 (squanderVertexS7Fast st.t st.q st.r5 st.r6)))) = true
        · obtain ⟨hfv_b, hbad⟩ := Bool.and_eq_true_iff.mp hfv_bad
          have hfv : finalVertex g v = true := hs_fin.symm.trans hfv_b
          obtain ⟨hdeq, hteq, hqeq, heeq⟩ := rtrancl_finalVertex_stats_eq pl hr hv hfv
          obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
          have hsum_le := facesAt_sum_le_faces_sum pl' hv' (w := w)
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, natBeq_false_iff] at hbad
          rcases hbad with ((hdeg3 | ⟨he0, hsq⟩) | ⟨⟨hne0, hdeg6⟩, hnot501⟩) | ⟨⟨_, hre⟩, hsq7⟩
          · have h3' := tame11a_at ht0 hv'; omega
          · rw [squanderVertexFast_eq] at hsq
            have hadm2 := admS7.1.2.1 v hv' (by omega)
            rw [hteq, hqeq, ← hs_t, ← hs_q] at hadm2
            unfold squanderTarget at hwsum; omega
          · have hvt' := tame12o_at ht0 hv' (by omega) (by omega)
            unfold vertextype at hvt'
            rw [hteq, hqeq, heeq] at hvt'
            have h1 : st.t = 5 := by have := (Prod.mk.inj hvt').1; omega
            have h2 : st.q = 0 := by have := (Prod.mk.inj (Prod.mk.inj hvt').2).1; omega
            have h3 : st.e = 1 := by have := (Prod.mk.inj (Prod.mk.inj hvt').2).2; omega
            rw [h1, h2, h3] at hnot501
            exact absurd hnot501 (by decide)
          · rw [squanderVertexS7Fast_eq] at hsq7
            have he_eq' := except_eq_pent_add_hex_of_tame9a pl' ht.1 hv'
            have hr5_mono := rtrancl_pent_mono pl hr hv
            have hr6_mono := rtrancl_hex_mono pl hr hv
            have hr5' : pent g' v = st.r5 := by omega
            have hr6' : hex g' v = st.r6 := by omega
            have htot := admS7.2.2.2 v hv'
            rw [hteq, hqeq, ← hs_t, ← hs_q, hr5', hr6'] at htot
            unfold squanderTarget at hwsum; omega
        · rw [if_neg hfv_bad] at hchk
          exact ih (by omega) hchk

theorem pruneB1S7_sound_plane0 {p : Nat} {g : Graph}
    (pl : inv g) (hchk : pruneB1S7 g = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tameTightS7 g' := by
  intro g' hr hfin ht
  unfold pruneB1S7 at hchk
  split at hchk
  · rename_i h15
    have hgt := Nat.blt_eq.mp h15
    have h10 : 13 ≤ g'.countVertices ∧ g'.countVertices ≤ 15 := of_decide_eq_true ht.2.1
    have hmono := rtrancl_countVertices_mono pl hr
    omega
  · dsimp only at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    split at hchk
    · rename_i hfsq
      have hge := Nat.ble_eq.mp hfsq
      obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
      have h1 := rtrancl_faceSquander_mono pl hr
      have h2 := faceSquander_le_total_weight hfin admS7.1.1
      unfold squanderTarget at hwsum; omega
    · exact pruneB1S7Verts_sound pl hr hfin ht (le_refl _) hchk

private theorem isTameFastS7Verts_of {g : Graph} (pl : inv g) (ht : tameTightS7 g)
    (k : Nat) (hk : k ≤ g.countVertices) :
    isTameFastS7Verts g k = true := by
  have ht0 := tameTightS7_imp_tame ht
  induction k with
  | zero => rfl
  | succ v ih =>
    unfold isTameFastS7Verts; dsimp only
    have hv : v ∈ g.vertices := List.mem_range.mpr (by omega)
    set st := faceStatsS7 (faceListGet g.faceListAt v) with hst_def
    have hsg := faceStatsS7_graph g v
    rw [← hst_def] at hsg
    obtain ⟨hs_deg, _, hs_t, hs_q, hs_r5, hs_r6, hs_e, _, _, _⟩ := hsg
    have h3 : Nat.blt st.deg 3 = false := by
      rw [natBlt_false_iff, hs_deg]; exact tame11a_at ht0 hv
    rw [h3]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h12 : (!Nat.beq st.e 0 && Nat.beq st.deg 6 && ((!Nat.beq st.q 0) || Nat.ble 2 st.e)) = false := by
      cases h : (!Nat.beq st.e 0 && Nat.beq st.deg 6 && ((!Nat.beq st.q 0) || Nat.ble 2 st.e))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Nat.beq_eq, Nat.ble_eq, natBeq_false_iff] at h
        rw [hs_e, hs_deg, hs_q] at h
        have hvt := tame12o_at ht0 hv h.1.1 h.1.2
        unfold vertextype at hvt
        have hq0 : quad g v = 0 := (Prod.mk.inj (Prod.mk.inj hvt).2).1
        have he1 : except g v = 1 := (Prod.mk.inj (Prod.mk.inj hvt).2).2
        rcases h.2 with hqnz | he2 <;> omega
    rw [h12]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsq : (!Nat.beq st.e 0 && Nat.beq (st.r5 + st.r6) st.e &&
        Nat.ble 15410 (squanderVertexS7Fast st.t st.q st.r5 st.r6)) = false := by
      cases h : (!Nat.beq st.e 0 && Nat.beq (st.r5 + st.r6) st.e &&
          Nat.ble 15410 (squanderVertexS7Fast st.t st.q st.r5 st.r6))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq,
          natBeq_false_iff] at h
        rw [squanderVertexS7Fast_eq] at h
        obtain ⟨w, admS7, hwsum⟩ := ht.2.2.2.2.2
        have htot := admS7.2.2.2 v hv
        have hsum_le := facesAt_sum_le_faces_sum pl hv (w := w)
        rw [← hs_t, ← hs_q, ← hs_r5, ← hs_r6] at htot
        have hge : 15410 ≤ squanderVertexS7 st.t st.q st.r5 st.r6 := h.2
        have htot' : squanderVertexS7 st.t st.q st.r5 st.r6 ≤ (g.faces.map w).sum := le_trans htot hsum_le
        unfold squanderTarget at hwsum; omega
    rw [hsq]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

theorem isTameFastS7_of {g : Graph} (pl : inv g) (ht : tameTightS7 g) :
    isTameFastS7 g = true := by
  unfold isTameFastS7
  have h10 : 13 ≤ g.countVertices ∧ g.countVertices ≤ 15 := of_decide_eq_true ht.2.1
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨h10.1, h10.2⟩, isTameFastS7Verts_of pl ht g.countVertices (le_refl _)⟩

/-! ### 6. `PartialIso` Invariance for `tameTightS7` -/

private theorem PartialIsoWit_filter_len_eq {φ : Equiv.Perm Nat} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) (P : Nat → Bool) :
    ((H₂.facesAt (φ v)).filter (fun f => f.final && P f.vertices.length)).length =
    ((H₁.facesAt v).filter (fun f => f.final && P f.vertices.length)).length := by
  have hv₂ : φ v ∈ H₂.vertices := List.mem_range.mpr (hw.maps_lt v (List.mem_range.mp hv))
  rw [← List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl₂) hv₂).filter _),
      ← List.toFinset_card_of_nodup ((mgp_dist_facesAt (inv_mgp pl₁) hv).filter _)]
  symm
  refine Finset.card_bij (fun f₁ _ =>
    if h : ∃ f₂ ∈ H₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default) ?_ ?_ ?_
  · intro f₁ hf₁
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hf₁
    have hfg1 := minGraphProps5 (inv_mgp pl₁) hv hf₁.1
    have hvf1 := minGraphProps6 (inv_mgp pl₁) hv hf₁.1
    have hex := hw.fwd f₁ hfg1
    rw [dif_pos hex]
    obtain ⟨hf2, hr⟩ := Classical.choose_spec hex
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true]
    refine ⟨minGraphProps7 (inv_mgp pl₂) hf2 ((FaceRel_mem_iff hr _).mp hvf1), ?_, ?_⟩
    · show (Classical.choose hex).isFinal = true; rw [← hr.1]; exact hf₁.2.1
    · rw [← FaceRel_length hr]; exact hf₁.2.2
  · intro a ha b hb heq
    have hfa := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hfb := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    have hexa := hw.fwd a hfa; have hexb := hw.fwd b hfb
    rw [dif_pos hexa, dif_pos hexb] at heq
    obtain ⟨_, hra⟩ := Classical.choose_spec hexa
    obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
    exact FaceRel_unique_left pl₁ hfa hfb hra (heq ▸ hrb)
  · intro f₂ hf₂
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hf₂
    have hfg2 := minGraphProps5 (inv_mgp pl₂) hv₂ hf₂.1
    have hvf2 := minGraphProps6 (inv_mgp pl₂) hv₂ hf₂.1
    obtain ⟨f₁, hf1, hr⟩ := hw.bwd f₂ hfg2
    have hvf1 : v ∈ f₁.vertices := (FaceRel_mem_iff hr v).mpr hvf2
    have hfat1 : f₁ ∈ H₁.facesAt v := minGraphProps7 (inv_mgp pl₁) hf1 hvf1
    refine ⟨f₁, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfat1, by
      rw [Bool.and_eq_true]; exact ⟨by show f₁.isFinal = true; rw [hr.1]; exact hf₂.2.1, (FaceRel_length hr) ▸ hf₂.2.2⟩⟩), ?_⟩
    have hex := hw.fwd f₁ hf1
    rw [dif_pos hex]
    obtain ⟨hf2', hr'⟩ := Classical.choose_spec hex
    exact FaceRel_unique_right pl₂ hf2' hfg2 hr' hr

theorem PartialIso_tameTightS7 {G₁ G₂ : Graph}
    (h : PartialIso G₁ G₂) (pl₁ : inv G₁) (pl₂ : inv G₂) (ht : tameTightS7 G₁) :
    tameTightS7 G₂ := by
  have ht2 := PartialIso_tame h pl₁ pl₂ (tameTightS7_imp_tame ht)
  obtain ⟨φ, m, hw⟩ := h
  obtain ⟨_, _, _, _, _, w₁, ⟨⟨hadm1, hadm2, hadm3⟩, hadmTri, hadmTQ, hadmTot⟩, hwsum⟩ := ht
  let w₂ : Face → Nat := fun f₂ =>
    if hex : ∃ f₁ ∈ G₁.faces, FaceRel φ m f₁ f₂ then w₁ (Classical.choose hex) else 0
  have hw2_eq : ∀ f₁ ∈ G₁.faces, ∀ f₂, FaceRel φ m f₁ f₂ → w₂ f₂ = w₁ f₁ := by
    intro f₁ hf₁ f₂ hr
    have hex : ∃ f₁' ∈ G₁.faces, FaceRel φ m f₁' f₂ := ⟨f₁, hf₁, hr⟩
    show (if h : ∃ f₁' ∈ G₁.faces, FaceRel φ m f₁' f₂ then w₁ (Classical.choose h) else 0) = w₁ f₁
    rw [dif_pos hex]
    obtain ⟨hf1', hr'⟩ := Classical.choose_spec hex
    rw [FaceRel_unique_left pl₁ hf1' hf₁ hr' hr]
  have hpre : ∀ u ∈ G₂.vertices, φ.symm u ∈ G₁.vertices ∧ φ (φ.symm u) = u := fun u hu =>
    ⟨List.mem_range.mpr (hw.maps_lt_symm u (List.mem_range.mp hu)), φ.apply_symm_apply u⟩
  have hsum_filter : ∀ (u : Vertex) (hu : u ∈ G₂.vertices) (P : Nat → Bool),
      (((G₂.facesAt u).filter (fun f => P f.vertices.length)).map w₂).sum =
      (((G₁.facesAt (φ.symm u)).filter (fun f => P f.vertices.length)).map w₁).sum := by
    intro u hu P
    obtain ⟨hv, hφv⟩ := hpre u hu
    rw [KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl₂) hu).filter _),
        KernCert.sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl₁) hv).filter _)]
    symm
    refine Finset.sum_bij (fun f₁ _ =>
      if h : ∃ f₂ ∈ G₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default) ?_ ?_ ?_ ?_
    · intro f₁ hf₁
      rw [List.mem_toFinset, List.mem_filter] at hf₁
      have hfg1 := minGraphProps5 (inv_mgp pl₁) hv hf₁.1
      have hvf1 := minGraphProps6 (inv_mgp pl₁) hv hf₁.1
      have hex := hw.fwd f₁ hfg1
      rw [dif_pos hex]
      obtain ⟨hf2, hr⟩ := Classical.choose_spec hex
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨minGraphProps7 (inv_mgp pl₂) hf2 (hφv ▸ (FaceRel_mem_iff hr _).mp hvf1), ?_⟩
      rw [← FaceRel_length hr]; exact hf₁.2
    · intro a ha b hb heq
      have hfa := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
      have hfb := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
      have hexa := hw.fwd a hfa; have hexb := hw.fwd b hfb
      rw [dif_pos hexa, dif_pos hexb] at heq
      obtain ⟨_, hra⟩ := Classical.choose_spec hexa
      obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
      exact FaceRel_unique_left pl₁ hfa hfb hra (heq ▸ hrb)
    · intro f₂ hf₂
      rw [List.mem_toFinset, List.mem_filter] at hf₂
      have hfg2 := minGraphProps5 (inv_mgp pl₂) hu hf₂.1
      have hvf2 := minGraphProps6 (inv_mgp pl₂) hu hf₂.1
      obtain ⟨f₁, hf1, hr⟩ := hw.bwd f₂ hfg2
      have hvf1 : φ.symm u ∈ f₁.vertices := (FaceRel_mem_iff hr (φ.symm u)).mpr (hφv.symm ▸ hvf2)
      have hfat1 : f₁ ∈ G₁.facesAt (φ.symm u) := minGraphProps7 (inv_mgp pl₁) hf1 hvf1
      refine ⟨f₁, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfat1, (FaceRel_length hr) ▸ hf₂.2⟩), ?_⟩
      have hex := hw.fwd f₁ hf1; rw [dif_pos hex]
      obtain ⟨hf2', hr'⟩ := Classical.choose_spec hex
      exact FaceRel_unique_right pl₂ hf2' hfg2 hr' hr
    · intro f₁ hf₁
      have hfg1 := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp hf₁)).1
      have hex := hw.fwd f₁ hfg1; rw [dif_pos hex]
      obtain ⟨_, hr⟩ := Classical.choose_spec hex
      exact (hw2_eq f₁ hfg1 _ hr).symm
  have hsum_all : ∀ u ∈ G₂.vertices,
      ((G₂.facesAt u).map w₂).sum = ((G₁.facesAt (φ.symm u)).map w₁).sum := by
    intro u hu
    have h := hsum_filter u hu (fun _ => true)
    simpa only [List.filter_true] using h
  refine ⟨ht2.1, ht2.2.1, ht2.2.2.1, ht2.2.2.2.1, ht2.2.2.2.2.1, w₂, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro f₂ hf₂
    obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hf₂
    rw [hw2_eq f₁ hf₁ f₂ hr, ← FaceRel_length hr]; exact hadm1 f₁ hf₁
  · intro u hu he0
    obtain ⟨hv, hφv⟩ := hpre u hu
    rw [hsum_all u hu]
    have htri := hw.tri_eq pl₁ pl₂ hv; rw [hφv] at htri
    have hquad := hw.quad_eq pl₁ pl₂ hv; rw [hφv] at hquad
    rw [htri, hquad]
    exact hadm2 (φ.symm u) hv (by rw [← hw.except_eq pl₁ pl₂ hv, hφv]; exact he0)
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => n == 3)
    have hvt1 : vertextype G₁ (φ.symm u) = (5, 0, 1) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change excessTCount ≤ (((G₂.facesAt u).filter (fun f => f.vertices.length == 3)).map w₂).sum
    rw [h]; exact hadm3 (φ.symm u) hv hvt1
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => n == 3)
    have hvt1 : vertextype G₁ (φ.symm u) = (2, 0, 1) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change 1734 ≤ (((G₂.facesAt u).filter (fun f => f.vertices.length == 3)).map w₂).sum
    rw [h]; exact hadmTri.1 (φ.symm u) hv hvt1
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => n == 3)
    have hvt1 : vertextype G₁ (φ.symm u) = (4, 0, 1) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change 535 ≤ (((G₂.facesAt u).filter (fun f => f.vertices.length == 3)).map w₂).sum
    rw [h]; exact hadmTri.2 (φ.symm u) hv hvt1
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => decide (n ≤ 4))
    have hvt1 : vertextype G₁ (φ.symm u) = (3, 1, 1) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change 3164 ≤ (((G₂.facesAt u).filter (fun f => decide (f.vertices.length ≤ 4))).map w₂).sum
    rw [h]; exact hadmTQ.1 (φ.symm u) hv hvt1
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => decide (n ≤ 4))
    have hvt1 : vertextype G₁ (φ.symm u) = (2, 2, 1) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change 7667 ≤ (((G₂.facesAt u).filter (fun f => decide (f.vertices.length ≤ 4))).map w₂).sum
    rw [h]; exact hadmTQ.2.1 (φ.symm u) hv hvt1
  · intro u hu hvt
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h := hsum_filter u hu (fun n => decide (n ≤ 4))
    have hvt1 : vertextype G₁ (φ.symm u) = (2, 1, 2) := by
      rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
    change 2664 ≤ (((G₂.facesAt u).filter (fun f => decide (f.vertices.length ≤ 4))).map w₂).sum
    rw [h]; exact hadmTQ.2.2 (φ.symm u) hv hvt1
  · intro u hu
    obtain ⟨hv, hφv⟩ := hpre u hu
    rw [hsum_all u hu]
    have htri := hw.tri_eq pl₁ pl₂ hv; rw [hφv] at htri
    have hquad := hw.quad_eq pl₁ pl₂ hv; rw [hφv] at hquad
    have hp5 : pent G₂ u = pent G₁ (φ.symm u) := by
      have h := PartialIsoWit_filter_len_eq hw pl₁ pl₂ hv (fun n => n == 5)
      rw [hφv] at h; exact h
    have hp6 : hex G₂ u = hex G₁ (φ.symm u) := by
      have h := PartialIsoWit_filter_len_eq hw pl₁ pl₂ hv (fun n => n == 6)
      rw [hφv] at h; exact h
    rw [htri, hquad, hp5, hp6]
    exact hadmTot (φ.symm u) hv
  · have htot_eq : (G₂.faces.map w₂).sum = (G₁.faces.map w₁).sum := by
      rw [KernCert.sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl₂)),
          KernCert.sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl₁))]
      symm
      refine Finset.sum_bij (fun f₁ _ =>
        if h : ∃ f₂ ∈ G₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default) ?_ ?_ ?_ ?_
      · intro f₁ hf₁
        have hex := hw.fwd f₁ (List.mem_toFinset.mp hf₁); rw [dif_pos hex]
        exact List.mem_toFinset.mpr (Classical.choose_spec hex).1
      · intro a ha b hb heq
        have hfa := List.mem_toFinset.mp ha; have hfb := List.mem_toFinset.mp hb
        have hexa := hw.fwd a hfa; have hexb := hw.fwd b hfb
        rw [dif_pos hexa, dif_pos hexb] at heq
        exact FaceRel_unique_left pl₁ hfa hfb (Classical.choose_spec hexa).2 (heq ▸ (Classical.choose_spec hexb).2)
      · intro f₂ hf₂
        have hfg2 := List.mem_toFinset.mp hf₂
        obtain ⟨f₁, hf1, hr⟩ := hw.bwd f₂ hfg2
        refine ⟨f₁, List.mem_toFinset.mpr hf1, ?_⟩
        have hex := hw.fwd f₁ hf1; rw [dif_pos hex]
        obtain ⟨hf2', hr'⟩ := Classical.choose_spec hex
        exact FaceRel_unique_right pl₂ hf2' hfg2 hr' hr
      · intro f₁ hf₁
        have hfg1 := List.mem_toFinset.mp hf₁
        have hex := hw.fwd f₁ hfg1; rw [dif_pos hex]
        exact (hw2_eq f₁ hfg1 _ (Classical.choose_spec hex).2).symm
    rw [htot_eq]; exact hwsum

/-! ### 7. `expandSplitFastS7` Completeness & Unified `checkPackedIsoDagS7_sound` -/

private theorem generatePolygonFastS7Go_subset {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {maxAdd md polySize : Nat} {enumL : List (List Nat × Nat)}
    (hc : c ∈ generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize enumL) :
    ∃ is add, (is, add) ∈ enumL ∧ containsDupEdgeFast m bvs nbrs is = false ∧
      c = subdivFaceFast g f bvs is := by
  induction enumL with
  | nil => simp [generatePolygonFastS7Go] at hc
  | cons pr rest ih =>
    obtain ⟨is, add⟩ := pr
    unfold generatePolygonFastS7Go at hc; dsimp only at hc
    split at hc
    · obtain ⟨is', add', hmem, hdup, heq⟩ := ih hc
      exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup, heq⟩
    · cases hdup : containsDupEdgeFast m bvs nbrs is with
      | true =>
        rw [hdup] at hc; simp only [↓reduceIte] at hc
        obtain ⟨is', add', hmem, hdup', heq⟩ := ih hc
        exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup', heq⟩
      | false =>
        rw [hdup] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
        split at hc
        · obtain ⟨is', add', hmem, hdup', heq⟩ := ih hc
          exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup', heq⟩
        · split at hc
          · split at hc
            · rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨is, add, List.mem_cons_self, hdup, rfl⟩
              · obtain ⟨is', add', hmem, hdup', heq⟩ := ih hc'
                exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup', heq⟩
            · obtain ⟨is', add', hmem, hdup', heq⟩ := ih hc
              exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup', heq⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨is, add, List.mem_cons_self, hdup, rfl⟩
            · obtain ⟨is', add', hmem, hdup', heq⟩ := ih hc'
              exact ⟨is', add', List.mem_cons_of_mem _ hmem, hdup', heq⟩

private theorem expandPolyRangeS7_subset {g c : Graph} {f : Face} {m fsq maxAdd : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2} {lens : List Nat}
    (hc : c ∈ expandPolyRangeS7 g f m fsq maxAdd bvs nbrs bdStats lens) :
    ∃ i ∈ lens, ∃ is add, (is, add) ∈ enumFast56 i m ∧
      containsDupEdgeFast m bvs nbrs is = false ∧ c = subdivFaceFast g f bvs is := by
  induction lens with
  | nil => simp [expandPolyRangeS7] at hc
  | cons i rest ih =>
    unfold expandPolyRangeS7 at hc; dsimp only at hc
    split at hc
    · obtain ⟨j, hj, is, add, hm, hd, heq⟩ := ih hc
      exact ⟨j, List.mem_cons_of_mem _ hj, is, add, hm, hd, heq⟩
    · rcases List.mem_append.mp hc with hc1 | hc2
      · obtain ⟨is, add, hm, hd, heq⟩ := generatePolygonFastS7Go_subset hc1
        exact ⟨i, List.mem_cons_self, is, add, hm, hd, heq⟩
      · obtain ⟨j, hj, is, add, hm, hd, heq⟩ := ih hc2
        exact ⟨j, List.mem_cons_of_mem _ hj, is, add, hm, hd, heq⟩

private theorem mem_generatePolygonFastS7Go {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {maxAdd md polySize : Nat} {enumL : List (List Nat × Nat)} {is : List Nat} {add : Nat}
    (hmem : (is, add) ∈ enumL) (hadd : add ≤ maxAdd)
    (hdup : containsDupEdgeFast m bvs nbrs is = false)
    (hproj : projDegExceedsV2 bdStats md polySize is = false)
    (hc_eq : c = subdivFaceFast g f bvs is)
    (htame : isFinalFaces c.faces = true → isTameFastS7 c = true) :
    c ∈ generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize enumL := by
  induction enumL with
  | nil => cases hmem
  | cons pr rest ih =>
    obtain ⟨is0, add0⟩ := pr
    unfold generatePolygonFastS7Go; dsimp only
    rcases List.mem_cons.mp hmem with hhead | htail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
      have h1 : Nat.blt maxAdd add = false := (natBlt_false_iff _ _).mpr hadd
      rw [h1, hdup, hproj]; simp only [Bool.false_eq_true, ↓reduceIte, ← hc_eq]
      cases hcf : isFinalFaces c.faces with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self
      | true => rw [htame hcf]; simp only [↓reduceIte]; exact List.mem_cons_self
    · have hih := ih htail
      split
      · exact hih
      · split
        · exact hih
        · split
          · exact hih
          · split
            · split
              · exact List.mem_cons_of_mem _ hih
              · exact hih
            · exact List.mem_cons_of_mem _ hih

private theorem mem_expandPolyRangeS7 {g c : Graph} {f : Face} {m fsq maxAdd i : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2} {lens : List Nat}
    (hi : i ∈ lens) (hfsq : fsq + squanderFaceFast i < 15410)
    (hc : c ∈ generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd
      (maxDegOfFsq (fsq + squanderFaceFast i)) i (enumFast56 i m)) :
    c ∈ expandPolyRangeS7 g f m fsq maxAdd bvs nbrs bdStats lens := by
  induction lens with
  | nil => cases hi
  | cons j rest ih =>
    unfold expandPolyRangeS7; dsimp only
    rcases List.mem_cons.mp hi with rfl | htail
    · have hble : Nat.ble 15410 (fsq + squanderFaceFast i) = false := by
        cases h : Nat.ble 15410 (fsq + squanderFaceFast i); rfl; have := Nat.ble_eq.mp h; omega
      rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append.mpr (Or.inl hc)
    · split
      · exact ih htail
      · exact List.mem_append.mpr (Or.inr (ih htail))

theorem expandSplitFastS7_subset_next_plane0 {p maxPoly : Nat} {g c : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv g) (hexp : expandSplitFastS7 p g maxPoly polyDual? = some ch) (hc : c ∈ ch) :
    c ∈ next_plane0 p g := by
  unfold expandSplitFastS7 at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals g).isEmpty with
  | true => rw [hnf] at hexp; simp at hexp
  | false =>
    rw [hnf] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
    split at hexp
    · simp at hexp
    · split at hexp
      · simp only [Option.some.injEq] at hexp; subst hexp; cases hc
      · split at hexp
        · simp only [Option.some.injEq] at hexp; subst hexp; cases hc
        · simp only [Option.some.injEq] at hexp; subst hexp
          set f := minimalFace (nonFinals g)
          set v := minimalVertexFast2 g f
          have hnf_ne : nonFinals g ≠ [] := fun e => by rw [e] at hnf; simp at hnf
          have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
          have hf : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
          have hfin : f.isFinal = false := by
            have h2 := (List.mem_filter.mp hf_nf).2
            cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
          have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
          have hv : v ∈ f.vertices := minimalVertexFast2_mem g hf_ne
          obtain ⟨i, hi_mem, is, add, his_ef, hdup, hc_eq⟩ := expandPolyRangeS7_subset hc
          have hi3 : 3 ≤ i := by simp only [List.mem_range'] at hi_mem; omega
          have hi_ub : i < 4 + p := by
            simp only [List.mem_range'] at hi_mem; unfold maxGon at hi_mem; omega
          rw [enumFast56_eq, List.mem_map] at his_ef
          obtain ⟨is', his', heqp⟩ := his_ef
          obtain ⟨rfl, _⟩ := Prod.mk.inj heqp
          have hd := minGraphProps3 (inv_mgp pl) hf
          have hf2 := minGraphProps2 (inv_mgp pl) hf
          have hlen_is : is'.length = i := enumerator_length2 his' (by omega)
          have hincr : incrIndexList is' is'.length f.vertices.length := by
            have h0 := enumerator_correctness (by omega) (by omega) his'; rwa [← hlen_is] at h0
          have hbounds := (incrIndexList_props hincr).2.2.1
          have hdup_orig : containsDuplicateEdge g f v is' = false :=
            containsDuplicateEdge_eq_false_of_fast hd hv hbounds hdup
          have hndup' : containsDuplicateEdge g f v is' ≠ true := by rw [hdup_orig]; decide
          rw [hc_eq, subdivFaceFast_eq (inv_mgp pl) hf hfin hv (by omega) his' hndup']
          have hgen : subdivFace g f (indexToVertexList f v is') ∈ generatePolygon i v f g := by
            unfold generatePolygon
            simp only [List.mem_map, List.mem_filter]
            exact ⟨indexToVertexList f v is', ⟨is', ⟨his', by simp [hdup_orig]⟩, rfl⟩, rfl⟩
          exact in_next_plane0I hgen hf_nf hv hi3 hi_ub

theorem expandSplitFastS7_complete_plane0 {p maxPoly : Nat} {H G : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv H) (hm : maxFinalLen p H)
    (hexp : expandSplitFastS7 p H maxPoly polyDual? = some ch)
    (hr : RTranCl (next_plane0 p) H G) (hfin : G.final = true) (ht : tameTightS7 G) :
    ∃ C ∈ ch, ∃ G', RTranCl (next_plane0 p) C G' ∧ G'.final = true ∧ PartialIso G' G := by
  unfold expandSplitFastS7 at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals H).isEmpty with
  | true => rw [hnf] at hexp; simp at hexp
  | false =>
    rw [hnf] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
    set f := minimalFace (nonFinals H)
    set v := minimalVertexFast2 H f
    have hnf_ne : nonFinals H ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    have hf_nf : f ∈ nonFinals H := minimal_in_set _ hnf_ne
    have hf : f ∈ H.faces := (List.mem_filter.mp hf_nf).1
    have hfin_f : f.isFinal = false := by
      have h2 := (List.mem_filter.mp hf_nf).2
      cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
    have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
    have hv : v ∈ f.vertices := minimalVertexFast2_mem H hf_ne
    obtain ⟨i, hi3, hi_ub, C, hC_gen, G', hr', hfin', hiso⟩ :=
      peel_any_edge_complete pl hr hfin f hf_nf v hv
    have hstepC : C ∈ next_plane0 p H := in_next_plane0I hC_gen hf_nf hv hi3 hi_ub
    have plC : inv C := inv_inv_next_plane0 H C hstepC pl
    have plG : inv G := rtrancl_inv pl hr
    have plG' : inv G' := rtrancl_inv plC hr'
    have ht' : tameTightS7 G' := PartialIso_tameTightS7 (PartialIso_symm hiso) plG plG' ht
    have ht0' : tame G' := tameTightS7_imp_tame ht'
    have hfsq_lt : faceSquanderLowerBound H + squanderFace i < 15410 := by
      have hlb1 : faceSquanderLowerBound H + squanderFace i ≤ faceSquanderLowerBound C :=
        genPoly_incr_facesquander_lb hC_gen pl hf_nf hv hi3
      have hlb2 : faceSquanderLowerBound C ≤ faceSquanderLowerBound G' :=
        rtrancl_faceSquander_mono plC hr'
      obtain ⟨w, admS7, hwsum⟩ := ht'.2.2.2.2.2
      have hlb3 : faceSquanderLowerBound G' ≤ (G'.faces.map w).sum :=
        faceSquander_le_total_weight hfin' admS7.1.1
      unfold squanderTarget at hwsum; omega
    cases hpb : checkSplitPolyBoundS7 p H f (faceSquanderFast2 H.faces 0) maxPoly polyDual? with
    | false => rw [hpb] at hexp; simp at hexp
    | true =>
      rw [hpb] at hexp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexp
      have hi_le_maxPoly : i ≤ maxPoly := by
        by_contra hgt
        have hlt_mp : maxPoly < i := by omega
        unfold checkSplitPolyBoundS7 at hpb
        have hble_mg : Nat.ble (maxGon p) maxPoly = false := by
          cases h : Nat.ble (maxGon p) maxPoly; rfl
          have := Nat.ble_eq.mp h; unfold maxGon at this; omega
        rw [hble_mg] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
        cases hlt2 : Nat.blt maxPoly 2 with
        | true => rw [hlt2] at hpb; simp at hpb
        | false =>
          rw [hlt2] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
          have hmp2 : 2 ≤ maxPoly := by
            by_contra hc; have := Nat.blt_eq.mpr (show maxPoly < 2 by omega)
            rw [hlt2] at this; cases this
          cases h0b : Nat.ble 15410 (faceSquanderFast2 H.faces 0 + squanderFaceFast (maxPoly + 1)) with
          | true =>
            have hge := Nat.ble_eq.mp h0b
            rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq] at hge
            have hmono : squanderFace (maxPoly + 1) ≤ squanderFace i :=
              squanderFace_mono (by omega) (by omega)
            omega
          | false =>
            rw [h0b] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
            cases hpd : polyDual? with
            | none => rw [hpd] at hpb; simp at hpb
            | some pr =>
              obtain ⟨D, duals⟩ := pr
              rw [hpd] at hpb; dsimp only at hpb
              have hfalse := b2FarkasCheckForPolyS7_sound_plane0 (k0 := maxPoly + 1)
                (D := D) (duals := duals) pl hm hf hfin_f hv (by omega) (by omega)
                hC_gen hstepC hr' hfin' ht'
              rw [hfalse] at hpb; cases hpb
      have hC_gen_mem := hC_gen
      unfold generatePolygon at hC_gen_mem
      simp only [List.mem_map, List.mem_filter] at hC_gen_mem
      obtain ⟨_, ⟨is, ⟨his, hndup_b⟩, rfl⟩, hC_eq⟩ := hC_gen_mem
      have hdup_f : containsDuplicateEdge H f v is = false := by
        cases h : containsDuplicateEdge H f v is
        · rfl
        · rw [h] at hndup_b; simp at hndup_b
      have hndup' : containsDuplicateEdge H f v is ≠ true := by rw [hdup_f]; decide
      have h10G' : 13 ≤ G'.countVertices ∧ G'.countVertices ≤ 15 := of_decide_eq_true ht'.2.1
      have hcv_C_le15 : C.countVertices ≤ 15 :=
        le_trans (rtrancl_countVertices_mono plC hr') h10G'.2
      have hcv_ge : H.countVertices + countAdjDups is ≤ C.countVertices := by
        rw [← hC_eq]; exact countVertices_subdivFace_ge (inv_mgp pl) hf hv (by omega) his
      have hcv_H_le15 : H.countVertices ≤ 15 := by omega
      have hadd_le : countAdjDups is ≤ 15 - H.countVertices := by omega
      have hb15 : Nat.blt 15 H.countVertices = false := by
        cases h : Nat.blt 15 H.countVertices; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb15] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
      have hhi_ge3 : 3 ≤ min maxPoly (maxGon p) := by unfold maxGon; omega
      have hb3 : Nat.blt (min maxPoly (maxGon p)) 3 = false := by
        cases h : Nat.blt (min maxPoly (maxGon p)) 3; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb3] at hexp; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexp
      refine ⟨C, ?_, G', hr', hfin', hiso⟩
      rw [← hexp]
      apply mem_expandPolyRangeS7 (i := i)
      · exact List.mem_range'.mpr ⟨i - 3, by unfold maxGon; omega, by omega⟩
      · rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq]; exact hfsq_lt
      · have his_fast : (is, countAdjDups is) ∈ enumFast56 i f.vertices.length := by
          rw [enumFast56_eq]; exact List.mem_map.mpr ⟨is, his, rfl⟩
        have hdup_fast : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs H (buildBvs f v)) is = false := by
          cases h : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs H (buildBvs f v)) is
          · rfl
          · exfalso
            have hd := minGraphProps3 (inv_mgp pl) hf
            have hf2 := minGraphProps2 (inv_mgp pl) hf
            have hlen_is : is.length = i := enumerator_length2 his (by omega)
            have hincr : incrIndexList is is.length f.vertices.length := by
              have h0 := enumerator_correctness (by omega) (by omega) his; rwa [← hlen_is] at h0
            have hbounds := (incrIndexList_props hincr).2.2.1
            have hdt := containsDupEdgeFast_imp hd hv hbounds h
            rw [hdt] at hdup_f; cases hdup_f
        have hproj_false : projDegExceedsV2 (buildBdStatsV2 H (buildBvs f v))
            (maxDegOfFsq (faceSquanderFast2 H.faces 0 + squanderFaceFast i)) i is = false :=
          projDegExceedsV2_sound_plane0 pl hf hfin_f hv (by omega) his hndup' hC_eq.symm
            hC_gen hstepC hr' hfin' ht0'
        have hsf_fast : C = subdivFaceFast H f (buildBvs f v) is := by
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin_f hv (by omega) his hndup', hC_eq]
        apply mem_generatePolygonFastS7Go his_fast hadd_le hdup_fast hproj_false hsf_fast
        intro hcf
        rw [isFinalFaces_eq_final] at hcf
        have hCG' : G' = C := by
          cases hr' with
          | refl => rfl
          | succs hst _ =>
            unfold next_plane0 at hst
            have hnf_nil : nonFinals C = [] := List.isEmpty_iff.mp hcf
            simp [hnf_nil] at hst
        subst hCG'
        exact isTameFastS7_of plC ht'

/-- Parameterized `S7` safety predicate: every `tameTightS7` final descendant of `g`
is isomorphic to an element of `target`. -/
def SafeS7 (p : Nat) (target : Set (fgraph Nat)) (g : Graph) : Prop :=
  ∀ G, RTranCl (next_plane0 p) g G → G.final = true → tameTightS7 G → inIso G.fgraph target

def CachedSafeS7 (p : Nat) (target : Set (fgraph Nat)) (g : Graph) : Prop :=
  ValidNode p g ∧ SafeS7 p target g

def StackOkS7 (p : Nat) (target : Set (fgraph Nat)) (Q : Prop) : List DagFrame → Prop
  | [] => Q
  | .todo g :: rest => ValidNode p g → SafeS7 p target g ∧ StackOkS7 p target Q rest
  | .commit _ g :: rest => CachedSafeS7 p target g → StackOkS7 p target Q rest

theorem PartialIso_inIso_target {G₁ G₂ : Graph} {target : Set (fgraph Nat)}
    (h : PartialIso G₁ G₂) (h1 : inIso G₁.fgraph target) : inIso G₂.fgraph target := by
  obtain ⟨y, hy, hiso⟩ := h1
  exact ⟨y, hy, iso_fgraph_trans (PartialIso_fgraph_iso (PartialIso_symm h)) hiso⟩

theorem SafeS7_of_PartialIso {p : Nat} {target : Set (fgraph Nat)} {g₁ g₂ : Graph}
    (pl₁ : inv g₁) (pl₂ : inv g₂) (hiso : PartialIso g₁ g₂) (hs₂ : SafeS7 p target g₂) :
    SafeS7 p target g₁ := by
  intro G₁ hr₁ hfin₁ ht₁
  obtain ⟨G₂, hr₂, hisoG⟩ := PartialIso_rtrancl_next_plane0 pl₁ pl₂ hiso hr₁
  have hfin₂ : G₂.final = true := (PartialIso_final hisoG).symm.trans hfin₁
  have plG₁ := rtrancl_inv pl₁ hr₁
  have plG₂ := rtrancl_inv pl₂ hr₂
  have ht₂ : tameTightS7 G₂ := PartialIso_tameTightS7 hisoG plG₁ plG₂ ht₁
  exact PartialIso_inIso_target (PartialIso_symm hisoG) (hs₂ G₂ hr₂ hfin₂ ht₂)

theorem SafeS7_of_expandSplitFastS7 {p maxPoly : Nat} {target : Set (fgraph Nat)} {H : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (hv : ValidNode p H)
    (hexp : expandSplitFastS7 p H maxPoly polyDual? = some ch)
    (hch : ∀ c ∈ ch, SafeS7 p target c) : SafeS7 p target H := by
  intro G hr hfin ht
  obtain ⟨C, hC_mem, G', hr', hfin', hiso⟩ :=
    expandSplitFastS7_complete_plane0 hv.1 hv.2 hexp hr hfin ht
  have plC : inv C := inv_inv_next_plane0 H C (expandSplitFastS7_subset_next_plane0 hv.1 hexp hC_mem) hv.1
  have plG : inv G := rtrancl_inv hv.1 hr
  have plG' : inv G' := rtrancl_inv plC hr'
  have ht' : tameTightS7 G' := PartialIso_tameTightS7 (PartialIso_symm hiso) plG plG' ht
  exact PartialIso_inIso_target hiso (hch C hC_mem G' hr' hfin' ht')

private theorem StackOkS7_map_todo_append {p : Nat} {target : Set (fgraph Nat)} {Q : Prop}
    {cs : List Graph} {rest : List DagFrame}
    (hvalid : ∀ c ∈ cs, ValidNode p c)
    (hok : StackOkS7 p target Q (cs.map DagFrame.todo ++ rest)) :
    (∀ c ∈ cs, SafeS7 p target c) ∧ StackOkS7 p target Q rest := by
  induction cs with
  | nil => exact ⟨fun _ hc => (nomatch hc), hok⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, StackOkS7] at hok
    obtain ⟨hc_safe, hrest_ok⟩ := hok (hvalid c List.mem_cons_self)
    obtain ⟨hcs_safe, htail_ok⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hrest_ok
    refine ⟨fun x hx => ?_, htail_ok⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc_safe
    · exact hcs_safe x hx

theorem checkProdIsoDagChunkS7_sound {p : Nat} {target : Set (fgraph Nat)} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ target)
    (cs : List ProdIsoDagStepV2) :
    ∀ (st st' : List DagFrame) (tbl tbl' : CertMap) (Q : Prop),
      checkProdIsoDagChunkS7 p arch cs (st, tbl) = some (st', tbl') →
      tbl.All (CachedSafeS7 p target) →
      (tbl'.All (CachedSafeS7 p target) → StackOkS7 p target Q st') →
      StackOkS7 p target Q st := by
  induction cs with
  | nil =>
    intro st st' tbl tbl' Q hchk htbl hcont
    simp only [checkProdIsoDagChunkS7, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    exact hcont htbl
  | cons c cs ih =>
    intro st st' tbl tbl' Q hchk htbl hcont
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunkS7] at hchk
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hb : pruneB1S7 g with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (pruneB1S7_sound_plane0 hvg.1 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Greedy =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hb : b2FarkasCheckS7 p g 1 (greedyB2Duals p g) with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheckS7_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Single v =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hb : b2SingleFastS7 p g v with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2SingleFastS7_sound hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Pair u v =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hb : b2PairFastS7 p g u v with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2PairFastS7_sound hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2 D duals =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hb : b2FarkasCheckS7 p g D duals with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheckS7_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | final idx perm fm mir =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hgf : isFinalFaces g.faces with
          | false => simp [hgf] at hchk
          | true =>
            simp only [hgf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            cases hget : listGetOpt arch idx with
            | none => rw [hget] at hchk; simp at hchk
            | some a =>
              rw [hget] at hchk
              cases hiso : checkIsoWitnessFast (g.faces.map Face.vertices) a perm fm mir with
              | false => simp [hiso] at hchk
              | true =>
                simp only [hiso, ↓reduceIte] at hchk
                intro hvg
                refine ⟨fun G hr _ _ => ?_, ih rest st' tbl tbl' Q hchk htbl hcont⟩
                have hgf' : g.final = true := by rwa [← isFinalFaces_eq_final]
                have hGg : G = g := by
                  cases hr with
                  | refl => rfl
                  | succs hst _ =>
                    unfold next_plane0 at hst
                    have hnf_nil : nonFinals g = [] := List.isEmpty_iff.mp hgf'
                    simp [hnf_nil] at hst
                subst hGg
                exact ⟨a, harch a (listGetOpt_mem hget), checkIsoWitnessFast_sound hiso⟩
        | isoMerge targetSlot perm fm mir =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hget : tbl.get targetSlot with
          | none => rw [hget] at hchk; simp at hchk
          | some targetG =>
            rw [hget] at hchk
            cases hiso : checkPartialIsoWitnessFast g targetG perm fm mir with
            | false => simp [hiso] at hchk
            | true =>
              simp only [hiso, ↓reduceIte] at hchk
              have htarget : CachedSafeS7 p target targetG := CertMap.get_all htbl hget
              have hpiso : PartialIso g targetG := checkPartialIsoWitnessFast_sound hiso
              intro hvg
              exact ⟨SafeS7_of_PartialIso hvg.1 htarget.1.1 hpiso htarget.2,
                ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | split maxPoly polyDual? =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hexp : expandSplitFastS7 p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ rest) st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hrest_ok⟩ :=
              StackOkS7_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFastS7_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            exact ⟨SafeS7_of_expandSplitFastS7 hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc)), hrest_ok⟩
        | splitCache slot maxPoly polyDual? =>
          simp only [checkProdIsoDagChunkS7] at hchk
          cases hexp : expandSplitFastS7 p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ (DagFrame.commit slot g :: rest))
              st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hcommit_ok⟩ :=
              StackOkS7_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFastS7_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            have hg_safe : SafeS7 p target g :=
              SafeS7_of_expandSplitFastS7 hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc))
            exact ⟨hg_safe, hcommit_ok ⟨hvg, hg_safe⟩⟩
        | commit | invalid => simp [checkProdIsoDagChunkS7] at hchk
      | commit slot g =>
        cases c with
        | commit =>
          simp only [checkProdIsoDagChunkS7] at hchk
          intro hcached
          exact ih rest st' (tbl.set slot g) tbl' Q hchk (CertMap.set_all htbl hcached) hcont
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _
        | final _ _ _ _ | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ | invalid =>
          simp [checkProdIsoDagChunkS7] at hchk

theorem checkPackedIsoDagS7_sound {p : Nat} {target : Set (fgraph Nat)} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {root : Graph} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ target)
    (hseed : ∀ e ∈ seedEntries, CachedSafeS7 p target (unpackGraph e.2))
    (hvalid : ValidNode p root)
    (hchk : checkPackedIsoDagS7 p arch seedEntries root ps = true) :
    SafeS7 p target root := by
  unfold checkPackedIsoDagS7 at hchk
  rw [checkPackedIsoDagChunkS7_eq_decode] at hchk
  cases hres : checkProdIsoDagChunkS7 p arch (decodeIsoStepsV2 ps)
      ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | none => rw [hres] at hchk; simp at hchk
  | some pair =>
    obtain ⟨st', tbl'⟩ := pair
    cases st' with
    | cons _ _ => rw [hres] at hchk; simp at hchk
    | nil =>
      exact (checkProdIsoDagChunkS7_sound harch (decodeIsoStepsV2 ps) [DagFrame.todo root] []
        (certMapOfPackedList seedEntries) tbl' True hres
        (certMapOfPackedList_all seedEntries hseed) (fun _ => trivial) hvalid).1

theorem cached_safe_of_packed_isodag_s7 {p : Nat} {target : Set (fgraph Nat)}
    {arch : List (fgraph Nat)} {seedEntries : List (Nat × PackedGraph)} {pg : PackedGraph}
    {path : List (Nat × Nat)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ target)
    (hseed : ∀ e ∈ seedEntries, CachedSafeS7 p target (unpackGraph e.2))
    (hpath : checkRootPathV2 p path (unpackGraph pg) = true)
    (hchk : checkPackedIsoDagS7 p arch seedEntries (unpackGraph pg) ps = true) :
    CachedSafeS7 p target (unpackGraph pg) :=
  let hv := validNode_of_rootPathV2 hpath
  ⟨hv, checkPackedIsoDagS7_sound harch hseed hv hchk⟩

theorem same_p_tame_tight_of_safe {p : Nat} {target : Set (fgraph Nat)}
    (hs : SafeS7 p target (Seed p)) :
    ∀ g, TameEnumP p g → tameTightS7 g → inIso g.fgraph target := by
  intro g ⟨hr_tame, hfin⟩ ht
  exact hs g (rtrancl_next_tame_to_plane0 inv_Seed hr_tame) hfin ht

theorem same_p_tame_tight_of_packed_isodag_s7 {p : Nat} {target : Set (fgraph Nat)}
    {arch : List (fgraph Nat)} {seedEntries : List (Nat × PackedGraph)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ target)
    (hseed : ∀ e ∈ seedEntries, CachedSafeS7 p target (unpackGraph e.2))
    (hchk : checkPackedIsoDagS7 p arch seedEntries (Seed p) ps = true) :
    ∀ g, TameEnumP p g → tameTightS7 g → inIso g.fgraph target :=
  same_p_tame_tight_of_safe (checkPackedIsoDagS7_sound harch hseed (ValidNode_Seed p) hchk)

end Kepler.Graphs.TameTight
