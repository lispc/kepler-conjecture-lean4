/-
Kepler.Nli.Engines.RestCompact.DagSound — Mathlib-side Fold Soundness for
`mkRestGamma4Nodes` and `mkRestDerivNodes` (ALL 6 axes `0..5`).

Proves:
1. `restPreludeNodes_vocab`, `fold_restPreludeNodes` (handling both `needSqrt = true` & `false`).
2. `mkRestGamma4Nodes_vocab`, `fold_mkRestGamma4Nodes` → `restGamma4Target cfg x`.
3. `mkRestDerivNodes_vocab`, `fold_mkRestDerivNodes` → `restDerivTarget axis cfg x`
   for EVERY `axis : Fin 6`, reusing `fold_restDx4Block`, `fold_restDihFromDx4Block`,
   and `fold_restUpsBlock`, discharging Möbius shifts unconditionally from `InvPosCond`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.RestCompact.Gamma3fSound
import Kepler.Nli.Engines.OxCompact.Y4Mono

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.OxIslandBridge
open Kepler.Nli.Engines.OxCompact (qrToQ FoldI evalOxFun evalOxFunI gchi0R gchi1R
  fold_append idxGetG_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq
  fold_append_chain sumX deltaXY mk2 mkc mks mk7 dXPartY dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.LpCompact (opaque_fn)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Targets (`restGamma4Target` & `restDerivTarget`) -/

/-- Weight coefficient `c_k(x) = -(gR * w_k(x k)) + [cB if k = 0]`. -/
noncomputable def restDerivCoef (cfg : RestFormulaCfg) (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let wk : ℝ :=
    if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-gR)
    else (4 * mm1 / Real.pi) * (-gR)
  if k = 0 then wk + (qrToQ cfg.cB : ℝ) else wk

/-- Exact real target of `mkRestGamma4Nodes cfg sig sqrts`. -/
noncomputable def restGamma4Target (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let sD := Real.sqrt (deltaXY x)
  sD * (gR / 12) + (8 * mm1) * gR
    + dihYPerm 0 x * restDerivCoef cfg 0 x
    + dihYPerm 1 x * restDerivCoef cfg 1 x
    + dihYPerm 2 x * restDerivCoef cfg 2 x
    + dihYPerm 3 x * restDerivCoef cfg 3 x
    + dihYPerm 4 x * restDerivCoef cfg 4 x
    + dihYPerm 5 x * restDerivCoef cfg 5 x
    + (if cfg.hasBump then
        ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
         (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ)
      else 0)
    + (qrToQ cfg.cC : ℝ)

def fin6Of (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩

/-- Exact real target `sqrt(Delta) * ∂F/∂y_axis` of `mkRestDerivNodes axis cfg dihShift sqrts`
for ALL 6 axes `axis : Fin 6`! -/
noncomputable def restDerivTarget (axis : Fin 6) (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
  let fOpp := fin6Of opp
  let fA1 := fin6Of a1; let fA2 := fin6Of a2
  let fB1 := fin6Of b1; let fB2 := fin6Of b2
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k
  let upsA := upsX (x axis * x axis) (x fA1 * x fA1) (x fA2 * x fA2)
  let upsB := upsX (x axis * x axis) (x fB1 * x fB1) (x fB2 * x fB2)
  let alg :=
    x axis * dXPartY axis.val x * (gR / 12)
    + diffC fOpp * x fOpp * 2
    - (diffC fA1 * x fA1 * dXPartY da1 x + diffC fA2 * x fA2 * dXPartY da2 x) * upsA⁻¹ * 2
    - (diffC fB1 * x fB1 * dXPartY db1 x + diffC fB2 * x fB2 * dXPartY db2 x) * upsB⁻¹ * 2
  let dihTerm :=
    if cfg.lmMask axis then
      Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R * (-gR))
    else 0
  let bumpTerm :=
    if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
      let coef : ℝ := if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ)
      Real.sqrt (deltaXY x) * ((x axis * (1 / 2) - 63 / 50) * coef)
    else 0
  alg + dihTerm + bumpTerm

/-! ## 2. Prelude Vocabulary & Fold (`restPreludeNodes`) -/

theorem restPreludeNodes_vocab (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ restPreludeNodes needSqrt s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold restPreludeNodes at hnd
  simp only [List.mem_append] at hnd
  rcases hnd with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])
  · cases needSqrt
    · simp only [Bool.not_false, ↓reduceIte, List.mem_replicate] at h
      rcases h with ⟨_, rfl⟩; left; decide
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])
  · cases needSqrt <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])

/-- Fold soundness of `restPreludeNodes needSqrt s0 s1 s2 s3`: produces `acc0` of length 50
with exact entries for `y_i`, `x_i`, constants `0..4`, tag-7 constants, `S`, `sqrt(Delta)`, `2*sqrt(Delta)`. -/
theorem fold_restPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (acc0 : List ((Fin 6 → ℝ) → ℝ)) (fS fsD f2sD : (Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (restPreludeNodes needSqrt s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 50 ∧
      (∀ i : Fin 6, idxGetG acc0 i.val = some (fun x => x i)) ∧
      (∀ i : Fin 6, idxGetG acc0 (6 + i.val) = some (fun x => x i * x i)) ∧
      idxGetG acc0 12 = some (fun _ => (0 : ℝ)) ∧
      idxGetG acc0 13 = some (fun _ => (1 : ℝ)) ∧
      idxGetG acc0 14 = some (fun _ => (2 : ℝ)) ∧
      idxGetG acc0 15 = some (fun _ => (3 : ℝ)) ∧
      idxGetG acc0 16 = some (fun _ => (4 : ℝ)) ∧
      idxGetG acc0 17 = some (fun _ => Real.pi / 2) ∧
      idxGetG acc0 18 = some (fun _ => Real.pi / 4) ∧
      idxGetG acc0 19 = some (fun _ => 8 * mm1) ∧
      idxGetG acc0 20 = some (fun _ => 4 * mm1 / Real.pi) ∧
      idxGetG acc0 21 = some (fun _ => gchi0R) ∧
      idxGetG acc0 22 = some (fun _ => gchi1R) ∧
      idxGetG acc0 27 = some fS ∧
      idxGetG acc0 48 = some fsD ∧
      idxGetG acc0 49 = some f2sD ∧
      (∀ x, fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5) ∧
      (needSqrt = true → ∀ x, fsD x = Real.sqrt (deltaXY x) ∧ f2sD x = Real.sqrt (deltaXY x) * 2) := by
  let yf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i
  let xf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i * x i
  obtain ⟨n23, h23⟩ := opaque_fn (fun x => xf 0 x + xf 1 x)
  obtain ⟨n24, h24⟩ := opaque_fn (fun x => n23 x + xf 2 x)
  obtain ⟨n25, h25⟩ := opaque_fn (fun x => xf 3 x + xf 4 x)
  obtain ⟨n26, h26⟩ := opaque_fn (fun x => n25 x + xf 5 x)
  obtain ⟨n27, h27⟩ := opaque_fn (fun x => n24 x + n26 x)
  set headAcc : List ((Fin 6 → ℝ) → ℝ) :=
    [n27, n26, n25, n24, n23,
     fun _ => gchi1R, fun _ => gchi0R, fun _ => 4 * mm1 / Real.pi, fun _ => 8 * mm1,
     fun _ => Real.pi / 4, fun _ => Real.pi / 2,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => (0 : ℝ),
     xf 5, xf 4, xf 3, xf 2, xf 1, xf 0,
     yf 5, yf 4, yf 3, yf 2, yf 1, yf 0]
  have c0 : ((tQR ⟨0, 0⟩).toQ : ℝ) = 0 := by unfold tQR QR.toQ; norm_num
  have c1 : ((tQR ⟨1, 0⟩).toQ : ℝ) = 1 := by unfold tQR QR.toQ; norm_num
  have c2 : ((tQR ⟨2, 0⟩).toQ : ℝ) = 2 := by unfold tQR QR.toQ; norm_num
  have c3 : ((tQR ⟨3, 0⟩).toQ : ℝ) = 3 := by unfold tQR QR.toQ; norm_num
  have c4 : ((tQR ⟨4, 0⟩).toQ : ℝ) = 4 := by unfold tQR QR.toQ; norm_num
  have hhead : FoldI evalOxFunI
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
       mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
       mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
       mk2 2 6 7, mk2 2 23 8, mk2 2 9 10, mk2 2 25 11, mk2 2 24 26] [] = some headAcc := by
    simp only [FoldI, evalOxFunI, evalOxFun, tNNode, mk2, mkc, mk7, idxGetG, nthOptG,
      List.length_cons, List.length_nil, c0, c1, c2, c3, c4, yf, xf, h23, h24, h25, h26, h27, headAcc]
    rfl
  have hheadLen : headAcc.length = 28 := rfl
  have hS : ∀ x, n27 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 := by
    intro x; simp only [h27, h26, h25, h24, h23, xf]; ring
  cases needSqrt
  · -- `needSqrt = false`: 20 zero constants + 0 + 0*2
    set z20 : List ((Fin 6 → ℝ) → ℝ) := List.replicate 20 (fun _ => (0 : ℝ))
    have hz20 : FoldI evalOxFunI (List.replicate 20 (mkc ⟨0, 0⟩)) headAcc = some (z20 ++ headAcc) := by
      have hrep : ∀ k (acc : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalOxFunI (List.replicate k (mkc ⟨0, 0⟩)) acc =
            some (List.replicate k (fun _ => (0 : ℝ)) ++ acc) := by
        intro k
        induction k with
        | zero => intro acc; rfl
        | succ k ih =>
          intro acc
          rw [List.replicate_succ, FoldI,
            show evalOxFunI acc (mkc ⟨0, 0⟩) = some (fun _ => (0 : ℝ)) by
              simp only [evalOxFunI, evalOxFun, tNNode, mkc, c0]]
          dsimp only; rw [ih]; simp [List.replicate_succ']
      exact hrep 20 headAcc
    obtain ⟨n48, h48⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (0 : ℝ))
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n48 x * (2 : ℝ))
    set acc0 := [n49, n48] ++ (z20 ++ headAcc)
    have htail : FoldI evalOxFunI [mkc ⟨0, 0⟩, mk2 4 48 14] (z20 ++ headAcc) = some acc0 := by
      have s48 : evalOxFunI (z20 ++ headAcc) (mkc ⟨0, 0⟩) = some n48 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mkc, c0, h48]
      have s49 : evalOxFunI ([n48] ++ (z20 ++ headAcc)) (mk2 4 48 14) = some n49 := by
        have hl : (z20 ++ headAcc).length = 48 := by simp [z20, hheadLen]
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show (48 : Nat) = (z20 ++ headAcc).length + [].length from by rw [hl]; rfl,
            get_head_ox n48 [] (z20 ++ headAcc),
            idxGetG_append [n48] (z20 ++ headAcc) 14 (by omega),
            idxGetG_append z20 headAcc 14 (by omega), h49]; rfl
      exact fold_cons_eq s48 (fold_cons_eq s49 rfl)
    have hfull : FoldI evalOxFunI (restPreludeNodes false s0 s1 s2 s3) [] = some acc0 := by
      unfold restPreludeNodes; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact fold_append_chain (fold_append_chain hhead hz20) htail
    have goH : ∀ idx < 28, idxGetG acc0 idx = idxGetG headAcc idx := fun idx hi => by
      rw [show acc0 = ([n49, n48] ++ z20) ++ headAcc by simp [acc0, List.append_assoc]]
      exact idxGetG_append _ headAcc idx (by omega)
    refine ⟨acc0, n27, n48, n49, hfull, by simp [acc0, z20, hheadLen],
      fun i => by rw [goH i.val (by omega)]; fin_cases i <;> rfl,
      fun i => by rw [goH (6 + i.val) (by omega)]; fin_cases i <;> rfl,
      by rw [goH 12 (by decide)]; rfl, by rw [goH 13 (by decide)]; rfl,
      by rw [goH 14 (by decide)]; rfl, by rw [goH 15 (by decide)]; rfl,
      by rw [goH 16 (by decide)]; rfl, by rw [goH 17 (by decide)]; rfl,
      by rw [goH 18 (by decide)]; rfl, by rw [goH 19 (by decide)]; rfl,
      by rw [goH 20 (by decide)]; rfl, by rw [goH 21 (by decide)]; rfl,
      by rw [goH 22 (by decide)]; rfl, by rw [goH 27 (by decide)]; rfl,
      ?_, ?_, hS, fun h => by cases h⟩
    · rw [show (48 : Nat) = (z20 ++ headAcc).length + [].length from by simp [z20, hheadLen]]
      exact get_in_m_ox [n49] [] (z20 ++ headAcc) n48
    · rw [show (49 : Nat) = (z20 ++ headAcc).length + [n48].length from by simp [z20, hheadLen]]
      exact get_head_ox n49 [n48] (z20 ++ headAcc)
  · -- `needSqrt = true`: full Euler Delta + sqrt(Delta) + 2*sqrt(Delta)
    obtain ⟨n28, h28⟩ := opaque_fn (fun x => xf 1 x + xf 2 x)
    obtain ⟨n29, h29⟩ := opaque_fn (fun x => n28 x - xf 3 x)
    obtain ⟨n30, h30⟩ := opaque_fn (fun x => xf 0 x + xf 2 x)
    obtain ⟨n31, h31⟩ := opaque_fn (fun x => n30 x - xf 4 x)
    obtain ⟨n32, h32⟩ := opaque_fn (fun x => n23 x - xf 5 x)
    obtain ⟨n33, h33⟩ := opaque_fn (fun x => xf 0 x * (4 : ℝ))
    obtain ⟨n34, h34⟩ := opaque_fn (fun x => xf 1 x * xf 2 x)
    obtain ⟨n35, h35⟩ := opaque_fn (fun x => n33 x * n34 x)
    obtain ⟨n36, h36⟩ := opaque_fn (fun x => n29 x * n29 x)
    obtain ⟨n37, h37⟩ := opaque_fn (fun x => xf 0 x * n36 x)
    obtain ⟨n38, h38⟩ := opaque_fn (fun x => n35 x - n37 x)
    obtain ⟨n39, h39⟩ := opaque_fn (fun x => n31 x * n31 x)
    obtain ⟨n40, h40⟩ := opaque_fn (fun x => xf 1 x * n39 x)
    obtain ⟨n41, h41⟩ := opaque_fn (fun x => n38 x - n40 x)
    obtain ⟨n42, h42⟩ := opaque_fn (fun x => n32 x * n32 x)
    obtain ⟨n43, h43⟩ := opaque_fn (fun x => xf 2 x * n42 x)
    obtain ⟨n44, h44⟩ := opaque_fn (fun x => n41 x - n43 x)
    obtain ⟨n45, h45⟩ := opaque_fn (fun x => n29 x * n31 x)
    obtain ⟨n46, h46⟩ := opaque_fn (fun x => n45 x * n32 x)
    obtain ⟨n47, h47⟩ := opaque_fn (fun x => n44 x + n46 x)
    obtain ⟨n48, h48⟩ := opaque_fn (fun x => Real.sqrt (n47 x))
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n48 x * (2 : ℝ))
    set mDel : List ((Fin 6 → ℝ) → ℝ) :=
      [n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28]
    set acc0 := [n49, n48] ++ (mDel ++ headAcc)
    have hdel_fold : FoldI evalOxFunI
        [mk2 2 7 8, mk2 3 28 9, mk2 2 6 8, mk2 3 30 10, mk2 3 23 11,
         mk2 4 6 16, mk2 4 7 8, mk2 4 33 34, mk2 4 29 29, mk2 4 6 36,
         mk2 3 35 37, mk2 4 31 31, mk2 4 7 39, mk2 3 38 40, mk2 4 32 32,
         mk2 4 8 42, mk2 3 41 43, mk2 4 29 31, mk2 4 45 32, mk2 2 44 46] headAcc =
        some (mDel ++ headAcc) := by
      have step1 := fun {nd : OxI.NNode 6} {a : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ} {ns : List (OxI.NNode 6)} {out}
        (hs : evalOxFunI a nd = some v) (hr : FoldI evalOxFunI ns (v :: a) = some out) => fold_cons_eq hs hr
      refine step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h28.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h29.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h30.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h31.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h32.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h33.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h34.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h35.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h36.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h37.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h38.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h39.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h40.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h41.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h42.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h43.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h44.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h45.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h46.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, tNNode, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h47.symm)
          rfl)))))))))))))))))))
    have htail : FoldI evalOxFunI [mks 47 s0 s1 s2 s3, mk2 4 48 14] (mDel ++ headAcc) = some acc0 := by
      have hl : (mDel ++ headAcc).length = 48 := rfl
      have s48 : evalOxFunI (mDel ++ headAcc) (mks 47 s0 s1 s2 s3) = some n48 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mks]
        rw [show (47 : Nat) = headAcc.length + [n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28].length from rfl,
            get_head_ox n47 _ headAcc, h48]
      have s49 : evalOxFunI ([n48] ++ (mDel ++ headAcc)) (mk2 4 48 14) = some n49 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show (48 : Nat) = (mDel ++ headAcc).length + [].length from by rw [hl]; rfl,
            get_head_ox n48 [] (mDel ++ headAcc),
            idxGetG_append [n48] (mDel ++ headAcc) 14 (by omega),
            idxGetG_append mDel headAcc 14 (by omega), h49]; rfl
      exact fold_cons_eq s48 (fold_cons_eq s49 rfl)
    have hfull : FoldI evalOxFunI (restPreludeNodes true s0 s1 s2 s3) [] = some acc0 := by
      unfold restPreludeNodes; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact fold_append_chain (fold_append_chain hhead hdel_fold) htail
    have goH : ∀ idx < 28, idxGetG acc0 idx = idxGetG headAcc idx := fun idx hi => by
      rw [show acc0 = ([n49, n48] ++ mDel) ++ headAcc by simp [acc0, List.append_assoc]]
      exact idxGetG_append _ headAcc idx (by omega)
    have hD_eq : ∀ x, n47 x = deltaXY x := by
      intro x
      simp only [h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, h35, h34, h33,
        h32, h31, h30, h29, h28, h23, xf]
      unfold deltaXY deltaX; ring
    refine ⟨acc0, n27, n48, n49, hfull, rfl,
      fun i => by rw [goH i.val (by omega)]; fin_cases i <;> rfl,
      fun i => by rw [goH (6 + i.val) (by omega)]; fin_cases i <;> rfl,
      by rw [goH 12 (by decide)]; rfl, by rw [goH 13 (by decide)]; rfl,
      by rw [goH 14 (by decide)]; rfl, by rw [goH 15 (by decide)]; rfl,
      by rw [goH 16 (by decide)]; rfl, by rw [goH 17 (by decide)]; rfl,
      by rw [goH 18 (by decide)]; rfl, by rw [goH 19 (by decide)]; rfl,
      by rw [goH 20 (by decide)]; rfl, by rw [goH 21 (by decide)]; rfl,
      by rw [goH 22 (by decide)]; rfl, by rw [goH 27 (by decide)]; rfl,
      ?_, ?_, hS, fun _ x => ⟨by simp only [h48, hD_eq], by simp only [h49, h48, hD_eq]⟩⟩
    · rw [show (48 : Nat) = (mDel ++ headAcc).length + [].length from rfl]
      exact get_in_m_ox [n49] [] (mDel ++ headAcc) n48
    · rw [show (49 : Nat) = (mDel ++ headAcc).length + [n48].length from rfl]
      exact get_head_ox n49 [n48] (mDel ++ headAcc)

/-! ## 3. `mkRestGamma4Nodes` Vocabulary & Fold Soundness -/

private theorem fst_ite_vocab {α : Type} {c : Bool} {l1 l2 : List (OxI.NNode 6)} {a1 a2 : α}
    (h1 : ∀ nd ∈ l1, nd.op ≤ 7 ∨ nd.op = 11) (h2 : ∀ nd ∈ l2, nd.op ≤ 7 ∨ nd.op = 11) :
    ∀ nd ∈ (if c = true then (l1, a1) else (l2, a2)).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  cases c <;> assumption

private def g4OneDih (sig k base : Nat) : List (OxI.NNode 6) × Nat :=
  let (i1, i2, i3, i4, i5, i6) := restDihPerm k
  let dxB := restDx4Block (6 + i1) (6 + i2) (6 + i3) (6 + i4) (6 + i5) (6 + i6) 27 14 15 base
  let dxIdx := base + 8
  let sm := (sig / (Nat.pow 4 k)) % 4
  let dB := restDihFromDx4Block i1 dxIdx 49 12 13 17 18 sm (base + 9)
  (dxB ++ dB, base + 9 + dB.length - 1)

private def g4AddDihTerm (cfg : RestFormulaCfg) (idxNegG : Nat) (k : Fin 6)
    (dIdx accIdx base : Nat) : List (OxI.NNode 6) × Nat :=
  let wBlk : List (OxI.NNode 6) :=
    if !cfg.lmMask k then
      [mk2 4 20 idxNegG]
    else
      [mk2 4 k.val 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
  let wIdx0 := base + wBlk.length - 1
  let bB := base + wBlk.length
  let (bBlk, wIdx) : List (OxI.NNode 6) × Nat :=
    if k.val == 0 && cfg.cB.n != 0 then
      ([mkc cfg.cB, mk2 2 wIdx0 bB], bB + 1)
    else
      ([], wIdx0)
  let bM := bB + bBlk.length
  let mBlk : List (OxI.NNode 6) := [mk2 4 dIdx wIdx, mk2 2 accIdx bM]
  (wBlk ++ bBlk ++ mBlk, bM + 1)

private theorem g4AddDihTerm_vocab (cfg : RestFormulaCfg) (idxNegG : Nat) (k : Fin 6)
    (dIdx accIdx base : Nat) :
    ∀ nd ∈ (g4AddDihTerm cfg idxNegG k dIdx accIdx base).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold g4AddDihTerm
  refine vocab_app (vocab_app ?_ ?_) ?_
  · intro nd h; cases hlm : cfg.lmMask k <;> simp only [hlm, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; left; simp [mk2]
    · rcases h with rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h; cases hb : (k.val == 0 && cfg.cB.n != 0) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (left; simp [mk2])

theorem mkRestGamma4Nodes_vocab (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkRestGamma4Nodes cfg sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestGamma4Nodes
  refine vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
    (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact restPreludeNodes_vocab _ _ _ _ _
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])
  · exact g4AddDihTerm_vocab cfg _ 0 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 1 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 2 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 3 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 4 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 5 _ _ _
  · exact fst_ite_vocab (fun _ h => nomatch h) (fun nd h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc]))
  · intro nd h; cases hc : (cfg.cC.n == 0) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
    · cases h

private theorem fold_g4_oneDih (acc : List ((Fin 6 → ℝ) → ℝ))
    {k sm : Nat} {fS f2SD : (Fin 6 → ℝ) → ℝ}
    (hy : ∀ i : Fin 6, idxGetG acc i.val = some (fun x => x i))
    (hx : ∀ i : Fin 6, idxGetG acc (6 + i.val) = some (fun x => x i * x i))
    (hS : idxGetG acc 27 = some fS)
    (hc0 : idxGetG acc 12 = some (fun _ => (0 : ℝ)))
    (hc1 : idxGetG acc 13 = some (fun _ => (1 : ℝ)))
    (hc2 : idxGetG acc 14 = some (fun _ => (2 : ℝ)))
    (hc3 : idxGetG acc 15 = some (fun _ => (3 : ℝ)))
    (hPi2 : idxGetG acc 17 = some (fun _ => Real.pi / 2))
    (hPi4 : idxGetG acc 18 = some (fun _ => Real.pi / 4))
    (h2SD : idxGetG acc 49 = some f2SD)
    (hlen : 50 ≤ acc.length) :
    ∃ (fd : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      let (i1, i2, i3, i4, i5, i6) := restDihPerm k
      let dxB := restDx4Block (6 + i1) (6 + i2) (6 + i3) (6 + i4) (6 + i5) (6 + i6) 27 14 15 acc.length
      let dB := restDihFromDx4Block i1 (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9)
      FoldI evalOxFunI (dxB ++ dB) acc = some (fd :: more ++ acc) ∧
      (fd :: more).length = (dxB ++ dB).length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 →
        f2SD x = Real.sqrt (deltaXY x) * 2 →
        (∀ nd ∈ dxB ++ dB, nd.op = 5 →
          ∀ f, idxGetG (tail ++ (fd :: more ++ acc)) nd.a = some f → 0 < f x) →
        fd x = dihYPerm k x) := by
  have helper : ∀ (j1 j2 j3 j4 j5 j6 : Fin 6),
      ∃ (fd : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        let dxB := restDx4Block (6 + j1.val) (6 + j2.val) (6 + j3.val) (6 + j4.val) (6 + j5.val) (6 + j6.val) 27 14 15 acc.length
        let dB := restDihFromDx4Block j1.val (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9)
        FoldI evalOxFunI (dxB ++ dB) acc = some (fd :: more ++ acc) ∧
        (fd :: more).length = (dxB ++ dB).length ∧
        (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
          fS x = x j1 * x j1 + x j2 * x j2 + x j3 * x j3 + x j4 * x j4 + x j5 * x j5 + x j6 * x j6 →
          (∀ nd ∈ dxB ++ dB, nd.op = 5 →
            ∀ f, idxGetG (tail ++ (fd :: more ++ acc)) nd.a = some f → 0 < f x) →
          fd x = Real.pi / 2 + Real.arctan (-(deltaX4 (x j1 * x j1) (x j2 * x j2) (x j3 * x j3)
            (x j4 * x j4) (x j5 * x j5) (x j6 * x j6)) * (x j1 * f2SD x)⁻¹)) := by
    intro j1 j2 j3 j4 j5 j6
    obtain ⟨fdx, mdx, hfdx, hldx, hfdx_eq⟩ := fold_restDx4Block acc
      (hx j1) (hx j2) (hx j3) (hx j4) (hx j5) (hx j6) hS hc2 hc3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    set acc1 := (fdx :: mdx) ++ acc
    have hlen1 : acc1.length = acc.length + 9 := by simp only [acc1, List.length_append, hldx]; omega
    have go : ∀ idx, idx < acc.length → idxGetG acc1 idx = idxGetG acc idx := fun idx hi =>
      idxGetG_append (fdx :: mdx) acc idx hi
    have hgetDx : idxGetG acc1 (acc.length + 8) = some fdx := by
      rw [show acc.length + 8 = acc.length + mdx.length from by simp only [List.length_cons] at hldx; omega]
      exact get_head_ox fdx mdx acc
    obtain ⟨fd, md, hfd, hld, hfd_eq⟩ := fold_restDihFromDx4Block acc1
      (yEdge := j1.val) (dx4Idx := acc.length + 8) (twoSD := 49)
      (c0 := 12) (c1 := 13) (pPi2 := 17) (pPi4 := 18) (sm := sm)
      (by rw [go _ (by omega), hy j1]) hgetDx (by rw [go 49 (by omega), h2SD])
      (by rw [go 12 (by omega), hc0]) (by rw [go 13 (by omega), hc1])
      (by rw [go 17 (by omega), hPi2]) (by rw [go 18 (by omega), hPi4])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hlen1] at hfd hld hfd_eq
    refine ⟨fd, md ++ (fdx :: mdx), ?_, ?_, ?_⟩
    · simpa [acc1, List.cons_append, List.append_assoc] using fold_append_chain hfdx hfd
    · simp only [List.length_cons, List.length_append] at hldx hld ⊢
      have : (restDx4Block (6 + j1.val) (6 + j2.val) (6 + j3.val) (6 + j4.val) (6 + j5.val) (6 + j6.val) 27 14 15 acc.length).length = 9 := rfl
      omega
    · intro tail x hSx hinv
      have hinv' : ∀ nd ∈ restDihFromDx4Block j1.val (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9),
          nd.op = 5 → ∀ f, idxGetG (tail ++ (fd :: md ++ acc1)) nd.a = some f → 0 < f x := by
        intro nd hnd hop f hf
        refine hinv nd (List.mem_append_right _ hnd) hop f ?_
        simpa [acc1, List.cons_append, List.append_assoc] using hf
      rw [hfd_eq tail x hinv', hfdx_eq x hSx]
  have finish : ∀ {y1 y2 y3 y4 y5 y6 : ℝ} {x : Fin 6 → ℝ},
      0 < y1 → 0 < deltaXY x →
      deltaXY x = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
      Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaXY x) * 2))⁻¹) = dihY y1 y2 y3 y4 y5 y6 := by
    intro y1 y2 y3 y4 y5 y6 x hy1 hdel hdeq
    rw [hdeq]; rw [hdeq] at hdel
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hdel]
    rw [show Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
        y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2) by
      rw [sqrt_4_mul_sq_mul hy1 (le_of_lt hdel)]; ring]
  match k with
  | 0 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 0 1 2 3 4 5
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]) hinv, h2]
    exact finish (hpos 0) hdel rfl
  | 1 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 1 2 0 4 5 3
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 1) hdel (by unfold deltaXY deltaX; ring)
  | 2 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 2 0 1 5 3 4
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 2) hdel (by unfold deltaXY deltaX; ring)
  | 3 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 3 2 4 0 5 1
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 3) hdel (by unfold deltaXY deltaX; ring)
  | 4 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 4 0 5 1 3 2
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 4) hdel (by unfold deltaXY deltaX; ring)
  | k' + 5 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 5 0 4 2 3 1
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    have hdp : dihYPerm (k' + 5) x = dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) := by
      unfold dihYPerm; rfl
    rw [hdp]; exact finish (hpos 5) hdel (by unfold deltaXY deltaX; ring)

private theorem fold_g4_addDihTerm (cfg : RestFormulaCfg) (k : Fin 6)
    (dIdx accIdx idxNegG : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    {fD fAcc : (Fin 6 → ℝ) → ℝ}
    (hYk : idxGetG acc k.val = some (fun x => x k))
    (h20 : idxGetG acc 20 = some (fun _ => 4 * mm1 / Real.pi))
    (h21 : idxGetG acc 21 = some (fun _ => gchi0R))
    (h22 : idxGetG acc 22 = some (fun _ => gchi1R))
    (hNegG : idxGetG acc idxNegG = some (fun _ => -(qrToQ cfg.gQ : ℝ)))
    (hD : idxGetG acc dIdx = some fD)
    (hAcc : idxGetG acc accIdx = some fAcc)
    (hlen : 23 ≤ acc.length) (hlNeg : idxNegG < acc.length)
    (hlD : dIdx < acc.length) (hlAcc : accIdx < acc.length) :
    let res := g4AddDihTerm cfg idxNegG k dIdx accIdx acc.length
    ∃ (fNew : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI res.1 acc = some (fNew :: more ++ acc) ∧
      (fNew :: more).length = res.1.length ∧
      idxGetG (fNew :: more ++ acc) res.2 = some fNew ∧
      res.2 = acc.length + res.1.length - 1 ∧
      0 < res.1.length ∧
      (∀ x, fNew x = fAcc x + fD x * restDerivCoef cfg k x) := by
  set base := acc.length
  set wBlk : List (OxI.NNode 6) :=
    if !cfg.lmMask k then [mk2 4 20 idxNegG]
    else [mk2 4 k.val 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
  have hwPos : 0 < wBlk.length := by cases hlm : cfg.lmMask k <;> simp [wBlk, hlm]
  have hwFold : ∃ (fw0 : (Fin 6 → ℝ) → ℝ) (mw0 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI wBlk acc = some (fw0 :: mw0 ++ acc) ∧
      (fw0 :: mw0).length = wBlk.length ∧
      (∀ x, fw0 x = if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-(qrToQ cfg.gQ : ℝ))
                    else (4 * mm1 / Real.pi) * (-(qrToQ cfg.gQ : ℝ))) := by
    cases hlm : cfg.lmMask k
    · simp only [wBlk, hlm, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (4 * mm1 / Real.pi) * (-(qrToQ cfg.gQ : ℝ)))
      have s0 : evalOxFunI acc (mk2 4 20 idxNegG) = some w0 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [h20, hNegG, hw0]
      exact ⟨w0, [], fold_cons_eq s0 rfl, rfl, fun x => by simp [hw0]⟩
    · simp only [wBlk, hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun x => x k * gchi1R)
      obtain ⟨w1, hw1⟩ := opaque_fn (fun x => gchi0R + w0 x)
      obtain ⟨w2, hw2⟩ := opaque_fn (fun x => w1 x * (-(qrToQ cfg.gQ : ℝ)))
      have s0 : evalOxFunI acc (mk2 4 k.val 22) = some w0 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hYk, h22, hw0]
      have s1 : evalOxFunI ([w0] ++ acc) (mk2 2 21 base) = some w1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append [w0] acc 21 (by omega), h21,
            show base = acc.length + [].length from rfl, get_head_ox w0 [] acc, hw1]
      have s2 : evalOxFunI ([w1, w0] ++ acc) (mk2 4 (base + 1) idxNegG) = some w2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 1 = acc.length + [w0].length from rfl, get_head_ox w1 [w0] acc,
            idxGetG_append [w1, w0] acc idxNegG (by omega), hNegG, hw2]
      exact ⟨w2, [w1, w0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl,
        fun x => by simp [hw2, hw1, hw0]⟩
  obtain ⟨fw0, mw0, hfw0, hlw0, hfw0_eq⟩ := hwFold
  set acc1 := (fw0 :: mw0) ++ acc
  have hl1 : acc1.length = base + wBlk.length := by simp only [acc1, List.length_append, hlw0, base]; omega
  have hgetW0 : idxGetG acc1 (base + wBlk.length - 1) = some fw0 := by
    rw [show base + wBlk.length - 1 = acc.length + mw0.length from by simp only [List.length_cons] at hlw0; omega]
    exact get_head_ox fw0 mw0 acc
  set bBlk : List (OxI.NNode 6) :=
    if k.val == 0 && cfg.cB.n != 0 then [mkc cfg.cB, mk2 2 (base + wBlk.length - 1) (base + wBlk.length)]
    else []
  set wIdx : Nat := if k.val == 0 && cfg.cB.n != 0 then base + wBlk.length + 1 else base + wBlk.length - 1
  have hbFold : ∃ (fw : (Fin 6 → ℝ) → ℝ) (mb : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bBlk acc1 = some (mb ++ acc1) ∧
      mb.length = bBlk.length ∧
      idxGetG (mb ++ acc1) wIdx = some fw ∧
      (∀ x, fw x = restDerivCoef cfg k x) := by
    by_cases hcb : (k.val == 0 && cfg.cB.n != 0) = true
    · simp only [bBlk, wIdx, hcb, ↓reduceIte]
      have hk0 : k = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hcb; exact hcb.1)
      obtain ⟨fb0, hfb0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.cB : ℝ))
      obtain ⟨fb1, hfb1⟩ := opaque_fn (fun x => fw0 x + fb0 x)
      have s0 : evalOxFunI acc1 (mkc cfg.cB) = some fb0 := by
        simp [evalOxFunI, evalOxFun, tNNode, mkc, qrToQ, hfb0]
      have s1 : evalOxFunI ([fb0] ++ acc1) (mk2 2 (base + wBlk.length - 1) (base + wBlk.length)) = some fb1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append [fb0] acc1 _ (by omega), hgetW0,
            show base + wBlk.length = acc1.length + [].length from by rw [hl1]; rfl, get_head_ox fb0 [] acc1, hfb1]
      refine ⟨fb1, [fb1, fb0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => ?_⟩
      · rw [show base + wBlk.length + 1 = acc1.length + [fb0].length from by rw [hl1]; rfl]
        exact get_head_ox fb1 [fb0] acc1
      · simp only [hfb1, hfb0, hfw0_eq, restDerivCoef, hk0, ↓reduceIte]
    · simp only [bBlk, wIdx, hcb, ↓reduceIte]
      refine ⟨fw0, [], rfl, rfl, hgetW0, fun x => ?_⟩
      unfold restDerivCoef; dsimp only
      rw [hfw0_eq]
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : cfg.cB.n = 0 := by
          simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq,
            decide_eq_true_eq, not_not] at hcb
          exact hcb
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by unfold qrToQ tQR QR.toQ; simp [hn0]
        simp [hq0]
      · simp [hk0]
  obtain ⟨fw, mb, hfb, hlb, hgetW, hfw_eq⟩ := hbFold
  set acc2 := mb ++ acc1
  set bM := base + wBlk.length + bBlk.length
  have hl2 : acc2.length = bM := by simp [acc2, hlb, hl1, bM]; omega
  obtain ⟨fm0, hfm0⟩ := opaque_fn (fun x => fD x * fw x)
  obtain ⟨fm1, hfm1⟩ := opaque_fn (fun x => fAcc x + fm0 x)
  have hmFold : FoldI evalOxFunI [mk2 4 dIdx wIdx, mk2 2 accIdx bM] acc2 = some ([fm1, fm0] ++ acc2) := by
    have s0 : evalOxFunI acc2 (mk2 4 dIdx wIdx) = some fm0 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append mb acc1 dIdx (by omega), idxGetG_append _ acc dIdx hlD, hD, hgetW, hfm0]
    have s1 : evalOxFunI ([fm0] ++ acc2) (mk2 2 accIdx bM) = some fm1 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append [fm0] acc2 accIdx (by omega), idxGetG_append mb acc1 accIdx (by omega),
          idxGetG_append _ acc accIdx hlAcc, hAcc,
          show bM = acc2.length + [].length from by rw [hl2]; rfl, get_head_ox fm0 [] acc2, hfm1]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  have hres_eq : g4AddDihTerm cfg idxNegG k dIdx accIdx acc.length =
      (wBlk ++ bBlk ++ [mk2 4 dIdx wIdx, mk2 2 accIdx bM], bM + 1) := by
    cases hcb : (k.val == 0 && cfg.cB.n != 0) <;>
      simp only [g4AddDihTerm, wBlk, bBlk, wIdx, bM, base, hcb, ↓reduceIte, Bool.false_eq_true]
  rw [hres_eq]
  refine ⟨fm1, [fm0] ++ mb ++ (fw0 :: mw0), ?_, ?_, ?_, ?_, ?_, fun x => by simp [hfm1, hfm0, hfw_eq]⟩
  · have hc := fold_append_chain (fold_append_chain hfw0 hfb) hmFold
    simpa [acc2, acc1, List.cons_append, List.append_assoc] using hc
  · simp only [List.length_cons, List.length_append] at hlw0 hlb ⊢; omega
  · rw [show (fm1 :: ([fm0] ++ mb ++ (fw0 :: mw0))) ++ acc = [fm1, fm0] ++ acc2 by simp [acc2, acc1, List.append_assoc]]
    rw [show bM + 1 = acc2.length + [fm0].length from by rw [hl2]; rfl]
    exact get_head_ox fm1 [fm0] acc2
  · simp only [List.length_append, List.length_cons, List.length_nil, bM, base]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private def g4BumpPair (cfg : RestFormulaCfg) (a5 u : Nat) : List (OxI.NNode 6) × Nat :=
  if !cfg.hasBump then ([], a5)
  else
    ([ mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mk2 4 0 u, mk2 3 (u + 2) (u + 1),
       mk2 4 3 u, mk2 3 (u + 4) (u + 1), mk2 4 (u + 5) (u + 5), mk2 4 (u + 3) (u + 3),
       mk2 3 (u + 6) (u + 7), mkc ⟨125000, 106928⟩, mk2 4 (u + 8) (u + 9), mk2 2 a5 (u + 10)
     ], u + 11)

set_option maxHeartbeats 2500000 in
private theorem fold_mkRestGamma4Nodes_core (cfg : RestFormulaCfg) (sig : Nat)
    (s : OxI.QR × OxI.QR × OxI.QR × OxI.QR)
    (bd0 : List (OxI.NNode 6)) (d0 b1 : Nat)
    (hbd0 : (bd0, d0) = g4OneDih sig 0 50) (hb1 : b1 = 50 + bd0.length)
    (bd1 : List (OxI.NNode 6)) (d1 b2 : Nat)
    (hbd1 : (bd1, d1) = g4OneDih sig 1 b1) (hb2 : b2 = b1 + bd1.length)
    (bd2 : List (OxI.NNode 6)) (d2 b3 : Nat)
    (hbd2 : (bd2, d2) = g4OneDih sig 2 b2) (hb3 : b3 = b2 + bd2.length)
    (bd3 : List (OxI.NNode 6)) (d3 b4 : Nat)
    (hbd3 : (bd3, d3) = g4OneDih sig 3 b3) (hb4 : b4 = b3 + bd3.length)
    (bd4 : List (OxI.NNode 6)) (d4 b5 : Nat)
    (hbd4 : (bd4, d4) = g4OneDih sig 4 b4) (hb5 : b5 = b4 + bd4.length)
    (bd5 : List (OxI.NNode 6)) (d5 t : Nat)
    (hbd5 : (bd5, d5) = g4OneDih sig 5 b5) (ht : t = b5 + bd5.length)
    (t0 : List (OxI.NNode 6)) (a0 c1 : Nat)
    (ht0_eq : (t0, a0) = g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)) (hc1 : c1 = t + 6 + t0.length)
    (t1 : List (OxI.NNode 6)) (a1 c2 : Nat)
    (ht1_eq : (t1, a1) = g4AddDihTerm cfg (t + 5) 1 d1 a0 c1) (hc2_eq : c2 = c1 + t1.length)
    (t2 : List (OxI.NNode 6)) (a2 c3 : Nat)
    (ht2_eq : (t2, a2) = g4AddDihTerm cfg (t + 5) 2 d2 a1 c2) (hc3_eq : c3 = c2 + t2.length)
    (t3 : List (OxI.NNode 6)) (a3 c4 : Nat)
    (ht3_eq : (t3, a3) = g4AddDihTerm cfg (t + 5) 3 d3 a2 c3) (hc4_eq : c4 = c3 + t3.length)
    (t4 : List (OxI.NNode 6)) (a4 c5 : Nat)
    (ht4_eq : (t4, a4) = g4AddDihTerm cfg (t + 5) 4 d4 a3 c4) (hc5_eq : c5 = c4 + t4.length)
    (t5 : List (OxI.NNode 6)) (a5 u : Nat)
    (ht5_eq : (t5, a5) = g4AddDihTerm cfg (t + 5) 5 d5 a4 c5) (hu : u = c5 + t5.length)
    (bmpN : List (OxI.NNode 6)) (idxAB v : Nat)
    (hbmp_eq : (bmpN, idxAB) = g4BumpPair cfg a5 u) (hv : v = u + bmpN.length)
    (cN : List (OxI.NNode 6))
    (hcN_eq : cN = if cfg.cC.n == 0 then [] else [mkc cfg.cC, mk2 2 idxAB v]) :
    let nodes := restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++
      [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
       mkc (OxI.QR.neg cfg.gQ)] ++
      t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ bmpN ++ cN
    ∃ ff fs,
      FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        InvPosCond nodes (ff :: fs) x →
        ff x = restGamma4Target cfg x) := by
  have hbd0_1 : bd0 = (g4OneDih sig 0 50).1 := congrArg Prod.fst hbd0
  have hd0_eq : d0 = (g4OneDih sig 0 50).2 := congrArg Prod.snd hbd0
  have hbd1_1 : bd1 = (g4OneDih sig 1 b1).1 := congrArg Prod.fst hbd1
  have hd1_eq : d1 = (g4OneDih sig 1 b1).2 := congrArg Prod.snd hbd1
  have hbd2_1 : bd2 = (g4OneDih sig 2 b2).1 := congrArg Prod.fst hbd2
  have hd2_eq : d2 = (g4OneDih sig 2 b2).2 := congrArg Prod.snd hbd2
  have hbd3_1 : bd3 = (g4OneDih sig 3 b3).1 := congrArg Prod.fst hbd3
  have hd3_eq : d3 = (g4OneDih sig 3 b3).2 := congrArg Prod.snd hbd3
  have hbd4_1 : bd4 = (g4OneDih sig 4 b4).1 := congrArg Prod.fst hbd4
  have hd4_eq : d4 = (g4OneDih sig 4 b4).2 := congrArg Prod.snd hbd4
  have hbd5_1 : bd5 = (g4OneDih sig 5 b5).1 := congrArg Prod.fst hbd5
  have hd5_eq : d5 = (g4OneDih sig 5 b5).2 := congrArg Prod.snd hbd5
  have ht0_1 : t0 = (g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)).1 := congrArg Prod.fst ht0_eq
  have ha0_eq : a0 = (g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)).2 := congrArg Prod.snd ht0_eq
  have ht1_1 : t1 = (g4AddDihTerm cfg (t + 5) 1 d1 a0 c1).1 := congrArg Prod.fst ht1_eq
  have ha1_eq : a1 = (g4AddDihTerm cfg (t + 5) 1 d1 a0 c1).2 := congrArg Prod.snd ht1_eq
  have ht2_1 : t2 = (g4AddDihTerm cfg (t + 5) 2 d2 a1 c2).1 := congrArg Prod.fst ht2_eq
  have ha2_eq : a2 = (g4AddDihTerm cfg (t + 5) 2 d2 a1 c2).2 := congrArg Prod.snd ht2_eq
  have ht3_1 : t3 = (g4AddDihTerm cfg (t + 5) 3 d3 a2 c3).1 := congrArg Prod.fst ht3_eq
  have ha3_eq : a3 = (g4AddDihTerm cfg (t + 5) 3 d3 a2 c3).2 := congrArg Prod.snd ht3_eq
  have ht4_1 : t4 = (g4AddDihTerm cfg (t + 5) 4 d4 a3 c4).1 := congrArg Prod.fst ht4_eq
  have ha4_eq : a4 = (g4AddDihTerm cfg (t + 5) 4 d4 a3 c4).2 := congrArg Prod.snd ht4_eq
  have ht5_1 : t5 = (g4AddDihTerm cfg (t + 5) 5 d5 a4 c5).1 := congrArg Prod.fst ht5_eq
  have ha5_eq : a5 = (g4AddDihTerm cfg (t + 5) 5 d5 a4 c5).2 := congrArg Prod.snd ht5_eq
  have hbmp_1 : bmpN = (g4BumpPair cfg a5 u).1 := congrArg Prod.fst hbmp_eq
  have hidxAB_eq : idxAB = (g4BumpPair cfg a5 u).2 := congrArg Prod.snd hbmp_eq
  obtain ⟨acc0, fS, fsD, f2sD, hpre, hl0, hy0, hx0, hc0, hc1_0, hc2, hc3, _, hPi2, hPi4, h8m, h4m, hg0, hg1,
    hS0, hsD0, h2sD0, hS_eq, hsD_eq⟩ := fold_restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2
  have hsD_e : ∀ x, fsD x = Real.sqrt (deltaXY x) := fun x => (hsD_eq rfl x).1
  have h2sD_e : ∀ x, f2sD x = Real.sqrt (deltaXY x) * 2 := fun x => (hsD_eq rfl x).2
  -- Fold 6 dihedral blocks:
  have h50_b1 : 50 ≤ b1 := hb1 ▸ Nat.le_add_right _ _
  have hb1_b2 : b1 ≤ b2 := hb2 ▸ Nat.le_add_right _ _
  have hb2_b3 : b2 ≤ b3 := hb3 ▸ Nat.le_add_right _ _
  have hb3_b4 : b3 ≤ b4 := hb4 ▸ Nat.le_add_right _ _
  have hb4_b5 : b4 ≤ b5 := hb5 ▸ Nat.le_add_right _ _
  have hb5_t  : b5 ≤ t  := ht  ▸ Nat.le_add_right _ _
  have h50_b2 : 50 ≤ b2 := Nat.le_trans h50_b1 hb1_b2
  have h50_b3 : 50 ≤ b3 := Nat.le_trans h50_b2 hb2_b3
  have h50_b4 : 50 ≤ b4 := Nat.le_trans h50_b3 hb3_b4
  have h50_b5 : 50 ≤ b5 := Nat.le_trans h50_b4 hb4_b5
  have ht50   : 50 ≤ t  := Nat.le_trans h50_b5 hb5_t
  have hlt50 : ∀ i : Fin 6, i.val < 50 := fun i => Nat.lt_trans i.isLt (by decide)
  have h6lt50 : ∀ i : Fin 6, 6 + i.val < 50 := fun i => Nat.lt_trans (Nat.add_lt_add_left i.isLt 6) (by decide)
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_g4_oneDih acc0 (k := 0) (sm := (sig / 4 ^ 0) % 4)
    hy0 hx0 hS0 hc0 hc1_0 hc2 hc3 hPi2 hPi4 h2sD0 (by rw [hl0])
  rw [hl0] at hfd0 hld0 hfd0_eq
  have hfd0' : FoldI evalOxFunI bd0 acc0 = some (fd0 :: md0 ++ acc0) := by rwa [hbd0_1]
  have hld0' : (fd0 :: md0).length = bd0.length := by rwa [hbd0_1]
  set acc1 := (fd0 :: md0) ++ acc0
  have hl1 : acc1.length = b1 := by rw [hb1, show acc1.length = (fd0 :: md0).length + acc0.length from List.length_append .., hld0', hl0, Nat.add_comm]
  have g1 : ∀ idx < 50, idxGetG acc1 idx = idxGetG acc0 idx := fun idx hi => idxGetG_append _ acc0 idx (by rw [hl0]; exact hi)
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_g4_oneDih acc1 (k := 1) (sm := (sig / 4 ^ 1) % 4)
    (fun i => by rw [g1 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g1 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g1 27 (by decide)]; exact hS0) (by rw [g1 12 (by decide)]; exact hc0)
    (by rw [g1 13 (by decide)]; exact hc1_0) (by rw [g1 14 (by decide)]; exact hc2)
    (by rw [g1 15 (by decide)]; exact hc3) (by rw [g1 17 (by decide)]; exact hPi2)
    (by rw [g1 18 (by decide)]; exact hPi4) (by rw [g1 49 (by decide)]; exact h2sD0) (by rw [hl1]; exact h50_b1)
  rw [hl1] at hfd1 hld1 hfd1_eq
  have hfd1' : FoldI evalOxFunI bd1 acc1 = some (fd1 :: md1 ++ acc1) := by rwa [hbd1_1]
  have hld1' : (fd1 :: md1).length = bd1.length := by rwa [hbd1_1]
  set acc2 := (fd1 :: md1) ++ acc1
  have hl2 : acc2.length = b2 := by rw [hb2, show acc2.length = (fd1 :: md1).length + acc1.length from List.length_append .., hld1', hl1, Nat.add_comm]
  have g2 : ∀ idx < 50, idxGetG acc2 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc1 idx (by rw [hl1]; exact Nat.lt_of_lt_of_le hi h50_b1), g1 idx hi]
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_g4_oneDih acc2 (k := 2) (sm := (sig / 4 ^ 2) % 4)
    (fun i => by rw [g2 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g2 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g2 27 (by decide)]; exact hS0) (by rw [g2 12 (by decide)]; exact hc0)
    (by rw [g2 13 (by decide)]; exact hc1_0) (by rw [g2 14 (by decide)]; exact hc2)
    (by rw [g2 15 (by decide)]; exact hc3) (by rw [g2 17 (by decide)]; exact hPi2)
    (by rw [g2 18 (by decide)]; exact hPi4) (by rw [g2 49 (by decide)]; exact h2sD0) (by rw [hl2]; exact h50_b2)
  rw [hl2] at hfd2 hld2 hfd2_eq
  have hfd2' : FoldI evalOxFunI bd2 acc2 = some (fd2 :: md2 ++ acc2) := by rwa [hbd2_1]
  have hld2' : (fd2 :: md2).length = bd2.length := by rwa [hbd2_1]
  set acc3 := (fd2 :: md2) ++ acc2
  have hl3 : acc3.length = b3 := by rw [hb3, show acc3.length = (fd2 :: md2).length + acc2.length from List.length_append .., hld2', hl2, Nat.add_comm]
  have g3 : ∀ idx < 50, idxGetG acc3 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc2 idx (by rw [hl2]; exact Nat.lt_of_lt_of_le hi h50_b2), g2 idx hi]
  obtain ⟨fd3, md3, hfd3, hld3, hfd3_eq⟩ := fold_g4_oneDih acc3 (k := 3) (sm := (sig / 4 ^ 3) % 4)
    (fun i => by rw [g3 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g3 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g3 27 (by decide)]; exact hS0) (by rw [g3 12 (by decide)]; exact hc0)
    (by rw [g3 13 (by decide)]; exact hc1_0) (by rw [g3 14 (by decide)]; exact hc2)
    (by rw [g3 15 (by decide)]; exact hc3) (by rw [g3 17 (by decide)]; exact hPi2)
    (by rw [g3 18 (by decide)]; exact hPi4) (by rw [g3 49 (by decide)]; exact h2sD0) (by rw [hl3]; exact h50_b3)
  rw [hl3] at hfd3 hld3 hfd3_eq
  have hfd3' : FoldI evalOxFunI bd3 acc3 = some (fd3 :: md3 ++ acc3) := by rwa [hbd3_1]
  have hld3' : (fd3 :: md3).length = bd3.length := by rwa [hbd3_1]
  set acc4 := (fd3 :: md3) ++ acc3
  have hl4 : acc4.length = b4 := by rw [hb4, show acc4.length = (fd3 :: md3).length + acc3.length from List.length_append .., hld3', hl3, Nat.add_comm]
  have g4 : ∀ idx < 50, idxGetG acc4 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc3 idx (by rw [hl3]; exact Nat.lt_of_lt_of_le hi h50_b3), g3 idx hi]
  obtain ⟨fd4, md4, hfd4, hld4, hfd4_eq⟩ := fold_g4_oneDih acc4 (k := 4) (sm := (sig / 4 ^ 4) % 4)
    (fun i => by rw [g4 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g4 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g4 27 (by decide)]; exact hS0) (by rw [g4 12 (by decide)]; exact hc0)
    (by rw [g4 13 (by decide)]; exact hc1_0) (by rw [g4 14 (by decide)]; exact hc2)
    (by rw [g4 15 (by decide)]; exact hc3) (by rw [g4 17 (by decide)]; exact hPi2)
    (by rw [g4 18 (by decide)]; exact hPi4) (by rw [g4 49 (by decide)]; exact h2sD0) (by rw [hl4]; exact h50_b4)
  rw [hl4] at hfd4 hld4 hfd4_eq
  have hfd4' : FoldI evalOxFunI bd4 acc4 = some (fd4 :: md4 ++ acc4) := by rwa [hbd4_1]
  have hld4' : (fd4 :: md4).length = bd4.length := by rwa [hbd4_1]
  set acc5 := (fd4 :: md4) ++ acc4
  have hl5 : acc5.length = b5 := by rw [hb5, show acc5.length = (fd4 :: md4).length + acc4.length from List.length_append .., hld4', hl4, Nat.add_comm]
  have g5 : ∀ idx < 50, idxGetG acc5 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc4 idx (by rw [hl4]; exact Nat.lt_of_lt_of_le hi h50_b4), g4 idx hi]
  obtain ⟨fd5, md5, hfd5, hld5, hfd5_eq⟩ := fold_g4_oneDih acc5 (k := 5) (sm := (sig / 4 ^ 5) % 4)
    (fun i => by rw [g5 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g5 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g5 27 (by decide)]; exact hS0) (by rw [g5 12 (by decide)]; exact hc0)
    (by rw [g5 13 (by decide)]; exact hc1_0) (by rw [g5 14 (by decide)]; exact hc2)
    (by rw [g5 15 (by decide)]; exact hc3) (by rw [g5 17 (by decide)]; exact hPi2)
    (by rw [g5 18 (by decide)]; exact hPi4) (by rw [g5 49 (by decide)]; exact h2sD0) (by rw [hl5]; exact h50_b5)
  rw [hl5] at hfd5 hld5 hfd5_eq
  have hfd5' : FoldI evalOxFunI bd5 acc5 = some (fd5 :: md5 ++ acc5) := by rwa [hbd5_1]
  have hld5' : (fd5 :: md5).length = bd5.length := by rwa [hbd5_1]
  set acc6 := (fd5 :: md5) ++ acc5
  have hl6 : acc6.length = t := by rw [ht, show acc6.length = (fd5 :: md5).length + acc5.length from List.length_append .., hld5', hl5, Nat.add_comm]
  have g6 : ∀ idx < 50, idxGetG acc6 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc5 idx (by rw [hl5]; exact Nat.lt_of_lt_of_le hi h50_b5), g5 idx hi]
  -- Lookups for d0..d5 in `acc6`:
  have hone_d : ∀ k base, (g4OneDih sig k base).2 = base + (g4OneDih sig k base).1.length - 1 ∧ 0 < (g4OneDih sig k base).1.length := by
    intro k base; unfold g4OneDih
    have h9 : ∀ a b c d e f g h i j, (restDx4Block a b c d e f g h i j).length = 9 := fun _ _ _ _ _ _ _ _ _ _ => rfl
    have hp : ∀ a b c d, 0 < (restDihFromDx4Block a b 49 12 13 17 18 c d).length := fun a b c d => by unfold restDihFromDx4Block; split_ifs <;> simp
    simp only [List.length_append, h9]; have := hp (restDihPerm k).1 (base + 8) (sig / 4 ^ k % 4) (base + 9); omega
  have hlt_d0_b1 : d0 < b1 := by have ⟨hd, hp⟩ := hone_d 0 50; rw [← hbd0_1] at hd hp; rw [← hd0_eq] at hd; rw [hb1, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d1_b2 : d1 < b2 := by have ⟨hd, hp⟩ := hone_d 1 b1; rw [← hbd1_1] at hd hp; rw [← hd1_eq] at hd; rw [hb2, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d2_b3 : d2 < b3 := by have ⟨hd, hp⟩ := hone_d 2 b2; rw [← hbd2_1] at hd hp; rw [← hd2_eq] at hd; rw [hb3, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d3_b4 : d3 < b4 := by have ⟨hd, hp⟩ := hone_d 3 b3; rw [← hbd3_1] at hd hp; rw [← hd3_eq] at hd; rw [hb4, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d4_b5 : d4 < b5 := by have ⟨hd, hp⟩ := hone_d 4 b4; rw [← hbd4_1] at hd hp; rw [← hd4_eq] at hd; rw [hb5, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d5_t  : d5 < t  := by have ⟨hd, hp⟩ := hone_d 5 b5; rw [← hbd5_1] at hd hp; rw [← hd5_eq] at hd; rw [ht, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d0 : d0 < t := Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t))))
  have hlt_d1 : d1 < t := Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t)))
  have hlt_d2 : d2 < t := Nat.lt_of_lt_of_le hlt_d2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t))
  have hlt_d3 : d3 < t := Nat.lt_of_lt_of_le hlt_d3_b4 (Nat.le_trans hb4_b5 hb5_t)
  have hlt_d4 : d4 < t := Nat.lt_of_lt_of_le hlt_d4_b5 hb5_t
  have hlt_d5 : d5 < t := hlt_d5_t
  have hget_d0 : idxGetG acc6 d0 = some fd0 := by
    have ⟨hd, hp⟩ := hone_d 0 50; rw [← hbd0_1] at hd hp; rw [← hd0_eq] at hd
    have hidx : d0 = acc0.length + md0.length := by
      rw [hl0, hd, ← hld0', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d0 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 hb4_b5)))),
        idxGetG_append _ acc4 d0 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 hb3_b4))),
        idxGetG_append _ acc3 d0 (by rw [hl3]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 hb2_b3)),
        idxGetG_append _ acc2 d0 (by rw [hl2]; exact Nat.lt_of_lt_of_le hlt_d0_b1 hb1_b2),
        idxGetG_append _ acc1 d0 (by rw [hl1]; exact hlt_d0_b1), hidx]; exact get_head_ox fd0 md0 acc0
  have hget_d1 : idxGetG acc6 d1 = some fd1 := by
    have ⟨hd, hp⟩ := hone_d 1 b1; rw [← hbd1_1] at hd hp; rw [← hd1_eq] at hd
    have hidx : d1 = acc1.length + md1.length := by
      rw [hl1, hd, ← hld1', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d1 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 hb4_b5))),
        idxGetG_append _ acc4 d1 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 hb3_b4)),
        idxGetG_append _ acc3 d1 (by rw [hl3]; exact Nat.lt_of_lt_of_le hlt_d1_b2 hb2_b3),
        idxGetG_append _ acc2 d1 (by rw [hl2]; exact hlt_d1_b2), hidx]; exact get_head_ox fd1 md1 acc1
  have hget_d2 : idxGetG acc6 d2 = some fd2 := by
    have ⟨hd, hp⟩ := hone_d 2 b2; rw [← hbd2_1] at hd hp; rw [← hd2_eq] at hd
    have hidx : d2 = acc2.length + md2.length := by
      rw [hl2, hd, ← hld2', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d2 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d2_b3 (Nat.le_trans hb3_b4 hb4_b5)),
        idxGetG_append _ acc4 d2 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d2_b3 hb3_b4),
        idxGetG_append _ acc3 d2 (by rw [hl3]; exact hlt_d2_b3), hidx]; exact get_head_ox fd2 md2 acc2
  have hget_d3 : idxGetG acc6 d3 = some fd3 := by
    have ⟨hd, hp⟩ := hone_d 3 b3; rw [← hbd3_1] at hd hp; rw [← hd3_eq] at hd
    have hidx : d3 = acc3.length + md3.length := by
      rw [hl3, hd, ← hld3', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d3 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d3_b4 hb4_b5),
        idxGetG_append _ acc4 d3 (by rw [hl4]; exact hlt_d3_b4), hidx]; exact get_head_ox fd3 md3 acc3
  have hget_d4 : idxGetG acc6 d4 = some fd4 := by
    have ⟨hd, hp⟩ := hone_d 4 b4; rw [← hbd4_1] at hd hp; rw [← hd4_eq] at hd
    have hidx : d4 = acc4.length + md4.length := by
      rw [hl4, hd, ← hld4', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d4 (by rw [hl5]; exact hlt_d4_b5), hidx]; exact get_head_ox fd4 md4 acc4
  have hget_d5 : idxGetG acc6 d5 = some fd5 := by
    have ⟨hd, hp⟩ := hone_d 5 b5; rw [← hbd5_1] at hd hp; rw [← hd5_eq] at hd
    have hidx : d5 = acc5.length + md5.length := by
      rw [hl5, hd, ← hld5', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [hidx]; exact get_head_ox fd5 md5 acc5
  -- Fold `head` (6 nodes):
  have hg12_eq : ((tQR (cfg.gQ.mul ⟨1, 11⟩)).toQ : ℝ) = (qrToQ cfg.gQ : ℝ) / 12 := by
    unfold qrToQ tQR QR.toQ OxI.QR.mul; dsimp only
    have hd12 : (((cfg.gQ.d + 1) * (11 + 1) - 1 : Nat) : ℚ) + 1 = ((cfg.gQ.d : ℚ) + 1) * 12 := by
      have hnat : (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by decide))
      exact_mod_cast hnat
    rw [hd12]; push_cast; simp only [mul_one, div_mul_eq_div_div]
  have hnegG_eq : ((tQR (OxI.QR.neg cfg.gQ)).toQ : ℝ) = -(qrToQ cfg.gQ : ℝ) := by
    unfold qrToQ tQR QR.toQ OxI.QR.neg; simp [neg_div]
  obtain ⟨hh0, hhh0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.gQ : ℝ) / 12)
  obtain ⟨hh1, hhh1⟩ := opaque_fn (fun x => fsD x * hh0 x)
  obtain ⟨hh2, hhh2⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.gQ : ℝ))
  obtain ⟨hh3, hhh3⟩ := opaque_fn (fun x => (8 * mm1) * hh2 x)
  obtain ⟨hh4, hhh4⟩ := opaque_fn (fun x => hh1 x + hh3 x)
  obtain ⟨hh5, hhh5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => -(qrToQ cfg.gQ : ℝ))
  set mHead : List ((Fin 6 → ℝ) → ℝ) := [hh5, hh4, hh3, hh2, hh1, hh0]
  have hhead : FoldI evalOxFunI
      [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
       mkc (OxI.QR.neg cfg.gQ)] acc6 = some (mHead ++ acc6) := by
    have s0 : evalOxFunI acc6 (mkc (cfg.gQ.mul ⟨1, 11⟩)) = some hh0 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mkc, hg12_eq, hhh0]
    have s1 : evalOxFunI ([hh0] ++ acc6) (mk2 4 48 t) = some hh1 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append [hh0] acc6 48 (by rw [hl6]; exact Nat.lt_of_lt_of_le (by decide) ht50), g6 48 (by decide), hsD0,
          show t = acc6.length + [].length from by rw [hl6]; rfl, get_head_ox hh0 [] acc6, hhh1]
    have s2 : evalOxFunI ([hh1, hh0] ++ acc6) (mkc cfg.gQ) = some hh2 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mkc, qrToQ, hhh2]
    have s3 : evalOxFunI ([hh2, hh1, hh0] ++ acc6) (mk2 4 19 (t + 2)) = some hh3 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ acc6 19 (by rw [hl6]; exact Nat.lt_of_lt_of_le (by decide) ht50), g6 19 (by decide), h8m,
          show t + 2 = acc6.length + [hh1, hh0].length from by rw [hl6]; rfl, get_head_ox hh2 _ acc6, hhh3]
    have s4 : evalOxFunI ([hh3, hh2, hh1, hh0] ++ acc6) (mk2 2 (t + 1) (t + 3)) = some hh4 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show t + 1 = acc6.length + [hh0].length from by rw [hl6]; rfl, get_in_m_ox [hh3, hh2] [hh0] acc6 hh1,
          show t + 3 = acc6.length + [hh2, hh1, hh0].length from by rw [hl6]; rfl, get_head_ox hh3 _ acc6, hhh4]
    have s5 : evalOxFunI ([hh4, hh3, hh2, hh1, hh0] ++ acc6) (mkc (OxI.QR.neg cfg.gQ)) = some hh5 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mkc, hnegG_eq, hhh5]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 rfl)))))
  set acc7 := mHead ++ acc6
  have hl7 : acc7.length = t + 6 := by rw [show acc7.length = mHead.length + acc6.length from List.length_append .., hl6]; exact Nat.add_comm 6 t
  have g7 : ∀ idx < t, idxGetG acc7 idx = idxGetG acc6 idx := fun idx hi => idxGetG_append mHead acc6 idx (by rw [hl6]; exact hi)
  have hgetAcc0 : idxGetG acc7 (t + 4) = some hh4 := by
    rw [show t + 4 = acc6.length + [hh3, hh2, hh1, hh0].length from by rw [hl6]; rfl]
    exact get_in_m_ox [hh5] _ acc6 hh4
  have hgetNegG : idxGetG acc7 (t + 5) = some (fun _ => -(qrToQ cfg.gQ : ℝ)) := by
    rw [show t + 5 = acc6.length + [hh4, hh3, hh2, hh1, hh0].length from by rw [hl6]; rfl]
    exact (get_head_ox hh5 [hh4, hh3, hh2, hh1, hh0] acc6).trans (congrArg some hhh5)
  -- Fold 6 `addDihTerm` blocks:
  have ht6_c1 : t + 6 ≤ c1 := hc1 ▸ Nat.le_add_right _ _
  have hc1_c2 : c1 ≤ c2 := hc2_eq ▸ Nat.le_add_right _ _
  have hc2_c3 : c2 ≤ c3 := hc3_eq ▸ Nat.le_add_right _ _
  have hc3_c4 : c3 ≤ c4 := hc4_eq ▸ Nat.le_add_right _ _
  have hc4_c5 : c4 ≤ c5 := hc5_eq ▸ Nat.le_add_right _ _
  have hc5_u  : c5 ≤ u  := hu ▸ Nat.le_add_right _ _
  have hlt_t_t6 : t < t + 6 := Nat.lt_add_of_pos_right (by decide)
  have h50_t6 : 50 ≤ t + 6 := Nat.le_trans ht50 (Nat.le_add_right _ _)
  obtain ⟨fa0, ma0, hfa0, hla0, hgetA0, hr0_eq, hr0_pos, hfa0_eq⟩ := fold_g4_addDihTerm cfg 0 d0 (t + 4) (t + 5) acc7
    (by rw [g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 0)
    (by rw [g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    hgetNegG (by rw [g7 d0 hlt_d0]; exact hget_d0) hgetAcc0
    (by rw [hl7]; exact Nat.le_trans (by decide) h50_t6)
    (by rw [hl7]; exact Nat.add_lt_add_left (by decide) t)
    (by rw [hl7]; exact Nat.lt_trans hlt_d0 hlt_t_t6)
    (by rw [hl7]; exact Nat.add_lt_add_left (by decide) t)
  rw [hl7] at hfa0 hla0 hgetA0 hr0_eq hr0_pos; rw [← ht0_1] at hfa0 hla0 hr0_eq hr0_pos; rw [← ha0_eq] at hgetA0 hr0_eq
  have ha0_lt : a0 < c1 := by rw [hc1, hr0_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr0_pos) Nat.zero_lt_one
  set acc8 := (fa0 :: ma0) ++ acc7
  have g8 : ∀ idx < t + 6, idxGetG acc8 idx = idxGetG acc7 idx := fun idx hi => idxGetG_append _ acc7 idx (by rw [hl7]; exact hi)
  have hl8 : acc8.length = c1 := by rw [hc1, show acc8.length = (fa0 :: ma0).length + acc7.length from List.length_append .., hla0, hl7, Nat.add_comm]
  obtain ⟨fa1, ma1, hfa1, hla1, hgetA1, hr1_eq, hr1_pos, hfa1_eq⟩ := fold_g4_addDihTerm cfg 1 d1 a0 (t + 5) acc8
    (by rw [g8 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 1)
    (by rw [g8 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g8 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g8 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g8 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g8 d1 (Nat.lt_trans hlt_d1 hlt_t_t6), g7 d1 hlt_d1]; exact hget_d1)
    hgetA0
    (by rw [hl8]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c1)
    (by rw [hl8]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c1)
    (by rw [hl8]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d1 hlt_t_t6) ht6_c1)
    (by rw [hl8]; exact ha0_lt)
  rw [hl8] at hfa1 hla1 hgetA1 hr1_eq hr1_pos; rw [← ht1_1] at hfa1 hla1 hr1_eq hr1_pos; rw [← ha1_eq] at hgetA1 hr1_eq
  have ha1_lt : a1 < c2 := by rw [hc2_eq, hr1_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr1_pos) Nat.zero_lt_one
  set acc9 := (fa1 :: ma1) ++ acc8
  have g9 : ∀ idx < t + 6, idxGetG acc9 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc8 idx (by rw [hl8]; exact Nat.lt_of_lt_of_le hi ht6_c1), g8 idx hi]
  have hl9 : acc9.length = c2 := by rw [hc2_eq, show acc9.length = (fa1 :: ma1).length + acc8.length from List.length_append .., hla1, hl8, Nat.add_comm]
  have ht6_c2 : t + 6 ≤ c2 := Nat.le_trans ht6_c1 hc1_c2
  obtain ⟨fa2, ma2, hfa2, hla2, hgetA2, hr2_eq, hr2_pos, hfa2_eq⟩ := fold_g4_addDihTerm cfg 2 d2 a1 (t + 5) acc9
    (by rw [g9 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 2)
    (by rw [g9 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g9 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g9 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g9 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g9 d2 (Nat.lt_trans hlt_d2 hlt_t_t6), g7 d2 hlt_d2]; exact hget_d2)
    hgetA1
    (by rw [hl9]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c2)
    (by rw [hl9]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c2)
    (by rw [hl9]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d2 hlt_t_t6) ht6_c2)
    (by rw [hl9]; exact ha1_lt)
  rw [hl9] at hfa2 hla2 hgetA2 hr2_eq hr2_pos; rw [← ht2_1] at hfa2 hla2 hr2_eq hr2_pos; rw [← ha2_eq] at hgetA2 hr2_eq
  have ha2_lt : a2 < c3 := by rw [hc3_eq, hr2_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr2_pos) Nat.zero_lt_one
  set acc10 := (fa2 :: ma2) ++ acc9
  have g10 : ∀ idx < t + 6, idxGetG acc10 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc9 idx (by rw [hl9]; exact Nat.lt_of_lt_of_le hi ht6_c2), g9 idx hi]
  have hl10 : acc10.length = c3 := by rw [hc3_eq, show acc10.length = (fa2 :: ma2).length + acc9.length from List.length_append .., hla2, hl9, Nat.add_comm]
  have ht6_c3 : t + 6 ≤ c3 := Nat.le_trans ht6_c2 hc2_c3
  obtain ⟨fa3, ma3, hfa3, hla3, hgetA3, hr3_eq, hr3_pos, hfa3_eq⟩ := fold_g4_addDihTerm cfg 3 d3 a2 (t + 5) acc10
    (by rw [g10 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 3)
    (by rw [g10 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g10 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g10 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g10 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g10 d3 (Nat.lt_trans hlt_d3 hlt_t_t6), g7 d3 hlt_d3]; exact hget_d3)
    hgetA2
    (by rw [hl10]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c3)
    (by rw [hl10]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c3)
    (by rw [hl10]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d3 hlt_t_t6) ht6_c3)
    (by rw [hl10]; exact ha2_lt)
  rw [hl10] at hfa3 hla3 hgetA3 hr3_eq hr3_pos; rw [← ht3_1] at hfa3 hla3 hr3_eq hr3_pos; rw [← ha3_eq] at hgetA3 hr3_eq
  have ha3_lt : a3 < c4 := by rw [hc4_eq, hr3_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr3_pos) Nat.zero_lt_one
  set acc11 := (fa3 :: ma3) ++ acc10
  have g11 : ∀ idx < t + 6, idxGetG acc11 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc10 idx (by rw [hl10]; exact Nat.lt_of_lt_of_le hi ht6_c3), g10 idx hi]
  have hl11 : acc11.length = c4 := by rw [hc4_eq, show acc11.length = (fa3 :: ma3).length + acc10.length from List.length_append .., hla3, hl10, Nat.add_comm]
  have ht6_c4 : t + 6 ≤ c4 := Nat.le_trans ht6_c3 hc3_c4
  obtain ⟨fa4, ma4, hfa4, hla4, hgetA4, hr4_eq, hr4_pos, hfa4_eq⟩ := fold_g4_addDihTerm cfg 4 d4 a3 (t + 5) acc11
    (by rw [g11 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 4)
    (by rw [g11 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g11 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g11 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g11 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g11 d4 (Nat.lt_trans hlt_d4 hlt_t_t6), g7 d4 hlt_d4]; exact hget_d4)
    hgetA3
    (by rw [hl11]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c4)
    (by rw [hl11]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c4)
    (by rw [hl11]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d4 hlt_t_t6) ht6_c4)
    (by rw [hl11]; exact ha3_lt)
  rw [hl11] at hfa4 hla4 hgetA4 hr4_eq hr4_pos; rw [← ht4_1] at hfa4 hla4 hr4_eq hr4_pos; rw [← ha4_eq] at hgetA4 hr4_eq
  have ha4_lt : a4 < c5 := by rw [hc5_eq, hr4_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr4_pos) Nat.zero_lt_one
  set acc12 := (fa4 :: ma4) ++ acc11
  have g12 : ∀ idx < t + 6, idxGetG acc12 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc11 idx (by rw [hl11]; exact Nat.lt_of_lt_of_le hi ht6_c4), g11 idx hi]
  have hl12 : acc12.length = c5 := by rw [hc5_eq, show acc12.length = (fa4 :: ma4).length + acc11.length from List.length_append .., hla4, hl11, Nat.add_comm]
  have ht6_c5 : t + 6 ≤ c5 := Nat.le_trans ht6_c4 hc4_c5
  obtain ⟨fa5, ma5, hfa5, hla5, hgetA5, hr5_eq, hr5_pos, hfa5_eq⟩ := fold_g4_addDihTerm cfg 5 d5 a4 (t + 5) acc12
    (by rw [g12 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 5)
    (by rw [g12 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g12 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g12 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g12 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g12 d5 (Nat.lt_trans hlt_d5 hlt_t_t6), g7 d5 hlt_d5]; exact hget_d5)
    hgetA4
    (by rw [hl12]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c5)
    (by rw [hl12]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c5)
    (by rw [hl12]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d5 hlt_t_t6) ht6_c5)
    (by rw [hl12]; exact ha4_lt)
  rw [hl12] at hfa5 hla5 hgetA5 hr5_eq hr5_pos; rw [← ht5_1] at hfa5 hla5 hr5_eq hr5_pos; rw [← ha5_eq] at hgetA5 hr5_eq
  set acc13 := (fa5 :: ma5) ++ acc12
  have g13 : ∀ idx < t + 6, idxGetG acc13 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc12 idx (by rw [hl12]; exact Nat.lt_of_lt_of_le hi ht6_c5), g12 idx hi]
  have hu_eq : acc13.length = u := by rw [hu, show acc13.length = (fa5 :: ma5).length + acc12.length from List.length_append .., hla5, hl12, Nat.add_comm]
  have ha5_lt : a5 < u := by rw [hu, hr5_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr5_pos) Nat.zero_lt_one
  have ht6_u : t + 6 ≤ u := Nat.le_trans ht6_c5 hc5_u
  -- Fold `bumpBlk`:
  have hbumpFold : ∃ (fbmp : (Fin 6 → ℝ) → ℝ) (mbmp : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bmpN acc13 = some (mbmp ++ acc13) ∧
      mbmp.length = bmpN.length ∧
      idxGetG (mbmp ++ acc13) idxAB = some fbmp ∧
      idxAB = u + bmpN.length - 1 ∧
      idxAB < u + bmpN.length ∧
      (∀ x, fbmp x = fa5 x + (if cfg.hasBump then
        ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
         (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) else 0)) := by
    rw [hbmp_1, hidxAB_eq]; unfold g4BumpPair
    cases hhb : cfg.hasBump
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.add_zero]
      exact ⟨fa5, [], rfl, rfl, hgetA5, by rw [hu, hr5_eq], ha5_lt, fun x => by ring⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have chalf : ((tQR ⟨1, 1⟩).toQ : ℝ) = 1 / 2 := by unfold tQR QR.toQ; norm_num
      have c63 : ((tQR ⟨63, 49⟩).toQ : ℝ) = 63 / 50 := by unfold tQR QR.toQ; norm_num
      have c125 : ((tQR ⟨125000, 106928⟩).toQ : ℝ) = 125000 / 106929 := by unfold tQR QR.toQ; norm_num
      obtain ⟨bu0, hbu0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 : ℝ) / 2)
      obtain ⟨bu1, hbu1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (63 : ℝ) / 50)
      obtain ⟨bu2, hbu2⟩ := opaque_fn (fun x => x 0 * bu0 x)
      obtain ⟨bu3, hbu3⟩ := opaque_fn (fun x => bu2 x - bu1 x)
      obtain ⟨bu4, hbu4⟩ := opaque_fn (fun x => x 3 * bu0 x)
      obtain ⟨bu5, hbu5⟩ := opaque_fn (fun x => bu4 x - bu1 x)
      obtain ⟨bu6, hbu6⟩ := opaque_fn (fun x => bu5 x * bu5 x)
      obtain ⟨bu7, hbu7⟩ := opaque_fn (fun x => bu3 x * bu3 x)
      obtain ⟨bu8, hbu8⟩ := opaque_fn (fun x => bu6 x - bu7 x)
      obtain ⟨bu9, hbu9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (125000 : ℝ) / 106929)
      obtain ⟨bu10, hbu10⟩ := opaque_fn (fun x => bu8 x * bu9 x)
      obtain ⟨bu11, hbu11⟩ := opaque_fn (fun x => fa5 x + bu10 x)
      have go13 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < u → idxGetG (m ++ acc13) idx = idxGetG acc13 idx :=
        fun m idx hi => idxGetG_append m acc13 idx (by rw [hu_eq]; exact hi)
      have s0 : evalOxFunI acc13 (mkc ⟨1, 1⟩) = some bu0 := by simp only [evalOxFunI, evalOxFun, tNNode, mkc, chalf, hbu0]
      have s1 : evalOxFunI ([bu0] ++ acc13) (mkc ⟨63, 49⟩) = some bu1 := by simp only [evalOxFunI, evalOxFun, tNNode, mkc, c63, hbu1]
      have s2 : evalOxFunI ([bu1, bu0] ++ acc13) (mk2 4 0 u) = some bu2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go13 _ 0 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) h50_t6) ht6_u),
            g13 0 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 0 (Nat.lt_of_lt_of_le (by decide) ht50), g6 0 (by decide),
            show idxGetG acc0 0 = some (fun x => x 0) from hy0 0,
            show u = acc13.length + [].length from by rw [hu_eq]; rfl, get_in_m_ox [bu1] [] acc13 bu0, hbu2]
      have s3 : evalOxFunI ([bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 2) (u + 1)) = some bu3 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 2 = acc13.length + [bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu2 _ acc13,
            show u + 1 = acc13.length + [bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu2] [bu0] acc13 bu1, hbu3]
      have s4 : evalOxFunI ([bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 3 u) = some bu4 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go13 _ 3 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) h50_t6) ht6_u),
            g13 3 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 3 (Nat.lt_of_lt_of_le (by decide) ht50), g6 3 (by decide),
            show idxGetG acc0 3 = some (fun x => x 3) from hy0 3,
            show u = acc13.length + [].length from by rw [hu_eq]; rfl, get_in_m_ox [bu3, bu2, bu1] [] acc13 bu0, hbu4]
      have s5 : evalOxFunI ([bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 4) (u + 1)) = some bu5 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 4 = acc13.length + [bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu4 _ acc13,
            show u + 1 = acc13.length + [bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu4, bu3, bu2] [bu0] acc13 bu1, hbu5]
      have s6 : evalOxFunI ([bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 5) (u + 5)) = some bu6 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 5 = acc13.length + [bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu5 _ acc13, hbu6]
      have s7 : evalOxFunI ([bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 3) (u + 3)) = some bu7 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 3 = acc13.length + [bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu6, bu5, bu4] _ acc13 bu3, hbu7]
      have s8 : evalOxFunI ([bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 6) (u + 7)) = some bu8 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 6 = acc13.length + [bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu7] _ acc13 bu6,
            show u + 7 = acc13.length + [bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu7 _ acc13, hbu8]
      have s9 : evalOxFunI ([bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mkc ⟨125000, 106928⟩) = some bu9 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mkc, c125, hbu9]
      have s10 : evalOxFunI ([bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 8) (u + 9)) = some bu10 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show u + 8 = acc13.length + [bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu9] _ acc13 bu8,
            show u + 9 = acc13.length + [bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu9 _ acc13, hbu10]
      have s11 : evalOxFunI ([bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 2 a5 (u + 10)) = some bu11 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go13 _ a5 ha5_lt, hgetA5,
            show u + 10 = acc13.length + [bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl,
            get_head_ox bu10 _ acc13, hbu11]
      refine ⟨bu11, [bu11, bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
          (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
            (fold_cons_eq s10 (fold_cons_eq s11 rfl))))))))))),
        rfl, ?_, by simp, by simp, fun x => by simp [hbu11, hbu10, hbu9, hbu8, hbu7, hbu6, hbu5, hbu4, hbu3, hbu2, hbu1, hbu0]⟩
      rw [show u + 11 = acc13.length + [bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl]
      exact get_head_ox bu11 _ acc13
  obtain ⟨fbmp, mbmp, hfbmp, hlbmp, hgetBmp, hidxAB_top, hidxAB_lt, hfbmp_eq⟩ := hbumpFold
  set acc14 := mbmp ++ acc13
  have hl14 : acc14.length = v := by
    rw [hv, show acc14.length = mbmp.length + acc13.length from List.length_append .., hlbmp, hu_eq, Nat.add_comm]
  have hacc14_ne : acc14 ≠ [] := by simp [acc14, acc13]
  -- Fold `cTail`:
  have hcFold : ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI cN acc14 = some (ff :: fs) ∧
      (∃ mpre, ff :: fs = mpre ++ acc14) ∧
      (∀ x, ff x = fbmp x + (qrToQ cfg.cC : ℝ)) := by
    rw [hcN_eq]
    by_cases hc : (cfg.cC.n == 0) = true
    · have hn0 : cfg.cC.n = 0 := by simpa using hc
      have hq0 : (qrToQ cfg.cC : ℝ) = 0 := by unfold qrToQ tQR QR.toQ; simp [hn0]
      have hhead14 : ∃ tl, acc14 = fbmp :: tl := by
        have hidx_top : idxAB = acc14.length - 1 := by rw [hl14, hv, hidxAB_top]
        cases h14 : acc14 with
        | nil => exact absurd h14 hacc14_ne
        | cons hd tl =>
          rw [h14] at hgetBmp hidx_top
          have htop : idxGetG (hd :: tl) ((hd :: tl).length - 1) = some hd := by
            have := idxGetG_cons_top hd tl; simpa using this
          rw [hidx_top, htop, Option.some.injEq] at hgetBmp
          exact ⟨tl, by rw [hgetBmp]⟩
      obtain ⟨tl, htl⟩ := hhead14
      refine ⟨fbmp, tl, by simp [hc, FoldI, htl], ⟨[], by simpa using htl.symm⟩, fun x => by simp [hq0]⟩
    · simp only [hc, if_neg]
      obtain ⟨fc0, hfc0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.cC : ℝ))
      obtain ⟨fc1, hfc1⟩ := opaque_fn (fun x => fbmp x + fc0 x)
      have s0 : evalOxFunI acc14 (mkc cfg.cC) = some fc0 := by
        simp [evalOxFunI, evalOxFun, tNNode, mkc, qrToQ, hfc0]
      have s1 : evalOxFunI ([fc0] ++ acc14) (mk2 2 idxAB v) = some fc1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append [fc0] acc14 _ (by rw [hl14, hv]; exact hidxAB_lt), hgetBmp,
            show v = acc14.length + [].length from by rw [hl14]; rfl, get_head_ox fc0 [] acc14, hfc1]
      exact ⟨fc1, fc0 :: acc14, fold_cons_eq s0 (fold_cons_eq s1 rfl), ⟨[fc1, fc0], rfl⟩,
        fun x => by simp [hfc1, hfc0]⟩
  obtain ⟨ff, fs, hfcTail, ⟨mpre, hmpre⟩, hff_eq⟩ := hcFold
  have hchain : FoldI evalOxFunI _ [] = some (ff :: fs) :=
    fold_append_chain
      (fold_append_chain
        (fold_append_chain
          (fold_append_chain
            (fold_append_chain
              (fold_append_chain
                (fold_append_chain
                  (fold_append_chain
                    (fold_append_chain
                      (fold_append_chain
                        (fold_append_chain
                          (fold_append_chain
                            (fold_append_chain
                              (fold_append_chain
                                (fold_append_chain hpre hfd0') hfd1') hfd2') hfd3') hfd4') hfd5')
                      hhead) hfa0) hfa1) hfa2) hfa3) hfa4) hfa5)
          hfbmp) hfcTail
  refine ⟨ff, fs, hchain, ?_⟩
  intro x hpos hdel hinv
  set allNodes := restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2 ++
    bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++
    [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
     mkc (OxI.QR.neg cfg.gQ)] ++ t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ bmpN ++ cN
  have hmem_inv : ∀ {blk : List (OxI.NNode 6)} {tail accK : List ((Fin 6 → ℝ) → ℝ)},
      (∀ nd ∈ blk, nd ∈ allNodes) →
      ff :: fs = tail ++ accK →
      ∀ nd ∈ blk, nd.op = 5 → ∀ f, idxGetG (tail ++ accK) nd.a = some f → 0 < f x := by
    intro blk tail accK hsub heq nd hnd hop f hf
    rw [← heq] at hf; exact hinv nd (hsub nd hnd) hop f hf
  set post := mpre ++ mbmp ++ (fa5 :: ma5) ++ (fa4 :: ma4) ++ (fa3 :: ma3) ++ (fa2 :: ma2) ++ (fa1 :: ma1) ++ (fa0 :: ma0) ++ mHead
  have ht5 : ff :: fs = post ++ (fd5 :: md5 ++ acc5) := by
    rw [hmpre]; simp [post, acc14, acc13, acc12, acc11, acc10, acc9, acc8, acc7, acc6, List.append_assoc]
  have ht4 : ff :: fs = (post ++ (fd5 :: md5)) ++ (fd4 :: md4 ++ acc4) := by rw [ht5]; simp [acc5, List.append_assoc]
  have ht3 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4)) ++ (fd3 :: md3 ++ acc3) := by rw [ht4]; simp [acc4, List.append_assoc]
  have ht2 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3)) ++ (fd2 :: md2 ++ acc2) := by rw [ht3]; simp [acc3, List.append_assoc]
  have ht1 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2)) ++ (fd1 :: md1 ++ acc1) := by rw [ht2]; simp [acc2, List.append_assoc]
  have ht0 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2) ++ (fd1 :: md1)) ++ (fd0 :: md0 ++ acc0) := by rw [ht1]; simp [acc1, List.append_assoc]
  have hsub0 : ∀ nd ∈ bd0, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))))))
  have hsub1 : ∀ nd ∈ bd1, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))))))
  have hsub2 : ∀ nd ∈ bd2, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))))
  have hsub3 : ∀ nd ∈ bd3, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))))
  have hsub4 : ∀ nd ∈ bd4, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))
  have hsub5 : ∀ nd ∈ bd5, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))
  have hd0v := hfd0_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub0 ht0; rwa [hbd0_1] at this)
  have hd1v := hfd1_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub1 ht1; rwa [hbd1_1] at this)
  have hd2v := hfd2_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub2 ht2; rwa [hbd2_1] at this)
  have hd3v := hfd3_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub3 ht3; rwa [hbd3_1] at this)
  have hd4v := hfd4_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub4 ht4; rwa [hbd4_1] at this)
  have hd5v := hfd5_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub5 ht5; rwa [hbd5_1] at this)
  simp only [hff_eq, hfbmp_eq, hfa5_eq, hfa4_eq, hfa3_eq, hfa2_eq, hfa1_eq, hfa0_eq,
      hhh4, hhh3, hhh2, hhh1, hhh0, hsD_e, hd0v, hd1v, hd2v, hd3v, hd4v, hd5v]
  unfold restGamma4Target; ring

/-- Full fold soundness of `mkRestGamma4Nodes`: unconditionally matches `restGamma4Target` on
any point with `∀ i, 0 < x i`, `0 < deltaXY x`, and `InvPosCond`! -/
theorem fold_mkRestGamma4Nodes (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs,
      FoldI evalOxFunI (mkRestGamma4Nodes cfg sig sqrts) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        InvPosCond (mkRestGamma4Nodes cfg sig sqrts) (ff :: fs) x →
        ff x = restGamma4Target cfg x) := by
  change (fun nodes => ∃ ff fs, FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
      InvPosCond nodes (ff :: fs) x → ff x = restGamma4Target cfg x) (mkRestGamma4Nodes cfg sig sqrts)
  unfold mkRestGamma4Nodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  dsimp -zeta only
  extract_lets pre mkOneDih b0 b1 b2 b3 b4 b5 t g12 negG head idxAcc0 idxNegG addDihTerm c0 c1 c2 c3 c4 c5 u v cTail
  exact fold_mkRestGamma4Nodes_core cfg sig (s0, s1, s2, s3)
    (mkOneDih 0 b0).1 (mkOneDih 0 b0).2 b1 rfl rfl
    (mkOneDih 1 b1).1 (mkOneDih 1 b1).2 b2 rfl rfl
    (mkOneDih 2 b2).1 (mkOneDih 2 b2).2 b3 rfl rfl
    (mkOneDih 3 b3).1 (mkOneDih 3 b3).2 b4 rfl rfl
    (mkOneDih 4 b4).1 (mkOneDih 4 b4).2 b5 rfl rfl
    (mkOneDih 5 b5).1 (mkOneDih 5 b5).2 t rfl rfl
    (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).1 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1 rfl rfl
    (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).1
    (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2 rfl rfl
    (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).1
    (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3 rfl rfl
    (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).1
    (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4 rfl rfl
    (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).1
    (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5 rfl rfl
    (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).1
    (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u rfl rfl
    (g4BumpPair cfg (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u).1
    (g4BumpPair cfg (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u).2 v rfl rfl
    cTail rfl

/-! ## 4. `mkRestDerivNodes` Vocabulary & Fold Soundness (ALL 6 Axes) -/

private theorem diffCBlock_vocab (cfg : RestFormulaCfg) (axis k : Fin 6)
    (idxGQ idxH02 idxCB base : Nat) :
    ∀ nd ∈ (diffCBlock cfg axis k idxGQ idxH02 idxCB base).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold diffCBlock
  refine vocab_app (vocab_app ?_ ?_) ?_
  · intro nd h1; cases hlk : cfg.lmMask k <;> cases hla : cfg.lmMask axis <;>
      simp only [hlk, hla, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h1 <;>
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h2; cases hc1 : (k.val == 0 && cfg.cB.n != 0) <;>
      simp only [hc1, ↓reduceIte, Bool.false_eq_true] at h2
    · cases h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> (left; simp [mk2])
  · intro nd h3; cases hc2 : (axis.val == 0 && cfg.cB.n != 0) <;>
      simp only [hc2, ↓reduceIte, Bool.false_eq_true] at h3
    · cases h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl <;> (left; simp [mk2])

private theorem restUpsBlock_vocab (xa xb xc c4 base : Nat) :
    ∀ nd ∈ restUpsBlock xa xb xc c4 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd; unfold restUpsBlock at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])

theorem mkRestDerivNodes_vocab (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkRestDerivNodes axis cfg dihShift sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestDerivNodes
  refine vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
    (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
      (vocab_app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact restPreludeNodes_vocab _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (left; simp [mkc])
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact restUpsBlock_vocab _ _ _ _ _
  · exact restUpsBlock_vocab _ _ _ _ _
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])
  · exact fst_ite_vocab (fun _ h => nomatch h) (vocab_app (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _) (fun nd h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])))
  · intro nd h; cases hb : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])

private theorem gchi_identity : gchi0R + (63 / 25 : ℝ) * gchi1R = 4 * mm1 / Real.pi := by
  unfold gchi0R gchi1R; ring

private theorem fold_diffCBlock (cfg : RestFormulaCfg) (axis k : Fin 6)
    (acc : List ((Fin 6 → ℝ) → ℝ))
    (hYa : idxGetG acc axis.val = some (fun x => x axis))
    (hYk : idxGetG acc k.val = some (fun x => x k))
    (h20 : idxGetG acc 20 = some (fun _ => 4 * mm1 / Real.pi))
    (h21 : idxGetG acc 21 = some (fun _ => gchi0R))
    (h22 : idxGetG acc 22 = some (fun _ => gchi1R))
    (hGQ : idxGetG acc 104 = some (fun _ => (qrToQ cfg.gQ : ℝ)))
    (hH02 : idxGetG acc 105 = some (fun _ => (63 / 25 : ℝ)))
    (hCB : idxGetG acc 106 = some (fun _ => (qrToQ cfg.cB : ℝ)))
    (hlen : 108 ≤ acc.length) :
    let res := diffCBlock cfg axis k 104 105 106 acc.length
    ∃ (fdiff : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI res.1 acc = some (fdiff :: more ++ acc) ∧
      (fdiff :: more).length = res.1.length ∧
      idxGetG (fdiff :: more ++ acc) res.2 = some fdiff ∧
      res.2 < acc.length + res.1.length ∧
      (∀ x, fdiff x = restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k) := by
  set base := acc.length
  set gR : ℝ := (qrToQ cfg.gQ : ℝ)
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < 108 → idxGetG (m ++ acc) idx = idxGetG acc idx :=
    fun m idx hi => idxGetG_append m acc idx (by omega)
  -- Step 1: `b0` (4 cases of `(lmk, lma)`)
  let wBase (j : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
    if cfg.lmMask j then (gchi0R + x j * gchi1R) * (-gR) else (4 * mm1 / Real.pi) * (-gR)
  set b0Pair :=
    if cfg.lmMask k && cfg.lmMask axis then
      ([mk2 4 21 104, mk2 3 k.val axis.val, mk2 4 base (base + 1)], base + 2)
    else if !cfg.lmMask k && !cfg.lmMask axis then
      ([mk2 4 20 104, mk2 3 k.val axis.val, mk2 4 base (base + 1)], base + 2)
    else if !cfg.lmMask k && cfg.lmMask axis then
      ([mk2 3 k.val axis.val, mk2 4 21 base, mk2 4 22 axis.val, mk2 3 k.val 105,
        mk2 4 (base + 2) (base + 3), mk2 2 (base + 1) (base + 4), mk2 4 104 (base + 5)], base + 6)
    else
      ([mk2 3 k.val axis.val, mk2 4 21 base, mk2 4 22 k.val, mk2 3 105 axis.val,
        mk2 4 (base + 2) (base + 3), mk2 2 (base + 1) (base + 4), mk2 4 104 (base + 5)], base + 6)
  have hb0 : ∃ (f0 : (Fin 6 → ℝ) → ℝ) (m0 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI b0Pair.1 acc = some (f0 :: m0 ++ acc) ∧
      (f0 :: m0).length = b0Pair.1.length ∧
      b0Pair.2 = base + m0.length ∧
      (∀ x, f0 x = wBase k x * x axis - wBase axis x * x k) := by
    cases hlk : cfg.lmMask k <;> cases hla : cfg.lmMask axis
    · -- false, false
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (4 * mm1 / Real.pi) * gR)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => n0 x * n1 x)
      have s0 : evalOxFunI acc (mk2 4 20 104) = some n0 := by simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [h20, hGQ, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 k.val axis.val) = some n1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [go0 _ k.val (by omega), hYk, go0 _ axis.val (by omega), hYa, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_head_ox n1 [n0] acc,
            show base = acc.length + [].length from rfl, get_in_m_ox [n1] [] acc n0, hn2]
      refine ⟨n2, [n1, n0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, rfl, fun x => ?_⟩
      simp only [hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]; ring
    · -- false, true
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => gchi0R * n0 x)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => gchi1R * x axis)
      obtain ⟨n3, hn3⟩ := opaque_fn (fun x => x k - (63 / 25 : ℝ))
      obtain ⟨n4, hn4⟩ := opaque_fn (fun x => n2 x * n3 x)
      obtain ⟨n5, hn5⟩ := opaque_fn (fun x => n1 x + n4 x)
      obtain ⟨n6, hn6⟩ := opaque_fn (fun x => gR * n5 x)
      have s0 : evalOxFunI acc (mk2 3 k.val axis.val) = some n0 := by simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hYk, hYa, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 21 base) = some n1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 21 (by decide), h21, show base = acc.length + [].length from rfl, get_head_ox n0 [] acc, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 22 axis.val) = some n2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 22 (by decide), h22, go0 _ axis.val (by omega), hYa, hn2]
      have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 3 k.val 105) = some n3 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ k.val (by omega), hYk, go0 _ 105 (by decide), hH02, hn3]
      have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 2) (base + 3)) = some n4 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 2 = acc.length + [n1, n0].length from rfl, get_in_m_ox [n3] [n1, n0] acc n2,
            show base + 3 = acc.length + [n2, n1, n0].length from rfl, get_head_ox n3 _ acc, hn4]
      have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 1) (base + 4)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_in_m_ox [n4, n3, n2] [n0] acc n1,
            show base + 4 = acc.length + [n3, n2, n1, n0].length from rfl, get_head_ox n4 _ acc, hn5]
      have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 104 (base + 5)) = some n6 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 104 (by decide), hGQ, show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from rfl,
            get_head_ox n5 _ acc, hn6]
      refine ⟨n6, [n5, n4, n3, n2, n1, n0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl)))))),
        rfl, rfl, fun x => ?_⟩
      simp only [hn6, hn5, hn4, hn3, hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]
      rw [← gchi_identity]; ring
    · -- true, false
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => gchi0R * n0 x)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => gchi1R * x k)
      obtain ⟨n3, hn3⟩ := opaque_fn (fun x => (63 / 25 : ℝ) - x axis)
      obtain ⟨n4, hn4⟩ := opaque_fn (fun x => n2 x * n3 x)
      obtain ⟨n5, hn5⟩ := opaque_fn (fun x => n1 x + n4 x)
      obtain ⟨n6, hn6⟩ := opaque_fn (fun x => gR * n5 x)
      have s0 : evalOxFunI acc (mk2 3 k.val axis.val) = some n0 := by simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hYk, hYa, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 21 base) = some n1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 21 (by decide), h21, show base = acc.length + [].length from rfl, get_head_ox n0 [] acc, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 22 k.val) = some n2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 22 (by decide), h22, go0 _ k.val (by omega), hYk, hn2]
      have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 3 105 axis.val) = some n3 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 105 (by decide), hH02, go0 _ axis.val (by omega), hYa, hn3]
      have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 2) (base + 3)) = some n4 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 2 = acc.length + [n1, n0].length from rfl, get_in_m_ox [n3] [n1, n0] acc n2,
            show base + 3 = acc.length + [n2, n1, n0].length from rfl, get_head_ox n3 _ acc, hn4]
      have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 1) (base + 4)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_in_m_ox [n4, n3, n2] [n0] acc n1,
            show base + 4 = acc.length + [n3, n2, n1, n0].length from rfl, get_head_ox n4 _ acc, hn5]
      have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 104 (base + 5)) = some n6 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 104 (by decide), hGQ, show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from rfl,
            get_head_ox n5 _ acc, hn6]
      refine ⟨n6, [n5, n4, n3, n2, n1, n0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl)))))),
        rfl, rfl, fun x => ?_⟩
      simp only [hn6, hn5, hn4, hn3, hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]
      rw [← gchi_identity]; ring
    · -- true, true
      simp only [b0Pair, hlk, hla, Bool.and_true, ↓reduceIte]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => gchi0R * gR)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => n0 x * n1 x)
      have s0 : evalOxFunI acc (mk2 4 21 104) = some n0 := by simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [h21, hGQ, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 k.val axis.val) = some n1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [go0 _ k.val (by omega), hYk, go0 _ axis.val (by omega), hYa, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_head_ox n1 [n0] acc,
            show base = acc.length + [].length from rfl, get_in_m_ox [n1] [] acc n0, hn2]
      refine ⟨n2, [n1, n0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, rfl, fun x => ?_⟩
      simp only [hn2, hn1, hn0, wBase, hlk, hla, ↓reduceIte]; ring
  obtain ⟨f0, m0, hf0, hl0, hi0, hf0_eq⟩ := hb0
  set acc1 := (f0 :: m0) ++ acc
  set b1 := base + b0Pair.1.length
  have hl1 : acc1.length = b1 := by simp only [acc1, List.length_append, hl0, b1, base]; omega
  have hget0 : idxGetG acc1 b0Pair.2 = some f0 := by rw [hi0]; exact get_head_ox f0 m0 acc
  have hi0_lt : b0Pair.2 < b1 := by simp only [List.length_cons] at hl0; omega
  -- Step 2: `bC1` (`k = 0 ∧ cB ≠ 0`)
  set bC1Pair : List (OxI.NNode 6) × Nat :=
    if k.val == 0 && cfg.cB.n != 0 then ([mk2 4 106 axis.val, mk2 2 b0Pair.2 b1], b1 + 1)
    else ([], b0Pair.2)
  have hb1 : ∃ (f1 : (Fin 6 → ℝ) → ℝ) (m1 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bC1Pair.1 acc1 = some (m1 ++ acc1) ∧
      m1.length = bC1Pair.1.length ∧
      idxGetG (m1 ++ acc1) bC1Pair.2 = some f1 ∧
      (∀ x, f1 x = f0 x + (if k = 0 then (qrToQ cfg.cB : ℝ) * x axis else 0)) := by
    by_cases hc1 : (k.val == 0 && cfg.cB.n != 0) = true
    · simp only [bC1Pair, hc1, ↓reduceIte]
      have hk0 : k = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1)
      obtain ⟨p0, hp0⟩ := opaque_fn (fun x => (qrToQ cfg.cB : ℝ) * x axis)
      obtain ⟨p1, hp1⟩ := opaque_fn (fun x => f0 x + p0 x)
      have s0 : evalOxFunI acc1 (mk2 4 106 axis.val) = some p0 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [go0 _ 106 (by decide), hCB, go0 _ axis.val (by omega), hYa, hp0]
      have s1 : evalOxFunI ([p0] ++ acc1) (mk2 2 b0Pair.2 b1) = some p1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append [p0] acc1 b0Pair.2 (by omega), hget0,
            show b1 = acc1.length + [].length from by rw [hl1]; rfl, get_head_ox p0 [] acc1, hp1]
      refine ⟨p1, [p1, p0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => by simp [hp1, hp0, hk0]⟩
      rw [show b1 + 1 = acc1.length + [p0].length from by rw [hl1]; rfl]
      exact get_head_ox p1 [p0] acc1
    · simp only [bC1Pair, hc1, ↓reduceIte]
      refine ⟨f0, [], rfl, rfl, hget0, fun x => ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : cfg.cB.n = 0 := by simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at hc1; exact hc1
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by unfold qrToQ tQR QR.toQ; simp [hn0]
        simp [hq0]
      · simp [hk0]
  obtain ⟨f1, m1, hf1, hlm1, hget1, hf1_eq⟩ := hb1
  set acc2 := m1 ++ acc1
  set b2 := b1 + bC1Pair.1.length
  have hl2 : acc2.length = b2 := by simp [acc2, hlm1, hl1, b2]; omega
  have hi1_lt : bC1Pair.2 < b2 := by
    cases hc1 : (k.val == 0 && cfg.cB.n != 0) <;> simp only [bC1Pair, hc1, ↓reduceIte, Bool.false_eq_true, b2, List.length_cons, List.length_nil] <;> omega
  -- Step 3: `bC2` (`axis = 0 ∧ cB ≠ 0`)
  set bC2Pair : List (OxI.NNode 6) × Nat :=
    if axis.val == 0 && cfg.cB.n != 0 then ([mk2 4 106 k.val, mk2 3 bC1Pair.2 b2], b2 + 1)
    else ([], bC1Pair.2)
  have hb2 : ∃ (f2 : (Fin 6 → ℝ) → ℝ) (m2 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bC2Pair.1 acc2 = some (m2 ++ acc2) ∧
      m2.length = bC2Pair.1.length ∧
      idxGetG (m2 ++ acc2) bC2Pair.2 = some f2 ∧
      (m2 ++ acc2).head? = some f2 ∧
      bC2Pair.2 < b2 + bC2Pair.1.length ∧
      (∀ x, f2 x = f1 x - (if axis = 0 then (qrToQ cfg.cB : ℝ) * x k else 0)) := by
    by_cases hc2 : (axis.val == 0 && cfg.cB.n != 0) = true
    · simp only [bC2Pair, hc2, ↓reduceIte]
      have ha0 : axis = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1)
      obtain ⟨q0, hq0⟩ := opaque_fn (fun x => (qrToQ cfg.cB : ℝ) * x k)
      obtain ⟨q1, hq1⟩ := opaque_fn (fun x => f1 x - q0 x)
      have s0 : evalOxFunI acc2 (mk2 4 106 k.val) = some q0 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append m1 acc1 106 (by omega), go0 _ 106 (by decide), hCB,
            idxGetG_append m1 acc1 k.val (by omega), go0 _ k.val (by omega), hYk, hq0]
      have s1 : evalOxFunI ([q0] ++ acc2) (mk2 3 bC1Pair.2 b2) = some q1 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append [q0] acc2 bC1Pair.2 (by omega), hget1,
            show b2 = acc2.length + [].length from by rw [hl2]; rfl, get_head_ox q0 [] acc2, hq1]
      refine ⟨q1, [q1, q0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, rfl, by simp, fun x => by simp [hq1, hq0, ha0]⟩
      rw [show b2 + 1 = acc2.length + [q0].length from by rw [hl2]; rfl]
      exact get_head_ox q1 [q0] acc2
    · simp only [bC2Pair, hc2, ↓reduceIte]
      have hhd : acc2.head? = some f1 := by
        -- `f1` is top of `acc2`!
        have htop : bC1Pair.2 = acc2.length - 1 := by
          cases hc1 : (k.val == 0 && cfg.cB.n != 0)
          · simp only [bC1Pair, hc1, ↓reduceIte, Bool.false_eq_true, hl2, b2, List.length_nil, Nat.add_zero]
            simp only [List.length_cons] at hl0; omega
          · simp only [bC1Pair, hc1, ↓reduceIte, hl2, b2, List.length_cons, List.length_nil]; omega
        cases h2 : acc2 with
        | nil => simp [acc2, acc1] at h2
        | cons hd tl =>
          rw [h2] at hget1 htop
          have ht := idxGetG_cons_top hd tl
          simp only [List.length_cons, Nat.add_sub_cancel] at htop ht
          rw [htop] at hget1; rw [ht, Option.some.injEq] at hget1; simp [hget1]
      refine ⟨f1, [], rfl, rfl, hget1, hhd, by simp; omega, fun x => ?_⟩
      by_cases ha0 : axis = 0
      · subst ha0
        have hn0 : cfg.cB.n = 0 := by simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at hc2; exact hc2
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by unfold qrToQ tQR QR.toQ; simp [hn0]
        simp [hq0]
      · simp [ha0]
  obtain ⟨f2, m2, hf2, hlm2, hget2, hhd2, hlt2, hf2_eq⟩ := hb2
  -- Extract `f2 :: more` from `m2 ++ m1 ++ (f0 :: m0)`:
  have hcons : ∃ more, m2 ++ m1 ++ (f0 :: m0) = f2 :: more := by
    cases h : m2 ++ m1 ++ (f0 :: m0) with
    | nil => simp at h
    | cons hd tl =>
      have : (m2 ++ acc2).head? = some hd := by
        rw [show m2 ++ acc2 = (m2 ++ m1 ++ (f0 :: m0)) ++ acc by simp [acc2, acc1, List.append_assoc], h]; rfl
      rw [hhd2, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  obtain ⟨more, hmore⟩ := hcons
  have hres_eq : diffCBlock cfg axis k 104 105 106 acc.length = (b0Pair.1 ++ bC1Pair.1 ++ bC2Pair.1, bC2Pair.2) := rfl
  rw [hres_eq]
  refine ⟨f2, more, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · have hc := fold_append_chain (fold_append_chain hf0 hf1) hf2
    rwa [show m2 ++ acc2 = (f2 :: more) ++ acc by rw [← hmore]; simp [acc2, acc1, List.append_assoc]] at hc
  · have : (f2 :: more).length = (m2 ++ m1 ++ (f0 :: m0)).length := by rw [hmore]
    rw [this]; simp only [List.length_append, hlm2, hlm1, hl0]; omega
  · rwa [show (f2 :: more) ++ acc = m2 ++ acc2 by rw [← hmore]; simp [acc2, acc1, List.append_assoc]]
  · simp only [List.length_append]; omega
  · rw [hf2_eq, hf1_eq, hf0_eq]
    unfold restDerivCoef wBase; dsimp only [gR]
    cases cfg.lmMask k <;> cases cfg.lmMask axis <;> by_cases hk0 : k = 0 <;> by_cases ha0 : axis = 0 <;> simp [hk0, ha0] <;> ring

private theorem schlafliAxisTable_bounds (axis : Fin 6) :
    let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
    opp < 6 ∧ a1 < 6 ∧ a2 < 6 ∧ da1 < 6 ∧ da2 < 6 ∧ b1 < 6 ∧ b2 < 6 ∧ db1 < 6 ∧ db2 < 6 := by
  fin_cases axis <;> decide

private def derivDihPair (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift opp r sPos : Nat) :
    List (OxI.NNode 6) × Nat :=
  if !cfg.lmMask axis then ([], r + 22)
  else
    let dB := restDihFromDx4Block axis.val (58 + 9 * opp) 49 12 13 17 18 (dihShift % 4) sPos
    let dIdx := sPos + dB.length - 1
    let u := sPos + dB.length
    (dB ++ [mkc (OxI.QR.neg cfg.gQ), mk2 4 22 u, mk2 4 48 dIdx,
            mk2 4 (u + 2) (u + 1), mk2 2 (r + 22) (u + 3)], u + 4)

private def derivBmpBlk (axis : Fin 6) (cfg : RestFormulaCfg) (idxAfterDih tPos : Nat) :
    List (OxI.NNode 6) :=
  if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
    let coef : OxI.QR := if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩
    [mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mk2 4 axis.val tPos, mk2 3 (tPos + 2) (tPos + 1),
     mkc coef, mk2 4 (tPos + 3) (tPos + 4), mk2 4 48 (tPos + 5), mk2 2 idxAfterDih (tPos + 6)]
  else []

private theorem fold_mkRestDerivNodes_core (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat)
    (s : OxI.QR × OxI.QR × OxI.QR × OxI.QR)
    (blOpp : List (OxI.NNode 6)) (dOpp p1 : Nat)
    (hblOpp : (blOpp, dOpp) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108)
    (hp1 : p1 = 108 + blOpp.length)
    (blA1 : List (OxI.NNode 6)) (dA1 p2 : Nat)
    (hblA1 : (blA1, dA1) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1)
    (hp2 : p2 = p1 + blA1.length)
    (blA2 : List (OxI.NNode 6)) (dA2 p3 : Nat)
    (hblA2 : (blA2, dA2) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2)
    (hp3 : p3 = p2 + blA2.length)
    (blB1 : List (OxI.NNode 6)) (dB1 p4 : Nat)
    (hblB1 : (blB1, dB1) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3)
    (hp4 : p4 = p3 + blB1.length)
    (blB2 : List (OxI.NNode 6)) (dB2 q0 : Nat)
    (hblB2 : (blB2, dB2) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4)
    (hq0 : q0 = p4 + blB2.length)
    (q1 r sPos : Nat) (hq1 : q1 = q0 + 6) (hr : r = q1 + 6) (hsPos : sPos = r + 23)
    (dihBlk : List (OxI.NNode 6)) (idxAfterDih tPos : Nat)
    (hdih_eq : (dihBlk, idxAfterDih) = derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos)
    (htPos : tPos = sPos + dihBlk.length)
    (bmpN : List (OxI.NNode 6))
    (hbmp_eq : bmpN = derivBmpBlk axis cfg idxAfterDih tPos) :
    let needSqrt : Bool := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
    let tab := schlafliAxisTable axis
    let opp := tab.1; let a1 := tab.2.1; let a2 := tab.2.2.1
    let da1 := tab.2.2.2.1; let da2 := tab.2.2.2.2.1
    let b1 := tab.2.2.2.2.2.1; let b2 := tab.2.2.2.2.2.2.1
    let db1 := tab.2.2.2.2.2.2.2.1; let db2 := tab.2.2.2.2.2.2.2.2
    let nodes := restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
      restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
      restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
      restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
      restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
      restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
      [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
      blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
      restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
      restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
      dihBlk ++ bmpN
    ∃ ff fs,
      FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
        (needSqrt = true → 0 < deltaXY x) →
        InvPosCond nodes (ff :: fs) x →
        ff x = restDerivTarget axis cfg x) := by
  have hblOpp_1 : blOpp = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108).1 := congrArg Prod.fst hblOpp
  have hdOpp_eq : dOpp = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108).2 := congrArg Prod.snd hblOpp
  have hblA1_1 : blA1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1).1 := congrArg Prod.fst hblA1
  have hdA1_eq : dA1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1).2 := congrArg Prod.snd hblA1
  have hblA2_1 : blA2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2).1 := congrArg Prod.fst hblA2
  have hdA2_eq : dA2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2).2 := congrArg Prod.snd hblA2
  have hblB1_1 : blB1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3).1 := congrArg Prod.fst hblB1
  have hdB1_eq : dB1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3).2 := congrArg Prod.snd hblB1
  have hblB2_1 : blB2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4).1 := congrArg Prod.fst hblB2
  have hdB2_eq : dB2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4).2 := congrArg Prod.snd hblB2
  have hdihBlk_1 : dihBlk = (derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos).1 := congrArg Prod.fst hdih_eq
  have hidxAD_eq : idxAfterDih = (derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos).2 := congrArg Prod.snd hdih_eq
  set needSqrt : Bool := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
  obtain ⟨acc0, fS, fsD, f2sD, hpre, hl0, hy0, hx0, hc0, hc1, hc2, hc3, hc4, hPi2, hPi4, _, h4m, hg0, hg1,
    hS0, hsD0, h2sD0, hS_eq, hsD_eq⟩ := fold_restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2
  -- Fold all 6 `dx0..dx5` blocks (50..103):
  obtain ⟨fdx0, mdx0, hfdx0, hldx0, hfdx0_eq⟩ := fold_restDx4Block acc0
    (hx0 3) (hx0 2) (hx0 4) (hx0 0) (hx0 5) (hx0 1) hS0 hc2 hc3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl0] at hfdx0
  set aD0 := (fdx0 :: mdx0) ++ acc0
  have hlD0 : aD0.length = 59 := by simp only [aD0, List.length_append, hldx0, hl0]
  have gD0 : ∀ idx < 50, idxGetG aD0 idx = idxGetG acc0 idx := fun idx hi => idxGetG_append _ acc0 idx (by omega)
  obtain ⟨fdx1, mdx1, hfdx1, hldx1, hfdx1_eq⟩ := fold_restDx4Block aD0
    (by rw [gD0 10 (by decide)]; exact hx0 4) (by rw [gD0 6 (by decide)]; exact hx0 0)
    (by rw [gD0 11 (by decide)]; exact hx0 5) (by rw [gD0 7 (by decide)]; exact hx0 1)
    (by rw [gD0 9 (by decide)]; exact hx0 3) (by rw [gD0 8 (by decide)]; exact hx0 2)
    (by rw [gD0 27 (by decide)]; exact hS0) (by rw [gD0 14 (by decide)]; exact hc2) (by rw [gD0 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD0] at hfdx1
  set aD1 := (fdx1 :: mdx1) ++ aD0
  have hlD1 : aD1.length = 68 := by simp only [aD1, List.length_append, hldx1, hlD0]
  have gD1 : ∀ idx < 50, idxGetG aD1 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD0 idx (by omega), gD0 idx hi]
  obtain ⟨fdx2, mdx2, hfdx2, hldx2, hfdx2_eq⟩ := fold_restDx4Block aD1
    (by rw [gD1 11 (by decide)]; exact hx0 5) (by rw [gD1 6 (by decide)]; exact hx0 0)
    (by rw [gD1 10 (by decide)]; exact hx0 4) (by rw [gD1 8 (by decide)]; exact hx0 2)
    (by rw [gD1 9 (by decide)]; exact hx0 3) (by rw [gD1 7 (by decide)]; exact hx0 1)
    (by rw [gD1 27 (by decide)]; exact hS0) (by rw [gD1 14 (by decide)]; exact hc2) (by rw [gD1 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD1] at hfdx2
  set aD2 := (fdx2 :: mdx2) ++ aD1
  have hlD2 : aD2.length = 77 := by simp only [aD2, List.length_append, hldx2, hlD1]
  have gD2 : ∀ idx < 50, idxGetG aD2 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD1 idx (by omega), gD1 idx hi]
  obtain ⟨fdx3, mdx3, hfdx3, hldx3, hfdx3_eq⟩ := fold_restDx4Block aD2
    (by rw [gD2 6 (by decide)]; exact hx0 0) (by rw [gD2 7 (by decide)]; exact hx0 1)
    (by rw [gD2 8 (by decide)]; exact hx0 2) (by rw [gD2 9 (by decide)]; exact hx0 3)
    (by rw [gD2 10 (by decide)]; exact hx0 4) (by rw [gD2 11 (by decide)]; exact hx0 5)
    (by rw [gD2 27 (by decide)]; exact hS0) (by rw [gD2 14 (by decide)]; exact hc2) (by rw [gD2 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD2] at hfdx3
  set aD3 := (fdx3 :: mdx3) ++ aD2
  have hlD3 : aD3.length = 86 := by simp only [aD3, List.length_append, hldx3, hlD2]
  have gD3 : ∀ idx < 50, idxGetG aD3 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD2 idx (by omega), gD2 idx hi]
  obtain ⟨fdx4, mdx4, hfdx4, hldx4, hfdx4_eq⟩ := fold_restDx4Block aD3
    (by rw [gD3 7 (by decide)]; exact hx0 1) (by rw [gD3 8 (by decide)]; exact hx0 2)
    (by rw [gD3 6 (by decide)]; exact hx0 0) (by rw [gD3 10 (by decide)]; exact hx0 4)
    (by rw [gD3 11 (by decide)]; exact hx0 5) (by rw [gD3 9 (by decide)]; exact hx0 3)
    (by rw [gD3 27 (by decide)]; exact hS0) (by rw [gD3 14 (by decide)]; exact hc2) (by rw [gD3 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD3] at hfdx4
  set aD4 := (fdx4 :: mdx4) ++ aD3
  have hlD4 : aD4.length = 95 := by simp only [aD4, List.length_append, hldx4, hlD3]
  have gD4 : ∀ idx < 50, idxGetG aD4 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD3 idx (by omega), gD3 idx hi]
  obtain ⟨fdx5, mdx5, hfdx5, hldx5, hfdx5_eq⟩ := fold_restDx4Block aD4
    (by rw [gD4 8 (by decide)]; exact hx0 2) (by rw [gD4 6 (by decide)]; exact hx0 0)
    (by rw [gD4 7 (by decide)]; exact hx0 1) (by rw [gD4 11 (by decide)]; exact hx0 5)
    (by rw [gD4 9 (by decide)]; exact hx0 3) (by rw [gD4 10 (by decide)]; exact hx0 4)
    (by rw [gD4 27 (by decide)]; exact hS0) (by rw [gD4 14 (by decide)]; exact hc2) (by rw [gD4 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD4] at hfdx5
  set aD5 := (fdx5 :: mdx5) ++ aD4
  have hlD5 : aD5.length = 104 := by simp only [aD5, List.length_append, hldx5, hlD4]
  -- Fold `csts` (104..107):
  have c6325 : ((tQR ⟨63, 24⟩).toQ : ℝ) = 63 / 25 := by unfold tQR QR.toQ; norm_num
  have hg12_eq : ((tQR (cfg.gQ.mul ⟨1, 11⟩)).toQ : ℝ) = (qrToQ cfg.gQ : ℝ) / 12 := by
    unfold qrToQ tQR QR.toQ OxI.QR.mul; dsimp only
    have hd12 : (((cfg.gQ.d + 1) * (11 + 1) - 1 : Nat) : ℚ) + 1 = ((cfg.gQ.d : ℚ) + 1) * 12 := by
      have hnat : (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by decide))
      exact_mod_cast hnat
    rw [hd12]; push_cast; simp only [mul_one, div_mul_eq_div_div]
  set mCst : List ((Fin 6 → ℝ) → ℝ) :=
    [fun _ => (qrToQ cfg.gQ : ℝ) / 12, fun _ => (qrToQ cfg.cB : ℝ),
     fun _ => (63 / 25 : ℝ), fun _ => (qrToQ cfg.gQ : ℝ)]
  have hCst : FoldI evalOxFunI [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] aD5 =
      some (mCst ++ aD5) := by
    simp only [FoldI, evalOxFunI, evalOxFun, tNNode, mkc, qrToQ, c6325, hg12_eq, mCst]; rfl
  set aC := mCst ++ aD5
  have hlC : aC.length = 108 := by simp [aC, mCst, hlD5]
  have gC0 : ∀ idx < 50, idxGetG aC idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append mCst aD5 idx (by omega), idxGetG_append _ aD4 idx (by omega), gD4 idx hi]
  -- Lookup any `dX_m` (`m < 6`) in `aC`!
  have hgetDX : ∀ m < 6, ∃ f, idxGetG aC (58 + 9 * m) = some f ∧ ∀ x, f x = dXPartY m x := by
    intro m hm
    match m with
    | 0 =>
      refine ⟨fdx0, ?_, fun x => by rw [hfdx0_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_0]⟩
      rw [idxGetG_append mCst aD5 58 (by omega), idxGetG_append _ aD4 58 (by omega),
          idxGetG_append _ aD3 58 (by omega), idxGetG_append _ aD2 58 (by omega),
          idxGetG_append _ aD1 58 (by omega), idxGetG_append _ aD0 58 (by omega),
          show (58 : Nat) = acc0.length + mdx0.length from by simp only [List.length_cons] at hldx0; omega]
      exact get_head_ox fdx0 mdx0 acc0
    | 1 =>
      refine ⟨fdx1, ?_, fun x => by rw [hfdx1_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_1]⟩
      rw [idxGetG_append mCst aD5 67 (by omega), idxGetG_append _ aD4 67 (by omega),
          idxGetG_append _ aD3 67 (by omega), idxGetG_append _ aD2 67 (by omega),
          idxGetG_append _ aD1 67 (by omega),
          show (67 : Nat) = aD0.length + mdx1.length from by simp only [List.length_cons] at hldx1; omega]
      exact get_head_ox fdx1 mdx1 aD0
    | 2 =>
      refine ⟨fdx2, ?_, fun x => by rw [hfdx2_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_2]⟩
      rw [idxGetG_append mCst aD5 76 (by omega), idxGetG_append _ aD4 76 (by omega),
          idxGetG_append _ aD3 76 (by omega), idxGetG_append _ aD2 76 (by omega),
          show (76 : Nat) = aD1.length + mdx2.length from by simp only [List.length_cons] at hldx2; omega]
      exact get_head_ox fdx2 mdx2 aD1
    | 3 =>
      refine ⟨fdx3, ?_, fun x => by rw [hfdx3_eq x (by rw [hS_eq]), dXPartY_eq_dX4_3]⟩
      rw [idxGetG_append mCst aD5 85 (by omega), idxGetG_append _ aD4 85 (by omega),
          idxGetG_append _ aD3 85 (by omega),
          show (85 : Nat) = aD2.length + mdx3.length from by simp only [List.length_cons] at hldx3; omega]
      exact get_head_ox fdx3 mdx3 aD2
    | 4 =>
      refine ⟨fdx4, ?_, fun x => by rw [hfdx4_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_4]⟩
      rw [idxGetG_append mCst aD5 94 (by omega), idxGetG_append _ aD4 94 (by omega),
          show (94 : Nat) = aD3.length + mdx4.length from by simp only [List.length_cons] at hldx4; omega]
      exact get_head_ox fdx4 mdx4 aD3
    | 5 =>
      refine ⟨fdx5, ?_, fun x => by rw [hfdx5_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_5]⟩
      rw [idxGetG_append mCst aD5 103 (by omega),
          show (103 : Nat) = aD4.length + mdx5.length from by simp only [List.length_cons] at hldx5; omega]
      exact get_head_ox fdx5 mdx5 aD4
    | _ + 6 => omega
  have hC104 : idxGetG aC 104 = some (fun _ => (qrToQ cfg.gQ : ℝ)) := by
    rw [show (104 : Nat) = aD5.length + [].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_, _, _] [] aD5 _
  have hC105 : idxGetG aC 105 = some (fun _ => (63 / 25 : ℝ)) := by
    rw [show (105 : Nat) = aD5.length + [_].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_, _] [_] aD5 _
  have hC106 : idxGetG aC 106 = some (fun _ => (qrToQ cfg.cB : ℝ)) := by
    rw [show (106 : Nat) = aD5.length + [_, _].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_] [_, _] aD5 _
  have hC107 : idxGetG aC 107 = some (fun _ => (qrToQ cfg.gQ : ℝ) / 12) := by
    rw [show (107 : Nat) = aD5.length + [_, _, _].length from by rw [hlD5]; rfl]; exact get_head_ox _ [_, _, _] aD5
  -- Unpack `schlafliAxisTable axis` and bounds:
  set tab := schlafliAxisTable axis
  have htb := schlafliAxisTable_bounds axis
  set opp := tab.1; set a1 := tab.2.1; set a2 := tab.2.2.1; set da1 := tab.2.2.2.1; set da2 := tab.2.2.2.2.1
  set b1 := tab.2.2.2.2.2.1; set b2 := tab.2.2.2.2.2.2.1; set db1 := tab.2.2.2.2.2.2.2.1; set db2 := tab.2.2.2.2.2.2.2.2
  have hopp : opp < 6 := htb.1; have ha1 : a1 < 6 := htb.2.1; have ha2 : a2 < 6 := htb.2.2.1
  have hda1 : da1 < 6 := htb.2.2.2.1; have hda2 : da2 < 6 := htb.2.2.2.2.1
  have hb1 : b1 < 6 := htb.2.2.2.2.2.1; have hb2 : b2 < 6 := htb.2.2.2.2.2.2.1
  have hdb1 : db1 < 6 := htb.2.2.2.2.2.2.2.1; have hdb2 : db2 < 6 := htb.2.2.2.2.2.2.2.2
  have hf_val : ∀ (k : Nat) (hk : k < 6), (fin6Of k).val = k := fun k hk => Nat.mod_eq_of_lt hk
  -- Fold 5 `diffCBlock`s (all base offsets `p1..p4, q0, q1, r` are opaque params!):
  have h108_p1 : 108 ≤ p1 := hp1 ▸ Nat.le_add_right _ _
  have hp1_p2 : p1 ≤ p2 := hp2 ▸ Nat.le_add_right _ _
  have hp2_p3 : p2 ≤ p3 := hp3 ▸ Nat.le_add_right _ _
  have hp3_p4 : p3 ≤ p4 := hp4 ▸ Nat.le_add_right _ _
  have hp4_q0 : p4 ≤ q0 := hq0 ▸ Nat.le_add_right _ _
  have hq0_q1 : q0 ≤ q1 := hq1 ▸ Nat.le_add_right _ _
  have hq1_r  : q1 ≤ r  := hr  ▸ Nat.le_add_right _ _
  have h108_p2 : 108 ≤ p2 := Nat.le_trans h108_p1 hp1_p2
  have h108_p3 : 108 ≤ p3 := Nat.le_trans h108_p2 hp2_p3
  have h108_p4 : 108 ≤ p4 := Nat.le_trans h108_p3 hp3_p4
  have h108_q0 : 108 ≤ q0 := Nat.le_trans h108_p4 hp4_q0
  have h108_q1 : 108 ≤ q1 := Nat.le_trans h108_q0 hq0_q1
  have h108_r  : 108 ≤ r  := Nat.le_trans h108_q1 hq1_r
  obtain ⟨fOpp, mOpp, hfOpp, hlOpp, hgetOpp, hltOpp, hfOpp_eq⟩ := fold_diffCBlock cfg axis (fin6Of opp) aC
    (by rw [gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gC0 _ (Nat.lt_trans (fin6Of opp).isLt (by decide))]; exact hy0 (fin6Of opp))
    (by rw [gC0 20 (by decide)]; exact h4m) (by rw [gC0 21 (by decide)]; exact hg0)
    (by rw [gC0 22 (by decide)]; exact hg1) hC104 hC105 hC106 (by rw [hlC])
  rw [hlC] at hfOpp hlOpp hgetOpp hltOpp; rw [← hblOpp_1] at hfOpp hlOpp hltOpp; rw [← hdOpp_eq] at hgetOpp hltOpp
  set aP1 := (fOpp :: mOpp) ++ aC
  have gP1 : ∀ idx < 108, idxGetG aP1 idx = idxGetG aC idx := fun idx hi => idxGetG_append _ aC idx (by rw [hlC]; exact hi)
  have hlP1 : aP1.length = p1 := by rw [hp1, show aP1.length = (fOpp :: mOpp).length + aC.length from List.length_append .., hlOpp, hlC, Nat.add_comm]
  obtain ⟨fA1, mA1, hfA1, hlA1, hgetA1, hltA1, hfA1_eq⟩ := fold_diffCBlock cfg axis (fin6Of a1) aP1
    (by rw [gP1 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP1 _ (Nat.lt_trans (fin6Of a1).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of a1).isLt (by decide))]; exact hy0 (fin6Of a1))
    (by rw [gP1 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP1 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP1 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP1 104 (by decide)]; exact hC104) (by rw [gP1 105 (by decide)]; exact hC105)
    (by rw [gP1 106 (by decide)]; exact hC106) (by rw [hlP1]; exact h108_p1)
  rw [hlP1] at hfA1 hlA1 hgetA1 hltA1; rw [← hblA1_1] at hfA1 hlA1 hltA1; rw [← hdA1_eq] at hgetA1 hltA1
  set aP2 := (fA1 :: mA1) ++ aP1
  have gP2 : ∀ idx < 108, idxGetG aP2 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP1 idx (by rw [hlP1]; exact Nat.lt_of_lt_of_le hi h108_p1), gP1 idx hi]
  have hlP2 : aP2.length = p2 := by rw [hp2, show aP2.length = (fA1 :: mA1).length + aP1.length from List.length_append .., hlA1, hlP1, Nat.add_comm]
  obtain ⟨fA2, mA2, hfA2, hlA2, hgetA2, hltA2, hfA2_eq⟩ := fold_diffCBlock cfg axis (fin6Of a2) aP2
    (by rw [gP2 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP2 _ (Nat.lt_trans (fin6Of a2).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of a2).isLt (by decide))]; exact hy0 (fin6Of a2))
    (by rw [gP2 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP2 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP2 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP2 104 (by decide)]; exact hC104) (by rw [gP2 105 (by decide)]; exact hC105)
    (by rw [gP2 106 (by decide)]; exact hC106) (by rw [hlP2]; exact h108_p2)
  rw [hlP2] at hfA2 hlA2 hgetA2 hltA2; rw [← hblA2_1] at hfA2 hlA2 hltA2; rw [← hdA2_eq] at hgetA2 hltA2
  set aP3 := (fA2 :: mA2) ++ aP2
  have gP3 : ∀ idx < 108, idxGetG aP3 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP2 idx (by rw [hlP2]; exact Nat.lt_of_lt_of_le hi h108_p2), gP2 idx hi]
  have hlP3 : aP3.length = p3 := by rw [hp3, show aP3.length = (fA2 :: mA2).length + aP2.length from List.length_append .., hlA2, hlP2, Nat.add_comm]
  obtain ⟨fB1, mB1, hfB1, hlB1, hgetB1, hltB1, hfB1_eq⟩ := fold_diffCBlock cfg axis (fin6Of b1) aP3
    (by rw [gP3 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP3 _ (Nat.lt_trans (fin6Of b1).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of b1).isLt (by decide))]; exact hy0 (fin6Of b1))
    (by rw [gP3 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP3 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP3 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP3 104 (by decide)]; exact hC104) (by rw [gP3 105 (by decide)]; exact hC105)
    (by rw [gP3 106 (by decide)]; exact hC106) (by rw [hlP3]; exact h108_p3)
  rw [hlP3] at hfB1 hlB1 hgetB1 hltB1; rw [← hblB1_1] at hfB1 hlB1 hltB1; rw [← hdB1_eq] at hgetB1 hltB1
  set aP4 := (fB1 :: mB1) ++ aP3
  have gP4 : ∀ idx < 108, idxGetG aP4 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP3 idx (by rw [hlP3]; exact Nat.lt_of_lt_of_le hi h108_p3), gP3 idx hi]
  have hlP4 : aP4.length = p4 := by rw [hp4, show aP4.length = (fB1 :: mB1).length + aP3.length from List.length_append .., hlB1, hlP3, Nat.add_comm]
  obtain ⟨fB2, mB2, hfB2, hlB2, hgetB2, hltB2, hfB2_eq⟩ := fold_diffCBlock cfg axis (fin6Of b2) aP4
    (by rw [gP4 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP4 _ (Nat.lt_trans (fin6Of b2).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of b2).isLt (by decide))]; exact hy0 (fin6Of b2))
    (by rw [gP4 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP4 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP4 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP4 104 (by decide)]; exact hC104) (by rw [gP4 105 (by decide)]; exact hC105)
    (by rw [gP4 106 (by decide)]; exact hC106) (by rw [hlP4]; exact h108_p4)
  rw [hlP4] at hfB2 hlB2 hgetB2 hltB2; rw [← hblB2_1] at hfB2 hlB2 hltB2; rw [← hdB2_eq] at hgetB2 hltB2
  set aQ0 := (fB2 :: mB2) ++ aP4
  have gQ0 : ∀ idx < 108, idxGetG aQ0 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP4 idx (by rw [hlP4]; exact Nat.lt_of_lt_of_le hi h108_p4), gP4 idx hi]
  have hlQ0 : aQ0.length = q0 := by rw [hq0, show aQ0.length = (fB2 :: mB2).length + aP4.length from List.length_append .., hlB2, hlP4, Nat.add_comm]
  -- Fold `upsA` and `upsB`:
  have h6lt : ∀ k < 6, 6 + k < 50 := fun k hk => Nat.lt_trans (Nat.add_lt_add_left hk 6) (by decide)
  obtain ⟨fUA, mUA, hfUA, hlUA, hfUA_eq⟩ := fold_restUpsBlock aQ0
    (xa := 6 + axis.val) (xb := 6 + a1) (xc := 6 + a2) (c4 := 16)
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ axis.isLt) (by decide)), gC0 _ (h6lt _ axis.isLt)]; exact hx0 axis)
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ ha1) (by decide)), gC0 _ (h6lt _ ha1), ← hf_val a1 ha1]; exact hx0 (fin6Of a1))
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ ha2) (by decide)), gC0 _ (h6lt _ ha2), ← hf_val a2 ha2]; exact hx0 (fin6Of a2))
    (by rw [gQ0 16 (by decide), gC0 16 (by decide)]; exact hc4)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ axis.isLt) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ ha1) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ ha2) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (by decide) h108_q0)
  rw [hlQ0] at hfUA
  set aQ1 := (fUA :: mUA) ++ aQ0
  have hlQ1 : aQ1.length = q1 := by rw [hq1, show aQ1.length = (fUA :: mUA).length + aQ0.length from List.length_append .., hlUA, hlQ0, Nat.add_comm]
  have gQ1 : ∀ idx < 108, idxGetG aQ1 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aQ0 idx (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hi h108_q0), gQ0 idx hi]
  obtain ⟨fUB, mUB, hfUB, hlUB, hfUB_eq⟩ := fold_restUpsBlock aQ1
    (xa := 6 + axis.val) (xb := 6 + b1) (xc := 6 + b2) (c4 := 16)
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ axis.isLt) (by decide)), gC0 _ (h6lt _ axis.isLt)]; exact hx0 axis)
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ hb1) (by decide)), gC0 _ (h6lt _ hb1), ← hf_val b1 hb1]; exact hx0 (fin6Of b1))
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ hb2) (by decide)), gC0 _ (h6lt _ hb2), ← hf_val b2 hb2]; exact hx0 (fin6Of b2))
    (by rw [gQ1 16 (by decide), gC0 16 (by decide)]; exact hc4)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ axis.isLt) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ hb1) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ hb2) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (by decide) h108_q1)
  rw [hlQ1] at hfUB
  set aR := (fUB :: mUB) ++ aQ1
  have hlR : aR.length = r := by rw [hr, show aR.length = (fUB :: mUB).length + aQ1.length from List.length_append .., hlUB, hlQ1, Nat.add_comm]
  have gR : ∀ idx < 108, idxGetG aR idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aQ1 idx (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hi h108_q1), gQ1 idx hi]
  -- Lookups in `aR` for `dOpp, dA1, dA2, dB1, dB2, idxUpsA, idxUpsB` and `dX_*`:
  have hltOpp' : dOpp < p1 := hp1 ▸ hltOpp
  have hltA1'  : dA1 < p2  := hp2 ▸ hltA1
  have hltA2'  : dA2 < p3  := hp3 ▸ hltA2
  have hltB1'  : dB1 < p4  := hp4 ▸ hltB1
  have hltB2'  : dB2 < q0  := hq0 ▸ hltB2
  have hR_dOpp : idxGetG aR dOpp = some fOpp := by
    rw [idxGetG_append _ aQ1 dOpp (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1))))),
        idxGetG_append _ aQ0 dOpp (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 hp4_q0)))),
        idxGetG_append _ aP4 dOpp (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 hp3_p4))),
        idxGetG_append _ aP3 dOpp (by rw [hlP3]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 hp2_p3)),
        idxGetG_append _ aP2 dOpp (by rw [hlP2]; exact Nat.lt_of_lt_of_le hltOpp' hp1_p2),
        idxGetG_append _ aP1 dOpp (by rw [hlP1]; exact hltOpp')]; exact hgetOpp
  have hR_dA1 : idxGetG aR dA1 = some fA1 := by
    rw [idxGetG_append _ aQ1 dA1 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1)))),
        idxGetG_append _ aQ0 dA1 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 hp4_q0))),
        idxGetG_append _ aP4 dA1 (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 hp3_p4)),
        idxGetG_append _ aP3 dA1 (by rw [hlP3]; exact Nat.lt_of_lt_of_le hltA1' hp2_p3),
        idxGetG_append _ aP2 dA1 (by rw [hlP2]; exact hltA1')]; exact hgetA1
  have hR_dA2 : idxGetG aR dA2 = some fA2 := by
    rw [idxGetG_append _ aQ1 dA2 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltA2' (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1))),
        idxGetG_append _ aQ0 dA2 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltA2' (Nat.le_trans hp3_p4 hp4_q0)),
        idxGetG_append _ aP4 dA2 (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltA2' hp3_p4),
        idxGetG_append _ aP3 dA2 (by rw [hlP3]; exact hltA2')]; exact hgetA2
  have hR_dB1 : idxGetG aR dB1 = some fB1 := by
    rw [idxGetG_append _ aQ1 dB1 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltB1' (Nat.le_trans hp4_q0 hq0_q1)),
        idxGetG_append _ aQ0 dB1 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltB1' hp4_q0),
        idxGetG_append _ aP4 dB1 (by rw [hlP4]; exact hltB1')]; exact hgetB1
  have hR_dB2 : idxGetG aR dB2 = some fB2 := by
    rw [idxGetG_append _ aQ1 dB2 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltB2' hq0_q1),
        idxGetG_append _ aQ0 dB2 (by rw [hlQ0]; exact hltB2')]; exact hgetB2
  have hR_uA : idxGetG aR (q0 + 5) = some fUA := by
    rw [idxGetG_append _ aQ1 (q0 + 5) (by rw [hlQ1, hq1]; exact Nat.add_lt_add_left (by decide) q0),
        show q0 + 5 = aQ0.length + mUA.length from by simp only [List.length_cons] at hlUA; rw [hlQ0]; omega]
    exact get_head_ox fUA mUA aQ0
  have hR_uB : idxGetG aR (q1 + 5) = some fUB := by
    rw [show q1 + 5 = aQ1.length + mUB.length from by simp only [List.length_cons] at hlUB; rw [hlQ1]; omega]
    exact get_head_ox fUB mUB aQ1
  obtain ⟨fDxAx, hDxAx, hDxAx_eq⟩ := hgetDX axis.val axis.isLt
  obtain ⟨fDxDa1, hDxDa1, hDxDa1_eq⟩ := hgetDX da1 hda1
  obtain ⟨fDxDa2, hDxDa2, hDxDa2_eq⟩ := hgetDX da2 hda2
  obtain ⟨fDxDb1, hDxDb1, hDxDb1_eq⟩ := hgetDX db1 hdb1
  obtain ⟨fDxDb2, hDxDb2, hDxDb2_eq⟩ := hgetDX db2 hdb2
  obtain ⟨fDxOpp, hDxOpp, hDxOpp_eq⟩ := hgetDX opp hopp
  -- Fold `algBlk` (23 nodes, `r+0..r+22`):
  obtain ⟨al0, hal0⟩ := opaque_fn (fun x => x axis * fDxAx x)
  obtain ⟨al1, hal1⟩ := opaque_fn (fun x => al0 x * ((qrToQ cfg.gQ : ℝ) / 12))
  obtain ⟨al2, hal2⟩ := opaque_fn (fun x => fOpp x * x (fin6Of opp))
  obtain ⟨al3, hal3⟩ := opaque_fn (fun x => al2 x * (2 : ℝ))
  obtain ⟨al4, hal4⟩ := opaque_fn (fun x => al1 x + al3 x)
  obtain ⟨al5, hal5⟩ := opaque_fn (fun x => fA1 x * x (fin6Of a1))
  obtain ⟨al6, hal6⟩ := opaque_fn (fun x => al5 x * fDxDa1 x)
  obtain ⟨al7, hal7⟩ := opaque_fn (fun x => fA2 x * x (fin6Of a2))
  obtain ⟨al8, hal8⟩ := opaque_fn (fun x => al7 x * fDxDa2 x)
  obtain ⟨al9, hal9⟩ := opaque_fn (fun x => al6 x + al8 x)
  obtain ⟨al10, hal10⟩ := opaque_fn (fun x => (fUA x)⁻¹)
  obtain ⟨al11, hal11⟩ := opaque_fn (fun x => al9 x * al10 x)
  obtain ⟨al12, hal12⟩ := opaque_fn (fun x => al11 x * (2 : ℝ))
  obtain ⟨al13, hal13⟩ := opaque_fn (fun x => al4 x - al12 x)
  obtain ⟨al14, hal14⟩ := opaque_fn (fun x => fB1 x * x (fin6Of b1))
  obtain ⟨al15, hal15⟩ := opaque_fn (fun x => al14 x * fDxDb1 x)
  obtain ⟨al16, hal16⟩ := opaque_fn (fun x => fB2 x * x (fin6Of b2))
  obtain ⟨al17, hal17⟩ := opaque_fn (fun x => al16 x * fDxDb2 x)
  obtain ⟨al18, hal18⟩ := opaque_fn (fun x => al15 x + al17 x)
  obtain ⟨al19, hal19⟩ := opaque_fn (fun x => (fUB x)⁻¹)
  obtain ⟨al20, hal20⟩ := opaque_fn (fun x => al18 x * al19 x)
  obtain ⟨al21, hal21⟩ := opaque_fn (fun x => al20 x * (2 : ℝ))
  obtain ⟨al22, hal22⟩ := opaque_fn (fun x => al13 x - al21 x)
  set mAlg : List ((Fin 6 → ℝ) → ℝ) :=
    [al22, al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0]
  have halg : FoldI evalOxFunI
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] aR = some (mAlg ++ aR) := by
    have goR : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < r → idxGetG (m ++ aR) idx = idxGetG aR idx :=
      fun m idx hi => idxGetG_append m aR idx (by rw [hlR]; exact hi)
    have hlt108 : ∀ k < 6, k < 108 := fun k hk => Nat.lt_trans hk (by decide)
    have hlt50k : ∀ k < 6, k < 50 := fun k hk => Nat.lt_trans hk (by decide)
    have hdxlt : ∀ k < 6, 58 + 9 * k < 108 := fun k hk => by
      have : 9 * k ≤ 45 := Nat.mul_le_mul_left 9 (Nat.lt_succ_iff.mp hk)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left this 58) (by decide)
    have hlt_aR : dOpp < r ∧ dA1 < r ∧ dA2 < r ∧ dB1 < r ∧ dB2 < r :=
      ⟨Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r))))),
       Nat.lt_of_lt_of_le hltA1'  (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r)))),
       Nat.lt_of_lt_of_le hltA2'  (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r))),
       Nat.lt_of_lt_of_le hltB1'  (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r)),
       Nat.lt_of_lt_of_le hltB2'  (Nat.le_trans hq0_q1 hq1_r)⟩
    have s0 : evalOxFunI aR (mk2 4 axis.val (58 + 9 * axis.val)) = some al0 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [gR _ (hlt108 _ axis.isLt), gC0 _ (hlt50k _ axis.isLt), hy0 axis, gR _ (hdxlt _ axis.isLt), hDxAx, hal0]
    have s1 : evalOxFunI ([al0] ++ aR) (mk2 4 r 107) = some al1 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r = aR.length + [].length from by rw [hlR]; rfl, get_head_ox al0 [] aR,
          goR _ 107 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 107 (by decide), hC107, hal1]
    have s2 : evalOxFunI ([al1, al0] ++ aR) (mk2 4 dOpp opp) = some al2 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ dOpp hlt_aR.1, hR_dOpp, goR _ opp (Nat.lt_of_lt_of_le (hlt108 opp hopp) h108_r),
          gR _ (hlt108 opp hopp), gC0 _ (hlt50k opp hopp), ← hf_val opp hopp, hy0 (fin6Of opp), hal2]
    have s3 : evalOxFunI ([al2, al1, al0] ++ aR) (mk2 4 (r + 2) 14) = some al3 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 2 = aR.length + [al1, al0].length from by rw [hlR]; rfl, get_head_ox al2 _ aR,
          goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal3]
    have s4 : evalOxFunI ([al3, al2, al1, al0] ++ aR) (mk2 2 (r + 1) (r + 3)) = some al4 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 1 = aR.length + [al0].length from by rw [hlR]; rfl, get_in_m_ox [al3, al2] [al0] aR al1,
          show r + 3 = aR.length + [al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al3 _ aR, hal4]
    have s5 : evalOxFunI ([al4, al3, al2, al1, al0] ++ aR) (mk2 4 dA1 a1) = some al5 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ dA1 hlt_aR.2.1, hR_dA1, goR _ a1 (Nat.lt_of_lt_of_le (hlt108 a1 ha1) h108_r),
          gR _ (hlt108 a1 ha1), gC0 _ (hlt50k a1 ha1), ← hf_val a1 ha1, hy0 (fin6Of a1), hal5]
    have s6 : evalOxFunI ([al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 5) (58 + 9 * da1)) = some al6 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 5 = aR.length + [al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al5 _ aR,
          goR _ (58 + 9 * da1) (Nat.lt_of_lt_of_le (hdxlt da1 hda1) h108_r), gR _ (hdxlt da1 hda1), hDxDa1, hal6]
    have s7 : evalOxFunI ([al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dA2 a2) = some al7 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ dA2 hlt_aR.2.2.1, hR_dA2, goR _ a2 (Nat.lt_of_lt_of_le (hlt108 a2 ha2) h108_r),
          gR _ (hlt108 a2 ha2), gC0 _ (hlt50k a2 ha2), ← hf_val a2 ha2, hy0 (fin6Of a2), hal7]
    have s8 : evalOxFunI ([al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 7) (58 + 9 * da2)) = some al8 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 7 = aR.length + [al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al7 _ aR,
          goR _ (58 + 9 * da2) (Nat.lt_of_lt_of_le (hdxlt da2 hda2) h108_r), gR _ (hdxlt da2 hda2), hDxDa2, hal8]
    have s9 : evalOxFunI ([al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 2 (r + 6) (r + 8)) = some al9 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 6 = aR.length + [al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al8, al7] _ aR al6,
          show r + 8 = aR.length + [al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al8 _ aR, hal9]
    have s10 : evalOxFunI ([al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 5 (q0 + 5) 0) = some al10 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ (q0 + 5) (Nat.lt_of_lt_of_le (hq1 ▸ Nat.add_lt_add_left (by decide) q0) hq1_r), hR_uA, hal10]
    have s11 : evalOxFunI ([al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 9) (r + 10)) = some al11 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 9 = aR.length + [al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al10] _ aR al9,
          show r + 10 = aR.length + [al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al10 _ aR, hal11]
    have s12 : evalOxFunI ([al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 11) 14) = some al12 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 11 = aR.length + [al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al11 _ aR,
          goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal12]
    have s13 : evalOxFunI ([al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 3 (r + 4) (r + 12)) = some al13 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 4 = aR.length + [al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al12, al11, al10, al9, al8, al7, al6, al5] _ aR al4,
          show r + 12 = aR.length + [al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al12 _ aR, hal13]
    have s14 : evalOxFunI ([al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dB1 b1) = some al14 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ dB1 hlt_aR.2.2.2.1, hR_dB1, goR _ b1 (Nat.lt_of_lt_of_le (hlt108 b1 hb1) h108_r),
          gR _ (hlt108 b1 hb1), gC0 _ (hlt50k b1 hb1), ← hf_val b1 hb1, hy0 (fin6Of b1), hal14]
    have s15 : evalOxFunI ([al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 14) (58 + 9 * db1)) = some al15 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 14 = aR.length + [al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al14 _ aR, goR _ (58 + 9 * db1) (Nat.lt_of_lt_of_le (hdxlt db1 hdb1) h108_r), gR _ (hdxlt db1 hdb1), hDxDb1, hal15]
    have s16 : evalOxFunI ([al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dB2 b2) = some al16 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ dB2 hlt_aR.2.2.2.2, hR_dB2, goR _ b2 (Nat.lt_of_lt_of_le (hlt108 b2 hb2) h108_r),
          gR _ (hlt108 b2 hb2), gC0 _ (hlt50k b2 hb2), ← hf_val b2 hb2, hy0 (fin6Of b2), hal16]
    have s17 : evalOxFunI ([al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 16) (58 + 9 * db2)) = some al17 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 16 = aR.length + [al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al16 _ aR, goR _ (58 + 9 * db2) (Nat.lt_of_lt_of_le (hdxlt db2 hdb2) h108_r), gR _ (hdxlt db2 hdb2), hDxDb2, hal17]
    have s18 : evalOxFunI ([al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 2 (r + 15) (r + 17)) = some al18 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 15 = aR.length + [al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al17, al16] _ aR al15,
          show r + 17 = aR.length + [al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al17 _ aR, hal18]
    have s19 : evalOxFunI ([al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 5 (q1 + 5) 0) = some al19 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [goR _ (q1 + 5) (hr ▸ Nat.add_lt_add_left (by decide) q1), hR_uB, hal19]
    have s20 : evalOxFunI ([al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 18) (r + 19)) = some al20 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 18 = aR.length + [al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al19] _ aR al18,
          show r + 19 = aR.length + [al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al19 _ aR, hal20]
    have s21 : evalOxFunI ([al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 20) 14) = some al21 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 20 = aR.length + [al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al20 _ aR, goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal21]
    have s22 : evalOxFunI ([al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 3 (r + 13) (r + 21)) = some al22 := by
      simp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [show r + 13 = aR.length + [al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al21, al20, al19, al18, al17, al16, al15, al14] _ aR al13,
          show r + 21 = aR.length + [al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al21 _ aR, hal22]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
          (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
            (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 rfl))))))))))))))))))))))
  set aS := mAlg ++ aR
  have hlS : aS.length = sPos := by rw [hsPos, show aS.length = mAlg.length + aR.length from List.length_append .., hlR]; exact Nat.add_comm 23 r
  have gS : ∀ idx < 108, idxGetG aS idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append mAlg aR idx (by rw [hlR]; exact Nat.lt_of_lt_of_le hi h108_r), gR idx hi]
  have hgetAlg : idxGetG aS (r + 22) = some al22 := by
    rw [show r + 22 = aR.length + [al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl]
    exact get_head_ox al22 _ aR
  -- Fold optional `dihBlk`:
  set dB := restDihFromDx4Block axis.val (58 + 9 * opp) 49 12 13 17 18 (dihShift % 4) sPos
  have hdihFold : ∃ (fAD : (Fin 6 → ℝ) → ℝ) (mD : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI dihBlk aS = some (mD ++ aS) ∧
      mD.length = dihBlk.length ∧
      idxGetG (mD ++ aS) idxAfterDih = some fAD ∧
      (mD ++ aS).head? = some fAD ∧
      idxAfterDih < sPos + dihBlk.length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        0 < x axis → (needSqrt = true → 0 < deltaXY x) →
        (∀ nd ∈ dihBlk, nd.op = 5 → ∀ f, idxGetG (tail ++ (mD ++ aS)) nd.a = some f → 0 < f x) →
        fAD x = al22 x + (if cfg.lmMask axis then Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R * (-(qrToQ cfg.gQ : ℝ))) else 0)) := by
    rw [hdihBlk_1, hidxAD_eq]; unfold derivDihPair
    cases hlm : cfg.lmMask axis
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.add_zero]
      refine ⟨al22, [], rfl, rfl, hgetAlg, rfl, by rw [hsPos]; exact Nat.add_lt_add_left (by decide) r, fun _ _ _ _ _ => by ring⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnsT : needSqrt = true := by simp [needSqrt, hlm]
      have h108_sPos : 108 ≤ sPos := hsPos ▸ Nat.le_trans h108_r (Nat.le_add_right r 23)
      have h58_opp : 58 + 9 * opp < 108 := by
        have : 9 * opp ≤ 45 := Nat.mul_le_mul_left 9 (Nat.lt_succ_iff.mp hopp)
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left this 58) (by decide)
      obtain ⟨fd, md, hfd, hld, hfd_eq⟩ := fold_restDihFromDx4Block aS
        (yEdge := axis.val) (dx4Idx := 58 + 9 * opp) (twoSD := 49)
        (c0 := 12) (c1 := 13) (pPi2 := 17) (pPi4 := 18) (sm := dihShift % 4)
        (by rw [gS _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
        (by rw [gS _ h58_opp]; exact hDxOpp)
        (by rw [gS 49 (by decide), gC0 49 (by decide)]; exact h2sD0)
        (by rw [gS 12 (by decide), gC0 12 (by decide)]; exact hc0)
        (by rw [gS 13 (by decide), gC0 13 (by decide)]; exact hc1)
        (by rw [gS 17 (by decide), gC0 17 (by decide)]; exact hPi2)
        (by rw [gS 18 (by decide), gC0 18 (by decide)]; exact hPi4)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le h58_opp h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
      rw [hlS] at hfd hld hfd_eq
      set aDih := (fd :: md) ++ aS
      set uPos := sPos + dB.length
      have hld' : (fd :: md).length = dB.length := hld
      have hlDih : aDih.length = uPos := by rw [show aDih.length = (fd :: md).length + aS.length from List.length_append .., hld', hlS, Nat.add_comm]
      have hpos_dB : 0 < dB.length := by unfold dB restDihFromDx4Block; split_ifs <;> simp
      have hsPos_le_uPos : sPos ≤ uPos := Nat.le_add_right sPos dB.length
      have h108_uPos : 108 ≤ uPos := Nat.le_trans h108_sPos hsPos_le_uPos
      have huPos_pos : 0 < uPos := Nat.add_pos_right sPos hpos_dB
      have hgetFd : idxGetG aDih (uPos - 1) = some fd := by
        rw [show uPos - 1 = aS.length + md.length from by
          rw [hlS, show uPos = sPos + dB.length from rfl, ← hld', List.length_cons, ← Nat.add_assoc]
          exact Nat.add_sub_cancel _ 1]
        exact get_head_ox fd md aS
      have hnegG_eq : ((tQR (OxI.QR.neg cfg.gQ)).toQ : ℝ) = -(qrToQ cfg.gQ : ℝ) := by
        unfold qrToQ tQR QR.toQ OxI.QR.neg; simp [neg_div]
      obtain ⟨dm0, hdm0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => -(qrToQ cfg.gQ : ℝ))
      obtain ⟨dm1, hdm1⟩ := opaque_fn (fun x => gchi1R * dm0 x)
      obtain ⟨dm2, hdm2⟩ := opaque_fn (fun x => fsD x * fd x)
      obtain ⟨dm3, hdm3⟩ := opaque_fn (fun x => dm2 x * dm1 x)
      obtain ⟨dm4, hdm4⟩ := opaque_fn (fun x => al22 x + dm3 x)
      set mMul : List ((Fin 6 → ℝ) → ℝ) := [dm4, dm3, dm2, dm1, dm0]
      have hmul : FoldI evalOxFunI
          [mkc (OxI.QR.neg cfg.gQ), mk2 4 22 uPos, mk2 4 48 (uPos - 1),
           mk2 4 (uPos + 2) (uPos + 1), mk2 2 (r + 22) (uPos + 3)] aDih = some (mMul ++ aDih) := by
        have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < uPos → idxGetG (m ++ aDih) idx = idxGetG aDih idx :=
          fun m idx hi => idxGetG_append m aDih idx (by rw [hlDih]; exact hi)
        have s0 : evalOxFunI aDih (mkc (OxI.QR.neg cfg.gQ)) = some dm0 := by simp only [evalOxFunI, evalOxFun, tNNode, mkc, hnegG_eq, hdm0]
        have s1 : evalOxFunI ([dm0] ++ aDih) (mk2 4 22 uPos) = some dm1 := by
          simp only [evalOxFunI, evalOxFun, tNNode, mk2]
          rw [goD _ 22 (Nat.lt_of_lt_of_le (by decide) h108_uPos),
              idxGetG_append _ aS 22 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos),
              gS 22 (by decide), gC0 22 (by decide), hg1,
              show uPos = aDih.length + [].length from by rw [hlDih]; rfl, get_head_ox dm0 [] aDih, hdm1]
        have s2 : evalOxFunI ([dm1, dm0] ++ aDih) (mk2 4 48 (uPos - 1)) = some dm2 := by
          simp only [evalOxFunI, evalOxFun, tNNode, mk2]
          rw [goD _ 48 (Nat.lt_of_lt_of_le (by decide) h108_uPos),
              idxGetG_append _ aS 48 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos),
              gS 48 (by decide), gC0 48 (by decide), hsD0,
              goD _ (uPos - 1) (Nat.sub_lt huPos_pos Nat.zero_lt_one), hgetFd, hdm2]
        have s3 : evalOxFunI ([dm2, dm1, dm0] ++ aDih) (mk2 4 (uPos + 2) (uPos + 1)) = some dm3 := by
          simp only [evalOxFunI, evalOxFun, tNNode, mk2]
          rw [show uPos + 2 = aDih.length + [dm1, dm0].length from by rw [hlDih]; rfl, get_head_ox dm2 _ aDih,
              show uPos + 1 = aDih.length + [dm0].length from by rw [hlDih]; rfl, get_in_m_ox [dm2] [dm0] aDih dm1, hdm3]
        have s4 : evalOxFunI ([dm3, dm2, dm1, dm0] ++ aDih) (mk2 2 (r + 22) (uPos + 3)) = some dm4 := by
          simp only [evalOxFunI, evalOxFun, tNNode, mk2]
          rw [goD _ (r + 22) (Nat.lt_of_lt_of_le (hsPos ▸ Nat.add_lt_add_left (by decide) r) hsPos_le_uPos),
              idxGetG_append _ aS (r + 22) (by rw [hlS, hsPos]; exact Nat.add_lt_add_left (by decide) r), hgetAlg,
              show uPos + 3 = aDih.length + [dm2, dm1, dm0].length from by rw [hlDih]; rfl, get_head_ox dm3 _ aDih, hdm4]
        exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 rfl))))
      refine ⟨dm4, mMul ++ (fd :: md), ?_, ?_, ?_, rfl,
        by simp only [List.length_append, List.length_cons, List.length_nil]; rw [← Nat.add_assoc]; exact Nat.add_lt_add_left (by decide) _, ?_⟩
      · simpa [aDih, List.append_assoc] using fold_append_chain hfd hmul
      · rw [List.length_append, hld', List.length_append]; simp only [mMul, List.length_cons, List.length_nil]; exact Nat.add_comm _ _
      · rw [show (mMul ++ (fd :: md)) ++ aS = mMul ++ aDih by simp [aDih, List.append_assoc]]
        rw [show sPos + dB.length + 4 = aDih.length + [dm3, dm2, dm1, dm0].length from by rw [hlDih]; rfl]
        exact get_head_ox dm4 _ aDih
      · intro tail x hposAx hdelFn hinv
        have hdel := hdelFn hnsT
        have hfdv := hfd_eq (tail ++ mMul) x (fun nd hnd hop f hf => by
          refine hinv nd (List.mem_append_left _ hnd) hop f ?_
          simpa [aDih, List.append_assoc] using hf)
        have hdih_eq : fd x = dihYPerm axis.val x := by
          rw [hfdv, hDxOpp_eq, (hsD_eq hnsT x).2]
          have hfin : ∀ {y1 y2 y3 y4 y5 y6 : ℝ}, 0 < y1 →
              deltaXY x = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
              dXPartY opp x = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
              Real.pi / 2 + Real.arctan (-(dXPartY opp x) * (y1 * (Real.sqrt (deltaXY x) * 2))⁻¹) =
                dihY y1 y2 y3 y4 y5 y6 := by
            intro y1 y2 y3 y4 y5 y6 hy1 hdeq hd4eq
            rw [hd4eq, hdeq]; rw [hdeq] at hdel
            rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hdel]
            rw [show Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
                y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2) by
              rw [sqrt_4_mul_sq_mul hy1 (le_of_lt hdel)]; ring]
          fin_cases axis
          · exact hfin hposAx rfl
              (by change dXPartY 3 x = deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5); exact dXPartY_eq_dX4_3 x)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3); unfold deltaXY deltaX; ring)
              (by change dXPartY 4 x = deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3); exact (dXPartY_eq_dX4_4 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4); unfold deltaXY deltaX; ring)
              (by change dXPartY 5 x = deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4); exact (dXPartY_eq_dX4_5 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1); unfold deltaXY deltaX; ring)
              (by change dXPartY 0 x = deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1); exact (dXPartY_eq_dX4_0 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2); unfold deltaXY deltaX; ring)
              (by change dXPartY 1 x = deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2); exact (dXPartY_eq_dX4_1 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1); unfold deltaXY deltaX; ring)
              (by change dXPartY 2 x = deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1); exact (dXPartY_eq_dX4_2 x).symm)
        simp only [hdm4, hdm3, hdm2, hdm1, hdm0, (hsD_eq hnsT x).1, hdih_eq]
  obtain ⟨fAD, mD, hfD, hlmD, hgetAD, hhdAD, hltAD, hfAD_eq⟩ := hdihFold
  set aT := mD ++ aS
  have hlT : aT.length = tPos := by rw [htPos, show aT.length = mD.length + aS.length from List.length_append .., hlmD, hlS, Nat.add_comm]
  -- Fold optional `bumpBlk`:
  have hbmpFold : ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bmpN aT = some (ff :: fs) ∧
      (∃ mpre, ff :: fs = mpre ++ aT) ∧
      (∀ x, (needSqrt = true → 0 < deltaXY x) →
        ff x = fAD x + (if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
          let coef : ℝ := if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ)
          Real.sqrt (deltaXY x) * ((x axis * (1 / 2) - 63 / 50) * coef) else 0)) := by
    rw [hbmp_eq]; unfold derivBmpBlk
    by_cases hbb : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) = true
    · simp only [hbb, ↓reduceIte]
      have hnsT : needSqrt = true := by simp [needSqrt, hbb]
      have chalf : ((tQR ⟨1, 1⟩).toQ : ℝ) = 1 / 2 := by unfold tQR QR.toQ; norm_num
      have c63 : ((tQR ⟨63, 49⟩).toQ : ℝ) = 63 / 50 := by unfold tQR QR.toQ; norm_num
      have ccoef : ((tQR (if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩)).toQ : ℝ) =
          if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ) := by
        split_ifs <;> (unfold tQR QR.toQ; norm_num)
      obtain ⟨bp0, hbp0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 : ℝ) / 2)
      obtain ⟨bp1, hbp1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (63 : ℝ) / 50)
      obtain ⟨bp2, hbp2⟩ := opaque_fn (fun x => x axis * bp0 x)
      obtain ⟨bp3, hbp3⟩ := opaque_fn (fun x => bp2 x - bp1 x)
      obtain ⟨bp4, hbp4⟩ := opaque_fn (fun _ : Fin 6 → ℝ => if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ))
      obtain ⟨bp5, hbp5⟩ := opaque_fn (fun x => bp3 x * bp4 x)
      obtain ⟨bp6, hbp6⟩ := opaque_fn (fun x => fsD x * bp5 x)
      obtain ⟨bp7, hbp7⟩ := opaque_fn (fun x => fAD x + bp6 x)
      have h108_sPos' : 108 ≤ sPos := hsPos ▸ Nat.le_trans h108_r (Nat.le_add_right r 23)
      have hsPos_tPos : sPos ≤ tPos := htPos ▸ Nat.le_add_right sPos dihBlk.length
      have h108_tPos : 108 ≤ tPos := Nat.le_trans h108_sPos' hsPos_tPos
      have goT : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < tPos → idxGetG (m ++ aT) idx = idxGetG aT idx :=
        fun m idx hi => idxGetG_append m aT idx (by rw [hlT]; exact hi)
      have s0 : evalOxFunI aT (mkc ⟨1, 1⟩) = some bp0 := by simp only [evalOxFunI, evalOxFun, tNNode, mkc, chalf, hbp0]
      have s1 : evalOxFunI ([bp0] ++ aT) (mkc ⟨63, 49⟩) = some bp1 := by simp only [evalOxFunI, evalOxFun, tNNode, mkc, c63, hbp1]
      have s2 : evalOxFunI ([bp1, bp0] ++ aT) (mk2 4 axis.val tPos) = some bp2 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [goT _ axis.val (Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_tPos),
            idxGetG_append mD aS axis.val (by rw [hlS]; exact Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_sPos'),
            gS _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide)), hy0 axis,
            show tPos = aT.length + [].length from by rw [hlT]; rfl, get_in_m_ox [bp1] [] aT bp0, hbp2]
      have s3 : evalOxFunI ([bp2, bp1, bp0] ++ aT) (mk2 3 (tPos + 2) (tPos + 1)) = some bp3 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show tPos + 2 = aT.length + [bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp2 _ aT,
            show tPos + 1 = aT.length + [bp0].length from by rw [hlT]; rfl, get_in_m_ox [bp2] [bp0] aT bp1, hbp3]
      have s4 : evalOxFunI ([bp3, bp2, bp1, bp0] ++ aT) (mkc (if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩)) = some bp4 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mkc, ccoef, hbp4]
      have s5 : evalOxFunI ([bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 4 (tPos + 3) (tPos + 4)) = some bp5 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show tPos + 3 = aT.length + [bp2, bp1, bp0].length from by rw [hlT]; rfl, get_in_m_ox [bp4] _ aT bp3,
            show tPos + 4 = aT.length + [bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp4 _ aT, hbp5]
      have s6 : evalOxFunI ([bp5, bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 4 48 (tPos + 5)) = some bp6 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [goT _ 48 (Nat.lt_of_lt_of_le (by decide) h108_tPos),
            idxGetG_append mD aS 48 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos'),
            gS 48 (by decide), gC0 48 (by decide), hsD0,
            show tPos + 5 = aT.length + [bp4, bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp5 _ aT, hbp6]
      have s7 : evalOxFunI ([bp6, bp5, bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 2 idxAfterDih (tPos + 6)) = some bp7 := by
        simp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [goT _ idxAfterDih (htPos ▸ hltAD), hgetAD,
            show tPos + 6 = aT.length + [bp5, bp4, bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp6 _ aT, hbp7]
      refine ⟨bp7, [bp6, bp5, bp4, bp3, bp2, bp1, bp0] ++ aT,
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
          (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 rfl))))))),
        ⟨[bp7, bp6, bp5, bp4, bp3, bp2, bp1, bp0], rfl⟩,
        fun x _ => by simp [hbp7, hbp6, hbp5, hbp4, hbp3, hbp2, hbp1, hbp0, (hsD_eq hnsT x).1]⟩
    · rw [if_neg hbb]
      cases hT : aT with
      | nil => simp [aT, aS, mAlg] at hT
      | cons hd tl =>
        rw [hT] at hhdAD; simp only [List.head?_cons, Option.some.injEq] at hhdAD
        exact ⟨fAD, tl, by simp [FoldI, hhdAD], ⟨[], by simp [hhdAD]⟩, fun x _ => by rw [if_neg hbb]; ring⟩
  obtain ⟨ff, fs, hfbmp, ⟨mpre, hmpre⟩, hff_eq⟩ := hbmpFold
  have hchain : FoldI evalOxFunI
      (restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
       restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
       restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
       restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
       restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
       restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
       restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
       [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
       blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
       restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
       restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
       [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
        mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
        mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
        mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
        mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
        mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
        mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
       dihBlk ++ bmpN) [] = some (ff :: fs) :=
    fold_append_chain
      (fold_append_chain
        (fold_append_chain
          (fold_append_chain
            (fold_append_chain
              (fold_append_chain
                (fold_append_chain
                  (fold_append_chain
                    (fold_append_chain
                      (fold_append_chain
                        (fold_append_chain
                          (fold_append_chain
                            (fold_append_chain
                              (fold_append_chain
                                (fold_append_chain
                                  (fold_append_chain
                                    (fold_append_chain hpre hfdx0) hfdx1) hfdx2) hfdx3) hfdx4) hfdx5)
                            hCst) hfOpp) hfA1) hfA2) hfB1) hfB2) hfUA) hfUB) halg) hfD) hfbmp
  refine ⟨ff, fs, hchain, ?_⟩
  intro x hpos hdelFn hinv
  have hsubD : ∀ nd ∈ dihBlk, nd ∈
      restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
      restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
      restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
      restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
      restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
      restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
      [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
      blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
      restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
      restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
      dihBlk ++ bmpN := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_right _ hnd)
  have hADv := hfAD_eq mpre x (hpos axis) hdelFn (fun nd hnd hop f hf => by
    rw [← hmpre] at hf; exact hinv nd (hsubD nd hnd) hop f hf)
  simp only [hff_eq x hdelFn, hADv, hal22, hal21, hal20, hal19, hal18, hal17, hal16, hal15, hal14, hal13,
      hal12, hal11, hal10, hal9, hal8, hal7, hal6, hal5, hal4, hal3, hal2, hal1, hal0,
      hfOpp_eq, hfA1_eq, hfA2_eq, hfB1_eq, hfB2_eq, hfUA_eq, hfUB_eq,
      hDxAx_eq, hDxDa1_eq, hDxDa2_eq, hDxDb1_eq, hDxDb2_eq]
  unfold restDerivTarget; dsimp only [tab, opp, a1, a2, da1, da2, b1, b2, db1, db2]

/-- Full fold soundness of `mkRestDerivNodes axis cfg dihShift sqrts` for ALL 6 axes `0..5`! -/
theorem fold_mkRestDerivNodes (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs,
      FoldI evalOxFunI (mkRestDerivNodes axis cfg dihShift sqrts) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
        ((cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = true → 0 < deltaXY x) →
        InvPosCond (mkRestDerivNodes axis cfg dihShift sqrts) (ff :: fs) x →
        ff x = restDerivTarget axis cfg x) := by
  change (fun nodes => ∃ ff fs, FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
      ((cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = true → 0 < deltaXY x) →
      InvPosCond nodes (ff :: fs) x → ff x = restDerivTarget axis cfg x)
    (mkRestDerivNodes axis cfg dihShift sqrts)
  unfold mkRestDerivNodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  cases htab : schlafliAxisTable axis with | mk opp t1 =>
  cases t1 with | mk a1 t2 =>
  cases t2 with | mk a2 t3 =>
  cases t3 with | mk da1 t4 =>
  cases t4 with | mk da2 t5 =>
  cases t5 with | mk b1 t6 =>
  cases t6 with | mk b2 t7 =>
  cases t7 with | mk db1 db2 =>
  dsimp -zeta only
  extract_lets needSqrt pre dx0 dx1 dx2 dx3 dx4 dx5 dxIdx g12 csts finOf p0 p1 p2 p3 p4 q0 upsA idxUpsA q1 upsB idxUpsB r algBlk idxAlg sPos
  have hh := fold_mkRestDerivNodes_core axis cfg dihShift (s0, s1, s2, s3)
    (diffCBlock cfg axis (finOf opp) 104 105 106 p0).1 (diffCBlock cfg axis (finOf opp) 104 105 106 p0).2 p1 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf a1) 104 105 106 p1).1 (diffCBlock cfg axis (finOf a1) 104 105 106 p1).2 p2 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf a2) 104 105 106 p2).1 (diffCBlock cfg axis (finOf a2) 104 105 106 p2).2 p3 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf b1) 104 105 106 p3).1 (diffCBlock cfg axis (finOf b1) 104 105 106 p3).2 p4 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf b2) 104 105 106 p4).1 (diffCBlock cfg axis (finOf b2) 104 105 106 p4).2 q0 (by rw [htab]; rfl) rfl
    q1 r sPos rfl rfl rfl
    (derivDihPair axis cfg dihShift opp r sPos).1 (derivDihPair axis cfg dihShift opp r sPos).2
    (sPos + (derivDihPair axis cfg dihShift opp r sPos).1.length) (by rw [htab]) rfl
    (derivBmpBlk axis cfg (derivDihPair axis cfg dihShift opp r sPos).2
      (sPos + (derivDihPair axis cfg dihShift opp r sPos).1.length)) rfl
  simp only [htab] at hh
  exact hh

end Kepler.Nli.Engines.RestCompact
