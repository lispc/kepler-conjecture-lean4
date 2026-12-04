/-
Kepler.Text.TaylorSecond.Hess829.PolyEnc — lane `829-hessian-lean-w1` (2026-12-03).

Polynomial enclosures over a rational box (L0.2 of the soundness spec):

* `pevMono` — monomial interval evaluation (`[lo^e, hi^e]` power brackets,
  exact coefficient arithmetic, outward rounding per op);
* `pevT1`   — Taylor-1: point value at the centre `± Σ_j w_j · |∂_j p|`
  with the derivative bounds from `pevMono` of the formal partials;
* soundness: `QInterval.mem` of `Poly6.eval p x` for every `x` in the box,
  the Taylor-1 side via the kit's `taylor2N_upper`/`taylor2N_lower` and
  `partial1_eval`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Ival

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

namespace QBox

theorem c_cast (bx : QBox) (j : Fin 6) :
    ((bx.c j).toQ : ℝ) = (((bx.lo j).toQ : ℝ) + ((bx.hi j).toQ : ℝ)) / 2 := by
  have hhalf : (⟨1, 1⟩ : QR).toQ = 1 / 2 := by norm_num [QR.toQ]
  simp only [QBox.c]
  rw [toQ_mul, toQ_add, hhalf]
  push_cast
  ring

theorem w_cast (bx : QBox) (j : Fin 6) :
    ((bx.w j).toQ : ℝ) = (((bx.hi j).toQ : ℝ) - ((bx.lo j).toQ : ℝ)) / 2 := by
  have hhalf : (⟨1, 1⟩ : QR).toQ = 1 / 2 := by norm_num [QR.toQ]
  simp only [QBox.w]
  rw [toQ_mul, toQ_sub, hhalf]
  push_cast
  ring

end QBox

/-! ## Power brackets -/

/-- Rounded powers of a point: `[b^e]` enclosures. -/
def qpowI (b : QR) : ℕ → QI
  | 0 => qconst ⟨1, 0⟩
  | e + 1 => qmul (qpowI b e) (qconst b)

theorem mem_qpowI (b : QR) (e : ℕ) :
    (qpowI b e).toQI.mem (((b.toQ : ℚ) : ℝ) ^ e) := by
  induction e with
  | zero =>
      have h := mem_qconst (⟨1, 0⟩ : QR)
      have h1 : (((⟨1, 0⟩ : QR).toQ : ℚ) : ℝ) = 1 := by norm_num [QR.toQ]
      rw [pow_zero]
      rwa [h1] at h
  | succ e ih =>
      have h := mem_qmul ih (mem_qconst b)
      rw [pow_succ]
      exact h

/-- The power bracket of coordinate `j` at exponent `e` over the box:
`[⌊lo^e⌋, ⌈hi^e⌉]`. -/
def powIV (bx : QBox) (j : Fin 6) (e : ℕ) : QI :=
  ⟨(qpowI (bx.lo j) e).lo, (qpowI (bx.hi j) e).hi⟩

theorem mem_powIV (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    {x : Fin 6 → ℝ} (hx : x ∈ bx.set) (j : Fin 6) (e : ℕ) :
    (powIV bx j e).toQI.mem (x j ^ e) := by
  obtain ⟨hx0, hx1⟩ := hx j
  have hlo := mem_qpowI (bx.lo j) e
  have hhi := mem_qpowI (bx.hi j) e
  have hposr : (0:ℝ) < ((bx.lo j).toQ : ℝ) := by exact_mod_cast hpos j
  constructor
  · have h1 : (((qpowI (bx.lo j) e).lo.toQ : ℚ) : ℝ) ≤ ((bx.lo j).toQ : ℝ) ^ e := hlo.1
    have h2 : ((bx.lo j).toQ : ℝ) ^ e ≤ x j ^ e :=
      pow_le_pow_left₀ (le_of_lt hposr) hx0 e
    simpa [powIV, QI.toQI] using le_trans h1 h2
  · have h1 : x j ^ e ≤ ((bx.hi j).toQ : ℝ) ^ e :=
      pow_le_pow_left₀ (le_trans (le_of_lt hposr) hx0) hx1 e
    have h2 : ((bx.hi j).toQ : ℝ) ^ e ≤ (((qpowI (bx.hi j) e).hi.toQ : ℚ) : ℝ) := hhi.2
    simpa [powIV, QI.toQI] using le_trans h1 h2

/-! ## Monomial / table evaluation -/

/-- One monomial over a power family (left-nested, mirroring `mval`). -/
def termWith (pw : Fin 6 → ℕ → QI) (e : Mono6) (c : QR) : QI :=
  qmul (qmul (qmul (qmul (qmul (qmul (qconst c) (pw 0 (e 0))) (pw 1 (e 1)))
    (pw 2 (e 2))) (pw 3 (e 3))) (pw 4 (e 4))) (pw 5 (e 5))

/-- Table evaluation over a power family. -/
def pevWith (pw : Fin 6 → ℕ → QI) : Poly6 → QI
  | [] => qconst ⟨0, 0⟩
  | t :: tl => qadd (pevWith pw tl) (termWith pw t.1 t.2)

/-- Monomial enclosure over the box. -/
def pevMono (bx : QBox) (p : Poly6) : QI := pevWith (powIV bx) p

/-- Point evaluation at the centre. -/
def pevPoint (bx : QBox) (p : Poly6) : QI := pevWith (fun j e => qpowI (bx.c j) e) p

theorem mem_termWith' (pw : Fin 6 → ℕ → QI) {xv : Fin 6 → ℝ}
    (hpw : ∀ j e, (pw j e).toQI.mem (xv j ^ e)) (e : Mono6) (c : QR) :
    (termWith pw e c).toQI.mem (qR c * mval e xv) := by
  have h := mem_qmul (mem_qmul (mem_qmul (mem_qmul (mem_qmul (mem_qmul
    (mem_qconst c) (hpw 0 (e 0))) (hpw 1 (e 1))) (hpw 2 (e 2))) (hpw 3 (e 3)))
    (hpw 4 (e 4))) (hpw 5 (e 5))
  have hval : qR c * mval e xv
      = qR c * xv 0 ^ e 0 * xv 1 ^ e 1 * xv 2 ^ e 2 * xv 3 ^ e 3 * xv 4 ^ e 4
        * xv 5 ^ e 5 := by
    simp only [mval]
    ring
  show (termWith pw e c).toQI.mem (qR c * mval e xv)
  rw [hval]
  exact h

theorem mem_pevWith (pw : Fin 6 → ℕ → QI) {xv : Fin 6 → ℝ}
    (hpw : ∀ j e, (pw j e).toQI.mem (xv j ^ e)) (p : Poly6) :
    (pevWith pw p).toQI.mem (p.eval xv) := by
  induction p with
  | nil =>
      have h := mem_qconst (⟨0, 0⟩ : QR)
      have h1 : (((⟨0, 0⟩ : QR).toQ : ℚ) : ℝ) = 0 := by norm_num [QR.toQ]
      have h2 : Poly6.eval [] xv = 0 := rfl
      rw [h2]
      rwa [h1] at h
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      have h := mem_qadd ih (mem_termWith' pw hpw e c)
      have hval : Poly6.eval ((e, c) :: tl) xv
          = Poly6.eval tl xv + qR c * mval e xv := by
        simp only [Poly6.eval, List.map_cons, List.sum_cons]
        ring
      rw [hval]
      exact h

theorem mem_pevMono (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    {x : Fin 6 → ℝ} (hx : x ∈ bx.set) (p : Poly6) :
    (pevMono bx p).toQI.mem (p.eval x) :=
  mem_pevWith _ (fun j e => mem_powIV bx hpos hx j e) p

theorem mem_pevPoint (bx : QBox) (p : Poly6) :
    (pevPoint bx p).toQI.mem (p.eval (fun j => ((bx.c j).toQ : ℝ))) :=
  mem_pevWith _ (fun j e => mem_qpowI (bx.c j) e) p

/-! ## Taylor-1 enclosures -/

/-- The radius `Σ_j w_j · iabs(∂_j p enclosure)` (exact scalar arithmetic),
with the derivative enclosures supplied by a gradient evaluator. -/
def t1radG (bx : QBox) (grad : Poly6 → QI) (p : Poly6) : QR :=
  let s1 := (⟨0, 0⟩ : QR).add ((bx.w 0).mul (grad (p.pdiff 0)).iabs)
  let s2 := s1.add ((bx.w 1).mul (grad (p.pdiff 1)).iabs)
  let s3 := s2.add ((bx.w 2).mul (grad (p.pdiff 2)).iabs)
  let s4 := s3.add ((bx.w 3).mul (grad (p.pdiff 3)).iabs)
  let s5 := s4.add ((bx.w 4).mul (grad (p.pdiff 4)).iabs)
  s5.add ((bx.w 5).mul (grad (p.pdiff 5)).iabs)

/-- Taylor-1 with tightened (recursive) gradient enclosures, fuel-bounded by
the degree; intersected with the monomial enclosure. -/
def pevT1D : ℕ → QBox → Poly6 → QI
  | 0, bx, p => pevMono bx p
  | d + 1, bx, p =>
      let grad : Poly6 → QI := fun q => pevT1D d bx q
      let rad := t1radG bx grad p
      let pc := pevPoint bx p
      qinter (roundQI ⟨pc.lo.sub rad, pc.hi.add rad⟩) (pevMono bx p)

/-- The atom enclosure used by the checker (fuel 3 covers deg ≤ 3). -/
def pevT1 (bx : QBox) (p : Poly6) : QI := pevT1D 3 bx p

/-- `toQ` of the radius is the real weighted sum. -/
theorem t1radG_cast (bx : QBox) (grad : Poly6 → QI) (p : Poly6) :
    ((t1radG bx grad p).toQ : ℝ)
      = ∑ j : Fin 6, ((bx.w j).toQ : ℝ) * (((grad (p.pdiff j)).iabs.toQ : ℚ) : ℝ) := by
  rw [Fin.sum_univ_six]
  simp only [t1radG, toQ_add, toQ_mul]
  push_cast
  simp only [QR.toQ]
  norm_num

theorem pevT1D_sound (d : ℕ) (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) :
    ∀ (p : Poly6) {x : Fin 6 → ℝ}, x ∈ bx.set →
      (pevT1D d bx p).toQI.mem (p.eval x) := by
  induction d with
  | zero =>
      intro p x hx
      exact mem_pevMono bx hpos hx p
  | succ d ih =>
      intro p x hx
      set c : Fin 6 → ℝ := fun j => ((bx.c j).toQ : ℝ) with hc
      set w : Fin 6 → ℝ := fun j => ((bx.w j).toQ : ℝ) with hw
      set g : Fin 6 → ℝ := fun j =>
        (((pevT1D d bx (p.pdiff j)).iabs.toQ : ℚ) : ℝ) with hg
      have hcmem : c ∈ bx.set := bx.centre_mem hne
      have hwb : ∀ y ∈ bx.set, ∀ j, |y j - c j| ≤ w j :=
        fun y hy j => bx.width_bound hy (bx.c_cast) j
      have hgb : ∀ y ∈ bx.set, ∀ j, |partial1 j p.eval y| ≤ g j := by
        intro y hy j
        rw [partial1_eval]
        exact abs_le_qiabs (ih (p.pdiff j) hy)
      have hC1 : ∀ y ∈ bx.set, ContDiffAt ℝ 1 p.eval y :=
        fun y _ => (contDiff_eval 1 p).contDiffAt
      have hconv : ∀ y ∈ bx.set, ∀ t ∈ Set.Icc (0:ℝ) 1,
          (fun i => c i + t * (y i - c i)) ∈ bx.set :=
        fun y hy t ht => bx.convex_seg hy c hcmem t ht
      have hup := NLI6.taylor2N_upper (f := p.eval) (D := bx.set) (c := c) (w := w)
        (fc := p.eval c) (g := g) hcmem hconv hC1 hwb (le_refl _) hgb x hx
      have hlo := NLI6.taylor2N_lower (f := p.eval) (D := bx.set) (c := c) (w := w)
        (fc := p.eval c) (g := g) hcmem hconv hC1 hwb (le_refl _) hgb x hx
      have hpc : (pevPoint bx p).toQI.mem (p.eval c) := mem_pevPoint bx p
      have hrad : ((t1radG bx (fun q => pevT1D d bx q) p).toQ : ℝ)
          = ∑ j, w j * g j := t1radG_cast bx _ p
      have hmem : (roundQI ⟨((pevPoint bx p).lo.sub
          (t1radG bx (fun q => pevT1D d bx q) p)),
          ((pevPoint bx p).hi.add (t1radG bx (fun q => pevT1D d bx q) p))⟩ : QI).toQI.mem
          (p.eval x) := by
        apply mem_roundQI
        constructor
        · have e1 : (((pevPoint bx p).lo.sub
              (t1radG bx (fun q => pevT1D d bx q) p)).toQ : ℝ)
              = ((pevPoint bx p).lo.toQ : ℝ)
                - ((t1radG bx (fun q => pevT1D d bx q) p).toQ : ℝ) := by
            rw [toQ_sub]
            push_cast
            ring
          have h2 : ((pevPoint bx p).lo.toQ : ℝ) ≤ p.eval c := hpc.1
          have h3 : p.eval c - ∑ j, w j * g j ≤ p.eval x := hlo
          simpa [QI.toQI] using by
            rw [e1, hrad]
            linarith
        · have h2 : p.eval c + ∑ j, w j * g j ≥ p.eval x := hup
          have h3 : ((pevPoint bx p).hi.toQ : ℝ) ≥ p.eval c := hpc.2
          have e1 : (((pevPoint bx p).hi.add
              (t1radG bx (fun q => pevT1D d bx q) p)).toQ : ℝ)
              = ((pevPoint bx p).hi.toQ : ℝ)
                + ((t1radG bx (fun q => pevT1D d bx q) p).toQ : ℝ) := by
            rw [toQ_add]
            push_cast
            ring
          simpa [QI.toQI] using by
            rw [e1, hrad]
            linarith
      exact mem_qinter hmem (mem_pevMono bx hpos hx p)

theorem pevT1_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (p : Poly6) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    (pevT1 bx p).toQI.mem (p.eval x) :=
  pevT1D_sound 3 bx hpos hne p hx

end Hess829
end Kepler.Text.TaylorSecond
