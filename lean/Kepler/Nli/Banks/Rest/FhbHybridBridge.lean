/-
Kepler.Nli.Banks.Rest.FhbHybridBridge — lane `fhb-sym-split-w1`, 2026-12-01.

FHBVYXZ a / v2a 纯代数归约桥（fhb-hol-arch-w1 考古四件套的零证书件）。

`bank_FHBVYXZv2a`（PA21 Part01，rest 23）与 `bank_FHBVYXZa`（rest 22）
同定义域 `g4wB5 = [2hmin,2hplus]×[2,2hmin]⁵`，差异仅在 eta 槽位与 γ4 门槛：
  v2a: `γ4 > 0.0057 ∨ rad2 > 2 ∨ eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2`
  a  : `γ4 > 0     ∨ rad2 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2`
在顶点置换 `sym23 : (y1,y2,y3,y4,y5,y6) ↦ (y1,y3,y2,y4,y6,y5)` 下
`gamma4fgcy` 与 `yOfX rad2X` 严格不变（HOL 先例
OXLZLEZ3.hl:5853-5906 `real_model_fhbv2_sym` 用的正是
`Merge_ineq.gamma4fgcy_sym23` + `rad2_y_sym`；Lean 在树件为 PA25 Part03
公开标准三 `gamma4fgcy_sym23P25` / `rad2YP25_sym23P25`，而
`gamma4fgcyP25 = gamma4fgcy` 与 `rad2YP25 = yOfX rad2X` 均 rfl）。
v2a 的第三支在 sym23 点上逐字读出 `eta_y y1 y2 y6`，且 `0.0057 > 0`，
故 v2a 严格蕴含 a：`fhb_a_of_v2a`。rest 22 据此从独立债务叶降为
rest 23 的派生件（债务实体零新增；v2a 仍待 fhb-hybrid-pilot-w1 机证，
届时两件同时全标准三）。

同时落地 hybrid-pilot 的三条纯代数输入接口（全部标准三、零证书）：
1. `fhb_eta2_lt_on_Beta` / `fhb_v2a_on_Beta` — 精确二进切口 `y_cut = 17/8 = 2.125`：
   在 `B_eta = [2hmin, 2.58] × [2, 17/8]⁵` 上 `eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2`
   整块纯代数成立（η² 商 `x1·x3·x5 / upsX` 沿三轴单增的 2 行 ring 恒等式 +
   角点 `1.787716 < 1.7956 = 1.34²` 纯有理算术）；
2. `fhb_v2a_of_sym26_half` — v2a 在 (2 6)(3 5) 置换下严格不变
   ⇒ WLOG 减半至 `y3 ≤ y5`；
3. `fhbSeamTinyProp` / `fhbSlabY2Prop` / `fhbSlabY4Prop`、
   `fhbSlabY2_of_split01` / `fhbSlabY4_of_split01` 与
   `fhb_v2a_of_seam_and_two_slabs` / `fhb_both_of_seam_and_two_slabs` —
   缝合微型盒 `B_seam_tiny = [2.58, 2hplus] × [2, 17/8]⁵`（sym26 折叠 y3 ≤ y5）
   与补集 5 板按 D2 = ⟨sym23, sym26⟩ 轨道折叠为 S_y2/S_y4 两板的消费接口
   （本车道只立接口、不证板证书；板角点余量见 fhb-hol-arch-w1
   `logs/analyze_routes.log`）。

在树复用（勿重证）：PA25 Part03 公开件 `gamma4fgcy_sym23P25` /
`gamma4fgcy_sym26` / `rad2YP25_sym23P25` / `rad2YP25_sym26P25`（标准三）；
FhbEtaCurve `fhb_eta_sq`（η² 的有理商形）；PA21 `mi_UPS_X_POS` /
`mi_hminus_prop`。

本文件零 `sorry` / `axiom` / `native_decide`；底部 `#print axioms` 审计。
-/

import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto25
import Kepler.Nli.Banks.Rest.FhbEtaCurve

set_option maxHeartbeats 2000000

namespace Kepler.Text

/-! ## 1. `sym23` / `sym26` 不变性引理（复用 PA25 公开件，零重证）+ `eta_y` 末两槽对称 -/

/-- `gamma4fgcy` 在 `sym23 : (2 3)(5 6)` 下的不变性（复用 PA25 `gamma4fgcy_sym23P25`，
`gamma4fgcyP25 = gamma4fgcy` 为 rfl）. -/
theorem fhb_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y1 y3 y2 y4 y6 y5 f :=
  gamma4fgcy_sym23P25 y1 y2 y3 y4 y5 y6 f

/-- `gamma4fgcy` 在 `sym26 : (2 6)(3 5)` 下的不变性（复用 PA25 `gamma4fgcy_sym26`，
`gamma4fgcyP25 = gamma4fgcy` 为 rfl）. -/
theorem fhb_gamma4fgcy_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y1 y6 y5 y4 y3 y2 f :=
  gamma4fgcy_sym26 y1 y2 y3 y4 y5 y6 f

/-- `yOfX rad2X` 在 `sym23 : (2 3)(5 6)` 下的不变性（复用 PA25 `rad2YP25_sym23P25`，
`rad2YP25 = yOfX rad2X` 为 rfl）. -/
theorem fhb_rad2X_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y3 y2 y4 y6 y5 :=
  rad2YP25_sym23P25 y1 y2 y3 y4 y5 y6

/-- `yOfX rad2X` 在 `sym26 : (2 6)(3 5)` 下的不变性（复用 PA25 `rad2YP25_sym26P25`，
`rad2YP25 = yOfX rad2X` 为 rfl）. -/
theorem fhb_rad2X_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y6 y5 y4 y3 y2 :=
  rad2YP25_sym26P25 y1 y2 y3 y4 y5 y6

/-- `upsX` 对末两个变元对称（HOL `ups_x` 的 Gram 形逐字对称）. -/
theorem fhb_upsX_26 (x1 x2 x6 : ℝ) : upsX x1 x2 x6 = upsX x1 x6 x2 := by
  unfold upsX
  ring

/-- `eta_y` 对末两个槽对称（`upsX` 对称 + 乘法交换；sym26 折叠所需）. -/
theorem fhb_eta_y_swap23 (y a b : ℝ) : eta_y y a b = eta_y y b a := by
  have hu : upsX (y * y) (a * a) (b * b) = upsX (y * y) (b * b) (a * a) :=
    fhb_upsX_26 (y * y) (a * a) (b * b)
  have hp : (y * y) * (a * a) * (b * b) = (y * y) * (b * b) * (a * a) := by ring
  unfold eta_y etaY etaX
  rw [hu, hp]

/-! ## 2. η² 商的单调性工作件

`Q(x, y, z) = x·y·z / upsX x y z`（x = y1², y = y3², z = y5² 槽）。
差式因式分解（纯 `ring`）：
  slot-1: `x'·y·z·upsX(x,y,z) − x·y·z·upsX(x',y,z)
           = y·z·(x'−x)·(x·x' − (y−z)²)`
  slot-2: `x·y'·z·upsX(x,y,z) − x·y·z·upsX(x,y',z)
           = x·z·(y'−y)·(y·y' − (x−z)²)`
slot-3 经 `fhb_upsX_26` 对称归到 slot-2。关键量在 `g4wB5` 的二进切口
片上余量极厚（`x·x' ≥ 37.6 > 0.266 ≥ (y−z)²`、
`y·y' ≥ 18.06 > 7.08 ≥ (x−z)²`），见 §3 的 hkey 证明。 -/

/-- η² 商沿第一槽（x = y1²）单增. -/
theorem fhb_eta2x_mono1 {x x' y z : ℝ}
    (hux : 0 < upsX x y z) (hux' : 0 < upsX x' y z)
    (hxx' : x ≤ x')
    (hab : 0 < y * z)
    (hkey : (y - z) ^ 2 < x * x') :
    x * y * z / upsX x y z ≤ x' * y * z / upsX x' y z := by
  rw [div_le_div_iff₀ hux hux']
  have hrw : x' * y * z * upsX x y z - x * y * z * upsX x' y z
      = y * z * (x' - x) * (x * x' - (y - z) ^ 2) := by
    unfold upsX; ring
  have hge : (0:ℝ) ≤ x * x' - (y - z) ^ 2 := by linarith only [hkey]
  have hprod : (0:ℝ) ≤ y * z * (x' - x) * (x * x' - (y - z) ^ 2) :=
    mul_nonneg (mul_nonneg hab.le (by linarith only [hxx'])) hge
  linarith only [hrw, hprod]

/-- η² 商沿第二槽（y = y3²）单增（第三槽由 `fhb_upsX_26` 对称化后复用）. -/
theorem fhb_eta2x_mono2 {x y y' z : ℝ}
    (hux : 0 < upsX x y z) (hux' : 0 < upsX x y' z)
    (hyy' : y ≤ y')
    (hxa : 0 < x * z)
    (hkey : (x - z) ^ 2 < y * y') :
    x * y * z / upsX x y z ≤ x * y' * z / upsX x y' z := by
  rw [div_le_div_iff₀ hux hux']
  have hrw : x * y' * z * upsX x y z - x * y * z * upsX x y' z
      = x * z * (y' - y) * (y * y' - (x - z) ^ 2) := by
    unfold upsX; ring
  have hge : (0:ℝ) ≤ y * y' - (x - z) ^ 2 := by linarith only [hkey]
  have hprod : (0:ℝ) ≤ x * z * (y' - y) * (y * y' - (x - z) ^ 2) :=
    mul_nonneg (mul_nonneg hxa.le (by linarith only [hyy'])) hge
  linarith only [hrw, hprod]

/-! ## 3. 精确二进切口：B_eta 片上 `η135² < 1.34²` 纯代数闭合

常数：`A = (129/50)² = 16641/2500 = 2.58²`（y1 切口）、
`B = (17/8)² = 289/64 = 2.125²`（y3/y5 切口 `y_cut = 17/8`）。
角点值 `Q(A,B,B) = 1.78771615… < 1.7956 = 1.34²`（纯有理），
fhb-hol-arch-w1 `logs/verify_dyadic_cut.log` 逐字节同值。 -/

/-- `B_eta` 片（`y1 ∈ [2hmin, 2.58]`、`y3, y5 ∈ [2, 17/8]`）上
`eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2` 整块成立：单增链三步 + 角点有理上界.
这就是 v2a 的第三支——因此 B_eta 片零证书、零叶闭合. -/
theorem fhb_eta2_lt_on_Beta (y1 y3 y5 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ (129:ℝ)/50)
    (h3 : (2:ℝ) ≤ y3) (h3' : y3 ≤ (17:ℝ)/8)
    (h5 : (2:ℝ) ≤ y5) (h5' : y5 ≤ (17:ℝ)/8) :
    eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2 := by
  have hm := mi_hminus_prop.1
  have hy1lo : (2.4:ℝ) ≤ y1 := by linarith only [hm, h1]
  have h2le : (2:ℝ) ≤ y1 := by linarith only [hy1lo]
  have h4lt : y1 < 4 := by linarith only [h1']
  have h3lt : y3 < 4 := by linarith only [h3']
  have h5lt : y5 < 4 := by linarith only [h5']
  -- 原子平方界（nlinarith only 精确两点式，零组合爆炸）
  have hy1sqlo : (5.7:ℝ) ≤ y1 * y1 := by nlinarith only [hy1lo]
  have hy1sqhi : y1 * y1 ≤ (16641:ℝ)/2500 := by nlinarith only [h2le, h1']
  have hy3sqlo : (4:ℝ) ≤ y3 * y3 := by nlinarith only [h3]
  have hy3sqhi : y3 * y3 ≤ (289:ℝ)/64 := by nlinarith only [h3, h3']
  have hy5sqlo : (4:ℝ) ≤ y5 * y5 := by nlinarith only [h5]
  have hy5sqhi : y5 * y5 ≤ (289:ℝ)/64 := by nlinarith only [h5, h5']
  have hy3sqpos : (0:ℝ) < y3 * y3 := by linarith only [hy3sqlo]
  have hy5sqpos : (0:ℝ) < y5 * y5 := by linarith only [hy5sqlo]
  -- 常数界
  have hAlo : (6.6:ℝ) ≤ (16641:ℝ)/2500 := by norm_num
  have hBlo : (4.5:ℝ) ≤ (289:ℝ)/64 := by norm_num
  have hApos : (0:ℝ) < (16641:ℝ)/2500 := by norm_num
  -- key1：|(y3²−y5²)| ≤ 33/64 ⇒ (·)² ≤ (33/64)² < y1²·A
  have hd1a : (y3*y3) - (y5*y5) ≤ (33:ℝ)/64 := by linarith only [hy3sqhi, hy5sqlo]
  have hd1b : -(33:ℝ)/64 ≤ (y3*y3) - (y5*y5) := by linarith only [hy3sqlo, hy5sqhi]
  have hp1 : (0:ℝ) ≤ ((33:ℝ)/64 - ((y3*y3) - (y5*y5)))
      * (((y3*y3) - (y5*y5)) + (33:ℝ)/64) :=
    mul_nonneg (by linarith only [hd1a]) (by linarith only [hd1b])
  have hsq1 : ((y3*y3) - (y5*y5)) ^ 2 ≤ ((33:ℝ)/64) ^ 2 := by nlinarith only [hp1]
  have hkey1 : ((y3*y3) - (y5*y5)) ^ 2 < (y1*y1) * ((16641:ℝ)/2500) := by
    nlinarith only [hsq1, hy1sqlo, hAlo]
  -- key2：(A − y5²)² ≤ 2.66² < 16 ≤ y3²·B
  have hd2a : (16641:ℝ)/2500 - (y5*y5) ≤ 2.66 := by linarith only [hy5sqlo]
  have hd2b : -(2.66:ℝ) ≤ (16641:ℝ)/2500 - (y5*y5) := by linarith only [hy5sqhi]
  have hp2 : (0:ℝ) ≤ (2.66 - ((16641:ℝ)/2500 - (y5*y5)))
      * (((16641:ℝ)/2500 - (y5*y5)) + 2.66) :=
    mul_nonneg (by linarith only [hd2a]) (by linarith only [hd2b])
  have hsq2 : ((16641:ℝ)/2500 - (y5*y5)) ^ 2 ≤ (2.66:ℝ) ^ 2 := by nlinarith only [hp2]
  have hkey2 : ((16641:ℝ)/2500 - (y5*y5)) ^ 2 < (y3*y3) * ((289:ℝ)/64) := by
    nlinarith only [hsq2, hy3sqlo, hBlo]
  -- key3：(A − B)² < 18 ≤ y5²·B
  have hsq3 : ((16641:ℝ)/2500 - (289:ℝ)/64) ^ 2 ≤ (2.2:ℝ) ^ 2 := by norm_num
  have hkey3 : ((16641:ℝ)/2500 - (289:ℝ)/64) ^ 2 < (y5*y5) * ((289:ℝ)/64) := by
    nlinarith only [hsq3, hy5sqlo, hBlo]
  -- upsX 正性（PA21 公开件）
  have hAsq : ((129:ℝ)/50) * ((129:ℝ)/50) = (16641:ℝ)/2500 := by norm_num
  have hBsq : ((17:ℝ)/8) * ((17:ℝ)/8) = (289:ℝ)/64 := by norm_num
  have hup1 : (0:ℝ) < upsX (y1*y1) (y3*y3) (y5*y5) :=
    mi_UPS_X_POS y1 y3 y5 h2le h4lt h3 h3lt h5 h5lt
  have hupA1 : (0:ℝ) < upsX ((16641:ℝ)/2500) (y3*y3) (y5*y5) := by
    rw [← hAsq]
    exact mi_UPS_X_POS ((129:ℝ)/50) y3 y5 (by norm_num) (by norm_num) h3 h3lt h5 h5lt
  have hupA2 : (0:ℝ) < upsX ((16641:ℝ)/2500) ((289:ℝ)/64) (y5*y5) := by
    rw [← hAsq, ← hBsq]
    exact mi_UPS_X_POS ((129:ℝ)/50) ((17:ℝ)/8) y5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h5 h5lt
  have hupA3 : (0:ℝ) < upsX ((16641:ℝ)/2500) ((289:ℝ)/64) ((289:ℝ)/64) := by
    rw [← hAsq, ← hBsq]
    exact mi_UPS_X_POS ((129:ℝ)/50) ((17:ℝ)/8) ((17:ℝ)/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hupA3' : (0:ℝ) < upsX ((16641:ℝ)/2500) (y5*y5) ((289:ℝ)/64) := by
    rw [← hAsq, ← hBsq]
    exact mi_UPS_X_POS ((129:ℝ)/50) y5 ((17:ℝ)/8) (by norm_num) (by norm_num)
      h5 h5lt (by norm_num) (by norm_num)
  -- 三步单增链
  have hq1 : (y1*y1) * (y3*y3) * (y5*y5) / upsX (y1*y1) (y3*y3) (y5*y5)
      ≤ ((16641:ℝ)/2500) * (y3*y3) * (y5*y5)
        / upsX ((16641:ℝ)/2500) (y3*y3) (y5*y5) :=
    fhb_eta2x_mono1 hup1 hupA1 hy1sqhi
      (mul_pos hy3sqpos hy5sqpos) hkey1
  have hq2 : ((16641:ℝ)/2500) * (y3*y3) * (y5*y5)
      / upsX ((16641:ℝ)/2500) (y3*y3) (y5*y5)
      ≤ ((16641:ℝ)/2500) * ((289:ℝ)/64) * (y5*y5)
        / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) (y5*y5) :=
    fhb_eta2x_mono2 hupA1 hupA2 hy3sqhi
      (mul_pos hApos hy5sqpos) hkey2
  -- 第三槽经 upsX 末两轴对称归到 mono2
  have hsw3 : ((16641:ℝ)/2500) * ((289:ℝ)/64) * (y5*y5)
      / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) (y5*y5)
      = ((16641:ℝ)/2500) * (y5*y5) * ((289:ℝ)/64)
        / upsX ((16641:ℝ)/2500) (y5*y5) ((289:ℝ)/64) := by
    rw [fhb_upsX_26]
    ring
  have hq3 : ((16641:ℝ)/2500) * ((289:ℝ)/64) * (y5*y5)
      / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) (y5*y5)
      ≤ ((16641:ℝ)/2500) * ((289:ℝ)/64) * ((289:ℝ)/64)
        / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) ((289:ℝ)/64) := by
    rw [hsw3]
    exact fhb_eta2x_mono2 hupA3' hupA3 hy5sqhi
      (mul_pos hApos (by norm_num : (0:ℝ) < (289:ℝ)/64)) hkey3
  -- 角点有理上界（纯 norm_num；与 verify_dyadic_cut.log 同值）
  have hcorner : ((16641:ℝ)/2500) * ((289:ℝ)/64) * ((289:ℝ)/64)
      / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) ((289:ℝ)/64) < 4489 / 2500 := by
    rw [div_lt_iff₀ hupA3]
    norm_num [upsX]
  calc eta_y y1 y3 y5 ^ 2
      = (y1*y1) * (y3*y3) * (y5*y5) / upsX (y1*y1) (y3*y3) (y5*y5) :=
        fhb_eta_sq y1 y3 y5 h2le h4lt h3 h3lt h5 h5lt
    _ ≤ ((16641:ℝ)/2500) * (y3*y3) * (y5*y5)
        / upsX ((16641:ℝ)/2500) (y3*y3) (y5*y5) := hq1
    _ ≤ ((16641:ℝ)/2500) * ((289:ℝ)/64) * (y5*y5)
        / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) (y5*y5) := hq2
    _ ≤ ((16641:ℝ)/2500) * ((289:ℝ)/64) * ((289:ℝ)/64)
        / upsX ((16641:ℝ)/2500) ((289:ℝ)/64) ((289:ℝ)/64) := hq3
    _ < 4489 / 2500 := hcorner
    _ = 1.34 ^ 2 := by norm_num

/-- 6 维盒推论：`B_eta = [2hmin, 2.58] × [2, 17/8]⁵` 整块由第三支纯代数闭合. -/
theorem fhb_v2a_on_Beta (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ (129:ℝ)/50)
    (_h2 : (2:ℝ) ≤ y2) (_h2' : y2 ≤ (17:ℝ)/8)
    (h3 : (2:ℝ) ≤ y3) (h3' : y3 ≤ (17:ℝ)/8)
    (_h4 : (2:ℝ) ≤ y4) (_h4' : y4 ≤ (17:ℝ)/8)
    (h5 : (2:ℝ) ≤ y5) (h5' : y5 ≤ (17:ℝ)/8)
    (_h6 : (2:ℝ) ≤ y6) (_h6' : y6 ≤ (17:ℝ)/8) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨
      eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2 :=
  Or.inr (Or.inr (fhb_eta2_lt_on_Beta y1 y3 y5 h1 h1' h3 h3' h5 h5'))

/-! ## 4. `sym23` 严格蕴含：`bank_FHBVYXZv2a → bank_FHBVYXZa` -/

/-- **发现 ①（fhb-hol-arch-w1）**：`bank_FHBVYXZv2a` 严格蕴含
`bank_FHBVYXZa`。在 sym23 点 `(y1,y3,y2,y4,y6,y5)` 上应用 v2a：
第一支经 `fhb_gamma4fgcy_sym23` 回写、`0.0057 > 0` 收口；第二支经
`fhb_rad2X_sym23` 回写；第三支 `eta_y y1 y3 y5` 在 sym23 点逐字等于
`eta_y y1 y2 y6`（槽位匹配，无需 eta 对称件）。HOL 先例：
OXLZLEZ3.hl:5853-5906 `real_model_fhbv2_sym`。 -/
theorem fhb_a_of_v2a (h : bank_FHBVYXZv2a) : bank_FHBVYXZa := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hv := h y1 y3 y2 y4 y6 y5 h1 h1' h3 h3' h2 h2' h4 h4' h6 h6' h5 h5'
  have hgsym := fhb_gamma4fgcy_sym23 y1 y3 y2 y4 y6 y5 lmfun
  have hrsym := fhb_rad2X_sym23 y1 y3 y2 y4 y6 y5
  rcases hv with hg | hr | he
  · refine Or.inl ?_
    have hp : (0:ℝ) < 0.0057 := by norm_num
    rw [← hgsym]
    exact lt_trans hp hg
  · exact Or.inr (Or.inl (by rw [← hrsym]; exact hr))
  · exact Or.inr (Or.inr he)

/-! ## 5. `sym26` WLOG 减半接口 -/

/-- **发现 ① 的额外对称**：`FHBVYXZv2a` 在 (2 6)(3 5) 置换下严格不变
（`fhb_gamma4fgcy_sym26` / `fhb_rad2X_sym26` + `fhb_eta_y_swap23`），
故只需在 `y3 ≤ y5` 半盒上证 v2a 析取即得全盒 `bank_FHBVYXZv2a`
（hybrid-pilot 机证量再砍半）. -/
theorem fhb_v2a_of_sym26_half
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      y3 ≤ y5 →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨
        eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2) :
    bank_FHBVYXZv2a := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  by_cases hle : y3 ≤ y5
  · exact h y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' hle
  · have hgt : y5 < y3 := by linarith only [hle]
    have hv := h y1 y6 y5 y4 y3 y2 h1 h1' h6 h6' h5 h5' h4 h4' h3 h3' h2 h2'
      (le_of_lt hgt)
    have hgs := fhb_gamma4fgcy_sym26 y1 y2 y3 y4 y5 y6 lmfun
    have hrs := fhb_rad2X_sym26 y1 y2 y3 y4 y5 y6
    rcases hv with hg | hr | he
    · exact Or.inl (by rw [hgs]; exact hg)
    · exact Or.inr (Or.inl (by rw [hrs]; exact hr))
    · rw [fhb_eta_y_swap23 y1 y5 y3] at he
      exact Or.inr (Or.inr he)

/-! ## 6. hybrid-pilot 接口件：缝合微型盒 + 两板 -/

/-- 缝合微型盒 `B_seam_tiny = [2.58, 2hplus] × [2, 17/8]⁵`（sym26 折叠
`y3 ≤ y5`）上的 v2a 析取。fhb-hybrid-pilot-w1 的 Gate-A 机证输入
（HOL 对照：case 14283+14287 共 482 叶 / 0.165 CPU·h；本盒更小一档，
且无 `lmfun` 折点、零 ite）. -/
def fhbSeamTinyProp : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, (129:ℝ)/50 ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ (17:ℝ)/8 → 2 ≤ y3 → y3 ≤ (17:ℝ)/8 →
    2 ≤ y4 → y4 ≤ (17:ℝ)/8 → 2 ≤ y5 → y5 ≤ (17:ℝ)/8 →
    2 ≤ y6 → y6 ≤ (17:ℝ)/8 → y3 ≤ y5 →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨
      eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2

/-- 板 `S_y2`：`y2 ∈ [17/8, 2hmin]`，其余五槽全盒；单支 `γ4 > 0.0057`。
D2 = ⟨sym23, sym26⟩ 轨道覆盖 `y2/y3/y5/y6` 四槽板（消费定理内折叠）. -/
def fhbSlabY2Prop : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    (17:ℝ)/8 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057

/-- 板 `S_y4`：`y4 ∈ [17/8, 2hmin]`（固定槽板），其余五槽全盒；
单支 `γ4 > 0.0057`. -/
def fhbSlabY4Prop : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    (17:ℝ)/8 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057

/-- `S_y2` 在 `y1 = 2 * h0 = 2.52` 处按 `split(0/2)` / `split(1/2)`
拆片（消 `lmfun` 折点，供 Gate-B 凹性证书直接喂入）. -/
theorem fhbSlabY2_of_split01
    (s0 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * h0 →
      (17:ℝ)/8 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057)
    (s1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * h0 ≤ y1 → y1 ≤ 2 * hplus →
      (17:ℝ)/8 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057) :
    fhbSlabY2Prop := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  rcases le_or_gt y1 (2 * h0) with hle | hgt
  · exact s0 y1 y2 y3 y4 y5 y6 h1 hle h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  · exact s1 y1 y2 y3 y4 y5 y6 (le_of_lt hgt) h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'

/-- `S_y4` 在 `y1 = 2 * h0 = 2.52` 处按 `split(0/2)` / `split(1/2)`
拆片（消 `lmfun` 折点，供 Gate-B 凹性证书直接喂入）. -/
theorem fhbSlabY4_of_split01
    (s0 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * h0 →
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      (17:ℝ)/8 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057)
    (s1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * h0 ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      (17:ℝ)/8 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057) :
    fhbSlabY4Prop := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  rcases le_or_gt y1 (2 * h0) with hle | hgt
  · exact s0 y1 y2 y3 y4 y5 y6 h1 hle h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  · exact s1 y1 y2 y3 y4 y5 y6 (le_of_lt hgt) h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'

/-- **消费定理（纯折叠，零证书）**：缝合微型盒析取 + `S_y2`/`S_y4`
两板单支 ⇒ `bank_FHBVYXZv2a`。覆盖分解：
① `B_eta` 片（`y1 ≤ 2.58` 且五槽 ≤ 17/8）由 `fhb_eta2_lt_on_Beta`
纯代数闭合；
② 缝合盒（`y1 ≥ 2.58`、五槽 ≤ 17/8）由 `seam` 直吞（`y3 > y5` 时
经 sym26 折叠回写）；
③ 其余 99.86% 体积 = 补集 5 板，经 D2 = ⟨sym23, sym26⟩ 折叠为
`sy2`/`sy4` 两条假设。 -/
theorem fhb_v2a_of_seam_and_two_slabs
    (seam : fhbSeamTinyProp) (sy2 : fhbSlabY2Prop) (sy4 : fhbSlabY4Prop) :
    bank_FHBVYXZv2a := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  rcases le_or_gt ((17:ℝ)/8) y4 with hy4 | hy4lt
  · exact Or.inl (sy4 y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' hy4 h4' h5 h5' h6 h6')
  rcases le_or_gt ((17:ℝ)/8) y2 with hy2 | hy2lt
  · exact Or.inl (sy2 y1 y2 y3 y4 y5 y6 h1 h1' hy2 h2' h3 h3' h4 h4' h5 h5' h6 h6')
  rcases le_or_gt ((17:ℝ)/8) y3 with hy3 | hy3lt
  · -- y3 板经 sym23 折叠到 S_y2
    have hg := sy2 y1 y3 y2 y4 y6 y5 h1 h1' hy3 h3' h2 h2' h4 h4' h6 h6' h5 h5'
    have hgs := fhb_gamma4fgcy_sym23 y1 y2 y3 y4 y5 y6 lmfun
    exact Or.inl (by rw [hgs]; exact hg)
  rcases le_or_gt ((17:ℝ)/8) y5 with hy5 | hy5lt
  · -- y5 板经 sym23∘sym26 折叠到 S_y2
    have hg := sy2 y1 y5 y6 y4 y2 y3 h1 h1' hy5 h5' h6 h6' h4 h4' h2 h2' h3 h3'
    have hb : gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun
        = gamma4fgcy y1 y5 y6 y4 y2 y3 lmfun :=
      (fhb_gamma4fgcy_sym26 y1 y2 y3 y4 y5 y6 lmfun).trans
        (fhb_gamma4fgcy_sym23 y1 y5 y6 y4 y2 y3 lmfun).symm
    exact Or.inl (by rw [hb]; exact hg)
  rcases le_or_gt ((17:ℝ)/8) y6 with hy6 | hy6lt
  · -- y6 板经 sym26 折叠到 S_y2
    have hg := sy2 y1 y6 y5 y4 y3 y2 h1 h1' hy6 h6' h5 h5' h4 h4' h3 h3' h2 h2'
    have hgs := fhb_gamma4fgcy_sym26 y1 y2 y3 y4 y5 y6 lmfun
    exact Or.inl (by rw [hgs]; exact hg)
  -- 五槽全 < 17/8：B_eta ∪ 缝合盒
  rcases le_or_gt y1 ((129:ℝ)/50) with hB1le | hB1gt
  · exact fhb_v2a_on_Beta y1 y2 y3 y4 y5 y6 h1 hB1le
      h2 (le_of_lt hy2lt) h3 (le_of_lt hy3lt) h4 (le_of_lt hy4lt)
      h5 (le_of_lt hy5lt) h6 (le_of_lt hy6lt)
  rcases le_or_gt y3 y5 with hy35 | hy53
  · exact seam y1 y2 y3 y4 y5 y6 (le_of_lt hB1gt) h1'
      h2 (le_of_lt hy2lt) h3 (le_of_lt hy3lt) h4 (le_of_lt hy4lt)
      h5 (le_of_lt hy5lt) h6 (le_of_lt hy6lt) hy35
  · -- y5 < y3：缝合盒经 sym26 折叠回写
    have hv := seam y1 y6 y5 y4 y3 y2 (le_of_lt hB1gt) h1'
      h6 (le_of_lt hy6lt) h5 (le_of_lt hy5lt) h4 (le_of_lt hy4lt)
      h3 (le_of_lt hy3lt) h2 (le_of_lt hy2lt) (le_of_lt hy53)
    have hgs := fhb_gamma4fgcy_sym26 y1 y2 y3 y4 y5 y6 lmfun
    have hrs := fhb_rad2X_sym26 y1 y2 y3 y4 y5 y6
    rcases hv with hg | hr | he
    · exact Or.inl (by rw [hgs]; exact hg)
    · exact Or.inr (Or.inl (by rw [hrs]; exact hr))
    · rw [fhb_eta_y_swap23 y1 y5 y3] at he
      exact Or.inr (Or.inr he)

/-- 双债合取消费推论：三条 hybrid-pilot 接口输入一并闭合
`bank_FHBVYXZv2a ∧ bank_FHBVYXZa`. -/
theorem fhb_both_of_seam_and_two_slabs
    (seam : fhbSeamTinyProp) (sy2 : fhbSlabY2Prop) (sy4 : fhbSlabY4Prop) :
    bank_FHBVYXZv2a ∧ bank_FHBVYXZa := by
  have hv2a := fhb_v2a_of_seam_and_two_slabs seam sy2 sy4
  exact ⟨hv2a, fhb_a_of_v2a hv2a⟩

/-! ## 7. Axiom audit -/

#print axioms fhb_gamma4fgcy_sym23
#print axioms fhb_gamma4fgcy_sym26
#print axioms fhb_rad2X_sym23
#print axioms fhb_rad2X_sym26
#print axioms fhb_upsX_26
#print axioms fhb_eta_y_swap23
#print axioms fhb_eta2x_mono1
#print axioms fhb_eta2x_mono2
#print axioms fhb_eta2_lt_on_Beta
#print axioms fhb_v2a_on_Beta
#print axioms fhb_a_of_v2a
#print axioms fhb_v2a_of_sym26_half
#print axioms fhbSlabY2_of_split01
#print axioms fhbSlabY4_of_split01
#print axioms fhb_v2a_of_seam_and_two_slabs
#print axioms fhb_both_of_seam_and_two_slabs

end Kepler.Text
