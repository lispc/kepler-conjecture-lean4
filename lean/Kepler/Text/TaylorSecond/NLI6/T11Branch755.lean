import Kepler.Text.LocalAuto1

/-!
  Kepler/Text/TaylorSecond/NLI6/T11Branch755 — M-06 `T11BranchEmitter` 的
  语句桥层（车道 semantic-close-chain-w1 阶段 3，2026-12-05）。

  ## 对象（HOL 规格）

  `text_formalization/nonlinear/main_estimate_ineq.hl:882-901` 的
  `template_hex`（7 槽：main/eulerA/c234/c126/c135/s45/s56）与 :903-941 的
  `mk_ineq_hex`（d/c 槽五档表 + s45/s56 下标等值分派）。Lean 冻结语句 =
  `Kepler.Text.r755Ineq_t11`（LocalAuto1.lean:1354）与 35 条
  `mainEstimate_7550003505_i_j_k`（:1574-1676）。

  ## 本模块交付（全部内核真证，零 sorry）

  * 18 条槽求值引理（d/c 槽 × {1,2,4} 档，`rfl`——match 在字面下标上
    定义性归约）；
  * 5 条 **展平桥**（`r755Body*` iff）：4 条 uniform triple
    （1_1_1/1_1_2/1_2_2/2_2_2，main-only 路线）+ `4_4_4`（完整
    branch-required 样例，10 标量析取）——把冻结 7 槽体展平为
    emitter 叶证书直接针对的标量析取形；
  * 5 条 **根约化**（`mainEstimate*_of_*`）：全盒展平形（uniform 件只
    需 main 析取）⟹ 冻结 `mainEstimate_7550003505_*`。

  emitter 的叶 checker（pCheckX 系）只需对每盒产出其一析取的证书；
  本层负责把「逐盒析取」装回冻结语句。cover 与叶舰队是后续波
  （成本见 DELIVERY §3，PAUSE_COST 口径）。

  信任：零 `axiom`/`sorry`/`admit`/`native_decide`。
-/

set_option autoImplicit false

namespace Kepler.Text.T11Branch755

open Kepler.Text

/-! ## §1 槽求值引理（d/c 槽 × 档 {1,2,4}；match 字面归约，全 `rfl`） -/

@[simp] theorem r755D234_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D234_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl
@[simp] theorem r755D234_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D234_t11 2 y1 y2 y3 y4 y5 y6 =
      yOfX (mud234xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0 := rfl
@[simp] theorem r755D234_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D234_t11 4 y1 y2 y3 y4 y5 y6 = 0 - sol0 := rfl

@[simp] theorem r755D126_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D126_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl
@[simp] theorem r755D126_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D126_t11 2 y1 y2 y3 y4 y5 y6 =
      yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0 := rfl
@[simp] theorem r755D126_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D126_t11 4 y1 y2 y3 y4 y5 y6 = 0 - sol0 := rfl

@[simp] theorem r755D135_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D135_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl
@[simp] theorem r755D135_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D135_t11 2 y1 y2 y3 y4 y5 y6 =
      yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0 := rfl
@[simp] theorem r755D135_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D135_t11 4 y1 y2 y3 y4 y5 y6 = 0 - sol0 := rfl

@[simp] theorem r755C234_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C234_t11 1 y1 y2 y3 y4 y5 y6 = False := rfl
@[simp] theorem r755C234_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C234_t11 2 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100) := rfl
@[simp] theorem r755C234_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C234_t11 4 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16) := rfl

@[simp] theorem r755C126_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C126_t11 1 y1 y2 y3 y4 y5 y6 = False := rfl
@[simp] theorem r755C126_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C126_t11 2 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100) := rfl
@[simp] theorem r755C126_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C126_t11 4 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16) := rfl

@[simp] theorem r755C135_one (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C135_t11 1 y1 y2 y3 y4 y5 y6 = False := rfl
@[simp] theorem r755C135_two (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C135_t11 2 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100) := rfl
@[simp] theorem r755C135_four (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755C135_t11 4 y1 y2 y3 y4 y5 y6 =
      (yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16) := rfl

/-! ## §2 展平桥（4 uniform + 4_4_4） -/

/-- **1_1_1 展平**（uniform；c 槽全 False，d 槽全 0，s45/s56 由
1=1 等值给出）。 -/
theorem r755Body_1_1_1_iff (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755Body_t11 1 1 1 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        y6 < y4 ∨ y5 < y6) := by
  simp only [r755Body_t11, r755D234_one, r755D126_one, r755D135_one,
    r755C234_one, r755C126_one, r755C135_one, Nat.reduceEqDiff, reduceIte, add_zero,
    or_false, false_or]

/-- **1_1_2 展平**（uniform）。 -/
theorem r755Body_1_1_2_iff (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755Body_t11 1 1 2 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 +
          (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        y6 < y4) := by
  simp only [r755Body_t11, r755D234_one, r755D126_one, r755D135_two,
    r755C234_one, r755C126_one, r755C135_two, Nat.reduceEqDiff, reduceIte, add_zero,
    or_false, false_or]

/-- **1_2_2 展平**（uniform）。 -/
theorem r755Body_1_2_2_iff (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755Body_t11 1 2 2 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 +
          (yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
          (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        y5 < y6) := by
  simp only [r755Body_t11, r755D234_one, r755D126_two, r755D135_two,
    r755C234_one, r755C126_two, r755C135_two, Nat.reduceEqDiff, reduceIte, add_zero,
    or_false, false_or]

/-- **2_2_2 展平**（uniform）。 -/
theorem r755Body_2_2_2_iff (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755Body_t11 2 2 2 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 +
          (yOfX (mud234xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
          (yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
          (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 100 ∨
        y6 < y4 ∨ y5 < y6) := by
  simp only [r755Body_t11, r755D234_two, r755D126_two, r755D135_two,
    r755C234_two, r755C126_two, r755C135_two, Nat.reduceEqDiff, reduceIte, add_zero,
    or_false, false_or]

/-- **4_4_4 展平**（branch-required 样例；10 标量析取：
main + eulerA + 3×(δ<0 ∨ δ>16) + s45 + s56）。 -/
theorem r755Body_4_4_4_iff (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755Body_t11 4 4 4 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 + (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        y6 < y4 ∨ y5 < y6) := by
  simp only [r755Body_t11, r755D234_four, r755D126_four, r755D135_four,
    r755C234_four, r755C126_four, r755C135_four, Nat.reduceEqDiff, reduceIte,
    add_zero, or_assoc, or_false, false_or]

/-! ## §3 根约化（全盒展平形 ⟹ 冻结语句） -/

/-- uniform 1_1_1：全盒 main 析取 ⟹ 冻结语句（main-only 路线的接线形）。 -/
theorem mainEstimate_7550003505_1_1_1_of_main
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 → taum y1 y2 y3 y4 y5 y6 > 0.712) :
    mainEstimate_7550003505_1_1_1 :=
  fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (r755Body_1_1_1_iff y1 y2 y3 y4 y5 y6).mpr
      (Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))

/-- uniform 1_1_2：全盒 main 析取 ⟹ 冻结语句。 -/
theorem mainEstimate_7550003505_1_1_2_of_main
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 →
      taum y1 y2 y3 y4 y5 y6 +
        (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712) :
    mainEstimate_7550003505_1_1_2 :=
  fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (r755Body_1_1_2_iff y1 y2 y3 y4 y5 y6).mpr
      (Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))

/-- uniform 1_2_2：全盒 main 析取 ⟹ 冻结语句。 -/
theorem mainEstimate_7550003505_1_2_2_of_main
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 →
      taum y1 y2 y3 y4 y5 y6 +
        (yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
        (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712) :
    mainEstimate_7550003505_1_2_2 :=
  fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (r755Body_1_2_2_iff y1 y2 y3 y4 y5 y6).mpr
      (Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))

/-- uniform 2_2_2：全盒 main 析取 ⟹ 冻结语句。 -/
theorem mainEstimate_7550003505_2_2_2_of_main
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 →
      taum y1 y2 y3 y4 y5 y6 +
        (yOfX (mud234xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
        (yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) +
        (yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 - sol0) > 0.712) :
    mainEstimate_7550003505_2_2_2 :=
  fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (r755Body_2_2_2_iff y1 y2 y3 y4 y5 y6).mpr
      (Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))

/-- 4_4_4：全盒 10 析取覆盖 ⟹ 冻结语句（branch portfolio 路线的接线形）。 -/
theorem mainEstimate_7550003505_4_4_4_of_flat
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 →
      (taum y1 y2 y3 y4 y5 y6 + (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        y6 < y4 ∨ y5 < y6)) :
    mainEstimate_7550003505_4_4_4 :=
  fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (r755Body_4_4_4_iff y1 y2 y3 y4 y5 y6).mpr
      (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

end Kepler.Text.T11Branch755
