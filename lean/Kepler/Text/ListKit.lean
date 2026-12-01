/-
  Kepler.Text.ListKit — 锥内重复的**精确同陈述**列表引理共享件（车道 refactor-b3）。

  ## 规则（本文件成立的唯一标准）

  1. 本文件**只**收录「陈述相同（仅空白 / 限定名 / binder 名 / `ℕ`↔`Nat` 记法 /
     `Dart` 缩写展开 差异）+ 证明体可原样搬运」的副本；不做任何陈述改写、不推广、
     不特化、不改名。
  2. 每个名字只保留**一份**规范副本（证明体逐字复制自原模块的一份副本）。
  3. 原模块的本地副本删除并 `import Kepler.Text.ListKit`；其余不动。
  4. 陈述真正不同（多/少假设、类型不同、implicit 参数不同、量词结构不同）的副本
     **不合并**，留在原模块，理由记录在交付 `DELIVERY.md` 的 pending 表。
  5. 本文件**零** axiom / sorry / admit / native_decide；import 面刻意保持最小
     （`Mathlib` + `Kepler.Geom.Azim`——后者仅为 `abbrev V3` 与 `inner_eq_dot`，
     本身只 import 4 个轻量 Mathlib 模块），不 import `Kepler.Text.TameLp` /
     `Kepler.Text.LocalAuto*` / `Kepler.Text.PackingAuto*` / `Kepler.Text.TameSpine.*`，
     以免反向拉入锥内重量级模块。

  ## 收录表（名字 ↔ 合并前副本数 ↔ 来源模块）

  | # | 名字 | 副本 | 来源模块（合并前各持一份 private 副本） |
  |---|------|------|------------------------------------------|
  | 1 | `getLastMem` | 12 | MoreLemma2Island3, MoreLemma2PartsFst, MoreLemma2QuotientAlt,
        MoreLemma2QuotientAlt2, TameSpine.TameList9/10/11/12/13/16/18/33 |
  | 2 | `getElemCon` | 7 | MoreLemma2Island3, MoreLemma2PartsFst, MoreLemma2QuotientAlt,
        TameSpine.TameList14/16/48/56 |
  | 3 | `getElemLastGetLast!` | 5 | MoreLemma2Island3, MoreLemma2PartsFst,
        MoreLemma2QuotientAlt, MoreLemma2QuotientAlt2, TameSpine.TameList9 |
  | 4 | `getElemBangH` | 6 | Reduction1W1d/W1f/W1h/W1m/W1n, TameSpine.Reduction3NcvibwuIndexMain |
  | 5 | `getElemBangMap` | 3 | Reduction1W1d/W1m/W1p |
  | 6 | `getLastBangEqGetLast` | 5 | Reduction5J5K2A2Split, TameSpine.Reduction3CoreSplitNormal,
        TameSpine.Reduction3J5BetwnPreFace/LastBetwnPreFace/PartOfZkLast |
  | 7 | `getLast!_eq_getLast` | 3 | TameSpine.TameList37/38/52 |
  | 8 | `getLastD_append_of_ne` | 5 | Reduction3Thm6/6B/6D/6D2, T4TheoryB |
  | 9 | `getElem!Eq` | 3 | TameSpine.TameList8/13/38 |
  | 10 | `getElem_congr_idx` | 3 | TameCorrCard, TameCorrNode, TameCorrNodeCard |
  | 11 | `uniqFlatten` | 2 | TameCorrFaceSet, TameCorrFloor |
  | 12 | `cexp_sin_im` | 3 | Planarity, PlanarityAuto16, PlanarityNotCut |
  | 13 | `cexp_cos_re` | 3 | Planarity, PlanarityAuto16, PlanarityNotCut |
  | 14 | `w1cont_sub` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel |
  | 15 | `w1cont_smul` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel |
  | 16 | `w1cont_dot` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel |

  合计：16 个名字，69 份本地副本 → 16 份规范副本。

  ## 记法约定

  - `Dart` 是 `Kepler.Text.Reduction5Base` 里的 `abbrev Dart : Type := ℕ × ℕ`。
    为免 import `Reduction5Base`，涉及 `List Dart` 的副本一律写成 `List (ℕ × ℕ)`
    ——同一命题（abbrev 是纯记法，不产生新类型）。
  - `Nat` 与 `ℕ` 在 Lean 4 中是同一常量，规范副本统一写 `ℕ`。
  - `cexp_cos_re` / `cexp_sin_im` 的证明体改用 `Complex.exp_ofReal_mul_I_re/_im`
    直证：原副本靠源文件的 `open Complex` 才让 `simpa` 收口，规范副本在最小
    import 面下改为直接引用同一条 Mathlib 引理；**陈述逐字不变**。
  - `w1cont_sub/smul/dot` 依赖 `Kepler.Geom.V3`（`abbrev V3 := EuclideanSpace ℝ (Fin 3)`）
    与 `Kepler.Geom.inner_eq_dot`；为此 §5 内 `open Kepler.Geom`（section 作用域）。

  ## 纪律

  - 本文件是**新增**文件；本车道零 axiom / sorry / admit / native_decide 新增。
  - 不改任何定理陈述或定义；只做精确同陈述去重。
  - `set_option autoImplicit false`：防止陈述里拼错的标识符被静默当作自由变量
    （本车道实测踩雷：`I` 曾被抓成隐式变量，靠此开关拦下）。
-/

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Iterate
import Mathlib.Data.Real.Basic
import Kepler.Geom.Azim

set_option autoImplicit false

namespace Kepler.Text

/-! ### §1 `getLast!` 族 -/

/-- 非空表 `getLast!` 必是成员（原 MoreLemma2Island3 / TameSpine 共 8 份同款私件）。 -/
theorem getLastMem {l : List (ℕ × ℕ)} (h : l ≠ []) : l.getLast! ∈ l := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil h
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega)]
  simp

/-- 末元下标式 `getElem` 与 `getLast!` 同值（原 MoreLemma2 四文件同款私件）。 -/
theorem getElemLastGetLast! {l : List (ℕ × ℕ)} (hpos : 0 < l.length) :
    l[l.length - 1]'(by omega) = l.getLast! := by
  have h1 : (l[l.length - 1]? : Option (ℕ × ℕ)).getD default = l[l.length - 1]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, h1]

/-- `getLast!` 与依赖式 `getLast` 同值（原 5 份同款私件）。 -/
theorem getLastBangEqGetLast {α : Type*} [Inhabited α] {l : List α}
    (h : l ≠ []) : l.getLast! = l.getLast h := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast h]
  rfl

/-- `getLast!` 与依赖式 `getLast` 同值（原 TameList37/38/52 三份同款私件）。 -/
theorem getLast!_eq_getLast {α : Type*} [Inhabited α] {l : List α}
    (h : l ≠ []) : l.getLast! = l.getLast h := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast h]
  simp

/-- 拼接表末元缺省件（原 Reduction3Thm6/6B/6D 三份同款私件）。 -/
theorem getLastD_append_of_ne {α : Type} (d : α) (a : List α) {b : List α}
    (h : b ≠ []) : (a ++ b).getLastD d = b.getLastD d := by
  induction a generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.getLastD_cons, ih]
    cases b with
    | nil => exact (h rfl).elim
    | cons y ys => rw [List.getLastD_cons, List.getLastD_cons]

/-! ### §2 `getElem` / `getElem!` 换形族 -/

/-- 同下标、不同证据的 `getElem` 换形（原 7 份泛型同款私件）。 -/
theorem getElemCon {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) :
    l[a]'ha = l[b]'hb := by
  subst hab; rfl

/-- 同下标、不同证据的 `getElem` 换形（原 TameCorr 三文件同款私件）。 -/
theorem getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) :
    l[i]'hi = l[j]'hj := by
  subst h
  rfl

/-- 界内 `getElem!` 与依赖式 `getElem` 同值（原 5 份同款私件）。 -/
theorem getElemBangH {α : Type} [Inhabited α] {l : List α} {i : ℕ}
    (h : i < l.length) : l[i]! = l[i]'h := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩]
  simp

/-- 界内 `map` 与 `getElem!` 交换（原 Reduction1W1d/W1m/W1p 三份同款私件）。 -/
theorem getElemBangMap {α β : Type} [Inhabited α] [Inhabited β] {l : List α} {g : α → β}
    {i : ℕ} (h : i < l.length) : (l.map g)[i]! = g (l[i]!) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩]
  simp only [Option.map_some, Option.getD_some]
  rw [getElemBangH h]

/-- 界内 `getElem!` 与依赖式 `getElem` 同值（原 TameList8/13/38 三份同款私件）。 -/
theorem getElem!Eq {l : List (ℕ × ℕ)} {i : ℕ} (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  refine Eq.trans (List.getElem!_eq_getElem?_getD ..) ?_
  refine Eq.trans (congrArg (fun o : Option (ℕ × ℕ) => o.getD default)
    ((List.getElem_eq_iff hi).mp rfl)) ?_
  rfl

/-! ### §3 `Nodup` / 拼接族 -/

/-- `flatten` 无重复 + 各段非空 ⇒ 段表本身无重复（原 TameCorrFaceSet / TameCorrFloor 私件）。 -/
theorem uniqFlatten {α : Type*} {L : List (List α)}
    (hun : L.flatten.Nodup) (hn : ∀ l ∈ L, l ≠ []) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.flatten_cons] at hun
    obtain ⟨_, h2, h3⟩ := List.nodup_append.mp hun
    rw [List.nodup_cons]
    refine ⟨?_, ih h2 (fun x hx => hn x (List.mem_cons_of_mem _ hx))⟩
    intro ha
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil a (hn a (List.mem_cons_self ..))
    exact (h3 z hz z (List.mem_flatten.mpr ⟨a, ha, hz⟩)) rfl

/-! ### §4 复指数三角投影 -/

/-- `exp(ir)` 的虚部 = `sin r`（原 Planarity 三文件同款私件）。 -/
theorem cexp_sin_im (r : ℝ) : (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r :=
  Complex.exp_ofReal_mul_I_im r

/-- `exp(ir)` 的实部 = `cos r`（原 Planarity 三文件同款私件）。 -/
theorem cexp_cos_re (r : ℝ) : (Complex.exp ((r : ℂ) * Complex.I)).re = Real.cos r :=
  Complex.exp_ofReal_mul_I_re r

/-! ### §5 `V3` 上的连续性组合子（原 LocalAuto24 / SgtrnafKernel / XwitccnKernel 三份同款私件） -/

section V3Kit

open Kepler.Geom

theorem w1cont_sub {X : Type*} [TopologicalSpace X] {p q : X → V3}
    (hp : Continuous p) (hq : Continuous q) : Continuous (fun x => p x - q x) := hp.sub hq

theorem w1cont_smul {X : Type*} [TopologicalSpace X] {k : X → ℝ} {v : X → V3}
    (hk : Continuous k) (hv : Continuous v) : Continuous (fun x => k x • v x) := hk.smul hv

theorem w1cont_dot {X : Type*} [TopologicalSpace X] {p r : X → V3}
    (hp : Continuous p) (hr : Continuous r) : Continuous (fun x => p x ⬝ᵥ r x) := by
  have h : Continuous (fun x => inner ℝ (p x) (r x)) := hp.inner hr
  simpa only [inner_eq_dot] using h

end V3Kit

end Kepler.Text
