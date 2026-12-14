/-
  Port of the HOL Light Flyspeck `Conforming.hl` top-level theorems, batch 12
  HOL provenance: /dev/shm/kepler-ref/flyspeck/text_formalization/fan/Conforming.hl, Conforming.hl, lean/scripts/conforming.hl, reference/flyspeck/text_formalization/fan/Conforming.hl
-/

import Kepler.Text.PlanarityAuto16
import Kepler.Text.ConformingDefs
import Kepler.Text.ConformingAuto11

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ## `f30` 的 `f1_fan` 像与 `f10` 的三种互异性（Conforming.hl:3690-3798） -/

/-- HOL Conforming.hl :3690-3729 `f1_fan_of_f30_eq_f10`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ f10=(x,w,v,u)
/\ f30=(x,u,w,v)
/\ E UNION {{v,w}}= E1
==> f10=f1_fan x V E1 f30
```

编码说明：HOL 变量表 `... ds1 ds2 f10 f30`（无 `f20`）；四元组
`(x,w,v,u)`↦`(w,v)`、`(x,u,w,v)`↦`(u,w)`；`f1_fan`↦`f1Fan`（第二参数
是 `E1`）。因 `ds1`/`ds2` 用到 `hypermap1_of_fanx (x,V,E1)`，额外携带
`(hfan : FAN x V E)`、`(hfan1 : FAN x V E1)`（见文件头编码说明）。

证明思路：由 `STEP3_REDUCE_FAN` 得 `FAN x V E1`；`hypermap_of_fan_rep`
（未移植）把两幅 hypermap 的 face 映射化为 `f1Fan`；
`SIGMA_FAN_OF_FANADD_AT_POINT3` 给出 `sigmaFan x V E1 v w`，再用
`INVERSE1_SIGMA_FAN` 对齐 `f1Fan` 的第二分量，最后展开 `f1Fan` 并用
`Prod.ext` 对齐两分量。

候选已有引理：
- `STEP3_REDUCE_FAN`（Kepler/Text/ConformingAuto9.lean:298）
- `SIGMA_FAN_OF_FANADD_AT_POINT3`（Kepler/Text/ConformingAuto11.lean:554）
- `INVERSE1_SIGMA_FAN`（Kepler/Text/Fan.lean:821）
- `f1Fan`（Kepler/Text/ConformingDefs.lean:87）
- `hypermapOfFan`（Kepler/Text/Fan.lean:1169）
- `add_edge_imp_card_set_edge_ge1_fan`（Kepler/Text/ConformingAuto9.lean:376）
- 缺口：HOL `hypermap_of_fan_rep`（fan.hl:2780）、
  `dartset_fully_surrounded_is_non_isolated_fan` 未以该名移植 -/
theorem f1_fan_of_f30_eq_f10 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      f10 = f1Fan x V E1 f30 := by
  rintro ⟨-, hcard, hfan80, -, -, -, -, -, -, -, -, -, hvu, huw, hwv, hsigma,
    -, -, hf10, hf30, hE1⟩
  have hsig3 : sigmaFan x V E1 w v = u :=
    SIGMA_FAN_OF_FANADD_AT_POINT3 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩
  have hwv_E1 : ({w, v} : Set V3) ∈ E1 := by
    rw [← hE1]
    exact Set.mem_union_right E (by simp [Set.pair_comm])
  have hinv : inverse1SigmaFan x V E1 w u = v := by
    rw [← hsig3]
    exact (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 v hwv_E1
  rw [hf10, hf30]
  simp only [f1Fan, hinv]

/-- HOL Conforming.hl :3731-3775 `f10_in_d1_fanadd`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ f10=(x,w,v,u)
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> f10 IN d1_fan (x,V,E1)
```

编码说明：`d1_fan (x,V,E1)`↦`dart1OfFan V E1`；`(x,w,v,u)`↦`(w,v)`，
`(x,v,u,w)`↦`(v,u)`，`(x,u,w,v)`↦`(u,w)`。额外携带 `hfan`、`hfan1`。

证明思路：由 `f1_fan_of_f10_eq_f20`、`f1_fan_of_f20_eq_f30`、
`f1_fan_of_f30_eq_f10` 得 `f1Fan x V E1` 的三循环
`f10 ↦ f20 ↦ f30 ↦ f10`；`SIGMA_FAN_OF_FANADD_AT_POINT3` 给
`sigmaFan x V E1 w v = u`，故 `f10 = (w,v)` 的第四分量正是
`sigmaFan x V E1 w v`，从而 `f10 ∈ dart1OfFan V E1`（定义展开）。

候选已有引理：
- `f1_fan_of_f10_eq_f20`（Kepler/Text/ConformingAuto11.lean:1153）
- `f1_fan_of_f20_eq_f30`（Kepler/Text/ConformingAuto11.lean:1227）
- `f1_fan_of_f30_eq_f10`（本文件上文）
- `SIGMA_FAN_OF_FANADD_AT_POINT3`（Kepler/Text/ConformingAuto11.lean:554）
- `dart1OfFan`（Kepler/Text/Fan.lean:86）
- 缺口：HOL `hypermap_of_fan_rep`（fan.hl:2780）、
  `dartset_fully_surrounded_is_non_isolated_fan` 未以该名移植 -/
theorem f10_in_d1_fanadd (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      f10 ∈ dart1OfFan V E1 := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hf10, _, _, hE1⟩ := h
  rw [hf10]
  change ({w, v} : Set V3) ∈ E1
  rw [← hE1]
  exact Set.mem_union_right E (by simp [Set.pair_comm])

/-- HOL Conforming.hl :3777-3798 `pair_disjoint_f10_f20_f30`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ f10=(x,w,v,u)
/\ f20=(x,v,u,w)
/\ f30=(x,u,w,v)
/\ E UNION {{v,w}}= E1
==> ~(f10= f20)/\ ~(f20= f30)/\ ~(f30=f10)
```

编码说明：结论的三个不等式对应三对收缩 dart 的互异；`remark1_fan`
（未移植）在 HOL 中给出 `{v,u},{u,w} ∈ E` 蕴含 `u≠v`、`w≠u`。额外携带
`hfan`、`hfan1`。

证明思路：把 `f10,f20,f30` 分别改写为 `(w,v),(v,u),(u,w)`，逐对用
`Prod.ext` 展开成点等式；`remark1_fan` 提供 `u≠v`、`w≠u`（以及
`v≠w`）排除各分量相等，从而三个不等式成立。

候选已有引理：
- `edge_ne_of_fan`（Kepler/Text/Fan.lean:1039）
- `dartOfFan_eq_dart1_of_surrounded`（Kepler/Text/Fan.lean:1084）
- `Prod.ext`/`Prod.ext_iff`（Mathlib）
- 缺口：HOL `remark1_fan`（fan.hl:423）未以该名移植 -/
theorem pair_disjoint_f10_f20_f30 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      ¬ (f10 = f20) ∧ ¬ (f20 = f30) ∧ ¬ (f30 = f10) := by
  rintro ⟨hfan, -, -, -, -, -, -, -, -, -, -, -, hvu, huw, -, -, -, -,
    hf10, hf20, hf30, -⟩
  have hne_vu : v ≠ u := edge_ne_of_fan hfan hvu
  have hne_uw : u ≠ w := edge_ne_of_fan hfan huw
  rw [hf10, hf20, hf30]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hne_vu (Prod.ext_iff.mp h).2
  · intro h
    exact hne_vu (Prod.ext_iff.mp h).1
  · intro h
    exact hne_uw (Prod.ext_iff.mp h).1

/-! ## `f1_fan` 在 `d_fan` 上的置换性与 `ds2` 的三元表示
    （Conforming.hl:3800-3990） -/

/-- HOL Conforming.hl :3800-3830 `f1_fan_permutes_prime`

HOL 原文：
```
!x:real^3 V:real^3->bool (E:(real^3->bool)->bool) p.
FAN(x,V,E) /\ p = ( \ t. res (t x V E ) (d1_fan (x,V,E)))
==> (p f1_fan) permutes (d_fan (x,V,E))
```

编码说明：`p` 是 HOL 的高阶函数，取 `t : real^3 -> (real^3->bool) ->
((real^3->bool)->bool) -> dart -> dart` 并返回
`res (t x V E) (d1_fan (x,V,E))`；Lean 中
`p : (V3 → Set V3 → Set (Set V3) → V3 × V3 → V3 × V3) → (V3 × V3 → V3 × V3)`，
`f1_fan`↦`f1Fan`，`d1_fan`↦`dart1OfFan`，`d_fan`↦`dartOfFan`，`res` 取
Set 版 `Kepler.Text.Fan.res`（Finset 版 `Kepler.Text.res` 遮蔽之）。
HOL `permutes` 未以该名移植，最接近的编码是集合层双射 `Set.BijOn`
（与 `hypermapOfFan` 的构造一致，Kepler/Text/Fan.lean:1174）。本定理不
使用 `hypermapOfFan`，故无需额外 `hfan` 参数。

证明思路：由 `finite_d_fan`（`finite_dart_fan`）与
`PERMUTES_FINITE_SURJECTIVE`（未移植；`Set.BijOn` 三分量）把结论化为
"映到 `d_fan` 内 + 单射 + 满射"；`into_domain_f1_fan`（未移植）给
映射入 `d_fan`；`permuters_of_enf_fan`（未移植）给 `f1_fan` 在
`d1_fan` 上的单射与满射，配合 `subset_d_fan`（`d1_fan ⊆ d_fan`）收口。

候选已有引理：
- `Kepler.Text.Fan.res`（Kepler/Text/Fan.lean:123，HOL `res`）
- `dart1OfFan`（Kepler/Text/Fan.lean:86）、`dartOfFan`（同:90）
- `f1Fan`（Kepler/Text/ConformingDefs.lean:87）
- `finite_dart_fan`（Kepler/Text/Fan.lean:872）
- `Equiv.permOfUniquePreimage`（Kepler/Text/Hypermap.lean:6221）
- 缺口：HOL `into_domain_f1_fan`（fan.hl:2469）、
  `permuters_of_enf_fan`（fan.hl:2174）、`subset_d_fan`、
  `PERMUTES_FINITE_SURJECTIVE` 未以该名移植；`permutes` 用 `Set.BijOn`
  代替 -/
private theorem f1Fan_eq_fFanPair_of_dart1_auto12 {x : V3} {V : Set V3}
    {E : Set (Set V3)} (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : f1Fan x V E d = fFanPair x V E d := by
  obtain ⟨a, b⟩ := d
  have hab : {a, b} ∈ E := by
    simpa only [dart1OfFan, Set.mem_setOf_eq] using hd
  have hba : {b, a} ∈ E := by rwa [Set.pair_comm]
  simp only [f1Fan, fFanPair]
  rw [inverse_sigma_fan_eq_inverse1 hfan hba]

private lemma hypermapOfFan_faceMap_eq_ca12 (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d = fFanPair x V E d := by
  unfold hypermapOfFan extendPerm
  unfold Kepler.Text.Fan.res
  exact if_pos (by
    simpa [(finite_dart1_fan hfan).coe_toFinset] using hd)

private lemma hypermapOfFan_faceMap_eq_f1Fan_ca12 (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d = f1Fan x V E d := by
  rw [hypermapOfFan_faceMap_eq_ca12 hfan hd,
    f1Fan_eq_fFanPair_of_dart1_auto12 hfan hd]

/-- HOL Conforming.hl :3832-3912 `card_ds2_fanadd_eq3`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> CARD ds2=3
```

编码说明：结论 `CARD ds2=3`↦`ds2.ncard = 3`。额外携带 `hfan`、`hfan1`。

证明思路：由 `SIGMA_FAN_OF_FANADD_AT_POINT3` 得 `f1Fan x V E1` 在
`ds2` 上把 `f10` 循环到 `f20`、`f30` 再回到 `f10`
（`in_orbit_lemma` 的各幂次特例）；`f10_in_d1_fanadd` 给
`f10 ∈ dart1OfFan V E1`；`f1_fan_permutes_prime` 与 `card_orbit_le`
给出轨道大小上界 3，`pair_disjoint_f10_f20_f30` 给
`{f10,f20,f30}` 基数 3，再用 `CARD_SUBSET_LE`（`Set.ncard_le_ncard`）
夹出 `ds2.ncard = 3`。

候选已有引理：
- `SIGMA_FAN_OF_FANADD_AT_POINT3`（Kepler/Text/ConformingAuto11.lean:554）
- `f10_in_d1_fanadd`（本文件上文）
- `pair_disjoint_f10_f20_f30`（本文件上文）
- `f1_fan_permutes_prime`（本文件上文）
- `card_orbit_le`（Kepler/Text/Hypermap.lean:1115）
- `Set.ncard_le_ncard`（Mathlib/Data/Set/Card.lean:657）
- 缺口：HOL `into_domain_power_efn_fan`（fan.hl:2694）、
  `in_orbit_lemma`（hypermap.hl:274/279）、`CARD_SUBSET_LE` 未以该名
  移植 -/
theorem card_ds2_fanadd_eq3 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      ds2.ncard = 3 := by
  intro h
  have h' := h
  obtain ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have h10d1 : f10 ∈ dart1OfFan V E1 :=
    f10_in_d1_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
      hfan hfan1 h'
  have hEsub : E ⊆ E1 := by
    intro e he
    rw [← hE1]
    exact Set.mem_union_left _ he
  have h20d1 : f20 ∈ dart1OfFan V E1 := by
    rw [hf20]
    exact hEsub hvu
  have h30d1 : f30 ∈ dart1OfFan V E1 := by
    rw [hf30]
    exact hEsub huw
  have h12 : f1Fan x V E1 f10 = f20 :=
    (f1_fan_of_f10_eq_f20 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf10, hf20, hE1⟩).symm
  have h23 : f1Fan x V E1 f20 = f30 :=
    (f1_fan_of_f20_eq_f30 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f20 f30
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf20, hf30, hE1⟩).symm
  have h31 : f1Fan x V E1 f30 = f10 :=
    (f1_fan_of_f30_eq_f10 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f30
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf10, hf30, hE1⟩).symm
  have hfm10 : (hypermapOfFan x V E1 hfan1).faceMap f10 = f20 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h10d1, h12]
  have hfm20 : (hypermapOfFan x V E1 hfan1).faceMap f20 = f30 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h20d1, h23]
  have hfm30 : (hypermapOfFan x V E1 hfan1).faceMap f30 = f10 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h30d1, h31]
  have hfm_wv : (hypermapOfFan x V E1 hfan1).faceMap (w, v) = f20 := by
    rw [← hf10]; exact hfm10
  have hper : ((hypermapOfFan x V E1 hfan1).faceMap ^ 3) (w, v) = (w, v) := by
    rw [Equiv.Perm.coe_pow]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hfm_wv, hfm20, hfm30, hf10]
  have hdisj := pair_disjoint_f10_f20_f30 x V E E1 ds f1 f2 f3 v u w ds1 ds2
    f10 f20 f30 hfan hfan1 h'
  obtain ⟨hne12, hne23, hne31⟩ := hdisj
  have hS3sub : ({f10, f20, f30} : Set (V3 × V3)) ⊆ ds2 := by
    intro y hy
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [hds2]
    change y ∈ orbitMap (hypermapOfFan x V E1 hfan1).faceMap (w, v)
    rcases hy with rfl | rfl | rfl
    · rw [hf10]; exact mem_orbitMap_self _ _
    · exact ⟨1, by rw [pow_one]; rw [← hf10]; exact hfm10⟩
    · exact ⟨2, by
        rw [Equiv.Perm.coe_pow]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_zero_apply]
        rw [← hf10, hfm10, hfm20]⟩
  have hS3ncard : ({f10, f20, f30} : Set (V3 × V3)).ncard = 3 := by
    have h13 : f10 ≠ f30 := fun hh => hne31 hh.symm
    rw [Set.ncard_insert_of_notMem (by simp [hne12, h13]),
      Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hlow : 3 ≤ ds2.ncard := by
    have hle := Set.ncard_le_ncard hS3sub (show ds2.Finite from by
      rw [hds2]
      exact (hypermapOfFan x V E1 hfan1).face_finite (w, v))
    rwa [hS3ncard] at hle
  have hupper : ds2.ncard ≤ 3 := by
    rw [hds2]
    change (orbitMap (hypermapOfFan x V E1 hfan1).faceMap (w, v)).ncard ≤ 3
    exact card_orbit_le (hypermapOfFan x V E1 hfan1).faceMap (by norm_num) hper
  exact le_antisymm hupper hlow

/-- HOL Conforming.hl :3914-3990 `reperentation_of_ds2`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> ds2={f10,f20,f30}
```

编码说明：结论 `ds2={f10,f20,f30}`↦
`ds2 = ({f10, f20, f30} : Set (V3 × V3))`。额外携带 `hfan`、`hfan1`。
（HOL 定理名拼写 `reperentation` 为原文笔误，按"名字 = HOL 名"保留。）

证明思路：与 `card_ds2_fanadd_eq3` 同：`SIGMA_FAN_OF_FANADD_AT_POINT3`
与 `in_orbit_lemma` 给 `{f10,f20,f30} ⊆ ds2`；`f1_fan_permutes_prime`
与 `card_orbit_le` 给 `ds2.ncard ≤ 3`；`pair_disjoint_f10_f20_f30` 给
`{f10,f20,f30}` 基数 3，故两边都是基数 3 且一边含于另一边，用
`Set.eq_of_subset_of_ncard_le` 收口。

候选已有引理：
- `SIGMA_FAN_OF_FANADD_AT_POINT3`（Kepler/Text/ConformingAuto11.lean:554）
- `f10_in_d1_fanadd`（本文件上文）
- `pair_disjoint_f10_f20_f30`（本文件上文）
- `f1_fan_permutes_prime`（本文件上文）
- `card_orbit_le`（Kepler/Text/Hypermap.lean:1115）
- `Set.eq_of_subset_of_ncard_le`、`Set.ncard_le_ncard`
  （Mathlib/Data/Set/Card.lean:862 / :657）
- 缺口：HOL `into_domain_power_efn_fan`（fan.hl:2694）、
  `in_orbit_lemma`（hypermap.hl:274/279）、`CARD_SUBSET_LE` 未以该名
  移植 -/
theorem reperentation_of_ds2 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      ds2 = ({f10, f20, f30} : Set (V3 × V3)) := by
  intro h
  have h' := h
  obtain ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have h10d1 : f10 ∈ dart1OfFan V E1 :=
    f10_in_d1_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
      hfan hfan1 h'
  have hEsub : E ⊆ E1 := by
    intro e he
    rw [← hE1]
    exact Set.mem_union_left _ he
  have h20d1 : f20 ∈ dart1OfFan V E1 := by
    rw [hf20]
    exact hEsub hvu
  have h30d1 : f30 ∈ dart1OfFan V E1 := by
    rw [hf30]
    exact hEsub huw
  have h12 : f1Fan x V E1 f10 = f20 :=
    (f1_fan_of_f10_eq_f20 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf10, hf20, hE1⟩).symm
  have h23 : f1Fan x V E1 f20 = f30 :=
    (f1_fan_of_f20_eq_f30 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f20 f30
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf20, hf30, hE1⟩).symm
  have h31 : f1Fan x V E1 f30 = f10 :=
    (f1_fan_of_f30_eq_f10 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f30
      hfan hfan1
      ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
        hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
        hf10, hf30, hE1⟩).symm
  have hfm10 : (hypermapOfFan x V E1 hfan1).faceMap f10 = f20 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h10d1, h12]
  have hfm20 : (hypermapOfFan x V E1 hfan1).faceMap f20 = f30 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h20d1, h23]
  have hfm30 : (hypermapOfFan x V E1 hfan1).faceMap f30 = f10 := by
    rw [hypermapOfFan_faceMap_eq_f1Fan_ca12 hfan1 h30d1, h31]
  have hfm_wv : (hypermapOfFan x V E1 hfan1).faceMap (w, v) = f20 := by
    rw [← hf10]; exact hfm10
  have hper : ((hypermapOfFan x V E1 hfan1).faceMap ^ 3) (w, v) = (w, v) := by
    rw [Equiv.Perm.coe_pow]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hfm_wv, hfm20, hfm30, hf10]
  have hdisj := pair_disjoint_f10_f20_f30 x V E E1 ds f1 f2 f3 v u w ds1 ds2
    f10 f20 f30 hfan hfan1 h'
  obtain ⟨hne12, hne23, hne31⟩ := hdisj
  have hS3sub : ({f10, f20, f30} : Set (V3 × V3)) ⊆ ds2 := by
    intro y hy
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [hds2]
    change y ∈ orbitMap (hypermapOfFan x V E1 hfan1).faceMap (w, v)
    rcases hy with rfl | rfl | rfl
    · rw [hf10]; exact mem_orbitMap_self _ _
    · exact ⟨1, by rw [pow_one]; rw [← hf10]; exact hfm10⟩
    · exact ⟨2, by
        rw [Equiv.Perm.coe_pow]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_zero_apply]
        rw [← hf10, hfm10, hfm20]⟩
  have hS3ncard : ({f10, f20, f30} : Set (V3 × V3)).ncard = 3 := by
    have h13 : f10 ≠ f30 := fun hh => hne31 hh.symm
    rw [Set.ncard_insert_of_notMem (by simp [hne12, h13]),
      Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hle : ds2.ncard ≤ ({f10, f20, f30} : Set (V3 × V3)).ncard := by
    have hupper : ds2.ncard ≤ 3 := by
      rw [hds2]
      change (orbitMap (hypermapOfFan x V E1 hfan1).faceMap (w, v)).ncard ≤ 3
      exact card_orbit_le (hypermapOfFan x V E1 hfan1).faceMap (by norm_num) hper
    rw [hS3ncard]; exact hupper
  exact (Set.eq_of_subset_of_ncard_le hS3sub hle (by
    rw [hds2]
    exact (hypermapOfFan x V E1 hfan1).face_finite (w, v))).symm

/-! ## `ds1` 与 `ds2` 不相交、`pr23` 的基数与 `tran` 的存在性
    （Conforming.hl:3992-4155） -/

/-- HOL Conforming.hl :3992-4034 `edge_not_in_ds2`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
/\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ f10=(x,w,v,u)
/\ f20=(x,v,u,w)
/\ f30=(x,u,w,v)
/\ E UNION {{v,w}}=E1
==> ~((x,v,w,sigma_fan x V E1 v w) IN ds2)
```

编码说明：`(x,v,w,sigma_fan x V E1 v w)`↦`(v,w)`（即 `ds1` 的生成 dart）。
额外携带 `hfan`、`hfan1`。

证明思路：由 `reperentation_of_ds2` 把 `ds2` 写成 `{f10,f20,f30}`，再
逐项用 `Prod.ext` 排除 `(v,w)=(w,v)`、`(v,w)=(v,u)`、`(v,w)=(u,w)`；
`remark1_fan`（未移植）提供 `v≠w`、`v≠u`、`w≠u`，并用
`SIGMA_FAN` 排除 `sigma_fan x V E1 v w = w` 等退化情形。

候选已有引理：
- `reperentation_of_ds2`（本文件上文）
- `SIGMA_FAN`（Kepler/Text/Fan.lean:317）
- `edge_ne_of_fan`（Kepler/Text/Fan.lean:1039）
- `Set.mem_insert_iff`、`Prod.ext`（Mathlib）
- 缺口：HOL `remark1_fan`（fan.hl:423）未以该名移植 -/
theorem edge_not_in_ds2 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      (v, w) ∉ ds2 := by
  intro h
  have h' := h
  obtain ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have hvu_ne : v ≠ u := edge_ne_of_fan hfan hvu
  have huw_ne : u ≠ w := edge_ne_of_fan hfan huw
  have hvw_ne : v ≠ w := by
    intro hvw
    have hw_mem : w ∈ setOfEdge u V E :=
      (properties_of_setOfEdge_fan x V E u w hfan).mp huw
    have hne : setOfEdge u V E ≠ {w} := by
      intro hset
      have huV : u ∈ V := (fan_mem_of_edge hfan huw).1
      have hlt : 1 < (setOfEdge u V E).ncard := hcard u huV
      rw [hset, Set.ncard_singleton] at hlt
      exact Nat.lt_irrefl 1 hlt
    exact (SIGMA_FAN hne hfan hw_mem).2.1 (hsigma.trans hvw)
  have hds2_eq : ds2 = ({f10, f20, f30} : Set (V3 × V3)) :=
    reperentation_of_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2
      f10 f20 f30 hfan hfan1 h'
  intro hmem
  rw [hds2_eq] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hmem | hmem | hmem
  · rw [hf10] at hmem
    exact hvw_ne (Prod.ext_iff.mp hmem).1
  · rw [hf20] at hmem
    exact huw_ne (Prod.ext_iff.mp hmem).2.symm
  · rw [hf30] at hmem
    exact hvu_ne (Prod.ext_iff.mp hmem).1

/-- HOL Conforming.hl :4036-4063 `disjoint_ds1_and_ds2`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v
/\ ds1 = face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2 = face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> ~(ds1=ds2)
```

编码说明：`ds1 = face (...) (v,w)`，故 `ds1` 含 `(v,w)`（`orbitMap` 的
0 次幂即自身）；`edge_not_in_ds2` 给 `(v,w) ∉ ds2`，故 `ds1 ≠ ds2`。
额外携带 `hfan`、`hfan1`。

证明思路：`MONO_NOT` + 假设 `ds1 = ds2`，把 `ds1` 展开为
`orbitMap faceMap (v,w)` 并取 `0` 次幂（`POWER;I_DEF`）得
`(v,w) ∈ ds2`，与 `edge_not_in_ds2` 矛盾。

候选已有引理：
- `edge_not_in_ds2`（本文件上文）
- `Hypermap.face`（Kepler/Text/Hypermap.lean:846）
- `pow_apply_mem_orbitMap`（Kepler/Text/Hypermap.lean:717）
- `Set.eq_of_subset_of_ncard_le`（Mathlib/Data/Set/Card.lean:862）
- 缺口：HOL `face`/`orbit_map` 的直接展开在移植中以 `Hypermap.face`
  的 `orbitMap` 定义呈现 -/
theorem disjoint_ds1_and_ds2 (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      ds1 ≠ ds2 := by
  intro h
  have h' := h
  obtain ⟨hfan, hcard, hfan80, hds, hds3, hf123, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have hnot : (v, w) ∉ ds2 :=
    edge_not_in_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
      hfan hfan1 h'
  have hmem : (v, w) ∈ ds1 := by
    rw [hds1]
    exact (hypermapOfFan x V E1 hfan1).mem_face_self (v, w)
  intro heq
  exact hnot (heq ▸ hmem)

end Kepler.Text
