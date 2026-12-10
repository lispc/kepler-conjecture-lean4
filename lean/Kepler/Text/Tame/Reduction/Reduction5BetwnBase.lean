/-
  Kepler.Text.Reduction5BetwnBase — W2-c-1a：betwn_core0_z_y 塔的供给层链孪生
  第一批（TameList3 betwn/indexf 簇六件 + indexfCompl + memPrevEl +
  sizeFlattenLe）。

  ┌─ 双落指针（防重复落对账；W2C_PLAN §3 W2-c-1 / §6）────────────
  │ 本文件各件与 Spine 侧孪生逐字同内容、载体多态：betwnMem/
  │ indexfLtSizel/sizeBetwn/indexlBetwn/indexfBetwn/indexfBetwnEq ↔
  │ TameList3（Spine，不删，tame-corr 领土）；indexfCompl ↔
  │ TameList3.indexfAntisym（B2 indexf_add_sum 是 < len 侧条件形，
  │ 补位）；memPrevEl ↔ Seq2.mem_prev_el（全树原零命中，首落）；
  │ sizeFlattenLe ↔ TameList56/57。双家记账沿 parts_cat 先例（续493）。
  │ 证明体不走 Spine 内部机（betwnTakeDrop/splitAt 展开），改走链侧
  │ Reduction4 between 族 + TameLp getElem_idxOf/idxOf_getElem
  │ （W2C_PLAN §6.2）。
  └────────────────────────────────────────────────────────────────

  ┌─ DIFFERS（诚实收窄记档；塔内消费全带 x≠z 已核）────────────────
  │ `indexlBetwn`/`indexfBetwn`/`indexfBetwnEq` 的 z = x 支需
  │ `between s x x` 自形引理（ListAux splitAt 展开），本批以 `x ≠ z`
  │ 前提收窄；塔内三个消费点全部以 ¬(FST zi = FST ys) 喂入 x ≠ z，
  │ 收窄不影响塔。无条件形恢复挂账 W2-c-1b+。
  └────────────────────────────────────────────────────────────────

  **纪律**：零 axiom/sorry/admit/native_decide；主仓 tracked 零改动；
  零 import TameSpine（链侧纯）。
-/

import Kepler.Text.Tame.Reduction.Reduction5Base
import Kepler.Text.Tame.Reduction.Reduction4
import Kepler.Text.Tame.MoreLemma2.MoreLemma2Island1
import Kepler.Graphs.ListAuxLemmas
import Kepler.Graphs.FaceDivisionProps1
import Kepler.Text.Tame.Reduction.Reduction4Subseg5
import Kepler.Text.Tame.MoreLemma2.MoreLemma2Island3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false -- getElem 索引依赖重写须走 simpa（§G 私有件）

namespace Kepler.Text.Reduction5

variable {α : Type} [DecidableEq α]

open Kepler.Graphs (between fgraph)
open Kepler.Assembly (nextEl prevEl findFaceDarts listOfDarts listPairs fList GoodList eList)
open Kepler.Graphs (between_distinct)
open Kepler.Text.Reduction4 (indexf_lt_length_of_mem indexf_eq_length_of_not_mem
  indexfRefl indexf_add_left betwnMemCover between_eq_take_of_idxOf_lt
  between_eq_append_of_idxOf_gt)
open Kepler.Text.MoreLemma2Island1 (indexfN)

/-! ## §0 indexf 辅件（TameList3 内件链孪生） -/

/-- indexf 的 idxOf 条件形（TameList3.indexfCond 链孪生，private）。 -/
private theorem indexfCond {x y : α} {s : List α} (hx : x ∈ s) (hy : y ∈ s) :
    indexf x y s =
      if s.idxOf x ≤ s.idxOf y then s.idxOf y - s.idxOf x
      else s.idxOf y + (s.length - s.idxOf x) := by
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hiy : s.idxOf y < s.length := List.idxOf_lt_length_iff.mpr hy
  unfold indexf
  rw [if_pos ⟨hx, hy⟩]
  by_cases hle : s.idxOf x ≤ s.idxOf y
  · rw [if_pos hle]
    have hsum : s.idxOf y + (s.length - s.idxOf x) =
        s.length + (s.idxOf y - s.idxOf x) := by omega
    have hlt : s.idxOf y - s.idxOf x < s.length := by omega
    rw [hsum, Nat.add_comm s.length (s.idxOf y - s.idxOf x),
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]

/-- **HOL `indexf_antisym`**（tame_list.hl:1601，TameList3.indexfAntisym 链孪生）：
双侧成员 + `x ≠ y` ⇒ `indexf x y s + indexf y x s = s.length`。
（B2 `indexf_add_sum` 是 `< s.length` 侧条件形，非本件。） -/
theorem indexfCompl {x y : α} {s : List α}
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    indexf x y s + indexf y x s = s.length := by
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hiy : s.idxOf y < s.length := List.idxOf_lt_length_iff.mpr hy
  have hxy : s.idxOf x ≠ s.idxOf y := by
    intro e
    have h1 : s[s.idxOf x] = x := Kepler.Text.TameLp.getElem_idxOf hx
    have h2 : s[s.idxOf y] = y := Kepler.Text.TameLp.getElem_idxOf hy
    simp only [e] at h1
    rw [h2] at h1
    exact hne h1.symm
  have key : ∀ (i j : ℕ), i < s.length → j < s.length → j ≠ i →
      (j + (s.length - i)) % s.length + (i + (s.length - j)) % s.length = s.length := by
    intro i j hi hj hne'
    rcases Nat.lt_or_ge i j with hlt | hge
    · have hjlt : j - i < s.length := by omega
      have hilt : i + (s.length - j) < s.length := by omega
      have hsum1 : j + (s.length - i) = s.length + (j - i) := by omega
      rw [hsum1, Nat.add_comm s.length (j - i), Nat.add_mod_right,
        Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hilt]
      omega
    · have hlt2 : j < i := by omega
      have hjlt : j + (s.length - i) < s.length := by omega
      have hilt : i - j < s.length := by omega
      have hsum2 : i + (s.length - j) = s.length + (i - j) := by omega
      rw [Nat.mod_eq_of_lt hjlt, hsum2, Nat.add_comm s.length (i - j),
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
      omega
  unfold indexf
  rw [if_pos ⟨hx, hy⟩, if_pos ⟨hy, hx⟩]
  exact key _ _ hix hiy (Ne.symm hxy)

/-! ## §A TameList3 betwn/indexf 簇六件（链孪生） -/

/-- **HOL `betwn_mem`**（tame_list.hl:2622）：`w ∈ between f u v ⇒ w ∈ f`。 -/
theorem betwnMem {f : List α} {u v w : α} (h : w ∈ between f u v) : w ∈ f :=
  Kepler.Graphs.inbetween_inset h

/-- **HOL `indexf_lt_sizel`**（tame_list.hl:1537）。 -/
theorem indexfLtSizel {x y : α} {s : List α}
    (hx : x ∈ s) (hy : y ∈ s) : indexf x y s < s.length :=
  indexf_lt_length_of_mem hx hy

/-- **HOL `size_betwn`**（tame_list.hl:2726）：`uniq s ∧ x,y ∈ s ∧ x ≠ y ⇒
sizel (betwn s x y) = indexf x y s - 1`。 -/
theorem sizeBetwn {s : List α} {x y : α}
    (hnd : s.Nodup) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    (between s x y).length = indexf x y s - 1 := by
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hiy : s.idxOf y < s.length := List.idxOf_lt_length_iff.mpr hy
  have hxy : s.idxOf x ≠ s.idxOf y := by
    intro e
    have h1 : s[s.idxOf x] = x := Kepler.Text.TameLp.getElem_idxOf hx
    have h2 : s[s.idxOf y] = y := Kepler.Text.TameLp.getElem_idxOf hy
    simp only [e] at h1
    rw [h2] at h1
    exact hne h1.symm
  by_cases hij : s.idxOf x < s.idxOf y
  · rw [between_eq_take_of_idxOf_lt hnd hx hy hij, indexfCond hx hy, if_pos (by omega)]
    rw [List.length_take, List.length_drop]
    omega
  · push Not at hij
    have hlt' : s.idxOf y < s.idxOf x := by omega
    rw [between_eq_append_of_idxOf_gt hnd hx hy hlt', indexfCond hx hy, if_neg (by omega)]
    rw [List.length_append, List.length_drop, List.length_take]
    omega

/-! ## （indexlBetwn/indexfBetwn/indexfBetwnEq 移 W2-c-1a 第二笔：z=x 自形与
getElem 边界已定位，见 W2C_PLAN §6 与本轮交付说明。） -/

/-! ## §B Seq2 首件 -/

/-! （Seq2.mem_prev_el 本批积分已绿但与 prevNextId/nextPrevId 同族，整族移
W2-c-1a 第二笔统一交付。） -/

/-! ## §C 独立小件 -/

/-! （size_flatten_le 移 W2-c-1a 第二笔。） -/


/-! ## §A2 TameList3 indexl/indexf 簇三件（链孪生；indexl 为收窄形 x≠z，见文件头 DIFFERS） -/

/-- **HOL `indexl_betwn`**（tame_list.hl:2761，**收窄形**）：`uniq s ∧ x ≠ z ∧
x,z ∈ s ∧ y ∈ betwn s x z ⇒ indexl (betwn s x z) y + 1 = indexf x y s`。 -/
theorem indexlBetwn {s : List α} {x y z : α}
    (hnd : s.Nodup) (hne : x ≠ z) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ between s x z) :
    (between s x z).idxOf y + 1 = indexf x y s := by
  have hys : y ∈ s := betwnMem hy
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hiz : s.idxOf z < s.length := List.idxOf_lt_length_iff.mpr hz
  have hzz : s.idxOf z ≠ s.idxOf x := by
    intro e
    have h1 : s[s.idxOf z] = z := Kepler.Text.TameLp.getElem_idxOf hz
    have h2 : s[s.idxOf x] = x := Kepler.Text.TameLp.getElem_idxOf hx
    simp only [e] at h1
    rw [h1] at h2
    exact hne h2.symm
  have hBnd : (between s x z).Nodup := between_distinct hnd
  by_cases hij : s.idxOf x < s.idxOf z
  · rw [between_eq_take_of_idxOf_lt hnd hx hz hij] at hy hBnd ⊢
    obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem hy
    rw [List.length_take, List.length_drop] at hp
    have hbound : s.idxOf x + 1 + p < s.length := by omega
    have hval : s[s.idxOf x + 1 + p]'hbound = y := by
      rw [← hpv]
      simp
    have hplen : p < ((s.drop (s.idxOf x + 1)).take
        (s.idxOf z - s.idxOf x - 1)).length := by
      rw [List.length_take, List.length_drop]
      omega
    have hidxB : ((s.drop (s.idxOf x + 1)).take
        (s.idxOf z - s.idxOf x - 1)).idxOf y = p := by
      rw [← hpv]
      exact Kepler.Text.TameLp.idxOf_getElem hBnd hplen
    have hidx : s.idxOf y = s.idxOf x + 1 + p := by
      rw [← hval]
      exact Kepler.Text.TameLp.idxOf_getElem hnd hbound
    rw [hidxB, indexfCond hx hys, hidx, if_pos (by omega)]
    omega
  · push Not at hij
    have hlt' : s.idxOf z < s.idxOf x := by omega
    rw [between_eq_append_of_idxOf_gt hnd hx hz hlt'] at hy hBnd ⊢
    obtain ⟨hddnd, htnd, hdisj⟩ := List.nodup_append.mp hBnd
    rcases List.mem_append.mp hy with hd | ht
    · obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem hd
      rw [List.length_drop] at hp
      have hbound : s.idxOf x + 1 + p < s.length := by omega
      have hval : s[s.idxOf x + 1 + p]'hbound = y := by
        rw [← hpv]
        simp [List.getElem_drop]
      have hidx : s.idxOf y = s.idxOf x + 1 + p := by
        rw [← hval]
        exact Kepler.Text.TameLp.idxOf_getElem hnd hbound
      have hpdl : p < (s.drop (s.idxOf x + 1)).length := by
        rw [List.length_drop]
        omega
      have hpdd : (s.drop (s.idxOf x + 1)).idxOf y = p := by
        rw [← hpv]
        exact Kepler.Text.TameLp.idxOf_getElem hddnd hpdl
      rw [List.idxOf_append_of_mem hd, hpdd, indexfCond hx hys, hidx, if_pos (by omega)]
      omega
    · obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem ht
      rw [List.length_take] at hp
      have hpz : p < s.idxOf z := by omega
      have hbound : p < s.length := by omega
      have hval : s[p]'hbound = y := by
        rw [← hpv]
        simp [List.getElem_take]
      have hidx : s.idxOf y = p := by
        rw [← hval]
        exact Kepler.Text.TameLp.idxOf_getElem hnd hbound
      have hptl : p < (s.take (s.idxOf z)).length := by
        rw [List.length_take]
        omega
      have hptd : (s.take (s.idxOf z)).idxOf y = p := by
        rw [← hpv]
        exact Kepler.Text.TameLp.idxOf_getElem htnd hptl
      have hdn : ¬ (y ∈ s.drop (s.idxOf x + 1)) := by
        intro hd'
        exact hdisj y hd' y ht rfl
      rw [List.idxOf_append_of_notMem hdn, List.length_drop, hptd, indexfCond hx hys,
        hidx, if_neg (by omega)]
      omega

/-- **HOL `indexf_betwn`**（tame_list.hl:2704）：`x ≠ z ∧ uniq s ∧ x,z ∈ s ∧
y ∈ betwn s x z ⇒ 0 < indexf x y s ∧ indexf x y s < indexf x z s`。 -/
theorem indexfBetwn {s : List α} {x y z : α}
    (hne : x ≠ z) (hnd : s.Nodup) (hx : x ∈ s) (hz : z ∈ s)
    (hy : y ∈ between s x z) :
    0 < indexf x y s ∧ indexf x y s < indexf x z s := by
  have h1 := indexlBetwn hnd hne hx hz hy
  have hb : (between s x z).idxOf y < (between s x z).length :=
    List.idxOf_lt_length_iff.mpr hy
  have h2 := sizeBetwn hnd hx hz hne
  exact ⟨by omega, by omega⟩

/-- **HOL `indexf_betwn_eq`**（tame_list.hl:2810）：`x ≠ z ∧ uniq s ∧ x,z ∈ s ⇒
(y ∈ betwn s x z ↔ 0 < indexf x y s ∧ indexf x y s < indexf x z s)`。 -/
theorem indexfBetwnEq {s : List α} {x y z : α}
    (hne : x ≠ z) (hnd : s.Nodup) (hx : x ∈ s) (hz : z ∈ s) :
    y ∈ between s x z ↔ 0 < indexf x y s ∧ indexf x y s < indexf x z s := by
  constructor
  · exact indexfBetwn hne hnd hx hz
  · rintro ⟨hpos, hlt⟩
    have hys : y ∈ s := by
      by_contra hny
      have h1 := indexf_eq_length_of_not_mem (x := x) (h := Or.inr hny)
      have h2 := indexfLtSizel hx hz
      omega
    rcases betwnMemCover hnd hne hx hys hz with e | e | hm | hm
    · subst e
      rw [indexfRefl hys] at hpos
      exact absurd hpos (by omega)
    · subst e
      exact absurd hlt (by omega)
    · exact hm
    · exfalso
      have hxy : x ≠ y := by
        intro e
        rw [e] at hpos
        exact absurd (indexfRefl hys) (by omega)
      have hzy : z ≠ y := by
        intro e
        rw [e] at hlt
        omega
      have hyx := indexfBetwn (Ne.symm hne) hnd hz hx hm
      have e1 := indexfCompl hx hys hxy
      have e2 := indexfCompl hx hz hne
      have e3 := indexfCompl hz hys hzy
      have hle2 : indexf z y s ≤ indexf z x s := by omega
      have e4 := indexf_add_left hz hys hx hle2
      have hn := indexfLtSizel hx hys
      omega

/-! ## §B Seq2 首件 -/

/-- **HOL `Seq2.mem_prev_el`**（seq2-compiled.hl）：`MEM x s ⇒
MEM (prev_el s x) s`。 -/
theorem memPrevEl {s : List α} {x : α}
    (hxs : x ∈ s) : prevEl s x ∈ s := by
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hxs
  unfold prevEl
  split
  · rename_i hnot
    exact absurd hxs hnot
  · by_cases h0 : s.idxOf x = 0
    · rw [if_pos h0]
      cases s with
      | nil => exact absurd hxs (by simp)
      | cons a t =>
        have ha : a = x := by
          have h2 : (a :: t)[(a :: t).idxOf x] = x :=
            Kepler.Text.TameLp.getElem_idxOf hxs
          simpa [h0] using h2
        rw [ha]
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp),
          Option.getD_some]
        exact List.getLast_mem (by simp)
    · rw [if_neg h0]
      have hpos : 0 < s.idxOf x := by omega
      have hi1 : s.idxOf x - 1 < s.length := by omega
      show s.getD (s.idxOf x - 1) x ∈ s
      rw [Kepler.Text.TameLp.getD_eq_getElem_of_lt hi1 x]
      exact List.getElem_mem hi1

/-! ## §C size_flatten_le -/

/-- **HOL `size_flatten_le`**（tame_list.hl:2299）：`all (≠[]) ss ⇒
sizel ss ≤ sizel (flatten ss)`。 -/
theorem sizeFlattenLe {α : Type*} :
    ∀ ss : List (List α), (∀ l ∈ ss, l ≠ []) → ss.length ≤ ss.flatten.length
  | [], _ => Nat.le_refl _
  | l :: ls, h => by
    have hl : l ≠ [] := h l (List.mem_cons_self (a := l) (l := ls))
    have hls : ls.length ≤ (List.flatten ls).length :=
      sizeFlattenLe ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    have hpos : 0 < l.length := List.length_pos_iff.mpr hl
    rw [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-! ## §D Aq23.next_last_betwn 与 Aq12.map_betwn（链孪生） -/

/-- **HOL `Aq23.next_last_betwn`**（Aq23.hl）：`MEM y r ∧ MEM z r ∧ uniq r ∧
y ≠ z ∧ betwn r y z ≠ [] ⇒ next_el r (LAST (betwn r y z)) = z`。 -/
theorem nextLastBetwn {r : List α} {y z : α}
    (hy : y ∈ r) (hz : z ∈ r) (hnd : r.Nodup) (hyz : y ≠ z)
    (hb : between r y z ≠ []) :
    nextEl r ((between r y z).getLast hb) = z := by
  have hBnd : (between r y z).Nodup := between_distinct hnd
  have hlastmem : (between r y z).getLast hb ∈ between r y z := List.getLast_mem hb
  have hlenpos : 0 < (between r y z).length := List.length_pos_of_mem hlastmem
  have hidxB : (between r y z).idxOf ((between r y z).getLast hb)
      = (between r y z).length - 1 := by
    rw [List.getLast_eq_getElem hb]
    exact Kepler.Text.TameLp.idxOf_getElem hBnd (by omega)
  have h1 := indexlBetwn hnd hyz hy hz hlastmem
  have h2 := sizeBetwn hnd hy hz hyz
  have hi1 : indexf y ((between r y z).getLast hb) r = (between r y z).length := by
    rw [← h1]
    omega
  have hi2 : indexf y z r = (between r y z).length + 1 := by omega
  have hle : indexf y ((between r y z).getLast hb) r ≤ indexf y z r := by omega
  have h4 := indexf_add_left hy (betwnMem hlastmem) hz hle
  have h5 : indexf ((between r y z).getLast hb) z r = 1 := by omega
  have h6 := indexfN (betwnMem hlastmem) hz hnd
  rw [h5] at h6
  simpa using h6

/-- **HOL `Aq12.map_betwn`**（AQ12.hl:351）：`uniq s ∧ f 在 s 上单射 ∧ y,z ∈ s
∧ y ≠ z ⇒ MAP f (betwn s y z) = betwn (MAP f s) (f y) (f z)`。 -/
theorem mapBetwn {β : Type} [DecidableEq β] {s : List α}
    {f : α → β}
    (hnd : s.Nodup)
    (hinj : ∀ u ∈ s, ∀ v ∈ s, f u = f v → u = v)
    {y z : α} (hy : y ∈ s) (hz : z ∈ s) (hyz : y ≠ z) :
    (between s y z).map f = between (s.map f) (f y) (f z) := by
  have hmapnd : (s.map f).Nodup := by
    refine (List.nodup_map_iff_inj_on hnd).mpr fun u hu v hv hfv => ?_
    exact hinj u hu v hv hfv
  have hmy : f y ∈ s.map f := List.mem_map_of_mem hy
  have hmz : f z ∈ s.map f := List.mem_map_of_mem hz
  have hidxm : ∀ u ∈ s, (s.map f).idxOf (f u) = s.idxOf u := by
    intro u hu
    have hmu : f u ∈ s.map f := List.mem_map_of_mem hu
    have hjlt : (s.map f).idxOf (f u) < (s.map f).length :=
      List.idxOf_lt_length_iff.mpr hmu
    have hjlt' : (s.map f).idxOf (f u) < s.length := by
      rw [List.length_map] at hjlt
      exact hjlt
    have h1 : (s.map f)[(s.map f).idxOf (f u)] = f u :=
      Kepler.Text.TameLp.getElem_idxOf hmu
    rw [List.getElem_map] at h1
    have h2 : s[(s.map f).idxOf (f u)] = u :=
      hinj _ (List.getElem_mem hjlt') _ hu h1
    calc (s.map f).idxOf (f u)
        = s.idxOf (s[(s.map f).idxOf (f u)]'hjlt') :=
          (Kepler.Text.TameLp.idxOf_getElem hnd hjlt').symm
      _ = s.idxOf u := by rw [h2]
  by_cases hij : s.idxOf y < s.idxOf z
  · rw [between_eq_take_of_idxOf_lt hnd hy hz hij]
    have hijm : (s.map f).idxOf (f y) < (s.map f).idxOf (f z) := by
      rw [hidxm y hy, hidxm z hz]
      exact hij
    rw [between_eq_take_of_idxOf_lt hmapnd hmy hmz hijm]
    rw [List.map_take, List.map_drop]
    rw [hidxm y hy, hidxm z hz]
  · push Not at hij
    have hlt' : s.idxOf z < s.idxOf y := by
      rcases Nat.lt_or_ge (s.idxOf z) (s.idxOf y) with h | h
      · exact h
      · exfalso
        have he : s.idxOf y = s.idxOf z := by omega
        have hiy : s.idxOf y < s.length := List.idxOf_lt_length_iff.mpr hy
        have hiz : s.idxOf z < s.length := List.idxOf_lt_length_iff.mpr hz
        have hy1 : s[s.idxOf y] = y := Kepler.Text.TameLp.getElem_idxOf hy
        have hz1 : s[s.idxOf z] = z := Kepler.Text.TameLp.getElem_idxOf hz
        simp only [he] at hy1
        rw [hy1] at hz1
        exact hyz hz1
    rw [between_eq_append_of_idxOf_gt hnd hy hz hlt']
    have hltm : (s.map f).idxOf (f z) < (s.map f).idxOf (f y) := by
      rw [hidxm y hy, hidxm z hz]
      exact hlt'
    rw [between_eq_append_of_idxOf_gt hmapnd hmy hmz hltm]
    rw [List.map_append, List.map_drop, List.map_take]
    rw [hidxm y hy, hidxm z hz]


/-! ## §E Seq2 两件（wrap 支；getLastD 族路线） -/

/-- `nextEl` 比对 rotate 不变（`la7_nextEl_rotOne` 迭代；rot 簇供给）。
**显式实例绑定**：允许实例化到 `instBEqProd`（finalList 定义侧实例），
绕开 `instBEqOfDecidableEq` 双实例差（W2-c-1b 雷区）。 -/
theorem nextElRotate {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] {r : List α}
    (hnd : r.Nodup) (n : ℕ) (x : α) :
    nextEl (r.rotate n) x = nextEl r x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← List.rotate_rotate]
    change Kepler.Assembly.nextEl (Kepler.Text.TameLp.la7RotOne (r.rotate n)) x
      = Kepler.Assembly.nextEl r x
    rw [Kepler.Text.TameLp.la7_nextEl_rotOne (List.nodup_rotate.mpr hnd)]
    exact ih

/-- **HOL `Seq2.prev_next_id`**：`uniq s ⇒ prev_el s (next_el s x) = x`。 -/
theorem prevNextId {s : List α} (hnd : s.Nodup) (x : α) :
    prevEl s (nextEl s x) = x := by
  by_cases hxs : x ∈ s
  · have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hxs
    by_cases hwrap : s.idxOf x = s.length - 1
    · -- wrap：nextEl = headD；headD 后接 getLastD（idxOf-head = 0 支）回卷到 x
      rw [nextEl, if_pos hwrap]
      cases s with
      | nil => exact absurd hxs (by simp)
      | cons a t =>
        have hne : (a :: t) ≠ [] := by simp
        have hmem_a : a ∈ a :: t := List.mem_cons_self (a := a) (l := t)
        have hidx0 : (a :: t).idxOf a = 0 :=
          Kepler.Text.TameLp.idxOf_getElem (i := 0) (s := a :: t) hnd
            (Nat.succ_pos t.length)
        rw [List.headD_cons, prevEl, if_neg (fun hc => hc hmem_a),
          if_pos hidx0]
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
          Option.getD_some, List.getLast_eq_getElem hne]
        have hlast : (a :: t)[(a :: t).length - 1] = x := by
          have h1 : (a :: t)[(a :: t).idxOf x] = x :=
            Kepler.Text.TameLp.getElem_idxOf hxs
          simpa [hwrap] using h1
        exact hlast
    · -- nowrap：nextEl = s[idxOf x + 1]，其 idxOf = idxOf x + 1 ≥ 1 → getD (idxOf x)
      rw [nextEl, if_neg hwrap]
      have hlt : s.idxOf x + 1 < s.length := by omega
      rw [Kepler.Text.TameLp.getD_eq_getElem_of_lt hlt x]
      have hmem1 : s[s.idxOf x + 1] ∈ s := List.getElem_mem hlt
      have hidx1 : s.idxOf s[s.idxOf x + 1] = s.idxOf x + 1 :=
        Kepler.Text.TameLp.idxOf_getElem hnd hlt
      rw [prevEl, if_neg (fun hc => hc hmem1), if_neg (by rw [hidx1]; omega),
        hidx1]
      have hsub : s.idxOf x + 1 - 1 = s.idxOf x := by omega
      rw [hsub, Kepler.Text.TameLp.getD_eq_getElem_of_lt hix]
      exact Kepler.Text.TameLp.getElem_idxOf hxs
  · -- x ∉ s：nextEl = x（idxOf = len），prevEl = x（首支）
    have hidxlen : s.idxOf x = s.length := List.idxOf_eq_length_iff.mpr hxs
    have hnext : nextEl s x = x := by
      rw [nextEl]
      by_cases h0 : s = []
      · subst h0
        simp
      · have hlen : 0 < s.length := List.length_pos_iff.mpr h0
        rw [if_neg (by rw [hidxlen]; omega)]
        rw [hidxlen, List.getD_eq_getElem?_getD]
        have hnone : s[s.length + 1]? = none :=
          List.getElem?_eq_none_iff.mpr (by omega)
        rw [hnone]
        simp
    rw [hnext, prevEl, if_pos hxs]

/-- **HOL `Seq2.next_prev_id`**：`uniq s ⇒ next_el s (prev_el s x) = x`。 -/
theorem nextPrevId {s : List α} (hnd : s.Nodup) (x : α) :
    nextEl s (prevEl s x) = x := by
  by_cases hxs : x ∈ s
  · have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hxs
    by_cases hhead : s.idxOf x = 0
    · -- x 是头：prev = getLastD = s[len-1]；nextEl (s[len-1]) wrap → headD = x
      rw [prevEl, if_neg (fun hc => hc hxs), if_pos hhead]
      cases s with
      | nil => exact absurd hxs (by simp)
      | cons a t =>
        have hne : (a :: t) ≠ [] := by simp
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
          Option.getD_some]
        -- goal: nextEl (a::t) ((a::t).getLast hne) = x
        rw [nextEl]
        have hlastidx : (a :: t).idxOf ((a :: t).getLast hne)
            = (a :: t).length - 1 := by
          rw [List.getLast_eq_getElem hne]
          exact Kepler.Text.TameLp.idxOf_getElem hnd
            (Nat.sub_lt (by rw [List.length_cons]; omega) (by omega))
        rw [if_pos hlastidx, List.headD_cons]
        -- goal: a = x；由 idxOf x = 0 得 x 是头
        have h1 : (a :: t)[(a :: t).idxOf x] = x :=
          Kepler.Text.TameLp.getElem_idxOf hxs
        simpa [hhead] using h1
    · -- 一般：prev = s[idxOf x - 1]，其 idxOf = idxOf x - 1 < len - 1 → nowrap
      have hpos : 0 < s.idxOf x := by omega
      have hsub : s.idxOf x - 1 < s.length := by omega
      have hmem1 : s[s.idxOf x - 1] ∈ s := List.getElem_mem hsub
      have hidx1 : s.idxOf s[s.idxOf x - 1] = s.idxOf x - 1 :=
        Kepler.Text.TameLp.idxOf_getElem hnd hsub
      rw [prevEl, if_neg (fun hc => hc hxs), if_neg hhead]
      rw [Kepler.Text.TameLp.getD_eq_getElem_of_lt hsub x]
      rw [nextEl, if_neg (by rw [hidx1]; omega), hidx1]
      have hsub2 : s.idxOf x - 1 + 1 = s.idxOf x := by omega
      rw [hsub2, Kepler.Text.TameLp.getD_eq_getElem_of_lt hix]
      exact Kepler.Text.TameLp.getElem_idxOf hxs
  · -- x ∉ s：prev = x（首支），nextEl s x = x
    have hidxlen : s.idxOf x = s.length := List.idxOf_eq_length_iff.mpr hxs
    rw [prevEl, if_pos hxs]
    rw [nextEl]
    by_cases h0 : s = []
    · subst h0
      simp
    · have hlen : 0 < s.length := List.length_pos_iff.mpr h0
      rw [if_neg (by rw [hidxlen]; omega)]
      rw [hidxlen, List.getD_eq_getElem?_getD]
      have hnone : s[s.length + 1]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      rw [hnone]
      simp

/-! ## §F find_face 簇（uniq/mem 传递；finalListPower 与 rot 两件） -/

/-- **HOL `List_hypermap.mem_find_face_imp_faces_eq`**（list_hypermap-compiled.hl:424）：
`uniq (list_of_darts L) ∧ MEM d1 (find_face L d2) ⇒ find_face L d1 = find_face L d2`。 -/
theorem memFindFaceImpFacesEq {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {d1 d2 : Dart} (hd : d1 ∈ findFaceDarts L d2) :
    findFaceDarts L d1 = findFaceDarts L d2 := by
  by_cases hval : L.find? (fun l => decide (d2 ∈ listPairs l)) = none
  · rw [Kepler.Text.TameLp.findFaceDarts_none hval] at hd
    exact absurd hd (by simp)
  · obtain ⟨l', hs⟩ := Option.ne_none_iff_exists.mp hval
    obtain ⟨hfeq, -, hl'⟩ := Kepler.Text.TameLp.findFaceDarts_some hs.symm
    rw [hfeq] at hd ⊢
    exact Kepler.Text.TameLp.findFaceDarts_eq_of_mem hn hl' hd

/-- **HOL `final_list_power`**（tame_list.hl:5058）：`final_list L r ∧ MEM d r ∧
uniq r ∧ MEM d (list_of_darts L) ⇒ (next_el r)^i d = (next_el (find_face L d))^i d`
（本文件私有；循环不变式含 `findFace` 闭包与 darts 成员）。 -/
private theorem finalListPower {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {r : List Dart} {d : Dart}
    (hfin : finalList L r) (hd : d ∈ r) (hdart : d ∈ listOfDarts L) :
    ∀ i, (nextEl r)^[i] d = (nextEl (findFaceDarts L d))^[i] d := by
  suffices h : ∀ i, ((nextEl r)^[i] d = (nextEl (findFaceDarts L d))^[i] d
      ∧ (nextEl r)^[i] d ∈ r
      ∧ (nextEl r)^[i] d ∈ listOfDarts L
      ∧ findFaceDarts L ((nextEl r)^[i] d) = findFaceDarts L d) by
    intro i
    exact (h i).1
  intro i
  induction i with
  | zero =>
    exact ⟨rfl, hd, hdart, rfl⟩
  | succ i ih =>
    obtain ⟨hieq, hir, hid, hif⟩ := ih
    have hnext : nextEl r ((nextEl r)^[i] d) = fList L ((nextEl r)^[i] d) :=
      (hfin _ hir).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hnext]
      rw [Kepler.Assembly.fList, hif, hieq]
    · rw [Function.iterate_succ_apply']
      exact Kepler.Text.TameLp.nextEl_mem_of_mem hir
    · rw [Function.iterate_succ_apply', hnext]
      exact Kepler.Text.TameLp.fList_mem_darts hn hid
    · rw [Function.iterate_succ_apply', hnext,
        Kepler.Text.TameLp.findFace_fList hn hid, hif]

/-- **HOL `Tame_list.rot_final_list`**（tame_list.hl:12831）：`final_list L r ∧
uniq r ∧ (?n. r' = rot n r) ⇒ final_list L r'`。 -/
theorem rotFinalList {L : fgraph ℕ} {r r' : List Dart}
    (hfin : finalList L r) (hnd : r.Nodup) (hrot : ∃ n, r.rotate n = r') :
    finalList L r' := by
  obtain ⟨n, rfl⟩ := hrot
  intro d hd
  rw [List.mem_rotate] at hd
  exact (hfin d hd).trans (nextElRotate hnd n d).symm


/-! ## §G finalListRot 簇（tame_list.hl:12829；旋转存在性） -/

/-- `(a % n + 1) % n = (a + 1) % n`（轨道位置递推算术）。 -/
private theorem modSuccMod (a n : ℕ) : (a % n + 1) % n = (a + 1) % n := by
  rcases n with _ | _ | n
  · simp [Nat.mod_zero]
  · simp
  · rw [Nat.add_mod a 1 (n + 2), Nat.mod_eq_of_lt (by omega : 1 < n + 2)]

/-- 非空表 `headD` = 第 0 位（private）。 -/
private theorem headDGetElemZero {s : List α} (d : α) (h : 0 < s.length) :
    s.headD d = s[0]'h := by
  cases s with
  | nil => exact absurd h (by simp)
  | cons a t => exact (List.getElem_cons_zero a t _).symm

/-- `nextEl` 迭代的环内位置形：第 k 步 = 第 `(idxOf x + k) % len` 位。 -/
private theorem nextElIterateGetElem {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    {s : List α} (hnd : s.Nodup) {x : α} (hx : x ∈ s) :
    ∀ k, (nextEl s)^[k] x
      = s[(s.idxOf x + k) % s.length]'(Nat.mod_lt _ (List.length_pos_of_mem hx)) := by
  have hlen : 0 < s.length := List.length_pos_of_mem hx
  have hix : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  intro k
  induction k with
  | zero =>
    simpa [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt hix]
      using (Kepler.Text.TameLp.getElem_idxOf hx).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    set j := (s.idxOf x + k) % s.length with hjdef
    have hj : j < s.length := Nat.mod_lt _ hlen
    have hidxj : s.idxOf (s[j]'hj) = j := Kepler.Text.TameLp.idxOf_getElem hnd hj
    have hs : s.idxOf x + (k + 1) = s.idxOf x + k + 1 := by omega
    by_cases hlast : j = s.length - 1
    · rw [nextEl, if_pos (by rw [hidxj]; exact hlast),
        headDGetElemZero (s[j]'hj) hlen]
      congr 1
      rw [hs, ← modSuccMod (s.idxOf x + k) s.length, ← hjdef, hlast]
      have h1 : s.length - 1 + 1 = s.length := by omega
      rw [h1, Nat.mod_self]
    · have hj1 : j + 1 < s.length := by omega
      rw [nextEl, if_neg (by rw [hidxj]; exact hlast), hidxj,
        Kepler.Text.TameLp.getD_eq_getElem_of_lt hj1]
      congr 1
      rw [hs, ← modSuccMod (s.idxOf x + k) s.length, hjdef, Nat.mod_eq_of_lt hj1]

/-- 轨道枚举：Nodup 表从 `d` 起的旋转 = 轨道 list（`idxOf` 起）。 -/
private theorem rotateEqOrbit {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    {s : List α} (hnd : s.Nodup) {d : α} (hd : d ∈ s) :
    s.rotate (s.idxOf d) = (List.range s.length).map (fun t => (nextEl s)^[t] d) := by
  apply List.ext_getElem
  · rw [List.length_rotate, List.length_map, List.length_range]
  · intro i hi hi'
    rw [List.getElem_rotate, List.getElem_map, List.getElem_range,
      nextElIterateGetElem hnd hd i, Nat.add_comm i (s.idxOf d)]

/-- 周期整除：`(nextEl s)^[k] d = d ⇒ s.length ∣ k`。 -/
private theorem periodDvd {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    {s : List α} (hnd : s.Nodup) {d : α} (hd : d ∈ s) {k : ℕ}
    (h : (nextEl s)^[k] d = d) : s.length ∣ k := by
  have hlen : 0 < s.length := List.length_pos_of_mem hd
  have hix : s.idxOf d < s.length := List.idxOf_lt_length_iff.mpr hd
  have h1 : s[(s.idxOf d + k) % s.length]'(Nat.mod_lt _ hlen) = d := by
    rw [← nextElIterateGetElem hnd hd k, h]
  have h2 : s[(s.idxOf d + k) % s.length]'(Nat.mod_lt _ hlen)
      = s[s.idxOf d]'hix := by
    rw [h1, Kepler.Text.TameLp.getElem_idxOf hd]
  have h3 : (s.idxOf d + k) % s.length = s.idxOf d :=
    hnd.getElem_inj_iff.mp h2
  have h4 : s.idxOf d + k ≡ s.idxOf d [MOD s.length] := by
    rw [Nat.ModEq, h3, Nat.mod_eq_of_lt hix]
  have h5 : k ≡ 0 [MOD s.length] :=
    Nat.ModEq.add_left_cancel' (s.idxOf d) (by simpa [Nat.add_zero] using h4)
  exact Nat.modEq_zero_iff_dvd.mp h5

/-- **HOL `Tame_list.final_list_rot`**（tame_list.hl:12829）：`good_list L ∧
final_list L r ∧ MEM d r ∧ uniq r ∧ MEM d (list_of_darts L) ⇒
(?n. rot n r = find_face L d)`。 -/
theorem finalListRot {L : fgraph ℕ} {r : List Dart} {d : Dart}
    (hL : GoodList L) (hfin : finalList L r) (hd : d ∈ r) (hnd : r.Nodup)
    (hdart : d ∈ listOfDarts L) :
    ∃ n, r.rotate n = findFaceDarts L d := by
  have hn : (listOfDarts L).Nodup := hL.1
  set f := findFaceDarts L d with hfdef
  have hfdart : d ∈ f := (Kepler.Text.TameLp.dart_in_face L d).mpr hdart
  have hfnd : f.Nodup := Kepler.Text.TameLp.findFaceDarts_nodup hn d
  have horb := finalListPower hn hfin hd hdart
  have hcycle_r : (nextEl r)^[r.length] d = d := by
    rw [nextElIterateGetElem hnd hd r.length]
    simpa [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr hd)]
      using Kepler.Text.TameLp.getElem_idxOf hd
  have hcycle_f : (nextEl f)^[f.length] d = d := by
    rw [nextElIterateGetElem hfnd hfdart f.length]
    simpa [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (List.idxOf_lt_length_iff.mpr hfdart)]
      using Kepler.Text.TameLp.getElem_idxOf hfdart
  have hdr : r.length ∣ f.length :=
    periodDvd hnd hd ((horb f.length).trans hcycle_f)
  have hdf : f.length ∣ r.length :=
    periodDvd hfnd hfdart ((horb r.length).symm.trans hcycle_r)
  have hlen : r.length = f.length := Nat.dvd_antisymm hdr hdf
  have hCr : r.rotate (r.idxOf d)
      = (List.range r.length).map (fun t => (nextEl r)^[t] d) :=
    rotateEqOrbit hnd hd
  have hCf : f.rotate (f.idxOf d)
      = (List.range f.length).map (fun t => (nextEl f)^[t] d) :=
    rotateEqOrbit hfnd hfdart
  have hCeq : (List.range r.length).map (fun t => (nextEl r)^[t] d)
      = (List.range f.length).map (fun t => (nextEl f)^[t] d) := by
    rw [hlen]
    exact List.map_congr_left (fun t _ => horb t)
  refine ⟨r.idxOf d + (f.length - f.idxOf d), ?_⟩
  calc r.rotate (r.idxOf d + (f.length - f.idxOf d))
      = (r.rotate (r.idxOf d)).rotate (f.length - f.idxOf d) := by
        rw [← List.rotate_rotate]
    _ = ((List.range r.length).map (fun t => (nextEl r)^[t] d)).rotate
          (f.length - f.idxOf d) := by
        rw [hCr]
    _ = ((List.range f.length).map (fun t => (nextEl f)^[t] d)).rotate
          (f.length - f.idxOf d) := by
        rw [hCeq]
    _ = (f.rotate (f.idxOf d)).rotate (f.length - f.idxOf d) := by
        rw [hCf]
    _ = f.rotate (f.idxOf d + (f.length - f.idxOf d)) := by
        rw [List.rotate_rotate]
    _ = f.rotate f.length := by
        rw [show f.idxOf d + (f.length - f.idxOf d) = f.length from by
          have := List.idxOf_lt_length_iff.mpr hfdart
          omega]
    _ = f := List.rotate_length f



/-! ## §H parts 簇（parts_impure 链侧化 + finalListParts） -/

/-- getLast! 成员（非空；private）。 -/
private theorem getLastBang_mem {l : List Dart} (h : l ≠ []) : l.getLast! ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t =>
    rw [List.getLast!_cons_eq_getLastD]
    exact List.getLastD_mem_cons

/-- cons 与 tail 的 nextEl 在「x 在 tail 且 x 非 tail 末元」处一致（private；
`partsImpure` 归纳 bridge；`a ∉ l`（Nodup）排除 x = a）。 -/
private theorem nextEl_cons_tail {a : Dart} {l : List Dart} {x : Dart}
    (ha : a ∉ l) (hx : x ∈ l) (hne : x ≠ l.getLastD a) :
    nextEl (a :: l) x = nextEl l x := by
  have hlen : 0 < l.length := List.length_pos_of_mem hx
  have hix : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hxne_a : x ≠ a := fun hc => ha (hc ▸ hx)
  have hidxc : (a :: l).idxOf x = (l.idxOf x).succ :=
    List.idxOf_cons_ne l (Ne.symm hxne_a)
  have hlastb : l.getLastD a = l[l.length - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hx),
      Option.getD_some, List.getLast_eq_getElem]
  have hnowrap : l.idxOf x ≠ l.length - 1 := by
    intro hc
    apply hne
    rw [hlastb]
    simpa [hc] using (Kepler.Text.TameLp.getElem_idxOf hx).symm
  have hcond_c : ¬((l.idxOf x).succ = (a :: l).length - 1) := by
    rw [List.length_cons, Nat.add_sub_cancel]
    intro hc
    apply hnowrap
    omega
  rw [nextEl, nextEl, hidxc]
  rw [if_neg hcond_c, if_neg hnowrap]
  have h1 : (l.idxOf x).succ + 1 < (a :: l).length := by
    rw [List.length_cons]
    omega
  rw [Kepler.Text.TameLp.getD_eq_getElem_of_lt h1,
    Kepler.Text.TameLp.getD_eq_getElem_of_lt (by omega : l.idxOf x + 1 < l.length)]
  simp only [List.getElem_cons_succ]

/-- **HOL `parts_impure`**（tame_list.hl:11369）链侧化：`(∀ x ∈ f, x = LAST f ∨
¬(next_el f x = f_list L (e_list x))) ∧ uniq f ⇒ parts L f = MAP (·[x]) f`。
路线：`parts_cat` 归纳（比 HOL 的 pia0 扫描式短；不做 pia0 内部展开）。 -/
theorem partsImpure {L : fgraph ℕ} {f : List Dart}
    (h : ∀ x ∈ f, x = f.getLastD (0, 0) ∨ ¬(nextEl f x = fList L (eList x)))
    (hnd : f.Nodup) : parts L f = f.map (fun x => [x]) := by
  induction f with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      have hndc := List.nodup_cons.mp hnd
      have hmem_last : (hd :: b :: rest).getLastD (0, 0) ∈ b :: rest := by
        rw [List.getLastD_cons, List.getLastD_cons]
        exact List.getLastD_mem_cons
      have hbrk : ¬(nextEl (hd :: b :: rest) hd = fList L (eList hd)) := by
        rcases h hd (List.mem_cons_self (a := hd) (l := b :: rest)) with heq | hne
        · exfalso
          have : hd ∈ b :: rest := heq ▸ hmem_last
          exact hndc.1 this
        · exact hne
      have hcat := Kepler.Text.Reduction4Idx.parts_cat L (u := [hd]) (v := b :: rest)
        (x := hd) (by simp) hbrk rfl (by simp) (by simp) (by simpa using hnd)
      have hcat' : parts L (hd :: b :: rest) = parts L [hd] ++ parts L (b :: rest) := hcat
      rw [hcat']
      have hparts1 : parts L [hd] = [[hd]] := rfl
      rw [hparts1]
      rw [ih (fun x hx => ?_) hndc.2]
      · rfl
      · by_cases heq : x = (hd :: b :: rest).getLastD (0, 0)
        · left
          rw [heq]
          simp only [List.getLastD_cons]
        · refine Or.inr ?_
          have hne := (h x (List.mem_cons_of_mem hd hx)).resolve_left heq
          have hlastEq : (hd :: b :: rest).getLastD (0, 0)
              = (b :: rest).getLastD (0, 0) := by
            simp only [List.getLastD_cons]
          have hxne : x ≠ (b :: rest).getLastD (0, 0) := by
            intro hc
            exact heq (by rw [hc, hlastEq])
          have hnext := nextEl_cons_tail hndc.1 hx hxne
          intro hcon
          exact hne (hnext.trans hcon)

/-- **HOL `final_list_parts`**（tame_list.hl:11510）：`good_list L ∧
(all x ∈ f, MEM x (list_of_darts L)) ∧ is_edge_nondegenerate ∧
final_list L f ∧ uniq f ⇒ parts L f = MAP (·[x]) f`。 -/
theorem finalListParts {L : fgraph ℕ} {f : List Dart} (hL : GoodList L)
    (hall : ∀ x ∈ f, x ∈ listOfDarts L)
    (hne : (Kepler.Text.TameLp.hypermapOfList L hL).EdgeNondegenerate)
    (hfin : finalList L f) (hnd : f.Nodup) :
    parts L f = f.map (fun x => [x]) := by
  refine partsImpure (fun x hx => ?_) hnd
  by_cases hxlast : x = f.getLastD (0, 0)
  · exact Or.inl hxlast
  · refine Or.inr ?_
    intro hcon
    have hfx : fList L x = nextEl f x := hfin x hx
    exact Kepler.Text.MoreLemma2Island3.edgeNondegFXorNi L hL hne (hall x hx)
      (hfx.trans hcon)

end Kepler.Text.Reduction5

/-! 探针（编译即执行；目标 ⊆ 标准三零 sorryAx） -/
#print axioms Kepler.Text.Reduction5.indexfCompl
#print axioms Kepler.Text.Reduction5.betwnMem
#print axioms Kepler.Text.Reduction5.sizeBetwn
#print axioms Kepler.Text.Reduction5.indexlBetwn
#print axioms Kepler.Text.Reduction5.indexfBetwnEq
#print axioms Kepler.Text.Reduction5.memPrevEl
#print axioms Kepler.Text.Reduction5.sizeFlattenLe
#print axioms Kepler.Text.Reduction5.nextLastBetwn
#print axioms Kepler.Text.Reduction5.mapBetwn
#print axioms Kepler.Text.Reduction5.prevNextId
#print axioms Kepler.Text.Reduction5.nextPrevId
#print axioms Kepler.Text.Reduction5.nextElRotate
#print axioms Kepler.Text.Reduction5.memFindFaceImpFacesEq
#print axioms Kepler.Text.Reduction5.rotFinalList
#print axioms Kepler.Text.Reduction5.finalListRot
#print axioms Kepler.Text.Reduction5.partsImpure
#print axioms Kepler.Text.Reduction5.finalListParts
