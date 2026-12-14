/-
  Kepler/Nli/Assembly/Nli — Stage 1 Thin Facade (6-Module RAM-Bomb Split).

  Re-exports all 6 components of `TheNonlinearInequalities` under `namespace Kepler.Assembly`
  with 100% preserved theorem names and types:
  - `Kepler.Nli.Assembly.NliTskCell3` (Component 1a/1b/1c: Cell3 + Tsk + Grk)
  - `Kepler.Nli.Assembly.NliRest`     (Component 1d: 62 Rest inequalities)
  - `Kepler.Nli.Assembly.NliOx`       (Component 2/6: 230/230 OXLZLEZ via 4 Parametric Masters)
  - `Kepler.Nli.Assembly.NliT11`      (Component 3/6: 109 `main_nonlinear_terminal_v11`)
  - `Kepler.Nli.Assembly.NliLp`       (Component 4/6: 127 `LpIneqs`)
  - `Kepler.Nli.Assembly.NliKcblrqcSplit` + Components 1/5/6 assembly below.

  Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`, 0 `native_decide`.
-/
import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto22
import Kepler.TextCapstone
import Kepler.Text.TameLp
import Kepler.Assembly.IdLists
import Kepler.Nli.Tier1Diet.IntervalClose
import Kepler.Nli.Assembly.NliTskCell3
import Kepler.Nli.Assembly.NliRest
import Kepler.Nli.Assembly.NliOx
import Kepler.Nli.Assembly.NliT11
import Kepler.Nli.Assembly.NliLp
import Kepler.Nli.Assembly.NliKcblrqcSplit

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-- 中层骨架 1：HOL `pack_nonlinear_non_ox3q1h`（merge_ineq.hl:118-122）分量本体。 -/
theorem nliPackNonlinearNonOx3q1h : pack_nonlinear_non_ox3q1h :=
  ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩

/-! #### 分量 5/6 `PackIneqDefA`（5 条；YSSKQOY.hl:24-28） -/

/-- 中层骨架 5：HOL `pack_ineq_def_a` 接口分量的当前形态（§2a `:= True`
占位；`fcdjdot`/`textCapstone` 的前提件）。真化 = `packIneqDefAIds` 代入 +
查表接线（同分量 4 形）。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: ~~语义真化（`PLACEHOLDER(P6-E)` → 注册表折算）~~ 已兑现 2026-11-15
（nli-triage-w1）：三项组件全部在库真证，本体改为纯接线（见证体注释）。 -/
theorem nliPackIneqDefA : PackIneqDefA :=
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Nli.Tier1Diet.IntervalClose.packIneqAWAZLDCD_proved,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩

/-! #### 分量 6/6 `KcblrqcIneqDef`（28 条；tame_lemmas-compiled.hl:34-46） -/

/-- 中层骨架 6：HOL `kcblrqc_ineq_def` 接口分量的当前形态（§2a `:= True`
占位；`mqmsmab`/`textCapstone` 的前提件）。真化同分量 5。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: 语义真化（无既有 Lean 对应物，新造注册表折算）。 -/
theorem nliKcblrqcIneqDef : KcblrqcIneqDef :=
  ⟨fun V hfan y hc hd =>
    ⟨fun h3 => ⟨nliKcblrqcAzimTriLo V hfan y hc hd h3,
        nliKcblrqcAzimTriHi V hfan y hc hd h3⟩,
      fun h3 => nliKcblrqcAzimNontri V hfan y hc hd h3⟩,
  (by
    intro hmain V hfan hc d hd p q hpq hton
    unfold Kepler.Text.TameLp.cdTetatPairs at hpq
    simp only [List.mem_cons] at hpq
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_4 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_5 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_4 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_5_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_5_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_6_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_6_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_7_0 hmain V hfan hc d hd hton
    cases hpq),
  (by
    intro hmain V hfan hc d hd hlist
    simp only [List.mem_cons] at hlist
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_6_0_1 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_0_3 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_1_2 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_2_1 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_4_0_2 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_4_1_1 hmain V hfan hc d hd heq
    cases hlist),
  nliKcblrqcTausum501⟩

/-- 中层骨架 6'：kcblrqc_ineq_def 注册表侧（tame_lemmas-compiled.hl:34-46，
Flypaper ∩ {KCBLRQC} ∪ extra_ids、剔除 deprecated_quads，28 条，
IdLists.lean:630-658）。
资产状态（2026-11-30 勘误，`c549-kcblrqc-recon-w1`）：仅 `2570626711` 证书在库
（legacy）；`5490182221`（C549 族）与 `3253650737` 已随 2026-11-20 `47f67379`
锥外库存清理删除（git 可恢复）；`5735387903` 全历史零证书；其余 deferred-compute。
-- NEEDS: 28 条逐条接线 + 证书；KCBLRQC 消费链（`mqmsmab` 填实）所需最小
闭合集待定级。 -/
theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := fun id hid =>
  nliLpIneqs id (by
    have hsub : ∀ s ∈ kcblrqcIneqDefIds, s ∈ idsLpIneqs := by decide
    exact hsub id hid)

end Kepler.Assembly
