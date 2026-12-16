# c4kit-orch-w1 — LKGRQUI C4 kit（编排者自做，2026-10-29 凌晨，基线 HEAD 90300e91）

## 内容
`kit-c4-lkgrqui.diff`（对 HEAD，仅 `lean/Kepler/Text/LocalAuto27.lean`，+73/−5）：
1. `import Kepler.Text.LocalAuto35`（插在 LocalAuto24 之后、Mathlib 之前）。
2. 两 helper（engine-w1 E4 草案 `mm_BBs_taustar_draft` / `diag_symm_draft` 改名 `_p27`）：
   `mm_BBs_taustar_p27`、`scsDiag_symm_p27`，置于 `LKGRQUI_p27` docstring 之前。
3. `LKGRQUI_p27`（LA27:893）体 `sorry` + 3 行 DISCHARGES 注 → `intro s s' s'' p q d' d'' mkj hscs hdiag hsl`
   + engine-w1 `drafts/E4_LKGRQUI.lean` :58-112 real-form 体逐字（仅 helper 改名）；docstring 加一句装配说明。
   陈述零触碰。删除行 = 旧 docstring 1 + sorry 1 + 注 3。

## 验证（全部 /tmp，主仓零改动）
- `git apply --check` vs HEAD：PASS；numstat 73/5。
- 无环：BFS LA35 import 闭包 57 模块不含 LocalAuto27（LA27 importers = LA16 / LA26 / LocalConcl，皆不在 LA35 闭包内）。
- 直译 `probes/probe_LA27_c4.lean`（= patched LA27 + `end Kepler.Text` + 三条 `#print axioms`）：
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean` → **exit 0，0 error，real 9.4s**；
  `declaration uses sorry` 警告 **8 → 7（恰 −1）**（LA27 余 sorry 体 :303/:321/:483/:515/:532/:869/:880）。
- `#print axioms LKGRQUI_p27` = `[propext, sorryAx, Classical.choice, Quot.sound]`——sorryAx 经**旧已构建 LA35 olean**
  的 E1/E2/E3 根；LA35 五 kit 落地后面随根收敛（预期余根 = F_PRIME / EJRCFJD / TECOXBMv2 / CARD_FF ×2 / EQ4 / LE4 / Eq4 中尚未闭者）。
  `mm_BBs_taustar_p27`、`scsDiag_symm_p27` 标准三。

## 窗内落点与闸
- **序**：LA35 栈（C1 → c3a-full → ③b → C2 → bridge → le4eq4）之后、**LA33 slice 六件之前**（slice 六件由 LKGRQUI 驱动，
  C4 前闭会把 sorried 引擎拉进锥净 0）。LA27 的 importers（LA16/LA26/LocalConcl）随之重编译。
- 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto27.lean LKGRQUI_p27`（普通闸；rule 5 白名单放行 sorryAx）。
- commit 种子：`LKGRQUI C4: LA27:893 LKGRQUI_p27 真体装配 (engine-w1 E4 real-form, 消费 LA35 E1/E2/E3 + SLICE_IS_UNADORNED + SGTRNAF; +import LA35 无环 BFS 双证; 两 helper 标准三) — axiom 面随 LA35 根收敛, 当前 sorryAx 经 <列出实测根>; 闸 PASS @LKGRQUI_p27; (c1) 后解锁 LA18 ×5 / LA32 ×3 / LA33 slice ×6 兑现通路`。
- M0 账：C4 自身 −0（LA27 的 151 行不是 LKGRQUI_p27）；价值 = 引擎入树，LA18/LA32/LA33 共 14 行兑现的前置。
