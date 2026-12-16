# DELIVERY — hex51-w2（OCBICBY 6T1/5T1 终杀装配：hex 数值塔基解锁）

车道：`hex51-w2`（hex51-w1 之接续，用户线 2026-11-14）。基线 HEAD：**`5c71d830`**
（tau_x 解锁波 C1+C4 落库后）。工单：OCBICBY 的 6T1 支 + 5T1 支终杀装配；
第一行动 = 探针实测塔基现态，按 quad4t3-w1/hex51-w1 先例诚实止损。

## 0. 判词

**PARTIAL-BIGWIN（塔基全解锁，超出工单预期的止损点）**。

- 工单预判「塔基仍挂 NEEDS-DB（4 条 DB 引理，LP 冻结级）⇒ 止损」**未触发**：
  实勘证明 DB 共析是**假设级消费**（`h "<id>"` 模式，先例
  `edge2_flatD_x1_delta_lemma3_p19` 探针恰标准三，本车道开场探针复核一致），
  tau_x kit 真身化（`7beae732`）+ C1/C3/C4/C6 已证后，塔基的 SF 级卡点
  **已不存在**。
- **本波真证 3 件 + 新增 1 桥（LA19）**，hex 数值塔基（OWZLKVY4 → 234 归约）
  全绿；`terminal_hex_126/135_reduction_p19`（原本体已证、挂 sorryAx 于 234）
  **随 234 翻绿**。LA19 sorry-decl 15 → 12。
- **剩余 BLOCKED（精确）**：
  1. hex 塔顶 `terminal_hex_taum`（HOL pent_hex.hl:3180，树内无声明）=
     135-归约 ∘ r755 束 `get_ineq5(i,j,k)`；该束需 r755 槽旋转传输件
     `r755_ikj_p19`/`r755_jik_p19`（LA19:2413/:2420，**仍 sorry**），其消费
     `taum_sym_cases2_p19`（LA19:2169，**仍 sorry**，需 sphere.hl 二面角对称
     kit——LA19 注记「unported on this side」）。**对称 kit 是独立硬骨头**，
     非本车道预算内可解。
  2. 6T1 装配另需 `ht4nn`（第四耳 `0 ≤ taum`，箱 [2,2.52]³×[3.01,3.915]×{2}²，
     HOL 由 REAL_ARITH alien 非负约定免费得、Lean 无对应物）+ 5-case side
     清理（`DIH_IMP_EULER_A_POS_p22`/`EAR_SOL_NN_p22`，hex51-w1 §4.1.4 清单）。
  3. 5T1 装配另需 pent 塔四子件（`terminal_pent_tau126_2/2h0/delta20/012`，
     LA19:1859-1935 全 sorry）+ `LEMMA_7175074394_p22`/`angle_sum_5T1_p22`
     （DB 2485876245a✓已证 + 7175074394/6789182745/4887115291 假设级可消费，
     解析胶 `lindih_lt`/`bp_bdt` 无干净孪生）+ `terminal_pent_taum2_p22`。

## 1. 本波改动（`lean/Kepler/Text/LocalAuto19.lean`，单文件）

| 声明 | 位置 | 内容 |
|---|---|---|
| `taum_taum_x_p19` | OWZLKVY4 前（新增） | HOL `taum_taum_x`：taum = yOfX taumX（LA38 孪生，LA19 不 import LA38） |
| `OWZLKVY4_p19` | 原 :682 sorry→真证 | HOL pent_hex.hl:216-288；δ≥80 支消费 DB 2314572187 + 本地 taud_x_taud 桥；残差支消费 DB 7796879304 + 真身 tau_x kit + 本地 EAR_DELTA_X4 孪生（DB 8346775862/8631418063） |
| `taud_minimizer_terminal_hex_cases_p19` | 原 :1946 sorry→真证 | pent_hex.hl:2288；slotted-cell minimizer + 4-way split；z1=2h0/导数支被 OWZLKVY4 + DB 6877738680/9692636487 杀 |
| `terminal_hex_234_reduction_p19` | 原 :2331 sorry→真证 | pent_hex.hl:2981-3079；h0c..h4c（r755 束）作假设；minimizer 路径 + z1=2（taud_mu_clauses×d 值域选支）+ δz1=0（flat_term/edge2FlatD/delta_mono/delta_2_nn） |

净账：**+317/−7**（净 +310 行；预算 ≤450 内）。删除面 = 恰 3 条 sorry + 其 4 行
docstring（OWZLKVY4/minimizer/234），与被真证声明一一对应，无多删。
LA19 sorry-decl **15 → 12**。

## 2. 验证（原始输出见 logs/）

- 直编 `lake env lean /tmp/hex51-w2/LocalAuto19.lean`：**RC=0，error 0**
  （logs/compile16.out；12 个 sorry-decl 全为存量——pent 塔四子件 +
  terminal_pent_taum + taum_sym_cases2 + r755 传输件×2 + REAL_WLOG_S3 等，
  插区零 sorry）。
- 拼接探针（`probe_local.lean` = 成品 + 尾 `open Kepler.Text` + 6 行
  `#print axioms`，主文件尾零 `#print`；logs/probe_local.out 原文）：
  ```
  'Kepler.Text.taum_taum_x_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.OWZLKVY4_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.taud_minimizer_terminal_hex_cases_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_hex_234_reduction_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_hex_126_reduction_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_hex_135_reduction_p19' depends on axioms: [propext, choice, Quot.sound]
  ```
  六件均标准三、零 sorryAx；126/135 随 234 由 sorryAx 翻绿（开场 probe_tower.out
  记录其原 sorryAx）。
- `git apply --check -p1` **PASS**（对基线 `5c71d830`）；净 **+317/−7**
  （零陈述改动，删除面 = 恰 3 条 sorry + 4 行 docstring）。

## 3. 塔基现态探针表（开场实测，HEAD 5c71d830）

| 件 | 开场状态 | 本波后 |
|---|---|---|
| tau_x_tau_residual_x_general_p19 | 标准三（kit 真身+C1已证） | 同 |
| edge2_flatD_x1_delta_lemma3_p19（DB 假设级消费先例） | 标准三 | 同 |
| OWZLKVY4_p19 | sorryAx | **标准三** |
| taud_minimizer_terminal_hex_cases_p19 | sorryAx | **标准三** |
| terminal_hex_234_reduction_p19 | sorryAx | **标准三** |
| terminal_hex_126/135_reduction_p19 | sorryAx（挂 234） | **标准三** |
| taum_taum_x / taum_x_sym（LA38） | 标准三 | 同 |
| terminal_pent_taum_p19 + 四子件 | sorryAx | 仍 sorry（pent 塔，未动） |
| r755_ikj/jik + taum_sym_cases2 | sorryAx | 仍 sorry（对称 kit BLOCK） |
| LEMMA_7175074394/angle_sum/terminal_pent_taum2/DIH_IMP_EULER_A_POS/EAR_SOL_NN（LA22） | sorryAx | 仍 sorry（side-case，未动） |
| 桥件 empty6T1/empty5T1（LA22 private） | hex51-w1 已证（标准三） | 同 |

## 4. 逐件路线与 DB 面

- **OWZLKVY4_p19**（§0 判词核心）：HOL 两分支。δ≥80：`h "2314572187"` 给
  `taum > yOfX taudX ∨ δ<80`，杀第二析取得 `taum > yOfX taudX`，经本地
  `htx`（`yOfX taudX = taud`，sqrtxx 展开）得 `taud ≤ taum`。
  δ<80：本地 EAR_DELTA_X4 孪生（DB 8346775862 杀 `δ>200` 析取 + DB 8631418063
  ×2 带 (2 3)(5 6) 双对换 perm）给三 deltaX4 号 → `tau_x_tau_residual_x_general_p19`
  （在 y² 槽实例化）展开 taum → DB 7796879304 杀前两析取得
  `residual > muY` → linarith 收。numeral 注：DB 2314572187/7796879304 的 y1 下界
  是 `(2.0:ℝ)`（OfScientific），与 b1 的 `(2:ℝ)` 需 `h20 : 2 = 2.0` 桥。
- **minimizer_terminal_hex_cases**：`taud_minimizer_p19` 取 z1 →
  `taud_minimizer_cases_p19` 4-way split；z1=2 / δz1=0 直收目标析取；
  z1=2h0 被 `taud_2h0_p19`(≥0) + OWZLKVY4 + hmt(<0) 链杀；
  导数支按 δ≷15 分杀（DB 6877738680 / 9692636487 + taudD1numX/D2numX 的
  p19/t11 孪生 hD1/hD2）。**雷区**：`obtain`/`rcases` 会清除被解构假设
  （hz1.1.1/.2 先落 clean have 再喂 linarith）；`Set.Icc` 成员投影
  hz1.1.1/hz1.2 可直接用但 linarith 需 clean ≤ 形。
- **234 归约**：h0c..h4c 作假设；结论箱 7 槽 intro 为 c1..c7（
  **勿 obtain——会清除**，用 `have x := c_i.1` 保活）；b1/b2/0≤taum/δ<0 四支
  直收；主支 minimizer+OWZLKVY4 → `f1+taudP19 z1+f2 > 0.712`；z1=2 支
  `taud_mu_clauses` 按 δ≷16/100 三值域选 hh4/hh3/hh2 的 P-析取；
  δz1=0 支 `taud_ge_flat_term` + `edge2_flatD_x1_delta_lemma3`（δ=0，
  `ineqP19 []` 尾箱 6 槽喂满）+ `delta_2_nn` + `delta_mono` 杀 hh0 的两
  side（δ2≥0 / δ2.52≤0）。**雷区**：ℝ 数词 `2*2` 与 `4` **非 defeq**
  （Real.mul 不可归约），hed2 需 `rw [← e]`（e: 2*2=4）显式桥，勿靠 defeq；
  `flatTerm2_234x_p19` 体用 `x2` 直槽（非 x2²），yOfX 形与 edge2FlatD 直接对齐。

## 5. 雷区备忘（本车道实烧）

1. ℝ 数词 defeq：`2*2 ≠ 4`（OfNat vs HMul 在 ℝ 不可归约）。凡跨 DB/定义
   的数词槽 mismatch，一律显式 `have e : (a:ℝ)*b = c := by norm_num` + rw。
2. `obtain ⟨..⟩ := h` / `rcases` **清除** h；后续还要用 h 的投影先 `have` 复制。
3. `ineqP19 [] c` 可 defeq 归约（`have x : c := h'` 剥离），但 `show ... from`
   在 rw 内不稳定；ascription-have 更可靠。
4. `Set.nonempty_iff_ne_empty` 是 `Nonempty ↔ ≠∅`：证 `≠∅` 用 `.mp`（给 Nonempty），
   勿用 `.mpr`。
5. 假设级 DB 消费（`h "<id>" (by simp [mainNonlinearTerminalV11Ids_t11])`）
   探针恰标准三——NEEDS-DB 注释指 LP 证书未发（编排层债），非车道证题障碍。
6. `hmu : A ∧ B ∧ C` 的第三分量是 `hmu.2.2`（右结合），`hmu.3` 非法。

## 6. 产物清单

- `patch.diff`（LA19 +317/−7，`git apply --check -p1` PASS @ 5c71d830）
- `LocalAuto19.lean`（成品）、`probe_final.lean`（探针）、
  `b/LocalAuto19.lean.start`（起点副本）
- `logs/`（compile1-14 各轮、probe_tower.out 开场探针、probe_final.out 终探针）
- 工作区 `/tmp/hex51-w2/`
