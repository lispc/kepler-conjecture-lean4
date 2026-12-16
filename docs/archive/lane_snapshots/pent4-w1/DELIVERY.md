# DELIVERY — pent4-w1（pent 塔四子件：LA19 真证）

车道：`pent4-w1`（hex51-w2 判词点名的 pent 独立簇）。基线 HEAD：**`ddf5c0a7`**
（开工核面；交付时 HEAD 已滚到 `fad195d9`（docs/基线 AJ），经
`git diff ddf5c0a7 fad195d9 -- LA19 LA1` 双确认该 commit **未碰 LA19/LA1**，
patch 仍以 `ddf5c0a7` 侧为基底、对现 HEAD apply --check PASS）。
工单：LA19 四子件 `terminal_pent_tau126_2/2h0/delta20/012`（陈述逐字未动）。

## 0. 判词

**FULL-WIN（7/7，超出工单）**。四目标件全证 + 陈述未动 + 每件探针恰标准三。
另闭合在案孪生/桥件 3 声明（135_012、135_2、taud_sqrt20——四件的 HOL 证明
结构本就消费它们，且它们同为 LA19 存量 sorry）。LA19 sorry-decl **9 → 2**
（剩 `sol0Bounds_p19` 2 条 sorry = 存量 arccos 数界债， untouched；
`terminal_pent_taum_p19` 1 条 = pent 帽石，非本工单）。

## 1. 本波改动（`lean/Kepler/Text/LocalAuto19.lean`，单文件）

净 **+449/−55**（+504/−55，预算 ≤450 内）。删除面 = 恰 7 条 sorry + 7 行
NEEDS-DB docstring + 39 行对称块搬迁的旧址面；插入面 = 7 证明 + 7 行 DISCHARGED
docstring + 39 行对称块新址面。**零陈述改动、零新 axiom/sorry/native_decide。**

| 声明 | 位置（新文件行号） | 状态 |
|---|---|---|
| `dihY_swap23_p19` + `taum_sym_cases2_p19` | 1983-2021（由 2168-2206 前移） | 纯搬迁（净 0），为孪生件让出声明序 |
| `terminal_pent_taum126_012_p19` | 2024 | sorry→真证 |
| `terminal_pent_tau135_012_p19` | 2094 | sorry→真证（孪生，HOL:1717） |
| `terminal_pent_tau126_2_p19` | 2135 | sorry→真证 |
| `terminal_pent_tau135_2_p19` | 2246 | sorry→真证（孪生，HOL:1903） |
| `terminal_pent_tau126_2h0_p19` | 2269 | sorry→真证 |
| `taud_sqrt20_p19` | 2356 | sorry→真证（delta20 所需桥，HOL:2047） |
| `terminal_pent_tau126_delta20_p19` | 2384 | sorry→真证 |

搬迁理由（记录在案）：pent 孪生件的 HOL 证明经 `Terminal.taum_sym2`（换
(23)(56) 位）调用 126 版，Lean 声明序要求先用先声明；两 hexsym-w1 已证引理
原在 2168-2206（pent 簇之后），故整体前移至 pent 簇前。依赖方向安全
（只依赖更浅的定义；r755 区消费点仍在两者之后）。r755 区编译不受影响（RC=0 全文件）。

## 2. 逐件路线（HOL 出处 + DB 面）

公共骨架（四件同构）：ineqP19 箱 8 槽 intro → `show` 目标（见雷区 1）→
135 侧 `taud_minimizer_terminal_pent_cases_p19`（d:=0）出 z1 四分支
（z1=2 / z1=2h0 / δ=0 / 0.12≤taud z1），外层先 by_cases 0.12≤taud z1 走
135_012。全部 DB 走假设级消费 `h "<id>" (by simp [mainNonlinearTerminalV11Ids_t11])`。

- **taum126_012**（HOL:1626）：z1=2 → DB 7903347843（换 (23)(56) 位实例化）+
  `mud_126_135_p19` 旋转 + `taud_mud_135_x_p19` + `flat_term_2_p19`；z1=2h0 →
  `taud_2h0_p19` + "3665919985"（taum>0.541）；δ=0 → `lemma_5546286427_p19`
  （直接消费已证孪生）+ `taud_ge_flat_term_p19`；0.12≤taud z1 → linarith。
- **tau135_012 / tau135_2**（HOL:1717/1903）：126 版的换位实例 + 第二变量序
  `taum_sym_cases2_p19`（2 选_conjunct）。各 8 行。
- **tau126_2**（HOL:1784）：0.12≤taud z1 → 135_012；z1=2 → DB 7997589055（双
  mud 复合件，两次旋转+两个 taud_mud 求值）；z1=2h0 分 δ≥20（DB 2320951108 +
  `taud_053_p19`）/δ≤20（DB 5429238960 析取 2 + `delta_126_x_2h0_le_d_p19` +
  `taud_2h0_p19`）；δ=0 → DB 2565248885 + `flat_term2_126_x_eval_p19` +
  `taud_ge_flat_term_p19`。
- **tau126_2h0**（HOL:1932）：0.12≤taud z1 → 135_012；z1=2 → 135_2（实例到 z1）；
  z1=2h0 分 δ≥20（双 `taud_053_p19` + "3665919985"）/δ≤20（DB 5708641738 +
  `delta_126_x_2h0_le_d_p19`(d:=δz1) + `taud_2h0_p19`）；δ=0 → DB 1948775510 +
  flat_term2_126_x_eval + `taud_ge_flat_term` + `taud_053_p19`(y126 耳)；D2 析取
  （delta135x<20）用 `delta_135_x_2h0_le_d_p19`(d:=20, z1:=y126) 杀。
- **taud_sqrt20**（HOL:2047）：`flat_term2_135_x_eval_p19`（d:=20, z:=y126）+
  `mul_le_mul`（4.47≤√20 × muY 非负）。
- **tau126_delta20**（HOL:2078）：0.12≤taud z1 → 135_012；z1=2 → 135_2；
  z1=2h0 分 δ≤20（DB 1586903463 + `taud_sqrt20_p19` + `taud_2h0_p19`）/
  δ>20（DB 8875146520 + `taud_sqrt20_p19`）；δ=0 → DB 1008824382（**首析取含
  0.705·flatTerm2_135x 系数**，见雷区 5）+ `flat_term2_126_x_eval` +
  `taud_ge_flat_term`。D2 析取用 `delta_135_x_2h0_le_d_p19`(d:=20, z1:=y126)；
  D3/D4 用 `delta_126_x_2h0_le_d_p19` + `delta_y` 槽对称桥（`unfold … deltaX; ring`，
  (1 3)(4 6) 形）。

## 3. 验证（原始输出见 logs/）

- 直编 `lake env lean /tmp/pent4-w1/LocalAuto19.lean`（logs/compile13.out）：
  **RC=0，error 0**；sorry-decl 恰 2（333 sol0Bounds、2550 terminal_pent_taum，
  全为存量，插区零 sorry）。
- 拼接探针（`probe_local.lean` = 成品 + 尾 `open Kepler.Text` + 7 行
  `#print axioms`；主文件尾零 `#print`；logs/probe_final3.out 原文）：
  ```
  'Kepler.Text.terminal_pent_taum126_012_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_pent_tau135_012_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_pent_tau126_2_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_pent_tau135_2_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_pent_tau126_2h0_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.terminal_pent_tau126_delta20_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.taud_sqrt20_p19' depends on axioms: [propext, choice, Quot.sound]
  ```
- `git apply --check -p1 patch.diff`（对现 HEAD `fad195d9`，= ddf5c0a7 侧
  LA19/LA1 零变化）**PASS**；净 **+504/−55**。

## 4. 雷区备忘（本车道实烧，均为新坑）

1. **`ineqP19` 箱 intro 后目标残留 `ineqP19 [] c` 包装**：裸 `linarith` 不展开
   它直接失败（假象「数学明明够」）。先 `show c` 再 linarith；消费孪生引理时
   `have h : c := lemma args` 的 ascribe 会自动剥壳，但裸 `have h := …` 不会。
2. **t11↔p19 yOfX 复合件 defeq ascribe 全通**（mud126/135、flatTerm2_126/135、
   delta126/135，`rfl` 探针实测），包括 `let d := 20` 的 zeta 情形。
3. **`taud_mud_135_x_p19` 换 (23)(56) 位实例化的非负假设是 `0≤y2`（应用位第三
   槽），不是 `0≤y3`**；`taud_mud_126_x` 换位的则是 `0≤y3`。混用报 type mismatch。
4. **`rw [show (2:ℝ)*2=4 …]` 一次改全部出现**，写两遍第二遍必炸「pattern not found」；
   且对 `deltaX` 目标 **`ring` 前必须 `unfold … deltaX`**——folded 的
   `deltaX … = deltaX …` 被 ring 当两个原子判负（探针 probe_hperm3 实证的坑）。
5. **DB 1008824382 首析取有 `0.705 * yOfX (flatTerm2_135x_t11 20 4 4)` 系数**
   （`mainEstimate_1008824382` LA1:1706，照抄时极易丢）。该系数使 naive 的
   hsq 路线失效，必须用 `mu_y_ft_combine` 型不等式
   `K13·4.47 + 0.705·ft y126 ≤ taud y126`。
6. **`mu_y_ft_combine2_p19`（LA19:404）带 `sorryAx`**：其证明消费
   `sol0Bounds_p19`（LA19:333，存量 2 条 sorry 的 arccos 数界债）。消费它会把
   在案债注进自己 axioms（§7.1-14 范式）。**绕行**：delta20 内联自证
   `sol0 ≤ 0.52·0.07·4.47/0.295`（≈0.55155）——链
   `Real.sin_bound`（|sin x−(x−x³/6)|≤|x|⁵/100）→ sin 0.3398 ≤ 1/3 →
   `Real.arcsin_le_arcsin`/`Real.arcsin_sin` → arcsin(1/3) ≥ 0.3398 →
   `sol0 = 3·arccos(1/3) − π = π/2 − 3·arcsin(1/3)`（`Real.arccos_eq_pi_div_two_sub_arcsin`）
   ≤ π/2 − 1.0194 < 0.55140（`Real.pi_lt_d20`）——再经 `mu_y_ft_combine_p19`
   （恒等式，无债）+ `hc : 0.295·sol0 ≤ 0.52·0.07·4.47` 合成 hcombi。探针
   证实 delta20 恰标准三。`mu_y_ft_combine2_p19` 本身未动（留给 sol0Bounds 债主）。
7. `obtain ⟨z1, hz1, hmin, hcases⟩ := taud_minimizer_terminal_pent_cases_p19 h 0
   y135 y1 y3 y5 2 2 …` 四分支序 = (z1=2 ∣ z1=2h0 ∣ δ=0 ∣ 0.12≤taud z1)，与 HOL
   的 (2 ∣ 0≤taud ∣ 2h0 ∣ δ=0) **序不同**，照搬 HOL 分支序会子弹错位。
8. 孪生引理（5546286427 等）箱槽上界是字面 `2.52`，目标件箱是 `2*h0`：消费时
   传 `⟨c1.1, hb1⟩` 形整槽合取（hb 经 `h0_num_p19.2.1` 桥）。

## 5. 产物清单

- `patch.diff`（LA19 +504/−55，`git apply --check -p1` PASS @ fad195d9）
- `LocalAuto19.lean`（成品）、`probe_local.lean`（终探针）、
  `probe_hs0.lean`/`probe_hperm3.lean`（关键中间探针）、
  `b/LocalAuto19.lean.start`（起点副本）
- `logs/`（compile01-13 各轮、probe_final/final2/final3、probe_dep、compile 输出摘录）

## 6. 遗留（非本工单，明示）

- `terminal_pent_taum_p19`（LA19:2550 区，HOL pent_hex.hl:2223）：pent 帽石，
  陈述以 `taum y126/y135`（非 taud）为本体，需 r755 束/sym kit 线的独立装配。
- `sol0Bounds_p19`（LA19:333，2 条 sorry）：`Flyspeck_constants.bounds` 的
  arccos 数界，本车道的内联 sol0 上界（雷区 6）证明其**上界半边**可行；
  下界半边同法可证（sin_bound 反向），可顺带清此债——留待债主车道。
- `mu_y_ft_combine2_p19` 现仍带 sorryAx（消费 sol0Bounds）；delta20 已绕行，
  但 5T1 其他消费点若引用它仍会染债——建议后续统一走本车道的内联路线。
