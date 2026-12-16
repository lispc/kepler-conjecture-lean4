# DELIVERY — ocbicby-w3（OCBICBY wave3：quad 4T4 / 4T5 真证）

车道：`ocbicby-w3`（lean 车道）。基线 HEAD：**`65b64256`**（2026-11-13）。
工单：L3 = OCBICBY wave3；wave2 遗留 6 件（4 quad + 2 巨件）+ `OCBICBY_p22` 本体。

## 0. 判词

**GO（纯新增，wave2 六件中 2 件落地）**：`empty_4T4`、`empty_4T5` 缺失陈述 +
证明同批落盘（按 EVAL §3.2 的 `(h)(vv)(hB)` 形），两条 `#print axioms` 均 =
**`[propext, Classical.choice, Quot.sound]`**，零 `sorryAx`、零 `native_decide`、
零新 `axiom`；LA22 单文件岛编 **RC=0 / error 0**。

- **删除面 = 0**（+411/−0，仅 LA22；两件在原树是"缺陈述"，不是 sorry ⇒ 本波
  sorry 计数不变：LA22 73 → 73）。
- 主仓 tracked 零改动；不 commit/push。
- 剩余 4 件：`empty_4T2`/`empty_4T3`/`empty_5T1_p22`/`empty_6T1_p22` 全部
  **BLOCKED**（逐条边界见 §3）。`OCBICBY_p22` 本体从"14 条全缺"收窄为
  **14 行装配 + 只差这 4 条前提**（另 10 条已证，§2.3）。

## 1. 本波改动

`lean/Kepler/Text/LocalAuto22.lean`，单点插入（`empty_4T1` 之后、
`periodic_sum_shift` 之前），**+411 行**：

| 声明 | 行 | 内容 |
|---|---|---|
| `emptykit_hinj4` | 2782 | 私有：`a`-正性 + `a ≤ dist` ⇒ `k=4` 单射 |
| `emptykit_hsep4` | 2793 | 私有：`i%4 ≠ j%4 → 2 ≤ a i j` + `periodic_vv_inj` ⇒ 分离性 |
| `emptykit_taum_swap12/23` | 2804/2809 | `taum` 腿换位 `(1 2)`/`(2 3)`（`taum_sym2.1/.2`） |
| `emptykit_taum_cycle` | 2814 | `taum` 腿 3-循环 `(L1L2L3)→(L3L1L2)`（两生成元复合） |
| `emptykit_apos_4T4` / `emptykit_azim_4T4` | 2820 / 2830 | 4T4 的 `a>0` 与 `terminal_quad_lemma` 的 azim 下界 |
| **`empty_4T4`** | 3004 | `0 ≤ taustarV39 scs4T4 vv` |
| `emptykit_apos_4T5` / `emptykit_azim_4T5` | 3010 / 3020 | 4T5 同上 |
| **`empty_4T5`** | 3174 | `0 ≤ taustarV39 scs4T5 vv` |

路线（HOL `terminal.hl:3224` / `:3331`，与 4T1 的 Cayley–Menger 路线不同——
4T4/4T5 **直接走 `terminal_quad_lemma`**）：

1. `terminal_quad_lemma 0.477/0.513 a b`（LA38:3204，已证）：只剩
   ①`a` 全正 ②azim 和下界；
2. azim 下界：`vv_quad_split123`（LA38:2874，短对角切分）⇒ 两个 `tau3`；
   `tau3_taum_40`（LA38:1329）⇒ 两个 `taum`；
3. 注册表（`h "…"` 从 `main_nonlinear_terminal_v11` 取）：
   - 4T4：`5405130650`（`taum + 0.1*(3.01−y4) > 0.477−0.11`）+ `3603097872`
     （`taum − 0.1*(3.01−y4) > 0.11`），两权项抵消 ⇒ 和 `> 0.477`；
     副析取 `deltaY < 0` 由 `DELTA_Y_POS_4POINTS` 排除。
   - 4T5：`9096461391`（`taum + 0.12*(y1−2) > 0.403`）+ `2445657182`
     （`taum > 0.11 + 0.12*(y1−2)`），和 `> 0.513`；本条**两条都没有**
     `deltaY` 副析取（与 4T4 不同，主报告里已注明）。
4. 槽位登记：`y4` 必须落在 `[√8, 3.01]`（4T4）/`[2,2.52]`（4T5），
   故 `taum` 的腿序要按注册表箱子换位（4T4 一换位 + 四步链；4T5 一换位 + 3-循环），
   换位全部由 `taum_sym2` 生成元复合得到，无新公理。

## 2. 验证（原始输出见 Evidence.md / logs/）

### 2.1 编译
`cd lean && nice -n 19 lake env lean /tmp/ocbicby-w3/b/lean/Kepler/Text/LocalAuto22.lean`
→ **RC=0，error 0**；新插区 2767–3180 行 **零 warning**（93 条 warning 全是文件既有的
sorry/linter，位置均在插区外）。整编量级 95 s / 6.6 GB（与 wave1 同）。

### 2.2 `#print axioms`（原始输出）
```
'Kepler.Text.empty_4T4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.empty_4T5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 OCBICBY 装配面（`logs/probe_ocbicby.log`）
`pos_imp_scs_arrow_empty_p22`（LA1:4010）与 10 条已落地 `empty_*` 全部标准三：
```
pos_imp_scs_arrow_empty_p22 / empty_3T1 / empty_3T2 / empty_3T3 / empty_3T4 /
empty_3T5 / empty_3T6' / empty_3T7 / empty_4T1 / scs_arrow_sing_empty_p22
  → 全部 [propext, Classical.choice, Quot.sound]
```
⇒ `OCBICBY_p22` = 14 行 `refine ⟨pos_imp_scs_arrow_empty_p22 scs… (empty_… h), …⟩`，
**只差 4 条前提**：4T2 / 4T3 / 5T1 / 6T1。

### 2.4 patch
`git apply --check -p1` PASS；round-trip 逐字节同；`--stat` = `411 insertions(+)`，
**0 deletions**（符合"删除面 = 被真证的 sorry"，本波为 0）。

## 3. BLOCKED 清单（精确边界）

### 3.1 `empty_4T2`（LA22 缺陈述；HOL `terminal.hl:2888–3223`）
- **唯一缺件**：`ineq_5691615370_asym`（**LA38:3162，SORRY**）。
  其余全绿：`terminal_quad_lemma`、`vv_quad_split012`、`cs_adj4_EXPLICIT`（LA38:3006）、
  `periodic_vv_inj`/`periodic2_mod_reduce`（LA38:3575/3529）、
  `DELTA_Y_POS_4POINTS`（LA38:1358）、注册表 `9563139965 d/e/f`（LA1:1871/1877/1883，仅定义）。
- `ineq_5691615370_asym` 本身：`hmax` 支已被 `grind` 闭（wave2 实测）；**`hrot` 是真卡点**，
  约化为箱子上的多项式命题（δ = `deltaX 9 9 c² d² e² f²`，c,d,e,f ∈ [2,2.52]，
  c+d+e+f ≤ 8.472 与 `DELTA_Y_POS_4POINTS` 矛盾，等价于 δ < 0）。四条 `grind` 方向
  在 wave2 全失败（`dagcut-eval-w1/EVAL.md` §C）。
- **本车道补充的定量判断（为何不是"30 行 WLOG"）**：由 Euler 四边平方和
  `c²+d²+e²+f² ≥ p²+q² = 18` 只能推出"k 个 2 + 一个 √(18−4k)"型下界，
  最优组合 `3·2 + √6 = 8.449 < 8.472` ⇒ 纯 Euler 不等式**不够**，必须动完整的
  Cayley–Menger 行列式（四次以上的非线性），故需要 `nlinarith` 手工 hints 或因式分解引理。
  建议后续单独派 `ineq` 专项（预算 ≥1 个 3 轮迭代周期）。

### 3.2 `empty_4T3`（LA22 缺陈述；HOL `terminal.hl:3943–4200`）
- **4 条 LA38 SORRY 卡死**：`vv_enclosed4`（LA38:2710）、`enclosed_sym`（2730）、
  `enclosed_sym2`（2737）、`quad_4680581274_derived`（3490）。
- 已绿的替代：`delta_4680581274`（LA38:3020 真证）、`tauqP38`/`enclosedP38` 定义、
  `tau3_sym`、`tau3_taum_40`、`SUC_EXPLICIT`。
- `vv_enclosed4` 自身卡 `AZIM_LE_PI_EQ_DIHV`（LA5 未闭合）+ `enclosedP38` 桩体未移植
  （LA38:2716 注记）⇒ 4T3 的解锁要先清 LA5 的 `AZIM_LE_PI_EQ_DIHV`，不是本波能啃的。

### 3.3 `empty_5T1_p22`（LA22:2481，SORRY；HOL `OCBICBY.hl:3476–3942`，~470 行）
- 直接卡点：`vv_split_azim_generic`（LA38:2669，**SORRY**）。
- **勘误（本车道实测，纠正 LA38:2665 的注记"needs Local_lemmas.EGHNAVX (deep
  monotonicity, unported)"——该注记已 stale）**：`EGHNAVX` 本体
  **已在 LA14:6965 真证**（且被 LA14:7311 实际消费）；`sum4_azim_fan`
  **已在 TopologyFan:1105 真证**。两者的可达性已核：
  - `LA14 ↛ LA22`（LA22 可安全 import LA14）；`LA14 → LA38`（故 LA38 自身不能 import LA14，
    这正是 LA38 侧写不出来的原因）；
  - `LA22 → TopologyFan` **已经成立**（`sum4_azim_fan` 现成可用）；
  - 加边 `LA22→{LA14, TopologyFan}` 后全图非平凡 SCC = **0**（20,606 模块图，python Tarjan）。
- ⇒ 具体可执行配方（给后续车道）：
  ① `LocalAuto22` +`import Kepler.Text.LocalAuto14`；
  ② 证 `EGHNAVX1_ALT_p22`：`EGHNAVX` 的五conjunct 里第三支就是 `bta i ≤ bta j`
     （注意 `V.ncard = k` ↔ `Nat.card V = k` 的槽位换算）；
  ③ 用 ② + `sum4_azim_fan` 证 `vv_split_azim_generic_p22`（HOL terminal.hl:1552 仅 46 行）；
  ④ 再做 5T1 本体（470 HOL 行 ⇒ 估 600–800 Lean 行）。
- **本波止损理由**：④ 单件超 §7 的 ~450 行止损线，且 ②③ 单独落地也不减少 sorry 计数
  （LA38 侧的 sorry 仍在），故不在本车道硬啃。

### 3.4 `empty_6T1_p22`（LA22:2476，SORRY；HOL `OCBICBY.hl:2860–3475`，616 行）
- 在 5T1 全部卡点之上另缺：
  - `terminal_hex_taum`（HOL `Pent_hex.hl:3180`）——**Lean 树无此声明**；母题
    `terminal_hex_135_reduction_p19`（LA19:1690）已证，jkqewgv1-w2 已核
    **LA22 + import LA19 无环**，可在 LA22 内用 5 条 registry 重导出；
  - `JKQEWGV1_concl`（LA1:2535）——**已不是卡点**：本车道核对其函数体是**真证**
    （非 sorry），与工单"已落 `d7a07a11`"一致。
- ⇒ `empty_6T1_p22` 判 **BLOCKED-on-5T1-前置 + terminal_hex_taum 重导出**；
  不再是"BLOCKED-on-JKQEWGV1"（wave2 DELIVERY §3.3 的判词就此作废，按 ERRATA 处理）。

### 3.5 `OCBICBY_p22`（LA22:4356，SORRY）
- 14 条前提 = 6T1/5T1/4T1..4T5/3T1/3T2/3T3/3T4/3T5/3T6'/3T7；
  **10 条已证**（新增 4T4/4T5），**4 条 BLOCKED**（§3.1–3.4）。
- 本体保留 sorry（假关闭会把 4 条 sorryAx 注进 axioms 面，AGENTS §17 机制）。

## 4. 净 sorry 账（本波，基线 65b64256）

| 文件 | 前 | 后 | 说明 |
|---|---|---|---|
| LA22 | 73 | 73 | +2 新声明即证（4T4/4T5），零新增 sorry、零删除 |
| LA38 | 52 | 52 | 未触碰 |

（表内数字 = `rg -c "sorry"` 的**命中行数**，含注释里出现的 `sorry` 字样；两态同口径，
差值才是判据。本波真实变化：LA22 声明数 +2、行数 4364→4775、sorry 行数不变。）

净本波 −0 sorry；贡献是 **2 条缺失件落地**（把 OCBICBY 的缺口从 6 件收窄到 4 件，
并把 5T1/6T1 的"外部 sorry 卡点"从 3 条免掉 2 条：`EGHNAVX1_ALT` 注记 stale 已澄清、
`JKQEWGV1_concl` 已真证）。

## 5. 机械雷区备忘（本波实烧，供后续直接复用）

1. **注册表 `2.0` 与 `2` 不同一**：`mainEstimate_5405130650` 等用 `(2.0:ℝ)` 作 y1/y2 下界；
   `norm_num at h` 会把整条陈述洗成 `63/25` 形式，与手头 `2.52` 型事实原子不合。
   正解：`have h20 : (2.0:ℝ) = 2 := by norm_num; simp only [h20] at h540`，
   保留其余字面量原样（`2.52`/`3.01`/`√8`），再用 `linarith` 归一。
2. **箱子槽位与 `tau3_taum_40` 的 `dist` 方向**：`tau3_taum_40 v0 v1 v2` 产出
   `(dist v1 v2) (dist v0 v2) (dist v0 v1)`；`dist_comm` 不是 defeq，凡注册表实例 /
   `DELTA_Y_POS_4POINTS` 的 deltaY 原子对不上时，用 `rw [show dist a b = dist b a from dist_comm _ _]`
   **在目标上**改向（`simp only [dist_comm]` 会到处改，不宜）。
3. **注册表的 y4 槽 = 加权项**：4T4 的 `0.1*(3.01−y4)` 必须让两条注册表取**同一个**对角线
   才抵消；4T5 的 `0.12*(y1−2)` 只出现在两条的**同一侧**也能抵消（相加即消）。
   选实例前先把六个边长按区间分类（`[2,2.52]` / `[2.52,3.01]` / `[√8,3.01]` / 恒定 `3.01`），
   再挑腿序；命中不了就换 `taum_sym2` 的腿换位，别改陈述。
4. **`first` 分支里的 unused-tactic linter**：`(norm_num […]; linarith […])` 若
   `norm_num` 已能闭全部格，`linarith` 会报 "never executed"（只是 warning，不影响 RC）。
   想清干净就把 `norm_num` 单独作一支——实测 `norm_num [funlistV39, psort, assocdV39, h0]`
   对 `0 < √8` 也能闭。
5. **`interval_cases i` vs `interval_cases i % 4`**：`a` 的槽位用前者（有 `i<4` 在案）；
   任意 `i j`（分离性/周期性）必须先把 `funlistV39 … i j` 用
   `simp only [funlistV39, psort, Nat.mod_mod]` 降到 `(i%4, j%4)` 再 `interval_cases`，
   否则 `i` 仍是符号、`funlistV39` 化不动。
