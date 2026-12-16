# DELIVERY — quad4t2-w1（`empty_4T2` 真证，LA22；OCBICBY_p22 的 4T2 支）

车道：`quad4t2-w1`（lean 车道）。基线 HEAD：`f8adecea`（2026-11-13 接手时）；
交付时 HEAD `0fa46c92`（仅 docs commit），LA22 未动，patch 对新 HEAD
`git apply --check` PASS（实测，非转述）。

## 0. 判词

**GO（已交付、已验证）**：四件新引理全部真证、直编 **RC=0 / error 0**、
四件 `#print axioms` 全部恰 **`[propext, Classical.choice, Quot.sound]`**
（零 `sorryAx`、零新增 `native_decide`）。纯新增 **+241/−0**，LA22 唯一文件。

1. `emptykit_apos_4T2`（private，LA22 3443-3453）— `csAdj 4 2 3` 16 格正性。
2. `emptykit_azim_4T2`（private，LA22 3455-3657，~203 行）— 4T2 azim-sum 下界件。
3. `empty_4T2`（public，LA22 3659-3663）— HOL `Terminal.empty_4T2`（terminal.hl:2888）。
4. `OCBICBY_4T2_p22`（public，LA22 5635-5647）— **4T2 支成品**：
   `scsArrowV39 {scs4T2} ∅`，drop-in 给 `OCBICBY_p22` 第 4 合取支。

**注意（对编排者）**：`OCBICBY_p22` 本体仍是 `sorry`（14 支合取等其余 13 支），
故本 patch **不减 sorry 计数**（rg 72 不变）——删除面为空，符合零删除 diff
的 NOTES-LANE 豁免。装配时第 4 支直接 `exact OCBICBY_4T2_p22 h`。
OCBICBY_p22 陈述逐字未动；四件新引理均为 HOL 对应物逐字移植（§2 对照）。

## 1. 路线（t4crux-w1 DELIVERY §6 骨架的落实，全部件已绿）

与 4T4/4T5（ocbicby-w3，LA22:3254/:3424）同款 `terminal_quad_lemma` 模板，
结构差异只有一处：**4T2 沿 0-2 长对角分裂**（`vv_quad_split012`，LA38:2789，
HOL terminal.hl:1996），4T4/4T5 用短对角 `vv_quad_split123`。

- `terminal_quad_lemma 0.467 _ _`（LA38:3422）+ `emptykit_apos_4T2` +
  `emptykit_azim_4T2` ⇒ `0 ≤ taustarV39 scs4T2 vv`。
- azim 件内六步：
  1. 周期坍缩 `vv 4/5/6 = vv 0/1/2`；
  2. 六对 `csAdj` 槽界：`norm_num [csAdj] at` 一步归约（邻腿 `[2, 2*h0]`，
     对角 `= 3`）——**对角钉死**：`dist (vv 0)(vv 2) = dist (vv 1)(vv 3) = 3`；
  3. `emptykit_hinj4/hsep4`（ocbicby-w3 套件）+ `csAdj_ge2_p22`；
  4. `vv_quad_split012` + `tau3_taum_40`×2 ⇒ 目标化为
     `0.467 ≤ taum(n0,n1,n2,d12,d02,d01) + taum(n2,n3,n0,d03,d02,d23)`；
  5. `ineq_5691615370_asym`（LA38:3210，t4crux-w1 真证）12 槽全钉 ⇒
     `simp only [ineqP38] + 14 支 rcases <;> linarith` 杀穿，仅剩
     **周长事实** `σ = d01+d03+d23+d21 > 8.472`（`deltaY<0` 支被
     `DELTA_Y_POS_4POINTS (vv 0)(vv 2)(vv 1)(vv 3)` 杀——实例序与
     HOL `INTRO_TAC (UNDISCH ineq_5691615370_asym)` 逐槽对应）；
  6. registry 分流（HOL `ASM_CASES_TAC`）：
     - 四边全 `≤ 2.472`：`9563139965 d`×2，`Σ + 0.5*(8.472−σ) > 0.467`，
       配 `σ > 8.472` 收口（`linarith`，用 `h21e : d21 = d12` 换元）；
     - 某边 `> 2.472`（⇒ `≥ 2.467`）：`rw[not_and_or]×3` 拆四子支，该边
       所在三角形用 `9563139965 e`（`> 0.352`），另一三角形用 `f`
       （`> 0.115`），和 `> 0.467` 收口。
- `taum` 六种腿序置换全部走 `emptykit_taum_swap12/23` 链（HOL
  `ENOUGH_TO_SHOW … MESON_TAC[taum_sym2]` 的 Lean 化）。

## 2. HOL 行段对照（reference/flyspeck/text_formalization/local/）

| Lean 件 | HOL 对应物 | 行段 |
|---|---|---|
| `emptykit_apos_4T2` | `empty_4T2` 第 1 digression `&2 <= cs_adj 4 (&2) (&3) i j` | terminal.hl:2896-2906 |
| `emptykit_azim_4T2` | `empty_4T2`（`terminal_adhoc_quad_9563139965B_empty`）主体 | terminal.hl:2888-3060 |
| `empty_4T2` | 同上（顶层 `MATCH_MP_TAC terminal_quad_lemma` 包装） | terminal.hl:2888-2894 |
| `OCBICBY_4T2_p22` | `arrow_rewrite_list` 内 `Terminal.empty_4T2` 实例 ⇒ `scs_arrow_v39 {scs_4T2} {}` 支 | OCBICBY.hl:4748-4751、4761；胶合 4740-4747 |

registry 字面量逐字对应 main_estimate_ineq.hl：`9563139965 d`:2637 / `e`:2657 /
`f`:2676（LA1:1883-1871 已逐字移植；本车道只消费 `h "9563139965 d/e/f"`）。
`ineq_5691615370_asym` 消费形态 = HOL `INTRO_TAC (UNDISCH ineq_5691615370_asym)
[dist(vv 0,vv 2); dist(vv 0,vv 1); dist(vv 0,vv 3); dist(vv 1,vv 3); dist(vv 2,vv 3);
dist(vv 2,vv 1)]`（terminal.hl:2952-2954）逐槽同序。

## 3. 验证（ Evidence 见 logs/，均本车道亲跑）

1. **直编**：`LEAN_PATH=<全绝对池> nice -n 19 lean LocalAuto22.lean`（/tmp 中性
   直编，岛协议；单进程）→ **RC=0、error 0**（`logs/build3.log`，
   `rg -c error` = 0）。warning 抽查：本块行域（3429-3700）**零 warning**；
   全文件 60 条 sorry 警告 + 尾部 4 条 linter 警告均为既有（OCBICBY_p22 等），
   与本件无关。**error 0 与 axioms 双检**（§7.1-14）。
2. **探针**：`probe.lean` = 工作文件尾追加 4 行 `#print axioms` → RC=0、
   error 0，原文（`logs/probe.log` 尾）：

   ```
   '_private.probe.0.Kepler.Text.emptykit_apos_4T2' depends on axioms: [propext, Classical.choice, Quot.sound]
   '_private.probe.0.Kepler.Text.emptykit_azim_4T2' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.Text.empty_4T2' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Kepler.Text.OCBICBY_4T2_p22' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

3. **patch**：`git apply --check` @ HEAD `0fa46c92` → PASS；
   `git apply` 后与被交付文件 `cmp` **逐字节同**（logs 外本车道实测）。
4. 主仓 tracked 零改动（`git status` 仅编排者既有 docs 两条；本车道未碰
   主仓工作树，patch 试打在 /tmp/rt 影子目录）。
5. **未装池**：本车道未向 `.lake` 写任何 olean（池保持基线态，编排者闸
   可按常程跑；装配 14 支时 LA22 会重编一次）。
6. 根面保形论证：纯新增 4 定理、axioms ⊆ 标准三；LA22 既有 sorry 集合
   不变 ⇒ 根面 589 集合不变（编排者亲跑 `#print axioms
   Kepler.the_kepler_conjecture_e2e` 应得同 md5 `246e952c…`，同 t4crux-w1 §4 论证）。

## 4. 新引理清单与行数（+241/−0）

| 件 | 性质 | 位置（交付版 LA22） | 行数 |
|---|---|---|---|
| `emptykit_apos_4T2` | private | 3443-3453 | ~11 |
| `emptykit_azim_4T2` | private | 3455-3657 | ~203 |
| `empty_4T2` | public | 3659-3663 | 5 |
| `OCBICBY_4T2_p22` | public | 5635-5647（`scs_arrow_sing_empty_p22` 与 `OCBICBY_p22` 之间） | ~13 |
| 车道注记块 | — | 3429-3441 | 13 |

## 5. 机械雷区备忘（本车道实烧过的轮次）

1. `2 ≤ x` 与 `3 ≤ x` **是不同类型**：`tau3_taum_40` 的 leg 下界槽要
   `2 ≤ dist (vv 0)(vv 2)`，registry `y4` 槽要 `(3:ℝ) ≤`（对角钉死事实）。
   必须拆成 `lb02`（2 版，linarith 自 3 版推）与 `diag02`（3 版）两个
   have；混用报 `Application type mismatch`（v2 编译 8 处同型错误）。
2. 隐参 + 内联 `(by norm_num)` 实参会留下 `⊢ 2 ≤ ?m` 未解元变量目标
   （`csAdj_ge2_p22` 的 `a1 a2` 当时没被上下文钉住）⇒ 给 `have` 写全
   结果类型，或具名隐参 `(a1 := 2) (a2 := 3)`。
3. **前向引用**：`scs_arrow_sing_empty_p22` 声明在 LA22 尾部（:5633），
   4T2 胶合件必须放它之后（插在 `OCBICBY_p22` 之前），否则
   `unknown identifier`（v2 编译实烧）。
4. 多重合取 `by_cases` 的否定支：`rw [not_and_or] at hcase` ×3（每轮
   吃掉最外一层 ∧，右结合自然展开）⇒ `rcases … with hc|hc|hc|hc`。
5. `norm_num [csAdj] at h` 对六对槽界一把归约（邻 `2`/`2*h0`、对角 `3`），
   `2 * h0` 作为 atom 不被 norm_num 碰，与 registry 的 `(2:ℝ) * h0` 逐字合
   （h0 是 `def 1.26`，defeq 数值形都可用）。
6. 编译环境：lake env 拒编池外源文件（root 检查），用**全绝对** LEAN_PATH
   从 /tmp 中性地直编（`$PWD/.lake/build/lib/lean` + packages 全列）；
   相对路径前缀只糊在串首会让其余条目解析成池外路径（v3/v4 实烧）。

## 6. 产物清单

- `patch.diff`（+241/−0，LA22 单文件，纯新增）
- `b/LocalAuto22.final`（= 工作文件可编译态）、`b/LocalAuto22.lean.start`（起点）
- `logs/build3.log`（直编 RC=0/error 0）、`logs/probe.lean` + `logs/probe.log`
  （探针原文）
- 本 DELIVERY.md
