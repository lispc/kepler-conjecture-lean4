# DELIVERY — taugen-w1：tau_x 恒等式双件（tauxkit-realify `7beae732` 解锁波）

日期：2026-11-14。HEAD 基线：`911ff037`（LA19 末笔 `7beae732`；LA38 末笔 `1dcbe0cd`
——注意 LA38 在车道在飞期间落了 taumxsym-w1 的 C3+C6，已用**交付时 HEAD** 重新拼接复验）。

## 交付物

- `patch.diff`（双文件，`git apply --check` OK）：
  - `lean/Kepler/Text/LocalAuto19.lean` +238/−4
  - `lean/Kepler/Text/LocalAuto38.lean` +191/−2
  - 合计 +429/−6，净增 423。
- `logs/`：`compile19.log` / `compile38.log`（单文件直编 RC=0、error 0）、
  `probe19_axioms.log` / `probe38_axioms.log`（拼接副本 + `#print`，主文件尾零 `#print`）、
  `scratch19.lean` / `scratch38.lean`（开发草稿）、`LocalAuto19.mod.lean` /
  `LocalAuto38.mod.lean`（交付形态全文）。
- 主仓 tracked 零改动（`git status --porcelain` 0 行）。

## 逐件

### 1. `tau_x_tau_residual_x_general_p19`（LA19:434，HOL pent_hex.hl:136）

- 路线：HOL 双分支（pos/negbranch 桥 + rho_alt + sol0_const1）按章程 §3.1 C1 行，
  与侦察档一致。实现为**合并桥**：`dih_x_dih_x_div_sqrtdelta_{pos,neg}branch`
  （merge_ineq.hl:920/963）按 `delta_x4` 符号合一，并延拓 `delta_x = 0` 角
  （= HOL 分支 1 的 `atn2_0` + `SQRT_0` 路径），主定理因此**零 case-split**：
  `h12 : 0 ≤ delta_x` 直接喂桥，delta=0 与 delta>0 同一条代数链收口。
- HOL 行段：pent_hex.hl:136-206 全段；merge_ineq.hl:920-963（两桥）；
  nonlinear_lemma.hl:232（sol0_const1）、:578（rho_alt 形，内联 2 行）；
  sphere.hl:827/181（taum_x/tau_residual_x，经 `_t11` 别名展开）。
- 新增私件：`taugen_pi_mul_const1`（45 行，`dihY 2 2 2 2 2 2 = arccos (1/3)`
  全自证——LA19 无在案 const1 事实）、`taugen_dih_bridge`（~150 行）。
- 末段恒等式：`ρ(√x1)·π − (1+const1)·π = flatTermX x1`，两边同为
  `const1·π·(√x1−2h0)/(2h0−2)`（h0_num 2.52/0.52），代入 `π·const1 = sol0`。

### 2. `tau_x_tau_residual_x_general`（LA38:3692，terminal.hl:3069，同一 HOL 证明）

- 路线同上，同构复制。差异：`taugen_pi_mul_const1` 压缩为 3 行（消耗 LA38 在案私有
  `p38_const1_eq`，其自身经 `p38_dihY222222` 真证）；`h0_num_p19` 换内联
  `norm_num [h0]`（2 行）；`flatTermXP38` 经 `flatTermX_t11` 链展开。
- 陈述差异仅命名（`_p19` vs `P38`），证明逐字同构。

## 编译与探针（原文摘录）

- `lake env lean <拼接副本>`（单文件直编，护栏后 1-lean）：
  - LA19：`RC=0`，`rg -c error compile19.log` → 0；
  - LA38：`RC=0`，`rg -c error compile38.log` → 0。
- 探针（拼接副本追加 `#print`，主文件尾零 `#print`）：
  - `'Kepler.Text.tau_x_tau_residual_x_general_p19' depends on axioms: [propext, choice, Quot.sound]`
  - `'Kepler.Text.tau_x_tau_residual_x_general' depends on axioms: [propext, choice, Quot.sound]`
- 陈述零改动：diff 删除行恰为 2 条 docstring + 2 条 `sorry`（共 6 行），
  两条定理签名行均以 context 出现，未触碰。

## 雷区与勘误（实测）

1. `rw [hdz]` 方向陷阱：`eq_or_lt_of_le` 给出 `hdz : 0 = delta_x`，`rw [hdz]`
   会把陈述里的字面 `0` 全部改写成 `delta_x`（if 的 `0` 分支、`√0` 全炸）。
   必须 `rw [← hdz]`。
2. `atn2` 折叠：`unfold dihXf` 不展开 `atn2`，`rw [if_pos hb]` 前必须补
   `unfold atn2`；同一 goal 内多个 if 时 `rw` 取最左匹配，桥 if 与 atn2 if
   要按从内向外的顺序消。
3. `eq_or_lt_of_le`/`div_eq_iff`（是 `a/c = b ↔ ...`，不是 `a = b/c`，
   后者是 `eq_div_iff`）/`div_mul_cancel₀` 的邻接要求（先 `mul_assoc`）——
   三个都是名字近似引理的方向坑。
4. `ne_of_lt h10` 给 `0 ≠ deltaX4`，要 `Ne.symm`；`lt_of_le_of_ne` 的第二参
   要 `b ≠ a` 形。
5. 同文件多 if 消去时用 `not_lt_of_ge (abs_nonneg _)` 处理 `|x| < 0` 支
   （linarith 不认 abs）。
6. 平坦点探针 `probe_a_flat_identity` 与本件的关系：本件的 delta=0 子情形是
   其**任意点推广**（不代入 4,4,4,12,4,4），两者独立成立。

## 预算

- 净增 423 行（LA19 +234 / LA38 +189），**超工单 300 行上限 ~123 行**，判词：
  双文件同构 patch 为工单硬约束（"patch 双文件"），不可引第三文件（LA1 公共化
  会动共享文件 import 面，违背工单）也不可 import 互享（LA38↛LA19）；
  LA38 侧已用 `p38_const1_eq` 省 45 行，桥合并（pos/neg 合一 + delta=0 延拓）
  已把 HOL 两桥 + 平坦分支压成单一 `taugen_dih_bridge`。每文件净增均远低于
  AGENTS §7 单件 ~450 止损线。调用 ~70 次（上限 150）；时长 ~2h（上限 3.5h）。
- 警告（非 error，不计 RC）：两件 `h1`/`h2`（`4 ≤ x1`、`√x1 ≤ 2h0`）未用——
  与 HOL 原证一致（strip 后不使用），保留以守陈述逐字。

## 验收口径

- 模块级 `lake build Kepler.Text.LocalAuto19` / `LocalAuto38` + 编排者亲跑
  `#print axioms Kepler.the_kepler_conjecture_e2e`（根面应不变：两 sorry 真证，
  无新 axiom）。删除面 = 2 sorry + 2 条 NEEDS docstring，恰等于交付。
