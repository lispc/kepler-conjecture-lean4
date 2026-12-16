# DELIVERY — lane `la6-determinefv-w7` (`DETERMINE_FV` → HAFL/深水侦察)

## 1. 一句话结论

**`DETERMINE_FV`（HOL local_lemmas1.hl:2672–3055，384 行）已闭：161 行 Lean
证明，standalone `lake env lean` RC=0，`#print axioms` 恰
`[propext, Classical.choice, Quot.sound]`；LA6 own-sorry 21 → 20。**
剩余外部件 `ITER_CYCLIC_ORBIT` 走**内联**路线（4 行，零 import 边，不碰
LA10）；kit 删除面恰 `sorry` 行（及其 `:=` 改 `:= by` 的同行），statement
逐字冻结。HAFL_CIRCLE_FORM_LOCAL_FAN 侦察判定**被 LA10 localize 簇封锁**
（5 件仍 sorry）；POINTS_IN_HAFL_CIRCLE 已被本件**解锁**（建议下一件）；
COVEX_OF_LOFA_HALF_CIRCLE 由 LA35 车道在飞（p35 条件件），本车道不启动。

基线：开工 HEAD `4931f82f2bc028c75afeb515d0faafe72c57032c`（01:41）；收工
HEAD `a66781fa026cf3a9472f5b1822a039538e03db03`（飞行推进）。`LocalAuto6.lean`
开工/收工 blob 逐字节相同：`sha256 e11fc1d357…`、`git hash-object
9d245f5a0b3bd93218087864dd778da68462814e`（= HEAD blob）。收工
`git apply --check` 对主仓工作树 **PASS**。

## 2. 闭件表

| 件名（statement 逐字冻结） | 文件·行 | 证明骨架 | axioms |
|---|---|---|---|
| `DETERMINE_FV`（HOL local_lemmas1.hl:2672，384 行） | `LocalAuto6.lean:2613`（= Work.lean 同位置，proof 至 2789） | 见 §3 | `[propext, Classical.choice, Quot.sound]` |

基线/收工 sorry 计数（standalone 编译 `declaration uses sorry` warning）：
LA6 **21 → 20**；闭件即 `DETERMINE_FV`，无新 sorry、无 sorry 搬移。
文件内 `grep sorry` 22 → 21（多出的 1 为文件头注释）。

## 3. `DETERMINE_FV` 的证明结构（HOL→Lean 对应）

1. `hkeep := h` 规避 `obtain` 清 h（坑位）；从 `localFan_p2` 取出 `E` 的
   hypermap `H` 并组装 `IsHyp_p2 0 V E H`（= HOL 的 `LOCAL_FAN_IMP_FAN`
   分量投影，内联，1 行）；`PROVE_SLICING_FAN` 得切片 `FAN 0 V (E∪{{v,w}})`。
2. `w ∈ orbit(v)`（`LOCAL_FAN_ORBIT_MAP_V`），用 `Nat.find` 取**最小命中
   脚标** `n₀`：`hn₀ : ρ^[n₀] v = w`、`hn₀min`、`0 < n₀`（否则 `v=w`）、
   `n₀ < V.ncard`（`LOOP_SET_DETER_FIRTS_ELMS` + `omega`）。
3. **步进引理** `j+1 < n₀ ⇒ faceMap (ρ^j v, ρ^{j+1} v) = (ρ^{j+1} v, ρ^{j+2} v)`：
   - `(x,y) ∈ FF`（`LOCAL_FAN_ORBIT_MAP_VITERFF`）、`{x,y} ∈ E`
     （`LOCAL_RHO_NODE_PAIR_E`，`ρx=y`）→ `dartsOfHyp_p2 (E∪{{v,w}}) V`
     （`IN_DARTS_EXTENSION`）；
   - `y ≠ v` 由 `LOFA_IMP_DIS_ELMS23`（脚标 `j+1 < n₀ < |V|`）；`y ≠ w` 由
     `n₀` 最小性；
   - `FACE_MAP_ADD_SET2_EQ` 把**加边** faceMap 换回原 `E`-hypermap 的
     faceMap，再 `LOCAL_FACE_MAP_RHO_NODE1` + `DETER_RHO_NODE` 前进一格。
4. **归纳** `j < n₀ ⇒ (faceMap^j)(v,ρv) = (ρ^j v, ρ^{j+1} v)`；第 `n₀` 步用
   `FACE_MAP_AT_TURNING_DART1`（dart `(ρ^{n₀-1} v, w) ∈ FF`）得 `(w,v)`；
   第 `n₀+1` 步用 `FACE_MAP_SLICING_HYP_TRANS_POINT`（v,w 互换，`Set.pair_comm`
   搬运 `hcol/hsub/hHS`）回到 `(v,ρv)`。
5. `orbit_cyclic`（内联 `ITER_CYCLIC_ORBIT`）给出
   `fv = (fun k => (P^k)(v,ρv)) '' {k | k < n₀+1}`；集合外延：
   `k<n₀` 落入 RHS 带条件项、`k=n₀` 给 `(w,v)`；反向由条件
   `∀m<n+1, ρ^m v ≠ w` 反推 `n < n₀` 后用归纳式。`(fun k => …) n` 的
   beta-redex 用 `exact`（defeq）收尾，不用 `rw`。

消费的外部件全部已证（axioms 探针见 Evidence §5）：`PROVE_SLICING_FAN`、
`LOCAL_FAN_ORBIT_MAP_V`、`LOOP_SET_DETER_FIRTS_ELMS`、
`LOCAL_FAN_ITER_RHO_NODE_IN_V`、`LOCAL_FAN_ORBIT_MAP_VITERFF`、
`LOCAL_RHO_NODE_PAIR_E`、`IN_DARTS_EXTENSION`、`LOFA_IMP_DIS_ELMS23`、
`FACE_MAP_ADD_SET2_EQ`、`LOCAL_FACE_MAP_RHO_NODE1`、`DETER_RHO_NODE`、
`FACE_MAP_AT_TURNING_DART1`、`FACE_MAP_SLICING_HYP_TRANS_POINT`、
`Hypermap.orbit_cyclic`。**未消费**任何仍-sorry 件（含
`ELMS_OF_HYPERMAP_HYP`、LA10 全簇、`ITER_CYCLIC_ORBIT`）。

## 4. `ITER_CYCLIC_ORBIT` 处理方式：**内联（推荐路线）**

- 未 import `Kepler.Text.LocalAuto10`（实测其 olean 不存在；且文件内 19 处
  sorry，import 会把 sorryAx 面引入风险）。
- 证明末尾就地内联 `LocalAuto10.lean:355` 的 4 行 proof 本体：
  `orbit_cyclic HS.faceMap (Nat.ne_of_gt …) hclose2` +
  `↑(Finset.range (n₀+1)) = {k | k < n₀+1}` 的 `Finset.mem_range` 改写
  （`orbit_cyclic` 在 `Hypermap.lean:1102`，LA6 闭包内）。
- 结果：零 import 改动、零新增依赖边、`#print axioms` 无 `sorryAx`。

## 5. `HAFL_CIRCLE_FORM_LOCAL_FAN` 侦察工单（只侦察，未动工）

- Lean 陈述 `LocalAuto6.lean:2635`；HOL `local_lemmas1.hl:3077–3741`
  （665 行）。
- **判定：被上游封锁，现在不可开工。** 直接依赖中 5 件仍 sorry
  （探针 `logs/probe10.txt`，均含 `sorryAx`）：
  | 依赖 | 位置 | 状态 |
  |---|---|---|
  | `LVDUCXU` | LA10:730 | sorry（`LVDUCXU.hl` 2311 行） |
  | `LOCALIZE_PRESERVE_FACE` | LA10:486 | sorry |
  | `DARTS_E_PRIME_GT1_SWITCH` | LA10:651 | sorry |
  | `IMP_FAN_V_PRIME_E_PRIME` | LA3:1763 | sorry |
  | `ELMS_OF_HYPERMAP_HYP` | LA3:1306 | sorry |
  LA10 文件共 19 处 sorry（localize 簇整章未落地）。
- 已闭且可直用：`PROVE_SLICING_FAN`、`DETERMINE_FV`（本波）、
  `CROSS_PAIR_NOT_IN_FF`、`CARD_IS_LEAST_CYCLE`、`LOFA_IMP_LT_CARD_SET_V`、
  `LOCAL_FAN_SIMPLE_HYP`、`LOFA_HYP_UNION_CARD_GT2`、
  `LOCAL_FAN_ORBIT_MAP_VITER`、`LOCAL_FAN_IMP_NOT_SEMI_IDE`、
  `FAN_DART_DARTS`、`Hypermap.face_eq_of_mem`/`node_subset_darts`/
  `face_subset_darts`/`mem_face_self` 等。
- 适配器代价：`IsHyp_p2 → IsHypOn_p10` **定义式成立**（探针 `example` 直过，
  p2/p3 分量 rfl 相等），不需新增桥件。
- 量级估计：665 HOL 行 → **700–1100 Lean 行**；主体是 `vPrime/ePrime` 面上的
  node/face 轨道簿记与 `vPrime` 集合 `EQ_TAC` 两条包含链；终装（HOL 末尾
  custom lemma + `LVDUCXU` 实例化）仅 ~20 行。**数学缺口无**，风险来自上游。
- 开工条件：LA10 `LVDUCXU`/`LOCALIZE_PRESERVE_FACE`/`DARTS_E_PRIME_GT1_SWITCH`
  与 LA3 `IMP_FAN_V_PRIME_E_PRIME`/`ELMS_OF_HYPERMAP_HYP` 至少先闭或给出
  axiom-clean 替代；否则只能带 sorry 前提伪闭，违反纪律。

## 6. 深水串侦察

### 6.1 `POINTS_IN_HAFL_CIRCLE`（79 行）— **已解锁，建议下一件**

- Lean `LocalAuto6.lean:2744`；HOL 3894–3972（79 行）。
- 依赖全部已闭：`DETERMINE_FV`（本波）、`POINT_PRESENTED_IN_RHOND1`
  （LA6:2732，已证）、`LOCAL_FAN_ITER_RHO_NODE_IN_V`（LA5:1238）。
- 结构：`vPrime_p2 V fv = {first | (first,second) ∈ fv}` 的集合外延；
  正向用 `DETERMINE_FV` 的 `(w,v)`/带条件项 + `POINT_PRESENTED_IN_RHOND1`
  的 `ρ^[n]v=w`；反向用 `LOCAL_FAN_ITER_RHO_NODE_IN_V` 与 `n<n₀` 条件。
- 量级 **50–90 Lean 行**，风险低；`vPrime_p2` 定义在 LA2:259。

### 6.2 `COVEX_OF_LOFA_HALF_CIRCLE`（677 行）— 他车道在飞，不启动

- Lean `LocalAuto6.lean:2757`（`COVEX_OF_LOFA_HALF_CIRCLE2`：2768）；
  HOL 3973–4649（677 行）。
- LA35 车道已在做 `_p35` 版：`COVEX_OF_LOFA_HALF_CIRCLE_p35`（LA35:28187）
  条件于 GATE-B `covexSandwich_p35`（LA35:28170）；三角残量 =
  `MONO_AZIM_AS_BTA_I`（HOL local_lemmas.hl:6448，约 480 行），LA35 已落
  `NEXT_PRO_IMP_ALLS_STRICT_p35`/`MONO_AZIM_AS_BTA_I_p35` 骨架。
- 结论：LA6 根陈述的拼装应等 LA35 GATE-B 收口后由整合波次做；本车道不重复。

## 7. kit 删除面核对

- `kit.diff`：**单 hunk** `@@ -2619,8 +2619,168 @@`，**+162 / −2**，
  1 file changed；无 import 改动、无其它声明触碰。
- 删除面恰两行（`od -c` 核对）：
  - `    p = ((rhoNode1_p2 FF)^[n] v, (rhoNode1_p2 FF)^[n + 1] v)} :=`
    （同一行文本，仅尾部 `:=` → `:= by`）
  - `  sorry`
- statement 逐字冻结：从 base/Work 提取 `theorem DETERMINE_FV (` 到 `} :=`
  两段**逐字节相同**。
- `grep '^+' kit.diff | grep -c sorry` = **0**。
- apply-check：对主仓工作树（收工 HEAD `a66781fa`，`LocalAuto6.lean` 无
  未提交改动）**PASS**；对 pristine base（`LocalAuto6.lean.orig`）应用后与
  `Work.lean` **sha256 逐字节相同**（`6634a354…`）。

## 8. 预算自报

- 工具调用 ≈ 45 / 120；墙钟 ≈ 16 min / 3 h（01:41:52 → 01:57:41）。
- standalone `nice -n 19 lake env lean` 编译 ≈ 20 次（含 dev 迭代、基线、
  终版、LA10 shadow、探针），**并发 1**；未用 `lake build`、未用
  `auto_gate.sh`、未用官方地图仪器。主仓 tracked/untracked 零写入
  （施工全在 `/tmp/la6-determinefv-w7/`，产物在 snapshot）。
- 收敛：dev 文件 8 轮（首轮 `obtain` 清 h / `Nat.find` 谓词推断 / beta-redex
  三处；随后 `conv_lhs` 修 `n₀` 重写、`rwa` 假设、`rw [←hpn]` 方向）；
  终版全文件编译**首轮 RC=0**（7.77 s），WorkCheck（带 axioms 探针）10.05 s。
- 2-strike：未触发（每处均一两轮内收敛）。

## 9. 风险

1. **HEAD 飞行**：开工 `4931f82f` → 收工 `a66781fa`；`LocalAuto6.lean` blob
   逐字节未变（`9d245f5a…`），apply-check PASS。合入前若 blob 推进，需
   rebase（diff 仅 DETERMINE_FV 单点区域，冲突面极小）。
2. **本件是 POINTS_IN_HAFL_CIRCLE 的直接前提**：ROI 最高的后续是本车道
   立刻接 POINTS（79 行，依赖已全绿），而不是 HAFL。
3. **未消费仍-sorry 件**：`#print axioms DETERMINE_FV` =
   `[propext, Classical.choice, Quot.sound]`（`logs/workcheck_final.log`），
   故即使 LA10/LA3 的 sorry 仍在，本件不引入 `sorryAx`。
4. **`Nat.find` 非computable**：`LocalAuto6` 已是非computable/Classical 面，
   axiom 面未增。
5. **未新增命名件**：`LOCAL_FAN_IMP_FAN`（= `localFan_p2` 第 5 分量投影）、
   `LOFA_IMP_V_DIFF` 等仍不存在，后续车道按内联处理。
6. **HAFL 上游封锁**是硬约束：在 LA10 localize 簇（19 sorry）与 LA3 两件
   sorry 收口前不要排期 HAFL 本体，否则只能伪闭。
