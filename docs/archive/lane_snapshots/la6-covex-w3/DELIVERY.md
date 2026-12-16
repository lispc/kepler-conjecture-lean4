# DELIVERY — lane `la6-covex-w3` — COVEX 总门：MONO `_p2` 结构解锁

日期：2026-11-05　基线：开工 HEAD `8ed27b57`，kit 重钉并 apply-check @ HEAD `90eec391`
（LA6 base sha256 `4ba73235…`；施工 HEAD 推进：HAFL2 闭，LA6 14→13）
产物：本案 `Work.lean`（5761 行）、`kit.diff`（+1113 / −0）、`LocalAuto6.orig`（base）、`Evidence.md`、`logs/`

## 1. 一句话结论

**MONO 跨文件结构问题已解决并落地：在 LA6 内自包含复证 `MONO_AZIM_AS_BTA_I_p2`
（HOL local_lemmas.hl:6448，含回卷排除 `w16_noWrap_p2`）及全部 `_p2` 纯助手，
39 个新声明 / +1113 行 / 0 删除 / 0 新 sorry，standalone RC=0，
5 个 public 出口 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`。
COVEX 本体（677 HOL 行）未动工——预算用于结构解锁与工单，交精确接线方案（§4）。**

## 2. MONO 结构决策与无环论证

三条路实测对比（`#check`/依赖 DAG）：

| 路 | 判定 |
|---|---|
| (a) 搬共享上游模块 | 需新 tracked 文件 + 仍须 `_p2` 重述：LA1 `LocalFan`/`ConvexLocalFan` 与 `_p2` 版**非 defeq**，全仓只有 LA1→LA2 搬运（`localFan_p2.of_LocalFan_noIso`、`w15_clf2`），**无 LA2→LA1**；LA6 不能 import LA35（private trig 亦不可 import）。改动面最大，放弃。 |
| (b) LA6 内自证 `_p2`（**选定**） | 零 import 改动、LA14/LA35 零改动、无环。LA6 import 面（ConicCapVolume/LA2/LA3/LA5/LA10/Polytope/Fan/Mathlib）已含全部扇论 `_p2` 件（LA5）+ 纯 trig 依赖（Geom/Planarity/TopologyFan）；仅 LA14 §0–§4 纯助手、LA9 `IN_V_IMP_AZIM_LESS_PI`、LA35 GATE-B private trig 段需逐字复制。 |
| (c) LA14 搬到上游并双向同步 | 与 in-flight `la14-xiv-w17` 冲突，且不解决 `_p2` 需求；放弃。 |

**无环论证**：LA6 的 import 集合不变（不新增任何 import）；
LA14→LA6、LA35→(LA1,LA3,LA4,LA23) 既有边保持；新代码全部在 LA6 文件内完成，
不产生 LA6→LA14/LA35/LocalAuto1/AzimBridge/PackingAuto18 的边 ⇒ 无环。

**命名冲突防护（关键）**：LA14 import LA6 且自己声明 `CONV02_SU_CONV2`/`AZIM_EQ_PI_ALT`/
`OPPOSITE_SIDES_IMP_INTER`/`w16_affGe_empty_singleton`/`w16_smul_mem_affGe/affLt`/`w16_affGt_empty_subset`，
LA9 声明 `IN_V_IMP_AZIM_LESS_PI`；Lean 4 对“同名不同体”的共同 import 硬错（实测）。
上述 8 个孪生全部改为 `private`；新 public 名仅 5 个且全仓唯一。
**回归实测**：把 Work 编成 `Kepler.Text.LocalAuto6.olean` 后重编 LA14 全文件 → RC=0、零 duplicate 错误
（`logs/la14_against_kit.log`）。

## 3. 闭件表（axioms）

| 件（HOL 锚） | Lean 位置（Work） | axioms |
|---|---|---|
| `MONO_AZIM_AS_BTA_I_p2`（local_lemmas.hl:6448） | §9 段；`:4610` | `[propext, Classical.choice, Quot.sound]` |
| `w16_noWrap_p2`（MONO 回卷支，ll:6740–6927） | §8 段；`:4333` | 同上 |
| `monoWindowNowrap_p2`（窗口单调） | §7；`:4293` | 同上 |
| `monoStepOrbit_p2` / `monoStepCore_p2`（单步三角） | §7；`:4270` / `:4221` | 同上 |
| 私有 `_p2`/`w16_*`/`w15_*` 助手 34 件 | §0–§8 | 传递由 MONO_p2 的 axiom 面覆盖（无 `sorryAx`） |

- own-sorry：base 13 → Work 13（**零新增、零搬运**；未消费任何仍-sorry 件）。
- statement 冻结：COVEX/COVEX2 等既有 statement 逐字未动（纯插入）。

## 4. COVEX2 / THE_SLICING / EJRCFJD 缺口（接线方案）

### 4.1 COVEX_OF_LOFA_HALF_CIRCLE（下一波主件，估 250–350 行）
已无封锁：HAFL 闭；MONO_p2 本波闭。证明骨架（全部依赖已在本波 import 面核对，standard three）：

- 记 `ρ := rhoNode1_p2 FF`，`k := V.ncard`，`n₀ := Nat.find`（`ρ^n₀ v = w`，`0<n₀<k`）。
- 枚举唯一源：`DETERMINE_FV` 给 `fv = insert (w,v) {(ρ^n v,ρ^{n+1}v) | n+1 ≤ n₀}`；
  `POINTS_IN_HAFL_CIRCLE` 给 `vPrime_p2 V fv = {ρ^n v | n ≤ n₀}`。
- EE' 公式（`EE_p2 a (ePrime_p2 (E∪{{v,w}}) fv)`）：内点 `{ρ^{n+1}v,ρ^{n-1}v}`；
  `v` 处 `{ρv,w}`；`w` 处 `{v,ρ^{n₀-1}v}`；`azimCycle` 伙伴由 `AZIM_CYCLE_TWO_POINT_SET` 取另一元。
- 内点 dart：EE'/wedge 与原扇同（`LOFA_IMP_EE_TWO_ELMS_INS_ND` + `WEDGE_IN_FAN_RHOND_IVS_RHOND`），直接取 `hcl.2`。
- 对角 dart `(v,ρv)`：`MONO_AZIM_AS_BTA_I_p2 (v0:=v, b:=ρv)` 比较 `n₀` 与 `k-1`（π 界）
  与 `i ≤ n₀`（wedge 界）；π 界末端用 `hcl.2` + `AZIM_IN_FAN_RHOND_IVS_RHOND`。
- 对角 dart `(w,v)`：`v = ρ^{k-n₀} w`、`ivs w = ρ^{k-1} w`；MONO at `w`（b:=ρw）
  + 两次 `sum4_azim_fan` 把 `azim 0 w v ·` 化为差，得 ≤ `azim 0 w v (ivs w)` ≤ π；
  非共线前提取 `hcol w ·`，`z=w` 支由 `azim_self`。
- 风险点：EE'/vPrime 的集合外延枚举、迭代加法取模（`Function.iterate_add_apply` + 周期）。

### 4.2 COVEX_OF_LOFA_HALF_CIRCLE2
`⟨COVEX …, COVEX (v:=w)(w:=v) …⟩`，`Set.pair_comm` 改写 `hsub/hHS`；~20 行。
**不要消费 HAFL2**（虽已闭，但 COVEX2 的凸性两支直接由 COVEX 得到，避免无谓依赖）。

### 4.3 THE_SLICING_INTO_2_LEMMA
statement 恰为 `COVEX2.1 ∧ COVEX2.2 ∧ SUM_INTERIOR_AGL_LEMMA` 三 conjunct ⇒ 直接装配：
`⟨COVEX2.1, COVEX2.2, SUM_INTERIOR_AGL_LEMMA …⟩`。SUM_INTERIOR 仍缺
`INTERIOR_AGL_EQ`、`INTERIOR_ANGLE_LEM_SLICING_FAN2`（两件仍 sorry，需独立波；
其余输入 `POINTS_IN_HAFL_CIRCLE`/`CONDS_IN_V_PRIME_NUM{,2}`/`CARD_V_TWO_HAFL_CIRCLE` 已闭）。

### 4.4 EJRCFJD（一旦 THE_SLICING 闭，3 行）
`hcol := PROVE_THE_SLICE_ASSUMPTION hcl hv hw hvw hsub`（已闭，standard three）
`; CVX_LO_IMP_LO hcl` `; THE_SLICING_INTO_2_LEMMA …`。

### 4.5 ROI / p2 vs p35（实测）
- `Assembly.textCapstone` 只消费已闭出口 capstone（`la6_capstone_w1..w4`）；p2 COVEX 链**无 LA6 外消费者**。
- `EJRCFJD` 下游 LA8 `EJRCFJD_p8`、LA9 `EJRCFJD_concl_p9` 是各自 `def … : Prop` + 假设消费。
- LocalConcl/Assembly p35 路线：`COVEX_OF_LOFA_HALF_CIRCLE2_p35`（条件于 `covexSandwich_p35`）、
  `EJRCFJD_W4_SKELETON_p35`（KCHMAMG/窗口/split 输入面的骨架）。
- 故 p2 链收益 = LA6 own-sorry 分步 13→11→10→9→8（COVEX、COVEX2、SUM、THE_SLICING、EJRCFJD），
  不在 Assembly 关键路径。若转向 p35：需把 MONO 移到 LA35/LA14 **共同上游**
  （LA35 不能 import LA14——与 LA6 同型环），本波 `_p2` 证明体可直接作搬运蓝本。

## 5. kit 删除面核对

- `kit.diff`：单文件单 hunk，**+1113 / −0**（`---` 头 1 行计 `-`）；`grep '^+' | grep -c sorry = 0`。
- 无既有 statement 改动（纯插入）；无 import 改动。
- base 13 条 sorry ↔ Work 13 条，一一对应；无 sorry 搬移。
- `git apply --check -p1` @ HEAD `90eec391`：PASS；
  隔离仓 apply 后与 `Work.lean` 逐字节相同，reverse 后与 `LocalAuto6.orig` 逐字节相同。

## 6. 预算自报

- 工具调用 ~72 次，墙钟 ~2h20m；并发 ≤3；全程 `nice -n 19 lake env lean` standalone，
  未用 `lake build`/auto_gate/地图仪器。无 2-strike 事故（4 个插入段均首轮 RC=0）。

## 7. 风险

1. **重复代码**：+1113 行是 LA14 §0–§6 / LA35 GATE-B private 段的孪生副本（NEEDS-dedup 已注记）；
   理想归宿是 LA6/LA14/LA35 共同上游的 `MonoAzimKit`（同时可解 p35 GATE-B 的同类环）。
2. **COVEX 工单为侦察级**，未编译；集合枚举与迭代取模是主要落地风险。
3. **HEAD 飞行**：base 已重钉 `90eec391` 并 apply-check；若 HEAD 再动，需复核 LA6 上下文与 olean。
4. **ROI**：p2 链无 Assembly 消费者（§4.5）；若优先级转向 textCapstone 债，本波资产的直接
   价值是 LA6 own-sorry 与 p35 搬运蓝本，而非主定理关键路径。
