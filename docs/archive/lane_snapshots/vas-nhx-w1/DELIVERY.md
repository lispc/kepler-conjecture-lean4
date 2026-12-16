# DELIVERY — lane `vas-nhx-w1`

**目标件**：`lean/Kepler/Text/LocalAuto23.lean:524` `NEHXMWH_p23`
（HOL `scripts/local/JOTSWIX.hl:1171-1678`，508 行）
**HEAD**：`66e70eb448012ece7754d88e556c211de6a5250f`（`g482 落库 …`）
**日期**：2026-11-12
**结论**：**BLOCKED**（AGENTS §2「假桩不绕」+ §7 止损）。
**主仓 tracked 改动**：**零**（`git status --short` 空；无 `patch.diff` hunk，见 §7）。

---

## 1. 一句话结论

`NEHXMWH_p23` 的 HOL 证明核心不是「`BBprime2/BBs` 投影 + 取 registry `5541487347`」，
而是 **deformation-BBs 保持 + azim 和保持 + tau 最小化桥 + taum 单调性数值引理**；
这四件在本文件的 import 闭包里**全部缺失**，且其唯一 Lean 载体全部位于
**LocalAuto23 的下游**（`LA16/LA21/LA22/LocalConcl` → 反向 import 即环），
其中必需的 4 件仍是 `sorryAx`。因此本件在当前仓库结构下无法做出
`#print axioms = [propext, Classical.choice, Quot.sound]` 的证明。按任务书「先盘前置，
任一必需上游带 sorryAx 即判 BLOCKED 并点名」判 BLOCKED。

---

## 2. 已做的工作（机器证据见 `Evidence.md` / `logs/`）

1. **HOL 原文逐段读**：`reference/flyspeck/text_formalization/local/JOTSWIX.hl:1171-1678`
   与 `lean/scripts/local/JOTSWIX.hl:1171-1678` 逐行对照，抽出 20 个被 `INTRO_TAC/MP_TAC`
   的 HOL 依赖（见 `Evidence.md` §4 表）。
2. **基线岛编**（未改一行）：`nice -n 19 lake env lean Kepler/Text/LocalAuto23.lean`
   → **EXIT=0 / 0 error / 24 `declaration uses \`sorry\`` / 91 warning 行**
   （24 sorry + 63 unused simp arg + 2 never-executed tactic + 2 norm_num）。
   日志：`logs/baseline_compile.log`。
3. **前置探针（stale-olean 纪律：全部用 `.lake/build/lib/lean` 里的新 olean，
   `lake env lean` 单文件，不传 `LEAN_PATH`）**：
   - `logs/probe_la21.log`：LA21 kit 8 件；
   - `logs/probe_la22.log`：LA22 数值/registry kit + 本文件 7 件；
   - `logs/probe_registry.log`：**registry `5541487347` 的取法已实测通过**
     （`h "5541487347" (by simp [mainNonlinearTerminalV11Ids_t11])`，
     且 `get_main_nonlinear "5541487347" = mainEstimate_5541487347` 为 `rfl`）；
   - olean 新鲜度：LA21 olean 02:41 > 源 02:40；LA22 olean Nov6 17:40 > 源 17:03；
     LA23 olean Nov6 12:39 > 源 Nov3 05:56；LA18 olean > 源。全部命中当前源。
4. **import DAG 分析**（`logs/import_dag.log`）：算出 LA23 闭包 66 模块，
   并证明 LA14/LA16/LA18/LA21/LA22/LocalConcl/LA25 **全部**在 LA23 下游
   （最短路：`LA21→LA16→LA23`、`LA22→LA23`、`LocalConcl→LA23`、`LA25→LA23`、
   `LA14→LA35→LA23`、`LA18→LA27→LA24→LA23`）⇒ 新增 import 必成环，playbook §1
   「零新 import」也无法满足。
5. **反「vacuity 捷径」核查**：先用二维角隙不等式证明「4 点共面 + 环带 + 四边 ≤ cstab +
   ≥2 边 ≤ 2h0 + 两对角 > cstab」不可满足，但 3-D 数值优化给出**显式满足点**
   （`logs/quad_witness_3d.log`：半径 2.063/2.52/2.52/2.103，边
   2.1926/2.0485/2.4885/2.8883，对角 3.3320/3.4107，全部约束命中，penalty = 0）。
   ⇒ 距离/半径假设**可满足**，不能靠「从假设推出 False」薅一个空洞证明；
   本件必须走真实的 deformation + tau 最小化论证。

---

## 3. 阻塞清单（逐件具名，`#print axioms` 实测）

### 3.1 本文件内、HOL 证明直接需要的两件（均为 `sorry`，且任务书禁止触碰）

| 件 | 位置 | 实测 | 在 HOL 证明中的角色 |
|---|---|---|---|
| `ab4_assumption_reduction_p23` | LA23:434 | `[propext, sorryAx, Classical.choice, Quot.sound]` | 给 `deformation_BBs_ALT` 供 `ha/hb`（HOL JOTSWIX.hl:1348-1365） |
| `deform_azim_sum_p23` | LA23:502 | 同上 | azim 和保持（HOL 两处 `INTRO_TAC deform_azim_sum`，hl:1368/:1414） |

消费它们即把 `sorryAx` 带进 `NEHXMWH_p23`，验收点直接失败；而在本车道内重证它们
不在任务范围（任务书：「不要碰 … `deform_azim_sum_p23` 等其它 sorry」）。

### 3.2 必需但**不可 import** 的 `sorryAx` 上游（都在 LA23 下游）

| 件 | 位置 | 实测 |
|---|---|---|
| `LEMMA_1834976363_p22` | `LocalAuto22.lean:2261` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `xrr_simple_lower_bound_p22` | `LocalAuto22.lean:1283` | 带 `sorryAx` |
| `xrr_simple_upper_bound_p22` | `LocalAuto22.lean:1289` | 带 `sorryAx` |
| `LOCAL_FAN_AZIM_POS_p22` | `LocalAuto22.lean:1505` | 带 `sorryAx` |
| `MMs_minimize_tau_fun_p21` | `LocalAuto21.lean:2380` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `azim_assumption_reduction_p21` | `LocalAuto21.lean:2192` | 带 `sorryAx` |
| `a_assumption_reduction_p21` / `b_assumption_reduction_p21` | `LocalAuto21.lean:2149/:2170` | 带 `sorryAx` |
| `WNWSHJT_ALT_p21` | `LocalAuto21.lean:2248` | 带 `sorryAx` |

### 3.3 已经**真证**、但同样不可 import 的必需 kit

| 件 | 位置 | 实测 |
|---|---|---|
| `deform_simplex_edge_exists_p21` | `LocalAuto21.lean:603` | 标准三 |
| `deformation_BBs_ALT_p21` | `LocalAuto21.lean:2029` | 标准三 |
| `tau3_taum_nonplanar_p21` | `LocalAuto21.lean:2395` | 标准三 |
| `interior_angle1_azim_scs_p21` | `LocalAuto21.lean:1780` | 标准三 |
| `BBs_inj_p21` | `LocalAuto21.lean:1758` | 标准三 |
| `scs_lb_2_p22` | `LocalAuto22.lean:1583` | 标准三 |

这六件是「离本件最近的现成路」，但 import 它们 = 三处环（`LA21→LA16→LA23` 等），
复制进 LA23 = 新增孪生（playbook §2.3 明令禁止，且 6 件合计 >1000 行）。

### 3.4 本文件闭包内**确实没有**的数学内容

- `Deformation` 的**存在性**生产器（闭包里只有 `LocalAuto1:129` 的定义，无构造引理）；
- `deform_azim_sum` 型 azim 和保持（全树仅 LA23 的 sorry 桩）；
- `taum` 对 y4 的单调性/下降（全树仅 LA22 `LEMMA_1834976363_p22`，sorry）；
- tau 最小化 → azim 和不等式的桥（全树仅 LA21 `MMs_minimize_tau_fun_p21`，sorry）；
- `tau3_azim` / `taum_sym2` / `epsilon_hept` / `NONPLANAR_OPEN` / `AZIM_COND_FOR_COPLANAR`
  （分别在 LA21/LA38/LA18/LA14/LA18，全部下游）。
- 闭包内**有**的：`sum3_azim_fan`/`sum4_azim_fan`（TopologyFan:1137/:1105）、
  `cross_dot_fully_surrounded_fan`（Planarity:2860）、
  `notcoplanar_imp_notcollinear_fan`（PlanarityNotCut:2298）、`rho_rho_fun`（LA1）。
  这些只够做外围簿记，不够核心。

### 3.5 registry 条目不是阻塞点（但也不够）

`h "5541487347" (by simp [mainNonlinearTerminalV11Ids_t11]) : mainEstimate_5541487347`
已实测可用且零 axiom 债（`logs/probe_registry.log`）。但它只是
`taum > 0.103` 的**下界**；HOL 证明要的是
`LEMMA_1834976363` 给出的「区间内存在 y4' 使 taum 严格下降」，
两者方向不同，闭包内没有任何 taum↔azim/dist 桥可以把它用上。

---

## 4. 为什么不是「重证上游」而是 BLOCKED（止损判断）

按 AGENTS §7（单件 >~450 行或 3 轮结构性卡死即止损）与 §1（证书农场/重型数值不作）：

- HOL 508 行，Lean 侧需先落地 **4 类新基础设施**（deformation 存在性、BBs 保持、
  azim 和保持、taum 单调性）再拼装；按本仓既往单件密度（`LocalAuto21` 的
  `deformation_BBs_p21` 单件 ~120 行、`deform_simplex_edge_exists` 族 ~190 行），
  光 3.3 的 6 件搬入就 >1000 行；
- 其中 `LEMMA_1834976363` 是 **非线性实数不等式**（`taum`、`sol0`、`ups_x`、`xrr`），
  属 AGENTS §1/§4 明令不做的证书农场/重型数值；
- 3.2 的 4 件本身是 `sorry` giant，重证它们等于把本车道扩成 4 条车道。

因此本车道在预算内（≤120 调用 / ≤3h / 单件 ~450 行）只能给出**阻塞判定**，
不做「绕桩凑证」。

---

## 5. 解封路径（给编排者，按代价排序）

1. **先落 `LEMMA_1834976363`（+ `xrr_simple_lower/upper_bound`、`LOCAL_FAN_AZIM_POS`）**
   到 LA22 并把 LA22 的 sorry 清零 —— 这是唯一「数值硬核」，落地后本件才有数值输入。
2. **落 `MMs_minimize_tau_fun` / `azim_assumption_reduction`（LA21）** —— tau 最小化桥。
3. **解决 import DAG**：deformation/azim kit 需要出现在 LA23 **上游**。
   现状下 LA16→LA23、LA21→LA16，故须把 kit 从 `LocalAuto21.lean` 拆到新的
   `LocalAuto21Kit` 式（或更低的）模块并让 LA23 import；这属于编排级的结构调整，
   不是车道能单方面做的（playbook §1「零新 import 为默认」+ 环证明）。
4. 以上齐备后，本件才能按 HOL 1171-1678 顺序拼装（预计 300-450 行 Lean）。

---

## 6. 交付物清单

```
~/c17_backup/lane_snapshots/vas-nhx-w1/
  DELIVERY.md            (本文件)
  Evidence.md            (机器证据 + HOL→Lean 依赖表 + 命令原文)
  patch.diff             (0 字节：本车道零 tracked 改动)
  logs/baseline_compile.log
  logs/probe_la21.log
  logs/probe_la22.log
  logs/probe_registry.log
  logs/import_dag.log
  logs/quad_witness_3d.log
  logs/probe_la21.lean / probe_la22.lean / probe_registry.lean   (探针源，可复跑)
```

---

## 7. 删除面 / 零改动声明

- `git -C lean diff --stat` → 空；`git status --short` → 空。
- 未改陈述、签名、docstring；未新增 `axiom`/`sorry`/`admit`/`native_decide`；
  未删任何 `sorry`（本件仍 `sorry`，`#print axioms` 仍为含 `sorryAx` 的基线）。
- `patch.diff` 为 **0 字节**（本车道零 tracked 改动）。实测：
  - `git apply --check patch.diff` → **rc=128**，
    `error: No valid patches in input (allow with "--allow-empty")`；
  - `git apply --check --allow-empty patch.diff` → **rc=0**（可复现判空）；
  - `git apply --stat patch.diff` → 空；`git diff --stat` → 空。
  BLOCKED 车道的预期形态，不是漏交；无需 apply。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；只跑 `nice -n 19 lake env lean`
  单文件（并发 1），均在主仓只读路径下执行，`.lake` 未写入（`lake env lean` 不带 `-o`）。

---

## 8. 预算

调用 ~58 / 120；墙钟 ~1h10m / 3h；LC 行数 0 / ~450。
