# la6-hafl-bridge-w1 — DELIVERY

车道：`la6-hafl-bridge-w1`（LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN` 桥/组装）
仓库：`~/repos/kepler-conjecture-lean4`
Base：`HEAD = 91d9b029951bac0535c44f41145bb94872c421d3`
（工作树另有 la3-w2 在飞的 `M lean/Kepler/Text/LocalAuto3.lean`，0 sorry；
LA3/LA10 的 olean 即由该工作树源码构建，见 Evidence）
收工复核：HEAD 未推进；`git apply --check` 通过（Evidence/apply_check.txt）。

---

## 一句话结论

**HAFL 未闭，但已被精确归约为唯一残差 `dih2k_p2 HS' fv.ncard`**
（= LA10 `DIH_K_HYP_E_PRIME` + 切片 HYP 超图的 `Simple`）。
p2↔p3↔p10 三层编码在本项目里是**逐字 defeq**（`rfl`/`Iff.rfl`，无需模拟桥）；
已交付**编译验证**的组装定理 `HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih`
（`axioms = [propext, Classical.choice, Quot.sound]`），把 HAFL 的其余
全部步骤（增广扇、切片扇、切片载体、面局部化）消化掉。

---

## 1. import 图与无环论证

直接 import（`grep '^import'`）：

```
LA2  -> Polytope, Fan, TopologyFan, PackingAuto2/3/5/20, Mathlib
LA3  -> Polytope, Fan, TopologyFan, PackingAuto5, Mathlib
LA6  -> ConicCapVolume, LocalAuto2, LocalAuto3, LocalAuto5, Polytope, Fan, Mathlib
LA10 -> LocalAuto3, Polytope, Fan, Mathlib
LA35 -> Polytope, LocalAuto1, LocalAuto3, LocalAuto4, LocalAuto23, PackingAuto2, Mathlib
```

传递闭包（脚本，Evidence/import_graph.txt）：

```
LA10 ↛ LA6   (size 53)
LA2  ↛ LA6   (size 68)
LA3  ↛ LA6   (size 52)
LA35 ↛ LA6   (size 85)
```

**结论：LA6 → LA10 可行且无环**（LA10 只依赖 LA3，二者同在 LA6 的既有
导入里）。LA6 与 LA10 的声明名零重叠（151 vs 67，脚本核对），新 import
不会引入歧义。**LA35 不可用**：`LocalAuto35.olean` 不存在，`lake env lean`
导入即报 `object file ... does not exist`；且 LA35 的 HAFL 链以
`faceCycleParam_p35` 为前提，而 LA6 的冻结语句没有该前提，复用反而增加
接口。

---

## 2. p2 ↔ p3 对比结果（逐件）

方法：`#check @` + 在 scratch 里用 `rfl`/`Iff.rfl` 逐条编译
（Evidence/defeq_probe.txt，全部 EXIT 0、无诊断）。

| 件 | 结论 | 依据 |
|---|---|---|
| `azimCycle_p2` vs `_p3` | **defeq** | 已落库 `AzimBridge.lean:1111` (`rfl`) |
| `ivsAzimCycle_p2` vs `_p3` | **defeq** | `AzimBridge:1115` (`rfl`) |
| `EE_p2` vs `_p3` | **defeq** | `AzimBridge:1119` (`rfl`) |
| `ordPairs_p2` vs `_p3` | **defeq** | `AzimBridge:1122` (`rfl`) |
| `selfPairs_p2` vs `_p3` | **defeq** | `AzimBridge:1126` (`rfl`) |
| `dartsOfHyp_p2` vs `_p3` | **defeq** | `AzimBridge:1130` (`rfl`) |
| `eeOfHyp_p2` vs `_p3` | **defeq** | `AzimBridge:1133` (`rfl`) |
| `nnOfHyp_p2` vs `_p3` | **defeq** | `AzimBridge:1137` (`rfl`) |
| `ffOfHyp_p2` vs `_p3` | **defeq** | `AzimBridge:1141` (`rfl`) |
| `hasOrders_p2` vs `_p3` | **defeq** | `AzimBridge:1145` (`Iff.rfl`) |
| `dih2k_p2` vs `_p3` | **defeq** | `AzimBridge:1149` (`Iff.rfl`) |
| `localFan_p2` vs `_p3` | **defeq** | `AzimBridge:1226` (`Iff.rfl`) |
| `HYP_p2` vs `_p3` | **defeq**（本 lane 新增） | `kit/HaflBridge.lean` (`rfl`) |
| `vPrime_p2` vs `_p3` | **defeq**（新增） | 同上 (`rfl`) |
| `ePrime_p2` vs `_p3` | **defeq**（新增） | 同上 (`rfl`) |
| `azimInFan_p2` vs `_p3` | **defeq**（新增） | 同上 (`rfl`) |
| `wedgeInFanGt_p2` vs `_p3` | **defeq**（新增） | 同上 (`rfl`)；`wedge` 与 `Kepler.Geom.wedge` 同常量 |
| `wedgeInFanGe_p2` vs `_p3` | **defeq**（新增） | 同上 (`rfl`) |
| `convexLocalFan_p2` vs `_p3` | **defeq**（新增） | 同上 (`Iff.rfl`) |
| `generic_p2` vs `_p3` | **defeq**（新增） | 同上 (`Iff.rfl`) |
| `circular_p2` vs `_p3` | **defeq**（新增） | 同上 (`Iff.rfl`) |
| inlined `cyclic_set` vs `cyclicSet_p3` | **defeq**（新增） | 同上 (`Iff.rfl`) |
| `IsHyp_p2` ↔ `IsHypOn_p10` | **defeq**（新增） | 同上 (`Iff.rfl`)；LA10 的谓词就是同一 body 的 `_p3` 版 |
| `IsHyp_p2` ↔ p3 四合一展开 | **defeq**（新增） | 同上 (`Iff.rfl`) |

**无「需桥」或「不可桥」项。** 唯一不存在的 p3 对偶是
`solLocal/rhoFun/tauFun`（LA3 未定义，HAFL 不用）；`lunar_p2` 与
`lunar_p3` 参数形状不同（`v w V E` vs `d V E`），亦与 HAFL 无关。

因此桥件为「公版桥 = `rfl`」，标准三（`axioms` 干净）。

---

## 3. 已闭件 / 已交付件

### 3.1 `kit/HaflBridge.lean`（编译通过，EXIT 0）

新增模块，补齐 `AzimBridge` §8 未覆盖的 p2↔p3/p10 词汇桥（上表「新增」
各行 + `IsHypOn_p10_of_IsHyp_p2` / `IsHyp_p2_of_IsHypOn_p10` 两个方向
transducer），共 14 条声明，全部 `rfl`/`Iff.rfl`。

### 3.2 `HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih`（组装定理，编译通过）

已按 `kit/LocalAuto6_HAFL.patch` 打进 LA6 的副本并在 `lake env lean` 下
整文件编译通过（4040 行 + 72 行新增，仅原有 sorry 警告）。

```lean
theorem HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih
    (h : localFan_p2 V E FF) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hcol : ...) (hsub : ...)
    (HS : Hypermap (V3 × V3)) (hHS : IsHyp_p2 0 V (E ∪ {{v, w}}) HS)
    (hfv : fv = HS.face (v, rhoNode1_p2 FF v))
    (hdihFor : ∀ HS', IsHyp_p2 0 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) HS'
      → dih2k_p2 HS' fv.ncard) :
    localFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv
```

证明消费：`PROVE_SLICING_FAN`（LA6:1924，已闭）、
`IMP_FAN_V_PRIME_E_PRIME`（LA3:2247，工作树已闭）、
`HYP_LEMMA`（LA3，工作树已闭）、
`LOCALIZE_PRESERVE_FACE`（LA10:722，已闭）；
`#print axioms` = `[propext, Classical.choice, Quot.sound]`
（Evidence/axioms.log）。

**未闭**：`HAFL_CIRCLE_FORM_LOCAL_FAN` / `HAFL2_*`（LA6:2795/2806）的冻结
`sorry` 原样保留——按纪律未新增/搬移 sorry，未消费仍 sorry 的
`DIH_K_HYP_E_PRIME`。

---

## 4. HAFL 剩余工单（详见 `kit/HAFL_RESIDUAL.md`）

唯一残差：`hdihFor : ∀ HS', IsHyp_p2 0 (vPrime V fv) (ePrime E' fv) HS' → dih2k_p2 HS' fv.ncard`。
它由两件组成：

1. **R1 切片 HYP 超图 `Simple`**（几何残差，HOL `local_lemmas1.hl:3160+` 的大
   subgoal）。目标语句、可用件（`DETERMINE_FV`/`DETERMINE_FV2` LA6:2613/3159、
   `POINTS_IN_HAFL_CIRCLE` LA6:2904、`LOOP_SET_DETER_FIRTS_ELMS` LA5:5687、
   `IN_NODE_IMP_FIRST_EQ` LA3:2083、`X_IN_HYP_ORBITS` LA3:349、
   `FACE_NODE_EDGE_ORBIT_INVERSE` LA10:392）与 5 步骨架已写入工单；
   **估计 250–400 行**，难点是把 `DETERMINE_FV` 内部的 `n₀ < V.ncard` 暴露成
   引理，以及切片 dart 二分 `darts = fv ∪ nodeMap '' fv`。
2. **R2 `DIH_K_HYP_E_PRIME`**（LA10:1481，`sorry`，la10-w3 在攻）：输入逐字
   齐备（`hsimp := R1`、`hcard := LOFA_HYP_UNION_CARD_GT2` LA6:2078 已闭），
   估计 200–400 行。
3. **R3 接线约 5 行**（工单给出代码骨架与 `hd` 供体的 3 行改法）。

---

## 5. kit 删除面核对

`kit/LocalAuto6_HAFL.patch`（unified diff 文件 89 行）：

- **删除行：0 / 新增 72 行**（`git apply --stat`）。仅新增：
  - `import Kepler.Text.LocalAuto10`（1 行）；
  - `HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih` 组装定理（含 docstring，71 行），
    插在 `CARD_IS_LEAST_CYCLE` 之后、冻结语句 `HAFL_CIRCLE_FORM_LOCAL_FAN`
    之前。
- 冻结语句 `HAFL_CIRCLE_FORM_LOCAL_FAN` / `HAFL2` 逐字未动（`sorry` 仍保留）。
- 无新 sorry；未触碰任何 `_p2`/`_p3` 定义。
- 全文件编译：`EXIT 0`，仅原有 sorry 警告（行号整体后移 72）。
- `git apply --check`：OK（HEAD 91d9b029，LA6 未被其他 lane 修改）。

---

## 6. 预算自报

- 工具调用：约 45 次（含并行批）。
- 墙钟：约 25 分钟（03:53–04:14）。
- 并发：始终 ≤ 1 个 lean 进程（未用满 ≤3 配额）；全部 `nice -n 19 lake env lean`。
- 未触发 2-strike（R1 未做实体尝试，按纪律转设计）。

---

## 7. 风险

1. **LA3 依赖是工作树态而非 commit 态**：HEAD 的 `LocalAuto3.lean` 仍有 5 个
   sorry（`IDENTIFY_AZIM_CYCLE`/`ELMS_OF_HYPERMAP_HYP`/`IMP_FAN_V_PRIME_E_PRIME`
   等在工作树已被 la3-w2 闭合，olean 干净）。若在 la3-w2 落库前应用本 kit，
   编译虽过但会经 `sorryAx` 污染。**必须先 la3-w2 落库**。
2. `DIH_K_HYP_E_PRIME` 仍 `sorry`：本 lane 未消费（纪律），HAFL 只能以
   `hdihFor` 显式前提组装。
3. `hdihFor` 的「uniform in `HS'`」形状依赖 `DIH_K_HYP_E_PRIME` 对任意
   `IsHyp` 载体成立（该定理的 `H2` 是任意的，成立）。
4. HEAD 推进会改变 LA6 行号/上下文；patch 以 91d9b029 为基，收工 apply-check
   通过，但落库前需重跑 `git apply --check`。
5. LA35 的 p35 链（`HAFL_HALF_CIRCLE_SLICED_p35` 等）**不可复用**（无 olean +
   以 `faceCycleParam_p35` 为前提）；若上级希望走 LA35 路线，需要单独排
   LA35 全文件编译预算（41k 行，禁 `lake build` 下不现实）。
6. R1 的估计基于 HOL 证明体量与 Lean 已有件的匹配度，未做原型编译；若
   `DETERMINE_FV` 的 `n₀` 暴露困难，可能上浮至 500 行。

---

## 8. 产物清单

```
~/c17_backup/lane_snapshots/la6-hafl-bridge-w1/
  DELIVERY.md                        (本文件)
  kit/HaflBridge.lean                (新模块，编译通过)
  kit/LocalAuto6_HAFL.patch          (LA6 唯一改动，apply-check OK)
  kit/LocalAuto6_HAFL_assembly.lean  (待插入块的单文件视图)
  kit/HAFL_RESIDUAL.md               (R1/R2/R3 工单)
  Work/BridgeTest.lean               (p2↔p3 defeq 探针)
  Work/BridgeProbe2.lean             (扩展探针)
  Work/HaflAssembly.lean             (组装定理独立模块版，编译通过)
  Work/AxiomsProbe.lean, Work/Ax2.lean
  Evidence/import_graph.txt          (import 闭包/无环/olean/命名冲突)
  Evidence/defeq_probe.txt           (逐条 defeq 结果)
  Evidence/axioms.log                (组装件与依赖件的 #print axioms)
  Evidence/apply_check.txt           (git apply --check 结果)
  logs/patch_compile.log             (patch 后 LA6 整文件编译日志)
```
