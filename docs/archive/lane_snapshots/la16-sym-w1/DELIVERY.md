# la16-sym-w1 — `SCS_GENERIC_SYM_0_p16` (LA16 E 类) 交付

- 车道：`la16-sym-w1`
- 基线：HEAD `e6491fa6bc6c2a2b9072202410c036f5ec7111c0`
- 日期：2026-11-05
- 结论：**DONE** —— `SCS_GENERIC_SYM_0_p16` 真证关闭，无 `axiom`/`sorry`/`admit`/`native_decide`，陈述未改。`CQAOQLR_p16` 按令未动。

## 1. 变更范围

- 只改 `lean/Kepler/Text/LocalAuto16.lean`（主仓 tracked 文件未动，`git status` 干净；全部编辑在 `/tmp/la16-sym-w1/LocalAuto16.lean`）。
- 文件：1652 → 1861 行（净 **+209**）；`patch.diff` 为 **+220 / −11**。
- 新增块：**LA16:1413–1626（214 行）**
  - kit 段 **1413–1570**（158 行：section 注释 + 5 个 negation/集合私有件 + `affsignNegPt_p16` + `affGeNeg_p16`/`affLtNeg_p16` + 2 个索引私有件）；
  - `SCS_GENERIC_SYM_0` docstring **1571–1577**，声明 **1578–1580**，证明 **1581–1626**（整件 56 行）。
- 附带状态散文更新（非陈述）：header 82–92（去掉 "NEEDS the Xwitccn / In_sym_0 symmetry kit"，补 w17 记录）、coverage note 1815–1817（26→27，sorried 2→1）、新增 w17 axiom audit 1859–1861。
- 陈述切片：`awk` 抽取 `theorem ... := by` 三行，baseline vs patched `cmp` **完全一致**，md5 均为 `152250581a553531359d449c8e85c492`。

## 2. 行号表

| 项 | 位置（patched） |
|---|---|
| kit section header | 1413 |
| `negInjSym_p16` / `element2Neg_p16` / `reflNeg_p16` / `interNeg_p16` / `vec0Neg_p16` | 1425 / 1429 / 1434 / 1439 / 1452 |
| `affsignNegPt_p16`（sign-generic core） | 1463 |
| `affGeNeg_p16` / `affLtNeg_p16` | 1499 / 1520 |
| `periodicZero_p16` / `oppEdgeIndex_p16` | 1542 / 1550 |
| `SCS_GENERIC_SYM_0_p16` doc / decl / proof | 1571 / 1578 / 1581–1626 |
| 剩余 own-sorry = `CQAOQLR_p16` | 1806–1807（`sorry` 在 1807） |

## 3. axioms

- `#print axioms SCS_GENERIC_SYM_0_p16` → **`[propext, choice, Quot.sound]`**（标准三，无 `sorryAx`）。
- 全文件 26 条 `#print axioms` 输出**全部**为标准三（见 `logs/axioms_per_item.log`）。

## 4. LA16 own-sorry before/after（两个口径）

| 口径 | before（HEAD） | after（patch） |
|---|---|---|
| `lake env lean` 的 `declaration uses 'sorry'` 警告 | **2**（1418、1601） | **1**（1806） |
| 文本 `^  sorry` 计数 | **2** | **1** |

> 说明：任务书写的"应恰 2 条"是基线预期；E 关闭后正确 post-state 是恰 1 条（仅 `CQAOQLR_p16`）。基线整文件编译日志与 patched 整文件编译日志均在 `logs/`。

## 5. 侦察结论

### 复用件（未重造）

- **LA16 内**：`ELEMENT1_SYM_0_p16`（LA16:1410）直接用作 `{-u} = (fun x => -x) '' {u}`，省掉一个 singleton 私有件。
- **LocalAuto1**（经 import）：`Generic`、`Periodic`、`scsGeneric`、`BBsV39`、`isScsV39`；`Per` 周期性只用到 `BBsV39` 的第二合取，`periodicMod`（LA12）**未消费**。
- **Mathlib**：`Set.image_insert_eq`、`Set.image_singleton`、`Set.image_union`、`Set.finite_image_iff`、`Finset.sum_image`、`neg_inj`、`Set.pair_comm`。

### 明确未消费（避坑记录）

- LocalAuto13 的 `_p13` 对称套件：LA16 并不 import LocalAuto13；更关键的是其
  - `AFF_GE_VEC0_SYM_0_p13`（LocalAuto13:1402）与 `AFF_LT_VEC0_SYM_0_p13`（LocalAuto13:1414）**仍是 `sorry`**（带 `sorryAx`），按铁律不得消费。
  - `OPP_IMAGE_V_EQ_NEG_p13`(925) / `OPP_IMAGE_E_EQ_NEG_p13`(933) / `ELEMENT2_SYM_0_p13`(430) / `REFL_SYM_0_p13`(486) / `INTER_SYM_0_p13`(578) 虽已证，但引入它们需要给 LA16 增加 import，不如本地 40 行私有件干净。
- FanBaseKit 的 `affGeNegPtFb` / `affGeNegFb`（FanBaseKit:1699/1733）**全部 `private`**，跨模块不可达；仅借鉴其证明路线，本波改写为 sign-generic 单件 `affsignNegPt_p16`，一次覆盖 `aff_ge` 与 `aff_lt`。
- **不 BLOCKED**：E 不依赖 LA22/LA27 的任何 still-sorry 上游（`BBsV39`/`isScsV39`/`Generic` 均为 LA1 已闭定义）。

### 证明路线（相对 HOL 的收紧）

HOL 用 `OPP_IMAGE_V_EQ_NEG` + `OPP_IMAGE_E_EQ_NEG` 两条 **range 等式**，再 `IMAGE_E_SYM_0` 反查。本波只需**成员形式**：给定 `{v',w} ∈ E'` 取出其原像 `i` 后，证 `{-v',-w} = {v(k-(i%k+1)), v(k-((i+1)%k+1))} ∈ E`，即"对边仍是边" `oppEdgeIndex_p16`（对 `i%k+1 = k` 与否分两支，用 `Periodic` 的 `v k = v 0`）。这省掉了 HOL 中 range 等式的满射方向与 `IMAGE_E_SYM_0`。收口仍是 `interNeg_p16` + `reflNeg_p16`（`-(A)∩-(B) = -(A∩B)` 与对合）。

## 6. `CQAOQLR_p16` 前置状态（实测 `#print axioms`）

| 件 | axioms |
|---|---|
| `TFITSKCv1_p27` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `TFITSKC_p27` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `TFITSKC_concl`（LocalAuto1） | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| `SCS_DIAG_A_LE_DIST_p27` | `[propext, Classical.choice, Quot.sound]` |
| `SCS_DIAG_2_p27` | `[propext, Classical.choice, Quot.sound]` |

→ `TFITSKC` 三件仍带 `sorryAx`，`CQAOQLR_p16` 依旧被堵死，等 TFITSKC 波落地后再派（本波按令未动）。

## 7. 验证方法与注意事项

- 验证命令（唯一使用）：`cd <repo>/lean && nice -n 19 lake env lean /tmp/la16-sym-w1/LocalAuto16.lean`
  - **RC=0**，0 error；warning 集与基线逐条相同（`push_neg` 弃用 ×2、一个 unused simp 参数），仅 sorry 警告 2→1。
- 未跑 `lake build`、`scripts/auto_gate.sh`、地图仪器（按铁律）。
- **注意（重要）**：`.lake/build` 里的 `LocalAuto16.olean` 仍是打补丁前的旧版，所以此刻 `import Kepler.Text.LocalAuto16` 得到的 `SCS_GENERIC_SYM_0_p16` 仍会显示 `sorryAx`（见 `logs/tfitskc_axioms.log` 最后一行）。判定以**独立整文件编译**的输出为准；编排者重建 olean 后该现象消失。
- `patch.diff` 已用 `patch -p1 --dry-run` 在基线副本上校验可干净应用。

## 8. 产物清单

- `patch.diff`（相对 `e6491fa6`，只含 `lean/Kepler/Text/LocalAuto16.lean`）
- `logs/baseline_full_compile.log`（基线：RC=0，sorry 警告恰 2 条 @1418/1601）
- `logs/patched_full_compile.log`（打补丁：RC=0，sorry 警告恰 1 条 @1806）
- `logs/axioms_per_item.log`（26 条 `#print axioms`，全标准三）
- `logs/statement_cmp.log`（陈述切片 cmp + md5 + sorry 两口径）
- `logs/tfitskc_axioms.log`（`TFITSKC*` 实测；含 stale olean 说明）
- `logs/LA16_baseline.lean.txt` / `logs/LA16_patched.lean.txt`（整文件快照，便于复核）
