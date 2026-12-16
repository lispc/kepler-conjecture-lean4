# DELIVERY — qitnpea-rad2-terminal-close-w1

车道 `qitnpea-rad2-terminal-close-w1`，2026-12-03。工作目录
`/tmp/qitnpea-rad2-terminal-close-w1`；快照
`~/c17_backup/lane_snapshots/qitnpea-rad2-terminal-close-w1`（**0 symlink**）。
基线 commit **`d9c1b6722`**；Lean **4.32.2**；车道 ≤1 lean（全局 guard
`orch_guard.sh`：lean≤2/3 ∧ RSS<24 GB ∧ pressure<2）；主仓 tracked **零改动**。

## 0. 结论（一句话）

rad2 半边做成 sound 终端并完成合并接线：**3,757 rad2 叶 + 513 g4 叶（已落库）
→ 4,270 叶 KD-tree cover → `h2`/`hcov` → `assembly_bank_of_cover` →
`merge_bank_QITNPEA1_1_2 : bank_QITNPEA1tmpl 1 2` → `Nli.lean` 的
`nliRestQITNPEA1_1_2` 换 proof（陈述逐字冻结），SORRIED −1（368→367）**。

（数字/审计在 §1–§6 定稿；本文件与 Evidence.md 同批交付。）

## 1. 终端类型（**fully-packed 之外的最简 sound 选择**）

* 终端 = 已落库 `QitnpeaTerm.pCheckTerm`（`QitnpeaTermSound.lean:97`）：
  packed `pRuleWith` 前向走 + `dBoxOK` + root margin
  `(pInfl wp root).toQ + m < root.v.lo.toQ`，`m = 0`。`pCheckTerm_sound` 已真证。
* **不是** new hybrid/fully-packed：rad2 DAG 只有 tag 0–5（`inv` ×1，**无 sqrt、无 atan**），
  `pRuleWith` 只在 tag 5 委托精确 `evalStep`；`pAtanJet` 常量 [-1,1] 的 fully-packed
  失真与 rad2 无关，**无需**新终端（g4 半的 hybrid `pRuleH` 与本半无关）。
* 每叶 `pCheckTerm W Cert 0 = true` 单次 `decide +kernel`。
* 桥（新文件 `QitnpeaRad2Align.f91_eq_target`，标准三）：
  `f91 x = yOfX rad2X (x 0) … (x 5) - 2`，`f91` = 共享 92 节点 DAG 的
  `FoldPS fStepPS pshapes` 根。因此 `0 < f91` ⟹ `yOfX rad2X > 2`，
  **不需要** δ>0（两侧同为 `rhoX * (deltaX*4)⁻¹ - 2`；Lean 除零为 0，等式无条件成立）。

## 2. rad2 3,757 叶（实测）

* 叶数据 = 快照 `qitnpea-rad2-fleet-w1` 的 `exact_rad2_leaves.json`（3,736 float +
  21 refined），盒/中心/宽度与该 fleet 的 `L0000..L3756` **逐字节同源**；
  92 节点 DAG 全 fleet **唯一 sha256**（`30c2cfa78b3afa8b`）⇒ 落共享 `rad2Nodes`。
* 235 模块（16 叶/模块），串行岛编（`nice -n 19 lean -o`，逐模块 guard）。
  实测见 §5 表。
* 每叶产物：`Term`（`pCheckTerm … 0 = true`，`decide +kernel`）、`TermPos`
  （`pCheckTerm_sound`，`∀x∈D, ((0:ℚ):ℝ) < f91 x`）、`Bank`
  （`∀x∈D, yOfX rad2X > 2`），另有 `Shape`（92 形状 `decide`）、
  `Hlo/Hhi/Hwlo/Hwhi`（`decide`）、`Ctx := mkCtx`。
* 确定性：235/235 模块两次生成 **sha256 逐字节一致**（`work/determinism_fleet.json`）。
* 负控/边界（`QitnpeaRad2Ctrl`）：倒置盒 → `pCheckTerm … = false`；
  假 margin（`m=1`）→ `false`；`dBoxOK = true`；`2*hminus ≤ 2.46352 ∧ √8 ≤ 2.8284272`。

## 3. exact 对照（同一叶 `L0000`）

| 终端 | 模块 | wall | CPU | max RSS | axioms |
|---|---|---:|---:|---:|---|
| packed `pCheckTerm`（本车道） | `QitnpeaRad2LeafTest`（1 叶 + bank） | 7.11 s | 4.96 s | 6.28 GB | 标准三 |
| exact `checkNLI6M`（同叶同 DAG） | `QitnpeaRad2ExactProbe` | 14.24 s | 11.88 s | 7.17 GB | 标准三 |
| exact `checkNLI6M`（锚，fleet 车道） | `ProbeR2Term` | 13.17 s | 13.36 s | 7.15 GB | 标准三 |

（均含 ~3.5 s 固定 import 成本；终端本身 packed ≈3.6 s vs exact ≈10.7 s。）

## 4. `hcov` 构造（4,270 叶 / 4,220 盒）

* 盒源：3,757 rad2 + 513 g4 = 4,270 叶（= 3,757 rad2 + 463 g4 盒，其中 50 个 g4 盒
  按已落库 tag-10 slack 分裂为 100 子叶，413 unsplit + 100 = 513）。
  与 `final_cover.json`（513）和 `exact_rad2_leaves.json`（3,757）精确一致。
* **KD-tree**（新文件 `QitnpeaTermMerge.MTree`）：`leafG4 i h`（索引进 `g4Leaves`）/
  `leafR2 lo hi bank` / `node d l r`；`okB` 逐内点检查（split 轴 `boxHi l d = boxLo r d`，
  其余坐标 `boxLo/boxHi` 相等）；`covers_point` 结构归纳；`rad2Of` = 树内 rad2 盒列表。
* 4,270 叶 KD 树（中点二分）：4,269 内点，深度 ≤20，根盒 = pilot cover root
  `coverRootLo/Hi`（Python 精确有理数复核 + Lean `decide`）。
* `rad2 := rad2Of mergeTree`（3,757，`rad2_length` decide）；
  `h2 := MTree.rad2_bank mergeTree`（树递归，叶用各自 `L<i>Bank`）；
  `hcov := MTree.covers_point mergeTree mergeTree_ok` + `stmtBox_subset_coverRoot`（已落库）。
* `merge_bank_QITNPEA1_1_2 := assembly_bank_of_cover rad2 h2 hcov`。

## 5. 实测表

### 5.1 fleet（3,757 叶 / 235 模块，串行岛编，`nice -n 19`，逐模块 guard）

* **235/235 rc=0，0 error 文件，0 失败**；
* wall **10,615 s = 2.95 h**；CPU（user+sys）**12,721.6 s = 3.53 h**（≈3.39 s/叶）；
* max RSS **7.75 GB**；平均 45.2 s/模块（竞争时 60 s，空闲时 32–40 s）；
* 两次生成逐字节一致（`work/determinism_fleet.json`，235/235 sha256 相同）。

### 5.2 合并树（`QitnpeaTermMergeTree`）

| 项 | 值 |
|---|---|
| rc / wall / CPU / max RSS | 0 / **69.39 s** / 73.9 s / **18.18 GB** |
| 树 | 4,270 叶（513 `leafG4` 索引 0..512 各一次 + 3,757 `leafR2` 各一次）/ 4,269 内点 / 深度 ≤20 |
| `okB` | 单次 `decide +kernel` 内核检查通过（接相不变量，非中点算术） |
| 根盒 | `boxLo = coverRootLo`、`boxHi = coverRootHi`（decide） |
| `rad2_length` | 3,757（decide） |

### 5.3 全量 axioms 审计（`QitnpeaRad2Audit`，7,532 探针）

| 类别 | 条数 |
|---|---:|
| 每叶 `Term`（`pCheckTerm … 0 = true`） | 3,757 |
| 每叶 `Bank`（`yOfX rad2X > 2`） | 3,757 |
| 合并/树/align/负控 | 18 |
| **标准三** `[propext, Classical.choice, Quot.sound]` | **7,530** |
| `[propext, Quot.sound]`（`hpos`） | 1 |
| `[propext]`（`C0000TermDBoxOK`） | 1 |
| **`sorryAx`** | **0** |
| **error** | **0** |

（`merge_bank_QITNPEA1_1_2`、`h2`、`hcov`、`MTree.covers_point`、`MTree.rad2_bank`、
`f91_eq_target` 全部标准三。）

### 5.4 接线（wired `Kepler/Nli/Assembly/Nli.lean` 岛编）

| 项 | 值 |
|---|---|
| rc / wall / CPU / max RSS | **0** / 91.18 s / 383.8 s / 13.20 GB |
| error | 0 |
| `#print axioms Kepler.Assembly.nliRestQITNPEA1_1_2` | **`[propext, Classical.choice, Quot.sound]`**（零 `sorryAx`） |
| 本模块 sorry 计数 | **343 → 342**（`grep -c ':= sorry'`） |
| root 面（附带证据） | `#print axioms Kepler.the_kepler_conjecture_e2e` = 585 native + 标准三 + `sorryAx`（与基线形状一致，未新增 axiom；`sorryAx` 仍是锥内其余债的聚合名） |

## 6. 接线边界

* `lean/Kepler/Nli/Assembly/Nli.lean`：+1 import
  （`Kepler.Text.TaylorCert.QitnpeaTermMergeTree`）+ 目标 theorem 的 proof 换为
  `Kepler.Text.QitnpeaTermMerge.merge_bank_QITNPEA1_1_2`；**陈述逐字冻结**
  （`theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2`）。
* 岛编 `Kepler/Nli/Assembly/Nli.lean` rc=0；`#print axioms
  Kepler.Assembly.nliRestQITNPEA1_1_2` = 标准三、零 sorryAx（§5）。
* SORRIED 368→367：本模块可行 sorry 计数 343→342（grep `:= sorry`）。

## 7. UNRESOLVED / 说明

* 落库后的主仓全量重建（235 模块 ≈3 h lean）由编排者跑；本车道提供岛编 recipe
  （`env.sh`/`build.sh`，pool = main `.lake` 的 APFS clone，0 symlink）。
* 无新 axiom/sorry/admit/native_decide；`rad2X`/`yOfX`/`bank_QITNPEA1tmpl` 未改。
* 585 native 信任基座未触碰；root 面 `#print axioms Kepler.the_kepler_conjecture_e2e`
  由编排者亲跑（本车道只跑 `Kepler.Assembly.nliRestQITNPEA1_1_2` 与 audit 探针）。
