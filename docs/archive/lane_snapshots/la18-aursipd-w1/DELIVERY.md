# DELIVERY — lane la18-aursipd-w1

## 1. 一句话结论

`AURSIPD_p18` 已在工作副本中**真证闭环**：陈述逐字未变，`#print axioms` 恰为
`[propext, Classical.choice, Quot.sound]`，整个 `LocalAuto18.lean` standalone
`lake env lean` 通过（exit 0，0 error）。LA18 own-sorry 由 **12 → 11**。

## 2. 证明路线（与 HOL 的差异）

主文件：`lean/Kepler/Text/LocalAuto18.lean`（基线 `f64b3987`）。
新增位置：helper 1942–2057，`AURSIPD_p18` 定理体 2059–2364（Section D 前）。

1. **装配**：`v ∈ MMsV39 s` 展开得到 `BBsV39` 与 `taustar < 0`（结构投影，
   非新边）；`BBS_IMP_CONVEX_LOCAL_FAN` 同法取其 `ConvexLocalFan` 支；再用
   `localFan_p2.of_LocalFan_noIso` 落到 `localFan_p2`。
2. **角度-方位角**：`DETER_RHO_NODE`、`ITER_CARD_MINUS1_EQ_IVS_RN1` 给出
   `rhoNode1 = v (i+1)`、`ivs = v (i+k-1)`，于是
   `interiorAngle1 0 FF (v i) = azim 0 (v i) (v (i+1)) (v (i+k-1))`；
   strata 条件正好把该角变为 `π`。
3. **总角上界**：`SUM_AZIM_EQ_ANGLE_LE4_FUN_p18`（`ff ≡ 1`, `p = 0`）把顶点角和
   化为 `setSum FF azimInFan`；`azimInFan_p18 = azimInFan`（本车道桥，
   `EE_elim` + `AZIM_CYCLE_EQ_SIGMA_FAN_ALT`）后代入
   `solLocal E FF = 2π + Σ(azimInFan − π)`，得
   `Σ angle_i = (k−2)π + solLocal < (k−1)π`（`JKQEWGV1_p23`：`solLocal < π`）。
4. **基数三分**：令 `S = {i < k | scsIsStr}`，`T = {i < k | ¬scsIsStr}`。
   反设 `|S| ≥ k−2`：
   - `|S| = k`：`Σ ≥ kπ > (k−1)π`，与上界矛盾；
   - `|S| = k−1`：`Σ ≥ (k−1)π`，同样矛盾；
   - `|S| = k−2`：`T = {p,q}`，其余每个 `t` 的内角都是 `π`。新证 **arc 引理**
     （`la18au_arc_mem`，强归纳）：一段 `azim = π` 的连续顶点链条全部落在
     `affineSpan {0, v a, v (a+1)}`。对 `p→q` 与 `q→p+k` 两段分别应用，
     两平面都含非共线三元组 `{0, v p, v q}`（泛性），故全体顶点与 `0` 共面，
     即 `Coplanar ({0} ∪ Set.range v)`，与 `FEKTYIY_p27` 矛盾。
   因此 `|S| ≤ k−3`，即 `3 + |S| ≤ k`。

与 HOL（AURSIPD.hl:218–1850）相比：核心案例划分与 `solLocal` 上界相同；HOL 的
双例外支用长双重归纳直接证 `coplanar({0} ∪ IMAGE v)`，本证改成
`coplanar_in_affine_hull_p14` + 两个弧平面的仿射包包含关系（共享非共线三元组
`{0,v p,v q}`），并用 `FEKTYIY_p27` 收矛盾；求和部分用 `solLocal` 定义直接算，
不走 HOL 的 `SUM_DELETE` 路线。全程无 `axiom`/`sorry`/`admit`/`native_decide`，
未改陈述，未删除任何 sorry（仅替换本件的 `sorry`）。

## 3. 闭件表

| 闭件 | 文件位置（工作副本） | 证明规模 | axioms |
|---|---|---|---|
| `AURSIPD_p18` | `lean/Kepler/Text/LocalAuto18.lean:2059` | 定理体约 306 行 + helper 约 116 行（diff：+422/−5） | `[propext, Classical.choice, Quot.sound]` |

## 4. LA18 own-sorry before/after（两个口径）

| 口径 | before（`f64b3987`） | after（工作副本） |
|---|---|---|
| `grep -cE '^\s+sorry\s*$'` | 12 | 11 |
| Lean 编译 `declaration uses 'sorry'` 警告数 | 12 | 11 |

- before 行号：425, 434, 473, 496, 518, 540, 551, 1380, 1429, 1443, 1465, **1944**；
- after 行号：425, 434, 473, 496, 518, 540, 551, 1380, 1429, 1443, 1465
  （1944 的 `AURSIPD_p18` 已消除；其余 11 个未动）。
- Section B（IUNBUIG 塔）的 11 个保持原状；Section A（WJSCPRO）与 Section D
  （CNICGSF）无 own-sorry 行。

## 5. 验证证据

| 项 | 结果 | 日志 |
|---|---|---|
| 整文件编译（新） | exit 0，0 error | `logs/compile_final.log` |
| 整文件编译（基线副本） | exit 0（对照） | `logs/baseline_compile.log` |
| `#print axioms Kepler.Text.AURSIPD_p18` | `[propext, Classical.choice, Quot.sound]` | `logs/evidence_axioms.log` |
| 上游 `BBS_IMP_CONVEX_LOCAL_FAN_p34` | 标准三（直测） | `logs/upstream_axioms_direct.log` |
| 上游 `MMS_IMP_BBS_p28` | 标准三（直测） | `logs/upstream_axioms_direct.log` |
| 锥内 17 条前置 | 全部标准三 | `logs/upstream_axioms_cone.log` |
| 陈述切片 `cmp`（orig vs new） | 逐字相同 | `logs/statement_cmp.txt` |
| `patch.diff` 应用校验 | `git apply --check` 通过；应用后与工作副本 `cmp` 相同 | 本文件 §6 |

## 6. 产物

- `patch.diff`：相对 `f64b3987`，仅 `lean/Kepler/Text/LocalAuto18.lean`
  （1 file changed, 422 insertions(+), 5 deletions(-)）。已用
  `git apply --check` 验证，应用后与 `LocalAuto18.lean` 逐字一致（复核于 12:2x，删除仅 header 行 + 旧 sorry/DISCHARGES 注释 4 行）。
- `DEPS.md`：逐条上游 + 实测 axioms。
- `logs/`：`compile_final.log`、`baseline_compile.log`、`evidence_axioms.log`、
  `upstream_axioms_direct.log`、`upstream_axioms_cone.log`、
  `sorry_before_after.txt`、`statement_cmp.txt`、`compile1.log`（首个通过日志）。
- 参考副本：`LocalAuto18.lean`（工作副本成品）、`Work.lean`（独立复现的
  `AURSIPD_p18_work`）、`EvidenceCheck.lean`（成品 + `#print axioms`）。

## 7. 纪律说明

- 主仓 tracked 文件未改；全部编辑在 `/tmp/la18-aursipd-w1/`。
- 未跑 `lake build` / `scripts/auto_gate.sh` / 地图仪器；只用 `lake env lean`
  且 `nice -n 19`，并发未超过 3。
- 未新增 import；LA34 因与 LA18 成环不可 import，LA28 不在锥内——两者均只按
  定义投影在证明内展开，未引用任何仍-sorry 声明。
