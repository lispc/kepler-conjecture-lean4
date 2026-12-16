# DELIVERY — `pa22-poly-defix`（W0–W2）

车道目标：把 `PackingAuto22.lean` 定义层 **7 个假桩**接到树内真件，让
#4/#5/#7/#8 从 FALSE-AS-STATED 转真并重证（`fcdjdot` 柱③ 的唯一通路）。

基线：HEAD `17d1df89`（= 工单 `b07a1722` + 一笔仅动 `docs/archive` 的归档；
`git diff b07a1722 17d1df89 -- lean/Kepler/Text/PackingAuto22.lean` 为空）。
`lake env lean` 实测 **RC=0 / 0 error / 13 条 `declaration uses sorry`**。

## 1. 7 个假桩 → 真件

| 假桩（改前） | 改后接线 |
|---|---|
| `hypermap1OfFanxP22`（空 hypermap） | `Fan.hypermapOfFan x V E hfan`（+`hfan` 见证） |
| `dFanP22` | `(hypermap1OfFanxP22 … hfan).darts` |
| `d1FanP22 = ∅` | `Fan.dart1OfFan V E`（HOL `d1_fan` 的 contracted 投影） |
| `eFanP22 = id` | `Fan.eFanPair V E`（`(v,w) ↦ (w,v)`） |
| `verticesP22 = ∅` | `Set.extremePoints ℝ p` |
| `edgesP22 = ∅` | `Polytope.edges p`（+ 新桥 `edgesP22_eq_edgesP7`） |
| `dartsetLeadsIntoFanP22 = ∅` | `dartsetLeadsIntoFan x V E f` |
| `topologicalComponentYfanP22 = True` | `U ∈ Fan.topologicalComponentYfan x V E` |

另：`Dart3` 从 `V3×V3×V3` 改为 fan 章真实的 contracted pair `V3×V3`
（`fan_defs.hl:128`），`pr2/pr3 = .1/.2`（`conforming.hl:2249` `pr23`）。

新增两条 import（改前闭包 65 个模块里没有，实测）：
`Kepler.Text.PolyAuto7`、`Kepler.Text.ConformingAuto23`（无环，实测）。

## 2. 重证清单（全部 `#print axioms` = 标准三）

- **#4 `BIJ_FACET_HYPERFACE`**：`BIJ_TRANS`（`AMHFNXP_BIJ` ∘ `BIJ_SYM WBLARHH_BIJ`）。
- **#5 `POLYHEDRON_CONFORMING_FAN`**：`POLYHEDRON_FAN` + `POLYTOPE_FAN80` +
  `CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON` → `PIIJBJK`。
- **#6 `EDGE_PAIR_pr23`**：`eFanPair` 换位，陈述未改。
- **#7 `HYPERFACE_EXISTS`**：`WBLARHH_BIJ` 的 `∃!` 形式。
- 新增 **`WBLARHH_BIJ`**（`polyhedron.hl:3180`，PolyAuto7 未移植，侦察估 ~12 行；
  本次 ~35 行）。
- 顺带真证原先「假真空」通过的 6 条：`POLYHEDRON_D1_D`、`POLYHEDRON_PLAIN`、
  `POLYHEDRON_NODE_3`（`SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN` + `BSXAQBQ`）、
  `POLYHEDRON_TGJISOK`（`Hypermap.darts_card_le` + `WGVWSKE` + `GGRLKHP`）、
  `EDGE_pr23`、`INJ_EDGES_FACE_pr23`（`SRPRNPL` + `SIMPLE_FACE_EDGE_INJ`）。
- 删除改后为假的私有 `p22_faceSet_stub`。

## 3. sorry 净变化

`declaration uses sorry` **13 → 10**（`DF_SORRY_NET=-3`）：
−4（#4/#5/#6/#7 真证）+1（`BIJ_EDGES_DART_FACE` 转真后缺未移植件）。

## 4. 接线后仍为假 / 未证（需 SF？不需要）

- **`BIJ_EDGES_DART_FACE`**（:5178）与 **#8 `BIJ_DART_POLYEDGE`**（:5301）：
  陈述接线后**为真**，但 HOL 证明依赖 `Cfyxfty.CFYXFTY0/1`
  （`edges f1 = {{pr2 e, pr3 e} | e ∈ f}`，全树未移植）→ 保留 `sorry`。
  **不是假陈述，不需要 SF**；下一波补 `CFYXFTY0/1`（约 60–80 行）即可闭 #8。
- `vol_solid_triangle_ortho`（#3）不在本波范围，`volSolidTriangleP22 := 0`
  未动 → 若要做，仍须 SF 或 DEF-FIX（侦察判 FALSE）。

## 5. 柱③ 还差什么（一句话更新）

柱③ 的定义层通路已打通且 #4/#5/#6/#7 转标准三；还差 **#8 的
`CFYXFTY0/1` 移植**（~60–80 行）、#9（~60）、#14（~50）、#10（~400）、
#13（~30），以及 `XULJEPR` 侧 `_797` 支线的 NOT-RELATED 结论不变。

## 6. 产物

- `patch.diff`（`git apply --check` OK；含 PA22 + 新章程两文件）
- `gate-PackingAuto22.md`（DEF-FIX 章程；§2.1 围栏 = patch 的 PA22 段正文，
  无 `---`/`+++`/`diff --git`）
- `Evidence.md`（实测日志、axioms、闸复算、限制）
- `logs/`（baseline / 迭代 / final / axioms / import 闭包）

## 7. 闸自测

`auto_gate.sh` 需 `git diff HEAD`，按 AGENTS §3 未在主仓跑；等价复算：
围栏 625 行与 patch PA22 正文**逐行相同**，删除 101 / 新增 412 全部命中，
禁用头 0 行，锚齐全，净 sorry **-3**（`Evidence.md` §6）。
