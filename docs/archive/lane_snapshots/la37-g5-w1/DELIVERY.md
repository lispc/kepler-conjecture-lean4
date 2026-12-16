# la37-g5-w1 — LA37 G5 三件闭合（DELIVERY）

## 0. 一句话结论

LA37 的 G5 三件（`HKIRPEP_ALT_p37` / `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` /
`LOCAL_CONVEX_NOT_COLLINEAR_p37`）全部净证闭合，`#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`；LA37 own-sorry 6 → 3（余
SUB_LUNAR 三件），三件 statement 逐字未动；`kit.diff` 单文件
`git apply -p1` 可用（收工 HEAD `e8b5bfc6` 上 `--check` RC=0，见 Evidence）。

## 1. 闭件表

| # | 件名（LA37 base 行 / HOL 行） | 证明一句 | axioms |
|---|---|---|---|
| 1 | `HKIRPEP_ALT_p37`（832 / lunar_deform.hl:316） | LA5 净版 `HKIRPEP`（`convexLocalFan_p2`/`lunar_p2` 经本地 `la37g5_clf2` 桥 + p1/p2 命名层 rfl 进入）给出全部角度/弧结论；唯一数学增量 `i + j = ncard` 由 LA6 净版 `CARD_V_TWO_HAFL_CIRCLE` 补齐；`image → set-builder` 弧集用 `la37g5_arc_image` 改写 | 标准三 |
| 2 | `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37`（850 / :358） | 取件 1 的两条弧等式；`LOCAL_FAN_ORBIT_MAP_V` 把 `u` 写成 `ρ^[m] v`，`la37g5_iter_mod` 按周期 `i+j` 折模后三分：前弧 → `affGt{0,v}{ρv}`；`m%(i+j)=i` → `u=w` 排除；回弧 → `affGt{0,v}{ivsρv}` | 标准三 |
| 3 | `LOCAL_CONVEX_NOT_COLLINEAR_p37`（3458 / :3616） | 件 2 给 `u` 落在两锥之一，配 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`（后继）与 `LOFA_IMP_NOT_COLL_IVS`（前驱）的非共线方向，经 `PlanarityAngle.aff_gt_imp_not_collinear` 传导到 `¬Collinear {0,v,u}` | 标准三 |

公理原文（`logs/lean_axioms.log`）：

```
'Kepler.Text.HKIRPEP_ALT_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LOCAL_CONVEX_NOT_COLLINEAR_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. LA37 own-sorry base → work 逐条点名

base = `402a5d6d`（= `63530ba1` = `e8b5bfc6` 的 LocalAuto37，逐字节同；见 §5）。

| base 行 | 声明 | base | work 行 | work |
|---|---|---|---|---|
| 832（sorry 846） | `HKIRPEP_ALT_p37` | sorry | 916 | **净证（标准三）** |
| 850（sorry 855） | `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` | sorry | 953 | **净证（标准三）** |
| 1619（sorry 1629） | `SUB_LUNAR_DEFORM_LEMMA_p37` | sorry | 1765 | sorry（未动，未消费） |
| 3458（sorry 3462） | `LOCAL_CONVEX_NOT_COLLINEAR_p37` | sorry | 3607 | **净证（标准三）** |
| 3476（sorry 3487） | `MHAEYJN_CONVEX_LOCAL_FAN_p37` | sorry | 3636 | sorry（未动，未消费） |
| 3514（sorry 3515） | `MHAEYJN_p37` | sorry | 3674 | sorry（未动，未消费） |

own-sorry 计数：6 → 3（`grep -c "^  sorry$"`：base 6，work 3）。三件
证明的 axioms 恰为标准三，等价于“证明体不消费任何仍 sorry 的件”。

## 3. 新增 import 与无环论证

kit 在 LA37 顶部新增两行（原 import 顺序保留，`LocalAuto1` 仍居首）：

```
import Kepler.Text.LocalAuto6        -- CARD_V_TWO_HAFL_CIRCLE
import Kepler.Text.PlanarityAngle    -- aff_gt_imp_not_collinear
```

无环实测（`logs/import_closure.log`，脚本遍历 `lean/Kepler` 的 import DAG）：

```
Kepler.Text.LocalAuto6: closure=70 modules; contains Kepler.Text.LocalAuto37: False; contains Kepler.Text.LocalConcl: False
Kepler.Text.PlanarityAngle: closure=23 modules; contains Kepler.Text.LocalAuto37: False; contains Kepler.Text.LocalConcl: False
modules importing Kepler.Text.LocalAuto37: ['Kepler.Text.LocalAuto14', 'Kepler.Text.LocalConcl']
```

两个新 import 的传递闭包都不含 `LocalAuto37`（也不含 `LocalConcl`），无环。
LA37 的既有两个 importer（LocalAuto14 / LocalConcl）都不在新 import 闭包内。

## 4. kit 删除面逐行核对

`kit.diff` = `1 file changed, 171 insertions(+), 11 deletions(-)`。全部删除行
（`grep '^-' kit.diff | grep -v '^---'`，共 11 行）：

| # | 删除行 | 性质 |
|---|---|---|
| 1 | `file.  NEEDS: \`Local_lemmas1.CARD_V_TWO_HAFL_CIRCLE\` (still \`sorry\` in` | 过时注释（HKIRPEP_ALT docstring，已改为 PROVED 说明） |
| 2 | `LocalAuto6). -/` | 同上 |
| 3 | `  sorry` | **target 1 的 sorry** |
| 4 | （空行） | 版式（docstring 替换处的空行重排，净行数已由新增补齐） |
| 5 | `/-- HOL \`LUNAR_IMP_IN_TWO_HAFLS_PLANE\` (lunar_deform.hl:358).  NEEDS:` | 过时注释 |
| 6 | `` `HKIRPEP_ALT` + `Local_lemmas.CVX_LO_IMP_LO`. -/`` | 过时注释 |
| 7 | `  sorry` | **target 2 的 sorry** |
| 8 | `` `¬Collinear {0,v,u}` 属 own-sorry #16 的 `LOCAL_CONVEX_NOT_COLLINEAR` 链），`` | 过时注释（B9 块，已改为“由已净证 `LOCAL_CONVEX_NOT_COLLINEAR_p37` 提供”） |
| 9 | `/-- HOL \`LOCAL_CONVEX_NOT_COLLINEAR\` (lunar_deform.hl:3616).  NEEDS:` | 过时注释 |
| 10 | `` `LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` + `Local_lemmas.CVX_LO_IMP_LO`. -/`` | 过时注释 |
| 11 | `  sorry` | **target 3 的 sorry** |

即：3 条 target sorry + 7 行过时注释 + 1 空行版式，无其他删除。
statement 逐字冻结已机械核对：三件 `theorem NAME … := by` 之前的文本
base vs work 字符串相等（IDENTICAL，727/272/227 字符）。

## 5. 施工 / 环境事实

- 开工 HEAD `402a5d6d`；施工期间 LA6 卡数件落库（`63530ba1`）；收工 HEAD
  `e8b5bfc6`。`git diff --stat 402a5d6d..HEAD -- lean/Kepler/Text/LocalAuto37.lean`
  为空 → 本 lane 的 base 文件全程未被他人改动。
- 全程只在 `/tmp/la37-g5-w1/` 施工；主仓 `git status --porcelain` 为空
  （无 tracked/untracked 写入）。
- 编译方式：`nice -n 19 lake env lean /tmp/la37-g5-w1/Work.lean`（standalone，
  未用 `lake build` / auto_gate / 官方仪器）；并发 ≤ 1–2，全部 nice 19。
- 复现：把 `kit.diff` 以 `git apply -p1` 打到 HEAD 的
  `lean/Kepler/Text/LocalAuto37.lean`，所得文件 sha256 与 `Work.lean` 相同
  （`aab4bc58…97017`，见 Evidence.md）。

## 6. SUB_LUNAR 总装的剩余缺口清单（供 B11）

LA37 内仍 3 条 own-sorry（本轮范围外，未触碰）：

1. `SUB_LUNAR_DEFORM_LEMMA_p37`（work:1765；HOL lunar_deform.hl:528，GIANT）：
   `Lunar` 在钉住形变下存活。需要 HOL 528–1830 的主体 case bash；文件内
   azim/cross 迭代 kit 已齐。**G5 三件闭后，B9 注记中的“段 7b/8 两半分解”
   边界物料（`LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37` / `HKIRPEP_ALT_p37`）现已可用**
   （不再需要绕行）。
2. `MHAEYJN_CONVEX_LOCAL_FAN_p37`（work:3636；HOL :3644）：`SUB_LUNAR` +
   `XRECQNS_UPDATE` fan-transfer kit（`LOCAL_FAN_IMP_FAN`、`UNIONS_SUBSET`、
   epsilon min）。
3. `MHAEYJN_p37`（work:3674；HOL :4985）：两个 epsilon 窗口取 min + 件 1 的
   Lunar 合取；依赖 2。

外部缺口：

- canonical 名 `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`（无后缀，G4）全仓
  ABSENT；其**内容**已在两处净证：LA37 `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37`
  （`rfl`）与 LocalAuto9:1525 `_p9`（`rfl`）。→ B11 只需命名/合并决策，
  0 新数学。
- `MHAEYJN_prop_p37` 与 LocalAuto34 twin `MHAEYJN_prop_p34` 的合并点仍待
  （LocalAuto34 olean 未构建；非 LA37 内部缺口）。
- `LOCAL_FAN_CHARACTER_OF_RHO_NODE3` 不在 G5 证明链，按令未碰。

## 7. 预算自报

- 调用：约 45 次工具调用（预算 120）。
- 墙钟：21:59 → 22:15，约 16 min（预算 3 h）。
- 2-strike：0 次（无站点两轮不过）。实际只踩到 1 个工程坑（见 §8 第 2 条），
  一次修复。
- 全文件编译：`RC=0`，仅 3 条预期 `declaration uses 'sorry'` 警告；无 error。

## 8. 风险

1. **import 增量**：`LocalAuto6` / `PlanarityAngle` 进 LA37 闭包（70 / 23 模块）。
   已实测无环（§3）。若后续这两模块有人改 statement，LA37 可能需对齐；
   两者均无人本波在改（LA6 刚于 `63530ba1` 落库）。
2. **实例合成坑（已绕开）**：LA37 在 :125 有 `attribute [-instance] dartDecEq2 dartDecEq3`，
   直接 `obtain` 解构 `localFan_p2` 会触发 `dartDecEq2` vs `instDecidableEqProd`
   的合成冲突（本轮实际踩到一次，kernel invalid projection 前的报错）。
   最终桥的 `FF ⊆ dart1OfFan` 腿改走 AzimBridge 公共 `localFan_data`（经
   `LocalFan`）实现；`convexLocalFan_p2` 的构造仍走 `localFan_p2.of_LocalFan_noIso`
   （陈述层无实例参数）。后续在 LA37 内加 `localFan_p2` 桥请沿用该路径。
3. **HEAD 飞行**：base 文件在 `402a5d6d → e8b5bfc6` 全程未变（§5），kit 在收工
   HEAD 上 `git apply --check -p1` RC=0；若落库前 HEAD 再推进且有人改
   LocalAuto37，需重放 `--check`。
4. **消费面**：三件只消费净证件（LA5 `HKIRPEP`、LA6 `CARD_V_TWO_HAFL_CIRCLE`、
   AzimBridge 桥件、PlanarityAngle `aff_gt_imp_not_collinear`）；未消费
   `LOFA_IMP_LT_CARD_SET_V_ALT`（仍 sorry），未碰 LA37 其余 3 件与 LA6 其余件。
   三件 axioms 为标准三即该事实的机器证据。
5. **语义风险（低）**：件 2 的折模论证用 `i + j = ncard` 作为 `v` 的周期；
   该等式来自件 1（LA6 卡数件），若上游卡数件将来改陈述/编码，件 2、3 需复核。
