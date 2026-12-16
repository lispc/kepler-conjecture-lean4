# DELIVERY — lane f1-upfzbzm-rewire（2026-11-03，HEAD 94191bfc）

车道目标（工单）：PA25 顶部加 `import Kepler.Text.PackingAuto19`，以 **PA19.UPFZBZM**
（真证）+ PA2 `_p2` kit 重推 `RDWKARC_concl` 装配（新名 `rdwkarcConcl_p25`），并把
`PACKING_CHAPTER_MAIN_CONCLUSION` 改接本地件。PA2 两件不退役。预期 e2e −1。

**结论：代码侧全部达成（PA25 整文件 RC=0、0 error；冻结签名逐字未动；漂移核全绿）。
但 e2e 预期须修正：按地图同法实测为 123 → 129（+6），不是 123 → 122。**
依据见 §6（含旧图校准与全 ROOT 复核）。

---

## 1. 改动文件与 LANE_FILES

- 改动文件：**仅** `lean/Kepler/Text/PackingAuto25.lean`（+170 / −1）。
- `LANE_FILES="Kepler/Text/PackingAuto25.lean"`（单文件；建议 `THM=PACKING_CHAPTER_MAIN_CONCLUSION`）。
- PA2 / PA19 / 其它文件零改动；主仓 tracked 零改动，`git status --porcelain` 空。

kit 头形（仓相对双头，`git apply --stat` 只显示仓内路径）：

```
 lean/Kepler/Text/PackingAuto25.lean | 171 +++++++++++++++++++++++++++++++++++-
 1 file changed, 170 insertions(+), 1 deletion(-)
```

三个 hunk：
1. `@@ -68,6 +68,7 @@`：`+import Kepler.Text.PackingAuto19`（在 PA18 之后、PA21 之前，import 区仅 +1 行）。
2. `@@ -12292,6 +12293,174 @@`：新块 +168 行（段注释 + 3 枚私件 + `rdwkarcConcl_p25`），插在 `OXLZLEZ` 之后、
   `PACKING_CHAPTER_MAIN_CONCLUSION` docstring 之前（助件在首个消费者之前，同一 `namespace Kepler.Text`）。
3. `@@ -12302,7 +12471,7 @@`：**唯一删除行/唯一改接行**
   `-  refine RDWKARC_concl hkc ?_ ?_` → `+  refine rdwkarcConcl_p25 hkc ?_ ?_`。
   合法性：这就是本波的改接本身；非 sorry/非陈述/非注释行，前后文（`intro` 两条 `?_` 供给）逐字未动。

`Work.lean`（$S 根）= HEAD 全文 + 上述 kit（12,735 行）；`patch -p1` 到 HEAD 副本后与
`Work.lean` **cmp 一致**；对主仓 HEAD `git apply --check` **PASS**（只读，未 apply）。

## 2. 勘线结论（与工单措辞的两处精确化）

1. **PA19.UPFZBZM 是真证**（`PackingAuto19.lean:915`），签名与 PA2 接口 `UPFZBZM_concl`
   **逐字同形**（`V hs hp hcc hT hlm`，witness `∃ G, negligibleFun0 G V ∧ fccCompatible G V`）。
   其体 = `NEGLIGIBLE_FUNC` + `FCC_COMPATABILITY_FUNC`（均真证）。上游真债（实测）=
   7 个直接 sorryAx 源：PA15 `BOUNDS_VGEN_klemma` / `CARD_MCELL_CONTAINS_POINT_klemma` /
   `MCELL_SUBSET_BALL_4` / `PACKING_BALL_BOUNDARY` / `SUM_PAIR_2_SET`、PA16 `QZYZMJC`、
   PA2 `GRUTOTI1_concl`。**注意：KIZHLTL1/2/4、SUM_GAMMAX_LMFUN_ESTIMATE、
   FINITE_MCELL_SET_LEMMA 均已实化（2026-09-30 波次），不在其债面**（见 §6 实测）。
2. **PA2 `_p2` kit 不可直接消费**：`packingTrans_p2` / `radVPair_p2` / `radVTransEq_p2` /
   `hlPairAdd_p2` / `setSumCongr_p2` / `setSumImage_p2` / `JGXZYGW_KY_p2` 全部是
   `private theorem`（Lean 4 private 名被模块 mangling，跨模块不可引用）。因此重推的
   kit 来源改为：
   - **PA19 公开真件**（标准三，直接 import 消费）：`PACKING_TRANS`、`RADV_TRANS_EQ`、
     `JGXZYGW_KY`（另有 `PACKING_SUBSET` / `SATURATED_TRANS` 未用到）；
   - **3 枚本地 `_p25` 私件**：`hlPairAdd_p25`、`setSumCongr_p25`、`setSumImage_p25`
     （PA19 未公开这三枚；证明照搬 PA2 的 `_p2` 同源体，经 PA19 公开 `RADV_TRANS_EQ`）。
3. **PackingConcl 桥**：`PackingConcl.lean:517-534` 已把 PA2 `UPFZBZM_concl` 以
   `PackingAuto19.UPFZBZM` discharge（`UPFZBZM_concl_discharged`），但 PackingConcl 不在
   ROOT 锥内；root 锥内唯一消费者就是 PA25 `PACKING_CHAPTER_MAIN_CONCLUSION`（`grep`
   全库：PA2 `RDWKARC_concl` 的 Lean 消费者只此一处）。
4. **PA25 现形**（@94191bfc，12,566 行）：`PACKING_CHAPTER_MAIN_CONCLUSION` 经 PA2
   `RDWKARC_concl` 消费接口 `UPFZBZM_concl`；PA25 自有 56 处 sorry 声明，全部保留未动。

## 3. import 无环 BFS（加 import 前必做）

- **旧闭包不含 PA19**：PA25 旧 import 闭包 65 个 `Kepler.*` 模块，BFS（注释剥离后按
  `^import` 取边）无 `Kepler.Text.PackingAuto19`。
- **不成环**：PA19 闭包 55 个 `Kepler.*` 模块（含自身；注释剥离后 BFS）中无
  `Kepler.Text.PackingAuto25`。
- **新进闭包模块恰 2 个**：`Kepler.Text.PackingAuto16`、`Kepler.Text.PackingAuto19`
  （`PackingJGXZYGW` / PA15 / PA18 等早已在旧闭包内）。
- 实测：加 import 后整文件 0 error（若存在同名重复声明，import 阶段即报错）。

## 4. 新件与证法

| 件 | 行（Work.lean） | 证法一句话 |
|---|---|---|
| `hlPairAdd_p25`（private） | 12309 | `setOfList` 二元展开 → PA19 `RADV_TRANS_EQ` 于 `(0, a, u)` + `zero_add`；即 `hl [0,a] = hl [u,a+u]`（`a ≠ 0`） |
| `setSumCongr_p25`（private） | 12322 | `by_cases Set.Finite s`，两侧 `unfold setSum` + `dif_pos/dif_neg` + `Finset.sum_congr` |
| `setSumImage_p25`（private） | 12334 | `dif_pos` 两侧 + `Set.Finite.toFinset_image` + `Finset.sum_image`（`Set.InjOn`） |
| `rdwkarcConcl_p25`（public） | 12356 | PA2 `RDWKARC_concl` 装配体逐字重推：unpack 反例 → `¬lmfunInequality`（`UPFZBZM` + `JGXZYGW_KY` 与密度上界矛盾）→ 取边和 >12 的 `u` → witness `{v | v+u ∈ V} ∩ ballAnnulus`（`PACKING_TRANS` + subset）→ annulus 和沿 `v ↦ v+u` 重编（`setSumImage_p25` / `setSumCongr_p25` / packing 分离 / `hlPairAdd_p25`）→ `linarith` |

- `rdwkarcConcl_p25` 签名与 PA2 `RDWKARC_concl` **等形逐字**（脚本比对 `MATCH: True`）。
- `PACKING_CHAPTER_MAIN_CONCLUSION` 签名逐字未动（脚本比对 `True`）；仅 `refine` 目标换名。
- 新件零 `sorry`/`admit`/`native_decide`；kit 新增行禁词 grep 零命中。

## 5. 漂移核（同文件加 import 不算行为保持变换，已全文件实测）

1. **整文件编译**：`RC=0`、**0 error**；`declaration uses \`sorry\`` **56 → 56**（零变化）。
2. **warning 谱面逐条一致**：基线与终稿各 **168 条 warning 行**，按行号映射
   （原行 ≤68 不动；69..12294 记 +1；≥12295 记 +169）**1:1 全部对上：0 条失配、0 条新增**。
   分kind：sorry 56→56 / `push_neg` deprecated 12→12 / unused simp arg 27→27 /
   unused variable 71→71 / 其它 2→2。
   （注：初稿曾用 `push_neg at hall` 引入 +1 条同类 deprecated 警告，已改为
   `push Not at hall` 归零，日志留 `work-round1-with-extra-pushneg.log` 备查。）
3. **`#print axioms` 零漂移**：16 件既有件基线/终稿逐字相同（PA25 12 件 + PA2
   `RDWKARC_concl`/`UPFZBZM_concl` + PA3 `GRHIDFA_concl` + PA21 `TSKAJXY`）；表见
   `logs/axiom-drift.txt`。新件公理面：
   - `rdwkarcConcl_p25` = `[propext, sorryAx, Classical.choice, Quot.sound]`
     （sorryAx 来自 §2 的 7 个上游真源；接口 sorry 已消失、换成真债）；
   - 3 枚私件 = `[propext, Classical.choice, Quot.sound]`（标准三）；
   - `PACKING_CHAPTER_MAIN_CONCLUSION` 公理面与基线**逐字相同**（仍含 sorryAx，来自
     PA25 自有 30 源 + 新引入的 7 源；接口源 PA2 `UPFZBZM_concl` 已不在其中）。
4. **新进闭包公开名与下游重名**：oleans 权威扫描（`env.constants` 按模块归属）——
   新模块 52 个公开声明 / 38 个短名 vs 旧闭包 6,586 / 3,330 短名，短名交集 **9 条全部是
   编译器自生成的 `_simp_1_*` / `_proof_1_*` 辅助名**；排除自生成名后 **0 重名**。
   全名重复亦不可能（import 成功、0 error）。

## 6. 地图预期（**与工单 −1 不符，实为 +6**）

方法 = 与 `lean/scripts/e2e_reach_map.lean` 同法（proof-term 常量遍历、只跟
`Kepler.*`/`_private.Kepler.*`、源 = 值里直接含 `sorryAx`）。实测四组：

| 实验 | 结果 |
|---|---|
| HEAD 全 ROOT 重跑（`import Kepler.Assembly`，现成 olean，只读） | `SORRIED 123 / AXIOMS 624 / TOTAL 2,077,226`——与库内 TSV 头版逐字一致 ⇒ **旧图对 HEAD 仍有效，仪器校准通过** |
| 旧边 `Kepler.Text.RDWKARC_concl`（PA2）子树 | **1 源**：`PackingAuto2.UPFZBZM_concl` |
| 新边 `Kepler.Text.rdwkarcConcl_p25` 子树 | **7 源**：PA15 ×5（`BOUNDS_VGEN_klemma`、`CARD_MCELL_CONTAINS_POINT_klemma`、`MCELL_SUBSET_BALL_4`、`PACKING_BALL_BOUNDARY`、`SUM_PAIR_2_SET`）+ PA16 `QZYZMJC` + PA2 `GRUTOTI1_concl` |
| 锥顶 `PACKING_CHAPTER_MAIN_CONCLUSION` 子树 | 基线 **31**（PA25 30 + PA2 1，恰与库内 TSV 的 30 行 PA25 + 1 行 PA2 对上）；改后 **37**（PA25 30 + PA15 5 + PA16 1 + PA2 1） |

⇒ **改后全图预期 = 123 − 1 + 7 = 129（+6）**。7 个新源均不在现 TSV（grep 全 0 行），
且 PA2 `UPFZBZM_concl` 是唯一出列行（PA2 `RDWKARC_concl` 无其它 Lean 消费者）。

**性质判断（供编排者决策）**：这属于地图文档已记录的「接口 shim 翻除 ⇒ 暴露真实上游」
形态（与 `JEJTVGB_p16` 翻除 +36 同类）。接口假债 `UPFZBZM_concl` 消失，换成 7 个真实
上游缺口；架构债变真债，但 **e2e 计数上升 6**，不是冻结期的 −1 收益。若必须 −1，
前置是先把这 7 源闭合（PA15 五枚 + PA16 `QZYZMJC` + PA2 `GRUTOTI1_concl`），或重新裁定
是否接受该波涨价。工单允许「只报告预期与依据」，故此处如实上报，未做任何规避。

## 7. 验收对照

| 验收项 | 结果 |
|---|---|
| PA25 整文件 RC=0、0 error | ✅（`logs/work-final-full.log`，19–20 s） |
| 新件 `rdwkarcConcl_p25` 公理面 | ⚠️ `[propext, sorryAx, Classical.choice, Quot.sound]`（工单写「标准三」——不可达：UPFZBZM 本身含 sorryAx，实测见 §2；接口 sorry 已换成 7 个真源） |
| `PACKING_CHAPTER_MAIN_CONCLUSION` 公理面 | ✅ 与基线逐字相同（`[propext, sorryAx, Classical.choice, Quot.sound]`，零漂移） |
| PA2 既有件公理面零漂移 | ✅ `RDWKARC_concl` / `UPFZBZM_concl` 逐字相同 |
| import 漂移核 | ✅ 无环；warning 168 条 1:1；16 件 axioms 零漂移；新闭包 0 重名 |
| 工作 diff 只含 import + 新件 + 改接行 | ✅ +170/−1；唯一删除 = 改接行 |
| 删除行逐条合法 | ✅ 仅 `refine RDWKARC_concl …` → `refine rdwkarcConcl_p25 …` |
| 禁词（新增行） | ✅ sorry / admit / native_decide 零命中 |
| PA2 两件不退役 | ✅ 未动 |
| 地图预期 | ⚠️ 实为 123 → 129（+6），非 122 |

## 8. 后续建议

1. **PA2 退役仍需 SF**（工单口径）：PA2 `RDWKARC_concl` 落库后成为无消费者件（可删或留），
   `UPFZBZM_concl` 同理；删除属陈述面变更，走 SF。
2. 若目标是「锥 −1」，需另立波闭 §6 的 7 个真源：
   PA15 五枚（`BOUNDS_VGEN_klemma` / `CARD_MCELL_CONTAINS_POINT_klemma` /
   `MCELL_SUBSET_BALL_4` / `PACKING_BALL_BOUNDARY` / `SUM_PAIR_2_SET`）、
   PA16 `QZYZMJC`、PA2 `GRUTOTI1_concl`。其中 4 枚 PA15 件与 GT 链相关，建议先侦察
   `GRUTOTI1_concl` 的上游（PA15 四件 + `FINITE_MCELL_SET_LEMMA` 已是真证，缺口在别处）。
3. `rdwkarcConcl_p25` 为 public（便于编排者 `#print axioms` 探针）；若落库时希望收窄，
   可改 private，但需改用内联探针。

## 9. 预算自报

- 调用：约 45 / 120；墙钟约 55 min（5 次整文件编译各 ~20 s + 探针编译 4 次 + 全 ROOT
  地图重跑约 4 min）。
- 未用 `lake`；未写仓内文件；主仓 tracked 零改动、未跟踪零文件；未触其它车道 scratch。
