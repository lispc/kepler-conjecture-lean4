# DELIVERY — PA10 `LEFT_ACTION_LIST_PROPERTIES` 波（2026-10-23）

任务：移植 HOL `LEFT_ACTION_LIST_PROPERTIES`（marchal2.hl:4460，S₃ 作用下 ω₂/ω₃/`mxi`
在三点胞 circumaxis 投影的不变性）到 PackingAuto10，并闭合 `RVFXZBU` i=3 与
`YNHYJIT` i=2/i=3 三个 sorry 支。

**结论：全部完成。** `lake build Kepler.Text.PackingAuto10` 0 error 自然退出；
`#print axioms` 三件 = 标准三 `[propext, Classical.choice, Quot.sound]`（无
sorryAx）；文件级 sorry 字样 8 → 5（3 条 bare sorry 全消费，余 5 处为既有
docstring 记账文字）。

## 1. 件清单（全部新增，`p10la_*` 前缀私有 + 1 个 public 收官件）

位于 PA10 行 384-978 新区块（"The S₃ left-action kit"），在 `RVFXZBU` 之前：

| 件 | 行 | 来源 |
|---|---|---|
| `p10la_symm_lt3` | 408 | PA12 `p12_symm_lt3` 同文改名 |
| `p10la_permutes_four` | 417 | PA12 `p12_permutes_four` |
| `p10la_leftActionList_four_explicit` | 436 | PA12 同名件 |
| `p10la_getD_symm_mem` | 445 | PA12 `p12_getD_symm_mem` |
| `p10la_setOfList_trunc2_leftAction` | 454 | PA12 同名件 |
| `p10la_hull_pair` | 502 | PA12 同名件 |
| `p10la_affDim_bis_pair` | 516 | PA12 同名件 |
| `p10la_inters_bis_pair` | 528 | PA12 同名件 |
| `p10la_range_coe` | 548 | PA12 同名件 |
| `p10la_affDim_voronoiList_pair` | 556 | PA12 同名件；其 `p12_YIFVQDV_lemma` 依赖**换接 PA7 公共件 `YIFVQDV_lemma_aff_dim`**（陈述逐字相同，PA10 已 import PA7） |
| `p10la_norm_sq_dot` | 598 | PA12 同名件 |
| `p10la_dist_eq_of_mem` | 606 | PA12 同名件 |
| `p10la_seg_dist_eq` | 612 | PA12 同名件（等距沿线段传播，机械计算） |
| `p10la_barV_three_leftAction` | 665 | PA12 同名件（barV V 3 持久性；四长度支 + `RADV_MONO` + `AFF_DIM_VORONOI_CLOSED` + pair-维数） |
| `p10la_omega_dist_eq` | 797 | PA12 同名件（ω 点对胞内点等距——"genuine geometry bite" 的等距核心） |
| `p10la_omega2_eq_circumcenter` | 812 | PA12 同名件（`XNHPWAB1` PA7 公共件） |
| `p10la_mxi_leftAction` | 829 | PA12 同名件（pointwise-epsilon 论证） |
| `p10la_omega3_eq_of_set` | 862 | **本波新写**（ω₃ 只读全表胞 + ω₂ 查询点；比 PA12 的 `p12_omega3_eq` 路线省掉 `VORONOI_LIST_3_SINGLETON_EXPLICIT`——该件是 PA12 公共件，PA10 不可 import） |
| **`LEFT_ACTION_LIST_PROPERTIES`**（public 收官件） | 888 | 陈述照 PA12/HOL 逐前提：`(hpack) (hsat) (hbar : barV V 3 ul) (h1 : hl (truncateSimplex 2 ul) < √2) (h2 : √2 ≤ hl ul) (hperm : permutes p (Icc 0 2)) (hfix : ∀ j ≥ 3, p j = j) (hxl : xl = leftActionList p ul) → barV V 3 xl ∧ ω₂ xl = ω₂ ul ∧ ω₃ xl = ω₃ ul ∧ mxi xl = mxi ul` |

## 2. 消费闭合（3 支，纯追加 + 消费删除；删除的 12 行 = 3×(支 banner + sorry + 2 行 NEEDS)）

- `RVFXZBU` i=3（旧 :488 sorry）：按 `mcell3` 的 regime 条件 by_cases——假则两侧胞均 ∅，
  真则用 `LEFT_ACTION_LIST_PROPERTIES` 迁移 truncation 点集、`mxi` 与 `hl`。
- `YNHYJIT` i=2（旧 :604 sorry）：p 为恒等或 {0,1}-对换；barV 持久性走 `voronoiList`
  同集同构（对换前缀集 = ul 前缀集）+ 既有 `{0,1}`-swap kit 三件（`omegaListN{1,2,3}_swap_p10`）。
- `YNHYJIT` i=3（旧 :608 sorry）：恰为 `LEFT_ACTION_LIST_PROPERTIES` regime，消费其
  barV + ω₂/ω₃ 三分量。

## 3. 三分类（按 playbook）

- **a已证（本波闭合）**：`LEFT_ACTION_LIST_PROPERTIES`（public）、`RVFXZBU` 全件、
  `YNHYJIT` 全件。
- **b机械（本波落地的机制件）**：上表 17 个 `p10la_*` 私有件（其中 PA12 同文 16 个 +
  新写 omega3 congr 1 个）。
- **未立任何 sorry**；无 admit/native_decide。

## 4. 陈述问题（只记录不修，SF 通道）

1. **PA10:1006 既有 docstring 陈旧**（"case i = 3 remains sorry"）：RVFXZBU 的总
   docstring 的 Proof status 段仍写 i=3 未闭合。按"既有行不动"纪律未改，合并期随
   PA12 退役清理一并修订。
2. **PA12.LEFT_ACTION_LIST_PROPERTIES 与本件并存**：PA12:2870 的同陈述件（陈述逐字
   相同、内部私有件 `p12_*` 与本波 `p10la_*` 同构）。合并期应退役 PA12 件、换接 PA10
   public 件（PA12 import PA10，无环）；PA14 若同时 import PA10/PA12 需注意
   `Kepler.Text.LEFT_ACTION_LIST_PROPERTIES` 二义，引用时须限定模块或先退役 PA12 件。
3. **hsat 在 public 件中未用**（linter 警告 PA10:889）：HOL 陈述要求 `saturated V`，
   逐前提保真故保留；PA12 同件同样未用。非错误。

## 5. 给 PA14 `QZKSYKG1` i=3 波的消费接口（下一波）

PA14 import PA10（现成）。**不需要任何搬迁**，直接消费：

```lean
-- 1) 主件（陈述即接口）：
have h := LEFT_ACTION_LIST_PROPERTIES (V := V) (p := pl) hpack hsat hbar
  h1 h2 hperm hfix rfl
-- 产出：barV V 3 (leftActionList pl ul) ∧ ω₂ 不变 ∧ ω₃ 不变 ∧ mxi 不变

-- 2) 若只需单分量（PA14:965 支形），亦可照 PA10:1080-1114 的 mcell3-regime
--    by_cases 范式直接内联消费；
-- 3) 私有件 p10la_* 不可跨文件引用；PA14 只走 public 主件即可
--    （QZKSYKG1 i=3 支与 RVFXZBU i=3 同形：mcell3 条件分叉 + mxi/集迁移）。
```

## 6. 验收记录

- 工作区 `/tmp/p4pI`（克隆主仓 + `git checkout -- .`；lane 文件 HEAD md5
  `fe137d26de791abe1ec0a16e49b6536f`、1,275 行、8 处 sorry 字样，核对通过后动手）。
- 编译：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
  Kepler.Text.PackingAuto10` → `Build completed successfully (8694 jobs)`，0 error。
- `#print axioms`：三件均 `[propext, Classical.choice, Quot.sound]`。
- diff：+744 / -12；新增行 0 处 sorry/admit/native_decide；-12 行恰为三个被消费支的
  banner+sorry+NEEDS；其余既有行一字未动。
- lane 文件终态：2,007 行，md5 `043095345313e98723ee6a6e96f813fa`，sorry 字样 5（均为
  docstring 记账）。
