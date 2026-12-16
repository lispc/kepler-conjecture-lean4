# AJRIPQN B2 车道（RVFXZBU i=3 + YNHYJIT i=3）— DELIVERY

日期：2026-10-22
克隆：`/tmp/p4ajr2`（源 = 主仓 HEAD `e63d7dab`；起点 PA12 md5 `4674279c69612855ca563624ced18ade`、PA14 md5 `ecd01e367886c2f6ff96bfa1b5f93bdc`、PA17 md5 `c6c50f7cb7b5c243be189b98ae0d72bb`；已跑 `fix_pkg_origins`，未重跑 rsync，未动 `.lake` 之外的东西）
交付物：PA14 新公开定理 `RVFXZBU_p14`、`ynhyjit_i3_p14`（+ 10 个私件）；PA17 `hRV` 改接（1 行代码 + 1 行 docstring）

## 0. 结论

- **两定理全证，零 sorry（新增区）**：`lake build Kepler.Text.PackingAuto14` 成功（8696 jobs，green 墙钟 14.0s，含 lake 启动；lean 自身报 11s）。
- **PA17 改接生效**：`p17_ajripqn_of_tailfix` 的 `hRV` 实参已从 PA10 `RVFXZBU` 切到 PA14 `RVFXZBU_p14`；`lake build Kepler.Text.PackingAuto17` 成功（8698 jobs，墙钟 6.5s）。
- **收口**：`lake build Kepler.Text.PackingConcl` 成功（8715 jobs，墙钟 178.3s）。
- **零 sorry / 零新 axiom / 无 native_decide / 无 admit**（新增 341 行逐行 grep：sorry=0, native_decide=0, `axiom` 声明=0, admit=0）。
- **探针**：`RVFXZBU_p14`、`ynhyjit_i3_p14` 均为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`；`AJRIPQN` 仍含 `sorryAx`（上游其他件未清，如实记录，不宣称全清）。
- **md5 三处一致**：
  - PA14 `7c6964eddf7d5d4d83bf0e94717d83cc`
    - 主仓 `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto14.lean`
    - 快照 `~/c17_backup/lane_snapshots/ajr2/PA14.lean`
    - clone `/tmp/p4ajr2/lean/Kepler/Text/PackingAuto14.lean`
  - PA17 `ddb476d19de6040109b9c02b2b5517d0`
    - 主仓 `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto17.lean`
    - 快照 `~/c17_backup/lane_snapshots/ajr2/PA17.lean`
    - clone `/tmp/p4ajr2/lean/Kepler/Text/PackingAuto17.lean`
- 快照：PA14 green 后 `PA14.lean`；PA17 green 后 `PA17.lean`。PA14 为纯插入（diff 中无既有行被删/改），PA17 只有两行变化。
- 未 git / 未 gate / 未 commit。构建串行单发，未传 `-j/-K`；开工/收尾内存空闲 80%/79%。

## 1. 陈述与处方逐字对照

任务书处方（冻结形）与落库形逐 token 相同（仅补证明体；binder 名、前提顺序、结论均未动）：

```lean
theorem RVFXZBU_p14 {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul
```

```lean
theorem ynhyjit_i3_p14 {V : Set V3} {ul vl : List V3} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j
```

落库位置：PA14:1102（`RVFXZBU_p14`）、PA14:1207（`ynhyjit_i3_p14`）。未删前提、未加前提；`h2` 在 `ynhyjit_i3_p14` 中未消费（B1 同样不消费），按冻结形保留。`RVFXZBU_p14` 的 `∀ j, i ≤ j → p j = j` 保持无类型标注的处方形。

## 2. PA17 一行 diff（实际 2 行：代码 + docstring）

```diff
@@ -846,7 +846,7 @@
     hQ2
     (fun w k p hbw hk4 hperm hfix =>
-      RVFXZBU ((upTo4KyLemma_p17 k).1 hk4) hs hp hbw hperm hfix)
+      RVFXZBU_p14 ((upTo4KyLemma_p17 k).1 hk4) hs hp hbw hperm hfix)
     (fun w t k hk4 hbw hbt hreq hdim hne =>
       DDZUPHJ V w t k hs hp hk4 hbw hbt hreq hdim hne)
@@ -864,7 +864,7 @@
 - `hQ1` := `QZKSYKG1` (PA14; statement as-is),
-- `hRV` := `RVFXZBU` (PA10; statement as-is),
+- `hRV` := `RVFXZBU_p14` (PA14; B2 landing, statement as-is),
 - `hDD` := `DDZUPHJ` (PA13; statement as-is),
```

实参顺序/类型与 PA10 `RVFXZBU` 完全一致（`hi`、`hs`、`hp`、`hbw`、`hperm`、`hfix`），所以是一行替换。已核对 PA17 中 `RVFXZBU` 的调用点只有这一处；其余 docstring 提及处按要求未动。

## 3. 证明路线

新增全部在 PA14，私件前缀 `p14_`；PA14 已 import PA12，PA12 已 import PA10，无环。PA10 原文件未改（保持 off-path orphan）。

### 3.1 私件（PA14:694-892）

| 私件 | 作用 |
|---|---|
| `p14_eqRefl_of_fix` (:703) | `p 0 = 0` + `∀ j ≥ 1, p j = j` ⇒ `p = refl`（i=0/1） |
| `p14_leftActionList_refl` (:711) | `leftActionList refl ul = ul` |
| `p14_permutes_lt` (:720) | `permutes p (Icc 0 (i-1))` + `hfix` ⇒ `permutes p {j | j < i}`（用 `Nat.le_sub_one_of_lt`，不对 `i-1` 用 omega） |
| `p14_permutes_four` (:743) | PA12 `p12_permutes_four` 的 `p14_` 副本：`Icc 0 2` + `hfix ≥3` ⇒ 在 `{0,1,2,3}` 上封闭 |
| `p14_setOfList_leftActionList` (:764) | `ul.length = i` 时 `setOfList (leftActionList p ul) = setOfList ul`（走公共 `SET_OF_LIST_LEFT_ACTION_LIST`） |
| `p14_symm_lt3` / `p14_leftActionList_four_explicit` / `p14_getD_symm_mem` / `p14_setOfList_trunc2_leftAction` (:772-:798) | PA12 `SET_OF_LIST_TRUN2_LEFT_ACTION_LIST2` 链的 `p14_` 副本：`setOfList (truncateSimplex 2 (leftActionList p ul)) = {u0,u1,u2}` |
| `p14_mcell2_swap` (:850) | `mcell 2 V [u1,u0,u2,u3] = mcell 2 V [u0,u1,u2,u3]`；两个分支都处理 |

PA10 私件（`mem_iff_getD_p10`/`p_lt_i_iff_p10`/`psymm_lt_i_p10`/`setOfList_leftActionList_fix_p10`）没有整段照抄：改用公共 `SET_OF_LIST_LEFT_ACTION_LIST` + `p14_permutes_lt`，等价且更短；`p12_setOfList_trunc2_leftAction` 是 PA12 private，不能跨文件用，故按 §0' 体例复制并改名。

### 3.2 `RVFXZBU_p14`

按 `hi` 的五个 `rfl` 分支：

- **i = 0**：`hfix : ∀ j, 0 ≤ j → p j = j` 直接给 `p = refl`；`rw [p14_leftActionList_refl]`。
- **i = 1**：`hperm 0` 把 `p 0` 钉在 `Icc 0 0`，配 `hfix` 得 `p = refl`。
- **i = 2**：`p 0 = 0 ∨ p 0 = 1`（`hperm 0`）。固定 0 时 `p 1 = 1`（`p` 单射），用 `p14_leftActionList_refl01`；交换 0/1 时 `p 1 = 0`，用 `p14_leftActionList_swap01` 得 `leftActionList p ul = [u1,u0,u2,u3]`，再交 `p14_mcell2_swap`。
- **i = 3**（本车道核心）：`MCELL_EXPLICIT` 把两边展开成 `mcell3`；点集不变由 `p14_setOfList_trunc2_leftAction`（trunc2）与 `p14_permutes_four` + `SET_OF_LIST_LEFT_ACTION_LIST`（整表）给出，于是 `hl` 的两条分支条件在置换下不变。`by_cases`：
  - 条件真：两边都走 `convexHull` 分支；调 B1 公共件 `LEFT_ACTION_LIST_PROPERTIES`（PA12:2857，探针 clean）取 `mxi` 不变性，再 `rw [hsetTr2, hmxi]` 收口；
  - 条件假：两边都是 `∅`（`if_neg`）。
- **i = 4**：`mcell 4` 分派到 `mcell4`；`setOfList` 不变（`p14_setOfList_leftActionList`，`i = 4`）⇒ `hl` 不变 ⇒ 两边 `convexHull` 相同。

### 3.3 `ynhyjit_i3_p14`

`subst hvl` 后直接投影 B1 的合取：`barV` = 第一项、`ω₂` = 第二项、`ω₃` = 第三项；`∀ j, 2 ≤ j → j ≤ 3` 用 `interval_cases` 分成 `j=2,3`。`h2` 按冻结形保留但不消费（与 B1 一致）。

## 4. 探针全文

```
$ lake env lean /tmp/ajr2_probe4.lean
'Kepler.Text.RVFXZBU_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ynhyjit_i3_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AJRIPQN' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
rc=0
```

B1 依赖探针（PA12，供核对）：

```
$ lake env lean /tmp/ajr2_probe2.lean
'Kepler.Text.LEFT_ACTION_LIST_PROPERTIES' depends on axioms: [propext, Classical.choice, Quot.sound]
rc=0
```

结论：两新件均无 `sorryAx`。`AJRIPQN` 仍有 `sorryAx`，来源是上游其他未清件（至少 `SLTSTLO2`、`DDZUPHJ`、`QZKSYKG1`、`QZKSYKG2`、`MCELL_2_PROPERTIES_lemma1`、`measurableSet_affGe_wedge_p10` 及其支撑叶），本批不宣称 AJRIPQN 全清。

## 5. 构建日志尾（jobs / rc / 墙钟）

- PA14（首轮有编译错误，修正后 green；日志尾）：

```
⚠ [8696/8696] Built Kepler.Text.PackingAuto14 (11s)
warning: Kepler/Text/PackingAuto14.lean:911:16: declaration uses `sorry`      -- 既有 ynhyjit_p14 i=3
warning: Kepler/Text/PackingAuto14.lean:1243:8: declaration uses `sorry`      -- 既有 QZKSYKG1
warning: Kepler/Text/PackingAuto14.lean:1286:8: declaration uses `sorry`      -- 既有 QZKSYKG2
Build completed successfully (8696 jobs).
real 14.00
```

- PA17：

```
Build completed successfully (8698 jobs).
real 6.51
```

- PackingConcl：

```
Build completed successfully (8715 jobs).
real 178.27
```

（三处均未传 `-j/-K`；`real` 为 `/usr/bin/time -p` 墙钟。PA14 的 8696/8698/8715 jobs 是 lake 报的目标计数，包含依赖重放。）

## 6. 新雷区 #210-#219

- **#210** `p14_permutes_lt` 里不要直接对 `i - 1` 用 `omega`：`omega` 把 `i-1` 当不透明项，`i = 0` 时截断减法无法与 `i` 建立联系，会给出假反例。用 `Nat.le_sub_one_of_lt` / `Nat.sub_one_lt` 显式桥接。
- **#211** `p14_setOfList_leftActionList` 的隐式 `i` 由 `hlen : ul.length = i` 推断；在 i=3 分支传 `hlen : [u0..u3].length = 4` 会要求 `permutes p (Icc 0 (4-1))`，而 hperm 是 `Icc 0 (3-1)`，类型不匹配。i=3 的整表点集要用 `p14_permutes_four` + `SET_OF_LIST_LEFT_ACTION_LIST`（先升级到 `{0,1,2,3}` 的 bijection），不要复用按长度参数化的版本。
- **#212** `hperm : permutes p (Icc 0 2)` 不是 `permutes p (Icc 0 3)`；整表 `setOfList` 不变必须补 `p 3 = 3`（来自 `hfix`）。`SET_OF_LIST_LEFT_ACTION_LIST` 要的是 `{j | j < ul.length}`，不是 `Icc`，两个形式不要混用。
- **#213** `mcell3` 的 `hl (truncateSimplex 2 ·)` 不变性必须走 `p14_setOfList_trunc2_leftAction`；不要尝试用“整表点集不变”直接推 trunc2（`truncateSimplex` 与 `leftActionList` 不交换），也不要把 i=3 的 trunc2 论证与 i=4 的整表论证混写。
- **#214** B1 `LEFT_ACTION_LIST_PROPERTIES` 是 PA12 公共件，探针 clean；PA14 消费它无环（PA14→PA12→PA10）。但 PA12 的 `p12_setOfList_trunc2_leftAction` 等仍是 private，跨文件必须复制并改 `p14_` 名，不能直接调用。
- **#215** `p14_mcell2_swap` 必须处理 `mcell2` 的两个 if 分支：分支条件假时两边都是 `∅`。不要用 `MCELL2_PERMUTE_01` 绕（它需要 `¬nullSet (mcell2 V ul)`，而分支条件真并不保证非空）。
- **#216** `mcell2` 交换的 `rw` 顺序：先 `simp only [mcell2]` 做 zeta，再重写 `hdV`，再 `rw [if_pos hcond', if_pos hcond, hhl1, hmxi, hw3, Set.inter_comm ...]`。`Set.inter_comm` 的 `rconeGe` 参数要写全（含同一个 `a = hl (truncateSimplex 1 ...)/√2`），否则两侧 `let a` 不同一。
- **#217** `subst hul` 后 `hbar` 的类型会被改写成显式四元表，继续把它当 `barV V 3 ul` 用即可；不要在 subst 后再 `rw [hul] at hbar`（会找不到 `ul`）。
- **#218** i=0 分支 `hfix : ∀ j, 0 ≤ j → p j = j` 已覆盖所有 j，`p = refl` 可直接由 `Equiv.ext` 得到；不要再去枚举 `Icc 0 (0-1)`（`0-1` 的截断减法只会添乱）。
- **#219** PA17 调用点实参序是 `hi hs hp hbar hperm hfix`；B1 的实参序是 `hpack hsat`（反的），复制/改接时极易把 `hs`/`hp` 对调。本批 `RVFXZBU_p14` 与 PA10 `RVFXZBU` 同序，改接只改名字。

## 7. B7 交接（DDZUPHJ 支撑链）

B2 完成后，AJRIPQN 的 `hRV` 已不再经过 PA10 `RVFXZBU` 的 i=3 sorry；剩余五阶段件里 **DDZUPHJ** 是下一块硬骨头（scout §4 B6→B7）：

1. **前置（B6，可并行）**：
   - `CONVEX_HULL_EQ_EQ_SET_EQ`（PA5:154，direct sorry）：仿射独立点集的凸包单射性。Mathlib 无现成，需极点/affine independence 论证。
   - `NJIUTIU`（PA9:339）：`rogers V ul = rogers V vl` + `affDim = 3` ⇒ `omegaListN` 各级相等；用 `CONVEX_HULL_EQ_EQ_SET_EQ` 得 `HD` 相等，再 closest-point descent（`CLOSEST_POINT_SUBSET_lemma` + `CONVEX_VORONOI_LIST`/`CLOSED_VORONOI_LIST`）。
   - `TEZFFSK`（PA9:367）：同上前提 ⇒ `truncateSimplex k ul = truncateSimplex k vl`（`k ≤ 3`，`hl (truncate k ul) < √2`）；用 `HL_DECREASE` + `TRUNCATE_TRUNCATE_SIMPLEX` 传播小性。
   - `ROGERS_INTER_V_LEMMA`（PA12:878 / PA11:418）：`v ∈ V ∩ rogers V ul` ⇒ `v = hdV ul`；用 `GLTVHUM_concl` 的 `voronoiClosed` 方向 + `truncateSimplex 0 vl = [u0]`。
2. **B7 本体**（PA13 `DDZUPHJ`，PA13:849/855）：需在 PA13 顶部加 `import Kepler.Text.PackingAuto9`；按 `k = 0..4` 分 `ddzuphj_k0..k4`，k=4 用 `TEZFFSK` + `TRUNCATE_SIMPLEX_EXPLICIT_3`，k=1 用 `ROGERS_INTER_V_LEMMA`，k=0 用 `mcell0 = rogers \ ball` + `ROGERS_EXPLICIT` 给 `hl` 相同。
3. **风险**：`TEZFFSK` 的 `hlt` 只对最后一个 truncation 给，内部传播容易错位；`ROGERS_INTER_V_LEMMA` 的 `truncateSimplex 0` 退化表要单独处理；`mcell k` 的 `k ≥ 4` dispatch 要落 `mcell4`。
4. **完成后**：AJRIPQN 的 `hDD` 即真应用；剩余 sorryAx 还来自 `SLTSTLO2`（PA13，3100 行级）、`QZKSYKG1`（PA14，k≤3 S₃ + k=4 `YIFVQDV_1`）、`QZKSYKG2`（PA14，k=2 巨案 ~1681 HOL 行）、PA10 可测链（`MCELL_2_PROPERTIES_lemma1`、`measurableSet_affGe_wedge_p10`）。本批的 `ynhyjit_i3_p14` 可供 QZKSYKG1/QZKSYKG2 的 k=3 分支直接消费，`RVFXZBU_p14` 已覆盖 QZKSYKG1 所需的 cell-invariance 接口。

## 8. 交付物清单

| 路径 | md5 | 说明 |
|---|---|---|
| `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto14.lean` | `7c6964eddf7d5d4d83bf0e94717d83cc` | 主仓交付 |
| `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto17.lean` | `ddb476d19de6040109b9c02b2b5517d0` | 主仓交付 |
| `~/c17_backup/lane_snapshots/ajr2/PA14.lean` | `7c6964eddf7d5d4d83bf0e94717d83cc` | 快照 |
| `~/c17_backup/lane_snapshots/ajr2/PA17.lean` | `ddb476d19de6040109b9c02b2b5517d0` | 快照 |
| `/tmp/p4ajr2/lean/Kepler/Text/PackingAuto14.lean` | `7c6964eddf7d5d4d83bf0e94717d83cc` | clone 原位 |
| `/tmp/p4ajr2/lean/Kepler/Text/PackingAuto17.lean` | `ddb476d19de6040109b9c02b2b5517d0` | clone 原位 |

PA14 相对 HEAD 是纯插入 341 行（无既有行删改）；PA17 相对 HEAD 只有 2 行变化（:849 代码、:867 docstring）。

## 9. 诚实边界

- 新增区零 sorry，但 PA14 文件整体仍有既有 sorry：`ynhyjit_p14` 的 i=3（:911）、`QZKSYKG1`（:1243）、`QZKSYKG2`（:1286）——本批未触碰，按「只改 PA14/PA17、不改他人债」执行。
- `AJRIPQN` 的 `sorryAx` 未消除；本批只保证 `RVFXZBU_p14`/`ynhyjit_i3_p14` 两件干净，并让 PA17 的 `hRV` 不再指向 PA10 的 i=3 sorry 叶。
- 首轮 PA14 编译失败两次（`omega` 对 `i-1`、i=3 整表 `Icc 0 2` vs `Icc 0 4-1`），修正后一次 green；失败细节见 #210/#211。
