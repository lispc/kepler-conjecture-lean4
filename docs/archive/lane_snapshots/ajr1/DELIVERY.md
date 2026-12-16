# AJRIPQN B1 (S₃ action kit) — DELIVERY

日期：2026-10-22
克隆：`/tmp/p4ajr1`（源 = 主仓 HEAD `a2b80a51`；起点 PA12 md5 `8f507d56ba417f026b714dc1b59971cd`）
交付物：`Kepler.Text.LEFT_ACTION_LIST_PROPERTIES`（PA12 EOF 追加，716 行，含私件）

## 0. 结论

- **全证**：`lake build Kepler.Text.PackingAuto12` 成功（8695 jobs，改动后一次真编译墙钟 20.6s）。
- **零 sorry / 零新 axiom / 无 native_decide**（追加区 grep：sorry=0, native_decide=0, axiom=0, admit=0）。
- **探针**：`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
- **md5 三处一致**：`4674279c69612855ca563624ced18ade`
  - 主仓 `~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto12.lean`
  - 快照 `~/c17_backup/lane_snapshots/ajr1/PA12.lean`
  - clone `/tmp/p4ajr1/lean/Kepler/Text/PackingAuto12.lean`
- 快照：`PA12.B1a.lean`（排列枚举 + leftActionList 显式形 + barV 持久性，green）、
  `PA12.B1b.lean`（+ omegaListN 2/3 不变性，green）、`PA12.B1c.lean` = `PA12.lean`（+ mxi + 收口，green）。

## 1. 陈述与宪章逐字对照（SF-48）

批准形（`docs/statement-fix-proposals-patches/48-pa12-left-action-list-properties.patch`）
与落库形逐 token 相同（仅证明体 `by sorry` → 真证明；binder 名/换行未改）：

```lean
theorem LEFT_ACTION_LIST_PROPERTIES {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul
```

未删 `hfix`、未加前提、命题结构未动。`h2` 在证明中未被消费（见雷区 #204），按冻结形保留。

## 2. 证明路线

全部新增在 PA12，私件前缀 `p12_`；不 import PA13/PA14/PA15/PA18（环）。

1. **排列结构**（`p12_symm_lt3`:2232, `p12_permutes_four`:2240）：
   `hperm` + `hfix` ⇒ `p.symm j < 3`（j<3），且 `p` 在 `{0,1,2,3}` 上封闭，
   即 `permutes p {i | i < 4}`（供 `SET_OF_LIST_LEFT_ACTION_LIST` 用）。
2. **leftActionList 显式形**（`p12_leftActionList_four_explicit`:2258,
   `p12_getD_symm_mem`:2266, `p12_setOfList_trunc2_leftAction`:2274）：
   `leftActionList p [u0,u1,u2,u3] = [g 0,g 1,g 2,g 3]`，`g j = [u0..u3].getD (p.symm j) 0`；
   j<3 时 `p.symm j < 3`，故 `g j ∈ {u0,u1,u2}`；双侧 membership 证明
   `setOfList (truncateSimplex 2 (leftActionList p ul)) = {u0,u1,u2}`。
3. **barV 持久性**（`p12_barV_three_leftAction`:2650）：
   对 `vl initialSublist yl`、`0 < len` 按长度 1/2/3/4 分派：
   - 1：`VORONOI_LIST_SING` + `AFF_DIM_VORONOI_CLOSED`；
   - 2：**唯一的新几何** `p12_affDim_voronoiList_pair`（见 4）；
   - 3：前缀点集 = `{u0,u1,u2}`（第 2 步），`TRUNCATE_SIMPLEX_BARV` 给出
     `barV V 2 [u0,u1,u2]`，其 nondg 给 `affDim = 1`；
   - 4：`vl = yl`，`setOfList yl = setOfList ul`，用 `barV V 3 ul` 的满表 nondg。
   子集与长度条件分别由 `SET_OF_LIST_INITIAL_SUBLIST_SUBSET`、`BARV_SUBSET` 与长度界给出。
4. **对胞维数**（`p12_affDim_voronoiList_pair`:2545）：HOL `YIFVQDV_lemma_aff_dim`
   的**真证副本**（PA18:4609 `pa18e_YIFVQDV_lemma` 链，按 §0' 私件体例复制并改名）：
   `voronoiList` 与 `⋂₀ {bis (hdV vl) v}` 共享仿射维数（`XYOFCGX` +
   `NEIGHBORHOOD_lemma` + `CIRCUMCENTER_IN_VORONOI_SET` +
   `AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS` + `VORONOI_LIST_EQ_INTERS_BIS`）；
   对的 bisector 交 = `bis a b`（`p12_inters_bis_pair`），`affDim = 2`
   （`BIS_EQ_HYPERPLANE` + `affDim_hyperplane`）。**未**使用 PA7 仍 sorry 的
   `YIFVQDV_lemma_aff_dim`/`AFFINES_INTER_BALL_EQ_IMP_EQ`。
5. **omega 2**（`p12_omega2_eq_circumcenter`:2795）：
   PA8 `OMEGA_LIST_TRUNCATE_2` + PA7 `XNHPWAB1` 于三元组（前提是
   `hl (trunc 2) < sqrt2`，正是 h1），得 `omegaListN V ul 2 = circumcenter (trunc2 ul)`；
   两表的 `trunc2` 点集相等（第 2 步）⇒ 不变。
6. **omega 3**（`p12_omega3_eq`:2811）：PA12 `VORONOI_LIST_3_SINGLETON_EXPLICIT`
   给出 `voronoiList V ul = {a}`；两表满点集相等 ⇒ `voronoiList V xl = {a}`；
   `TRUNCATE_SIMPLEX_REFL 3` + `CLOSEST_POINT_SING` ⇒ 两表的 ω₃ 都等于 `a`。
7. **mxi**（`p12_mxi_leftAction`:2824）：对 `mxi` 的两个 `Classical.epsilon`
   做逐点谓词等价（`congrArg Classical.epsilon` + `propext`）。h1 使两支都走 else；
   hull 端点 ω₂/ω₃ 已相等；关键距离等式
   `dist q (hdV xl) = dist q (hdV ul)` 对 ω₂--ω₃ 段上每个 q 成立：
   - ω₂ 属于 `voronoiList V (trunc2 ul)`，`hdV xl=w0` 与 `hdV ul=u0` 都在该三元组内
     且都在 V ⇒ 等距（`p12_omega_dist_eq`）；
   - ω₃ 同理，用满表 `voronoiList V ul`；
   - 线段上等距由 `p12_seg_dist_eq`（PA14 `p14_seg_dist_eq` 的真证副本）传播。
   此路线**不需要** HOL 的 `MHFTTZN3/4` 几何硬核，也不需要 `MXI_EXPLICIT`。

## 3. 探针全文

```
$ lake env lean --stdin   # import Kepler.Text.PackingAuto12
'Kepler.Text.LEFT_ACTION_LIST_PROPERTIES' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（私件不可从模块外 #print，公开件探针如上；另在开发用 scratch 模块中对同一证明体
探针同结果，无 sorryAx。）

## 4. 构建日志尾

`lake build Kepler.Text.PackingAuto12`（改动后真编译）：

```
warning: Kepler/Text/PackingAuto12.lean:2144:69: Variable name `hab` is not explicitly referenced.
Build completed successfully (8695 jobs).
lake build Kepler.Text.PackingAuto12  49.11s user 9.42s system 284% cpu 20.583 total
```

（2144 行为既有代码的既有 warning，不在追加区。）

收口 `lake build Kepler`：

```
$ time lake build Kepler > /tmp/full_build.log 2>&1; echo RC=$?
RC=0
Build completed successfully (9359 jobs).
lake build Kepler  2.94s user 3.71s system 226% cpu 2.939 total
```

## 5. 新雷区（从 #202 起）

- **#202** PA12 不可 import PA15/PA18/PA24（PA12→PA10 的下游环）。对胞维数
  `affDim (voronoiList V [a,b]) = 2` 在 importable 层**没有**可用的真证：
  PA7 `YIFVQDV_lemma_aff_dim` 与 `AFFINES_INTER_BALL_EQ_IMP_EQ` 仍 sorry；
  必须复制 PA18 的私证链（`pa18e_dotR/affines_inter_ball_eq/YIFVQDV_lemma`）
  或 PA15 的 patch 论证（~400 行）。本件选前者（~220 行）。
- **#203** PA7 `NEIGHBORHOOD_lemma`/`XYOFCGX`/`CIRCUMCENTER_IN_VORONOI_SET`/
  `SUBSPACES_INTER_BALL_EQ_IMP_EQ` 都是真证，可放心用；但
  **`AFFINES_INTER_BALL_EQ_IMP_EQ`（PA7:2605）是 sorry**，必须用私证副本
  （`p12_affines_inter_ball_eq`）。
- **#204** `h2 : sqrt2 ≤ hl ul` 在本证明中**未被消费**（barV 只用 h1 的
  三元组 margin；对胞/ω₂/ω₃/mxi 都只需 h1 + barV）。按 SF-48 冻结形保留，
  勿据此删前提（HOL 形亦带此前提）。
- **#205** mxi 不变性勿走 HOL 的 `MHFTTZN3/4`：PA14 `p14_swap_pack` 的
  “段上等距 + 逐点 epsilon 谓词等价”可无损推广到 S₃ 的任意前三点置换，
  省掉 marchal2.hl 的 facet 几何。依赖 `p12_seg_dist_eq`（dot-product 代数副本）。
- **#206** `OMEGA_LIST_2_EXPLICIT`（PA8:174）要求**整表** `hl ul < sqrt2`，
  本 regime（h2: √2 ≤ hl ul）不可用；须走 `OMEGA_LIST_TRUNCATE_2` +
  `XNHPWAB1 V [u0,u1,u2] 2` 的三元组形式（等价 HOL
  `OMEGA_LIST_2_EXPLICIT_NEW`）。
- **#207** ω₃ 不变性不要试图比较 `leftActionList` 的尾元素或重算 closest point：
  `VORONOI_LIST_3_SINGLETON_EXPLICIT` + 满点集相等 + `CLOSEST_POINT_SING`
  一步到位；`truncateSimplex 3 xl = xl` 需 `xl.length = 4`（用 `BARV_3_EXPLICIT` 后 rfl）。
- **#208** 证 `trunc2` 前三点点集 = `{u0,u1,u2}` 时，`interval_cases` 后
  `p.symm j` 的取值要配 `Equiv.symm_apply_apply`；反向 membership 用
  `p i` 作见证（`interval_cases` 直接 `simp` 不能自动解 `p.symm (p i)`）。
- **#209** barV 的前缀 case split 只有**长度 2** 需要新几何：长度 3 的前缀点集
  就是原三元组（置换不改点集），长度 4 用满表 nondg。HOL 通过 YIFVQDV
  对 k=2 处理全部三条边；Lean 侧可省掉另外两条，但不要臆造“对胞维数可
  从 barV 直接继承”。

## 6. B2 交接注记（PA14 `RVFXZBU_p14` / `ynhyjit_i3_p14`）

- **消费点 1 — `ynhyjit_p14` i=3**（PA14:761，当前 `sorry`）：
  PA10 `YNHYJIT`（PA10:590）在 i=3 时前提逐字匹配 SF-48：
  `hbar : barV V 3 ul`、`h1 : hl (truncateSimplex 2 ul) < √2`、
  `h2 : √2 ≤ hl ul`、`hperm : permutes p (Icc 0 2)`、
  `hfix : ∀ j, 3 ≤ j → p j = j`、`hvl : vl = leftActionList p ul`；
  结论 `barV V 3 vl ∧ ∀ j, 2 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j`
  正好由 `LEFT_ACTION_LIST_PROPERTIES` 的 barV、ω₂、ω₃ 三个合取给出
  （`omegaListN` 的 j=2/3 两例）。建议在 PA14 新增
  `ynhyjit_i3_p14`，证明体 = 一次 `LEFT_ACTION_LIST_PROPERTIES` + `omegaListN`
  等式重写，无新几何。
- **消费点 2 — `RVFXZBU_p14` i=3**（PA10:413，`RVFXZBU` 的 mcell 不变性）：
  `mcell 3 V ul` 展开为
  `if hl (trunc 2 ul) < √2 ∧ √2 ≤ hl ul then convexHull (setOfList (trunc 2 ul) ∪ {mxi V ul}) else ∅`。
  三件不变式本 kit 全给：`hl (trunc 2 ·)`（由 `trunc2` 点集相等）、
  `setOfList (trunc 2 ·)`（`p12_setOfList_trunc2_leftAction` 的公开化/复制）、
  `mxi`（定理第 4 合取）。regime 条件两边同真/同假，故 `mcell 3` 相等。
  `RVFXZBU_p14` 的语句与 PA10 逐字一致（i 显式 = 3 版本即可）。
- **PA17 改接**：`p17_ajripqn_of_tailfix` 的 `hRV` 实参从 PA10 `RVFXZBU`
  改为 PA14 `RVFXZBU_p14`（1 行）；PA10 源件保留为 off-path orphan。
- **QZKSYKG1 k=3**（PA14:902）在 `ynhyjit_i3_p14` 落地后即可收；**QZKSYKG2 k=3**
  同样。`k=4` 仍需 `YIFVQDV_1` 巨案，`k=2` 已有 `MCELL2_PERMUTE_01`。
- 注意：本定理**不**提供 `omegaListN V xl 1 = omegaListN V ul 1`（一般不为真）；
  YNHYJIT i=3 的结论从 j=2 起，正好匹配，勿扩用。
