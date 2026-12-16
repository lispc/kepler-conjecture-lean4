# B3 车道交付：YIFVQDV_1 + QZKSYKG1

日期 2026-10-22；工作目录 /tmp/p4b3（git clone 自主仓 HEAD ec40617c，含 SF-49 + B6）。
仅修改：`lean/Kepler/Text/PackingAuto7.lean`、`lean/Kepler/Text/PackingAuto14.lean`。
未 git / 未 gate / 未 commit；未动 .lake 源件（只跑 lake build）。

## 1. 陈述对照（逐字冻结，未改签名）

PA7（`YIFVQDV_1`，现 :3507）：
```lean
theorem YIFVQDV_1 (V : Set V3) (ul : List V3) (k : ℕ) (p : Equiv.Perm ℕ)
    (hV : Packing V) (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 k)) :
    barV V k (leftActionList p ul)
```
PA14（`QZKSYKG1`，现 :1934）：
```lean
theorem QZKSYKG1 {V : Set V3} {ul vl : List V3} {k : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hne : mcell k V ul ≠ ∅)
    (hperm : permutes p (Set.Icc 0 (k - 1)))
    (hfix : ∀ j : ℕ, k ≤ j → p j = j) (hvl : vl = leftActionList p ul) :
    barV V 3 vl
```
与任务书完全一致；无 hfix 误加（YIFVQDV_1 不需要）。

## 2. 证明路线

### B3a YIFVQDV_1（PA7 +980 行，含支撑件）
1. 先补两个既存 sorry（YIFVQDV_1 的 HOL 证明链需要，否则探针必带 sorryAx）：
   - `AFFINES_INTER_BALL_EQ_IMP_EQ`：PA12 已证私有件 `p12_affines_inter_ball_eq` 的移植，
     只依赖 PA7 已证 `SUBSPACES_INTER_BALL_EQ_IMP_EQ`；无 import 环。
   - `YIFVQDV_lemma_aff_dim`：PA12 `p12_YIFVQDV_lemma` 的移植（`XYOFCGX` +
     `NEIGHBORHOOD_lemma` + `VORONOI_LIST_EQ_INTERS_BIS` + 新的
     `AFFINES_INTER_BALL_EQ_IMP_EQ` + `p7_affDim_affineSpan` + `p7_inters_bis_affine`）。
2. `BARV_IMP_K_LE_3` 得 `k ≤ 3`，故只枚举 k=0/1/2/3。
3. 统一事实：`ul.length=k+1`；`hperm` 经 `Icc 0 k = {i | i < ul.length}` 转成
   `permutes p {i | i < ul.length}`，再用 `SET_OF_LIST_LEFT_ACTION_LIST` 得
   `setOfList (leftActionList p ul) = setOfList ul`；`BARV_IMP_LENGTH_EQ_CARD` 给
   `Nat.card (setOfList ul)=k+1`，`CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT`
   给所有前缀/表项互异。
4. 前缀分派：k=0 用 `INITIAL_SUBLIST_UNIQUE`；k=1/2 用新私有
   `p7_initSublist_two/three` + 单点 `AFF_DIM_VORONOI_CLOSED` + 对
   `p7_affDim_voronoiList_pair`；k=3 用移植自 PA18 `pa18e_barV3_of_set`
   的 `p7_barV3_of_set`（full/triple/pair/singleton 四个前缀，
   triple 走 `p7_affDim_bis2`，pair 走 `p7_affDim_bis_pair`）。
5. k=3 的 `permutes p (Icc 0 3)` 已是 4 元块上的双射（p 单射 + 有限集），
   `leftActionList` 只读 `p.symm 0..3`，没有 junk；不添加 hfix。

### B3b/B3c QZKSYKG1（PA14 +58/-7）
按 k 分派：
- k=0：`hfix 0 (0≤0)` 直接给 `p = refl`（`Equiv.ext`），`p14_leftActionList_refl`；`exact hbar`。
- k=1：`hperm` 给 `p 0 = 0`，`p14_eqRefl_of_fix` + `p14_leftActionList_refl`；`exact hbar`。
  未使用 `PERMUTES_TRIVIAL`（该件带 sorry）。
- k=2：`MCELL_EXPLICIT` + `mcell2` 的 if 从 `hne` 提出
  `hl (truncateSimplex 1 ul) < √2 ∧ √2 ≤ hl ul`；`hperm` 转
  `permutes p {0,1}`；调用已证公共件 `LEFT_ACTION_LIST_1_PROPERTIES_ALT`。
- k=3：同法从 `mcell3` 的 if 提出 `hl (truncateSimplex 2 ul) < √2 ∧ √2 ≤ hl ul`；
  调用已证公共件 `LEFT_ACTION_LIST_PROPERTIES`（PA12，SF-48 形态，带 hfix）。
- k=4：从 `mcell 4 = mcell4` 与 `hne` 提出 `hl ul < √2`；`hperm` 即
  `permutes p (Icc 0 3)`；直接 `YIFVQDV_1 V ul 3 p hpack hbar hhl hperm'`。
  无需 `ynhyjit_p14`（其 i=3 分支仍 sorry，任何调用都会带 sorryAx）。

## 3. Build 日志

串行单发（无 -j/-K）：
- `lake build Kepler.Text.PackingAuto7` → **8691 jobs**，成功（log: build_PA7.log）。
- `lake build Kepler.Text.PackingAuto14` → **8696 jobs**，成功（build_PA14.log）。
- `lake build Kepler.Text.PackingAuto17` → **8699 jobs**，成功（build_PA17.log）。
- `lake build Kepler.Text.PackingConcl` → **8715 jobs**，成功（build_PackingConcl.log）。
  首次全量墙钟 **1406.19 s**（约 23m26s；机器上另一车道在编 p4nli1 interval shards，
  user 1975 s，峰值 RSS 8.24 GB）；增量复跑 5.66 s。

md5：
- PA7  `370361e93e37d0e4085e142ab6c6e78d`
- PA14 `1ae7e479bc5ddb70ece364fb5012b45e`

## 4. 探针（`lake env lean`，标准三、零 sorryAx）

```
'Kepler.Text.YIFVQDV_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QZKSYKG1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.YIFVQDV_lemma_aff_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.AFFINES_INTER_BALL_EQ_IMP_EQ' depends on axioms: [propext, Classical.choice, Quot.sound]
```
`#check` 回显的签名与冻结陈述一致（见 probe_final.log）。

## 5. 新雷区 #320-#339

- **#320** 侦察把 PA7 `YIFVQDV_lemma_aff_dim`(:2687) 与 `AFFINES_INTER_BALL_EQ_IMP_EQ`(:2602)
  列为“在册载体”，但两者当时仍是 sorry；YIFVQDV_1 必须消费它们，本批已一并填实。
- **#321** `AFFINES_INTER_BALL_EQ_IMP_EQ` 可无条件移植 PA12 私有证明：只依赖 PA7 已证
  `SUBSPACES_INTER_BALL_EQ_IMP_EQ`，不会引入 PA12 反向 import 环。
- **#322** `YIFVQDV_1` 在 k≥4 是空真：`barV V k ul` 自身含 `ul.length=k+1<5`，故
  `BARV_IMP_K_LE_3` 强制 k≤3；不要为 k=4 写证明。
- **#323** k≤3 时弱 `permutes p (Icc 0 k)` 足够（p 单射 + 有限块 ⇒ 块上双射，
  `p.symm` 亦然），`leftActionList` 不读 junk；不要误加 hfix。
- **#324** `RADV_MONO` 的结论是 `radV` 不是 `hl`；`rw [hl] at hle` 会因 hle 中无 `hl`
  而失败。正确写法：`have hhlu : radV (setOfList ...) < √2 := by simpa [hl] using hl2`，
  目标上再 `rw [hl]`。
- **#325** k=0 时 `leftActionList p [u0]` 不定义等于 `[u0]`，除非 `p.symm 0 = 0`；
  必须先从 `permutes p (Icc 0 0)` 得 `p 0=0`，再 `p.symm 0=0`，否则取到 `getD` 默认值 0。
  朴素 `List.ext_get` 证明会卡在 `[u0].get 0 = ...`。
- **#326** `obtain ⟨a,b,rfl⟩` 不能消去 `leftActionList p [u0,u1] = [a,b]`（`subst` 只接受
  变量 LHS，会报 “invalid equality proof”）；用 `obtain ⟨a,b,hvl⟩` 后
  `rw [hvl] at hset hinit`。
- **#327** k=3 不能直接对任意 initial sublist 证 `voronoiNondg`；先证
  `barV V 3 [x0,x1,x2,x3]`（`p7_barV3_of_set`），再取 `.2 vl' ⟨hinit,hpos⟩`。
- **#328** PA18 的 k=3 slice（`pa18e_barV3_of_set` + bisector 维数私有件）已全部证毕，
  可整块移植；但 PA7 不能 import PA8/PA12/PA18（PA8 import PA7，成环），必须复制改名。
- **#329** `AffineIndependent.comp_embedding` 配匿名 `Subtype` 嵌入可能在 whnf 超时；
  用 `AffineIndependent.mono hti hsub`（内部走 `embeddingOfSubset`）更稳。
- **#330** `p7_dotR` 必须 `noncomputable def`（`inner` 非可计算）。
- **#331** `MCELL_EXPLICIT` 第 5 个合取项要 `4 ≤ k` 的显式参数；k=4 分支传 `by norm_num`。
- **#332** 从 `hne : mcell k V ul ≠ ∅` 提取 regime 的规范写法：
  `rw [MCELL_EXPLICIT k ..., mcellk] at hne; by_contra hc; rw [if_neg hc] at hne; exact hne rfl`。
  k=2 得 truncate 1 条件；k=3 得 truncate 2 条件；k=4 得 `hl ul < √2`（mcell4 的 if）。
- **#333** `LEFT_ACTION_LIST_PROPERTIES`（PA12）与 `LEFT_ACTION_LIST_1_PROPERTIES_ALT`
  （PA14）探针均为标准三、无 sorryAx，可直接作为 B3 的两把主钥匙。
- **#334** `ynhyjit_p14` 的 i=3 分支仍 sorry，整个证明项带 sorryAx（即使只走 i=2 分支）；
  QZKSYKG1 禁用。`ynhyjit_i3_p14` 反而是安全的（经 LEFT_ACTION_LIST_PROPERTIES），
  B4 的 QZKSYKG2 k=3 可继续消费。
- **#335** k=2 的 `permutes p (Icc 0 1)` 转 `permutes p {0,1}` 用 `simpa` 不闭合
  （`Icc` 不化简为字面集），需 `intro x; simp only [Set.mem_Icc, ...] at hx ⊢; omega`。
- **#336** k=1 的 `Icc 0 (1-1)` 可被 `simpa [Set.mem_Icc]` 处理；k=3 的
  `Icc 0 (3-1)` 用 `simpa` 直接得 `Icc 0 2`。
- **#337** B4 的 QZKSYKG2 k=4 依赖尚未落地的 `WQPRRDY`（PA7:3971 声明、:3976 sorry）；
  在它落地前不要尝试 k=4 hull cover。QZKSYKG2 的 SF-38 已把 hfix 合取写进 union 索引集，
  与 QZKSYKG1 的前提形状一致。
- **#338** PA17 变更会触发 PA21 全量重编，PackingConcl 首次墙钟约 23 分钟（共享机器）；
  串行、先看 memory_pressure，>50% 停。
- **#339** PA14 文件头/QZKSYKG1 文档仍写 “QZKSYKG1 仍 sorry / k=4 是 YIFVQDV_1 giant”，
  已过期；B4 动 PA14 时请顺手把这段状态注记更新（本次为最小 diff 未改 docstring）。

## 6. B4 交接（WQPRRDY + QZKSYKG2 k=3/4）

- `WQPRRDY`：PA7 现 :3971 声明，:3976 `sorry`。需要它解锁 QZKSYKG2 k=4。
  可用件：`ROGERS_EQ`（PA7:2769，已证）、`AFFINE_INDEPENDENT_OMEGA_LIST_N`
  （PA7:3743，仍是 sorry，**先证或绕开**）、`CONVEX_HULL_EQ_EQ_SET_EQ`
  （PA16/B6，已证）、本次新增的 `YIFVQDV_1`。
- QZKSYKG2 k=4（PA14:2121）：`mcell4 = convexHull (setOfList ul)`，union over
  带 hfix 的 4 元左作用；需要 WQPRRDY + `setOfList` 置换不变（
  `SET_OF_LIST_LEFT_ACTION_LIST` + `p14_permutes_lt`）。
- QZKSYKG2 k=3（PA14:2114）：可直接用本次已验证安全的
  `ynhyjit_i3_p14`（barV + ω₂/ω₃ 不变）+ `LEFT_ACTION_LIST_PROPERTIES`；
  几何主体仍需 `MXI_EXPLICIT`(PA12) / `CONVEX_HULL_4_IMP_3_1`(PA14) /
  `WAUFCHE1`(PA7) / `MHFTTZN4` / `CLOSEST_POINT_LE`。不要改 SF-38 陈述。
- PA14 中 `QZKSYKG2` 的 k=3/4 scaffold 未动；PA14 其余 sorry 只有
  `ynhyjit_p14` i=3 分支（:965），可由 B1 的 LEFT_ACTION_LIST_PROPERTIES 直接替换掉。
