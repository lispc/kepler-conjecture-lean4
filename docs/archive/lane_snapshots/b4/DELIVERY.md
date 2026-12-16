# B4 车道交付：QZKSYKG2 归零（PA14）

日期：2026-10-22
基座：克隆自 B3（git HEAD ec40617c，工作树含 B3 未提交改动）
硬约束遵守：不 git add/commit/push；不跑 auto_gate.sh；零 native_decide/admit；
**新增 sorry = 0**（PA14 的 sorry 项从 3 降到 1，唯一残余是基线里已有的
`ynhyjit_p14` i=3，未被 QZKSYKG2 消费）；陈述逐字未动（diff 已核，QZKSYKG2
签名/前提/结论与基线逐字节相同）。

## 1. 改动摘要

只改 `lean/Kepler/Text/PackingAuto14.lean`；`PackingAuto7.lean` 未动（md5 仍为基线
370361e93e37d0e4085e142ab6c6e78d）。

- `PackingAuto14.lean`: +1028 / −16 行（vs B3 基线 1ae7e479…），行数 2125 → 3137。
  - 删除的 16 行 = QZKSYKG2 的 k=3 / k=4 两个 `sorry` 分支及其 NEEDS 注释。
  - 新增约 1003 行 private kit + 约 25 行两支证明体。
- 新增全部为 `private`（无公开接口变化）：
  - `p14_bary` (PA14:2003)：有限点族的重心坐标
  - `p14_face_decomp` (2019)：比例最小化 → `x = t·c + (1−t)·y`，y 落在面凸包里
  - `p14_in_tri_pair` (2130)、`p14_convex_comb` (2193)
  - `p14_affine_tri_cover` (2213)：纯仿射 2D 覆盖（三角形 = 六个 {顶点, 边中点, c} 三角）
  - `p14_affine_tetra_cover` (2277)：纯仿射 3D 覆盖（四面体 = 24 个 {顶点, 中点, 面外心, cc} 型）
  - `p14_omega1_mid` (2322)、`p14_omega2_cc` (2332)
  - `p14_fin3_complete` (2557)、`p14_fin4_complete` (2350)：补全剩余指标
  - `p14_natEquiv` / `p14_natPerm` (2377/2424)：Fin n 置换 → 尾部固定 ℕ 置换
  - `p14_k3_branch` (2579)、`p14_k4_branch` (2834)：两支完整证明
- QZKSYKG2 (3032) 的两个 `sorry` 替换为对上述两支的调用。

## 2. 每件状态

| 件 | 状态 |
|---|---|
| QZKSYKG2 k=0 / k=1 / k=2 | 基线已证，未动 |
| QZKSYKG2 k=3 | **真证**（B4）。路线：mcell3 = hull{u0,u1,u2,mxi}；`convexHull4Imp31` 拆 x=t1·x1+t2·m；2D 仿射覆盖给出 tail-fixed S₃ 置换 p 使 x1 ∈ rogers V (p·ul)（ω1=中点、ω2=外心由 p14_omega1_mid/p14_omega2_cc + LEFT_ACTION_LIST_PROPERTIES）；`MXI_EXPLICIT` 给 m ∈ segment(ω2,ω3) ⊆ 同一 rogers；凸性合并。**完全不消费 WQPRRDY**（HOL 原证在 k=3 调用 WQPRRDY k=2，本实现用私证覆盖等价替代）。 |
| QZKSYKG2 k=4 | **真证**（B4）。路线：mcell4 = hull(setOfList ul)；`XNHPWAB2+XNHPWAB1` 给 cc4 ∈ 四面体；`p14_affine_tetra_cover` 给面指标 l、剩余三点 (i,j,k) 与 x ∈ hull{v i, mid, cf l, cc4}；`p14_natPerm` 造与 `!\[i,j,k,l\]` 对应的 tail-fixed p，`YIFVQDV_1` 给 barV V 3 (p·ul)，`ROGERS_EXPLICIT` + `OMEGA_LIST_1/2/3_EXPLICIT` 把 rogers 化为同一四顶点凸包。**同样不消费 WQPRRDY**。 |
| WQPRRDY (PA7:3976) | **未动，仍 sorry**。已确认不在 QZKSYKG2 的 axiom 锥内（见探针）。按编排允许“专用私证等效满足 k=4 支”交付。 |
| QZKSYKG1 | 基线 B3 已证，未动（探针干净） |
| PA7 | 未动（md5 与基线一致） |

## 3. 构建

- `lake env lean Kepler/Text/PackingAuto14.lean`：0 error（日志 `build_PA14_lean.log`）；
  唯一 `declaration uses sorry` 警告是既有 `ynhyjit_p14`（PA14:965）。
- `lake build Kepler.Text.PackingAuto14`：**Build completed successfully (8696 jobs)**
  （日志 `build_PA14_lake.log`）。
- `lake build Kepler.Text.PackingAuto17`：成功（8699 jobs），确认下游消费新 QZKSYKG2 无类型问题
  （日志 `build_PA17.log`）。
- jobs 数：8696（PA14）/ 8699（PA17，含已缓存依赖）；未使用 -j/-K；构建时系统空闲内存约 62–64%。

## 4. 探针（#print axioms）

`probe_final.log`：
```
'Kepler.Text.QZKSYKG2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.QZKSYKG1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WQPRRDY' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.YIFVQDV_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ynhyjit_i3_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEFT_ACTION_LIST_PROPERTIES' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MXI_EXPLICIT' depends on axioms: [propext, Classical.choice, Quot.sound]
```
补充：AJRIPQN 重建 PA17 后仍含 sorryAx，但其来源已不是 QZKSYKG2（PA17 注释列出的
RVFXZBU/DDZUPHJ/SLTSTLO 等其它根仍在）；QZKSYKG2 本身及其直接消费者链已干净。

## 5. md5（三方）

| 文件 | 主仓 | 克隆 /tmp/p4b4 | 快照 ~/c17_backup/lane_snapshots/b4 |
|---|---|---|---|
| PackingAuto14.lean | bfb8742927919966fa4ed98ff5b502fb | bfb8742927919966fa4ed98ff5b502fb | bfb8742927919966fa4ed98ff5b502fb |
| PackingAuto7.lean | 370361e93e37d0e4085e142ab6c6e78d | 同左 | 同左 |

基线（B3）PA14 md5：1ae7e479bc5ddb70ece364fb5012b45e。

## 6. WQPRRDY 侦察清单（目标 2，未落地）

HOL `WQPRRDY` (Rogers.hl:10534) 的 `INDUCT_TAC` 路线依赖：
- `CONVEX_HULL_EXCHANGE_UNION`（HOL convex2.ml:640）：**Lean 树中无**，需自证
  （约 40 行凸性；Mathlib 无现成对应）。
- `IVFICRK_real3`（PA7:3957）：依赖 `IVFICRK`（PA7:3945）**仍 sorry**；若走 HOL
  原证必须先真证该组合双射（约 150–250 行）。
- `YIFVQDV`（PA7:3681）**仍 sorry**；HOL 步进用它统一 omega 点。我方 k=3/k=4 私证
  只用了已证的 `YIFVQDV_1`。
- 其余所需均已真证：`XNHPWAB1/2`、`BARV_IMP_LENGTH_EQ_CARD`、
  `OMEGA_LIST_LEMMA`、`OMEGA_LIST_N_LEMMA`、`TRUNCATE_SIMPLEX_*`。
- **替代路线（推荐）**：用本车道已在 PA14 落地的仿射 kit 逐 k 证 WQPRRDY：
  k≤1 初等；k=2/3 用 `p14_affine_tri_cover` / `p14_affine_tetra_cover` + 反向包含
  （hd/中点/外心 ∈ 点集凸包，由 `XNHPWAB2`）；`BARV_IMP_K_LE_3` 把一般 k 归约到 ≤3。
  缺口主要是把 kit 从 PA14 私有件搬到 PA7（或将 WQPRRDY 的证明留在 PA14 下游），
  以及 k=0/1 的 ω 显式化（`XNHPWAB1` + `CIRCUMCENTER_2`）。
  注意：改 PA7 会级联重建全部下游 olean（PA8…PA24/PackingConcl），成本远大于本轮 PA14 改动。

## 7. 新雷区（从 #400 起）

- **#400** PA14 新增约 1000 行 private 几何 kit；它们对其它车道不可见。若后续 WQPRRDY
  或 Marchal 车道想复用，必须复制或提升为 public（提升会改接口，需编排批准）。
- **#401** `p14_affine_tri_cover` / `p14_affine_tetra_cover` 是**纯仿射**结论（不需要
  Packing、不需要外心在内部）；外心只在应用层用 `XNHPWAB2` 喂 `c ∈ hull`。不要误以为
  它们依赖度量假设，也不要给它们加不必要的前提。
- **#402** `p14_natPerm`（Fin n 置换 → 固定尾部 ≥ n 的 ℕ 置换）是通用件；在 PA14
  必须写 `private noncomputable def`（文件无 `noncomputable section`，写成
  `noncomputable private def` 会语法错误）。
- **#403** WQPRRDY 已不在 QZKSYKG2 锥内；但任何新消费者会立刻把 sorryAx 拉回。
  目前 e2e 不应再以 WQPRRDY 为承重根。
- **#404** 改 PA14 会失效 PA15/17/18/20/21/23/24、PackingConcl、LocalAuto38Bridge
  等下游 olean；闸必须整链重建（本轮只重建 PA17 做烟测）。
- **#405** k=3 支不再在 HOL 的“WQPRRDY k=2”处调用 WQPRRDY，而是用 2D 覆盖 +
  x1/m 凸性合并；若未来有人按 HOL 行号找 WQPRRDY 调用会找不到，属预期。
- **#406** 两支证明中 `decide` 只用于 Fin 3/4 的显式双射（kernel 判定，非
  native_decide）；`#print axioms QZKSYKG2` 已核为三公理。

## 8. 快照内容

`~/c17_backup/lane_snapshots/b4/`：
- `DELIVERY.md`（本文件）
- `PackingAuto14.final.lean`、`PackingAuto7.final.lean`
- `build_PA14_lean.log`、`build_PA14_lake.log`、`build_PA17.log`
- `probe_final.lean`、`probe_final.log`
- `PA14_B4.diff`（vs B3 基线，+1028/−16）

## 9. 下一步建议

1. 编排跑 auto_gate（整链重建 + e2e 锥检查），确认 QZKSYKG2 已从 e2e 债务中移除。
2. 若预算允许，按 §6 替代路线在 PA7 补 WQPRRDY（建议先单独评估级联重建成本）。
3. 其余 AJRIPQN 承重根（RVFXZBU/DDZUPHJ/SLTSTLO 等）按既有车道推进；它们与本轮
   QZKSYKG2 改动正交。
