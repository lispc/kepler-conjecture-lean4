# la6-hafl-r1-w2 — DELIVERY

车道：`la6-hafl-r1-w2`（LA6 HAFL 残差 R1 + R2/R3 接线）
仓库：`~/repos/kepler-conjecture-lean4`
Base HEAD（开工）：`f51ed20bc18dc51c6aa050540cb0047eb82d4e26`
收工 HEAD：`b3bec341f2ba5bcd6d5b731afee64c1dca8ba93f`（他道连续推进 2 次；
LA6 全程零差异：`git diff --stat f51ed20b b3bec34 -- lean/Kepler/Text/LocalAuto6.lean` 为空）
收工复核：`git apply --check` 通过（`logs/apply_check.txt`）。

---

## 0. 一句话结论

**`HAFL_CIRCLE_FORM_LOCAL_FAN` 已闭**（LA6 sorry 15 → 14），
`#print axioms` = `[propext, Classical.choice, Quot.sound]`；残差 R1
（切片 HYP 超图 `Simple`）作为新公开件 `w2_slice_hyp_simple` 落库，
R2 直接消费已闭的 `DIH_K_HYP_E_PRIME`，R3 接线 22 行。

---

## 1. R1：`w2_slice_hyp_simple`（LA6 新增，`Work.lean:2976`）

语句即 `HAFL_RESIDUAL.md` §R1 的目标语句逐字（`HS'.Simple`，唯一差别：
`hHS'` 的 `IsHyp_p2 0 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v,w}}) fv) HS'`）。

`Hypermap.Simple H := ∀ x ∈ H.darts, H.node x ∩ H.face x = {x}`
（`Hypermap.lean:1058`）。

### 1.1 证明结构（与交接工单骨架的差异）

交接骨架建议「面二分 `darts = fv ∪ nodeMap '' fv` + `n₀ < V.ncard` 独立引理」。实际
路线更省：**不分类全部面，只证「`fv` 上一条显式多边形走步」+「面轨道分割」**。

1. **枚举**（§0）。由 `LOOP_SET_DETER_FIRTS_ELMS` 取 `n < V.ncard` 且
   `rho^[n] v = w`（`rho := rhoNode1_p2 FF`）；记 `a m := rho^[m] v`。
   **直接内联了 `DETERMINE_FV2` 的推导**（`DETERMINE_FV` 的极小形式 →
   `m < n` 形式，20 行），因此 R1 只依赖 `DETERMINE_FV`（LA6:2614），
   可插在冻结 HAFL 语句之前（`DETERMINE_FV2` 在文件更后面）。
   得 `fv = insert (a n, a 0) {(a m, a (m+1)) | m < n}`。
2. **窗口互异**（§0/§1）。`hainj : m,m' ≤ n → a m = a m' → m = m'`
   由 `LOFA_IMP_DIS_ELMS23`（`< V.ncard`）。由此
   `ha0n : a n ≠ a 0`（即 `w ≠ v`）。
3. **lookup / 单射**（§1）。环上指标用两个私有函数
   `w2nx n m = if m = n then 0 else m+1`、`w2pv n m = if m = 0 then n else m-1`，
   证 `w2pv (w2nx m) = m`、`w2nx (w2pv m) = m`、`(w2nx)^[k] 0 = k (k ≤ n)`。
   然后
   `hfst_lookup : p ∈ fv → p.1 = a m → p = (a m, a (w2nx n m))`，
   `hsnd_lookup` 同款；`Set.InjOn Prod.fst fv` 与 `Set.InjOn Prod.snd fv`
   各 5 行（不求 `n₀ < V.ncard` 的独立引理，`n` 已由第 1 步给出）。
4. **切片 dart 集**（§2）。`ePrime` 的成员判定
   `hmemE : {u,z} ∈ ePrime → (u,z) ∈ fv ∨ (z,u) ∈ fv`（4 个退化配对分支）；
   `selfPairs` 在切片为空（`fv` 无自环 + `vPrime` 顶点必有 `EE ≠ ∅`）。
   得 `darts ⊆ fv ∪ swap '' fv`（`hdarts_sub`）与 `fv ⊆ darts`（`hfv_darts`）。
5. **邻域恰两点**（§3）。`hEE : EE (a m) = {a (w2pv n m), a (w2nx n m)}`
   （⊆ 由第 3 步两个 lookup；⊇ 由 `LOCAL_RHO_NODE_PAIR_E` + `fv` 枚举 +
   `{v,w} ∈ E ∪ {{v,w}}`）。
6. **面走步**（§4）。`ffOfHyp_p2` 在 dart 上即
   `d ↦ (d.2, ivsAzimCycle_p2 (EE d.2) 0 d.2 d.1)`；
   新私有件 `w2_ivs_pair : ivsAzimCycle_p2 {a,b} v0 u a = b`
   （由公开件 `AZIM_CYCLE_TWO_POINT_SET` + `ε` 唯一性，含 `a = b` 退化分支，
   与 LA7 `IVS_AZIM_CYCLE_TWO_POINT_SET` 同构但用 `_p2` 常量）。
   于是 `faceMap (a m, a (w2nx n m)) = (a (w2nx n m), a (w2nx n (w2nx n m)))`
   ——**多边形走步**；`hiter` 给出整条轨道，`hface_g0 : face (a 0, …) = fv`，
   再由 `face_eq_of_mem` 得 `hface_fv : ∀ z ∈ fv, face z = fv`。
7. **非 fv dart 的面**（§4 末）。**关键省力点**：面是 `faceMap` 的轨道因而
   分割 dart 集；若 `x ∉ fv` 而 `face x` 与 `fv` 相交，则该交点与 `a 0` 的
   面相同 → `face x = fv` → `x ∈ fv`，矛盾。故 `x ∉ fv → face x ⊆ swap '' fv`
   （`hface_notfv`），**无需为反向多边形再做一次走步**。
8. **组装**（§6）。`z ∈ node x` ⇒ `z.1 = x.1`（`hstep_fst`：`nnOfHyp` 保第一坐标，
   逐迭代归纳）；分 `x ∈ fv` / `x ∉ fv`：前者 `face x = fv` + `fst` 单射，
   后者 `face x ⊆ swap fv` + `snd` 单射（`swap` 上的 `fst` 即 `fv` 上的 `snd`）。
   `{x} ⊆ node x ∩ face x` 由 `mem_node_self`/`mem_face_self`。

### 1.2 新增私有件（15 条，全部 `private`）

`w2_nn_fst`、`w2_azim_single`、`w2_ivs_pair`、`w2nx`、`w2pv`、
`w2nx_lt`、`w2nx_self`、`w2pv_pos`、`w2pv_idx0`、`w2pv_succ`、
`w2nx_le`、`w2pv_le`、`w2pv_nx`、`w2nx_pv`、`w2nx_zero`、`w2nx_iter_le`。

规模：**R1 块 500 行**（2866–3365），其中 `w2_slice_hyp_simple` 本体约 380 行。
与工单估计（250–400 行 + 60–90 行单射）吻合。

---

## 2. R2：`hdihFor` 特化（无新证明义务）

`DIH_K_HYP_E_PRIME` 已由 la10-w3 落库（LA10:1597，全文件 0 sorry），
本 lane 只做实例化（`Work.lean:3379` 起）：

```lean
DIH_K_HYP_E_PRIME (v := 0) (FF := fv)
  (PROVE_SLICING_FAN h hv hw hvw hcol hsub)   -- FAN 0 V (E ∪ {{v,w}})
  hHS hHS'                                    -- IsHypOn_p10 ↔ IsHyp_p2（defeq）
  hd hfv                                      -- 基 dart 与 hFF
  (w2_slice_hyp_simple …)                     -- R1 = hsimp
  (LOFA_HYP_UNION_CARD_GT2 h hv hw hvw hcol hsub HS hHS hfv)  -- 2 < fv.ncard
```

三条桥均无需模拟：`IsHyp_p2`/`IsHypOn_p10`、`dih2k_p2`/`dih2k_p3`、
`dartsOfHyp_p2`/`_p3` 逐字 defeq。

## 3. R3：接线（22 行）

冻结语句原样保留（仅 `:= sorry` → `:= by` + 证明体），证明即
`HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih h hv hw hvw hcol hsub HS hHS hfv (fun HS' hHS' => …)`
（组装定理在文件上方 2809，已闭）。基 dart 成员 `hd` 在证明内 3 行推出
（`LOCAL_FAN_RHO_NODE_PROS2` → `LOCAL_FAN_IN_FF_IN_ORD_PAIRS` → `Or.inl ∘ Or.inl`）。

## 4. HAFL 是否闭

**是。** `#print axioms Kepler.Text.HAFL_CIRCLE_FORM_LOCAL_FAN`
= `[propext, Classical.choice, Quot.sound]`（`logs/axioms.log`），
即 trivial 传递闭包中不含 `sorryAx`/`DIH_K_HYP_E_PRIME` 之外的任何未闭件
（后者已闭）。`HAFL_CIRCLE_FORM_LOCAL_FAN2`（`∧` 的第二支 = `fw` 侧）仍 sorry。

## 5. 剩余缺口（逐条）

1. `HAFL_CIRCLE_FORM_LOCAL_FAN2`（LA6:3397）：第二合取支是 **`fw` 侧**的 HAFL。
   全仓**无 `DETERMINE_FW` / `_fw` 侧机械件**（`grep DETERMINE_FW` 为空），
   需要把本 lane 的 R1（`DETERMINE_FV` 的 w 版 + 枚举 + 走步）整体镜像一次，
   估 300–450 行。本 lane 未做（超预算）。
2. LA6 其余 13 个 sorry（与本 lane 无关）：
   `ARCV_DETER_DIRECTION`(:393)、`ARCV_EQ_IMP_NORMIZE`(:406)、
   `AZIM_AND_ARCV_EQ_IMP_PARA`(:412)、`LUNAR_DEFORM_INJ`(:509)、
   `COVEX_OF_LOFA_HALF_CIRCLE`(:3540/3553)、
   `INTERIOR_ANGLE_LEM_SLICING_FAN(2)`(:3782/3795)、`INTERIOR_AGL_EQ`(:3809)、
   `SUM_INTERIOR_AGL_LEMMA`(:3827)、`THE_SLICING_INTO_2_LEMMA`(:3847)、
   `EJRCFJD`(:4349)、`ALL_TO_THE_NONPARALLEL_PART`(:4619)。
3. 无新增/搬移 sorry；无被闭件语句改动；未消费仍 sorry 的件（由 axioms 干净反证）。

## 6. kit 删除面核对

`kit.diff`（`git apply --stat`）：**1 file changed, 511 insertions(+), 2 deletions(-)**。
两条删除行**全部**属于被闭件 `HAFL_CIRCLE_FORM_LOCAL_FAN`：

```
-    localFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv :=
-  sorry
```

（第一条同行补 `:= by` 后重新加入，故实际「语义删除」仅 `sorry` 一行。）
其余 511 行全为新增：R1 块 500 行（含 15 条 private + 1 条公开
`w2_slice_hyp_simple`）+ HAFL 证明体 11 行。
冻结语句（`HAFL_CIRCLE_FORM_LOCAL_FAN` 的全部假设/结论行、`HAFL2`）逐字未动
——`diff` 中这两行之外没有任何 `-` 行。

`patch -p1` 由 `HEAD:lean/Kepler/Text/LocalAuto6.lean` 复现出的文件与
`Work.lean` **逐字节相同**。

## 7. 预算自报

- 工具调用：约 42 次（含 6 次并行批）。
- 墙钟：约 28 分钟（04:33–05:01）。
- 并发：≤ 2 个 lean 进程；全部 `nice -n 19 lake env lean`；未用 `lake build`、
  未用 `auto_gate.sh`、未用地图仪器。
- 未触发 2-strike。
- 主仓：**零写入**（`git status` 干净；施工全部在 `/tmp/la6-hafl-r1-w2/`）。

## 8. 风险

1. **落库顺序**：`kit.diff` 以 `f51ed20b..4fd0fd4d` 的 LA6 为基；HEAD 仍在推进。
   落库前必须重跑 `git apply --check`（当前 OK）。
2. **`w2_slice_hyp_simple` 是公开件**（有意）：如果 LA6 后续用别的名字收编
   R1，需改名；15 条私有件随文件走，无命名冲突（整文件编译已验证）。
3. **`n` 的选择**：R1 用 `LOOP_SET_DETER_FIRTS_ELMS` 给出的**任一** `n < V.ncard`
   且 `rho^[n] v = w`（不要求极小），因此不依赖 `DETERMINE_FV` 内部量 `n₀`；
   工单估计里的「`n₀ < V.ncard` 暴露」这一风险点实际不存在。
4. **`HAFL2` 的 `fw` 侧**需要镜像 R1：`DETERMINE_FV` 的 w 版不存在，
   要重做枚举（`rho` 从 `w` 出发、终到 `v`），不能靠 `DETERMINE_FV` 直接转置。
5. 数值/几何前提（`hcol`、`hsub`）在 R1 中只经 `DETERMINE_FV` 使用一次，
   未引入新的几何事实。

## 9. 产物清单

```
~/c17_backup/lane_snapshots/la6-hafl-r1-w2/
  DELIVERY.md          本文件
  Evidence.md          R1 结构 / 逐条 evidence / 复现命令
  kit.diff             LA6 唯一改动（apply-check OK，511+/2-）
  Work.lean            patch 后的完整 LA6（4621 行，EXIT 0，14 sorry）
  Work_probe.lean      R1+R2+R3 的独立模块版（import LA6 olean，含 #print axioms）
  logs/work_compile.log  整文件编译日志（0 error，14 条 sorry warning）
  logs/axioms.log        三条 #print axioms
  logs/apply_check.txt   apply-check + HEAD + diffstat
```
