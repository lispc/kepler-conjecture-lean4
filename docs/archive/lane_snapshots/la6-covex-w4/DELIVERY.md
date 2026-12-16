# DELIVERY — lane `la6-covex-w4` — COVEX 链 + INTERIOR_ANGLE 族 + EJRCFJD 全闭

日期：2026-11-05　施工基线：HEAD `090ecc59`；收工时派车 HEAD `00651d07`
（`续346 发车: 池 3/5 = la37-mhaeyjn-w1 / la14-xiv-w18 / la6-covex-w4`）。
LA6 blob 在 `090ecc59` 与 `00651d07` 逐字节相同（sha256 `d51d5211…`），
kit 对收工工作树 `git apply --check` PASS。
产物：本目录 `Work.lean`（6392 行）、`kit.diff`（+647 / −16）、
`LocalAuto6.orig`（base）、`Check.lean`、`Evidence.md`、`logs/`。

## 1. 一句话结论

**LA6 的 COVEX→SUM→THE_SLICING→EJRCFJD 主链与 INTERIOR_ANGLE 族共 8 件全部闭**，
own-sorry **13 → 5**；8 件 `#print axioms` 均恰
`[propext, Classical.choice, Quot.sound]`（无 `sorryAx`、未消费任何仍-sorry 件）。
整文件 standalone `lake env lean` RC=0 / 0 error；kit 单文件 +647/−16，
删除面恰 8 条 `sorry` + 8 条 statement 末行 `:=`（改为 `:= by`），
base+kit 复现与 `Work.lean` 逐字节相同。

## 2. 闭件表

| 件（HOL 锚 local_lemmas1.hl） | Work.lean 行 | axioms |
|---|---|---|
| `COVEX_OF_LOFA_HALF_CIRCLE`（:3973，677 行） | 4772 | `[propext, Classical.choice, Quot.sound]` |
| `COVEX_OF_LOFA_HALF_CIRCLE2`（:4650） | 4994 | 同上 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN`（:4988） | 5240 | 同上 |
| `INTERIOR_ANGLE_LEM_SLICING_FAN2`（:5121） | 5326 | 同上 |
| `INTERIOR_AGL_EQ`（:5148） | 5353 | 同上 |
| `SUM_INTERIOR_AGL_LEMMA`（:5212） | 5440 | 同上 |
| `THE_SLICING_INTO_2_LEMMA`（:5580） | 5598 | 同上 |
| `EJRCFJD`（:5967） | 6103 | 同上 |

- `logs/axioms.log`：8 行 `depends on axioms` 全部标准三，`grep -c sorryAx = 0`。
- 整文件编译：`logs/workcheck_final.log`，RC=0，0 error，5 条
  `declaration uses 'sorry'`（基线 `logs/baseline.log` 为 13）。
- own-sorry 位置（收工）：393 / 406 / 412 / 509（早期解析巨人）与 6390
  （`ALL_TO_THE_NONPARALLEL_PART`）；无 sorry 搬移、无新 sorry。

## 3. 证明架构（按件）

`COVEX_OF_LOFA_HALF_CIRCLE` 未逐行搬 HOL 的 677 行，而是用**本波已解锁的
`MONO_AZIM_AS_BTA_I_p2` + 原扇凸性 `hcl.2` + `HAFL_CIRCLE_FORM_LOCAL_FAN`** 重组：

- `w4c_determine_fv2` 给 `fv` 枚举；`POINTS_IN_HAFL_CIRCLE` 给
  `vPrime = {ρ^[i]v | i ≤ n}`。
- 每个 slice dart `p∈fv` 只有三类：内点 `(ρ^m v, ρ^{m+1}v)`（1≤m<n）、
  首 dart `(v,ρv)`（closing 邻点 `w`）、对角 dart `(w,v)`
  （closing 邻点 `ρ^{n-1}v`）；slice 局部扇给出
  `rho_fv`/`ivs_fv` 与 `azimInFan`/`wedgeInFanGe` 的二维化
  （`DETER_RHO_NODE`、`IVS_RHO_NODE1_DETE`、`AZIM_IN_FAN_RHOND_IVS_RHOND`、
  `WEDGE_IN_FAN_RHOND_IVS_RHOND`）。
- 内点直接取 `hcl.2` 的 `V ⊆ wedgeGe 0 (ρ^m v) (ρ^{m+1}v) (ρ^{m-1}v)`
  与 `IN_V_IMP_AZIM_LESS_PI`；首 dart 的 wedge 用 `MONO` at `v`
  的 `bta_i ≤ bta_n`，π 界用 `bta_n ≤ bta_{K-1} = IVS ≤ π`。
- 对角 `(w,v)` 用 `MONO` at `w`（`v = ρ^{n'}w`，`ivs w = ρ^{K-1}w`）
  与两次 `sum4_azim_fan` 把 `azim 0 w v ·` 化为 `bta` 差，得
  `bta_{i+n'} - bta_{n'} ≤ bta_{K-1} - bta_{n'}`；`z = w` 分支由
  `w4c_azim_vertex_last`（末点=轴顶点 ⇒ azim=0）收口。
- `COVEX2` 是 `(v,w)` 换参 + `Set.pair_comm` 运输（同 HAFL2 车道 idiom）。
- `INTERIOR_ANGLE_LEM_SLICING_FAN` 按 HOL 路线：`DETERMINE_FV2` 枚举两侧，
  slice 的 `rho/ivs` 取 `ρ`/closing 点，最后 `sum4_azim_fan` +
  `hcl.2` 在 dart `(v,ρv)` 的 wedge 上取 `azim 0 v (ρv) w ≤ azim 0 v (ρv) (ivs v)`。
  `…FAN2` 由 `v↔w` 换参实例化。`INTERIOR_AGL_EQ` 由枚举 + `DETER_RHO_NODE`/
  `IVS_RHO_NODE1_DETE` 直接化到同一 `azim`。
- `SUM_INTERIOR_AGL_LEMMA` 按 HOL 的三段分解
  `{i<K} = {0<i<n} ∪ {n<i<K} ∪ {0,n}`：`CONDS_IN_V_PRIME_NUM(2)` 给出
  两个 slice 顶点集，`INTERIOR_AGL_EQ`（含换参）在内部替换角，
  端点由 `INTERIOR_ANGLE_LEM_SLICING_FAN2` 合并。因 `TameLp` 不在 LA6
  import 锥内，`SUM_UNION`/`SUM_CLAUSES` 以 6 个 private `w4c_setSum_*` 复证。
- `THE_SLICING_INTO_2_LEMMA` / `EJRCFJD` 为三 conjunct 直接装配；
  `EJRCFJD` 的 `hcol` 由已闭的 `PROVE_THE_SLICE_ASSUMPTION` 现取，
  `h` 由 `CVX_LO_IMP_LO hcl` 现取。

## 4. 新增 helper（全部 `private`，前缀 `w4c_`，先 grep 全库确认未占用）

| helper | 作用 |
|---|---|
| `w4c_card_two_hafl` | `n+n'=V.ncard`（`CARD_V_TWO_HAFL_CIRCLE` 在 COVEX 之后声明，局部复证） |
| `w4c_determine_fv2` | `fv` 干净枚举（`DETERMINE_FV2` 在 COVEX 之后声明，局部复证） |
| `w4c_azim_vertex_last` | `azim x v u v = 0`（末点等于轴顶点） |
| `w4c_slice_dart_convex` | slice dart 两 conjunct 的通用接口 |
| `w4c_setSum_union_disjoint` / `_insert` / `_empty` / `_singleton` / `_pair` / `_congr` | `setSum` 局部工具箱（`TameLp` 公共版不在 import 锥） |

未新增 import；未改任何既有 statement；未删除任何 docstring。

## 5. kit 删除面核对

`git apply --stat`：**1 file changed, +647 / −16**；`grep '^+' kit.diff | grep -c sorry = 0`，
`grep '^+' | grep -c '^+import' = 0`。16 条删除行逐行为：

```
-    convexLocalFan_p2 (vPrime_p2 V fv) (ePrime_p2 (E ∪ {{v, w}}) fv) fv :=   (COVEX)
-  sorry
-      convexLocalFan_p2 (vPrime_p2 V fw) (ePrime_p2 (E ∪ {{w, v}}) fw) fw := (COVEX2)
-  sorry
-    interiorAngle1_p2 0 fv v + interiorAngle1_p2 0 fw v = interiorAngle1_p2 0 FF v := (INTERIOR1)
-  sorry
-      interiorAngle1_p2 0 fw w + interiorAngle1_p2 0 fv w = interiorAngle1_p2 0 FF w := (INTERIOR2)
-  sorry
-        interiorAngle1_p2 0 FF ((rhoNode1_p2 FF)^[i] v) :=                  (AGL_EQ)
-  sorry
-            (fun i => g i * interiorAngle1_p2 0 fw ((rhoNode1_p2 FF)^[i] v)) := (SUM)
-  sorry
-              (fun i => g i * interiorAngle1_p2 0 fw ((rhoNode1_p2 FF)^[i] v))) := (THE_SLICING)
-  sorry
-              (fun i => g i * interiorAngle1_p2 0 fw ((rhoNode1_p2 FF)^[i] v))) := (EJRCFJD)
-  sorry
```

即仅 8 条 `sorry` + 8 条闭件 statement 末行 `:=`（新增侧均为 `:= by`）；
没有任何其它 `-` 行 ⇒ statement 与既有证明逐字未动。

`git apply --check -p1` @ 收工工作树（LA6 = HEAD `00651d07` blob）**PASS**；
隔离目录 base+`patch -p1` 后与 `Work.lean` `cmp` **IDENTICAL**
（`logs/patch_apply.log`、`Evidence.md` §3）。

## 6. 跳过项（本轮不施工）

| 件 | 理由 |
|---|---|
| `ALL_TO_THE_NONPARALLEL_PART` | MHAEYJN 形变连续性巨人；同名件在 LA2/LA17/LA37，正由 `la37-mhaeyjn-w1` 方向攻，按车道令跳过避免撞车。 |
| `LUNAR_DEFORM_INJ` | lunar-deform bank（LA37 MHAEYJN 上游同章）；LA37 在飞，本轮不碰。 |
| `ARCV_DETER_DIRECTION` | 早期解析巨人；conds2-w9 侦察确认缺 `NOT_EQ_IMPCOS_ARC`/`COLLINEAR_SCALE_ALL` 等未移植件，无绿依赖路线。 |
| `ARCV_EQ_IMP_NORMIZE` | 同上（arcV/normize 解析巨人），无现成上游。 |
| `AZIM_AND_ARCV_EQ_IMP_PARA` | 同上（azim+arcV 联合巨人）。 |

## 7. 预算自报

- 工具调用 ≈ 112 / 120；墙钟 ≈ 07:56 → 08:22，约 **26 min / 3 h**。
- standalone `nice -n 19 lake env lean` 整文件编译 14 次（基线 1 + 迭代 12 + 终版 1），
  **并发 1**；未用 `lake build`、`auto_gate.sh`、官方地图仪器。
- 收敛：INTERIOR_AGL_EQ 2 轮、INTERIOR1 2 轮、SUM 2 轮、COVEX 5 轮
  （均为同一数学路线的编译修正，无第二策略）、COVEX2/THE_SLICING/EJRCFJD 首轮。
- 未触发 2-strike（无换路线重攻）。

## 8. 风险

1. **重复代码**：`w4c_card_two_hafl`/`w4c_determine_fv2` 分别与文件后方的
   `CARD_V_TWO_HAFL_CIRCLE`/`DETERMINE_FV2` 同体；`w4c_setSum_*` 与
   `TameLp` 公共版同体。均在 LA6 内 `private`，合入后可按需去重
   （把公共件上移或让 LA6 import 公共 setSum 模块）。
2. **COVEX 证明依赖 `MONO_AZIM_AS_BTA_I_p2` 的 `hcol` 面**：MONO 需要
   `∀ z∈V, z≠v0 → ¬Collinear {0,v0,z}`，本证明从 `hcol`（只约束 z∈{v,w}）
   以 `hcol v z`/`hcol w z` 取得；若后续 `hcol` 语义收窄会失效。
3. **W 侧 `sum4_azim_fan` 的参数序**：`hbwn'`/`hbwK` 的方向（`bw` 值 ↔ 裸
   `azim`）是敏感点；改动 `bw` 定义时须同步 4 处 `dsimp only [bw]`。
4. **HEAD 飞行**：施工期派车 HEAD `090ecc59 → 00651d07`（LA6 blob 未变）；
   kit 已对收工工作树 apply-check。主仓 `git status` 的
   `M lean/Kepler/Text/LocalAuto14.lean` 是 `la14-xiv-w18` 车道的在飞改动，
   本车道未读写该文件；LA37 亦未触碰。
