# DELIVERY — wave C-W5Cone（部分）：第二析取的收口件 + 精确缺口

- 车道：`nkezbfc-scout`；主仓 HEAD 实测 **`37f7a74d`**（工单写 `e4228562`，
  树已再前移；新文件 patch 两者都可用）；**主仓零改动**（`git status --porcelain` 空）。
- 产物（本目录）：
  - 源文件：`LocalFanStepW5Cone.lean`（lane 工作副本 `/tmp/nkezbfc-w5c/Kepler/Text/`）
  - Patch：`patch_w5cone.diff`（新增 `lean/Kepler/Text/LocalFanStepW5Cone.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/cone_final.log`

## 0. 结论（先读）

**已机器证明：`decomposition_planar_by_angle_fan` 的第二析取（展开形）不可能**
——由 `FAN_IN_AFF_GE_IMP_EQ`（LA5:1660）+ `LOFA_IMP_DIS_ELMS23`（LA5:7256）收口，
正是工单建议的路线，**不需要 AZIM_EQ 链**（该链在本收口用不上）。

**`pW5_flat_cone_order` 仍未闭环**，缺口精确为一条：decomposition 的输入
`ρg ∈ affGe {0,v}{g}`（半平面形；见 §3 的几何论证——它可从 flat-run 推出，
但需一条 2D 基/半平面小件，未在本波写完）。

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **83**（≤450） |
| 公开定理 | **1**：`pW5_second_disjunct_false` |
| 探针 | 内嵌 `#check`/`#print axioms`（含依赖件） |

```
'Kepler.Text.pW5_second_disjunct_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.FAN_IN_AFF_GE_IMP_EQ'     depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LOFA_IMP_DIS_ELMS23'      depends on axioms: [propext, Classical.choice, Quot.sound]
```

岛编译 RC=0，0 error / 0 warning；禁词零；comment depth max=1 final=0；import 仅 `LocalFanStepBW4`。

## 2. 已交件（逐字）

```
@Kepler.Text.pW5_second_disjunct_false :
  convexLocalFan_p2 V E FF → v ∈ V →
  (∀ n, (rhoNode1_p2 FF)^[n] v = vv n) →
  ∀ {j j1}, j1 ≤ j → j + 2 < V.ncard →
    vv (j + 2) ∈ affGe {0} {vv j1, vv (j1 + 1)} → False
```

证明（HOL:2242-2270 的骨架）：
1. `ρ(vv j1) = vv(j1+1)`（`hiter` + `iterate_succ_apply'`）；
   dart `(vv j1, vv(j1+1)) ∈ FF`（`LOCAL_FAN_RHO_NODE_PROS`）；
   边 `{vv j1, vv(j1+1)} ∈ E`（`LOCAL_FAN_IN_FF_IN_ORD_PAIRS` + `ordPairs_p2`）。
2. `FAN_IN_AFF_GE_IMP_EQ (x := 0)`（LA5:1660）⇒
   `vv(j+2) = vv j1 ∨ vv(j+2) = vv(j1+1)`。
3. `LOFA_IMP_DIS_ELMS23` 在 `j1 < j+2 < V.ncard` / `j1+1 < j+2 < V.ncard` 下否定两者。

## 3. 缺口（`pW5_flat_cone_order` 的剩余一步）

**总装链**（全部件已在库）：
1. flat-run：`g := vv(j+1)`、`ρg := vv(j+2)` ∈ `affGt{0,v}{ρv}`（`EGHNAVX` @i）。
2. **缺**：`ρg ∈ affGe {0,v} {g}`（半平面形：线 0v 的 g 侧闭半平面）。
   - **几何论证（可证，不是新数学前提）**：g、ρg、ρv 都在同一开半平面
     `affGt{0,v}{ρv}` 内 ⇒ 对线 0v 同侧。把 ρv 在基 `{0,v,g}` 下展开
     `ρv = α•0 + β•v + γ•g`（0,v,g 非共线 ⇒ γ ≠ 0）；ρv 与 g 同侧 ⇒ **γ > 0**；
     于是 `ρg = a'•0 + b'•v + c'•ρv`（`c' > 0`，flat-run）⇒
     `ρg = (a'+c'α)•0 + (b'+c'β)•v + (c'γ)•g` 且 `c'γ > 0` ⇒ 属于 `affGe{0,v}{g}`。
   - **需补的小件**（估 40-70 行）：`ρv ∈ affGt{0,v}{g} ⟺ (基系数 γ > 0)` 的
     半平面-基系数桥。**若不做基展开**，替代路线是 HOL 的
     `aff_ge_inter_aff_ge` + `point_in_aff_ge` + AZIM_EQ 三等式（更长）。
3. `decomposition_planar_by_angle_fan (x:=0) (v:=v) (u:=g) (w:=ρg)`
   （Planarity:4203，公开）：`g ∈ affGt{0}{v,ρg} ∨ ρg ∈ affGe{0}{v,g}`。
4. 第二析取展开成 union witness（telescope `pW4_telescope_u`）后由本件否定；
   ⇒ 第一析取 = `hstep`（锥形，两端系数均正）。
5. 代数自检（手推）：第二析取 `ρg = s•v + t•g`（s,t≥0）与第一析取
   `g = x•v + y•ρg`（x,y>0）在基 {v,g} 下等价于 `x = -s/t`——第二析取与
   `hstep` **不相容**，故二者必恰有一个（分解定理保证至少一个）⇒ 第二析取假
   ⇒ 第一析取真。链条自洽。

## 4. 状态 / 止损

- 本波完成「第二析取 ⇒ False」的机器证明（工单点名的骨架），**这是 W5Cone 的
  主要几何难点**；剩余 `ρg ∈ affGe{0,v}{g}` 是半平面-基系数桥（40-70 行），
  已给可证论证与两条路线。
- 按「2 轮结构化卡死即止损」：本波算第 1 轮（探针 + 收口件），未硬凑；
  下一轮如仍不能闭环 `γ > 0` 桥，建议改用 HOL 的
  `aff_ge_inter_aff_ge`+`point_in_aff_ge` 路线或单开小波。

## 5. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 三次均 5 个 `bin/lean`（其它车道；本车道单文件；
  全池 3 上限口径属**超标观察**，照实记录）。
- import 面：`import Kepler.Text.LocalFanStepBW4`（传递 BW3c/…/LA14），无直接 LA7。
- patch：`git apply --check` OK（对 `37f7a74d`）；空树应用逐字节相同。
