# DELIVERY — wave C-W4b（部分交付 + 止损交班）：dart 级边成员 + `hstep` 路线

- 车道：`nkezbfc-scout`（stepB 指定车道，W4b 批）；主仓 HEAD `05dceacf`；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW4b.lean`（lane 工作副本 `/tmp/nkezbfc-w4b/Kepler/Text/`）
  - Patch：`patch_w4b.diff`（新增 `lean/Kepler/Text/LocalFanStepBW4b.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/w4b_final.log`

## 0. 状态一句话（先读）

**W4b 未按整波交付，按 AGENTS §7 止损交班**：本件只交 **W4b-ii 的边成员片段**
（`pW4b_iter_ee_mem`，HOL:2242-2270 的可用部分，1 件 / 49 行 / 标准三）；
**W4b-i（`hstep` 推导，HOL:2184-2242）未完成**——decode 到关键分叉点但未闭环，
不硬凑（详见 §3）。W4a 的 `pW4_telescope_u` 槽形无需改动。

## 1. 件数 / 行数 / axioms

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **49**（≤450） |
| 公开定理 | **1**：`pW4b_iter_ee_mem` |
| 探针 | 内嵌 `#check` + `#print axioms` |

```
'Kepler.Text.pW4b_iter_ee_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**标准三**。

## 2. 已交件

```
@Kepler.Text.pW4b_iter_ee_mem :
  localFan_p2 V E FF → v ∈ V →
    (∀ n, (rhoNode1_p2 FF)^[n] v = vv n) → ∀ n, vv n ∈ EE_p2 (rhoNode1_p2 FF (vv n)) E
```

路线：`ρ(vv n) = vv(n+1)`（`hiter` + `iterate_succ_apply'`）；
`LOCAL_FAN_ITER_RHO_NODE_IN_V` 给 `vv n, ρ(vv n) ∈ V`；
`LOFA_IMP_EE_TWO_ELMS` 给 `EE (ρ(vv n)) E = {ρ(ρ(vv n)), vv n}` ⇒ `vv n` 在其中。
（HOL:2242-2270 的 SET_RULE 分支，逐字对应。）

## 3. W4b-i（`hstep` 推导）的卡点与路线（**未完成**，交班）

目标（W4a 的 `pW4_telescope_u` 槽）：

```
hstep : ∀ n, 0 < n → n + 1 ≤ i → vv n ∈ affGt ({0} : Set V3) {v, vv (n + 1)}
```

（锥形：两端系数均正。HOL:2163 的 MATCH_MP_TAC 留下的子目标，HOL:2184-2242 证明。）

**已确认的 Lean 主路线**（与 HOL 2223-2241 对应）：

1. `g := vv(j+1)`、`ρg := vv(j+2)`。由 W4a `pW4_flat_run`（flat-run 集合包含）
   得 `g, ρg ∈ affGt {0,v}{ρv}`（`EGHNAVX` 第一条件式 @i）。
2. `AFF_GT_SUBSET_AFF_GE` ⇒ `ρg ∈ affGe {0,v}{g}`。
3. `decomposition_planar_by_angle_fan (x := 0) (v := v) (u := g) (w := ρg)`
   （Planarity:4203，**公开、已落**）给
   `g ∈ affGt {0}{v, ρg} ∨ ρg ∈ affGe {0}{v, g}`。
   **第一析取即 `hstep`**。
4. **卡点**：第二析取（`ρg ∈ affGe{0}{v,g}`）的排除（HOL:2231-2241）未 decode 完：
   HOL 用 telescope 的 union 恒等式把 `affGe{0}{v,g}` 展开为
   `UNIONS_{j1≤j} affGe{0}{vv j1, vv(j1+1)}`，再对成员逐项 RESA/STRIP；
   其与「ρg 的指标在 j+2」的冲突如何闭合（是否需 `LOFA_IMP_DIS_ELMS` 的
   角度单调性 + `sum4_azim_fan`）未定。
   **下一步建议**：先写 20-30 行探针把第二析取在 Lean 里打成可判定的目标
   （例如反设 `ρg ∈ UNIONS_{j1≤j}` 取 witness 后看是否能直接撞
   `azim 单调/`0<i` 的边界），再决定是补一条 azim 单调引理还是走别的分解。
   **禁止**为了闭环引入新公理或改陈述。

**当前状态判定**：W4b-i 属 HIGH 风险、需 1-2 轮结构性推进；
按 §7 在本波止损（不硬凑），把路线与卡点完整交出。

## 4. W5a 镜像归纳接线（`vv j1 ↦ vv(k-j1-1)`）

W5a（HOL 2271-2405，w 侧前半）的 telescope 与 W4a 完全同构，只需镜像指标：

- u 侧：`affGe {0}{v, vv(j+1)} = ⋃_{j1≤j} affGe {0}{vv j1, vv(j1+1)}`；
- w 侧：`affGe {0}{v, vv(k-1-j)} = ⋃_{j1≤j} affGe {0}{vv(k-1-j1-1), vv(k-1-j1)}`
  （HOL:2346）。
- 步进同为 `AFF_GE_EQ_AFF_GE_UNION_p9`，`h4` 为对应锥形
  `vv(k-1-j1) ∈ affGt {0}{v, vv(k-1-j1-1)}`（w 侧要证，方向与 u 侧相反）。
- 基 `j=0`：`affGe {0}{v, vv(k-1)} = affGe {0}{vv(k-2), vv(k-1)}`？不——
  按 HOL 的 pair 是 `{vv(k-j1-1), vv(k-j1)}`，j1=0 给 `{vv(k-1), vv(k)}`，
  `vv k = v`（周期），故基为 `affGe {0}{v, vv(k-1)} = affGe {0}{vv(k-1), v}`
  ——需要 `vv k = v` 的周期件（`LOFA_IMP_ITER` 或 `ITER_CARD` 族）。
  **W5a 开工前先把 `vv k = v` 的公开件 `#check` 一遍**（W4b-i 也需要它）；
  若无公开件，先补 5-10 行。
- 本件 `pW4b_iter_ee_mem` 对 w 侧同样适用（w 侧 dart 的边成员），无需改。

## 5. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**（注释里只出现桩名/状态说明）。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 池并发：编译前 `ps` 显示 5 个 `bin/lean`（其它车道；本车道单文件，
  AGENTS §3 全池上限 3 的口径下属**超标观察**，已在日志记录；最终编译 RC=0、
  0 error / 0 warning）。
- import 面：`import Kepler.Text.LocalFanStepBW4`（传递 BW3c/…/LA14），无直接 LA7 import。
- patch：`git apply --check` OK；空树应用后与 lane 源文件逐字节相同。

## 6. 账本

- W4a 已落；W4b 部分（`pW4b_iter_ee_mem` 落、`hstep` 未落）。
- 下一步优先级建议：**W4b-i（hstep）卡点攻坚**（1-2 轮，先做 §3 第 4 步的
  20-30 行判定探针）> W5a（依赖 `vv k = v` 与 W4b-i 的镜像）> W5b > W6。
