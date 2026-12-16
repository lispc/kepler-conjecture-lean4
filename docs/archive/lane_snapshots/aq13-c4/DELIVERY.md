# DELIVERY_W4a2c4 — AQ13 `lp=z1 ∧ p∉parts r` 支收口（HOL AQ13.hl:1525-1562 六步）

- 车道 `/tmp/aq13-c4/`；基线 **HEAD = `a1e856d2`**。
- 交付件：`Kepler/Text/TameSpine/JcajyduAqLeaf13W4a2c4.lean`（**82 行**，含头注/docstring；硬上限 120）。
- 机器结果：**RC=0，error 0，warning 0**；`#print axioms` = **标准三**
  `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）；禁词仅 `#print axioms` 审计行；
  注释 depth 1 收 0（`/-`×2 / `-/`×2）；主仓 tracked 零改动。
- `patch.diff` 带 `lean/` 前缀；对 **`git archive a1e856d2` 解包树 `git apply --check` = PASS**。
- 日志：`logs/W4a2c4_compile.log`（编译）、`probe.log`（六步载体 `#check`）。

## §1 定理

```lean
theorem aq13w4a2c4_eListMemSListLast
    (L : fgraph ℕ) (hL : GoodList L) (hgn : GoodListNodesTl L hL)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedListSpineFull hL N r x) (hf : ¬finalListSpine L r)
    (hnf : ¬finalListSpine L (rtransSpine L N r x 1))
    {y : ℕ × ℕ} (hyz1 : y = prevEl r (lZSpine L N r x))
    (hzy : lZSpine L N r x = fList L (eList y)) :
    eList y ∈ sListSpine L (rtransSpine L N r x 1) x
```

= HOL 1525-1562 的**左析取项** `MEM (e_list lp) (s_list rtr x)`（`lp = z1`）。
W4b 主装以 `List.mem_append.mpr (Or.inl …)` 接主目标
`eList y ∈ sListSpine L rtr x ++ FinalDartListSpine L N'`。
`p∉parts r` 本身**不进六步**（六步只吃 `lp=z1` 与 `z=fList(eList y)`，两者由 W4b 的
`conditionLastParts` 前置链供给）；故本件按核心闭包交付，不挂 p/parts 空前提。

## §2 六步落点（HOL → Lean）

| # | HOL 1525-1562 | Lean 载体 | 备注 |
|---|---|---|---|
| 1 | `good_list_e_list z1` | `goodListEList`（TameList5:336） | `hyd`←`hyz1`+`prevEl_mem_of_mem`+`normalListListOfDarts` |
| 2 | `f_list_power_next_el`+`MEM_POWER_NEXT_EL` | `memPowerNextEl`（JcajyduBetwnBase:138）+ `fList` 定义 | `fList L d = nextEl (findFaceDarts L d) d` 定义级，`k=1` 免幂引理 |
| 3 | `mem_find_face_imp_faces_eq z x` / `z (e_list z1)` | `aq10_memFindFaceImpFacesEq`（Leaf10:47） ×2 | 得 `findFace (eList y) = findFace x` |
| 4 | `prev_next_id (e_list z1) f` | **`Kepler.Text.TameLp.prevEl_nextEl`**（TameLp:4921） | `nextPrevId` **树内不存在**（工单名勘误）；HOL `Seq2.prev_next_id` 即此件 |
| 5 | `betwn f y z = []` 二支 | `betwnNil`（TameList53:175）/ `nextLastBetwn`（JcajyduBetwnBase:217）+ `getLast!_mem` | nil 支 → `nextEl f y = z`；非空支 → `nextEl f (LAST betwn) = z` |
| 6 | ⑦ / ⑭ | `aq13w1_yMemSListRtrans`（W1:626）/ `aq13w1b_betwnMemSListRtrans`（W1b:42） | nil 支 `eList y = l'Y` 走 ⑦；非空支 `eList y = LAST betwn` 走 ⑭ |

`probe.log` 实测：`goodListEList` / `fListPowEqNextElPow` / `memPowerNextEl` /
`aq10_memFindFaceImpFacesEq` / `betwnNil` / `prevEl_nextEl` 均命中；
`Kepler.Text.TameSpine.nextPrevId` = **Unknown identifier**（唯一工单名偏差）。

## §3 状态与边界

- 分支表：`lp≠z1` ✅ `fe50291a`；`lp=z1 ∧ p∈parts r` ✅ `aq13w4a2c_lastOfPartOfMemParts`（`6dadedd6`）；
  `lp=z1 ∧ p∉parts r` ✅ **本件**。
- 剩 **W4b 主装**（F/S 两窗口 + 主证装配）。**W4 落库前不宣称 aq13 收口。**
- 观察（非本车道所为）：开工后主仓出现 ` M lean/Kepler/Text/TameLp.lean`（本车道只读该文件，
  未写；patch 校验用 `a1e856d2` 归档树，不受影响）。
