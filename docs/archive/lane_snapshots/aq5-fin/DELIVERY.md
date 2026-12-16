# DELIVERY — lane `aq5-fin`（AQ5 叶收口，normal_list 合取 5 / node 闭包）

- **结论**：`theorem aq5 (L : fgraph ℕ) (hL : GoodList L) : aq5Concl L hL` **真证落地**
  （HOL `AQ5_concl`，AQ56.hl:129-:135）。塔真证 7/13 → **8/13**（待编排者落库对表）。
- **patch base**：`e0ddaf60`（2026-11-09；patch 只**新增一个文件**，任意 HEAD 可
  `git apply --check`）。
- **lane 工作区**：`/tmp/aq5-fin/`；lean `v4.32.2`（`lake env printenv LEAN_PATH` + 镜像 root 岛协议）。
- **交付物**：`patch_aq5.diff`（357 行）、`JcajyduAqLeaf5.lean`（351 行）、`logs/`（4 轮编译
  日志 + API 探针 + 侦察探针）、本文件、`Evidence.md`。

## §1 文件构成（351 行 = 头注 66 + import/骨架 21 + 五件代码 220 + 文档注释/空行 36 + 收尾/探针 8）

| § | 公开件 | 性质 | 代码行 | 结论形 / 用途 |
|---|---|---|---|---|
| 1 | `aq5_nodeCoverSelfNdSpine` | **新公开件（通用）** | 39 | `x ∈ darts ⇒ node x ⊆ {y | y = x ∨ y ∈ ndSpine L x}`；AQ12/AQ13 复用 |
| 2 | `aq5_rCover` | 新 | 14 | `r ⊆ f1 ∪ f2`（`betwnCases` 四支 + `aq1e_betwnSubset`） |
| 3 | `aq5_oldSubNew` | 新 | 14 | `N = N₁ ++ r :: N₂` + `r ⊆ s2 ∪ s1` ⇒ 旧 flatten ⊆ 新 flatten |
| 4 | `aq5_windowNode` | 新 | 31 | 窗口两式：`new2` 与 `(new2.map ndSpine).flatten` 的 node 闭包都落 `Nfl` |
| 5 | **`aq5`** | 主证 | 122 | `aq5Concl` 全式（final 2 行 + ¬final 六路） |

**行数预算**：开工清单估 150–175，实测 **351**（+100%）。原因：六路拆分按批准要求
**逐层显式给 `l₂`**、长 split 表达式不抽象（不用 `set`、不一条 `simp` 硬压），
窗口两式的目标表表达式在 5 处重复写出。未截断、未凑数、未降标准；仍在单波
≤450 预算内（余 ~100）。

## §2 N1 模周期证明梗概（AQ12/AQ13 复用要点）

`aq5_nodeCoverSelfNdSpine`：`x ∈ darts` 时 `node x ⊆ {x} ∪ ndSpine x`（`ndSpine L x` =
`(range' 1 (sz-1)).map (fun i => (nList L)^[i] x)`，`sz = filter 长`）。**不需要 IsRestricted**。

1. `hsz : sz = (node x).ncard`（`szEqNodeCard`）；`hNc : 0 < (node x).ncard`
   （`Set.ncard_pos` + `orbitMap_finite` + `mem_orbitMap_self`；
   **autoParam 显式给证人**，规避 AGENTS §7.1 #15 的静默 sorryAx）。
2. `hstep : (nList L)^[Nc] x = x`：`nListPowEqNodeMapPow` 换成 Perm 幂，
   再用 `pow_card_node_apply_self`（Hypermap:6400）。
3. `hmult : ∀ k, (nList L)^[Nc * k] x = x`：对 `k` 归纳，`Nat.mul_succ` +
   `Function.iterate_add_apply`（`f^[m+n] x = f^[m] (f^[n] x)`）+ `hstep`。
4. `hred : (nList L)^[n] x = (nList L)^[n % Nc] x`：
   `conv_lhs => rw [← Nat.mod_add_div n Nc]`（**注意方向**：`mod_add_div` 是
   `m % k + k * (m / k) = m`，与 `div_add_mod` 的 `n * (m/n) + m%n = m` 不同，
   选错了 `iterate_add_apply` 就匹配不上）+ `iterate_add_apply` + `hmult`。
5. 二分：`n % Nc = 0 ⇒ y = x`；否则 `r := n % Nc ∈ [1, Nc-1] = [1, sz-1]`，
   `ndSpine` 的 `List.mem_range'` 形 `m ∈ range' s n step ↔ ∃ i < n, m = s + step*i`
   （**三参形**，取 `i = r-1`），块元 `(nList L)^[r] x` 即 `y`（`rfl`）。

> 若下游要 `ndSpine` 的满轨道形（含 x），只需把 `r = 0` 支也塞进 `range'`
> （等价 HOL `upt 1 sz` 的双闭形），本引理与全部下游不用改。

## §3 主证结构（六路，逐层显式 `l₂`）

`hflat : (ntrans 1).flatten = (N₁.flatten ++ s2) ++ N₂.flatten ++ s1`，外层先
`List.mem_append.mp` 拆成 `X = (N₁.flatten ++ s2) ++ N₂.flatten` 与 `s1`，再拆
`N₁.flatten ++ s2`，再对 `s2`/`s1` 用 `hs2eq`/`hs1eq` 拆出 `f2/new2`、`new1.reverse/f1`：

| 路 | d 所在 | 收口 |
|---|---|---|
| 1 | `N₁.flatten` | `hN1sub` → `holdNode`（旧表转移） |
| 2 | `f2`（⊆ `r`） | `aq1c_f2SubR` → `holdNode` |
| 3 | `new2` | `hnew2Node`（§4 第一式） |
| 4 | `N₂.flatten` | `hN2sub` → `holdNode` |
| 5 | `new1.reverse` | `List.mem_reverse.mp` → `hnew1Node`（§4 第二式） |
| 6 | `f1`（⊆ `betwn r y z`） | `aq1f_f1SubBetwn` + `memBetweenOfMem` → `holdNode` |

`holdNode` = `hm.1.2.1.2.2.2.2`（旧 `NormalListSpine` 的 node 闭包）+ `hold`
（§3 的旧⊆新）；final 支 = `ntransId` + 同一投影（2 行）。

## §4 相对开工清单的偏差（均属实现层，不改结论）

1. **多落一件** `aq5_oldSubNew` 的姊妹件 `aq5_windowNode`（清单里 N1 的"窗口两式"
   原计划 inline 进主证；抽出后主证六路各自一行，且窗口两式可被 AQ12/AQ13 复用）。
2. `aq5_rCover` 的结论用**两段析取**（`f1` vs `f2`）而非 `∈ f1 ∪ f2` 的 Set 形——
   主证直接消费析取；HOL 同。
3. 未用 `set` 抽象长表达式（保持六路拆分的显式 `l₂`，见 §1 行数说明）。
4. `hy1z` 由 `aq1_nextElYNeZ` 现取（同一件，仅包一层 λ 以统一 `nextEl r y` 形）。

## §5 机器证据（摘要；原样见 `Evidence.md`）

1. 岛协议：**RC=0**，`grep -c error` = **0**，olean 279,856 bytes。
2. 5/5 探针：`aq5_nodeCoverSelfNdSpine` / `aq5_rCover` / `aq5_windowNode` / `aq5` =
   `[propext, Classical.choice, Quot.sound]`；`aq5_oldSubNew` = **`[propext]`**（更干净）。
3. comment depth max=1 / final=0；禁词仅头注 + 审计锚；零新增定义、零陈述改动。
4. `git apply --check`（真实 HEAD `e0ddaf60`）PASS；temp repo 应用后**逐字节相同**
   （md5 `4b6ffd97…`）；主仓 `git status` 无本 lane 条目。
5. 编译前 `ps aux | grep 'lake env lean'` = 0（单编译纪律）。

## §6 编译轮次（调试轨迹，供复盘）

- r1（6 error）：`hred` 漏写 `x` 应用（写成函数等式）；`rCover` 用 `▸` 触发 set-builder
  变量遮蔽；`hy1z` 漏 `r`（`nextEl (lYSpine …)` 当成列表）。
- r2（2 error）：`List.mem_append_right` 的显式首参是 **`l₁`**（不是 `l₂`）——写成 `[z]`
  错位；`hy1z` 同上。
- r3（4 error）：`rCover` 两析取**左右颠倒**（f1→s1、f2→s2）；`hwinIn`/`hwinBlk` 的
  `rw [hs·eq]` 放在内层子目标上（结构错位，改为先 `have hdS2/hyS1` 再外层
  `mem_append_*`）。
- r4：**RC=0 / 0 error / 5 探针全过**。

## §7 UNRESOLVED

- 无。5 条目标题全真证、零新增公理、零 sorry、零陈述改动。
- 备注（非本 lane）：`aq5` 的 `NdSpine` 覆盖引理 §1 已按批准落成**公开件**，
  AQ12/AQ13 可直接消费；另建议把 §2 的 `Nat.mod_add_div` 方向坑记入 §7.1
  （`mod_add_div` vs `div_add_mod` 一个用错就匹配不上 `iterate_add_apply`）。
