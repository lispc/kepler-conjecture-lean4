# DELIVERY — lane `aq4-fin` W1（AQ4 叶：行内走步引擎）

- **结论**：W1 六件 + 跨车道接口件 + 别名共 **9 项公开件全部真证落地**，文件 324 行；
  **E3 未触发止损**（E3a 21 行 + E3b 45 行，远低于 80 行线）。
- **patch base**：`ccd51c85`（2026-11-09；patch 只**新增一个文件**，任意 HEAD 可 `git apply --check`）。
- **lane 工作区**：`/tmp/aq4-fin/`；lean `v4.32.2`（镜像 root 岛协议）。
- **交付物**：`patch_aq4w1.diff`（330 行）、`JcajyduAqLeaf4W1.lean`（324 行）、
  `logs/`（r1–r3 编译 + API 探针 + 反证探针）、本文件、`Evidence.md`。

## §1 件表（代码行实测）

| # | 件 | 性质 | 代码行 | 内容 |
|---|---|---|---|---|
| ① | `aq4_oneStepFindFace` | 公开（E5） | 9 | 面内 one-step，rfl 级 |
| ② | `aq4_prevElMapRange` | 公开（E2，**α 泛形**） | 30 | `range'` 幂表前驱（HOL #11+#13） |
| ③ | **`aq4_prevElMapUpt`** | **公开（跨车道接口别名，α 泛形）** | 6 | 与 ② 同陈述，AQ8 `hE3` 用 |
| ④ | `aq4_prevElNdSpine` | 公开（E2 特化） | 16 | 块内前驱 = 前一幂 |
| ⑤ | `aq4_ndSpineHead` | 公开 | 9 | `ndSpine` 块头 = `nList` |
| ⑥ | `aq4_nextElBlockLast` | 公开（E3a） | 21 | 块边界（nextEl 形） |
| ⑦ | `aq4_nListEqNodeMap` | 公开 | 4 | `nList = nodeMap` 单步 |
| ⑧ | **`aq4_blockBoundaryStep`** | 公开（E3b） | 45 | 块边界 one_step |
| ⑨ | `aq4_prevElBetwnOfNeHead` | 公开（E1） | 47 | 弧 `prevEl` 连续 |

合计代码 187 行 + 头注 64 + import/骨架 19 + 文档注释/空行/探针 54 = 324。
**W1 预算 150–250 → 实测 324**（+30%）；主因 E3b 的幂回绕链（`pow_card_node_apply_self`
+ `Equiv.symm_apply_apply` + `nList` 单步桥，45 行 vs 估 25）与 E1 的 indexf 反证支
（47 行 vs 估 45+）。未截断、未凑数。

## §2 E3 内核的 Lean 形式（AQ12/AQ13 复用，按批准要求）

**E3a（纯列表，取代 HOL 131 行的 `prev_el_hd_flatten`）**：不碰 `prevEl` 拼接，
用**对偶形** + `nextElCatLast1`：

```
aq4_nextElBlockLast :
  blocks.flatten.Nodup → blocks = P ++ b :: Q → b ≠ [] → Q ≠ [] →
  (∀ x ∈ Q, x ≠ []) → nextEl blocks.flatten b.getLast! = Q.head!.head!
```

**E3b（超图恒等式，一条链）**：

```
aq4_blockBoundaryStep :
  d0 ∈ darts → 2 ≤ sz(d0) → dprev ∈ darts → 2 ≤ sz(dprev) →
  prevEl (findFaceDarts L d0) d0 = dprev →
  oneStepListSpine L ((ndSpine L d0).head!) ((ndSpine L dprev).getLast!)
```

链：`(ndSpine d0).head! = nList d0 = eList (prevEl (findFaceDarts L d0) d0) = eList dprev`
（`nList` **定义式**）→ 目标 = `fList (eList dprev) = fList x`（one_step 第一支），
其中 `(ndSpine dprev).getLast! = (nList)^(sz-1) dprev = nodeMap^(sz-1) dprev
= nodeMap.symm dprev = fList (eList dprev)`
（`lastNdSpine` + `nListPowEqNodeMapPow` + `pow_card_node_apply_self` 幂回绕
（`Equiv.symm_apply_apply` 收）+ `nodeMapSymmEqFList`）。
**AQ12/AQ13 复用**：①⑤⑥⑧ 正是 contour / final_dart 走步的同构件（面内 step、
块头尾、块边界），④ 供任何 `nList` 幂表；⑨ 供 parts/弧走步。

## §3 相对开工清单

- 清单 E3 拆成 E3a/E3b 两件（原计划单件 45–70）；实测合计 66，**未超 80 线**，
  也未启用备选退路（`nextEl (new1.reverse)` 指数归纳）。
- 多落 ③（接口别名）与 ⑦（`nList` 单步桥，E3b 内需）。
- 未落 E4（`betwn_rev`）/ `rev_split_at`：本批路线不需要（均以 `idxOf`/`nextElCat` 替代）。
- `aq4Concl` 槽冻结不动；**不含 `aq4` 本体**（W3 装配）。

## §4 跨车道接口：E3 的逐字陈述（AQ8 `hE3`；编排者要求贴出）

**逐字（可直接 `#check` 核对）**：

**泛形（推荐 AQ8 直接用；特化到 `α := ℕ × ℕ` 即所需形）**：

```lean
theorem aq4_prevElMapUpt {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (k : ℕ) (f : ℕ → α)
    (hnd : ((List.range' 1 k).map f).Nodup)
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ k) :
    prevEl ((List.range' 1 k).map f) (f i) = f (i - 1)
```

对应 `#check` 打印（**实测原样**，`logs/probe_check.log`）：

```
@Kepler.Text.TameSpine.aq4_prevElMapUpt : ∀ {α : Type u_1} [inst : BEq α] [LawfulBEq α] [inst : DecidableEq α] (k : ℕ)
  (f : ℕ → α),
  (List.map f (List.range' 1 k)).Nodup →
    ∀ {i : ℕ}, 2 ≤ i → i ≤ k → Kepler.Assembly.prevEl (List.map f (List.range' 1 k)) (f i) = f (i - 1)
```

（打印把 `((List.range' 1 k).map f)` 显示为 `(List.map f (List.range' 1 k))`，同一项；
`α := ℕ × ℕ` 特化后与编排者给的目标形逐字一致，仅多出必需的 `hnd`。）

**两处必须保留的前提（均有机器依据）**：

1. **`2 ≤ i`（不是 `1 ≤ i`）**：`i = 1` 时 `prevEl` 回卷到末元——
   与编排者上一轮的修正一致（HOL `PREV_EL_UPT` 原前提即 `2 <= x`，AQ4.hl:262-266）。
   回卷实例 `prevEl ((range' 1 k).map f) (f 1) = f k` 是定义级（首元 prevEl = `getLastD`），
   本文件**未**为它写公开件（按编排者指示）。
2. **`hnd`（映射表单射）不可去**：去掉后陈述**为假**。机器反证
   （`logs/probe_counterexample.log`，RC=0，四条 `rfl`/`decide` 全过）：
   ```lean
   example : prevEl [(1,1),(1,1),(2,2)] (1,1) = (2,2) := rfl
   example : ((fun i : ℕ => if i = 3 then (2,2) else (1,1)) (2 - 1)) = (1,1) := rfl
   example : ((fun i : ℕ => if i = 3 then (2,2) else (1,1)) 2) = (1,1) := rfl
   example : ((2,2) : ℕ × ℕ) ≠ (1,1) := by decide
   ```
   即 `k=3`、`f 1 = f 2 = (1,1)`、`f 3 = (2,2)` 时 `i=2`：
   `prevEl` 取 `idxOf` 首现（下标 0）⇒ 回卷得 `(2,2)`，而 `f (i-1) = (1,1)`。
   HOL `PREV_EL_UPT` 原前提也含单射（`!u v. MEM u .. /\ MEM v .. /\ f u = f v ==> u = v`）。
   **AQ8 侧若已有该单射**（例如 `aq1_ndSpineNodup` 的轨道幂互异，或 `List.nodup_map` 直出），
   一行代入即可。②③ 已按编排者「泛型更好」**泛化到任意 `{α} [BEq] [LawfulBEq] [DecidableEq]`**
   （r4 轮实改，RC=0），AQ8 无论载体是 `ℕ × ℕ` 的 dart 还是别的类型均可直接特化；
   E1（`aq4_prevElBetwnOfNeHead`）仍定型 `ℕ × ℕ`，因它吃 `aq10_nextElBetwnSame`
   （后者载体 `Type`，泛化会引入 universe 不匹配）。

## §5 机器证据（摘要；原样见 `Evidence.md`）

1. 岛协议：**RC=0**，`grep -c error` = **0**，olean 大小见 Evidence。
2. 9/9 探针全 ⊆ 标准三；其中 `aq4_oneStepFindFace` / `aq4_ndSpineHead` =
   **`[propext, Quot.sound]`**（更干净）。
3. comment depth max=1 / final=0；禁词仅头注 + 审计锚；零新增定义、零陈述改动。
4. `git apply --check`（真实 HEAD `ccd51c85`）PASS；temp repo 应用后逐字节相同
   （md5 `e48ff00a…`）；主仓 `git status` 无本 lane 条目。
5. 编译前 `ps aux | grep 'lake env lean'` = 0（单编译纪律）。

## §6 编译轮次（调试轨迹）

- r1（9 error）：`rw [ndSpine]` 不认（改 `rfl` 等式）；`prevEl_eq_getD_idxOf` 的
  `idxOf` 是 `instBEqOfDecidableEq` 实例（需 `li_idxOf_congr` 桥，AGENTS §7.1
  双世界 idxOf 坑）；`nextElCatLast1` 载体是 `ℕ × ℕ`（E3a 不能 α 泛化）；
  `← Function.iterate_one` 过度重写内层 `nList`；`pow_apply_mem` 实参序；`indexfOne` 方向。
- r2（3 error）：`ndSpineHead` 的 `∃` 证人不给（omega 见 metavariable）；
  `nodeMapSymmEqFList` 吃 `darts` 成员（不是 `listOfDarts`）；
  `aq10_nextElBetwnSame` 载体 `Type`（E1 从 `Type*` 收窄到 `ℕ × ℕ`）。
- r3：**RC=0 / 0 error / 9 探针全过**。
- r4：把 ②③ 泛化到 `{α : Type*} [BEq] [LawfulBEq] [DecidableEq]`（按编排者「泛型更好」），**RC=0 / 0 error / 9 探针全过**；文件 324 行。

## §7 UNRESOLVED

- 无。9 件全真证、零新公理、零 sorry。
- 接口备注：`aq4_prevElMapUpt` 的 `hnd` 前提是**数学必需**（§4 机器反证）；
  若编排者坚持无 `hnd` 形，则不能由本 lane 落（该形为假），请按 §4 与本 lane 对表。

## §8 跨车道件对账（编排者 2 条通知）

1. **`aqs_hdBetwn2`（Leaf12G:131）vs 本 W1 用的 `HD_BETWN2`（TameList71:614）**：
   两者**结论逐字相同**（`(between r a b).head! = nextEl r a`），仅
   （i）参数序不同（`hrnd` 位置）、（ii）载体不同（`aqs_hdBetwn2` 固定 `ℕ × ℕ`，
   `HD_BETWN2` 泛型 `α`）。**`HD_BETWN2` 是 DANGEYJ 原始件的基底层移植**
   （TameList71，来自 `DANGEYJ.HD_BETWN2`），先于 AQ12 落地；本 W1 消费的正是它
   （E1 的 `hhead`），**未自造第三份**。
   实测（`logs/probe_hd_reconcile.log`，RC=0）：两者 axioms 均
   `[propext, Classical.choice, Quot.sound]`。
   建议：**AQ12 的 `aqs_hdBetwn2` 直接改一行别名 `exact HD_BETWN2 hb ha hab hr hne`
   即可注销重复面**；本 lane 不从 `Leaf12G` import（否则 AQ4 W1 反向依赖 AQ12 叶，
   方向不对且加重闭包）。
2. **`s[i]!` junk 形**：本 W1 **未使用** `s[i]!`（E2 全部用带证明的
   `getElem`/`getD_eq_getElem_of_lt`），无需照抄 `aqs_getElemBang_*` 私件。
3. E3 的形状以**本文件 §4**为准（`2 ≤ i` **且** `hnd`）——编排者上一轮"修正形"
   仍缺 `hnd`（无单射时 `idxOf` 首现/回卷错位），§4 有机器反证。
