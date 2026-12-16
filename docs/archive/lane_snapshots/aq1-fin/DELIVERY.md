# DELIVERY — lane `aq1-fin`（AQ1 叶收口）

- **结论**：`theorem aq1 (L : fgraph ℕ) (hL : GoodList L) : aq1Concl L hL` **真证落地**
  （HOL `AQ1_concl`，AQ1.hl:2147-:2201）。塔真证 4/13 → **5/13**，AQ11-a 前置解除
  （待编排者落库后对表）。
- **patch base**：`9bcf8955`（2026-11-09，落库时 HEAD 可能已前进；patch 只**新增一个文件**，
  任意 HEAD 均可 `git apply --check`）。
- **lane 工作区**：`/tmp/aq1-fin/`；lean：`leanprover/lean4:v4.32.2`（`lake env printenv LEAN_PATH`）。
- **交付物**：4 笔 patch + 最终文件 + 3 个中间 stage 文件 + logs（本目录）。

## §1 四笔 patch（增量、各笔自洽可独立落库）

| # | 文件 | 内容 | 件数 | 交付后文件行数 |
|---|---|---|---|---|
| 1 | `patch_aq1f_step1.diff` | §0 私件 `aq1f_indexfY1Z1` + 件 1：`aq1f_nextElMemBetwn` / `aq1f_z1MemBetwn` / `aq1f_betwnLenAdd` | 3 公开 + 1 私 | 169 |
| 2 | `patch_aq1f_step2.diff` | ⊇ 半向：`aq1f_betwnSubBetwn` / `aq1f_f1SubBetwn` | 2 | 222 |
| 3 | `patch_aq1f_step3.diff` | 互不交：`aq1f_disjBetwnComp`（互补弧分离）/ `aq1f_f1DisjF2`（`f1 ⊥ f2`） | 2 | 270 |
| 4 | `patch_aq1f_step4.diff` | 总装：§3 私件 `aq1f_nodup4` + `theorem aq1` | 1 公开 + 1 私 | **413** |

`patch_aq1f_step4.diff` 无新增公理面：总装只消费既有件
（`aq1b_flattenNtrans1` / `aq1c_flattenParts` / `hsndClean` / `aq1_split1Nodup` /
`aq1c_disjOfDich` / `aq1d_new1DisjNew2` / `aq1c_new1DisjF2` / `aq1c_f1DisjNew2` /
`aq1f_f1DisjF2` + `ntransId` + `simpleHypermapUniq` 现取 `hunL`，与 `aq3` 同款）。

## §2 机器证据（摘要；原样输出见 `Evidence.md`）

1. 岛协议（镜像 root = `/tmp/aq1-fin/root`）：
   `LEAN_PATH="$(主仓 lake env printenv LEAN_PATH)" nice -n 19 ~/.elan/bin/lean
   -o /tmp/aq1-fin/JcajyduAqLeaf1F.olean Kepler/Text/TameSpine/JcajyduAqLeaf1F.lean`
   ⇒ **RC=0**，`grep -c error` = **0**，olean 497,976 bytes。
2. 文件末尾 8 条 `#print axioms` 探针（`aq1f_nextElMemBetwn` / `aq1f_z1MemBetwn` /
   `aq1f_betwnLenAdd` / `aq1f_betwnSubBetwn` / `aq1f_f1SubBetwn` /
   `aq1f_disjBetwnComp` / `aq1f_f1DisjF2` / `aq1`）全部
   `[propext, Classical.choice, Quot.sound]`，**零 `sorryAx`**。
3. 中间 stage 1/2/3 各自独立岛编译 **RC=0 / 0 error**，探针同标准三
   ⇒ 前三笔 patch 落库不以总装为条件。
4. `git apply --check`：step1 对主仓真实 HEAD PASS；四笔在 temp repo 顺序
   `--check` + `apply` 全 PASS，结果与最终文件**逐字节相同**。
5. 注释深度 max=1 / final=0；禁词 `axiom`/`sorry`/`admit`/`native_decide`
   仅出现在头注声明句与 `#print axioms` 审计锚。
6. 主仓 tracked 零改动（lane 全程只读主仓；产物全在 `/tmp/aq1-fin` 与本目录）。

## §3 与前任工单的路线差异（三处；均为机器验证后的等价/更短路线）

1. **件 2 的载体**：前任建议 `betwnTakeDrop` 的 take/drop 下标直算。本批改用
   **公开 `indexf` 计数**（`sizeBetwn` + `indexfAddSum` + `indexfAddBetwn` +
   `indexfAntisym`）给出同一恒等式
   `aq1f_betwnLenAdd : |betwn r y1 z1| + |betwn r z y| = |r| - 4`。
   **未触 private `mem_between_iff_idx`、未用 take/drop 模长分段**（省 ~30 行）。
   该件已按"件 1 可独立落库"交付，供基数夹逼路线复用。
2. **⊇ 半向**：未走 "cover + 两 Nodup + 基数夹逼"，改走 **`indexfBetwnEq` 逐段**
   （`y1`/`z1` 端点成员性 + `betwn r y1 z1 ⊆ betwn r y z`），因此**不依赖**
   件 2 的长度式；长度式作为备用件保留。
3. **`f1 ⊥ f2`**：未 import `Kepler.Text.Reduction4.betwnDisjoint`（TameSpine 是
   基底层，反向 import 会成环），改为**局部重证** `aq1f_disjBetwnComp`
   （`indexfAddBetwn` ×4 + `indexfAntisym` ×3 + omega，20 行，数学与 HOL 同构）。
4. 总装层次与前任对表一致：`aq1b_flattenNtrans1` 切口形 + 三次 `nodup_append`
   （`aq1f_nodup4` 里六对 = 五对 `aq1c_disjOfDich` + `s1×s2` 四子对）。

## §4 关键数学点（供复核）

- **退化情形排除**：`z = nextEl r y`（即 `z1 = y`）会让 `f1 = f2 = r`，AQ1 反例；
  该情形被 Leaf1 ① `aq1_nextElYNeZ`（`nextEl r y ≠ z`）排除——本批所有
  `f1 ⊆ betwn r y z` 的端点论证都显式用了它。
- `aq1f_indexfY1Z1`（`indexf y1 z1 = indexf y z1 - 1`）的界靠反证：
  `indexf y1 z1 = len-1 ⇒ indexf z1 y1 = 1 ⇒ nextEl r z1 = y1 ⇒ z = y1`，
  撞 `hy1z`。
- `aq1f_z1MemBetwn` 的第四支（`z1 ∈ betwn r z y`）：`indexf z1 z = 1` +
  `indexfAntisym` ⇒ `indexf z z1 = len-1`，与 `indexf z z1 < indexf z y < len` 冲突。

## §5 雷区命中（记档）

1. **`List.Disjoint` 在 lean4 v4.32.2 core 不存在**（`#check @List.Disjoint` =
   unknown identifier）；`List.nodup_append` 第三分量是裸
   `∀ (a), a ∈ l₁ → ∀ (b), b ∈ l₂ → a ≠ b`。AGENTS §7.1 #4 的
   "`List.Disjoint` 是 `∀ a∈l₁, ∀ b∈l₂, a≠b` 形" 表述建议勘误为 "裸 ∀ 形式"。
2. `aq1b_split1Mem`/`aq1b_split2Mem` 的 `{d}` 是**隐式**参数 ⇒ 作为 `∀ d ∈ …`
   喂给 `aq1c_disjOfDich` 需 eta 展开 `(fun d hd => … hd)`。
3. `rw [hde] at he` 方向：`hde : d = e` 要把 `he : e ∈ …` 的 e 换成 d，
   须 `rw [← hde] at he`（§7.1 #6 同族）。
4. `omega` 证 `… = r.length - 4` 需要 `4 ≤ r.length` 的显式证人；本批用
   `indexf` 正性（`indexfZeroEq` 反证）推 `indexf y z ≥ 3`、`indexf z y ≥ 1`。
5. `subst h`（`h : z1 = z`）会消掉变量 `z` ⇒ 后续 unknown identifier；
   用 `h ▸ hnext` 定向重写代替。
6. `lake env lean` 不接受 root 目录之外的文件（"must be contained in root
   directory"）⇒ 必须走镜像 root + 直接 `~/.elan/bin/lean`（前任 Evidence §1 同法）。

## §6 UNRESOLVED

- 无。8 条目标题全真证、零新增公理、零陈述改动、零自造定义。
- 备注（非本 lane 范围）：`aq1` 落库后编排者需按 §5 流程对表
  `docs/priority-queue.md` §0.3（塔 5/13、AQ11-a 解锁）与 §8 日志。

## §7 ERRATA（2026-11-10，编排者 `b8633256`/续552 反向勘误后追加；原文不覆写）

### 7.1 撤回：「lean4 v4.32.2 core 无 `List.Disjoint`」——**不成立**

- 编排者装池环境实测 + 本 lane 复验（`import Kepler.Text.TameSpine.TameList3` 后）：
  ```
  @List.Disjoint : {α : Type u_1} → List α → List α → Prop
  def List.Disjoint : {α} → List α → List α → Prop :=
    fun {α} l₁ l₂ => ∀ ⦃a : α⦄, a ∈ l₁ → a ∈ l₂ → False
  ```
  定义在 **`Batteries/Data/List/Basic.lean:544`**（`batteries` 包，随 Kepler 模块
  transitively import），**不是 Lean core prelude**。
- 我那次 `#check` 报 unknown 的根因（已复盘）：探针文件 `/tmp/aq1-fin/probeDisj.lean`
  **一行 import 都没有**（bare prelude），Batteries 未进作用域。⇒ **教训入档：
  `#check` unknown 先怀疑 import 面，再怀疑存在性**（与编排者续552 判词一致）。

### 7.2 补充精确形状（比"存在/不存在"更容易踩的坑）

- `List.Disjoint l₁ l₂` 的形状是 **`∀ ⦃a⦄, a ∈ l₁ → a ∈ l₂ → False`**
  （元素隐式、每侧一次成员、结论 `False`）；
- `List.nodup_append` 的第三分量是 **裸两变量形**
  `∀ (a), a ∈ l₁ → ∀ (b), b ∈ l₂ → a ≠ b`；
- 两者**逻辑等价但不是同一形状**（前者元素隐式且不像后者那样给 `a ≠ b`）。
  用 `List.Disjoint` 喂 `nodup_append` 需逐处转换
  `fun a ha b hb hab => hd ha (hab ▸ hb)`。
- 因此 AGENTS §7.1 #4 的现有措辞（"`List.Disjoint` 是 `∀ a∈l₁, ∀ b∈l₂, a≠b` 形"）
  也不精确；建议改为："`nodup_append` 第三分量是裸两变量 ∀；
  Batteries `List.Disjoint` 是隐式单变量 `… → False` 形，需转换"。
  （编排者已在续552 记"反向勘误"，此处只补形状层精确性，供 §7.1 #4 改稿参考。）

### 7.3 因果更正：`aq1f_disjBetwnComp` 的 20 行**不是**绕 `List.Disjoint` 而来的

- 该件的陈述是 `betwn r y z ⊥ betwn r z y`（**互补弧不交**），证体是
  `indexfAddBetwn`×4 + `indexfAntisym`×3 + omega 的**索引算术**；
  `List.Disjoint` 只是谓词形状、本身不证明任何不交性，无法替代这 20 行。
- 该件存在的真实原因：`Kepler.Text.Reduction4.betwnDisjoint` 在 Reduction4 模块，
  **TameSpine 是基底层，反向 import 会成环** ⇒ 必须局部重证。
- `List.Disjoint` 能影响的只是 `aq1f_nodup4` 六个假设的**书写形状**
  （改成 `List.Disjoint` 后三处 `nodup_append` 各加一个转换 lambda），行数基本持平；
  本批选裸 ∀ 形是"零转换层"的取舍，不是被迫绕行。
