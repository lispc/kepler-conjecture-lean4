# DELIVERY — j1-b5a2（J 战役 / J1 板 / B5-A 第二半：⑤–⑥）

**状态：GREEN。** 2 件新定理，零 `sorry`/`axiom`/`admit`/`native_decide`，
`#print axioms` 两件均 = 标准三 `[propext, Classical.choice, Quot.sound]`。

- 基线 HEAD：`fd45932a`；交件时实测仓库 HEAD 已被他车道推进到 `b0461bef`
  （窗口内只动 `LocalAuto7.lean` / `Reduction3Thm6D/6D2/8B/10` / `AGENTS.md` / `docs`）。
  **本车道依赖面在该窗口零改动**（实测 `git diff --stat fd45932a..b0461bef --`
  `Reduction4.lean Reduction4Idx.lean Reduction4Subseg.lean TameLp.lean`
  `Reduction5Base.lean Assembly/ ListAuxLemmas.lean` = 空），`git apply --check` 对
  `b0461bef` 仍 PASS。
- 工作区 `/tmp/j1-b5a2/`；主仓 tracked 文件零改动（本车道期间 `git status` 干净）。

## 1. 件表

| # | HOL 锚（`text_formalization/tame/reduction4.hl`） | 本树声明 | 行数 | 公理面 |
|---|---|---|---|---|
| ④ | `mem_ifbetwn` :2746 | **已在库，不重落**：`Kepler.Text.Reduction4.memOfMemIfbetwn`（`Reduction4.lean:621`） | — | 标准三（既有 `#print axioms` 锚 `Reduction4.lean:970`） |
| ⑤ | `next_el_subseg` :2671 | `Kepler.Text.Reduction4Idx.nextEl_subseg` | 171 行文件内 | 标准三 |
| ⑥ | `indexf_subseg` :2138 | `Kepler.Text.Reduction4Idx.indexf_subseg` | 同上 | 标准三 |

文件：`lean/Kepler/Text/Reduction4Subseg2.lean`，171 行（≤450），
`import Kepler.Text.Reduction4Subseg`，namespace `Kepler.Text.Reduction4Idx`。
私有辅助件 2 条（不出口）：`idxOf_cat_cat`、`indexf_adjacent`。

**④ 的侦察勘误（重要）**：工单假设「ListAux 无 subset 引理（grep 0）」，
但本树 **`Kepler.Graphs.ListAuxLemmas.inbetween_inset`**（Isabelle
`inbetween_inset`）就是 `betwn_mem` 逐字对应件（`[BEq α] [LawfulBEq α]`，
`DecidableEq` 派生实例下 synth 唯一），前批已用它把 ④ 落成
`memOfMemIfbetwn`。故本车道**不重定义** ④，只 import 引用（不改既有陈述）。

## 2. 陈述对照（逐字转写 → Lean）

```
④ HOL :2746  !x y s u. MEM u (ifbetwn s x y) ==> MEM u s
   已落库     memOfMemIfbetwn : u ∈ ifbetwn s x y → u ∈ s

⑤ HOL :2671  !s t (b:(A)list) i. s = cat t b /\ uniq t /\ SUC i < sizel t
                  ==> next_el s (EL i t) = EL (SUC i) t
   Lean       nextEl_subseg (hs : s = t ++ b) (hnd : t.Nodup) (hi : i + 1 < t.length) :
                nextEl s t[i] = t[i + 1]

⑥ HOL :2138  !v s t a b i. s = cat (cat a t) b /\ (MEM v t ==> v = EL 0 t) /\
                  uniq s /\ MEM v s /\ SUC i < sizel t
                  ==> SUC (indexf v (EL i t) s) = indexf v (EL (SUC i) t) s
   Lean       indexf_subseg (hs : s = (a ++ t) ++ b) (hnd : s.Nodup)
                (hi : i + 1 < t.length) (hv0 : v ∈ t → v = t[0]) (hv : v ∈ s) :
                indexf v t[i] s + 1 = indexf v t[i + 1] s
```

载体对账：`cat` ↦ `List.append`；`EL` ↦ `List.getElem`；`sizel` ↦ `List.length`；
`uniq` ↦ `List.Nodup`；`next_el` ↦ `Kepler.Assembly.nextEl`（`GoodListDefs.lean:44`）；
`indexf` ↦ `Kepler.Text.Reduction5.indexf`（`Reduction5Base.lean:225`）。

## 3. 路线差异（DIFFERS）

1. **⑤**：HOL 走 `next_el_cat1`（tame_list 前缀段件，本树无）。本树改走
   `nextEl_eq_getD`（把环上后继折成 `getD`，`TameLp.lean:4797`）→
   `List.idxOf_append` + `if_pos`（`t` 成员必落左段）→ `idxOf_getElem`
   定位置（`t.idxOf t[i] = i`）→ 模数 `(i+1) % (t++b).length = i+1`
   （`Nat.mod_eq_of_lt`，界由 `length_append` 后 `omega`）→
   `List.getElem_append_left` 收口。**结论句逐字同形**，路线不同。
2. **⑥**：HOL 先证 `next_el_indexf`（`indexf (EL i t) (EL (SUC i) t) s = 1` 走
   `next_el` 路线，:2154）再 `indexf_add_right`。本树无 `next_el_indexf`，
   改为**直接展开 `indexf` 算术**（`indexf_adjacent`）：`idxOf_cat_cat` 给出
   `((a++t)++b).idxOf t[j] = a.length + j`，代回 `indexf` 的
   `(idx y + (len - idx x)) % len` 得 `(1 + len) % len = 1`
   （`Nat.add_mod_right` + `Nat.mod_eq_of_lt`）。
   后半**仍走 HOL 同一件 `indexf_add_right`**（`Reduction4.lean:868`），
   侧条件同为 `1 ≤ indexf v (EL (SUC i) t) s`，反证路线与 HOL :2173–:2179
   同构：`indexf_eq_zero` 得 `v = EL (SUC i) t` → 由 `(MEM v t ==> v = EL 0 t)`
   得 `= EL 0 t` → `uniqEl`（`EL (SUC i) t ≠ EL 0 t`）矛盾。**结论句逐字同形**。
3. 依赖件复用（不重落）：`uniqEl`（reduction4.hl:2130，`Reduction4.lean:936`）、
   `indexf_eq_zero`（tame_list.hl:1542，`Reduction4.lean:781`）、
   `indexf_add_right`（tame_list.hl:1656，`Reduction4.lean:868`）；
   `indexf_val`（`Reduction4.lean:757`）是 **private**，本车道不消费、不复制。

## 4. 机械雷区（实测，供后续车道复跑）

1. **`--root` 模式必须给 root**：`lean -o ... /tmp/.../X.lean` 在 `cd <repo>/lean`
   下直接报 `input file '...' must be contained in root directory`。
   正确形：`--root=/tmp/j1-b5a2`，源文件放 `<root>/Kepler/Text/<Name>.lean`
   （private 常量 mangling 按相对 root 的路径，放错路径会产
   `_private.<错路径>.…`，仪器按 `isKeplerName` 会静默丢弃）。
2. **`--root` 模式只查 `LEAN_PATH[0]`**（历史已入账，本次复现确认）：
   `lake env printenv LEAN_PATH` 的 `[0]` 是 `.lake/packages/Cli/...`，直接拿来
   会找不到 `Kepler.*` olean。必须先
   `export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"`。
3. **`indexf`/`ifbetwn` 在 `Kepler.Text.Reduction5` 命名空间**：`import
   Kepler.Text.Reduction4Subseg` 后裸 `indexf` 是 unknown identifier
   （首轮实测报 `Unknown identifier 'indexf'` ×8 + 连带 `sorryAx` 审计线）。
   需 `open Kepler.Text.Reduction5 (indexf)`；`nextEl` 需
   `open Kepler.Assembly (nextEl)`；`nextEl_eq_getD` / `idxOf_getElem` /
   `getD_eq_getElem_of_lt` 在 `Kepler.Text.TameLp`；`uniqEl` / `indexf_eq_zero` /
   `indexf_add_right` 在 `Kepler.Text.Reduction4`（跨命名空间同级 → 必须显式 open）。
4. **界不能裸 `omega`**：`(t ++ b).length` / `((a ++ t) ++ b).length` 上的界
   一律先 `rw [List.length_append]` 再 `omega`（前车道 `elCat` 已记，本次复用）。
5. **`List.idxOf_append` 的加序**：本工具链（v4.32.2）形为
   `(l₁ ++ l₂).idxOf a = if a ∈ l₁ then l₁.idxOf a else l₂.idxOf a + l₁.length`
   （`l₂.idxOf a + l₁.length`，不是 `l₁.length + …`）⇒ 收口要 `omega` 翻身。
6. **`List.nodup_append.mp` 三元组形**（v4.32.2）：
   `Nodup ∧ Nodup ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b`（第三项**显式参数**，
   可直接 `fun h => hdisj _ h _ hmem rfl`）；`nodup_append'` 的 `Disjoint`
   形（隐式参数）也存在，两者勿混用。
7. **`indexf_val` 是 private**：想要「差值形」展开只能自己 `unfold indexf`
   （本车道 `indexf_adjacent` 即此），或改走 `indexf_add_sum/left/right`。
8. 陈述里 `t[i]'` 的界证可写 `(by omega)`（omega 看得到同一陈述里**先声明**的
   `hi`；故 `hi` 必须排在用到它的 binder 之前）。
9. `subst hs` 处理 `hs : s = t ++ b` 型等式最省事（`s` 是局部变量时）。
10. 编译 3.98 s（`nice -n 19`，单文件，内存 842k free pages），无需多轮预热。

## 5. 复跑命令（逐字）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"          # 雷区 2
vm_stat | head -4
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg2.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg2.lean
```

实测输出（`logs/compile_final.log`，EXIT=0）：

```
'Kepler.Text.Reduction4Idx.nextEl_subseg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Reduction4Idx.indexf_subseg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_b5a2.diff     # 实测 PASS（对 b0461bef）
git apply /tmp/j1-b5a2/patch_b5a2.diff
cd lean && git add -N Kepler/Text/Reduction4Subseg2.lean
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg2.lean Kepler.Text.Reduction4Idx.nextEl_subseg
# 或按闸对每件跑：… .indexf_subseg
```

## 6. 产物清单

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── DELIVERY.md                      本文件
├── patch_b5a2.diff                  仓库根相对、带 lean/ 前缀、new file 171 行
├── Reduction4Subseg2.lean           源文件副本（= patch 内容）
├── logs/compile_final.log           末轮编译 + vm_stat + 审计线 + EXIT=0
├── logs/compile_r1.log              首轮（`indexf` 未 open 的报错，入账雷区 3）
└── build/Kepler/Text/Reduction4Subseg2.olean   岛产 olean（271,712 B）
```

## 7. 未做 / 不属本车道

- ⑦ 及以后（`indexf_subseg_rot` :2183、`next_el_subseg` 的 rot 形 :2691、
  `mem_ifbetwn_hd/tl_extend` :4046/:4123）仍待 J2/J3 依赖（`indexf_rotn_alt`、
  `indexl_map_uniq` 等）。
- 04 的 `between_subset` 私有件**未落地也不需要**：`inbetween_inset` 已是等价件。
- 未跑 `lake build` / `auto_gate.sh` / 仪器（纪律 §3，由编排者跑）。

---

# DELIVERY 续 — B5-B（reduction4.hl 自由件第二批）

**状态：3 件 GREEN + 1 件 BLOCKED（不可绕桩，见 §5）。**
零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 3.87 s `EXIT=0`；三件审计
= `[propext]` / 零公理 / 标准三（全部 ≤ 标准三）。

- 基线：上一批落库点 `6e1a72c4`（B5-A ⑤–⑥）。交件时仓库 HEAD `c168481b`
  （窗口内只有他车道的 `T12`/docs 提交，本车道依赖面零改动）。
- 新文件 `lean/Kepler/Text/Reduction4Subseg3.lean`，115 行（≤450），
  `import Kepler.Text.Reduction4Subseg2` + `import Kepler.Graphs.FaceDivisionProps1`，
  namespace `Kepler.Text.Reduction4Idx`（沿用）。
- 主仓 tracked 文件零改动（`git status` 干净）；`git apply --check` PASS。

## 4.1 件表（B5-B）

| # | HOL 锚（reduction4.hl） | 本树声明 | 审计 |
|---|---|---|---|
| ⑦ | `take_eq_nil` :3864 | `Kepler.Text.Reduction4Idx.take_eq_nil` | `[propext]` |
| ⑧ | `HD_flatten` :1509 | `Kepler.Text.Reduction4Idx.HD_flatten` | **零公理** |
| ⑨ | `ifbetwn_rot` :3916 | `Kepler.Text.Reduction4Idx.ifbetwn_rot` | 标准三 |
| ⑩ | `marked_x_exists` :2420 | — | **BLOCKED**（§5） |

陈述（逐字转写 → Lean）：

```
⑦ HOL :3864  !r k. take k r = [] <=> (k = 0 \/ r = [])
   Lean       take_eq_nil (r : List α) (k : ℕ) : r.take k = [] ↔ k = 0 ∨ r = []
   （= Lean core `List.take_eq_nil_iff`，Init/Data/List/TakeDrop.lean:143 逐字同语句⇒零镜像直投）

⑧ HOL :1509  !s. ~(s = []) /\ ~(HD s = []) ==> HD (flatten s) = HD (HD s)
   Lean       HD_flatten [Inhabited α] {s : List (List α)}
                (h1 : s ≠ []) (h2 : s.head! ≠ []) : s.flatten.head! = s.head!.head!

⑨ HOL :3916  !x y s n. uniq s ==> ifbetwn (rot n s) x y = ifbetwn s x y
   Lean       ifbetwn_rot (hnd : s.Nodup) (x y : α) (n : ℕ) :
                ifbetwn (s.rotate n) x y = ifbetwn s x y

⑩ HOL :2420  !L N r (x:A#A). good_list L /\ good_list_nodes L /\
                marked_list L N r x /\ ~final_list L r ==> (?w. prev_el (core L r) w,w = x)
   Lean       未落（BLOCKED，§5）
```

## 4.2 路线差异（DIFFERS，B5-B）

1. **⑧ `HD_flatten` 是定义性件**：HOL 走 `Seq.flatten_cons` + `Tame_list.hd_cat`；
   Lean `flatten` 的 cons 支（`l :: ls ↦ l ++ flatten ls`）与 `headD/head!` 的
   cons 支都按构造子归约，故 `cases s; cases s.head` 后两个非空支 **`rfl`**、
   两个空支被前提直接排除（`s = [] :: ts` 时 `h2` 定义性即 `[] ≠ []`）。
   `#print axioms` = **零公理**（无 `propext`）。
2. **⑨ `ifbetwn_rot` 只需一件新上游**：HOL 走 `Reduction2.betwn_rot`（带
   `n ≤ sizel s` 前提）+ `Seq.rot_oversize` 二分；本树无 `betwn_rot` 的
   Reduction2 形态，但 **`Kepler.Graphs.between_congs`（FaceDivisionProps1.lean:1505）
   已证 `pre_between` 下 `between vs x y = between (vs.rotate n) x y` 对任意 `n`**
   （其 `hstep` 对 n 归纳、单步走 `pre_between_rotate`），而
   `pre_between vs x y` 的定义恰是 `vs.Nodup ∧ x ∈ vs ∧ y ∈ vs ∧ x ≠ y`
   ——正是 `ifbetwn` 守卫 + `uniq`。故 ⑨ 无 `n ≤ sizel` 分支：
   Lean `List.rotate` 定义即 `drop n ++ take n`，oversize 自动落回原表。
3. **新增 import 的环安全证据（实测）**：`Kepler.Graphs.FaceDivisionProps1` 的
   `Kepler.*` 传递闭包 = 8 个模块（`Graphs.{FaceDivision, FaceDivisionProps1,
   Graph, GraphProps, ListAux, ListAuxLemmas, Rotation, RotationLemmas}`），
   **零 `Kepler.Assembly` 主模块、零 `Kepler.Text.TameSpine.*`** ⇒ 不破
   Reduction5 岛纪律。该 import 只为 `between_congs` 一件。
4. **跨岛重复声明提示（非冲突）**：`Kepler.Text.TameSpine.TameList9.hdFlatten`
   （tame_list.hl:5786）是 `HD_flatten` 的**不同前提变体**
   （`L.flatten ≠ []` vs 本件 `L ≠ []`），名字不同、陈述不同，**不是重复**；
   将来装配若两者都要，勿互相替代。

## 4.3 机械雷区（B5-B 新增）

11. **`ifbetwn_rot` 的 `if_pos/if_neg` 顺序**：`unfold ifbetwn` 后左右两侧各有一个
    `if`，`rw [if_pos hc', if_pos hc]` 的**第一个** `if_pos` 命中左侧守卫
    （`x ∈ s.rotate n ∧ …`），第二个命中右侧——前提必须各自单独立
    （`hc'`/`hc` 相距一个 `List.mem_rotate` 的双向搬运），不能共用一条。
12. **`between_congs` 方向是 `between vs = between vs'`**（`vs' = vs.rotate n`），
    要 `between (rotate n s) … = between s …` 必须 **`.symm`**。
13. **`between_congs` 实例面**：它在 `section Between` 里带 `[BEq α] [LawfulBEq α]`；
    本岛泛型 binder 只有 `[DecidableEq α]`，`instBEqOfDecidableEq` + Core:812 的
    `instance [DecidableEq α] : LawfulBEq α` 派生实例与 `ifbetwn` 烘焙实例**同一路径**，
    故 synth 唯一、无需 `bif`/`beq_iff_eq` 桥（本批一次通过）。
14. **`HD ↦ List.head!` 需要 `[Inhabited α]`**（外层 `List α` 的 `Inhabited` 由
    core 提供，默认 `[]`）。用 `headD` 记法也可等价落地，但会与树内 `hd_cat`
    （= `List.head!_append`）约定分叉，故取 `head!`。
15. `List.mem_rotate` 在本工具链是 **iff**（`a ∈ l.rotate n ↔ a ∈ l`），
    `.mp`/`.mpr` 两个方向都要用（⑨ 的两个分支方向相反）。

## 4.4 BLOCKED：`marked_x_exists`（reduction4.hl:2420）——上游缺件

**判定：BLOCKED（AGENTS §2 / §7：上游缺件不绕桩）。** 证据链见
`logs/blocked_marked_x_exists.log`（逐条 grep + HOL 原文）：

1. HOL 证体（reduction4.hl:2425-2428）只做三件事：`SND x` 作为 `∃w` 的见证、
   `PAIR_EQ2` 拆对、然后**直投两件上游**
   `More_lemma2.hl:39 FST_next_face_eq_SND` 与 `More_lemma2.hl:82 prev_core_x`。
2. 上半件在树内**有等价物**：
   `Kepler.Text.MoreLemma2Island3.fListFstSnd`（:196，`(fList L x).1 = x.2`，
   `fList = nextEl ∘ findFaceDarts` ↔ HOL `next_el (find_face L x) x`）。
3. 下半件 **`prev_core_x` 全树 grep 0**：
   `prev_el (core L r) (FST (next_el (find_face L x) x)) = FST x` 无任何定理产出；
   树内 `prevEl (core L r) …` 的 4 处命中**全是假设形消费**
   （`Reduction3DefsAssumption`/`Reduction3Thm10` 的 `assumptionSet*` 前提槽），
   没有一个生产件。
4. 该件**已在册但未落**：`docs/priority-queue.md` 续436 记载 More_lemma2 批拆
   M1（indexf 界链）/ **M2（core/next_power 链：`prev_core_x` / `MEM_CORE` /
   `next_core_FST` / `next_power_core{,_w,_pre,_ytran}` / `v_final_lemmas`）**
   ——M2 尚未产出。其 HOL 证体（More_lemma2.hl:88-130）吃
   `marked_list_of_dart` / `f_list_power_next_el` / `quotient_all_uniq` /
   `quotient_list_core` 一串链拓扑件，**远超本批 ~30 行量级**，且 `core` 层属
   J3 邻域（`core` = `(parts L r).map (fun l => (l.headD (0,0)).1)`），
   不宜在 J1 板就地造。
5. **不绕桩的理由**：本件结论是 `exists` 形态、只能由 `prev_core_x` 提供；
   用 `markedList` 的 9 个合取块**无法**推出（合取块里没有 core 的 `prevEl` 信息）。
   若强行改造成弱化陈述（例如加假设）即违反「不改陈述」纪律。

**建议排期**：`marked_x_exists` = `fListFstSnd` + `prev_core_x` 的 3 行装配，
应当挂在 **More_lemma2 M2 批** 之后（M2 一落，本件 5 分钟可收）。本车道不占位。

## 4.5 F 组候选择单（按要求「先报件名再动笔」——本批**未写**）

侦察口径：只看 HOL 证体的**直投上游**是否已在树内且 import 可达。结论（按可做性排序）：

| HOL 锚 | 件名 | 直投上游落实情况 | 判定 |
|---|---|---|---|
| :474 `final_assumption_mem_fst_core` | `finalAssumptionMemFstCore` | **齐**：`MoreLemma2Island2.partsFlatten`(:143) + `MoreLemma2PartsFst.partsFst`(:381) + `List.mem_flatten`/`List.mem_map` + `normalList` 两合取块直接给 `Nodup`/`≠ []` | **可做**，估 20–25 行 |
| :506 `mem_fst_core` | `memFstCore` | 上一行的 **1 行推论**（HOL 原样 `ASM_MESON_TAC[final_assumption_mem_fst_core]`） | **可做**，估 5 行 |
| :3844 `core_cat` | `coreCat` | **缺** `parts_cat`（`parts` 的 append 分解，全树 grep 0） | **BLOCKED** |
| :3873 `rot_core` | `rotCore` | 部分：`last_cat` ↔ `getLast!_append_of_ne_nil`(FaceDivisionProps4:1454) ✓；`next_el_rot_eq` 仅 TameSpine 私件 `nextElRotateFunc`(TameList48:168)、`la7_nextEl_rotOne`(TameLp:5482) 是单步形；`rot_size_cat` grep 0 | **半 BLOCKED**，估 >80 行 |
| :2420 `marked_x_exists` | — | 见 §4.4 | **BLOCKED** |

候选批次建议（若编排者派单）：**`final_assumption_mem_fst_core` + `mem_fst_core`
两件一批**（估 ~30 行，同一 import 面 `Kepler.Text.MoreLemma2PartsFst`；
该文件 import 只有 `Reduction5Base`/`Reduction5`/`ChainListsL1`/`MoreLemma2Island2/3`
——**Assembly-free**，环安全）。`core_cat` 需先补 `parts_cat`（`parts` 的
`partitionIntoAtom` append 分解，估 ~40 行），建议与 `core_cat` 合并成一个
"core 拼接"小批。

## 4.6 复跑命令（B5-B）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg3.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg3.lean
```

实测（`logs/compile_b5b_final.log`，3.87 s，EXIT=0）：

```
'Kepler.Text.Reduction4Idx.take_eq_nil' depends on axioms: [propext]
'Kepler.Text.Reduction4Idx.HD_flatten' does not depend on any axioms
'Kepler.Text.Reduction4Idx.ifbetwn_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_b5b.diff    # 实测 PASS（对 c168481b）
git apply /tmp/j1-b5a2/patch_b5b.diff
cd lean && git add -N Kepler/Text/Reduction4Subseg3.lean
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg3.lean Kepler.Text.Reduction4Idx.ifbetwn_rot
```

## 4.7 产物追加清单（B5-B）

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_b5b.diff                        new file 115 行，带 lean/ 前缀
├── Reduction4Subseg3.lean                源文件副本
├── logs/compile_b5b_final.log            末轮编译 + vm_stat + 三条审计线 + EXIT=0
├── logs/blocked_marked_x_exists.log      marked_x_exists 的 BLOCKED 证据链（HOL 原文 + 全树 grep）
└── build/Kepler/Text/Reduction4Subseg3.olean   岛产 olean
```

---

# DELIVERY 续 — F 组 F1（reduction4.hl core 成员链 2 件）

**状态：2 件 GREEN。** 零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 4.04 s
`EXIT=0`；两件审计均 = 标准三。

- 基线：`4e3d756d`（B5-B）。交件时 HEAD `68f5051a`（他车道 docs/落库，本车道依赖面零改动）。
- 新文件 `lean/Kepler/Text/Reduction4Subseg4.lean`，108 行（≤450）；
  `import MoreLemma2PartsFst` + `MoreLemma2Island1` + `ChainListsL2`；
  namespace `Kepler.Text.Reduction4Idx`（沿用）。
- 主仓 tracked 零改动；`git apply --check` PASS。

## 5.1 件表（F1）

| HOL 锚（reduction4.hl） | 本树声明 | 审计 |
|---|---|---|
| :474 `final_assumption_mem_fst_core` | `Kepler.Text.Reduction4Idx.finalAssumptionMemFstCore` | 标准三 |
| :506 `mem_fst_core` | `Kepler.Text.Reduction4Idx.memFstCore` | 标准三 |

陈述：

```
:474 HOL  !L N r x. good_list L /\ good_list_nodes L /\ marked_list L N r x
              ==> (!u. MEM u r ==> MEM (FST u) (core L r))
     Lean finalAssumptionMemFstCore (L : fgraph ℕ) (hL : GoodList L)
              {N : List (List Dart)} {r : List Dart} {x : Dart}
              (hm : markedList L hL N r x) : ∀ u ∈ r, u.1 ∈ core L r

:506 HOL  !L N r x u. good_list L /\ good_list_nodes L /\ marked_list L N r x /\
              MEM u r ==> (MEM (FST u) (core L r))
     Lean memFstCore (L) (hL) (hm : markedList L hL N r x) (hu : u ∈ r) : u.1 ∈ core L r
```

载体：`core` ↦ `Reduction5.core`（`(parts L r).map (fun l => (l.headD (0,0)).1)`，
= HOL `MAP (FST o HD)`）；`marked_list` ↦ `ChainLists.markedList`（`(hL : GoodList L)`
为载体前提 = DIFFERS-①，与 normalList/GoodListNodesTl 同形）；HOL 的
`good_list_nodes` 已并入 `markedList` 合取 1（`(hypermapOfList L hL).IsRestricted`）
——与 `partsFst` 的既有处理一致，故 Lean 侧不再单列该前提。

## 5.2 路线（与 HOL :481-:505 逐段同构）

1. `markedList` 合取 2 = `normalList L hL N`（`hm.2.1`）；合取 3 = `r ∈ N`（`hm.2.2.1`）。
2. `normalList` 合取 1 = `N.flatten.Nodup`，合取 2 = `∀ s ∈ N, s ≠ []`
   ⇒ `r.Nodup`（`MoreLemma2Island1.uniqFlattenUniq`）与 `r ≠ []`。
3. `MoreLemma2Island2.partsFlatten` 把 `u ∈ r` 搬成 `u ∈ (parts L r).flatten`；
   `List.mem_flatten` 拆出 `p ∈ parts L r` 且 `u ∈ p`。
4. `MoreLemma2PartsFst.partsFst` 给 `u.1 = p.head!.1`；`core` 用 `headD (0,0)`，
   故私有桥 `headD_eq_head!` 对齐后 `List.mem_map` 收口。

`:506` 是 `:474` 的显式成员形直接调用（HOL 原样 `ASM_MESON_TAC[...]` 一行）。

## 5.3 机械雷区（F1 新增）

16. **`headD` 与 `head!` 对变量不同一**：`List.headD d l` 与 `l.head!` 都是
    按构造子定义的（`head! = headD default` 只是**取值**层同一，不构成对变量的 defeq），
    所以 `(l.headD (0,0))` 与 `l.head!` 在 `l` 是变量时**不能**直接 `exact`/`rfl` 互转。
    私有桥：`obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil h; rfl`（本文件 §0），
    非空前提由 `MoreLemma2Island2.partsAllNonnil` 供给。
    （`ChainBridgeParts` 里同名思路的 `head!_eq_headD_of_ne` 是 private，不可用。）
17. **`markedList` 的投影路径**：9 合取右结合 ⇒
    `hm.2.1 : normalList`、`hm.2.2.1 : r ∈ N`、`hm.2.2.2.1 : x ∈ r`；
    `normalList` 自身 5 合取 ⇒ `hN.1 : N.flatten.Nodup`、`hN.2.1 : ∀ s ∈ N, s ≠ []`
    （与 `MoreLemma2a23.markedListOfDart` 的 `hm.2.1.2.2.2.1` 同族）。
18. **`uniqFlattenUniq` 要单独 import**：`MoreLemma2PartsFst` 的闭包**不含**
    `MoreLemma2Island1`（实测闭包 144 模块，Island1/ChainListsL2 均缺），也不含
    `ChainListsL2`（`markedList` 的家）；两件都要显式 import。二者本身安全
    （Island1 ← Reduction5Base+Reduction4；ChainListsL2 ← ChainListsL1）。
19. **闭包实测（新数据）**：`MoreLemma2PartsFst` 的 `Kepler.*` 闭包 = **144 模块**，
    其中 `Kepler.Assembly.*` **只有 `GoodListDefs` 一个叶**（不是 Assembly 主模块），
    **零 `Kepler.Text.TameSpine.*`** ⇒ 本文件不引入任何 Spine 面。

## 5.4 `parts_cat` 的 HOL 锚与预估（按要求先报，**未动笔**）

**锚：`tame_list.hl:6253`-`:6269`**（不是 reduction4.hl；reduction4.hl:3844 的
`core_cat` 只是它的消费件）：

```
let parts_cat = prove_by_refinement(
  `!L r u v x.  r = cat u v /\ LAST u = x /\ ~(u = []) /\ ~(v = []) /\
      ~(next_el r x = f_list L (e_list x)) /\ uniq r ==>
       parts L r = cat (parts L u) (parts L v)`,
  ...
  REWRITE_TAC[partsr];
  GMATCH_SIMP_TAC (GSYM partition_into_atom0r_cat);
  ... TYPIFY `x` ... ASM_REWRITE_TAC[Seq.mem_cat];
  BY(ASM_MESON_TAC[MEM_LAST])
```

即：**证明重心全在 `partition_into_atom0r_cat`**（atom 分割对 `cat` 的可乘性），
`parts_cat` 本体的 HOL 证体只有最后那段 `MEM_LAST` 收口（≈10 行）。

**Lean 侧现状（决定估值的唯一变量）**：

- `parts` = `Reduction5.partitionIntoAtom (fun d => fList L (eList d)) r`
  = `partitionIntoAtom0 n [] r.reverse`（Reduction5Base:79/83）。
- 兄弟件**已存在但在 Spine**：`TameSpine.TameList9.partitionIntoAtom0rCat`
  （:908，HOL `partition_into_atom0r_cat`），闭包在 Reduction5 岛外。
- 两套 `partitionIntoAtom0` 的**定义级桥已有**：`ChainBridgeParts.partitionIntoAtom0_eq`
  （:65，带 `AtomsNE acc` 不变式），但 `ChainBridgeParts` **import 了
  `TameSpine.TameList13`** ⇒ 走这条路会把 TameSpine 拉进 Reduction5 岛
  （破 Reduction4.lean 头注「闭包零 TameSpine」的既有不变量，需编排者裁决）。

**两条路线与估值**：

| 路线 | 内容 | 预估 |
|---|---|---|
| **A（岛内自证，推荐）** | 直接对 `Reduction5.partitionIntoAtom0` 归纳证 `partitionIntoAtom0_append`（带 `AtomsNE acc` + 「切点处 `n x ≠ f_list L (e_list x)` 不一致」条件），再 `reverse_append` 转 `partitionIntoAtom0r`，最后 `parts_cat` 本体 ~15 行（`List.map_append`/`List.append_assoc` 级） | **70–110 行** |
| **B（运输）** | `import ChainBridgeParts`，用 `partitionIntoAtom0_eq` 把每个 atom 段运输到 TameSpine 侧，套 `partitionIntoAtom0rCat` | **40–60 行**，但**引入 TameSpine 闭包**（需裁决） |

**`core_cat`（reduction4.hl:3844）在 `parts_cat` 之后 ≈ 12–18 行**：

```
!L u v. uniq (cat u v) /\ ~(u = []) /\
        ~(next_el (cat u v) (LAST u) = f_list L (e_list (LAST u)))
        ==> core L (cat u v) = cat (core L u) (core L v)
```
证体：`v = []` 分支（`core_nil` + `cats0`）→ 否则取 `x := LAST u`，
`uniq (u ++ v) ⇒ uniq u`、`u ≠ []`、`v ≠ []` 齐，投 `parts_cat`，
再 `List.map_append` 收口（HOL 就是 `parts_cat` + `map_cat` + 一个 `v = []` 分支）。
**另需一项检查**：HOL `parts_cat` 的 `LAST u = x` 前提在 Lean 侧要写成
`u.getLast! = x`（`[Inhabited Dart]` 由 `ℕ × ℕ` 提供），且 `next_el r x` 的
`uniq r` 要从 `uniq (u ++ v)` 拆（`List.nodup_append.mp`）。

**建议**：派单时明确选 A 还是 B。选 A 需 ~70–110 行（建议独立一批，不与别的件混）；
选 B 需先批准「Reduction5 岛允许 import ChainBridgeParts/TameSpine」这一纪律变更
（我倾向 A：`core_cat`/`rot_core` 都还要吃 `parts` 的结构件，岛内自证一次更划算）。

## 5.5 复跑命令（F1）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg4.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg4.lean
```

实测（`logs/compile_f1_final.log`，4.04 s，EXIT=0）：

```
'...finalAssumptionMemFstCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'...memFstCore' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_f1.diff    # 实测 PASS（对 68f5051a）
git apply /tmp/j1-b5a2/patch_f1.diff
cd lean && git add -N Kepler/Text/Reduction4Subseg4.lean
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg4.lean Kepler.Text.Reduction4Idx.finalAssumptionMemFstCore
```

## 5.6 产物追加清单（F1）

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_f1.diff                          new file 108 行，带 lean/ 前缀
├── Reduction4Subseg4.lean                 源文件副本
├── logs/compile_f1_final.log              末轮编译 + vm_stat + 两条审计线 + EXIT=0
└── build/Kepler/Text/Reduction4Subseg4.olean   岛产 olean
```

---

# DELIVERY 续 — F2（`parts_cat` + `core_cat`，路线 A 岛内自证）

**状态：2 件 GREEN，零 TameSpine 引入（岛闭包不变量保持）。**
零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 4.20 s `EXIT=0`；两件均标准三。

- 基线 `ef813fe9`（F1）；交件时 HEAD `fe9af6a1`（他车道 docs/落库，依赖面零改动）。
- 新文件 `lean/Kepler/Text/Reduction4Subseg5.lean`，**317 行**（≤450，无需按 450 拆分）；
  `import Kepler.Text.Reduction4Subseg4` + `Kepler.Text.Reduction4Subseg`（`coreNil` 的家）；
  namespace 沿用 `Kepler.Text.Reduction4Idx`。
- 主仓 tracked 零改动；`git apply --check` PASS（对 `fe9af6a1`）。

## 6.1 件表（F2）

| HOL 锚 | 本树声明 | 审计 |
|---|---|---|
| tame_list.hl:6164 `partition_into_atom0r_cat`（内核） | 私有链 `pia0_append`/`pia0_seed`/`pia0_spill`/`pia0_atomHead`（+`pia0_ne_nil`） | — |
| tame_list.hl:6253 `parts_cat` | `Kepler.Text.Reduction4Idx.parts_cat` | 标准三 |
| reduction4.hl:3844 `core_cat` | `Kepler.Text.Reduction4Idx.core_cat` | 标准三 |

陈述：

```
:6253 HOL  !L r u v x. r = cat u v /\ LAST u = x /\ ~(u = []) /\ ~(v = []) /\
              ~(next_el r x = f_list L (e_list x)) /\ uniq r
              ==> parts L r = cat (parts L u) (parts L v)
      Lean parts_cat (L : fgraph ℕ) {u v} {x}
              (hxr : x ∈ u ++ v) (hbrk : nextEl (u ++ v) x ≠ fList L (eList x))
              (hx : u.getLast! = x) (hu : u ≠ []) (hv : v ≠ []) (hnd : (u ++ v).Nodup) :
              parts L (u ++ v) = parts L u ++ parts L v
      （`hxr` 为陈述保真保留的 HOL `MEM x r`；证体不消费，linter 已关。）

:3844 HOL  !L u v. uniq (cat u v) /\ ~(u = []) /\
              ~(next_el (cat u v) (LAST u) = f_list L (e_list (LAST u)))
              ==> core L (cat u v) = cat (core L u) (core L v)
      Lean core_cat (L) {u v} (hnd : (u ++ v).Nodup) (hu : u ≠ [])
              (hbrk : nextEl (u ++ v) (u.getLast!) ≠ fList L (eList (u.getLast!))) :
              core L (u ++ v) = core L u ++ core L v
```

## 6.2 路线（A：岛内自证，零 TameSpine）

`partitionIntoAtom0` 只在「当前 atom 头 `a.headD r`」与来元键之间比较，故：

| 私有件 | 内容 | 作用 |
|---|---|---|
| `pia0_append` | `P acc (p ++ q) = P (P acc p) q` | fold：先 p 后 q |
| `pia0_seed` | `P (a :: tail) rs = P [a] rs ++ tail` | 初态尾部原样搬到末尾 |
| `pia0_spill` | 切口断裂 ⇒ `P (a :: tail) (r :: rs) = P [] (r :: rs) ++ (a :: tail)` | 切口拆分 |
| `pia0_atomHead` | 输入非空 ⇒ 末态头 atom 的头 = 输入末元 | 定切口比较对象 |
| `pia0_ne_nil` | `l ≠ [] ⇒ P acc l ≠ []` | 末态非空（可拆 cons） |
| `nextEl_append_getLast` | `nextEl (u ++ v) u.getLast! = v.head!` | 把 HOL `next_el r x` 切口条件翻成 `n x ≠ HD v` |

`parts_cat`：`parts L r = P n [] r.reverse`，`(u++v).reverse = v.reverse ++ u.reverse`；
`pia0_append`（acc = `[]`）→ `P (P [] v.reverse) u.reverse`；`pia0_atomHead` +
`nextEl_append_getLast` 给出切口断裂 `n x ≠ HD v`（得 `(fList L (eList x) == Ahd.headD x) = false`）；
`pia0_spill` 拆成 `P [] u.reverse ++ P [] v.reverse`。
`core_cat`：`v = []` 走 `coreNil`；否则 `show (parts L (u++v)).map _ = …` +
`parts_cat` + `List.map_append`。

## 6.3 跨岛对照（不是重复落库）

- `TameSpine.TameList9.partsCat`（:1030）是**同 HOL 锚**件，但载体是 `partsSpine`
  （TameSpine 自己的 `partitionIntoAtom0`/`parts` 孪生），且该文件在 Reduction5 岛外。
  本件用 `Reduction5.parts`，二者**不可互换**（这正是路线 A 的目的）。将来装配若两套
  `parts` 都出现，须先钉死唯一载体（`docs/priority-queue.md` 续412 已挂 UNRESOLVED：
  「树内 `parts`/`indexf` 各两套孪生，收官前钉死一套」）。
- `core_cat` 无 Spine 对照件。

## 6.4 机械雷区（F2 新增 6 条）

20. **`fList`/`eList` 在 `Kepler.Assembly`，不在 `Kepler.Text.Reduction5`**：写进
    `open Kepler.Text.Reduction5 (… fList eList)` 会让**整条 open 失效**，连带
    `Dart`/`parts`/`core` 全部 unknown identifier（错误信息只报 `fList` 一处，极易误判）。
21. **`coreNil` 家在 `Reduction4Subseg`**（不在 Subseg4 的 import 闭包里）⇒ 需显式
    `import Kepler.Text.Reduction4Subseg`。
22. **`partitionIntoAtom0` 方程引理**（实测形）：
    `eq_1 : P n x [] = x`、
    `eq_2 : P n [] (r :: rs) = P n [[r]] rs`、
    `eq_3 : P n (a :: acc) (r :: rs) = if (n r == a.headD r) = true then P n ((r::a)::acc) rs else P n ([r]::a::acc) rs`。
    `rw [eq_3]` 会按需命中「外层应用」与「acc 位置的内层应用」各一次（本文件 fold 证明即靠此）。
    **nil 表分支不可省**：`l = r :: rs` 推不出 `rs ≠ []`（初版踩此，`pia0_ne_nil` 整支报错）。
23. **`getLast!` 是按前缀构造子递归的**（`getLast! (a::l) = getLastD l a`），故：
    `(l ++ [a]).getLast! = a` 走 `List.getLastD_concat`；
    `l.reverse.getLast! = l.head!` **不是** `head!_reverse` 的方向——须对 `l.reverse` 用
    `head!_reverse` 再 `List.reverse_reverse`（本文件 `getLast!_reverse` 私有件）。
24. **`unfold parts partitionIntoAtom` 已一次性给出 `P … [] r.reverse`**（`partitionIntoAtom0r`
    不会出现）⇒ `unfold … partitionIntoAtom0r` 报 `failed to unfold`。
25. **fold 的 acc 别传错**：目标 `P [] (p ++ q)` 的拆分是 `P (P [] p) q`，
    即 `pia0_append n p q []`（初版误传 `P [] p`，`rw` 找不到模式）。
26. **`subst` 在 `hy : y = x` 上会消掉语句变量 `x`**（之后 tactic 里 `x` 变 unknown identifier）；
    改 `rw [hy] at hrev` 保留 `x`。

## 6.5 `rot_core`（reduction4.hl:3873）缺件核实（按要求先报，未动笔）

**结论：F2 落地后 `rot_core` 已无缺件，估 40–60 行（不是 >80）。** 逐条真声明 grep：

| HOL 依赖（reduction4.hl:3884-3911） | 树内真声明 | 状态 |
|---|---|---|
| `Seq.rot`（`rot k r = cat (dropl k r) (take k r)`） | Mathlib `List.rotate_eq_drop_append_take` | ✓ 可用 |
| **`Seq.rot_size_cat`** | Mathlib **`List.rotate_append_length_eq (l l') : (l ++ l').rotate l.length = l' ++ l`**（逐字同内容） | ✓ **可用**（Reduction4Idx 已消费同族） |
| `Seq.cat_take_drop` | core `List.take_append_drop` | ✓ 可用 |
| `Seq.rot_uniq` | `List.nodup_rotate` | ✓ 可用 |
| `LAST_cat` | 本批 `getLast!_concat` / `Kepler.Graphs.getLast!_append_of_ne_nil`(FaceDiv4:1454) | ✓ 可用 |
| `take_eq_nil` | B5-B `take_eq_nil`（`4e3d756d`） | ✓ 已落 |
| `core_cat` / `core_nil` | F2 `core_cat` / `Reduction4Subseg.coreNil` | ✓ **本批补齐** |
| **`Seq2.next_el_rot_eq`**（seq2-compiled.hl:1866 `uniq s ==> next_el (rot n s) = next_el s`） | `Kepler.Assembly.ell_nextEl_rotate`（Assembly.lean:2690）——**真声明存在但是 `private`**（单形 `List (ℕ×ℕ)`），岛内**不可见**；其下沿 `TameLp.la7_nextEl_rotOne`（:5482，public，单步） | ⚠ **需岛内重建 ~10 行**（对 n 归纳 + `List.rotate_rotate`；Assembly 的 private 版正是这 8 行，可照抄结构） |

即：`rot_core` 的 HOL 证体可逐句转写——两次 `core_cat`（`dropl`/`take` 两向）+ 
`List.rotate_append_length_eq` 收尾 + 一个 10 行旋转不变式私有件。建议单列一小批
（连同该私有件一起，估 ~50 行）。**本批未写**（按「先报再定」）。

## 6.6 复跑命令（F2）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg5.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg5.lean
```

实测（`logs/compile_f2_final.log`，4.20 s，EXIT=0）：

```
'Kepler.Text.Reduction4Idx.parts_cat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Reduction4Idx.core_cat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_f2.diff    # 实测 PASS（对 fe9af6a1）
git apply /tmp/j1-b5a2/patch_f2.diff
cd lean && git add -N Kepler/Text/Reduction4Subseg5.lean
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg5.lean Kepler.Text.Reduction4Idx.parts_cat
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg5.lean Kepler.Text.Reduction4Idx.core_cat
```

## 6.7 产物追加清单（F2）

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_f2.diff                          new file 317 行，带 lean/ 前缀
├── Reduction4Subseg5.lean                 源文件副本
├── logs/compile_f2_final.log              末轮编译 + vm_stat + 两条审计线 + EXIT=0
└── build/Kepler/Text/Reduction4Subseg5.olean   岛产 olean
```

---

# DELIVERY 续 — F3（`rot_core`）

**状态：1 件 GREEN。** 零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 4.24 s `EXIT=0`；
`rot_core` 审计 = **标准三**。零 TameSpine 引入（闭包只新增 FaceDivisionProps4 的 13 个 Graphs 模块）。

- 基线 `82e6af83`（F2）；交件时 HEAD `70415fa0`（他车道落库，依赖面零改动）。
- 新文件 `lean/Kepler/Text/Reduction4Subseg6.lean`，147 行（≤450）。
- 主仓 tracked 零改动；`git apply --check` PASS（对 `70415fa0`）。

## 7.1 件表（F3）

| HOL 锚 | 本树声明 | 审计 |
|---|---|---|
| reduction4.hl:3873 `rot_core` | `Kepler.Text.Reduction4Idx.rot_core` | **标准三** |

```
HOL  !L r r' k. uniq r /\ ~(r = []) /\ rot k r = r' /\
       ~(next_el r (LAST r) = f_list L (e_list (LAST r))) /\
       ~(next_el r' (LAST r') = f_list L (e_list (LAST r')))
       ==> (?k'. rot k' (core L r) = (core L r'))
Lean rot_core (L : fgraph ℕ) {r r'} {k} (hnd : r.Nodup) (hne : r ≠ [])
       (hrot : r.rotate k = r') (hbrk : nextEl r (r.getLast!) ≠ fList L (eList (r.getLast!)))
       (hbrk' : nextEl r' (r'.getLast!) ≠ fList L (eList (r'.getLast!)))
       : ∃ k', (core L r).rotate k' = core L r'
```

## 7.2 路线（HOL 证体逐句转写）

`m = k % sizel r`；
`r' = rot k r = drop m ++ take m`（`List.rotate_eq_drop_append_take_mod`，**无 `k ≤ sizel` 副作用条件**——
HOL `Seq.rot` 带该条件，故 Lean 侧取 mod 形，省掉「oversize 旋转」分支）；
`r = take m ++ drop m`（`List.take_append_drop`）。两次 `core_cat`：
`core L r = core L (take m) ++ core L (drop m)`，
`core L r' = core L (drop m) ++ core L (take m)`；两支切口条件都用
「旋转不改 `next_el`」（本文件私有件 `nextEl_rotate`，下沿 = **public** 的
`TameLp.la7_nextEl_rotOne` 单步件 + `List.rotate_rotate` 归纳，~10 行）
+ 题设两个 `next_el … ≠ f_list …` 供给；末元换算用 `LAST_cat` ↦
`Kepler.Graphs.getLast!_append_of_ne_nil`（FaceDivisionProps4:1454）。
收尾 `k' = (core L (take m)).length` + `List.rotate_append_length_eq`
（= HOL `Seq.rot_size_cat`：`(A ++ B).rotate A.length = B ++ A`）。
退化支 `m = 0` 时 `r' = r`，取 `k' = 0`。**比 HOL 少一个分支**：`m < sizel r`
保证 `take m`/`drop m` 都非空，故 HOL 的 `dropl k r = []` 支被 `m` 吸收。

## 7.3 机械雷区（F3 新增 4 条）

27. **`List.rotate_eq_drop_append_take` 有 `n ≤ l.length` 副作用条件**（Mathlib
    Rotate.lean:127）；无条件的形是 `List.rotate_eq_drop_append_take_mod`
    （:131）。直接对 `k` 展开会残留 `⊢ k ≤ r.length` 无法从题设得到——
    **改装成 `k % r.length` 后所有条件自动满足**（`Nat.mod_lt` + 长度正）。
28. **`getLastD` 的缺省元在非空表上无关**，但 `getLastD_cons` 会把缺省换成表头，
    故 `getLastD (l₁ ++ l₂) d = getLastD l₂ d` 不能直接对 `l₁` 归纳（归纳假设的
    缺省是 `d`，目标变成表头）——直接用 `Kepler.Graphs.getLast!_append_of_ne_nil`
    （FaceDivisionProps4，闭包 13 Graphs 模块、零 Assembly/零 TameSpine，安全）。
29. **`congrFun`**：`nextEl_rotate … : nextEl (l.rotate n) = nextEl l` 是**函数等**，
    Lean 不允许把等式证明当函数应用（`nextEl_rotate r hnd k x` 报 "Function expected"），
    须 `congrFun (nextEl_rotate r hnd k) x`。
30. **`Eq.trans` 的中间项要盯方向**：`hrotfun : ∀ x, nextEl r' x = nextEl r x` 时，
    「把 `hbrk'`（关于 `r'`）迁到 `r`」要用 `(hrotfun _).trans h`，反向（`hbrk` 迁到 `r'`）
    才用 `.symm.trans`；写反的报错形是「`h` has type … but expected …」，两处对称、极易对调。

## 7.4 F 组下一批：6 件候选择单（按要求先报，**未动笔**）

| # | HOL 锚 | 陈述 | 依赖实况（真声明 grep） | 判定/预估 |
|---|---|---|---|---|
| 1 | `l_expand` :797 | `l'y L (rtrans L N r x i) x = ytrans L N r x i ∧ l'z L (ntrans L N r x i) (rtrans L N r x i) x = ztrans L N r x i` | **无**：`ytrans`/`ztrans` 的 def body 逐字就是 `ly L (rtrans …) x` / `lz L (ntrans …) (rtrans …) x`（Reduction5Base:186/191），`l'y`↦`ly`、`l'z`↦`lz` | **可做，2 行**（`⟨rfl, rfl⟩`） |
| 2 | `size_replace1` :884 | `sizel (replace x [y] s) = sizel s` | **无**：`replace` 已落（`Kepler.Graphs.replace`，ListAux:56） | **可做，~12 行**（归纳 + `z == x` 两支 + `List.length_append` 算术） |
| 3 | `final_assumption_size_find_face` :455 | `good_list ∧ good_list_nodes ∧ is_restricted ∧ newvertex_prepped ∧ marked_list ∧ ¬final_list ∧ transform_count = k ==> 1 ≤ sizel (find_face L x)` | 需 `sizel_3_concl`（reduction3.hl:846，**0 hit**）；其上游 `isRestrictedSizeFace`（**Spine** TameList56:361）+ `memFindFace`（**Spine** TameList49:272） | **BLOCKED**（Spine 面 + J3 领土） |
| 4 | `final_assumption_y_ne_z` :435 | `… ==> ∀ i < k, ytrans L N r x i ≠ ztrans L N r x i` | 需 `Diowaas.DIOWAAS`（**全树 grep 0**）+ `Reduction2.transform_assumption_v2_lemma`（塔顶在 **Spine** `JcajyduAqTowerBase:321`） | **BLOCKED**（AQ 塔外 + 缺外部件） |
| 5 | `split_normal_list_index2_lemma` :979 | `let (f1,f2) = split_normal_list L r (find_face L x) (ytrans … 0) (prev_el r (ztrans … 0)) in (MEM (core L f2) (quotient_list L N) ==> core L f2 = core L r)` | `splitNormalList` ✓已落（Reduction5Base:144）；缺 `not_uniq_replace`（reduction3.hl:3918 = **J3 领土**）+ `find_face_x_eq_y`（**Reduction2 = J2 领土**） | **BLOCKED**（两件外部） |
| 6 | `next_core_ne_FST` :1052 | `… normal_list L N ∧ MEM r N ∧ MEM u r ∧ uniq (core L r) ∧ FST u ≠ FST v ∧ next_el r u = v ==> next_el (core L r) (FST u) = FST v` | 需 `More_lemma2.next_core_FST_SYM`（**0 hit**；与 `prev_core_x` 同属 More_lemma2 **M2 批**） | **BLOCKED**（M2 未落） |

**推荐 F4 批 = ① `l_expand` + ② `size_replace1`（合计 ~15 行，零新依赖、零新载体）**；
其余四件的解锁路径分别是：③ 等 J3 的 `sizel_3_concl`（或裁可 Spine import）、
④ 等 AQ 塔 + `Diowaas`、⑤ 等 J3 `not_uniq_replace` + J2 `find_face_x_eq_y`、
⑥ 等 More_lemma2 M2 批（与已挂的 `marked_x_exists` 同一触发器——M2 一落，这两件都是几行）。
**本批未写**（按「先报再定」）。

## 7.5 复跑命令（F3）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg6.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg6.lean
```

实测（`logs/compile_f3_final.log`，4.24 s，EXIT=0）：

```
'Kepler.Text.Reduction4Idx.rot_core' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_f3.diff    # 实测 PASS（对 70415fa0）
git apply /tmp/j1-b5a2/patch_f3.diff
cd lean && git add -N Kepler/Text/Reduction4Subseg6.lean
bash scripts/auto_gate.sh Kepler/Text/Reduction4Subseg6.lean Kepler.Text.Reduction4Idx.rot_core
```

## 7.6 产物追加清单（F3）

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_f3.diff                          new file 147 行，带 lean/ 前缀
├── Reduction4Subseg6.lean                 源文件副本
├── logs/compile_f3_final.log              末轮编译 + vm_stat + 审计线 + EXIT=0
└── build/Kepler/Text/Reduction4Subseg6.olean   岛产 olean
```

---

# DELIVERY 续 — F4（`l_expand` + `size_replace1`）

**状态：2 件 GREEN。** 零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 4.06 s `EXIT=0`。

| HOL 锚 | 本树声明 | 审计 |
|---|---|---|
| reduction4.hl:797 `l_expand` | `Kepler.Text.Reduction4Idx.l_expand` | 标准三 |
| reduction4.hl:884 `size_replace1` | `Kepler.Text.Reduction4Idx.size_replace1` | `[propext]` |

- 文件 `lean/Kepler/Text/Reduction4Subseg7.lean`，60 行；`import Kepler.Text.Reduction4Subseg6`。
- `l_expand` = `⟨rfl, rfl⟩`（`ytrans`/`ztrans` 的 def body 逐字即 `ly`/`lz` 应用）。
- `size_replace1`：对 `s` 归纳，`z == x` 两支分别算长度（命中支 `simp`、未命中支用 IH）。
- `git apply --check` PASS（对 `e82d403a`）。

**新雷区（31）**：裸 `ly`/`lz` 在本文件上下文**解析到一个首参为 `ℝ` 的异名常量的记法**（同文件 `#check @ly` 却正常）⇒ 定理陈述里必须写全限定名
`Kepler.Text.Reduction5.ly` / `.lz`（`ytrans`/`ztrans` 不受影响）。此坑极隐蔽：
错误信息只说「expected ℝ」，与 Kepler 无关。

## 8.1 复跑命令（F4）

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/Reduction4Subseg7.olean \
  /tmp/j1-b5a2/Kepler/Text/Reduction4Subseg7.lean
```

实测（`logs/compile_f4_final.log`，4.06 s，EXIT=0）：
```
'Kepler.Text.Reduction4Idx.l_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Reduction4Idx.size_replace1' depends on axioms: [propext]
```

---

# DELIVERY 续 — `simple_hypermap_uniq` 机器片：普查报告（**未动笔**，需重估）

## 9.1 六件普查（`#check`/真声明 grep，非注释）

任务书写「六个链层零命中件」。**实测六件并非全部零命中**：其中 5 件在 `TameSpine`
已有真声明（3 件 public、3 件 private），1 件在**非 Spine 的 Text 文件**里：

| # | 件 | 树内真声明 | 可否直接用 |
|---|---|---|---|
| 1 | `memHypermapOfListNode` | **`Kepler/Text/TameCorrNode.lean:228`**（public；该文件 Kepler 闭包 **168 模块、零 Spine、Assembly 只 `GoodListDefs`**）；Spine 另有 `TameList7:243` | **可直接 import `TameCorrNode`**（需编排者批闭包 168），或链层重落 ≈40 行 |
| 2 | `faceTableSubsetFaceOrbit` | `TameSpine/TameList14:142`（**private**；同件 `TameList56:255` private）；证体实测 ≈70 行（set-orbit + `nextElIterateGetElem`/`nextElIterateMem`/`findFaceDarts_nodup`/`getElem_idxOf` 全链） | ✗ 需链层重落（**最重一件**） |
| 3 | `faceOrbitSubsetFindFace` | `TameSpine/TameList7:278`（**private**）；`TameList56:228` private | ✗ 需重落（≈35–45 行） |
| 4 | `listPairsUnique` | `TameSpine/TameList5:469`（public，泛型 α） | ✗ 但只需重落本体（**依赖 `memZipEq`/`la7_length_listPairs` 等 Spine 私件**，须一并重落 ≈20 行 + 私件 ≈25） |
| 5 | `listPairsNotUniq` | `TameSpine/TameList14:269`（public，泛型 α） | ✗ 同理（依赖 #6 + `la7_length_listPairs`） |
| 6 | `listPairsGetElemRot` | `TameSpine/TameList14:199`（**private**，泛型 α） | ✗ 重落 ≈35 行（内含 `getElemCon`/末位回卷支） |

closue 实测（供裁决）：`TameCorrNode` **168 模块 / 0 Spine**；
`TameList14` **1093 / 15 Spine**、`TameList5` **1084 / 6**、`TameList7` **1086 / 8**、
`TameList56` **1136 / 58**（全部只沾 `Assembly.GoodListDefs` 一个 Assembly 叶）。

## 9.2 结论：**150–200 行的估计不成立，建议重估为 260–340 行**（或改裁决）

理由（机器证据）：
1. 六件里 **五件只存在于 Spine**（3 private + 2 public），链层全部要重落；
2. 重落不是「搬结论」——`faceTableSubsetFaceOrbit` 本体 ≈70 行，且它依赖
   `nextElIterateGetElem`/`nextElIterateMem`/`findFaceDarts_nodup`/
   `mem_darts_of_mem_findFace`/`findFaceDarts_congr_of_mem`/`faceMap_hypermapOfList`/
   `getElem_idxOf` 一整串（部分在链层已落、部分仍是 Spine 私件）；
   `listPairsUnique`/`listPairsNotUniq`/`listPairsGetElemRot` 三件共享
   `memZipEq` + `la7_length_listPairs` + `listPairsGetElemRot` 私件链（≈60 行）；
3. `simple_hypermap_uniq` 本体（iff 两向）才 ≈30–50 行，但 **HOL 证体是
   `ASM_MESON_TAC[simple_hypermap_all_uniq; simple_hypermap_list]`**（tame_list.hl:9259）
   ——这两个大件也在 Spine（`TameList14:290+`），链层同样要重落。

**两条可选路线（请裁决）**：
- **A（省 168 模块）**：`import Kepler.Text.TameCorrNode` 拿 `memHypermapOfListNode`（Spine-free），
  其余五件链层重落 ⇒ 仍 ≈220–300 行，需 2 个文件。
- **B（纯链层）**：六件全部重落 + `simple_hypermap_all_uniq`/`simple_hypermap_list`
  两件大件重落 ⇒ ≈300–380 行，3 个文件；零 Spine 依赖。
- **C（裁可窄闭包）**：`import Kepler.Text.TameSpine.TameList14`（1093 模块 / 15 Spine）——
  一次拿 #2/#5/#6 与两个大件，但闭包远大于既有「窄闭包」先例（T4 TameList53 量级），
  且会把 15 个 Spine 模块拉进 more_lemma2 岛。

**本车道的判断**：这批不是「六件小件」，而是**一整片独立批次**（我自己估 ≈280 行 /
3 文件）；在本轮剩余预算内无法保证「零 sorry 一次成型」，按 AGENTS §7（止损比硬凑好）
**只交普查 + 路线裁决请求，不交半成品**。F4 已绿可先落。

## 9.3 产物追加清单

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_f4.diff                      new file 60 行，带 lean/ 前缀
├── Reduction4Subseg7.lean             源文件副本
├── logs/compile_f4_final.log          末轮编译 + vm_stat + 两条审计线 + EXIT=0
└── build/Kepler/Text/Reduction4Subseg7.olean
```

---

# DELIVERY 续（第十）— chain-uniq §1（`list_pairs` 三件）

**状态：§1 GREEN。** 2 件 public + 3 件私有，零 `sorry`/`axiom`/`admit`/`native_decide`；
岛编译 5.60 s `EXIT=0`；两件审计均 = **标准三**；**零 Spine import**（路线 A 的岛不变量）。

- 基线 `d226b530`（F4）；交件时 HEAD `1bdd1515`。工作区被他车道脏化（`TameList17.lean` + 新章程目录），
  与本车道无关；`git apply --check` PASS。
- 新文件 `lean/Kepler/Text/MoreLemma2ChainUniqA.lean`，**134 行**（≤450），
  `import Kepler.Text.TameLp`（只为 public `la7_length_listPairs`），
  namespace `Kepler.Text.MoreLemma2ChainUniqA`。

## 10.1 件表

| HOL 锚（tame_list.hl） | 本树声明 | 可见性 | 审计 |
|---|---|---|---|
| :9155 `list_pairs_unique` | `listPairsUnique` | public | 标准三 |
| :9173 `list_pairs_not_uniq` | `listPairsNotUniq` | public | 标准三 |
| （`nth_list_pairs` 折算） | `listPairsGetElemRot` | **private** | — |
| 私件 | `memZipEq` / `getElemCon` | private | — |

复用不重落：**`la7_length_listPairs`（`TameLp:5626`，public）**——Spine 版链里它也是公件。

## 10.2 路线（比 Spine 少一步）

- `listPairsUnique`：Spine 先把 `listPairs f` 转成 `f.zip (f.rotate 1)`（要 `rotateSpineOne` 私有件），
  本片**省掉该转换**——`listPairs f` 的定义形就是 `f.zip (f.drop 1 ++ f.take 1)`，`memZipEq` 直接吃，
  再用 `Nodup.getElem_inj_iff` 把首分量相等翻成下标相等。
- `listPairsNotUniq`：`Nodup ↔ Pairwise` 取反得到同值双下标（`i < j`），双见证取
  `listPairs s` 第 i/j 项，首分量相等走 `listPairsGetElemRot`、相异走 `Nodup.getElem_inj_iff`。
- `listPairsGetElemRot`：逐项式 `(s[k], s[(k+1) % sizel s])`，`k+1 < sizel` 直支 /
  末位回卷支（`Nat.mod_self`）；两处下标换算用私有 `getElemCon`。

## 10.3 雷区 / 记档

32. **本工具链 `push_neg` 已弃用**（编译出 warning）：改 `push Not at hs`（等价，零 warning）。
    闸机若查 warning，这是硬要求。
33. **跨岛同名件（不是重复）**：`TameSpine/TameList5:469 listPairsUnique`、
    `TameSpine/TameList14:269 listPairsNotUniq` 是**同陈述**真声明，但其岛闭包 1084/1093 模块
    （含 6/15 个 Spine 模块），按路线 A 裁决**不 import**；本片是链层版本（零 Spine）。
    将来装配若两边同时在场，需按「先到先落、后到吸收」选一（与 `partsCat`/`partsSpine` 同类）。

## 10.4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/MoreLemma2ChainUniqA.olean \
  /tmp/j1-b5a2/Kepler/Text/MoreLemma2ChainUniqA.lean
```

实测（`logs/compile_chainuniq_a_final.log`，5.60 s，EXIT=0，零 warning）：
```
'Kepler.Text.MoreLemma2ChainUniqA.listPairsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MoreLemma2ChainUniqA.listPairsNotUniq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_chainuniq_a.diff    # 实测 PASS（对 1bdd1515）
git apply /tmp/j1-b5a2/patch_chainuniq_a.diff
cd lean && git add -N Kepler/Text/MoreLemma2ChainUniqA.lean
bash scripts/auto_gate.sh Kepler/Text/MoreLemma2ChainUniqA.lean Kepler.Text.MoreLemma2ChainUniqA.listPairsUnique
bash scripts/auto_gate.sh Kepler/Text/MoreLemma2ChainUniqA.lean Kepler.Text.MoreLemma2ChainUniqA.listPairsNotUniq
```

## 10.5 §2 预告（未动笔，等确认）

`MoreLemma2ChainUniqB.lean`（~110–130）：`import Kepler.Text.TameCorrNode`（168 模块 / 零 Spine，
拿 `memHypermapOfListNode`）+ 重落 `faceTableSubsetFaceOrbit`（≈70，需 `nextElIterateGetElem`/
`nextElIterateMem`/`findFaceDarts_nodup`/`mem_darts_of_mem_findFace`/`findFaceDarts_congr_of_mem`/
`faceMap_hypermapOfList`/`getElem_idxOf` —— 其中 `nextElIterateGetElem`/`nextElIterateMem` 是
Spine 私件，B2 时按需链层重落 ≈30）+ `faceOrbitSubsetFindFace`（≈35–45）。
**先报一件**：B2 里 `faceTableSubsetFaceOrbit` 单项就可能 ≈100（本体 70 + 私件 30），
若超 200 我会先停手上报（AGENTS §7）。

## 10.6 产物追加

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_chainuniq_a.diff                new file 134 行，带 lean/ 前缀
├── MoreLemma2ChainUniqA.lean             源文件副本
├── logs/compile_chainuniq_a_final.log    末轮编译 + vm_stat + 两条审计线 + EXIT=0
└── build/Kepler/Text/MoreLemma2ChainUniqA.olean
```

---

# DELIVERY 续（第十一）— chain-uniq §2（face/node 轨道两件 + 借用 node 件）

**状态：§2 GREEN。** 2 件 public 真证 + 1 件借用（不重落）；零 `sorry`/`axiom`/`admit`/`native_decide`；
岛编译 4.15 s `EXIT=0` 零 warning；两件审计均 = **标准三**。

- 基线 `e802d086`（§1）；交件时 HEAD `2ba3f63c`；`git apply --check` PASS。
- 新文件 `lean/Kepler/Text/MoreLemma2ChainUniqB.lean`，**181 行**（≤450），
  `import Kepler.Text.TameCorrNode`（168 模块 / **零 Spine**），
  namespace `Kepler.Text.MoreLemma2ChainUniqB`。
- **没有超 200 行止损线**（`faceTableSubsetFaceOrbit` 单体 ≈70，未触发 §2b 拆批）。

## 11.1 件表

| 来源 | 本树声明 | 可见性 | 审计 |
|---|---|---|---|
| **借用** tame_list.hl:4399 `MEM_hypermap_of_list_node` | `Kepler.Text.TameCorrNode.memHypermapOfListNode`（不重落，`#check` 锚已打） | public | 上游已验 |
| f_list_ext_orbit ⊆ 半向（Spine TameList7:278 private） | `faceOrbitSubsetFindFace`（链层重落，**public**） | public | 标准三 |
| face 轨道 ⊇ 面表（Spine TameList14:142 private） | `faceTableSubsetFaceOrbit`（链层重落，**public**） | public | 标准三 |
| 私件 | `getElemCon` / `nextElIterateMem` / `nextElIterateGetElem` / `nextElGetElemSucc` | private/public | — |

借用实效核验（文件尾 `#check`）：
```
@Kepler.Text.TameCorrNode.memHypermapOfListNode : ∀ {L} (hL : GoodList L),
  GoodListNodesTl L hL → ∀ {x y}, x ∈ listOfDarts L →
  (y ∈ (hypermapOfList L hL).node x ↔ x.1 = y.1 ∧ y ∈ listOfDarts L)
```

## 11.2 路线（三处比 Spine 省）

1. **`nextElIterateGetElem` 自证，免 Spine 的 `nextElStep`**：先证单步式
   `nextElGetElemSucc : nextEl s (s[j]) = s[(j+1) % len]`（`nextEl_eq_getD` +
   **`idxOf_getElem`** + `getD_eq_getElem_of_lt`，7 行），再对 `n` 归纳
   （`Nat.mod_add_mod` 收模数）；Spine 该件依赖私有 `nextElStep`（另有一条 idxOf 机器）。
2. **`faceOrbitSubsetFindFace` 全部依赖已在 public 面**：`dart_in_face` /
   `faceMap_hypermapOfList` / `findFaceDarts_congr_of_mem` / `nextEl_mem_of_mem`（全在 TameLp public）。
3. **`faceTableSubsetFaceOrbit`** 复用上面两件 + `findFaceDarts_nodup` / `getElem_idxOf`（TameLp public）。

## 11.3 雷区（§2 新增 2 条）

34. **`getElem_idxOf` ≠ `idxOf_getElem`**：前者是「`s[s.idxOf x] = x`」（getElem 形），
    后者是「`s.idxOf (s[i]) = i`」（idxOf 形）。`nextEl_eq_getD` 展开后是
    `s.getD ((List.idxOf s[j] s + 1) % …)`，要的是**后者**；用前者会出现
    "Did not find occurrence of the pattern `s[List.idxOf s[j] s]`"。
35. **`open` 一坏全坏（复发确认）**：`open Kepler.Assembly (… dart_in_face …)` 写错命名空间
    ⇒ **整条 open 静默失效**，报错散布到后续所有声明（`GoodList`/`listOfDarts`/`hypermapOfList`/
    `nextEl` 全 unknown）。正解：`hypermapOfList` 在 `Kepler.Text.TameLp`，`dart_in_face` 也在
    TameLp（不在 Assembly）。与雷区 20 同源、更隐蔽（本次报错点离真因 60 行）。

## 11.4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/MoreLemma2ChainUniqB.olean \
  /tmp/j1-b5a2/Kepler/Text/MoreLemma2ChainUniqB.lean
```

实测（`logs/compile_chainuniq_b_final.log`，4.15 s，EXIT=0，零 warning）：
```
'Kepler.Text.MoreLemma2ChainUniqB.faceOrbitSubsetFindFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MoreLemma2ChainUniqB.faceTableSubsetFaceOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/j1-b5a2/patch_chainuniq_b.diff    # 实测 PASS（对 2ba3f63c）
git apply /tmp/j1-b5a2/patch_chainuniq_b.diff
cd lean && git add -N Kepler/Text/MoreLemma2ChainUniqB.lean
bash scripts/auto_gate.sh Kepler/Text/MoreLemma2ChainUniqB.lean Kepler.Text.MoreLemma2ChainUniqB.faceTableSubsetFaceOrbit
```

## 11.5 §3 普查（按「先普查报数再动笔」，**未动笔**）

| HOL | Spine 对照件（TameList14） | 规模 | 直接依赖实况 |
|---|---|---|---|
| `simple_hypermap_list` :9127–9172 | `simpleHypermapList` **:244–296** | **53 行** | `memHypermapOfListNode` ✓(§2 借)、`faceOrbitSubsetFindFace` ✓(§2)、`findFaceDarts_ex_of_self` ✓(TameLp:5055 public)、`listPairsUnique` ✓(§1)、`mem_orbitMap_self` **0 hit**（trivial `⟨0, rfl⟩`） |
| `simple_hypermap_all_uniq` :9210–9253 | `simpleHypermapAllUniq` **:297–345** | **49 行** | `flatten_nodup_mem` ✓(TameLp:5004 public)、`listPairsNotUniq` ✓(§1)、`memHypermapOfListNode` ✓、`findFaceDarts_eq_of_mem` ✓(TameLp:5065 public)、`nextElSelfLenOne`（**Spine 私件 TameList7:261**，若用到需重落 ≈15） |
| `simple_hypermap_uniq` :9254–9261 | （iff 两向） | **~10 行** | 上面两件 + `SimpleHypermapTl`（**已落** `f40ce982`，`H.Simple` 一行镜像） |

**§3 预估：120–150 行，单文件 `MoreLemma2ChainUniqC.lean` 可容（≤450）**。
`all uniq L` 的编码按派单口径取 `∀ l ∈ L, l.Nodup`——这正是
`simpleHypermapAllUniq` 的**结论形状**，无需桥；`simple_hypermap (hypermap_of_list L)`
取 `SimpleHypermapTl (hypermapOfList L hL)`（defeq `H.Simple`）。
唯一待定的零件 = `nextElSelfLenOne`（Spine private）：若 `simpleHypermapAllUniq` 的重落确实用到
（面表长 1 ⇒ 轨道单点），则链层重落 ≈15 行（`nextEl` 自环 ⇒ `faceMap` 单点 ⇒ 表长 1）。

## 11.6 产物追加

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_chainuniq_b.diff                new file 181 行，带 lean/ 前缀
├── MoreLemma2ChainUniqB.lean             源文件副本
├── logs/compile_chainuniq_b_final.log    末轮编译 + vm_stat + 借用件 #check + 两条审计线 + EXIT=0
└── build/Kepler/Text/MoreLemma2ChainUniqB.olean
```

---

# DELIVERY 续（第十二）— chain-uniq §3（收官：`simple_hypermap_uniq`，收 #33）

**状态：§3 GREEN，`simple_hypermap_uniq`（more_lemma2 #33）关闭。**
零 `sorry`/`axiom`/`admit`/`native_decide`；岛编译 4.76 s `EXIT=0` 零 warning；
三件审计均 = **标准三**；零 Spine import。

- 基线 `b73f5074`（§2）；交件时 HEAD `070f4ad4`；`git apply --check` PASS。
- 新文件 `lean/Kepler/Text/MoreLemma2ChainUniqC.lean`，**137 行**（≤450），
  `import MoreLemma2ChainUniqA` + `MoreLemma2ChainUniqB` + `ChainSimpleHypermap`。

## 12.1 件表

| HOL 锚（tame_list.hl） | 本树声明 | 审计 |
|---|---|---|
| :9127 `simple_hypermap_list` | `simpleHypermapList` | 标准三 |
| :9210 `simple_hypermap_all_uniq` | `simpleHypermapAllUniq` | 标准三 |
| :9254 `simple_hypermap_uniq`（**#33**） | `simpleHypermapUniq` | 标准三 |

```
simpleHypermapList      (hL) (hgn : GoodListNodesTl L hL) (hunL : ∀ l ∈ L, l.Nodup) :
                          (hypermapOfList L hL).Simple
simpleHypermapAllUniq   (hL) (hgn) (hs : (hypermapOfList L hL).Simple) : ∀ l ∈ L, l.Nodup
simpleHypermapUniq      (hL) (hgn) :
                          SimpleHypermapTl (hypermapOfList L hL) ↔ ∀ l ∈ L, l.Nodup
```

## 12.2 路线（比普查再省一件）

- **`nextElSelfLenOne` 不需要**：普查时它被标为「若用到需重落 ≈15 行」，实测
  Spine `simpleHypermapAllUniq` 的证体**不消费**它（那是 `isRestrictedNodeFList` 的零件）
  ⇒ §3 零重落。
- 唯一现证小件 = `memOrbitMapSelf : x ∈ orbitMap f x`（`⟨0, by simp⟩`；树内 `mem_orbitMap_self` 0 hit）。
- `simpleHypermapList`：`Simple` 双包含，⊆ 向 = `memHypermapOfListNode`（同 FST）
  + `faceOrbitSubsetFindFace`（face 轨道落面表）+ `findFaceDarts_ex_of_self`（面表 = `listPairs f`）
  + `listPairsUnique` 收口；⊇ 向 = 零次幂。
- `simpleHypermapAllUniq`：反证 `¬ l.Nodup` → `listPairsNotUniq` 给同 FST 异元 →
  `node`（同 FST，`memHypermapOfListNode`）∩ `face`（`findFaceDarts_eq_of_mem`
  + `faceTableSubsetFaceOrbit`）≠ {x} 与 `Simple` 矛盾。
- `simpleHypermapUniq`：两向直接组合（`SimpleHypermapTl H := H.Simple`，defeq，`f40ce982`）⇒
  `all uniq L` 的 `∀ l ∈ L, l.Nodup` 编码与 `simpleHypermapAllUniq` 的结论形状**完全一致，零桥**。

## 12.3 雷区（§3 新增 2 条）

36. **`orbitMap` 不在 `Kepler.Text.Hypermap` 命名空间**：它在 `namespace Kepler.Text`
    （Hypermap.lean:708 位于 655 的 `namespace Kepler.Text` 内，`namespace Hypermap` 从 783 才开始）
    ⇒ 写 `Kepler.Text.Hypermap.orbitMap` 报 unknown constant；正解 `Kepler.Text.orbitMap`。
37. **`import` 不传递**：本片用 `open Kepler.Text.MoreLemma2ChainUniqA (…)`，但 UniqB 并不 import
    UniqA ⇒ `unknown namespace`（连带 `open` 全失效）。三片链必须显式各自 import。

## 12.4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
nice -n 19 lake env lean --root=/tmp/j1-b5a2 \
  -o /tmp/j1-b5a2/build/Kepler/Text/MoreLemma2ChainUniqC.olean \
  /tmp/j1-b5a2/Kepler/Text/MoreLemma2ChainUniqC.lean
```

实测（`logs/compile_chainuniq_c_final.log`，4.76 s，EXIT=0，零 warning）：
```
'…simpleHypermapList' depends on axioms: [propext, Classical.choice, Quot.sound]
'…simpleHypermapAllUniq' depends on axioms: [propext, Classical.choice, Quot.sound]
'…simpleHypermapUniq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

落库：
```sh
git apply --check /tmp/j1-b5a2/patch_chainuniq_c.diff    # 实测 PASS（对 070f4ad4）
git apply /tmp/j1-b5a2/patch_chainuniq_c.diff
cd lean && git add -N Kepler/Text/MoreLemma2ChainUniqC.lean
bash scripts/auto_gate.sh Kepler/Text/MoreLemma2ChainUniqC.lean Kepler.Text.MoreLemma2ChainUniqC.simpleHypermapUniq
```

## 12.5 ★ more_lemma2 线收尾对账表（给用户总账用）

**口径声明**：已落/锁的划分为「本线实测（§1–§3、F1–F4、B5-A/B）」+「`docs/priority-queue.md`
续459/463/466/468 的在册记录」；我未逐件重验他车道的 24 件，故标 **A** = 本车道本轮实测、
**B** = 账本在册（引用 pq 续号）、**C** = 实测缺件（我 grep 过）。

| 组 | 件 | 状态 | 依据 |
|---|---|---|---|
| **机器片（本轮）** | `listPairsUnique`(:9155) / `listPairsNotUniq`(:9173) / `listPairsGetElemRot` | **A 已落** `e802d086` | 本轮 §1 五件 |
| | `faceOrbitSubsetFindFace` / `faceTableSubsetFaceOrbit` | **A 已落** `b73f5074` | 本轮 §2 |
| | `memHypermapOfListNode`(:4399) | **A 借用**（`TameCorrNode:228`，168/0 Spine，不重落） | 本轮 §2 |
| | `simpleHypermapList`(:9127) / `simpleHypermapAllUniq`(:9210) / **`simpleHypermapUniq`(:9254 = #33)** | **A 已落（本轮）** | 本轮 §3 |
| | `SimpleHypermapTl`（M0g 定义层镜像） | **B 已落** `f40ce982` | pq 续468 |
| **已落（他批）** | M0e 16 件（Island1/2：quotientListCore + indexf 四件 + nextElRefl + memNextElIterate + parts 簇四件…） | **B 已落** `aea2558a` | pq 续451 |
| | M0a 5 件（`markedListOfDart`/`memFListPower`/`ytranMeF`/`memNextMarkInface`/`quotientAllUniq`） | **B 已落** `016b6f03` | pq 续459 |
| | M0h 5 件（`partsFst`/`partsNodeInversePower`/`partsInNode`/`partsDarts`/`partsNextUnlast`） | **B 已落** `e7a7ddae` | pq 续463 |
| | M0h2 2 件（`partsNextLast`/`normalListPartsNextLast`） | **B 已落** `8c9528e8` | pq 续466 |
| **J2 锁** | M0a 11 件（陈述级以 `transform_assumption_v2 L` 为前提） | **B BLOCKED(J2)** | pq 续459 |
| | M0f #37 `AQIUNPP` 三件 | **B BLOCKED(J2)** | pq 续459 |
| | M1（indexf 界链：`indexf_y_lt_sizel`/`indexf_z_lt_sizel_ytran`/`indexf_ztrans_lt_find_face`/`indexf_ytrans_lt_find_face`/`indexf{1..8}_final_lemmas`） | **B BLOCKED(J2)** | pq 续436 |
| | **M2**（`prev_core_x` / `MEM_CORE` / `next_core_FST` / `next_power_core{,_w,_pre,_ytran}` / `v_final_lemmas`） | **C+B BLOCKED(J2)**：`prev_core_x`/`next_core_FST_SYM` 全树 grep 0（我 F 组实测） | pq 续436 + 本车道 F 组普查 |
| | 连带：`marked_x_exists`(:2420) / `next_core_ne_FST`(:1052) | **C BLOCKED(M2)** | 本车道 F/B 组 |
| **上游锁（非 J2）** | #17 `f_list_quotient_alt`(:7976) | **B 封存**（M0h3 ≈90 行剩余；b=[]/b≠[] 两支 wrapper） | pq 续467/471 |
| | #13 `QRDYXYJ_list`(:10307) | **B BLOCKED**：需 `l'q` 载体（=`hypermapOfList.hypQ` 带证明参）+ `marked_translate` 族 ≥300 | pq 续463 |
| | `markedQ`/`ChainMarkedQ`（`l'q` 载体） | **B BLOCKED**：上游 `TameList16:1109` **sorry** | pq 续84/468 |

**总账（口径 B+A）**：more_lemma2 岛件 37 项里 **34 已落**（含本轮 §1–§3 收 #33）；
剩 **3 项非 J2 尾部** = `f_list_quotient_alt`（封存 ≈90 行）、`QRDYXYJ_list`（上游 `l'q` 载体）、
`ChainMarkedQ`（上游 TameList16:1109 sorry）；**J2 锁** = M0a 11 + M0f AQIUNPP 3 + M1 + M2（含我 F 组两件）。
即：**more_lemma2 线除 J2 锁外，只剩「上游锁」三件，本车道可动项已清零。**

## 12.6 产物追加

```
~/c17_backup/lane_snapshots/j1-b5a2/
├── patch_chainuniq_c.diff                new file 137 行，带 lean/ 前缀
├── MoreLemma2ChainUniqC.lean             源文件副本
├── logs/compile_chainuniq_c_final.log    末轮编译 + vm_stat + 三条审计线 + EXIT=0
└── build/Kepler/Text/MoreLemma2ChainUniqC.olean
```

---

# DELIVERY 续（第十三）— 两项侦察裁定 + F 组剩件状态（**本轮无代码，§7 报数**）

**状态说明**：本轮只交侦察/口径修正，**无新 patch**（`patch_ml2_tail.diff` 未产出——两项都不可做，
见下）。本车道 12 个 patch 已全部落库，代码面零遗留。

## 13.1 选项 1：`f_list_quotient_alt`（:7976）—— **账本口径修正：#17 已清**

**结论：同件已落库，账本「M0h3 封存 ≈90 行剩余」为 stale。**

| 维度 | HOL tame_list.hl:7976 | 本树 `MoreLemma2QuotientAlt2.lean:302`（M0h3 `ab0df061`） |
|---|---|---|
| 前提 | `normal_list L N ∧ MEM p (parts L r) ∧ MEM p' (parts L r') ∧ MEM r N ∧ MEM r' N` | `(hL : GoodList L) (hN : normalList L hL N) (hr : r ∈ N) (hr' : r' ∈ N) (hp : p ∈ parts L r) (hp' : p' ∈ parts L r')` |
| 结论 | `next_el (parts L r) p = p' ≤> MEM (f_list L (LAST p)) p'` | `nextEl (parts L r) p = p' ↔ fList L (p.getLast!) ∈ p'` |
| 差异 | — | 仅标准 DIFFERS（`LAST`↦`getLast!`、`MEM`↦`∈`、载体 `hL` 显式） |

**核验**：`grep -c sorry` 该文件 = 2，**两处都在注释里**（行 23 纪律句 + 行 336 审计锚句），
**零真 sorry**；文件尾有 `#print axioms …fListQuotientAlt`（:339）。
**口径修正**：more_lemma2 37 岛件 **35 已落**（原报 34 + 本项）；「封存 ≈90 行」应改为**已清**——
那条记录对应的是 `MoreLemma2QuotientAlt2` 之前的 WIP 草稿（续467/471 的 322 行零 sorry 稿），
该稿被 `a…` 正式版取代。**建议台账把 #17 从「封存」移到「已落（`ab0df061`）」。**

## 13.2 选项 2：`QRDYXYJ_list`（:10307）—— **不可做（缺件面 ≥3 件，量级 ≥300–400）**

HOL 陈述（5 合取）：`l'm L r x < l'q L N r x ∧ l'q L N r x < sizel (parts L r) ∧
SUC (l'm L r x) < l'p L N r x + l'q L N r x ∧ ~(FST (l'y L r x) = FST x) ∧
~(FST (l'y L r x) = FST (l'z L N r x))`（前提 `good_list ∧ good_list_nodes ∧ marked_list ∧ ¬final_list`）。

HOL 证体直投四件，链层实况（真声明 grep）：

| 依赖 | 链层状态 | 规模 |
|---|---|---|
| `l'q` 载体（`loop_of_list`/`loop_family_of_list`） | **已落**（`ChainMarkedQ.loopOfList`:73 / `loopFamilyOfList`:77，`3d015703`） | — |
| `marked_translate`（tame_list.hl:10100–10144） | **链层 0**；仅 Spine `TameList17:265` | **≈45 HOL 行**，但按其族计 ≥300（pq 续463 同判） |
| `marked_conclusion` | **链层 0**；仅 Spine `TameList16:1145` | ≈30–40 |
| `card_atoms_of_loop` | **链层 0**；仅 Spine `TameList18:172` | ≈30–40 |
| `lemmaParameters` | **全树 0**（Hypermap 参数件，属定义层） | 待估 |

⇒ 链层重落 ≥300–400 行 + 1 件定义层缺件（`lemmaParameters`），**远超单批 450 的合理装配面**，
且 `marked_conclusion` 的家 `TameList16` 正是 `markedQ` 的上游锁（:1109 sorry）。
**判定：BLOCKED（缺件 3 + 定义层 1），不硬撑**（AGENTS §7）。建议路径：先派 `marked_translate` 单批
（≈45 主体 + 桥，≤150 可单文件），再 `marked_conclusion` + `card_atoms_of_loop`，最后 `QRDYXYJ_list` 装配。

## 13.3 F 组剩件状态（供下一轮派单）

我此前 F 组 6 件选单已全部处置完（`l_expand`/`size_replace1` 已落；`final_assumption_y_ne_z`/
`final_assumption_size_find_face`/`split_normal_list_index2_lemma`/`next_core_ne_FST` 全 BLOCKED，
BLOCKED 理由见 DELIVERY §7.4）。
**新一轮「可做件」筛查需再做一轮 reduction4.hl 自由件扫描**（≈1 轮 grep：按 HOL 证体长度 +
直投上游是否在树内筛），本轮上下文已接近上限**未做**——按 §7 报数不硬撑。
若编排者需要，下一轮可先交「reduction4.hl 剩余自由件 × 依赖可达性」清单（不写代码）。

## 13.4 本轮产物

- **无 patch**（`patch_ml2_tail.diff` 未产出，理由见 §13.1/§13.2）。
- 本 DELIVERY 续第十三（口径修正 + BLOCKED 裁定 + 下一步建议）。
- 主仓零改动；`git status` 仅他车道的 `LocalAuto7.lean` 脏化（与本车道无关）。
