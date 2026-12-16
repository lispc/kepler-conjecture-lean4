# j3-t6d DELIVERY — T6 板最后两件（size_dest_triple0_cons2 / size_vs）

## 0. 结论

- 两件均**零 `axiom`/`sorry`/`admit`/`native_decide`** 完成，编译 `RC=0`；
  `#print axioms` 均 = **标准三** `[propext, Classical.choice, Quot.sound]`。
- 按件拆两文件（合计 616 行 > 450）：`Reduction3Thm6D.lean`（件 A，194 行）
  + `Reduction3Thm6D2.lean`（件 B，422 行，import 件 A）。
- 主仓 tracked 零改动：`git status --porcelain` 空。基线 HEAD `0f481308`；
  交付时 HEAD 已因他车道推进至 `fd45932a`（新增
  `JcajyduAqZIndexf.lean` 与 docs 对表，均不在件 A/B 依赖闭包内），
  patch 只新增文件，`0f481308` / `8ea034dc` / `fd45932a` 三处
  `git apply --check` 均通过。
- 未运行 `lake build` / `scripts/auto_gate.sh` / 地图仪器；全流程单编译并发、
  `nice -n 19`，编译前 `vm_stat`（见 `logs/vm_stat_before.txt`，free ≈ 11.7 GB）。

## 1. 件表

| Lean 名 | 文件:锚行 | HOL 锚 | 行数（文件 / 件体） | axioms |
|---|---|---|---|---|
| `Kepler.Text.Reduction3.sizeDestTriple0Cons2` | `lean/Kepler/Text/Reduction3Thm6D.lean:148` | `reduction3.hl:2015` | 194 / ≈41 | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.Reduction3.sizeVs` | `lean/Kepler/Text/Reduction3Thm6D2.lean:162` | `reduction3.hl:2055-2296` | 422 / ≈255 | `[propext, Classical.choice, Quot.sound]` |

探针（源文件尾，编译即执行）：

```
'Kepler.Text.Reduction3.sizeDestTriple0Cons2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Reduction3.sizeVs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. 陈述口径

### 件 A `sizeDestTriple0Cons2`（逐字）

HOL：

```
!f u v w n uvns. uniq f /\ 1 < sizel f /\ MEM u f /\ MEM v f /\ MEM w f ==>
  sizel (dest_triple0 f [SOME w] ((u,v,n)::uvns)) =
   SUC n + indexf w u f + sizel (dest_triple0 f [SOME v] uvns)
```

Lean：`(destTriple0 f [some w] ((u,v,n) :: uvns)).length =
n + 1 + indexf w u f + (destTriple0 f [some v] uvns).length`，前提
`f.Nodup / 1 < f.length / u v w ∈ f`。`SUC n ↦ n+1`、`sizel ↦ .length`、
`uniq ↦ .Nodup`、`MEM ↦ ∈`。

### 件 B `sizeVs`（30+ 前提逐字；两行 `//` 不进前提）

- **不进前提**（HOL `//` 注释行，逐字不补）：`transform_assumption_v2 L`、
  `MEM (ytrans L N r x 0) r`。
- 载体三插槽照 `Reduction3DefsAssumption.lean` 先例，作为 theorem 的 def 参数：
  `GoodNodesL : fgraph ℕ → Prop`、`IsRestrictedL : fgraph ℕ → Prop`、
  `Marked : fgraph ℕ → List (List Dart) → List Dart → Dart → Prop`；
  `good_list L` 落显式前提 `hgood : GoodList L`。**未新造载体名**。
- 逐字折算：`FST/SND ↦ .1/.2`、`find_face ↦ findFaceDarts`、`sizel ↦ .length`、
  `MEM ↦ ∈`、`uniq ↦ .Nodup`、`SUC i < k ↦ i + 1 < k`、`PRE k ↦ k - 1`、
  `1 <= sizel fx ↦ 1 ≤ fx.length`、`1 < sizel (core L r) ↦ 1 < (core L r).length`。
- 结论：`fx.length = vs.length`。
- `hk0 : ¬ transformCount L N r x = 0` 与 `hk0pos : 0 < transformCount L N r x`
  两条并存（HOL 逐字）；Lean 侧 `hk0` 喂 `lastCoreTriple`，`hk0pos` 给出 `0 < k`。

## 3. 路线与差异（HOL → Lean）

1. **件 A**：`destTriple0` 展开（私有 `destTriple0_cons_eq`，rfl 级）后，
   `destTriple0Cat`（T6 已落）把 `[SOME v]` 尾段拆出，三分支：
   `w = u` 用 `indexfRefl`；`nextEl f w = u` 用
   `TameSpine.nextElIndexf`（经 `indexf_eq_spine` 桥）；一般支用
   `TameSpine.sizeBetwn` + `indexf_eq_zero`。与 HOL
   （`indexf_refl` / `next_el_indexf` / `size_betwn + indexf0`）逐支同构。
2. **件 B 三段账**：`rw [← hvs, hdest]` 把 `destTripleFull` 展开成
   `initialSeg ++ destTriple0 (core L r) [] uvns ++ finalSeg`（`hdest` 由
   `simp [destTripleFull]` 得到），然后：
   - 初段 = `sizeInitialSeg`（T6C 公开件）；
   - 中段 = take 前缀归纳（见下）；
   - 末段 = `sizeFinalSeg`（T6C 公开件），`prevEl (core L r) v` 经
     `hxprev : x.1 = prevEl ...` 改写为 `x.1`。
3. **中段归纳**（HOL `TYPIFY (!i. i < k ==> ...)` 不变式）：Lean 落成
   `key : ∀ i, i + 1 ≤ k → (destTriple0 (core L r) [] (uvns.take (i+1))).length
   = 1 + indexf (ytrans 0) (ztrans i) fx ∧ 末元 = some (ztrans i).1`，
   对 `i` 做普通归纳（基例 `i = 0` ↔ HOL `INDUCT_TAC` 基例；步进用
   `sizeDestTriple0Cons2` 走步 + `destTriple0Cat2` 拆前缀 + `destTriple0LastOfCons`
   末元）。HOL 的 `take (SUC i)` 口径与 Lean `take (i+1)` 是同一前缀参数平移。
4. **uvns 项取法**：HOL `el_core_triple` / `last_core_triple`（T3 已落，直接复用）；
   Lean 侧新增私有 `getElem_eq_of_eq`（proof irrelevance，rfl 级）把
   `coreTripleV4` 上的 getElem 搬到 `uvns` 上，替代 `rw [← huvns]`（后者 motive
   不 type correct，见雷区 2）。
5. **fx 上的缺口**：`n_i = (between fx (ytrans i) (ztrans i)).length
   = indexf (ytrans i) (ztrans i) fx - 1` 用私有泛型 `sizeBetwnChain`
   （`TameSpine.sizeBetwn` + `indexf_eq_spine` 桥，2 行）；HOL 直接用
   `Tame_list.size_betwn`（其 indexf 即 Spine 口径，我们链世界是
   `Reduction5.indexf`，必须过桥）。
6. **`indexf (nextEl fx x) x fx = fx.length - 1`**：HOL `indexf_prev`；
   Lean 用 `TameSpine.indexfPrev` + `indexf_eq_spine`。
7. 其余：`indexf_add_left` 两次（HOL 同名件，Reduction4 链岛重落版）+
   `omega` 收尾；`hidxmid`（HOL 前提 `indexf (FST z_i) (FST y_{i+1}) (core)
   = indexf z_i y_{i+1} fx`）在中段步进中把走步项的 core 口径换成 fx 口径。

## 4. 机械雷区（已实测）

1. **Lean 4.32 的 `LEAN_PATH` 模块解析是「首个含命名空间顶层目录的 entry 独占」**：
   若把 `/tmp/j3-t6d/build` 与 lake 的 workspace 路径并列，`Kepler.*` 解析会
   钉在第一个含 `Kepler/` 目录的 entry 上，后续 entry 不再搜索。⇒ 岛内验证件 B
   （import 件 A 的 olean）必须做 **symlink farm**：`/tmp/j3-t6d/build/Kepler`
   下逐项 symlink 主仓 `.lake/build/lib/lean/Kepler/*`（`Text` 除外），
   `Text` 为逐文件 symlink + 本车道两枚 olean。最小复现见 `Evidence.md` E-3。
2. `rw [← huvns]` 在 `getElem` 上触发 `motive is not type correct`
   （index 证明项依赖被改写表的 length）⇒ 私有 `getElem_eq_of_eq`
   （`subst` + `rfl`，proof irrelevance 直给）。
3. `sizeBetwnChain` 必须**泛型** `{α} [BEq] [LawfulBEq] [DecidableEq]`：
   件 B 的 `fx : List Dart = List (ℕ × ℕ)`，件 A 只需 `List ℕ`；两文件各落私有份。
4. `dsimp only` 展开 `destTriple0_cons_eq` 后，`u0 := (s.getLastD none).getD 0`
   在分支体里仍以原式出现（只缩了 if 条件）⇒ 显式
   `rw [show (([some w] : List (Option ℕ)).getLastD none).getD 0 = w from rfl]`
   再 `by_cases`。
5. 件 B 基例的 `destTriple0 f [] [tup]` 不能一步 `rfl` 折到
   `[some a] ++ ns ++ [some b]`（递归到空表那一步需要 `destTriple0Nil`）；
   分两步 `show ... = destTriple0 ... (sofar) [] from rfl` + `rw [destTriple0Nil]`。
6. `simp at hlen` 在 `hlen : 0 = k` 上会留下 `⊢ False`；改
   `simp only [List.length_nil] at hlen` + `omega`。
7. `open Kepler.Text.Reduction5 (… newvertexPrepped …)` 会把整条 open 打挂
   （`newvertexPrepped` 在 `Kepler.Text.Reduction3`）；`open` 失败会导致后续
   一整片 `unknown identifier`，别误判为证明问题。
8. 探针必须写在源文件尾（`lake env lean` 重置 `LEAN_PATH`；/tmp 前缀 olean
   探针文件找不到依赖——工单已知）。

## 5. BLOCKED / UNRESOLVED

- **BLOCKED：无。**
- **UNRESOLVED：无。**
- 备注（非缺陷，不改陈述）：`sizeVs` 的 `hgood/hnodes/hres/hprep/hmarked/hnfin`
  六条前提在证明中未被消费（HOL 证明同样不消费；它们是 `assumption_set3`
  公共前提包的一部分）。载体三插槽保持参数化，未接链侧具体载体件
  （`markedList_iff_markedListSpineFull` 桥按编排者口径留到调用点实例化，
  不影响本件陈述语义）。

## 6. 复跑命令（岛协议）

```sh
REPO=~/repos/kepler-conjecture-lean4
WORK=/tmp/j3-t6d
# 0) 一次性：symlink farm（件 B 需要 import 件 A 的 /tmp olean）
W=$REPO/lean/.lake/build/lib/lean/Kepler; B=$WORK/build/Kepler
mkdir -p "$B"
for f in "$W"/*; do n=$(basename "$f"); [ "$n" = Text ] && continue; ln -sfn "$f" "$B/$n"; done
rm -rf "$B/Text"; mkdir -p "$B/Text"
for f in "$W"/Text/*; do ln -s "$f" "$B/Text/$(basename "$f")"; done
# 1) 件 A（lake env；不需要 farm 也行，但 farm 在位无副作用）
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R "$WORK" -o "$WORK/build/Kepler/Text/Reduction3Thm6D.olean" \
  "$WORK/Kepler/Text/Reduction3Thm6D.lean"
# 2) 件 B（farm 必须在 LEAN_PATH 首位，否则 Kepler.* 解析钉在 workspace entry）
LP="$WORK/build:$(lake env printenv LEAN_PATH)"
env LEAN_PATH="$LP" nice -n 19 ~/.elan/bin/lean -R "$WORK" \
  -o "$WORK/build/Kepler/Text/Reduction3Thm6D2.olean" \
  "$WORK/Kepler/Text/Reduction3Thm6D2.lean"
# 期望：两条 #print axioms 输出均为 [propext, Classical.choice, Quot.sound]，RC=0
```

已实测日志：`logs/compile_D.log`、`logs/compile_D2.log`（含 RC=0 与探针输出）。
oleans：`build/Kepler/Text/Reduction3Thm6D.olean`、`...D2.olean`。

patch（仓库根相对，带 `lean/` 前缀）：

- `patch_t6d_a.diff` —— 仅件 A `lean/Kepler/Text/Reduction3Thm6D.lean`
  （194 行，新文件）
- `patch_t6d_b.diff` —— 仅件 B `lean/Kepler/Text/Reduction3Thm6D2.lean`
  （422 行，新文件，import 件 A）
- `patch_t6d.diff` —— 两者合并（一次 `git apply`）

`git apply --check` 三份均 PASS（`0f481308` / `8ea034dc` / `fd45932a` 均验过）；
合并 patch 在 scratch 仓库 `git apply` 后与源文件逐字节一致。

---

# T11 续（2026-11-09）— 147 件矩阵下一批：reduction3.hl 4269-4442

## T11-0 结论

- 锚 11 个 = 10 件待做（`nfgtrans0` 已落 DefsLayer `nfgtrans'Zero`，不重落）
  + 2 件 BLOCKED（按令不动）。**8 件落成**，岛编译 `RC=0`；
  8 件 `#print axioms` 全部 **⊆ 标准三**，零 `sorryAx`。
- 文件：`lean/Kepler/Text/Reduction3Thm11.lean`（213 行，单文件，≤450，未拆）。
- 主仓 tracked 零改动；patch `patch_t11.diff`（仓库根相对，`lean/` 前缀）
  在 `02d5ac04` `git apply --check` PASS，scratch apply 后与源文件逐字节一致。
- 未运行 `lake build` / `auto_gate` / 地图仪器；单编译 + `nice -n 19`
  （`logs/vm_stat_t11_before.txt`，free ≈ 12.1 GB）。

## T11-1 件表（8 落成 + 1 已落 + 2 BLOCKED）

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `foldlRcons` | `Reduction3Thm11.lean:85` | `reduction3.hl:4269` | `[propext, Quot.sound]` |
| `dropIota` | `…:96` | `:4331` | `[propext, Quot.sound]` |
| `condPair` | `…:104` | `:4433` | `[propext]` |
| `bNfgtrans0Zero` | `…:111` | `:4402` | `[propext, Classical.choice, Quot.sound]` |
| `batchK` | `…:122` | `:4417` | `[propext, Classical.choice, Quot.sound]` |
| `nfgtrans1` | `…:138` | `:4285` | `[propext, Classical.choice, Quot.sound]` |
| `dropCoreTriple` | `…:160` | `:4345` | `[propext, Classical.choice, Quot.sound]` |
| `nfgtransAdd` | `…:190` | `:4373` | `[propext, Classical.choice, Quot.sound]` |
| `nfgtrans'Zero`（已落，T11 不重落） | `Reduction3DefsLayer.lean:138` | `:4277` | 标准三 |
| `nfgtrans_transform_count` | — | `:4314` | **BLOCKED**（未动） |
| `b_nfgtransk` | — | `:4442` | **BLOCKED**（未动） |

编译日志：`logs/compile_T11.log`（RC=0 + 8 条 axioms 实报）。

## T11-2 DIFFERS（条件槽形接口契约 — 给 J2 装配的逐件口径）

树内 `transformCountNon0` / `transformCountAdd` / `coreTripleNonnil` 本身就是
条件槽形（多 `hfinal : finalList L (rtrans L N r x (transformCount L N r x))`），
T2/T3 先例同款；HOL 的载体前提只经 `transform_assumption_v2` 用于产出 hfinal
（该件未落，J2 门禁）。**消除契约**：J2 `transform_assumption_v2` 落库后在
调用点把 hfinal 实例化即回到 HOL 逐字形，本文件陈述不用改。

| 件 | HOL 锚 | HOL 前提（逐字） | 本件前提 | 多出 / 省去 |
|---|---|---|---|---|
| `nfgtrans1` | :4285 | good_list L ∧ good_list_nodes L ∧ marked_list L N r x ∧ ¬final_list L r ∧ is_restricted (hypermap_of_list L) | `hfinal` + `hnf : ¬ finalList L r` | 多 `hfinal`；省载体四原子 |
| `dropCoreTriple` | :4345 | good_list L ∧ good_list_nodes L ∧ marked_list L N r x ∧ i ≤ transform_count L N r x | `hfinal` + `hi : i ≤ transformCount L N r x` | 多 `hfinal`；省载体三原子 |
| `nfgtransAdd` | :4373 | good_list L ∧ good_list_nodes L ∧ marked_list L N r x ∧ ¬final_list L r ∧ is_restricted (hypermap_of_list L) ∧ i ≤ transform_count L N r x | `hfinal` + `hi` | 多 `hfinal`；省载体四原子 + `hnf`（HOL 证体与本件证体均未消费） |

其余 5 件（foldlRcons / dropIota / condPair / bNfgtrans0Zero / batchK）**逐字**。

## T11-3 BLOCKED 清单（按令不动，附 #check 证据）

`#check` 于 `logs/ProbeT11.lean`（编译日志 `logs/probe_t11.log`）：

- `nfgtrans_transform_count`（:4314）：依赖 `subdivFace0_alt2` 与
  `subdivFace0_alt2_foldl_steps_alt`——**均 #check unknown**（后者是 HOL
  单件证明，未落）。结论式本身引用 `subdivFace0_alt2`，无法在本批落地。
- `b_nfgtransk`（:4442）：依赖 `subdivSingleStepInitialSeg` /
  `subdivSingleStepFinalSeg` / `subdivSingleStepPaired` /
  `subdivFace0BetaFoldlSteps` / `markedListElementPre` / `subdivFace0Alt2`
  ——**均 #check unknown**；另需 `assumptionSetK10` 装配。
  **勘误（好消息）**：工单担心的 `Dangeyj`/`Hojodcm` 两件**不缺**——
  `MoreLemma2Naming.memImpNotNil`（DANGEYJ.hl:616）与
  `MoreLemma2Naming.ytransMemRtrans`（HOJODCM.hl:49）均 `#check` 通过；
  `minimalFaceCore`（T4TheoryB）、`assumptionSetK10`、`loopChoice2`、
  `loopChoiceProps`、`markedList`（ChainLists，吃 hL）也都在。

## T11-4 实现要点 / 路线差异

1. `foldlRcons`：`List.foldl_append` + `rfl`（HOL `Seq.foldl_cat`/`cats1`）。
2. `dropIota`：`List.drop_range'`（step=1）直取 + `simp` 收 `n + i*1`。
3. `condPair`：`by_cases a <;> simp [h]`（HOL `COND_CASES_TAC` 同构）。
4. `bNfgtrans0Zero`：`bNfgtrans0`/`batch0`/`prebatch` 展开 + `foldl` 空表；
   `simp [bNfgtrans0, batch0, prebatch]` 一次收口。
5. `batchK`：`destTriple0FoldlSteps`（T6C）的 GSYM + `take` 超界即全表
   （`hk` → `← coreTripleV4_length` → `List.take_length`）。
6. `nfgtrans1`：`nfgtrans'` 展开 → `take 1 = [head]`（私有 `t11_take_one_eq`）
   → `elCoreTriple` at 0；`transformCountNon0`/`coreTripleNonnil` 只用于
   `0 < transformCount` 与首项可取。
7. `dropCoreTriple`：**逐下标** route（`List.ext_getElem` +
   `List.getElem_drop` + 两次 `elCoreTriple`），完全避开 HOL 的
   range/iota/map 重排；点态用 `transAdd`（注意其索引是 `b + a`，
   需 `Nat.add_comm`）把 ytrans/ztrans 搬到 `L' = ntrans…, r' = rtrans…`，
   `between` 随 dart 等式重写。长度用 `transformCountAdd`。
8. `nfgtransAdd`：`List.take_add` + `List.foldl_append` + `dropCoreTriple`，
   余下 `rfl`。

## T11-5 机械雷区（本批实测）

1. `rw [hk, coreTripleV4_length]` 方向：目标里若已是 `transformCount` 实参
   （不是 `.length`），须 `rw [← coreTripleV4_length]` 再 `List.take_length`
   ——否则报 "did not find (coreTripleV4 …).length"。
2. `transAdd` 的第四个分量索引是 `b + a`（HOL `trans_add` 同款），
   `i + j` 需先 `Nat.add_comm`。
3. 点态三元组等式用 `simp only [hy, hz]` 收尾（`rw` 后会留下 `X = X` 目标）。
4. `List.drop_range'` 已含 step 参数，`drop_iota` 无需自己做归纳。
5. `take1`（T1）给 `headD` 形，`nfgtrans1` 需 `getElem 0` 形 → 私有
   `t11_take_one_eq`（同 T6D 手法；proof irrelevance 让 `elCoreTriple` 直接改写）。

## T11-6 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm11.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm11.lean
# 期望：8 条 #print axioms 均 ⊆ [propext, Classical.choice, Quot.sound]，RC=0

# 前置 #check 普查（独立复跑）
nice -n 19 lake env lean -R /tmp/j3-t6d /tmp/j3-t6d/probe/ProbeT11.lean
# 期望：仅 6 条 unknown（subdivFace0Alt2 / subdivFace0BetaFoldlSteps /
#       subdivSingleStep{InitialSeg,FinalSeg,Paired} / markedListElementPre）
```

patch：`patch_t11.diff`（仅新增 `lean/Kepler/Text/Reduction3Thm11.lean`，213 行）。
oleans：`build/Kepler/Text/Reduction3Thm11.olean`。

---

# T13 续（2026-11-09）— reduction3.hl 5146-5295（prebatch/b_nfgtrans 族）

## T13-0 结论

- 5 件中 **3 件落成**（`batch_nonnil` / `batch_nil_prebatch_nil` /
  `the_last_last_prebatch`），岛编译 `RC=0`，三件 `#print axioms` 全 = 标准三；
  **2 件 BLOCKED 未动**（`b_nfgtrans1` / `b_nfgtrans_induction`）。
- 关键：三件**不等 T12b**——HOL 用 `prebatch1`/`prebatch_suc_explicit`
  只是证法；本文件走**直接不变式路线**（自足，零 T12 依赖）。
- 文件：`lean/Kepler/Text/Reduction3Thm11.lean` 之后的
  `lean/Kepler/Text/Reduction3Thm13.lean`（270 行，单文件 ≤450）。
- patch `patch_t13.diff` 在 `4e3d756d` `git apply --check` PASS，
  scratch apply 逐字节一致；oleans 已复制到 `build/Kepler/Text/`。
- 未跑 `lake build`/`auto_gate`/地图仪器；单编译 + `nice -n 19`
  （`logs/vm_stat_t13_before.txt`）。

## T13-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `batchNonnil` | `Reduction3Thm13.lean:154` | `reduction3.hl:5146` | `[propext, Classical.choice, Quot.sound]` |
| `batchNilPrebatchNil` | `…:190` | `:5179` | `[propext, Classical.choice, Quot.sound]` |
| `theLastLastPrebatch` | `…:224` | `:5202` | `[propext, Classical.choice, Quot.sound]` |
| `b_nfgtrans1` | — | `:5232` | **BLOCKED**（未动） |
| `b_nfgtrans_induction` | — | `:5295` | **BLOCKED**（未动） |

编译日志：`logs/compile_T13.log`（RC=0 + 3 条 axioms 实报）。

## T13-2 路线差异（关键：绕开 T12 的 prebatch 显式件）

HOL 证法：`batch_nonnil` 吃 `prebatch1`/`prebatch_suc_explicit`；
`the_last_last_prebatch` 同。`prebatch_suc_explicit`(:5064) 由 j3def 在飞
（T12b），本批**不等**。本文件改证**直接不变式**（HOL 结论不变）：

1. `t13_step_ne`：`destTriple0Step` 结果非空（`destTriple0StepLastNonnil` 反推）。
2. `t13_step_all_ne`：`destTriple0Step` 新增段全非空（四分支 `mem_append`，
   新增段以 `[some v]` 收尾）。
3. `t13_foldl_all_ne` / `t13_foldl_ne_of_ne` / `t13_foldl_ne`：foldl 保持
   "每段非空"与"非空段表"，`uvns ≠ [] ⇒ foldl step [] uvns ≠ []`。
4. `t13_outer_single` / `t13_outer_append`：段表外层 `getLastD []` 的
   单例/追加形（定义级/`getLastD_concat`）。
5. `t13_step_last_seg`：`destTriple0Step` 的末段末元 = `some v`。
6. `t13_prebatch_suc`：`prebatch (i+1) = step (prebatch i) uvns[i]` 是
   **定义级**（`take_add_one` + `foldl_append`），不是 T12 的 `prebatch_suc`。

于是：`batchNonnil` = take 非空 → prebatch 非空 + 每段非空 → flatten 非空；
`batchNilPrebatchNil` = flatten=[] → 所有段=[] ∨ 空段表，与非空段矛盾；
`theLastLastPrebatch` = 定义级 suc + 末段末元（+ `elCoreTriple` 取 uvns 项）。

## T13-3 陈述与载体口径

- 三件 HOL 前提**逐字保留**：good_list / good_list_nodes / marked_list /
  ¬final_list / is_restricted / uniq FST_f / 两条 ∀i MEM / 0<i / i<k
  （后两件按 HOL 各自取舍）。
- 载体按 D3b/T11 口径：`GoodNodesL` / `IsRestrictedL` / `Marked` 三 def 参数
  + `GoodList L` 显式前提；本批**无 hfinal 槽**（前提未消费）⇒
  **无 DIFFERS 语义差**，仅此头注声明载体参数化。
- `uniq (FST_f)` ↦ `f.Nodup`；`MEM (FST (ytrans … i)) FST_f` ↦
  `(ytrans … i).1 ∈ f`；`the (LAST (LAST …))` ↦
  `(((prebatch …).getLastD []).getLastD none).getD 0`。

## T13-4 BLOCKED 清单（按令不动，附 #check 证据）

`#check` 于 `logs/ProbeT13.lean`（编译日志 `logs/probe_t13.log`）：

- `b_nfgtrans1`（:5232）：缺 `bNfgtransSuc`（T12）、`subdivSingleStepNseg`、
  `destTriple0RconsPaired`——均 unknown。
- `b_nfgtrans_induction`（:5295）：上列全缺 + `subdivSingleStepBetwn`
  （T5 记档 J2/Aq12 门禁）+ `prebatchSucExplicit`（T12b 在飞）。
- 旁注：`upt_iota_simple` 无同名件（`Reduction3Thm1.lean:20` 只是映射记档）；
  `nextVertexNextEl` 在 `TameSpine.TameList3:625`（b_nfgtrans 族将来可用）。

## T13-5 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm13.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm13.lean
# 期望：3 条 #print axioms = 标准三，RC=0

# 普查（独立复跑）
nice -n 19 lake env lean -R /tmp/j3-t6d /tmp/j3-t6d/probe/ProbeT13.lean
```

patch：`patch_t13.diff`（仅新增 `Reduction3Thm13.lean`，270 行）。
oleans：`build/Kepler/Text/Reduction3Thm13.olean`。

## T13-6 下一批（已获准，待 T13 验收后动）

`elementsOfListVerticesSet2Converse`（reduction2.hl:1360，两合取；
Lean 前置已落：`TameSpine.quotientListElements`、`verticesSet2CountVertices`、
两桥）→ `markedListElementPre`（reduction3.hl:1797，3 行投影）。
窄闭包核验按 T4 TameList53 先例；若计数论证超 140 行先报卡点。

---

# T13B 续（2026-11-09）— converse + markedListElementPre

## T13B-0 结论

- 两件落成：`elementsOfListVerticesSet2Converse`（reduction2.hl:1360）+
  `markedListElementPre`（reduction3.hl:1797，3 行投影）。
- 岛编译 `RC=0`；两件 `#print axioms` 均 = 标准三，零 `sorryAx`。
- **窄闭包核验（T4 TameList53 先例）**：源级传递闭包 **1162 模块**；
  `Kepler.Assembly*` 条目 **仅 1 个 = `Kepler.Assembly.GoodListDefs`**，
  **无伞模块 `Kepler.Assembly`**（脚本 `logs/closure.py`，输出
  `logs/closure_T13B.txt`）。
- 文件：`lean/Kepler/Text/Reduction3Thm13B.lean`（147 行，单文件 ≤450）。
- patch `patch_t13b.diff` 在 `7e5e908c` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。
- 未跑 `lake build`/`auto_gate`/地图仪器；单编译 + `nice -n 19`。

## T13B-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `elementsOfListVerticesSet2Converse` | `Reduction3Thm13B.lean:66` | `reduction2.hl:1360` | `[propext, Classical.choice, Quot.sound]` |
| `markedListElementPre` | `…:135` | `reduction3.hl:1797` | `[propext, Classical.choice, Quot.sound]` |

编译日志：`logs/compile_T13B.log`（RC=0 + 2 条 axioms 实报）。

## T13B-2 DIFFERS（载体/折算；语义逐字）

| HOL | 本文件 | 说明 |
|---|---|---|
| `vertices_set2 g` | `{v : ℕ | v ∈ g.vertices}` | `Kepler.Assembly.verticesSet2`（Assembly.lean:2248）的**定义展开**；写展开形只为不 import Assembly 伞（伞含接口 sorry）。语义同项。 |
| `fgraph g` | `fgraphOfGraph g` | D2 桥（`Reduction3DefsLayer:70`）。 |
| `good_list L` | 显式参数 `hL : GoodList L` | 链侧 `markedList`/`normalList` 吃 hL；与 HOL 原子同一命题。 |
| `marked_list L N r x` | `Kepler.Text.ChainLists.markedList L hL N r x` | ChainListsL2:118 逐字。 |
| `undup` / `sizel` / `0..PRE n` | `.dedup` / `.length` / `{i | i ≤ n-1}` | 同批惯例。 |

计数路线差异：HOL 用 `CARD`/`set_of_list`（`sizel_undup_card` 等）；Lean 落
Finset：`v < countVertices ↔ v ∈ fn` ⇒ `fn.toFinset = Finset.range countVertices`
⇒ `countVertices = fn.dedup.length`（`List.card_toFinset`）。非零性由
`markedList` 合取 3（`r ∈ N`）+ 合取 2（各面非空）+ `List.flatten_eq_nil_iff`
供给（HOL 的 `normal_list` + `Aq4.nil_flatten` 同分工）。

## T13B-3 用途（b_nfgtransk 缺口闭合进度）

`markedListElementPre` 落地后，`b_nfgtransk`(:4442) 的**最后一个非 subdiv
缺口关闭**。调用契约（供将来装配）：给
`hL : GoodList L`、`hm : markedList L hL N r x`、`hmq : fgraphOfGraph g = quotientList L N`、
`hv2 : {v | v ∈ g.vertices} = elementsOfList (fgraphOfGraph g)`，即得
`elementPre L N`（`hv2` 在装配点由 `vertices_set2 g = ...` 的定义展开给出）。
剩余缺口仅 subdiv 族：`subdivSingleStep{InitialSeg,FinalSeg,Paired}`、
`subdivFace0BetaFoldlSteps`、`subdivFace0Alt2`。

## T13B-4 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm13B.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm13B.lean
# 期望：2 条 #print axioms = 标准三，RC=0

# 窄闭包核验（源级传递 import 闭包 + Assembly 条目）
python3 /tmp/j3-t6d/probe/closure.py /tmp/j3-t6d/Kepler/Text/Reduction3Thm13B.lean
# 期望：module_count = 1162；Assembly entries = 1（GoodListDefs）；umbrella = False
```

patch：`patch_t13b.diff`（仅新增 `Reduction3Thm13B.lean`，147 行）。
oleans：`build/Kepler/Text/Reduction3Thm13B.olean`。

---

# T5B-defs 续（patch A，DEF-FIX 定义批）— subdivFace0Alt / subdivFace0Alt2

## D-0 结论

- 按章程 `docs/def-fix-charters/subdivface-alt-defs/CHARTER.md`（`5037b1ca`）
  补两件纯定义：`subdivFace0Alt`（tame_defs2.hl:368-381）+
  `subdivFace0Alt2`（:389-397），各带 nil 基例平凡事实。
- 岛编译 `RC=0`；两件 nil 引理 `#print axioms = [propext]`（⊆ 标准三）；
  零 axiom/sorry/admit/native_decide；零既有陈述改动。
- 文件：`lean/Kepler/Text/Reduction3DefsSubdivAlt.lean`（82 行）。
- 源级闭包仅 **7 模块**（5 Kepler + 2 Mathlib），**Assembly 条目 0**
  （`logs/closure_T5Bdefs.txt`）。
- patch `patch_t5b_defs.diff` 在 `5037b1ca` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。

## D-1 章程 §1 比对（`#check` 打印 vs HOL）

| Lean 签名（`logs/compile_T5Bdefs.log` 实测） | HOL |
|---|---|
| `subdivFace0Alt : Graph → Face → Nat → Nat → List (Option Nat) → Face × Graph` | `subdiv_face0_alt g f u n vos`，返回 `(face × graph)` |
| `subdivFace0Alt2 : Graph → Face → Nat → List (Nat × Nat × Nat) → Face × Graph` | `subdiv_face0_alt2 g f n0 uvns`，返回 `(face × graph)` |

## D-2 DIFFERS（章程 §3 折算口径）

| HOL | Lean | 说明 |
|---|---|---|
| `graph/face` | `Graph/Face` | 类型特化。 |
| `countVertices`/`nextVertex` | `Graph.countVertices`/`Face.nextVertex` | 逐字。 |
| `upt a b` | `List.range' a (b - a)` | 截断减恒等；`subdivFace0Alt` 的 `upt (countVertices g) (countVertices g + n)` ↦ `List.range' g.countVertices n`（与 D2 `subdivFace0Beta` 同折算法）；`subdivFace0Alt2` 的 `upt n0 (n0+n)` ↦ `List.range' n0 n`。 |
| `the vo` | `vo.getD 0` | `vo = NONE` 支已排除。 |
| `nextVertex f u = v /\ n = 0` | `f.nextVertex u == v && n == 0` | Bool 条件，与 D2 `subdivFace0Beta` def 逐字同款式（beq_iff_eq 等价）。 |
| `(f1,f2,g')` let 模式 | `let (_, f2, g') := splitFace …` | 右结合三元组投影。 |
| `ℕ` 记法 | `Nat` | **机械注**：本文件按章程窄闭包只 import `Kepler.Graphs.FaceDivision`（闭包 7 模块、零 Assembly），该闭包不带 Mathlib 的 `ℕ` 记法 ⇒ 全文件写 `Nat`（与 `ℕ` 同一常量）。 |

## D-3 附带平凡事实

- `subdivFace0AltNil : subdivFace0Alt g f u n [] = (f, g)`（rfl）
- `subdivFace0Alt2Nil : subdivFace0Alt2 g f n0 [] = (f, g)`（rfl）
- 两件 `#print axioms = [propext]`，零 sorryAx。**未**借机证任何 T5B 定理（章程 §3）。

## D-4 闸门 / 复跑

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3DefsSubdivAlt.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3DefsSubdivAlt.lean
# 期望：两条 #check 签名如上表；两条 axioms = [propext]；RC=0
```

comment-depth = 0；禁词仅头注纪律行与 `#print axioms` 探针；
patch：`patch_t5b_defs.diff`（仅新增
`lean/Kepler/Text/Reduction3DefsSubdivAlt.lean`，82 行）。
oleans：`build/Kepler/Text/Reduction3DefsSubdivAlt.olean`。

## D-5 下一批（patch B，等 patch A 验收）

T5B 6 件自由件（①subdivSingleStepPaired ②subdivTripleStepPaired
③subdivFace0BetaFoldlSteps + ④Alt ⑤subdivSingleStepNseg
⑥subdivFaceSubdivFace0Beta）+ 本批解锁 3 件
（subdivFace0Alt2FoldlSteps/_alt、subdivFace0BetaSubdivFace0Alt）。
⑥ 的桥 `#check` 现状（先报后动笔）：
- `Kepler.Graphs.subdivFace' : Graph → Face → Vertex → Nat → List (Option Vertex) → Graph`
  （`FaceDivision.lean:60`，nil 支 = `makeFaceFinal f g`）；
- `Kepler.Graphs.subdivFace : Graph → Face → List (Option Vertex) → Graph`
  （`:76`，`subdivFace g f vos = subdivFace' g f vos.head!.get! 0 vos.tail`）；
- `Kepler.Graphs.makeFaceFinal : Face → Graph → Graph`（`:28`）。
⇒ 桥形 = `subdivFace' g f u n vos = makeFaceFinal (β).2.1 (β).2.2`，
`β := subdivFace0Beta g f (some u) n vos`；**不是 rfl**（两边都是 list 递归，
mu-归纳 ~40 行），已在本车道实现待 patch B 一并交（T5B 文件草稿在
`/tmp/j3-t6d/Kepler/Text/Reduction3Thm5B.lean`，等 patch A 验收后按新 defs 复编）。

---

# T5B 续（patch B，定理批）— subdiv 族 9 件

## B-0 结论

- 9 件落成：6 件自由件（§A–§D）+ patch A 解锁 3 件（§E–§F）。
- 岛编译 `RC=0`；9 件 `#print axioms` 全 = `[propext]`（⊆ 标准三），零 sorryAx。
- 文件：`lean/Kepler/Text/Reduction3Thm5B.lean`（297 行 ≤450，单文件；
  import `Reduction3DefsSubdivAlt` + `Reduction3DefsLayer`）。
- patch `patch_t5b.diff` 在 `fe9af6a1` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。
- 未跑 `lake build`/`auto_gate`/地图仪器；单编译 + `nice -n 19`。

## B-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `subdivSingleStepPaired` | `Reduction3Thm5B.lean:53` | `reduction3.hl:1499` | `[propext]` |
| `subdivTripleStepPaired` | `…:76` | `:1548` | `[propext]` |
| `subdivFace0BetaFoldlSteps` | `…:90` | `:1522` | `[propext]` |
| `subdivFace0BetaFoldlStepsAlt` | `…:130` | `:1537` | `[propext]` |
| `subdivSingleStepNseg` | `…:139` | `:1729` | `[propext]` |
| `subdivFaceSubdivFace0Beta` | `…:189` | `:1479` | `[propext]` |
| `subdivFace0Alt2FoldlSteps` | `…:208` | `:1560` | `[propext]` |
| `subdivFace0Alt2FoldlStepsAlt` | `…:224` | `:1572` | `[propext]` |
| `subdivFace0BetaSubdivFace0Alt` | `…:265` | `:1454` | `[propext]` |

编译日志：`logs/compile_T5B.log`（RC=0 + 9 条 axioms 实报）。

## B-2 路线与差异

1. **paired 两件**（:1499/:1548）：定义展开 + `obtain` 三元分解，`rfl` 收口。
   Bool 条件 `==/&&` 随 D2 def（DIFFERS ①）。
2. **beta foldl 桥**（:1522/:1537）：对 `vos` 归纳（generalizing `uo n f g`），
   每步用 `change` 到 `subdivFace0Beta` 的展开形 + IH；分支条件用
   `if_pos/if_neg`；末支 `dsimp only` 消解 `splitFace` let 模式。
3. **nseg**（:1729）：对 `n` 归纳（generalizing `k`），
   `List.replicate_succ` + `foldl_cons`，步进 `subdivSingleStep ((some u,k),f,g) none
   = ((some u,k+1),f,g)` 定义级；算术 `simp only [Nat.add_comm, Nat.add_left_comm]`。
4. **subdivFace_subdivFace0_beta**（:1479）：自建私有桥
   `t5b_subdivFace'_beta : subdivFace' g f u n vos = makeFaceFinal (β).2.1 (β).2.2`
   （`β = subdivFace0Beta g f (some u) n vos`）——同构循环的 mu-归纳（nil rfl；
   `vo=none` 步进 `n+1`；`some v` 支两条 `show … from rfl` 展开 + `if_pos/neg`）；
   公开件再经 `subdivFace` 的 `head!.get!`/`tail` 定义级方程与
   `subdivFace0Beta g f none 0 (some w :: rest) = subdivFace0Beta g f (some w) 0 rest`
   （rfl）收口。`his : (vos.headD none).isSome = true` ⇔ HOL `isSome (HD vos)`。
5. **alt2 foldl 桥**（:1560/:1572）：对 `uvns` 归纳，步进用
   `subdivTripleStep` 的定义级展开（`show … from rfl`），`.2` 取 Graph 对。
6. **beta-subdivFace0-alt**（:1454）：私有 `t5b_beta_alt`（同构循环归纳）
   + 公开件两合取；第一合取先 `obtain` 头项、`cases` NOONE/SOME、
   `headD` 归约，再用 `subdivFace0Beta … none 0 (some w :: rest)` 的 rfl 归约。

## B-3 机械雷区（新，重要）

- **`(if c then a else b).2` 不是 definitional 等于
  `if c then a.2 else b.2`**（`c : Bool` 的变量表达式时 `Decidable` 实例不归约）。
  因此不能把 `.2/.2.1` 用 `change` 推进 ite 分支；必须
  `rw [show β = (if c then … else …) from rfl]` 展开 β 本体，再
  `by_cases h : c` + `rw [if_pos h/if_neg h]`。本批 `t5b_subdivFace'_beta` 与
  `t5b_beta_alt` 的 `some v` 支初版即栽在此（已修）。
- `foldl` 桥那件无 `.2` 投影、`change` 可直接用（对照）。
- `dsimp only` 在 `rw [if_neg]` 后可把 `splitFace` 的 let 模式消成投影，
  `exact ih _ _ _` 依赖 proof-irrelevance/defeq 可收。

## B-4 未做（J2/Aq12 门禁，按令不动）

`subdivSingleStepBetwn` :1665、`subdivSingleStepInitialSeg` :1742、
`subdivSingleStepFinalSeg` :1767（betwn 系）。T5 至此只剩这 3 件。

## B-5 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm5B.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm5B.lean
# 期望：9 条 #print axioms 全 [propext]，RC=0
```

patch：`patch_t5b.diff`（仅新增 `Reduction3Thm5B.lean`，297 行）。
oleans：`build/Kepler/Text/Reduction3Thm5B.olean`。

---

# T5C 续（Aq12 betwn_cap_point 链侧重证 + T5 剩余 3 件）

## C-0 结论

- 4 件落成：`betwnCapPoint`（AQ12.hl:987 链侧重证）+
  `subdivSingleStepBetwn` / `subdivSingleStepInitialSeg` /
  `subdivSingleStepFinalSeg`（reduction3.hl:1665/:1742/:1767）。
- 岛编译 `RC=0`；4 件 `#print axioms` 全 = 标准三，零 sorryAx。
- 文件：`lean/Kepler/Text/Reduction3Thm5C.lean`（247 行 ≤450）。
- 窄闭包：**1125 模块**，`Kepler.Assembly*` 仅 1 条 = `GoodListDefs`，
  **无伞模块**（`logs/closure_T5C.txt`）。
- patch `patch_t5c.diff` 在 `e82d403a` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。
- **T5 板全清**（除已判 BLOCKED 者；本批 3 件即 J2 缓件）。

## C-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `betwnCapPoint` | `Reduction3Thm5C.lean:66` | `AQ12.hl:987` | `[propext, Classical.choice, Quot.sound]` |
| `subdivSingleStepBetwn` | `…:107` | `reduction3.hl:1665` | `[propext, Classical.choice, Quot.sound]` |
| `subdivSingleStepInitialSeg` | `…:181` | `:1742` | `[propext, Classical.choice, Quot.sound]` |
| `subdivSingleStepFinalSeg` | `…:212` | `:1767` | `[propext, Classical.choice, Quot.sound]` |

编译日志：`logs/compile_T5C.log`。

## C-2 路线（HOL 支撑 → Lean 现成件）

- `betwnCapPoint`：**不用** HOL 的 eq_last_next/betwn_cat_point_mem/
  uniq_betwn_cat_point/betwn_cat_point_last/LAST_cat 一路；直接特化
  `Kepler.Graphs.split_between`（ListAuxLemmas:414，切点形）+
  `TameSpine.notBetwn1` 判负 `if (v = l)`。**~10 行**。
- `HD_BETWN2` **不需要**：`Graphs.next_between` + `TameSpine.nextVertexNextEl`
  + `betwnCapPoint` + `t5c_betwn_nil` 直接得
  `between u v = next_el u :: between (next_el u) v`。
- `t5c_betwn_nil`（私有，~30 行）：`sizeBetwn` + `indexfOne`/`nextElIndexf`
  + `indexfZeroEq`（Spine 件，与 `between` 同一 BEq 世界）。
- `subdivSingleStepBetwn`：`Nat.strong_induction_on`（不新建 `size_induct`）；
  `next_between` 得 `next_el u ∈ between u v` → `betwnCapPoint` 拆首元 →
  `nextVertex_next_el` 使步进走等后继支 → 余段强归纳
  （`nextEl w = v` 收口用 `prevEl_nextEl`）。
- InitialSeg/FinalSeg：`t5c_betwn_nil` 空段支 + `subdivSingleStepBetwn`
  非空支 + `prevEl_nextEl`/`nextEl_prevEl`/`prevEl_mem_of_mem`。

## C-3 机械雷区（新，已记 Evidence E-33）

1. **BEq 实例世界不一致**：`Reduction4.notBetwn1/2` 的 `between` 用
   「`DecidableEq` 派生的 BEq」（`instBEqOfDecidableEq`），
   `split_between`/本文件定理用 ambient `[BEq]` ⇒ `h ▸ hl` 直接报
   type mismatch。改用 **`TameSpine.notBetwn1/2`**（ambient BEq 世界）。
2. **`h ▸ hmem` 的 motive 歧义**：当被改写的元素与 `between` 起点是同一项
   （如 `u`）时，Lean 会把两处都绑到同一 metavariable ⇒ 用
   `Eq.mp (congrArg (fun x => x ∈ between f.vertices u v) h.symm) hmem`
   固定 motive。
3. **自指重写死循环**：`h : u = nextEl f.vertices u` 时 `simp [h]` 会
   maxRecDepth 爆栈（u → nextEl u → …）⇒ 不用 `simp [h]`，用显式 cast。
4. `Nat.strong_induction_on` 的 case 名是 `h`（不是 `ind`）。

## C-4 `b_nfgtransk` 缺口表（本批后更新）

**subdiv 件：0 缺口。** b_nfgtransk（reduction3.hl:4442）证明直接消费的
subdiv 族全部已落：

| b_nfgtransk 的 subdiv 依赖 | Lean 件 | 状态 |
|---|---|---|
| `subdivFace0_beta` | `subdivFace0Beta`（D2） | ✅ |
| `subdivFace0_beta_foldl_steps_alt` | `subdivFace0BetaFoldlStepsAlt`（T5B） | ✅ |
| `subdivFace0_alt2` | `subdivFace0Alt2`（patch A） | ✅ |
| `subdiv_single_step` | `subdivSingleStep`（D2） | ✅ |
| `subdiv_single_step_initial_seg` | `subdivSingleStepInitialSeg`（T5C） | ✅ |
| `subdiv_single_step_final_seg` | `subdivSingleStepFinalSeg`（T5C） | ✅ |

非 subdiv 依赖亦全部已落：`batch_k`（T11）/`marked_list_element_pre`（T13B）/
`minimalFace_core`（T4TheoryB）/`transform_count_non0`（T2 条件槽，
assumptionSetK10 给 hfinal）/`el_core_triple`（T3）/`last_core_triple`（T3）/
`cond_pair`（T11）/`assumption_setK10`（D3b）/`dest_triple_full`（D1）/
`Hojodcm.ytrans_mem_rtrans_v0`=`ytransMemRtrans`/`Dangeyj.mem_imp_not_nil`
=`memImpNotNil`（MoreLemma2Naming）/`mem_minimalVertex`=`memMinimalVertex`
（TameSpine TameList58:190）。⇒ `b_nfgtransk` 仅剩**装配**（assumptionSetK10
前提包实例化 + `vertices_set2 g` 的定义展开入 `hv2`），**无缺件**。
`b_nfgtrans1`（:5232）仍缺 `bNfgtransSuc`（T12，j3def 在飞）；其余
（`prebatch0`/`dest_triple0_rcons`/`subdivSingleStepNseg`/`nextVertex_next_el`/
`prevEl_mem_of_mem`/`nextEl_prevEl`）均已落。

## C-5 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm5C.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm5C.lean
# 期望：4 条 #print axioms = 标准三，RC=0
```

patch：`patch_t5c.diff`（仅新增 `Reduction3Thm5C.lean`，247 行）。
oleans：`build/Kepler/Text/Reduction3Thm5C.olean`。

---

# T5D 续（`b_nfgtransk` 装配 + nfgtrans_transform_count 解锁）

## D5-0 结论

- 2 件落成：**`bNfgtransk`**（reduction3.hl:4442，`b_nfgtrans` 族收口）+
  **`nfgtransTransformCount`**（:4314，T11 曾判 BLOCKED，本批经 patch A 的
  `subdivFace0Alt2` + T5B 的 `subdivFace0Alt2FoldlStepsAlt` 解锁）。
- 岛编译 `RC=0`；两件 `#print axioms` = 标准三，零 sorryAx。
- 文件：`lean/Kepler/Text/Reduction3Thm5D.lean`（207 行 ≤450）。
- 窄闭包：**1205 模块**，`Kepler.Assembly*` 仅 1 条 = `GoodListDefs`，
  **无伞模块**（`logs/closure_T5D.txt`）。
- patch `patch_t5d.diff` 在 `2427169b` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。
- `b_nfgtrans1`(:5232) 已由 T12C 落库（`t12c_b_nfgtrans1`），未重落。

## D5-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `bNfgtransk` | `Reduction3Thm5D.lean:71` | `reduction3.hl:4442` | `[propext, Classical.choice, Quot.sound]` |
| `nfgtransTransformCount` | `…:191` | `:4314` | `[propext, Classical.choice, Quot.sound]` |

编译日志：`logs/compile_T5D.log`。

## D5-2 DIFFERS（载体/折算；语义逐字）

| HOL | 本文件 | 说明 |
|---|---|---|
| `assumption_setK10`（闭 Prop） | `assumptionSetK10Full` | DefsAssumptionInst 三槽实例化（D3b 批准配方）；前提 `element_pre` 槽经 `markedListElementPre`（`hmq.2`+`hv2`）供给。HOL 证体首行 TYPIFY 后未再消费。 |
| `vertices_set2 g` | `{v : ℕ | v ∈ g.vertices}` | Assembly def 定义展开，避伞 import（T13B 口径）。 |
| `~finalGraph g` / `fgraph g` / `match_quotient_list` | `g.final = false` / `fgraphOfGraph g` / `matchQuotientList g L N` | 逐字折算；`hmq.2` 即 fgraph 等式。 |
| `FST f` / `is_restricted (hypermap_of_list L)` | `f.vertices` / 载体参数 `IsRestrictedL`（nfgtrans_transform_count 用） | 后者在 HOL 证体未消费，作载体参数保留。 |
| `core L r = f.vertices`（HOL 由 minimalFace_core 供给） | `minimalFaceCore`（T4TheoryB） | 用于把 K10 的 `(prevEl (core L r) v, v) = x` 前提与 `destTripleFull (core L r)` 转写到 `f.vertices` 口径。 |

无 hfinal/条件槽（K10 结论直接给 `0 < transformCount`）。

## D5-3 装配路线（bNfgtransk）

1. `minimalFaceCore`（非 J2）→ `core L r = f.vertices`。
2. `markedListElementPre` → `elementPre L N`；`assumptionSet3_of_assumptionSetK10`
   （T10）实例化 → 取 `0<transformCount`/`nextEl fx x ∈ r`/`∀i<k z∈r,y∈r`/
   `core.Nodup`/`(nextEl fx x).1 = v`/`∀u∈r, u.1∈core`。
3. LHS：`bNfgtrans0` 展开 + `batchK`（T11）→ 对 `destTriple0 f.vertices [] 段` 的
   foldl；`← hfx` 对齐 `fst_u0`。
4. RHS：`subdivFace0BetaFoldlStepsAlt`（T5B）→ `destTripleFull` 展开 →
   两次 `List.foldl_append` 拆 初段/中段/末段。
5. 初段：`subdivSingleStepInitialSeg`（T5C）→ 首态；`condPair`（T11）两次
   对齐 `fst_u0`（含 `hhead`/`hnextv` 消去）。
6. 中段：前提 ∃ 的 foldl 等式 `← hfold` 直接代入 `((some v'',0),f0,g0)`。
7. 末段：`lastCoreTriple` + `x.1 = prevEl` 归约 → 条件支 `hbet` 把 betwn
   从 `f.vertices` 口径换到 `f0.vertices` → `subdivSingleStepFinalSeg`（T5C）
   收 `((some x.1,0),f0,g0)`。两侧 `.2` 同为 `(f0,g0)`。

## D5-4 机械雷区（T5D 新增）

1. `h : uvns = coreTripleV4` 下对 `uvns[0]'p` 做 `rw [← h]` 报 motive 不
   type correct（proof arg 依赖 length）⇒ 私有 `t5d_getElem_eq_of_eq`
   （proof irrelevance，T6D 先例）。
2. `rw [← hk]`（hk : k = transformCount）方向：目标 `0 < k` 要 `rw [hk]`；
   目标 `take k` 要 `rw [← hk]` 再 `← coreTripleV4_length`。
3. `assumptionSetK10` 前提顺序（elementPre 在 newvertexPrepped 之前）与
   `assumptionSet3` 不同（newvertexPrepped 在 Marked 之前、elementPre 在
   Marked 之后）——两个 `⟨⟩` 按各自 def 顺序写。

## D5-5 `reduction_D` 剩余前置表（bNfgtransk 落库后更新）

**已落（reduction_D 直接消费）**：

| reduction_D 依赖 | Lean 件 | 状态 |
|---|---|---|
| `assumption_set3_assumption_setK10` | `assumptionSet3_of_assumptionSetK10`（T10） | ✅ |
| `marked_list_element_pre` | `markedListElementPre`（T13B） | ✅ |
| `nfgtrans_transform_count` | `nfgtransTransformCount`（T5D） | ✅ |
| `b_nfgtransk` | `bNfgtransk`（T5D） | ✅ |
| `Reduction1.loop_choice_props` | `loopChoiceProps`（T4TheoryA） | ✅ |
| `Tame_list.quotient_all_uniq` | `quotientAllUniq`（MoreLemma2a23 / TameList9） | ✅ |
| `mem_minimalVertex` | `memMinimalVertex`（TameList58） | ✅ |
| 结论 `restricted_hypermaps_are_planegraphs_v4` | `restrictedHypermapsArePlaneGraphsV4`（TameSpine JcajyduShell:95） | ✅（Spine 闭包需核） |
| `minimalFace_core` | `minimalFaceCore`（T4TheoryB） | ✅ |

**仍缺（reduction_D 仍 BLOCKED）**：
1. **`reduction_C`（HOL reduction3.hl:2629，装配主件）**——树内零命中；
   它自身还调 `reduction_B`（上游），是 reduction_D 的**主缺口**。
2. 前提侧谓词形态：`planegraphP p g`（树内零命中，HOL 平面图谓词）；
   `good_faces_v3 g`（仅 `Kepler.Assembly.GoodFacesV3` 伞内 / `TameCorrList`
   镜像，窄闭包需选点）；`p = foldr maxn 0 (MAP sizel L) - 3`（maxn/foldr
   算术件未落）。
3. 结论平台：`restrictedHypermapsArePlaneGraphsV4` 在 TameSpine 岛
   （JcajyduShell），若 reduction_D 走链岛需闭包核验或桥。

## D5-6 复跑命令

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm5D.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm5D.lean
# 期望：2 条 #print axioms = 标准三，RC=0
```

patch：`patch_t5d.diff`（仅新增 `Reduction3Thm5D.lean`，207 行）。
oleans：`build/Kepler/Text/Reduction3Thm5D.olean`。

---

# reduction_C 考古批（T7B 判定）

## RC-0 判词：**BLOCKED（J2 传递门禁）**——本批无 patch

`reduction_C`（reduction3.hl:2629）证明体第一行即 `MATCH_MP_TAC reduction_B`，
而 **`reduction_B`（:2478）证明体内直接断言
`transform_assumption_v2 L`（`REWRITE_TAC[Reduction2.transform_assumption_v2_lemma]`）**
——即 TAV2/J2 门禁；`reduction_B` 再经 `reduction_A`（:2278，T6 判词
"维持 J2 传门禁"：`reduction_subdivFace2` 两件 TAV2）。故 reduction_C 为
**J2 传递门禁**，按纪律不硬做、不自造 TAV2 定义或条件槽（`transform_assumption_v2`
树内未定义，要做条件槽须先立定义 → 属 DEF-FIX/裁决范畴）。

## RC-1 陈述（逐字摘要）

```
assumption_set3 ∧
(∀ L N Nk g p fs f v k r x fx uvns gk fk vs vs',     -- 23 前提
   good_list ∧ good_list_nodes ∧ is_restricted ∧ newvertex_prepped ∧
   marked_list ∧ ~final_list ∧ match_quotient_list ∧ ~finalGraph ∧
   planegraphP p g ∧ good_faces_v3 g ∧ vertices_set2 g = elements_of_list (fgraph g) ∧
   p = foldr maxn 0 (MAP sizel L) - 3 ∧ fs = nonFinals g ∧ f = minimalFace fs ∧
   v = minimalVertex g f ∧ (r,x) = loop_choice2 g L N ∧ uvns = core_triple_v4 L N r x ∧
   vs = dest_triple_full (FST f) v uvns ∧ vs' = MAP the (filter isSome vs) ∧
   gk = SND(subdivFace0_alt2 g f (countVertices g) uvns) ∧
   fk = FST(subdivFace0_alt2 …) ∧ k = transform_count L N r x ∧
   Nk = ntrans L N r x k ∧ fx = find_face L x
 ==> fgraph gk = quotient_list L Nk ∧ good_faces_v3 gk ∧
     sizel (faceListAt gk) = countVertices gk ∧
     vertices_set2 gk = elements_of_list (fgraph gk) ∧
     gk = SND(SND (subdivFace0_beta g f NONE 0 vs)) ∧
     fk = FST(SND (subdivFace0_beta g f NONE 0 vs)) ∧
     core L (rtrans L N r x k) = FST fk)
==> restricted_hypermaps_are_planegraphs_v4
```
（`reduction_B` 同形，但末合取为 `list_pairs (FST fk) = rtrans L N r x k`。）

## RC-2 依赖面 `#check` 表（`logs/probe_redc.log`）

**已落（可用）**：

| HOL 依赖 | Lean 件 | 位置 |
|---|---|---|
| `assumption_set3` | `assumptionSet3` | D3b |
| `subdivFace_subdivFace0_beta` | `subdivFaceSubdivFace0Beta` | T5B |
| `final_list_rot` | `finalListRot` | TameList8:563 |
| `face_rep` | `faceRep` | TameList31:152 |
| `fgraph_makeFaceFinal` | `fgraphMakeFaceFinal` | TameList2:154 |
| `Tame_list.AQIUNPP3` | `aqiunpp3` | TameList17:255 |
| `normal_list_uniq_nonnil` | `normalListUniqNonnil` | TameList6:630 |
| `normal_list_list_of_darts` | `normalListListOfDarts` | TameList5:146 |
| `final_list_core` | `finalListCore` | TameList47:136 |
| `hd_vs_some_v` / `last_vs_some_prev` | `hdVsSomeV` / `lastVsSomePrev` | T4TheoryB:250/289 |
| `planegraphP`（前提谓词） | `PlaneGraphPSpine` | TameList58:170 |
| `good_faces_v3`（前提谓词） | `TameCorrList.GoodFacesV3` | TameCorrList:80（已裁定） |

**缺失（`#check` unknown）**：

| HOL 依赖 | 锚 | 缺什么 |
|---|---|---|
| `reduction_A` / `reduction_B` / `reduction_C` | :2278/:2478/:2629 | 三件装配体全部未落（J2 传递） |
| `Reduction2.transform_assumption_v2_lemma` | Reduction2 | **TAV2 本体未定义/未落（J2 总门禁）** |
| `final_list_pairs` | :2571 | 未落（`list_pairs (MAP FST r) = r`） |
| `final_list_pairs_core` | :2593 | 未落（需上件 + `finalListCore`） |
| `marked_list_mark_rtrans` | :2611 | 未落（证明吃 TAV2） |
| `Kbwpbhq.final_list_transform_count` | KBWPBHQ.hl:352 | 未落（**陈述即吃 TAV2**） |
| `good_faces_makeFaceFinal` | reduction3.hl:2428 | 未落（reduction_B 支撑） |
| `Reduction2.facesAt_v2_uniq` | reduction2.hl:1611 | 未落（reduction_B 支撑） |
| `vs_nonnil` | reduction3.hl:2449 | 未落（reduction_B 支撑） |

## RC-3 reduction_D 另两项缺口（前提槽，已核形态）

1. `planegraphP p g` → **`Kepler.Text.TameSpine.PlaneGraphPSpine p g`**
   （TameList58:170，HOL tame_defs2.hl:437-439 逐句镜像
   `RTranCl (next_plane p) (Seed p) g`；AFP 形 `Kepler.Graphs.PlaneGraphsP`
   多一 `∧ g.final` 合取，需按 HOL 形取 Spine 件）。前提槽，无缺件。
2. `good_faces_v3 g` → **`Kepler.Text.TameCorrList.GoodFacesV3 g`**
   （TameCorrList:80；编排者裁定无需 DEF-FIX）。
3. `p = foldr maxn 0 (MAP sizel L) - 3` →
   **`p = (L.map (fun l => l.length)).foldr max 0 - 3`**
   （`maxn ↦ Nat.max`、`sizel ↦ List.length`；纯前提槽，无缺件）。

## RC-4 结论与建议

- `reduction_C` / `reduction_B`：**BLOCKED 于 J2（TAV2）**，归 J2 板
  （等 j2w2 的 `transform_assumption_v2_lemma`）；非 J2 支撑缺 6 件
  （`final_list_pairs`/`final_list_pairs_core`/`marked_list_mark_rtrans`/
  `final_list_transform_count`/`good_faces_makeFaceFinal`/
  `facesAt_v2_uniq`/`vs_nonnil`，其中前 4 件与 TAV2 耦合）。
- 本批按纪律**无 patch、无新文件**（不自造 TAV2 定义/条件槽）。
- 可顺手补的非 J2 小件候选（供排期）：`final_list_pairs`(:2571，若独立于
  TAV2 可证——HOL 证明只吃 `final_list_rot`+`good_list`+`uniq`，**非 J2**！）
  + `final_list_pairs_core`(:2593) 两件，约 40-60 行，可作独立小批
  （但它们只服务 J2 板的 reduction_C，优先级低）。

## RC-5 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d /tmp/j3-t6d/probe/ProbeRedC.lean
# 期望：已落 15 条 #check 通过；10 条 unknown（见 RC-2 缺失表）
```

---

# T7C 续（reduction_C 的非 J2 支撑两件）

## T7C-0 结论

- 2 件落成：`finalListPairs`（reduction3.hl:2571）+
  `finalListPairsCore`（:2593）——reduction_C 证明体的两个非 J2 支撑。
- 岛编译 `RC=0`；两件 `#print axioms` = 标准三，零 sorryAx。
- 文件：`lean/Kepler/Text/Reduction3Thm7C.lean`（145 行 ≤450）。
- 窄闭包：**1206 模块**，`Kepler.Assembly*` 仅 1 条 = `GoodListDefs`，
  **无伞模块**（`logs/closure_T7C.txt`）。
- patch `patch_flp.diff` 在 `be5231e5` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。
- **reduction_C/B/A 本体仍 BLOCKED（J2 传递，见上一节考古）**；本批只削其
  非 J2 支撑。

## T7C-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `finalListPairs` | `Reduction3Thm7C.lean:110` | `reduction3.hl:2571` | `[propext, Classical.choice, Quot.sound]` |
| `finalListPairsCore` | `…:129` | `:2593` | `[propext, Classical.choice, Quot.sound]` |

编译日志：`logs/compile_T7C.log`。

## T7C-2 DIFFERS（折算；语义逐字）

| HOL | 本文件 | 说明 |
|---|---|---|
| `MAP FST r` / `list_pairs` | `r.map (fun d => d.1)` / `listPairs` | 同批折算。 |
| `is_restricted (hypermap_of_list L)` | `(hypermapOfList L hL).IsRestricted` | 链侧 `hypermapOfList` 吃 hL（前提 `good_list L` 即 hL）。 |
| `all (\x. MEM x (list_of_darts L)) r` | `∀ d ∈ r, d ∈ listOfDarts L` | 逐字。 |
| `final_list` | 链侧 `finalList` | 证体内过 `ChainBridge.finalList_iff_finalListSpine`（Iff.rfl 同体）。 |
| `core L r` | 链侧 `core` | 证体内私件 `t7c_coreEqCoreSpine`（`parts_eq_partsSpine` + headD/head! 点态）转 Spine 形。 |

## T7C-3 路线

- `finalListPairs`：`finalListRot`（TameList8）→ `r.rotate n = find_face L x`；
  `rotSym` 反向 → `find_face.rotate m = r`；`faceRep`（TameList31）+
  `memFindFace`（TameList6）→ `listPairs (find_face.map fst) = find_face`；
  私件 `t7c_listPairs_rotate`（listPairs/rotate 交换）收口。
- `finalListPairsCore`：`finalListCore`（TameList47）→ `coreSpine = r.map fst`；
  私件 core 桥 + 上件直投。

## T7C-4 机械雷区

- 三件私有辅助均**同证重落**（Assembly `ell_rotateOne`/`ell_listPairs_rotate`、
  TameList50 `listPairsZipRotate`、T4TheoryB `coreEqCoreSpine` 都是 private
  或伞内，不可 import）：`t7c_rotateOne`（~10）/`t7c_listPairs_rotate`
  （~22，`List.zipWith_rotate_distrib` + `zip_eq_zipWith` + `rotate_rotate`）/
  `t7c_coreEqCoreSpine`（~8）。

## T7C-5 reduction_C 支撑缺口（更新）

已落：`final_list_pairs` ✅（本批）、`final_list_pairs_core` ✅（本批）、
`assumption_set3` ✅、`AQIUNPP3` ✅、`normal_list_uniq_nonnil` ✅、
`normal_list_list_of_darts` ✅、`subdivFace_subdivFace0_beta` ✅、
`final_list_rot`/`face_rep`/`fgraph_makeFaceFinal`/`hd_vs_some_v` ✅。
仍缺（reduction_B/C 用，均与 TAV2 耦合或需对 J2 板的证明体）：
`final_list_transform_count`（KBWPBHQ:352，**陈述吃 TAV2**）、
`marked_list_mark_rtrans`（:2611，**证明吃 TAV2**）、
`good_faces_makeFaceFinal`（:2428）、`facesAt_v2_uniq`（reduction2.hl:1611）、
`vs_nonnil`（:2449）。前三者不可脱离 J2 单独落；后三者若需要可另行评估
（服务 reduction_B 与 T14）。

## T7C-6 复跑

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm7C.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm7C.lean
# 期望：2 条 #print axioms = 标准三，RC=0
```

patch：`patch_flp.diff`（仅新增 `Reduction3Thm7C.lean`，145 行）。
oleans：`build/Kepler/Text/Reduction3Thm7C.olean`。

---

# T7D 续（reduction_B/C 的非 J2 支撑三件；+4 件 HOL 前置）

## T7D-0 结论

- 3 件指定件落成：`goodFacesMakeFaceFinal`(:2428) / `facesAtV2Uniq`
  (reduction2.hl:1611) / `vsNonnil`(:2449，条件槽形)。
  另 4 件 HOL 前置一并落公开：`facesAtMakeFaceFinal`(:2409) /
  `facesAtV2MakeFaceFinal`(:2381) / `facesAtMapFinal`(:2414) /
  `facesAtV2MapFinal`(:2387)。
- 岛编译 `RC=0`；7 件 `#print axioms` 全 ⊆ 标准三（`facesAtMakeFaceFinal`
  仅 `[propext]`），零 sorryAx。
- 文件：`lean/Kepler/Text/Reduction3Thm7D.lean`（332 行 ≤450）。
- 窄闭包：**1208 模块**，`Kepler.Assembly*` 仅 1 条 = `GoodListDefs`，
  **无伞模块**（`logs/closure_T7D.txt`）。
- patch `patch_t7d.diff` 在 `8b7eb08d` `git apply --check` PASS，
  scratch apply 逐字节一致；olean 已复制到 `build/Kepler/Text/`。

## T7D-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `facesAtMakeFaceFinal` | `Reduction3Thm7D.lean:205` | `reduction3.hl:2409` | `[propext]` |
| `facesAtV2MakeFaceFinal` | `…:218` | `:2381` | 标准三 |
| `facesAtMapFinal` | `…:228` | `:2414` | 标准三 |
| `facesAtV2MapFinal` | `…:239` | `:2387` | 标准三 |
| `goodFacesMakeFaceFinal` | `…:251` | `:2428` | 标准三 |
| `facesAtV2Uniq` | `…:276` | `reduction2.hl:1611` | 标准三 |
| `vsNonnil` | `…:303` | `reduction3.hl:2449` | 标准三 |

编译日志：`logs/compile_T7D.log`。

## T7D-2 DIFFERS

① `good_faces_v3` / `facesAt_v2` / `vertices_set2` 用 **TameCorrList 镜像**
（编排者裁定：镜像即 HOL 形，无需 DEF-FIX）。
② `sizel (faceListAt g)` ↦ `g.faceListAt.length`；`uniq` ↦ `.Nodup`；
`MAP FST` ↦ `.map (fun f => f.vertices)`；`replace`/`setFinal`/
`makeFaceFinalFaceList` ↦ Kepler.Graphs 同名件。
③ `is_restricted (hypermap_of_list L)` ↦ `(hypermapOfList L hL).IsRestricted`
（hL 由 good_list 显式给出）。
④ **vs_nonnil 条件槽（批准，T11 口径）**：HOL 的 `good_list/
good_list_nodes/marked_list/¬final_list` 只经 TAV2 用于产出
`core_triple_nonnil` 所需 hfinal；链侧 T2 即 hfinal 条件槽 ⇒ 本件以
`hfinal : finalList L (rtrans L N r x (transformCount L N r x))` +
`hnf : ¬ finalList L r` 替代四载体前提，结论 `vs ≠ []` 逐字；
**J2 落库后调用点实例化即回 HOL 形**。

## T7D-3 路线 / 私有前置

- §0 四私有（同证重落，均无跨模块引用）：`t7d_goodListNodup`
  （GoodList→L.Nodup，链侧 listPairs/uniqFlatten，**不用 Spine 载体**）、
  `t7d_uniqReplaceMap`（HOL :2368）、`t7d_replace_of_not_mem`、
  `t7d_filterReplace`（HOL `mem_fst_setFinal` :14179 的 vertices 形）。
- goodFacesMakeFaceFinal：两边同时 map-final（`facesAtMapFinal` +
  `facesAtV2MapFinal`），`Perm.map` 收口；hlt 由 `sizel faceListAt =
  countVertices` + `v ∈ range countVertices` 得。
- facesAtV2Uniq：`goodListQuotient`（Spine）+ `normalList_iff`/
  `quotientList_eq` 桥 + `simpleHypermapUniq` → GoodList(quotient) →
  L.Nodup → of_map → filter 保 Nodup。
- vsNonnil：destTripleFull 展开 + `destTriple0Nonnil`（T2 无条件）+
  `coreTripleNonnil`（hfinal 槽）。

## T7D-4 机械雷区（新，重要）

- **`rw` 不进入 `replace` 的实参**（Lean 4.32 的 keyed rewriting 在
  `replace f ys (… )` 的第三实参处不重写；实测 plain `rw` 只改 filter 的
  LHS 出现，`conv_rhs => rw [...]` 才改 RHS 内 occurrence）⇒ 本批统一用
  `conv_rhs => rw [List.filter_cons]` 预展开 + `simp only [if_pos/if_neg]`
  （simp 会下钻 replace 实参）。
- `subst haf` 会消去等式右侧的 `f`（不是 `a`）⇒ 用 `simp only [haf]` 就地
  改写在目标内。
- `h ▸` 在 lambda/隐参处易触发 "invalid ▸ notation" ⇒ 用
  `by rw [h] at hp; exact hp` 显式。
- `¬(P f = true)` 与 `P f = false` 的 Bool 折算用
  `cases hp : P f <;> simp_all`。

## T7D-5 **reduction_C 缺口表（收口确认）**

**非 J2 支撑：全清**。已落清单（reduction_C 证明体直接消费）：

| reduction_C 依赖 | Lean 件 | 来源 |
|---|---|---|
| `assumption_set3` | `assumptionSet3` | D3b |
| `final_list_pairs` | `finalListPairs` | T7C |
| `final_list_pairs_core` | `finalListPairsCore` | T7C |
| `good_faces_makeFaceFinal` | `goodFacesMakeFaceFinal` | **T7D** |
| `final_list_rot` / `face_rep` / `fgraph_makeFaceFinal` | `finalListRot`/`faceRep`/`fgraphMakeFaceFinal` | TameList8/31/2 |
| `subdivFace_subdivFace0_beta` | `subdivFaceSubdivFace0Beta` | T5B |
| `hd_vs_some_v` | `hdVsSomeV` | T4TheoryB |
| `AQIUNPP3` / `normal_list_uniq_nonnil` / `normal_list_list_of_darts` | `aqiunpp3`/`normalListUniqNonnil`/`normalListListOfDarts` | TameList17/6/5 |
| `Reduction2.facesAt_v2_uniq` | `facesAtV2Uniq` | **T7D** |
| `vs_nonnil` | `vsNonnil`（条件槽） | **T7D** |

**只剩 2 件 J2（TAV2 耦合，不能脱离 J2 单独落）**：
`Kbwpbhq.final_list_transform_count`（KBWPBHQ.hl:352，**陈述即吃 TAV2**）、
`marked_list_mark_rtrans`（reduction3.hl:2611，**证明吃 TAV2**）。
连同 `reduction_A`/`reduction_B`/`reduction_C` 本体三件，全部归 J2 板
（等 j2w2 的 `transform_assumption_v2_lemma`）。reduction_C 侧再无
非 J2 欠账。

## T7D-6 复跑

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm7D.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm7D.lean
# 期望：7 条 #print axioms ⊆ 标准三，RC=0
```

patch：`patch_t7d.diff`（仅新增 `Reduction3Thm7D.lean`，332 行）。
oleans：`build/Kepler/Text/Reduction3Thm7D.olean`。

---

# T7E 续（`b_nfgtrans_induction` + 件2/件3 判定 + J3 审计增量表）

## T7E-0 结论

- 件1 落成：`bNfgtransInduction`（reduction3.hl:5295）——
  `b_nfgtrans0` 的 SUC 归纳步。至此 **b_nfgtrans 族全清**：
  def（T11）+ `suc`（T12C）+ `1`（T12C）+ `k`（T5D）+ `transform_count`（T5D）
  + `induction`（本批）。
- 岛编译 `RC=0`；`#print axioms` = `[propext, Classical.choice, Quot.sound]`，
  零 sorryAx。文件 `lean/Kepler/Text/Reduction3Thm7E.lean`（189 行 ≤450）。
- 件2（`subdivFace0_alt2_finals` :456 + `subdivFaceFinal2_finals` :488）：
  **BLOCKED**（证据见 T7E-4；`subdivFaceFinal2` 定义树内零命中，需新
  DEF-FIX 章程；弱形 `splitFace_finals` 亦无现成件）。
- 件3（`reduction_subdivFace` :720）：**只报告，不实现**（结论/支撑见 T7E-5）。

## T7E-1 件表

| Lean 名 | 文件:锚行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `bNfgtransInduction` | `Reduction3Thm7E.lean:93` | `reduction3.hl:5295` | `[propext, Classical.choice, Quot.sound]` |

编译日志：`logs/compile_t7e.log`；探针：`logs/probe_t7e.log`。

## T7E-2 DIFFERS（折算；语义逐字）

| HOL | 本文件 | 说明 |
|---|---|---|
| `is_restricted (hypermap_of_list L)` | `(hypermapOfList L hgood).IsRestricted` | 链侧 `hypermapOfList` 吃 `hgood`。 |
| `iota (countVertices g') n = newVs` | `List.range' g'.countVertices n = newVs` | 树内 `iota` 即 `range'`，无桥。 |
| `PRE i` / `PRE (SUC i)` | `i - 1` / `i` | `arith` 折算；HOL 证体亦即时用。 |
| `SND (splitFace …)` | `(splitFace …).2` | `Face × Face × Graph` 右结合；状态形 `((Option ℕ × ℕ) × Face × Graph)` 逐字同。 |
| `~final_list L r` | `¬ finalList L r` | 链侧 `finalList`。 |
| 无 hfinal 槽 | — | 本件不消费 TAV2，纯 `bNfgtrans0` 步进。 |

## T7E-3 路线（HOL 逐句）

`t12c_b_nfgtrans_suc`（T12C）→ `batchNilPrebatchNil`（T13）消前提；
`t12_destTriple0RconsPaired`（T12，rfl 形）展开 rcons；
`t12_prebatch_batch`（rfl）+ `batchNonnil`（T13）消首 if；
`theLastLastPrebatch`（T13）把 `u0` 定到 `ztrans (i-1)`；三分支：

1. `u0 = y`：段 = `nseq n ++ [some z]` → `subdivSingleStepNseg` 后一步拆分；
2. `nextEl u0 = y`（f 侧）→ `hnextiff` 转 f' 侧，一步免拆置位后 nseg；
3. betwn 段：`hbet` 转 f' 侧 + `subdivSingleStepBetwn`（T5C）走完段，
   再 `nextEl_prevEl`+`nextVertexNextEl` 免拆走 `some y`，nseg 收尾。

末步私有件 `t7e_step_split`：`hnot`（`next_el y ≠ z ∨ n ≠ 0`）排除免拆支，
`hnewVs` 对齐 `ws`。

## T7E-4 件2 判定：BLOCKED（机器证据）

三件支撑的树内实况（`#check` 实报，`logs/probe_t7e.log`）：

| HOL 支撑 | Lean 实况 | 判定 |
|---|---|---|
| `Reduction1.splitFace_finals`（:2588 弱形：仅需 `~SND f`） | 无此弱形；有 `splitFace_incr_faces`（需 `pre_splitFace`，强于 HOL 前提）、`set_finals_splitFace`（成员 iff，需 `f ∈ faces g ∧ f.final = false`）、`splitFace_preserve_final`（单向成员） | **缺**（可私有重证，~30 行 filter-replace） |
| `Reduction1.split_face_nonfinal2`（:2614） | `splitFace_nonFinal_face`（rfl：`.2.1.final = false`） | ✅ |
| `MEM_splitFace2`（tame_list.hl:4750） | `splitFace_add_f21'`（需 `f ∈ g.faces`，同 HOL） | ✅ |
| `subdivFaceFinal2` 定义（tame_defs2.hl:397-400） | Kepler 树内 **零命中** | **缺** → 需新 DEF-FIX 章程（现章程仅 `subdivFace0Alt`/`subdivFace0Alt2`） |
| `Reduction1.mem_faces_makeFaceFinal` | 同形件未检出（仅有 `len_faces_makeFaceFinal`/private `facesAt_makeFaceFinal`） | 缺（易补） |

结论：件2 整对 **BLOCKED**（按编排者令：支撑缺则报 BLOCKED 并跳过）。
备注：`subdivFace0Alt2Finals` 单独可攻（仅需私有弱形 `splitFace_finals`，
估 40-70 行）；`subdivFaceFinal2Finals` 在 DEF-FIX 前不可写（陈述含
`subdivFaceFinal2`）。

## T7E-5 件3 判定：BLOCKED（只报告，不实现）

`reduction_subdivFace`（reduction3.hl:720，~50 行陈述/20+ 前提）：
- **J2 门禁**：陈述中 `transform_assumption_v2 L` 为 HOL 注释（:746），
  证明体亦不调 `transform_assumption_v2_lemma`——**不是 TAV2 阻塞**。
- **实际阻塞**（全是缺件）：
  1. `subdivFaceFinal2` def 缺（同上）；
  2. 证明体首步 `MATCH_MP_TAC generateNonfinalPolygon_reduction`
     （reduction3.hl:623）——Lean 树内零命中；
  3. `Reduction1.generatePolygon_criteria`（reduction1.hl:1380）——
     Lean 树内零命中；
  4. 结论 `restricted_hypermaps_are_planegraphs_v4` 仅 Spine 岛
     `TameSpine.restrictedHypermapsArePlaneGraphsV4`（JcajyduShell:95），
     链岛引用需闭包桥（未批）。
- 规模：陈述折算本身约 80-110 行，加 4 缺件远超 150 行门槛。
  按令只报告。

## T7E-6 J3 审计增量表（T7 / T7D / T7E 合并）

| 批次 | 件（HOL 锚） | Lean 件 | 状态 |
|---|---|---|---|
| T7B | `reduction_C` 考古（:2629 及其上游） | — | BLOCKED（J2 传递） |
| T7C | `final_list_pairs` :2571 / `final_list_pairs_core` :2593 | `finalListPairs` / `finalListPairsCore` | ✅ 02f1bd7e |
| T7D | `good_faces_makeFaceFinal` :2428；前置 :2381/:2387/:2409/:2414；`faces_at_v2_uniq` red2:1611；`vs_nonnil` :2449 | `goodFacesMakeFaceFinal` + `facesAtMakeFaceFinal` / `facesAtV2MakeFaceFinal` / `facesAtMapFinal` / `facesAtV2MapFinal` + `facesAtV2Uniq` + `vsNonnil`（条件槽） | ✅ e3ce8ca0 |
| T7E | `b_nfgtrans_induction` :5295 | `bNfgtransInduction` | ✅ 本批（patch_t7e.diff） |
| T7E | `subdivFace0_alt2_finals` :456 / `subdivFaceFinal2_finals` :488 | — | BLOCKED（见 T7E-4） |
| T7E | `reduction_subdivFace` :720 | — | BLOCKED（见 T7E-5） |

**T7 段收口状态**：reduction_C 的非 J2 支撑全清（T7C+T7D）；
b_nfgtrans 族全清（T11/T12C/T13/T5B/T5C/T5D + 本批）；
T7 段只剩 J2 板 + 件2/件3 两处缺件阻塞。

## T7E-7 J3 剩余总表（更新）

**A. J2 板（TAV2 耦合，等 j2w2 `transform_assumption_v2_lemma`）**

| 件 | HOL 锚 | 缺口 |
|---|---|---|
| `reduction_C` 本体 | reduction3.hl:2629 | TAV2（证明体） |
| `reduction_B` / `reduction_A` 本体 | reduction3.hl 上游 | TAV2（传递） |
| `Kbwpbhq.final_list_transform_count` | KBWPBHQ.hl:352 | **陈述即吃 TAV2** |
| `marked_list_mark_rtrans` | reduction3.hl:2611 | 证明吃 TAV2 |
| `main_induction`（reduction_D 本体） | reduction3.hl:5390 | 需 reduction_A/B/C；b_nfgtrans 族已齐（本批补 `induction`） |

**B. 非 J2 小件（J3 侧仅余 3 处，全部有硬缺件）**

| 件 | 状态 | 缺件 |
|---|---|---|
| `subdivFace0_alt2_finals` :456 | 可攻（未授权） | 需私有弱形 `splitFace_finals`（filter-replace，~30 行）；其余支撑齐 |
| `subdivFaceFinal2_finals` :488 | BLOCKED | `subdivFaceFinal2` def 缺（新 DEF-FIX 章程）；`mem_faces_makeFaceFinal` 同形件缺 |
| `reduction_subdivFace` :720 | BLOCKED（只报告） | `generateNonfinalPolygon_reduction` :623、`generatePolygon_criteria` red1:1380、`subdivFaceFinal2` def、Spine 结论桥 |
| （`reduction_subdivFace2` :1379） | 未普查 | 不在本批范围 |

## T7E-8 复跑

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm7E.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm7E.lean
# 期望：1 条 #print axioms = [propext, Classical.choice, Quot.sound]，RC=0
```

patch：`patch_t7e.diff`（仅新增 `Reduction3Thm7E.lean`，189 行）。
oleans：`build/Kepler/Text/Reduction3Thm7E.olean`。

---

# T7F 续（DEF-FIX `subdivFaceFinal2` + `subdiv_face0_alt2_finals` / `subdiv_faceFinal2_finals`）

## T7F-0 结论

- 三件落成（章程 `docs/def-fix-charters/subdivface-final2-defs/CHARTER.md`）：
  1. `subdivFaceFinal2`（tame_defs2.hl:397-400）+ `subdivFaceFinal2Nil`（rfl）：
     追加于既有 `lean/Kepler/Text/Reduction3DefsSubdivAlt.lean`（96 行）；
  2. `subdivFace0Alt2Finals`（reduction3.hl:456）；
  3. `subdivFaceFinal2Finals`（:488，消费 1+2）。
- 新文件 `lean/Kepler/Text/Reduction3Thm7F.lean`（164 行 ≤450）。
- 岛编译 RC=0（两文件各一次）；`#print axioms`：defs 侧
  `subdivFaceFinal2Nil` = `[propext]`；定理侧三件均
  `[propext, Classical.choice, Quot.sound]`。零 sorryAx。
- 两个 patch：`patch_t7f_defs.diff`（改既有文件，追加块）与 `patch_t7f.diff`
  （新文件）。两者 @30aa6ea2 `git apply --check` PASS。
- T7E-4 的"件2 BLOCKED"解除（缺 def 已按章程补齐）；T7E-7 表 B 只剩
  `reduction_subdivFace`（只报不入）+ `reduction_subdivFace2`（未普查）。

## T7F-1 件表

| Lean 名 | 文件:行 | HOL 锚 | axioms（实测） |
|---|---|---|---|
| `subdivFaceFinal2` | `Reduction3DefsSubdivAlt.lean:81` | tame_defs2.hl:397-400 | （def） |
| `subdivFaceFinal2Nil` | `…:86` | 定义即引理 | `[propext]` |
| `splitFaceFinals` | `Reduction3Thm7F.lean:85` | reduction1.hl:2588（弱形） | `[propext, Classical.choice, Quot.sound]` |
| `subdivFace0Alt2Finals` | `…:114` | reduction3.hl:456 | `[propext, Classical.choice, Quot.sound]` |
| `subdivFaceFinal2Finals` | `…:138` | reduction3.hl:488 | `[propext, Classical.choice, Quot.sound]` |

日志：`logs/compile_t7f_defs.log` / `logs/compile_t7f.log`。

## T7F-2 章程符合性

- def 与章程 §1 逐字：`let p := subdivFace0Alt2 g f g.countVertices uvns;`
  `makeFaceFinal p.1 p.2`，返回 `Graph`，同 `Kepler.Text.Reduction3` 命名空间。
- 附带 nil 方程（章程 §3 允许）：`subdivFaceFinal2 g f [] = makeFaceFinal f g`（rfl）。
- 零既有陈述改动（defs 文件只追加 + 头注 2 行 + open 加 `makeFaceFinal`
  + 末尾多一条探针）。
- 不 import Assembly 伞 / TameSpine。

## T7F-3 DIFFERS（折算；语义逐字）

| HOL | 本批 | 说明 |
|---|---|---|
| `finals` | `Kepler.Graphs.finals` | `g.faces.filter Face.final`，定义级同。 |
| `MEM f (faces g)` / `~SND f` | `f ∈ g.faces` / `f.final = false` | 逐字。 |
| `SND (subdivFace0_alt2 …)` | `(subdivFace0Alt2 …).2` | `Face × Graph`。 |
| `set_of_list (finals …) SUBSET set_of_list (finals g) UNION {setFinal …}` | 点态 `∀ x, x ∈ finals … → x ∈ finals g ∨ x = setFinal …` | `set_of_list l = {x | x ∈ l}` 展开，逐字等价；树内 `setOfList` 仅在无关 PackingAuto2，不引。 |
| `subdiv_faceFinal2` | 章程新 def `subdivFaceFinal2` | `makeFaceFinal` 复合。 |
| `Reduction1.splitFace_finals`（弱形） | 公开件 `splitFaceFinals` | 树内无弱形，同证重落（见 T7F-4）。 |

## T7F-4 路线

- `splitFaceFinals`（弱形）：树内无 HOL :2588 的弱形（前提仅 `~SND f`）；
  现有 `splitFace_incr_faces` 要 `pre_splitFace`（强得多）、
  `set_finals_splitFace` 是成员 iff。同证重落：私件
  `t7f_filterReplaceSingleton`（InvariantsC 私件同证）+ `filter_append`
  + 两新面 `final = false`（rfl）。
- 件2 归纳同 HOL：cons 步拆 `splitFace`；`.2.1` 由 `t7f_splitFaceAddF21`
  （`MEM_splitFace2` 同证重落）入 faces，`.2.1.final = false`（rfl）续归纳；
  旧面 finals 由弱形桥接。
- 件3：`subdivFaceFinal2` 展开 → `replace5` 拆
  `replace p.1 [setFinal p.1] p.2.faces`；非 `setFinal` 支回到 `p.2`，
  经件2 回 `g`。

## T7F-5 机械雷区（新，重要）

1. **`lake env lean` 会覆盖预置 `LEAN_PATH`**：要 import 本车道 /tmp 新 olean
   时，必须 `LEAN_PATH="/tmp/j3-t6d/build:$(lake env printenv LEAN_PATH)"`
   + **裸 `lean`**。实测 `lake env printenv LEAN_PATH` 丢弃前置项，`lake env lean`
   会解析回 workspace 旧 olean（报 `subdivFaceFinal2 unknown`）。
2. `replace3` 参数序：`(hf' : f' ∈ ls) (hf : f ∈ fs) : f ∈ replace f' fs ls`；
   本件调用 `replace3 hf List.mem_cons_self`（先"在 faces"，后单点）。
3. `Nat × Nat × Nat` 右结合：`obtain ⟨u, v, n'⟩ := uvn` 可用；四元模式
   elaboration 失败。
4. `autoImplicit false` 下私有泛型件必须显式 `{α : Type}`。

## T7F-6 J3 剩余总表（T7F 后）

**A. J2 板（不变）**：`reduction_A`/`reduction_B`/`reduction_C` 本体、
`final_list_transform_count`（KBWPBHQ.hl:352）、`marked_list_mark_rtrans`
（reduction3.hl:2611）、`main_induction`（:5390；b_nfgtrans 族已齐）。

**B. 非 J2 小件**：

| 件 | 状态 |
|---|---|
| `subdiv_face0_alt2_finals` :456 | ✅ 本批 `subdivFace0Alt2Finals` |
| `subdiv_faceFinal2_finals` :488 | ✅ 本批 `subdivFaceFinal2Finals` |
| `reduction_subdivFace` :720 | BLOCKED（只报不入；缺 `generateNonfinalPolygon_reduction` :623 / `generatePolygon_criteria` red1:1380 / `subdivFaceFinal2` 已补但缺前两件 + Spine 结论桥；**J2 非阻塞**） |
| `reduction_subdivFace2` :1379 | 未普查（不在本批范围） |

## T7F-7 复跑

```sh
REPO=~/repos/kepler-conjecture-lean4
cd "$REPO/lean"
LP="$(lake env printenv LEAN_PATH)"
nice -n 19 lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3DefsSubdivAlt.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3DefsSubdivAlt.lean
LEAN_PATH="/tmp/j3-t6d/build:$LP" nice -n 19 lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/Reduction3Thm7F.olean \
  /tmp/j3-t6d/Kepler/Text/Reduction3Thm7F.lean
# 期望：defs 三条探针（两旧 + 一新）=[propext]；
#       定理三条均 =[propext, Classical.choice, Quot.sound]；RC=0
```

patch：`patch_t7f_defs.diff`（追加 `subdivFaceFinal2`/nil，96 行）+ 
`patch_t7f.diff`（新文件，164 行）。
oleans：`build/Kepler/Text/Reduction3DefsSubdivAlt.olean` / `Reduction3Thm7F.olean`。

---

# T7G 续（J3 剩余非 J2 尾巴普查 + 选批判词）

## T7G-0 结论

- `reduction_subdivFace2`（:1379）判 **J2 阻塞 + 缺上游**（非"可攻"）。
- 我 DELIVERY 的 J3 剩余清单（T7F-6 表 B）逐条复核：两件 finals 已被
  T7F 吃掉；`reduction_subdivFace` 维持只报；`reduction_subdivFace2`
  本次定级为阻塞 ⇒ **该清单非 J2 尾巴清零**。
- 追加声明级全扫（148 个 HOL `let`，见 T7G-4）：剩余 15 个真缺口全部
  落在「J2 / 缺定义层 / 缺上游链侧件」三格里，**没有一件在树内依赖齐备**。
  唯一依赖基本齐备的非 J2 本体是 `splitFace_props`（:3339，113 HOL 行、
  ~20 前提/~20 结论），但它是 T9C 止损件（T9C 只落支撑层，§28 留了续写
  计划），按 AGENTS §7 本批**止损不硬做**。
- 本批**无 patch**（无合格可攻件）；给出 T7G-3 的续批建议与解锁链。

## T7G-1 `reduction_subdivFace2`（reduction3.hl:1379）普查

| 项 | 实况 |
|---|---|
| 陈述 | 22 前件（good_list…i = sizel (find_face L x)）+ 结论 `restricted_hypermaps_are_planegraphs_v4`；陈述区 34 行 |
| HOL 证体 | 20 行（`MATCH_MP_TAC reduction_subdivFace` + 4 个支撑事实填充） |
| **类判定** | **J2 阻塞 + 缺上游**（非可攻） |
| 依赖 1 | `reduction_subdivFace`（:720）—— **本树零命中**，且其自身缺 `generateNonfinalPolygon_reduction`(:623)/`generatePolygon_criteria`(reduction1.hl:1380) |
| 依赖 2 | `dest_triple_full_all_filter`（:1322）—— **本树零命中**；陈述 TAV2 行虽注释，证体首用 `mem_core_triple_minimalFace`（:1268，**证明首行 TAV2** ⇒ J2 传递） |
| 依赖 3 | `sizel_3_concl`（:846）→ ✅ `t10b_sizel_3_concl`（Thm10B:210） |
| 依赖 4 | `hd_vs_some_v`（:998）→ ✅ `hdVsSomeV`（T4TheoryB:250） |
| 依赖 5 | `last_vs_some_prev`（:1067）→ ✅ `lastVsSomePrev`（T4TheoryB:289） |
| 估行（若解锁） | ~90–110（陈述折算 ~60 + 证明 ~30–50） |
| 结论 | **不实现**；等 `reduction_subdivFace` 上游面与 J2 松动 |

## T7G-2 J3 剩余清单复核（对当前 HEAD 9857faa6 实测）

**A. 我 DELIVERY 旧清单（T7F-6 表 B）**

| 件 | HOL 锚 | 状态 | 估行 | J2? |
|---|---|---|---|---|
| `subdiv_face0_alt2_finals` | :456 | ✅ T7F（9e54540f） | — | 否 |
| `subdiv_faceFinal2_finals` | :488 | ✅ T7F（9e54540f） | — | 否 |
| `reduction_subdivFace` | :720 | BLOCKED（维持只报；缺 :623/red1:1380/Spine 结论桥） | >150 | 否（缺上游） |
| `reduction_subdivFace2` | :1379 | BLOCKED（见 T7G-1） | ~90–110 | 是（经 :1322→:1268） |

**B. 声明级全扫新增缺口（37 个"无同名声明"经别名消歧后的真缺口）**

| 件 | HOL 锚 | 状态 | 估行 | J2? | 缺口 |
|---|---|---|---|---|---|
| `r_trans_eq_assumption_lemma` | :173 | 缺定义层 | ~10 | 否 | def `r_trans_eq_assumption` 零命中 |
| `core_split_normal_list_assumption_lemma` | :183 | 缺定义层 | ~10 | 否 | def `core_split_normal_list_assumption` 零命中（仅函数 `coreSplitNormalList` 在） |
| `generatePolygon_explicit_reduction` | :388 | J2 | — | 是（:424 TAV2） | TAV2 |
| `ntrans_final_list1` | :566 | 缺上游 | ~60–80 | 否 | Aq9 `fst/snd_not_eq_rtrans_split`、`r_not_eq_split_norm_v0`、Aq8 `fst_mem_rtran1` 全零命中 |
| `ntrans_final_list` | :592 | J2 | — | 是（:613 TAV2） | TAV2 |
| `generateNonfinalPolygon_reduction` | :623 | J2 | — | 是（3 处） | TAV2 |
| `mem_core_triple_minimalFace` | :1268 | J2 | — | 是（证明首行） | TAV2 |
| `dest_triple_full_all_filter` | :1322 | J2 传递 | — | 是（经 :1268） | :1268 |
| `marked_list_mark_rtrans` | :2611 | J2 | — | 是 | TAV2 |
| `lnrx_induction` | :2706 | J2 | — | 是（2 处） | TAV2 |
| `splitFace_props` | :3339 | 可攻（T9C 止损件） | 250–400 | 否 | 依赖基本齐（见 T7G-3） |
| `all_uniq_faceListAt` | :3452 | 缺上游 | ~80–120 | 否 | 需 `splitFace_props`（:3339） |
| `split_normal_list_split_face` | :3690 | 缺定义层+上游 | ~80–100 | 否 | `core_split_normal_list_assumption` def 零命中；`split_normal_list_split_list` 零命中 |
| `good_faces_transform_lemma` | :3730 | J2 | — | 是（2 处） | TAV2 |
| `index_rtrans` | :3941 | 缺上游 | ~60–80 | 否 | 链侧 `ntrans1`、`AQ7`（`x ∈ rtrans … 1`）零命中 |
| `AQIUNPP` | :4047 | J2 | — | 是 | 证体 `transform_assumption_v2_lemma` |
| `core_rtrans` | :4058 | 缺上游 | ~80–110 | 否 | 经 `index_rtrans`；另 `mem_faces_fgraph`/`index_uniq` 需私落 |
| `fgraph_quotient_list_transform` | :4105 | 缺定义层+上游 | ~100–130 | 否 | `fgraph_quotient_list_transform_lemma` 零命中；两 assumption def 零命中 |
| `nfgtrans_suc` | :4735 | J2+缺上游 | — | 是（经 `AQIUNPP`） | `AQIUNPP`(:4047) J2；`Kbwpbhq.transform_count_not` 零命中（T12 头注已记） |
| `nfgtrans_mem` | :4771 | J2 传递 | — | 是 | 经 `nfgtrans_suc` |
| `nfgtrans_fst` | :4814 | 缺定义层 | — | 否（直接） | 两 assumption def 零命中 + Kbwpbhq + Reduction2 支 |
| `reduction_A` | :2278 | 缺上游 | ~120–160 | 否（直接） | 证体走 `reduction_subdivFace2`（阻塞） |
| `reduction_B` | :2478 | J2 | — | 是（2 处） | TAV2 |
| `reduction_C` | :2629 | J2 | — | 是 | TAV2 |
| `reduction_D` | :4578 | 缺上游+J2 | — | 经 reduction_C | reduction_C 零命中；`b_nfgtrans`(非0) 零命中 |
| `reduction_E` | :4682 | 缺上游 | — | 经 reduction_D | reduction_D |
| `reduction_F` | :5636 | J2 传递 | — | 是 | reduction_E + main_induction |
| `main_induction` | :5390 | J2 传递 | — | 是 | reduction_A/B/C/D |

（别名消歧：`nseq0/nseq_suc`→`nseqZero/nseqSucc`、
`assumption_set3_assumption_setK10`→`assumptionSet3_of_assumptionSetK10`、
`AQIUNPP3`/`prebatch0`→`prebatchZero`、`nfgtrans0`→`nfgtrans'Zero`、
`size_core_triple`→`coreTripleV4_length`、`all_uniq_faceListAt_lemma`→
`t8b_all_uniq_faceListAt_lemma` 均已在树。）

## T7G-3 选批判词（本批止损，无 patch）

按「≤450 行 / 无 J2 依赖 / 依赖齐备 / 不自造定义层」四门筛选后，
T7G-2 表里**没有一件全过**：

1. `splitFace_props`（:3339）是唯一"依赖基本齐备 + 非 J2"的本体：
   支撑已落 `t9b_mem_flatten_facelistat`(:3323)、`t9c_splitFace_{fst,snd}_vertices`/
   `t9c_splitFace_faces`/`t9c_splitFace_faceListAt_length`、
   `betwnDisjoint`(Reduction4)、`betwnMem`(TameList3)、`notBetwn1/2`。
   但 ~20 前提/~20 结论、HOL 113 行（其中 `~(f1=f2)` 的 `news≠[]` 支
   要走 `rcons_butlast`/`MEM_LAST` 的 rev/undup 缠绕），Lean 估 250–400 行；
   T9C 已在该件止损并留下 §28 续写计划 ⇒ **本批按 §7 不再硬做**，
   建议作为下一专批（优先续写 T9C §28，可拆 §A 前 12 合取 / §B 后 8 合取）。
2. `index_rtrans`+`core_rtrans` 解锁链（非 J2，估 240–330）：
   需先私落链侧 `ntrans1`（~20 行，照 Spine 版）与 `AQ7`
   `x ∈ rtrans L N r x 1`（HOL AQ7 证体 ~100 行，吃
   `PPLHULJ_v0`/`mem_ztrans_rtrans_v0`/`ytrans_mem_rtrans_v0`/
   `betwn_cases`/`indexf_betwn_eq` 等；链侧仅 `ytransMemRtrans` 已落）⇒
   单 AQ7 就接近一整个专批，且 `core_rtrans` 还要 `mem_faces_fgraph`/
   `index_uniq` 私落。建议作为「rtrans 解锁专批」单独立项。
3. 其余全部 J2/缺定义层，按令不硬做。

**下单建议优先级**：(i) `splitFace_props`（T9C 续写，依赖最齐）；
(ii) `rtrans 解锁专批`（先 AQ7/ntrans1，再 index_rtrans/core_rtrans）；
(iii) 等 J2 `transform_assumption_v2_lemma` 落库后整块清 reduction_A/B/C/D/E/F
+ main_induction + 两 assumption def 件。

## T7G-4 机器证据

- 普查脚本：`reference/.../reduction3.hl` 的 148 个 `let … prove_by_refinement`
  逐名对 `lean/Kepler/**` 声明行匹配（含 `tNN_`/`tNNx_` 前缀与别名），
  剩余无声明 37 个；经别名消歧后真缺口如上表。
- `reduction_subdivFace2` 依赖 grep：`reduction_subdivFace`/`dest_triple_full_all_filter`
  /`generateNonfinalPolygon_reduction`/`generatePolygon_criteria` 零命中；
  `t10b_sizel_3_concl`（Thm10B:210）/`hdVsSomeV`（T4TheoryB:250）/
  `lastVsSomePrev`（T4TheoryB:289）在树。
- T9C 支撑 6 件在树（Thm9C:39–71 + Thm9B:41）。

## T7G-5 复跑

本批无代码交付（无 patch、无新 olean）；上表所有 `#check`/grep 结论可
用 `grep -rn "<camel>" lean/Kepler` 复现。

---

# T7H 续（前缀感知复核 + J3 终版收盘表；无 Lean、无 patch）

## T7H-0 结论与勘误

**ERRATA（撤回 T7G-2B 两行）**：
- `splitFace_props`(:3339) **已落**：`t9c2_splitFace_props`
  （`Reduction3Thm9C2.lean:95`，commit e01d6da9）。
- `all_uniq_faceListAt`(:3452) **已落**：`t9c2_all_uniq_faceListAt`
  （`Reduction3Thm9C2.lean:301`）。
- T7G 扫描缺陷：① 驼峰化用 `str.capitalize()`（内部大写被压平，如
  `subdivFace0→Subdivface0`）；② 未识别前缀族改名（`t9c2_`/`t9b_`/`t8b_`/
  `t9d_`/`t10b_`/`t12b_`/`t12c_` …）。本批改为「snake/驼峰后缀 + 全前缀族 +
  改名别名表」，并对 112 条公开件逐条 `#check`。T7G-2B 的「27 项」作废，
  终版剩余 = **29 项**。

**终版四类收盘（active 143）**：

| 类 | 数 | 口径 / #check 出处 |
|---|---|---|
| 已落 | **114** | 112 公开件（`logs/ProbeT7H_pos.lean`，114 条 #check，RC=0）＋ 2 私有内联件（声明行） |
| J2 阻塞 | **11** | 自身**非注释**引用 `transform_assumption_v2(_lemma)`（T7H-3 表 A） |
| 缺上游 | **18** | 自身不引用 TAV2、缺树内零命中上游件（T7H-3 表 B） |
| 缺定义层 | **0** | `rRtransEq`/`coreSplitNormalList` 两 def 已在库（`#check` 通过） |
| **可攻** | **0** | 无依赖齐备、可单件开工者 |

合计：114 + 11 + 18 + 0 = **143**。
反向证据：`logs/ProbeT7H_neg.lean`（29 剩余件 + 5 上游件 + 链侧 ntrans1/AQ7
共 36 条 #check）→ `logs/probe_t7h_neg.log`，36 条全部 `Unknown identifier`。

**分类口径（含编排者更正）**：
- 「J2 阻塞」= 该 HOL 件陈述或证体非注释引用 TAV2；
- 「缺上游」= 自身不引用 TAV2，但缺树内零命中的上游件（上游件 J2 状态在
  表 B 备注列注明）；
- 「缺定义层」= 缺定义层镜像（本版 **0**）；
- 「可攻」= 依赖齐备、可立即单件开工（本版 **0**）。
- 按令：`r_trans_eq_assumption_lemma`/`core_split_normal_list_assumption_lemma`
  由「缺定义层」改归「缺上游」。其真缺口 = `More_lemma1.r_rtrans_eq_thm`
  （more_lemma1.hl:1170，span 358，证体 :1202 吃 TAV2）与
  `More_lemma1.core_split_normal_list`（more_lemma1.hl:2028，span 1063，
  TAV2 4 处）；树内点形 def `Reduction5Base.rRtransEq:249` /
  `coreSplitNormalList:235` **已在库**（`#check` 通过），不是缺定义层。
  （备注：两上游大件均吃 TAV2，实质亦受 J2 牵制。）

## T7H-1 前置复核方法与 #check 证据

- 匹配规则：HOL snake 名 → {原名, 驼峰名} × {无前缀, `t9c2_`/`t9c_`/`t9b_`/
  `t9d_`/`t9d2_`/`t9_`/`t8b_`/`t8_`/`t7d_`/`t7e_`/`t7f_`/`t7c_`/`t5b_`/`t5c_`/
  `t5d_`/`t10b_`/`t11_`/`t12_`/`t12b_`/`t12c_`/`t13_`/`t13b_`/`t6b_`/`t6d_`/
  `t6d2_`/`t10_`/`t4_`/`t4b_` …}，再叠改名别名表（nseq0→nseqZero、
  nseq_suc→nseqSucc、prebatch0→prebatchZero、size_core_triple→coreTripleV4_length、
  all_uniq_faceListAt_lemma→t8b_…、assumption_set3_…→assumptionSet3_of_…、
  nfgtrans0→nfgtrans'Zero、PAIR_EQ3→pairEq3、b_nfgtrans0→bNfgtrans0Zero）。
- 正向：`logs/ProbeT7H_pos.lean` 114 条 `#check` → `logs/probe_t7h_pos.log`，
  **RC=0，114 条签名全出**（覆盖 t9c2_/t9b_/t9d_/t9d2_/t8b_/t8_/t9_/t10b_/
  t12_/t12b_/t12c_/t13_ 全部前缀族 + T7D/T7E/T7F 公开件）。
- 反向：`logs/ProbeT7H_neg.lean` 36 条 `#check` → RC=1、
  **36 条 `Unknown identifier`**（29 剩余件 + rRtransEqThm/coreSplitNormalListThm/
  splitNormalListSplitList/fgraphQuotientListTransformLemma/transformCountNot
  + 链侧 ntrans1/AQ7）。
- 两个假匹配已剔除：`nfgtrans_suc`→`t12c_b_nfgtrans_suc`（这是 b 版，不同件）、
  `main_induction`→`p9_main_induction`（LocalAuto9 私有件，无关）。
- 私有件 2 条（不能跨模块 `#check`，以声明行为出处）：
  `uniq_replace_map` → `t7d_uniqReplaceMap`（Reduction3Thm7D:101 private）、
  `mem_replace` → `t8b_not_mem_replace`（Reduction3Thm8B:54 private）。
- 运行注：工作区 `.lake/build` 缺 `Reduction3Thm7F/9D/9D2` 三 olean；
  探针用覆盖 farm `/tmp/j3-t6d/farm2`（workspace Kepler 全量符号链接 + 三件
  补丁 olean：Thm7F 取本车道，9D/9D2 取 j3-t9c2 车道产物）+ **裸 `lean`**。

## T7H-2 终版收盘表（HOL 声明数）

| 口径 | 数 | 说明 |
|---|---|---|
| HOL 原始 `let … prove_by_refinement` | 148 | T7G 基线（含注释） |
| 其中 HOL 注释掉（不计入） | 5 | `size_replacefacesAt`:2802、`fgtrans0`:4170、`fgtrans1`:4179、`fgtrans_transform_count`:4210、`fgtrans_add`:4230 |
| **active HOL 声明** | **143** | 收盘基数 |
| 已落 | **114** | 112 公开 #check + 2 私有内联 |
| J2 阻塞 | **11** | 表 A |
| 缺上游 | **18** | 表 B |
| 缺定义层 | **0** | 两 assumption def 已有 |
| **可攻** | **0** | 无依赖齐备单件 |
| 合计 | **143** | 114+11+18+0 |

## T7H-3 剩余 29 项明细

**表 A · J2 阻塞（11 项；HOL 行 = 非注释 TAV2 引用行）**

| 件 | HOL 锚 | TAV2 行 |
|---|---|---|
| `AQ6_INDUCT` | :265 | :272 |
| `generatePolygon_explicit_reduction` | :388 | :424 |
| `ntrans_final_list` | :592 | :613 |
| `generateNonfinalPolygon_reduction` | :623 | :703/:706/:716 |
| `mem_core_triple_minimalFace` | :1268 | :1289/:1290 |
| `reduction_B` | :2478 | :2524/:2525 |
| `marked_list_mark_rtrans` | :2611 | :2619 |
| `reduction_C` | :2629 | :2682 |
| `lnrx_induction` | :2706 | :2725/:2726 |
| `good_faces_transform_lemma` | :3730 | :3764/:3765 |
| `AQIUNPP` | :4047 | :4054 |

（对照：`transform_count_add`:515 与 `transform_count_non0`:796 也引用 TAV2，
但已用条件槽落库，计入「已落」。）

**表 B · 缺上游（18 项；上游件名 → 出处，全部 #check 反向确认零命中）**

| 件 | HOL 锚 | 上游缺口 | 备注 |
|---|---|---|---|
| `r_trans_eq_assumption_lemma` | :173 | `More_lemma1.r_rtrans_eq_thm`（more_lemma1.hl:1170，span 358） | 上游证体吃 TAV2（:1202）；点形 def 已在 |
| `core_split_normal_list_assumption_lemma` | :183 | `More_lemma1.core_split_normal_list`（more_lemma1.hl:2028，span 1063） | 上游 TAV2 4 处；点形 def 已在 |
| `ntrans_final_list1` | :566 | Aq9 `fst/snd_not_eq_rtrans_split`(:1153/:1207)、`r_not_eq_split_norm_v0`(:279)、Aq8 `fst_mem_rtran1`(:1357) | 均非 J2 |
| `reduction_subdivFace` | :720 | `generateNonfinalPolygon_reduction`:623（J2）、`generatePolygon_criteria`(red1:1380) | 只报不入（维持） |
| `dest_triple_full_all_filter` | :1322 | `mem_core_triple_minimalFace`:1268（J2） | |
| `reduction_subdivFace2` | :1379 | `reduction_subdivFace`:720、上件 :1322 | 传递 J2 |
| `reduction_A` | :2278 | `reduction_subdivFace2`:1379 | 传递 J2 |
| `split_normal_list_split_face` | :3690 | `split_normal_list_split_list`(reduction2.hl:1003，span 6) | 小上游，可捆绑批 |
| `index_rtrans` | :3941 | 链侧 `ntrans1`（仅 Spine 版 JcajyduRed2Trans:194）、`AQ7`（仅 aq7Concl 定义 JcajyduAqTowerBase:270） | 解锁链候选 |
| `core_rtrans` | :4058 | `index_rtrans`；另 `mem_faces_fgraph`（t9c_mem_fgraph_of_mem_face 已在）/`index_uniq` | 解锁链候选 |
| `fgraph_quotient_list_transform` | :4105 | `fgraph_quotient_list_transform_lemma`(red2:1508，TAV2 2 处) | 传递 J2 |
| `reduction_D` | :4578 | `reduction_C`:2629（J2）、`b_nfgtrans`(非0) | 传递 J2 |
| `reduction_E` | :4682 | `reduction_D`:4578 | 传递 J2 |
| `nfgtrans_suc` | :4735 | `AQIUNPP`:4047（J2）、`Kbwpbhq.transform_count_not`(KBWPBHQ.hl:85) | 传递 J2 |
| `nfgtrans_mem` | :4771 | `nfgtrans_suc`:4735 | 传递 J2 |
| `nfgtrans_fst` | :4814 | 两 assumption 件（上表两行）、Kbwpbhq 件 | 传递 J2 |
| `reduction_F` | :5636 | `reduction_E`:4682 + `main_induction`:5390 | 传递 J2 |
| `main_induction` | :5390 | `reduction_A/B/C/D` | 传递 J2 |

## T7H-4 归零凭证（路线图 §0.2 步 1 ②）

- 「J3 审计表『可攻 35』」在本表口径下的可攻余量 = **0**。
- 143 个 active HOL 声明全部落账：114 已落 / 11 J2 / 18 缺上游 / 0 缺定义层。
- 数字出处：已落 114 ← `logs/probe_t7h_pos.log`（RC=0，114 #check）；
  29 剩余件 + 5 上游件 ← `logs/probe_t7h_neg.log`（36 Unknown identifier）；
  J2 11 ← T7H-3 表 A 行号（HOL 注释剥离后扫描）；缺定义层 0 ← pos log 中
  `rRtransEq`/`coreSplitNormalList` 两条 #check 通过。

---

# TAV2-W0 续（链↔Spine 接口层；patch_tav2w0.diff）

## W0-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/ChainTav2Interface.lean`，**306 行**，
  岛编译 **RC=0**；11 条 `#print axioms` 全 ⊆ 标准三（`replaceEqReplaceSpine`
  零公理；`splitNormalListEq` = `[propext, Quot.sound]`；其余标准三），零 sorryAx。
- **未新增链侧 `transformAssumptionV2` def**：Spine 双件
  （`transformAssumptionSpine` + `transformAssumptionOfAq`）+ 本文件桥即可复用；
  若 J2 下游确需 def 形态，再报 DEF-FIX 章程。
- patch `patch_tav2w0.diff` @789e0f27 `git apply --check` PASS；主仓 tracked 零改动。

## W0-1 件表（11 公开 + 2 私有）

| Lean 名 | 位置 | 内容 | axioms（实测） |
|---|---|---|---|
| `replaceEqReplaceSpine` | :70 | `replace`(BEq) = `replaceSpine`(DecidableEq) | 无公理 |
| `splitNormalListEq` | :84 | 链 `splitNormalList` = Spine 版（sz 谓词桥） | `[propext, Quot.sound]` |
| `minNumEqMinNumSpine` | :117 | 非空集上 `minNum`(epsilon)=`minNumSpine`(sInf) | 标准三 |
| `lmEqLMSpineOfNonempty` | :144 | 非空集上 `lm = lMSpine` | 标准三 |
| `sListEqOfLm` | :151 | `lm=lMSpine ⇒ sList = sListSpine` | 标准三 |
| `lyEqLYSpineOfMarked` | :168 | marked 态 `ly = lYSpine`（hypY 双侧） | 标准三 |
| `lzEqLZSpineOfMarked` | :181 | marked 态 `lz = lZSpine`（hypZ 双侧） | 标准三 |
| `transformListOneEq` | :194 | marked 非终态 `transformList = transformListSpine` | 标准三 |
| `ntransOneEq` | :213 | marked 态 `ntrans …1 = ntransSpine …1` | 标准三 |
| `rtransOneEq` | :226 | marked 态 `rtrans …1 = rtransSpine …1` | 标准三 |
| `transformAssumptionOfAqChain` | :242 | **13 槽 ⇒ 链 markedList 在 (ntrans…1,rtrans…1)** | 标准三 |
| 私有 `tav2w0_minNumSpec` / `tav2w0_lmSetNonempty` | :100/:125 | epsilon 最小元规格 / lm 集非空（同证重落） | — |

日志：`logs/compile_tav2w0.log`；探针源：文件尾 11 条。

## W0-2 DIFFERS

| 项 | 折算 |
|---|---|
| `l'm` 族 | 链 `lm`（minNum=epsilon）↔ Spine `lMSpine`（sInf）；只在集非空时相等（空集 junk 不同），全部桥以显式非空为内证 |
| `replace` / `replaceSpine` | BEq vs DecidableEq，LawfulBEq 下逐点相等 |
| `sz` 谓词 | `t == v` ↔ `decide (t = v)`（ℕ 上逐点） |
| `sList` / `sListSpine` | `range' 1 lm` ↔ `range lMSpine`（i+1 指数），`range'_eq_map_range` + `Nat.add_comm` |
| 结论载体 | 链层 `markedList`；Spine 只在证明内部出现 |

## W0-3 路线要点

1. `transformList`/`ntrans`/`rtrans` 只证 **i=1**（TAV2 陈述只吃 1 步；
   aq 槽全部在 i=1 处），避开「中间态 marked 前置」循环。
2. 初始态 `markedList → MarkedListSpineFull` 用
   `ChainBridge.markedList_iff_markedListSpineFull`，其 `hs : sList = sListSpine`
   由 `lm` 非空桥 + `sListEqOfLm` 供给（非空来自 `tav2w0_lmSetNonempty`，
   marked 提供 `x∈r`/`r.Nodup`/`nextEl`）。
3. Spine 装配 `transformAssumptionOfAq` 后，用 `ntransOneEq/rtransOneEq`
   把 Spine 值改写回链值；再按 9 合取重新拼装：前 7 合取走
   `markedListCore_iff_markedListSpine`（无 hs），flag 支走
   `flagList_iff_flagListSpine`（无 hs），sFlag 支在新状态再次用
   `lm` 非空桥 + `sListEqOfLm` 得 `hs'` 后走 `sFlagList_iff_sFlagListSpine`。

## W0-4 J2 下游 11 件 × 槽表（结论：全部需全 13 槽）

口径：`transform_assumption_v2_lemma` 一律以完整 `marked_list` 使用
（HOL 证体无单槽投影；最小化需逐件 replumb，不建议）。

| # | J3 件（HOL 锚） | TAV2 用法（HOL 行） | 需要的 aqNConcl 槽 |
|---|---|---|---|
| 1 | `AQ6_INDUCT` :265 | 对 marked 态反复用 TAV2（:272）产出完整 marked_list | **AQ1–AQ13 全** |
| 2 | `generatePolygon_explicit_reduction` :388 | `REWRITE_TAC[TAV2]` 喂 reduction1（:424） | 全 13 |
| 3 | `ntrans_final_list` :592 | `transform_assumption`+TAV2（:613） | 全 13 |
| 4 | `generateNonfinalPolygon_reduction` :623 | TAV2(:703/:716)+AQ6_INDUCT+ntrans_final_list | 全 13（传递） |
| 5 | `mem_core_triple_minimalFace` :1268 | `TYPIFY transform_assumption_v2`（:1289） | 全 13 |
| 6 | `reduction_B` :2478 | TYPIFY TAV2 喂 reduction_A（:2524） | 全 13 |
| 7 | `marked_list_mark_rtrans` :2611 | 目标即完整 marked_list（:2619） | 全 13 |
| 8 | `reduction_C` :2629 | final_list_transform_count + marked_list_mark_rtrans（:2682） | 全 13 |
| 9 | `lnrx_induction` :2706 | TYPIFY TAV2 产 marked_list（:2725） | 全 13 |
| 10 | `good_faces_transform_lemma` :3730 | TYPIFY TAV2 → marked_list → facesAt_v2_uniq（:3764） | 全 13 |
| 11 | `AQIUNPP` :4047 | AQIUNPP3 + TAV2 产完整 marked_list（:4054） | 全 13 |

补充：J2 本体 reduction_A/B/C/D/E/F、main_induction 及
`r_rtrans_eq_thm`/`core_split_normal_list` 亦按全 13 槽记账；
reduction2 其余 182 个消费者同口径。**结论：可以条件槽形开工，
每件前提 = 本文件 `transformAssumptionOfAqChain` 的 13 个 aq 槽
（或直接以该定理全称陈述为假设）。**

## W0-5 三条信息

1. **AQ12 吃 `TameList16:1109`**：确认；该 sorry 同时是
   `ChainMarkedQ` ③/⑥ 的锁 ⇒ 按「AQ12 + ChainMarkedQ 双解锁」升级优先级。
2. **AQ7 吃 `HQYMRTX1_list` 的树内状态**（#check + #print axioms，`logs/probe_tav2_debt.log`）：
   `Kepler.Text.TameSpine.hqymrtx1List`（TameList17:330）**已在库但携带 sorryAx**：
   `#print axioms hqymrtx1List = [propext, sorryAx, Classical.choice, Quot.sound]`；
   同根 `markedListIsNodeNondegenerate`（TameList16:1095）亦 = `[propext, sorryAx, …]`。
   ⇒ **AQ7 与 AQ12 同一根债（TameList16:1109）**，一并记账。
3. **无循环结论采信**：AQ1–AQ13 对 183 个 TAV2 消费者引用 0 命中；本批
   桥接未引入新循环（链桥只依赖 marked 初始态事实）。

## W0-6 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/ChainTav2Interface.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/ChainTav2Interface.lean
# 期望：RC=0；11 条探针全 ⊆ 标准三
```

patch：`patch_tav2w0.diff`（新文件 306 行）；olean：`build/Kepler/Text/TameSpine/ChainTav2Interface.olean`。

---

# AQ10/AQ11 叶层施工（依赖审计 → 止损，无 Lean、无 patch）

## L10-0 结论

**BLOCKED / 止损**：AQ10、AQ11 的 z 侧债务顾虑已被现有干净替身解除，
但两叶共缺 **19 个 zero-hit 依赖/helper**，且两叶 HOL 总量（含 helper）
483 行（dense MESON），Lean 估 **700–1,200 行 > 450 预算** ⇒ 按止损规则
不写实现，交边界审计与拆分方案。主仓零改动。

## L10-1 #check 实证

- **正向探针** `logs/ProbeLeaf10Pos.lean`（30 条 `#check` + 6 条
  `#print axioms`）→ `logs/probe_aq10_pos.log`：**RC=0、0 error**。
  关键 z 侧干净替身全部标准三（非 sorryAx）：
  - `zMemRtransClean`（JcajyduAqZUnlock:397）= `lZSpine … ∈ r`（mem_ztrans_rtrans 干净替身）
  - `hyneSupply`（:422）= `lYSpine ≠ lZSpine`（z_not_eq_ytrans 干净替身）
  - `pplhuljV0`（JcajyduAqZIndexf:358）/`pplhulj3V0`/`indexfYtransEqLm`/
    `fListPowEqNextElPow`/`fListPowYtransNotMem`/`indexfYtransSucLp`
  - `qrdyxyjList`（TameList18:228）、`memYtransListOfDarts`/`ytransMemRtrans`（TowerBase）
  - 均 `#print axioms = [propext, Classical.choice, Quot.sound]`。
- **反向探针** `logs/ProbeLeaf10Neg.lean`（19 条）→ `logs/probe_aq10_neg.log`：
  **19/19 Unknown identifier**：`aq1`、`memZtransRtransV0`、`zNotEqYtransV0`、
  `indexfYLeZInR0`、`fListPowerNextEl`、`nextElBetwnSame`、`betwnEqNil`、
  `eqMemNextElLast`、`elementInNtransSuc`、`fstNListPower`、
  `memFindFaceImpFacesEq`、`listExtPowerInDarts`、`nListExtNList`、
  `pointRemarkMemSplit`、`eListNotMemFinal`、`eListMemFlatten`、
  `findListENotR`、`findListEListConst`、`nextMarkMemRTrans`。

## L10-2 依赖分类（AQ10 + AQ11 合计）

**已落可用（Spine 载体、标准三）**：`zMemRtransClean`、`hyneSupply`、
`pplhuljV0`、`pplhulj3V0`、`qrdyxyjList`、`memYtransListOfDarts`、
`ytransMemRtrans`、`markedListOfDart`（TameSpine）、`memFindList1`、
`findListUniq`、`findFaceDarts_nodup`（TameLp）、`findFaceDarts_eq_of_mem`
（TameLp）、`nextLastBetwn`、`HD_BETWN2`、`indexfAddBetwn/Left/Right`、
`indexfBetwnEq`、`indexfLtSizel`、`indexfPrev`、`betwnCases`、
`nextElCat1/2/CatLast1`、`uniqBetwn`、`uniqAppendBetwn`、`memImpNotNil`、
`dart_in_face`、`nList`、`uniqSublistUnique`、`memHypermapOfListNode`、
`memFListPower`、`nextElPrevElUniq`。
（Seq/Seq2 族 = List 层可译，非缺口：`Seq.cat_uniq`↦`List.Nodup.append`、
`Seq.flatten_cat`↦`List.flatten_append`、`Seq2.APPEND_cat`↦`List.append_assoc` 等。）

**zero-hit（必须补，否则 AQ10/AQ11 无法开工）**：
| 缺口 | 归属 | 说明 |
|---|---|---|
| `point_remark_mem_split`（AQ10.hl:39-95，57 行） | AQ10 helper | 叶自带，未落 |
| `Aq7.indexf_y_le_z_in_r_0` | AQ10 主证 | indexf 序关系 |
| `Pwssrat.f_list_power_next_el`（≈ `memFListPower` 形） | AQ10 主证 | 幂保成员引擎 |
| `Ncvibwu.next_el_betwn_same` | AQ10 主证 | 同弧 next_el |
| `Aq4.betwn_eq_nil` | AQ10 主证 | betwn 空判 |
| `Aq4.EQ_MEM_NEXT_EL_LAST` | AQ10 主证 | 末元 next_el |
| `List_hypermap.mem_find_face_imp_faces_eq`（≈ `findFaceDarts_eq_of_mem` 反向） | AQ10 主证 | 面等式 |
| `Aq1.AQ1`（叶） | AQ11 helper 链 | AQ1 叶未证（已知 2/13） |
| `Aq1.next_mark_mem_r_trans_v0` | AQ11 helper | 未落（NCVIBWU 同形件在 HOL） |
| `Aq9.element_in_ntrans_suc` | AQ11 helper | 未落 |
| `e_list_not_mem_final`（AQ11.hl:39-115，77 行） | AQ11 helper | 叶自带 |
| `e_list_mem_flatten`（:116-188，73 行） | AQ11 helper | 叶自带 |
| `find_list_e_not_r`（:189-206，18 行） | AQ11 helper | 叶自带 |
| `find_list_e_list_const`（:207-228，22 行） | AQ11 helper | 叶自带 |
| `Lebhirj.FST_N_LIST_POWER` | AQ11 helper | 幂保 FST |
| `List_hypermap.list_ext_power_in_darts` | AQ11 helper | 幂留 dart 集 |
| `Tame_list.n_list_ext_n_list` | AQ11 helper | n_list 幂轨道 |
| `List_hypermap.mem_find_list`（命中半向） | AQ11 helper | TameList9 记档有合并载体件，需按名核对 |
| `List_hypermap.darts_of_list` | AQ11 helper | 定义级（`listOfDarts`） |

## L10-3 规模校核（对编排者 483 行口径的勘误）

- AQ10.hl 总 206 行 = helper `point_remark_mem_split`（39-95，57 行）
  + 主定理（102-206，105 行）⇒ 主证 105，**helper 57 另计**。
- AQ11.hl 总 277 行 = 4 个 helper（39-228，约 190 行）
  + 主定理（229-277，49 行）⇒ 主证 49，**helper 190 另计**。
- 两叶合计 = 483 行（协调口径），但主证仅 154 行、helper 247 行；
  helper 与主证均为 MESON 密排（DICH_TAC 位序、~20 个引理/段），
  Lean 折算系数按本战役实测 1.5–2.5 ⇒ **估 700–1,200 行**，超 450 预算。
- 结论：**单批不可行**；建议拆「helper 批 + 主证批」两波。

## L10-4 解锁拆波建议

1. **AQ10-a（helper+gap，估 250–400 行）**：`point_remark_mem_split` +
   `indexfYLeZInR0`（可用 `indexfYtransEqLm`/`fListPowEqNextElPow` 组装）+
   `fListPowerNextEl`（≈`memFListPower` 复用）+
   `nextElBetwnSame`+`betwnEqNil`+`eqMemNextElLast`+`memFindFaceImpFacesEq`。
2. **AQ10-b（主证，估 120–200 行）**：`theorem aq10`。
3. **AQ11-a（前置，估 350–500 行）**：先 AQ1 叶（49 行主证）+
   `Aq1.nextMarkMemRTrans`+`elementInNtransSuc`+`FST_N_LIST_POWER`+
   `listExtPowerInDarts`+`nListExtNList`+`memFindList`；再两个大 helper
   （`e_list_not_mem_final`/`e_list_mem_flatten`，合计 150 HOL 行）。
4. **AQ11-b（主证，估 100–160 行）**：`theorem aq11`。
（每波 ≤450；AQ10-a/AQ11-a 可并行，各自独立岛编译。）

## L10-5 债状态更新（重要）

- 本审计实证：AQ10/AQ11 所需的 z 侧内容已有**干净替身且标准三**
  （`zMemRtransClean`/`hyneSupply`/`pplhuljV0` 等，见 L10-1）——
  **不再被 TameList16:1109 sorry 阻塞**。
- 推论（需在 AQ7 施工时复核）：AQ7 的 `HQYMRTX1_list` 消费点
  （`z ∉ orbit`/`y ≠ z`）与 `hyneSupply` 内容对齐，AQ7 亦可能
  绕开 sorryAx；AQ12 仍直接吃 `marked_list_is_node_nondegenerate`
  （TameList16:1109，`#print axioms` 含 sorryAx）。

## L10-6 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d /tmp/j3-t6d/probe/ProbeLeaf10Pos.lean   # RC=0（30 checks + 6 axioms）
nice -n 19 lake env lean -R /tmp/j3-t6d /tmp/j3-t6d/probe/ProbeLeaf10Neg.lean   # RC=1（19 Unknown，预期）
```

---

# AQ10-a 续（helper + gap 首批；patch_aq10a.diff）

## AQ10a-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf10.lean`，**200 行**（≤450）；
  岛编译 **RC=0**；5 条 `#print axioms` 全 ⊆ 标准三（`memFindFaceImpFacesEq`
  仅 `[propext, Quot.sound]`），零 sorryAx。
- **7 件中交付 5 件**；`indexfConstLe`/`indexfYLeZInR0`/`pointRemarkMemSplit`
  三件经依赖复核又暴露 **5 个额外零命中上游**，估 200–300 行 ⇒ 按止损留 AQ10-a2
  （见 AQ10a-2）。
- patch `patch_aq10a.diff` @4152b176 `git apply --check` PASS；主仓 tracked 零改动。
- **TameList16:1109 复核（编排者提示）**：`markedListIsNodeNondegenerate`/
  `hqymrtx1List`/`markedListMarked`/`markedTranslate` 四条 `#print axioms` 现均 =
  `[propext, Classical.choice, Quot.sound]`（`logs/probe_debt_recheck.log`）——
  债根已清，AQ7/AQ12 的 sorryAx 前提消失。

## AQ10a-1 件表（5 件）

| Lean 名 | HOL 锚 | axioms（实测） |
|---|---|---|
| `aq10_betwnEqNil` | Aq4.betwn_eq_nil（AQ4.hl:41） | 标准三 |
| `aq10_memFindFaceImpFacesEq` | List_hypermap:424 | `[propext, Quot.sound]` |
| `aq10_fListPowerNextEl` | PWSSRAT.hl:502 | 标准三 |
| `aq10_nextElBetwnSame` | NCVIBWU.hl:131 | 标准三 |
| `aq10_eqMemNextElLast` | Aq4.EQ_MEM_NEXT_EL_LAST（AQ4.hl:60） | 标准三 |

路线要点：
- `betwnEqNil` ← `betwnNil`（TameList53）直取。
- `memFindFaceImpFacesEq` ← `findFaceDarts_none/some` + `findFaceDarts_eq_of_mem`。
- `fListPowerNextEl` ← `fList` 定义级 + 轨道不离 `find_face`（`memFindFaceImpFacesEq`）
  + `nextEl_mem_of_mem`。
- `nextElBetwnSame` ← `indexlBetwn` 双侧 + `indexfN`/`nextElnIndexf` 加一 + getElem 定位。
- `eqMemNextElLast` ← 正向 `nextLastBetwn`+`notBetwn2`；反向 indexf 加一 + `sizeBetwn`
  + `getLast_eq_getElem`（`aq10_getElemIdxOf` 私件处理 proof irrelevance）。

## AQ10a-2 边界：未做 3 件（留 AQ10-a2）

| 件 | 阻塞原因（新增零命中上游） | 估行 |
|---|---|---|
| `aq10_indexfConstLe`（AQ7.hl:128） | 需 `indexfYtransEqLm1`（PWSSRAT indexf_ytrans_eq_l_m1_v0）、`nextMarkMemRTrans`（Aq1.next_mark_mem_r_trans_v0）、`lYRepPowerLe`（Ncvibwu l_y_rep_power_le）、`memNextMarkInface`（Pplhulj）、`MEM_POWER_NEXT_EL`（≈ memNextElIterate 形） | 120–180 |
| `aq10_indexfYLeZInR0`（AQ7.hl:181） | 依赖上件 | 40–60 |
| `aq10_pointRemarkMemSplit`（AQ10.hl:39-95） | 依赖上一件 + betwnCases + indexf 加法链 | 60–90 |

合计 **220–330 行**，单列 AQ10-a2；之后 AQ10-b = `aq10` 主证（120–200）。

## AQ10a-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10.lean
# 期望：RC=0；5 条探针 ⊆ 标准三
```

patch：`patch_aq10a.diff`（新文件 200 行）；
olean：`build/Kepler/Text/TameSpine/JcajyduAqLeaf10.olean`。

---

# AQ10-a2 续（8 件上游 + const/order 两件；patch_aq10a2.diff）

## AQ10a2-0 结论

- 追加至同文件 `JcajyduAqLeaf10.lean`（头注压缩，现 **446 行 ≤450**）；
  岛编译 **RC=0**；累计 **13 条** `#print axioms` 全 ⊆ 标准三
  （`memFindFaceImpFacesEq` 仅 `[propext, Quot.sound]`），零 sorryAx。
- 本批 8 件：`aq10_memNextElIterate`、`aq10_nextElPeriod`、
  `aq10_nextMarkMemRTrans`、`aq10_lYRepPowerLe`、`aq10_memNextMarkInface`、
  `aq10_indexfYtransEqLm1`、`aq10_indexfConstLe`、`aq10_indexfYLeZInR0`。
- 剩余仅 `aq10_pointRemarkMemSplit`（AQ10.hl:39-95）⇒ AQ10-a3，估 60–90 行；
  之后 AQ10-b 主证。
- patch `patch_aq10a2.diff`（改既有文件，+8 件）@HEAD `git apply --check` PASS；
  主仓 tracked 零改动。

## AQ10a2-1 件表

| Lean 名 | HOL 锚 | axioms |
|---|---|---|
| `aq10_memNextElIterate` | MEM_POWER_NEXT_EL / memNextElIterate 形 | 标准三 |
| `aq10_nextElPeriod` | next_el 周回（≤ 2c0a6429 §0 私件重落） | 标准三 |
| `aq10_nextMarkMemRTrans` | Aq1.next_mark_mem_r_trans_v0（AQ1.hl:586） | 标准三 |
| `aq10_lYRepPowerLe` | Ncvibwu.l_y_rep_power_le（NCVIBWU.hl:190） | 标准三 |
| `aq10_memNextMarkInface` | Pplhulj.mem_next_mark_inface（PPLHULJ.hl:97） | 标准三 |
| `aq10_indexfYtransEqLm1` | Aq7.indexf_ytrans_eq_l_m1_v0（AQ7.hl:39） | 标准三 |
| `aq10_indexfConstLe` | Aq7.indexf_const_le_indexf_ytrans_v0（AQ7.hl:128） | 标准三 |
| `aq10_indexfYLeZInR0` | Aq7.indexf_y_le_z_in_r_0（AQ7.hl:181） | 标准三 |

私有辅助 4：`aq10_getElemIdxOf` / `aq10_modSuccMod` /
`aq10_idxOfNextElIterate` / `aq10_lmLtFaceLen`。

## AQ10a2-2 路线要点

- `nextElPeriod`：重落 ZIndexf 私件链（公件 `idxOfNextElMod` + `modSuccMod` +
  `idxOfNextElIterate` + getElem 拉直），→ `(nextEl s)^[len] y = y`。
- `l'm < sizel r`（`indexfYtransEqLm1` 的界，HOL 走 next_el_power_rotate/
  HQYMRTX1；Lean 改走**周期化极小集**：S 周期 len、S 非空取 sInf_mem、
  平移 len 得 sInf S ≤ sInf S - len 矛盾；空集 sInf=0）。
- `indexfYtransEqLm1`：`lYRepPower` 幂形 + 上述界 + `nextElnIndexf`（起点 w）。
- `indexfConstLe`：`indexfN`（d = (nextEl r)^k w）+ `lYRepPowerLe`（k ≤ l'm）
  + `fListPowerNextEl`（fList 幂 ↔ nextEl(face) 幂）+ `nextElnIndexf` on f；
  界 `l'm < sizel f` 由 `hypMLm`/`hypM_lt_face`/`cardFaceOfList` 重落
  （`aq10_lmLtFaceLen`）。
- `indexfYLeZInR0`：对 d=z 与 d=y 各用 `indexfConstLe`（后者 le_refl），
  与 `pplhuljV0` 的 f 内不等式合并反证。

## AQ10a2-3 边界：`pointRemarkMemSplit`（AQ10-a3，估 60–90）

目标 `x ∈ [z] ++ (between r z y ++ [y])`（z=lZSpine, y=lYSpine）。剩余难点：
`betwnCases` 第四支 `x ∈ between r y z` 需用 `indexfYLeZInR0`（indexf w y <
indexf w z）反证，需链侧**环距离分割**事实（`indexf a b + indexf b a = sizel`
与 `indexf_add_right/left` 组合；HOL 用 indexf_prev + 一串 arith）。
新增 2–3 个距离引理即可收口，按 450 行纪律本批不硬塞。

## AQ10a2-4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10.lean
# 期望：RC=0；13 条探针 ⊆ 标准三
```

---

# AQ10-a3 续（`aq10_pointRemarkMemSplit` 收口；patch_aq10a3.diff）

## AQ10a3-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf10C.lean`，**100 行**（≤450）；
  岛编译 **RC=0**；`#print axioms aq10_pointRemarkMemSplit` =
  `[propext, Classical.choice, Quot.sound]`，零 sorryAx。
- `patch_aq10a3.diff` @ef15b25e `git apply --check` PASS；主仓 tracked 零改动。
- AQ10 helper/gap 层到此收口：AQ10-a（5 件）+ a2（8 件）+ a3（1 件）共 **14 件**；
  下一步仅剩 AQ10-b = `theorem aq10` 主证（120–200）。

## AQ10a3-1 路线要点

- `betwnCases` 四支：`x = z` / `x = y` 直取；`x ∈ between r z y` 直取；
  第四支 `x ∈ between r y z` 反证。
- 第四支矛盾链（**不需要新增环距离分割引理**，全部用已落件）：
  1. `hpp : indexf w y r < indexf w z r`（`aq10_indexfYLeZInR0`，w = nextEl f x）；
  2. `indexfAddBetwn`：`indexf y x + indexf x z = indexf y z`；
     `indexfBetwn` 给出 `indexf y x < indexf y z` ⇒ `0 < indexf x z`；
  3. `indexfAddLeft`（前提 `le_of_lt hpp`）：`indexf w y + indexf y z = indexf w z`；
  4. 由 2/3 得 `indexf x z ≤ indexf w z`，`indexfAddRight`：
     `indexf w x + indexf x z = indexf w z`；
  5. `indexfPrev`（`nextEl r x = w`）：`indexf w x = r.length - 1`；
     `indexfLtSizel`：`indexf w z < r.length`；
     ⇒ `(len-1) + indexf x z < len` ⇒ `indexf x z = 0`，与 `0 < indexf x z` 矛盾。
- 与 HOL 差异：HOL 用 `indexf_prev`/`indexf_add_*` + 一串 arith 的同一代数链；
  Lean 侧用同一批已落 `indexf*` 引擎复刻，**零新增债、零自定义距离引理**。

## AQ10a3-2 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10C.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10C.lean
# 期望：RC=0；1 条探针 = 标准三
```

---

# AQ10-b 首批（主证分解件；patch_aq10b0.diff）+ 主证边界

## AQ10b-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf10D.lean`，**72 行**（≤450）；
  岛编译 **RC=0**；`aq10_rtransOneEqSplit` = 标准三、
  `aq10_PLast` = `[propext]`；零 sorryAx。
- `patch_aq10b0.diff` @9fe8f8b3 `git apply --check` PASS；主仓 tracked 零改动。
- **主证 `aq10` 本体未在本批完成**：经整理论证路线后确认它是
  **6 分支 case tree**（终态 / x=y 且 S 空 / x=y 且 S 非空 / x=z /
  x∈B 且 x=B.last / x∈B 且 x≠B.last），全部引理已在库、**零新增零命中**，
  但装配体量估 **140–200 行**，按 ≤450 单批 + 本轮剩余预算止损，
  拆 AQ10-b1（`aq10_nextElPrefix` 前缀支，70–90）与
  AQ10-b2（主 wrap/step 支，70–100）。

## AQ10b-1 已交付件

| Lean 名 | 内容 | axioms |
|---|---|---|
| `aq10_rtransOneEqSplit` | 非终态 `rtrans(1) = ([z]++betwn r z y++[y]) ++ betwn f y z`（f=find_face L x） | 标准三 |
| `aq10_PLast` | `([z]++betwn r z y++[y]).getLast! = y` | `[propext]` |

路线：`transformListSpine` 展开 + `if_neg hf` + `splitNormalListSpine` 展开；
`nextEl r (prevEl r z) = z`（`nextEl_prevEl`，z∈r/R Nodup）对齐 ram2'；
`findFaceDarts L y = findFaceDarts L x`（`aq10_memFindFaceImpFacesEq` +
`pplhuljV0` 的 y∈f）对齐 f。P 取 Lean 左结合形，与 f2 定义形逐字一致。

## AQ10b-2 主证边界（`theorem aq10`）

- **终态支**（`finalListSpine L r`）：`transformListFinalListId` 给
  `rtrans(1)=r`，`exact hm.1.2.2.2.2.2.1`（`nextEl r x = fList L x`）。
- **非终态支**：`rw [aq10_rtransOneEqSplit]`，随后六分支：
  | 分支 | 收口件 |
  |---|---|
  | x=y，S=[] | `aq10_PLast` + 尾步 wrap 到 P.head（`z`，`idxOfGetLast`+`getD` 直算）+ `betwnNil`（z=nextEl f y=fList y） |
  | x=y，S≠[] | `nextElCatLast1`（或 `idxOf`+`getD` 直算）→ S.head! = `nextEl f y`（`HD_BETWN2`）= fList y |
  | x≠y 总步 | `nextElCat1`（x≠P.getLast=y）→ nextEl P x |
  | x=z | B=[]: `betwnNil`；B≠[]: `HD_BETWN2` + P.head 直算 |
  | x∈B 且 x=B.getLast | `nextElCatLast1`（B,[y]）→ y；`nextLastBetwn` 给 nextEl r x = y |
  | x∈B 且 x≠B.getLast | `nextElCat1`（B,[y]）→ nextEl B x；`aq10_nextElBetwnSame`（成员由 `aq10_eqMemNextElLast`）= nextEl r x = fList x |
- 所需引理全部在库（`nextElCat1/2/Last1`、`betwnNil`、`HD_BETWN2`、
  `nextLastBetwn`、`aq10_eqMemNextElLast`、`aq10_nextElBetwnSame`、
  `idxOfGetLast`、`getLast?_append_of_ne_nil`）；**无新零命中**。
- 预计 AQ10-b1 70–90 行（前缀支六子例），AQ10-b2 70–100 行（wrap/step + 主拼装）。

## AQ10b-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10D.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10D.lean
# 期望：RC=0；2 条探针 ⊆ 标准三
```

---

# AQ10-b4 卡点与绕法（AQ10-b1 开工前记档）

> 目的：AQ10 主证装配的四个结构性雷区与已验证绕法，供任何接手者直接续做。
> 全部机制来自本轮 `JcajyduAqLeaf10E.lean` 试装（未交付稿）的实测。

## 卡点 ① `nextElCat1/2/Last1` 是 Dart 专用，不是泛型

`Kepler.Text.TameSpine.nextElCat1` / `nextElCat2` / `nextElCatLast1`
（TameList9:199/225/248）一律 **`{s t : List (ℕ × ℕ)}`**。写泛型
`{α : Type}` 的前缀引理会在调用处报
"argument z has type α but expected ℕ × ℕ"。
**绕法**：前缀引理一律 Dart 专用（`r : List (ℕ × ℕ)`），不写 `{α}` 泛型。

## 卡点 ② `getLast!` 与 `getLast（带证明）` 的 dependent rewrite

`nextElCat1` 只吃 `x ≠ s.getLast!`（无证明参数，安全）；而
`nextLastBetwn` 结论用 `s.getLast h`（带 `h : s ≠ []`）。在目标里对
`getLast` 的证明参数做 `rw`（例如先 `rw [h : x = y]` 再展开）会报
"motive is not type correct"（证明参数依赖被改写项）。
**绕法**：
- 假设统一写 `x ≠ B.getLast!` 形式，贯穿到 `nextElCat1`；
- 需要 `s.getLast h` 时，**只在纯等式目标**上用
  `aq10_getLast!_eq_getLast (h : s ≠ []) : s.getLast! = s.getLast h`
  （私有，`List.getLast!_eq_getLast?_getD` + `List.getLast_eq_getElem` +
  `List.getLast?_eq_getElem?` 证），避免在依赖项内部改写；
- 端点排除用 `notBetwn2 hnd`（`y ∉ between r z y`）而不是
  getLast 等式转换（本轮 `x ∉ B → x ≠ y` 即如此绕过）。

## 卡点 ③ `x = lYSpine L r x` 不能 `subst` / 不能直接 `rw`

因为目标里 `lYSpine L r x` 含有 `x` 本身，`subst hxy` 报
"'x' occurs at lYSpine L r x"；`rw [hxy]` 会把 `x` 改到 `lYSpine` 的
参数里造成自引用。
**绕法（b2 用）**：先把 x=y 支的目标包装成关于 `Y := lYSpine L r x` 的
`hgoalY : nextEl (P ++ S) Y = fList L Y`（分支内部计算全部只用 Y，不再碰 x），
最后两次 `congrArg` 桥回：
```
calc nextEl (P++S) x
    = nextEl (P++S) Y := congrArg _ hxy
  _ = fList L Y := hgoalY
  _ = fList L x := congrArg (fList L) hxy.symm
```

## 卡点 ④ `[z] ++ [] ++ [y]` 的 `show` 对齐

`([z] ++ B) ++ [y]` 在 `B = []` 时是 `([z] ++ []) ++ [y]`，而
`nextElCatLast1` 给的结论是 `[z] ++ [y]` 形。`show`/`rw` 需要先把
`B = []` 改写进目标（`rw [hB]`）再 `show nextEl ([z] ++ [y]) z = ...`
（`([z]++[])` 与 `[z]` 定义等价，`show` 可通过）；直接对 hstep 做
`rw [show [z]++([]++[y]) = [z]++[y]]` 会因 hstep 已是 `[z]++[y]` 形而
"pattern not found"——多余，删掉即可。

## 附：b1 已收敛范围

`aq10_nextElP_left`（x=z 支）与 `aq10_nextElP_mem`（x∈B 且
x≠B.getLast! 支）在 E 稿中已除上述 ④ 外编译干净；包一层
`aq10_nextElPrefix`（x∈P 且 x≠y 全支，含 x=B.getLast! 支）即为 b1。

---

# AQ10-b1 交付（`aq10_nextElPrefix`，patch_aq10b1.diff）

## AQ10b1-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf10F.lean`，**133 行**（≤450）；
  岛编译 **RC=0**（第 3 轮收敛，符合止损）；零 sorryAx。
- `aq10_nextElPrefix`：`x ∈ [z]++betwn r z y++[y] ∧ x ≠ y ⇒
  nextEl P x = nextEl r x`（Dart 专用；左端点支 + 内部支含 x=B.last）；
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`。
- `aq10_suffixLast`：`(l++[y]).getLast! = y`，= `[propext]`。
- `patch_aq10b1.diff` @HEAD `git apply --check` PASS；主仓 tracked 零改动。
- 私有辅助 4：`aq10_getLast!_eq_getLast` / `aq10_nextElPAux_left` /
  `aq10_nextElPAux_mem`（+ `aq10_suffixLast` 公开）。

## AQ10b1-1 说明

- 按 §AQ10b4 四条绕法落地：Dart 专用载体；`x ≠ B.getLast!` 贯穿
  （`nextElCat1` 直接消费）；`aq10_getLast!_eq_getLast` 只在纯等式
  （`hnr` 与 `hlastB→getLast` 转换）使用；端点用 `notBetwn2` 排除；
  `[z]++[]++[y]` 支用 `rw [hB]; show nextEl ([z]++[y]) ...` 对齐。
- 内部支含 `x = B.getLast!` 子支（`nextElCatLast1` + `nextLastBetwn` 均给 y），
  因此 `aq10_nextElPrefix` 对 `x∈B` 全命中，主拼装（b2）可直接调用。

## AQ10b1-2 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10F.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10F.lean
# 期望：RC=0；2 条探针 ⊆ 标准三
```

---

# AQ10-b2 交付（`theorem aq10` 总装 —— AQ10 叶收口）

## AQ10b2-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf10G.lean`，**156 行**（≤450）；
  岛编译 **RC=0**（第 3 轮收敛）；`#print axioms Kepler.Text.TameSpine.aq10` =
  `[propext, Classical.choice, Quot.sound]`，零 sorryAx。
- **AQ10 叶收口**：`theorem aq10 (L) (hL) : aq10Concl L hL` 落成（槽 def 未动）。
  AQ10 helper/gap 层 14 件 + 分解 2 件 + b1 前缀 1 件 + 本主证 1 条 = 全链闭合。
- `patch_aq10b2.diff` @8833f7f7 `git apply --check` PASS；主仓 tracked 零改动。

## AQ10b2-1 总装结构（与 b0 的 6 分支表一致）

1. **终态支**：`transformListFinalListId` → `rtrans(1)=r` → `exact hm 的 nextEl r x = fList x`。
2. **x=y 支（hgoalY wrapper）**：
   - `hgoalY : nextEl (P++S) Y = fList Y`（Y=lYSpine），内部两子支：
     - S=[]：`betwnNil` 给 `z = nextEl f Y`，`rw [hlf, ← hb]`，
       再 `unfold nextEl; rw [hidxP]; if_pos rfl` 后 `headD` 直算 = z；
     - S≠[]：`idxOf_append_of_mem` + `idxOfGetLast` 定位，`if_neg`（S 非空）后
       `getD P.length = S.getD 0 = S.head!`（`getElem?_append` 直算），
       再 `HD_BETWN2` 给 `S.head! = nextEl f Y`，`rw [← hfl]`。
   - 桥回：`calc nextEl (P++S) x = nextEl (P++S) Y := congrArg _ hxy`，
     `_ = fList Y := hgoalY`，`_ = fList x := congrArg (fList L) hxy.symm`。
3. **x≠y 支**：`nextElCat1`（x≠P.getLast!=Y）→ `aq10_nextElPrefix`（b1）→
   `.trans hnext` 收 `fList x`。

## AQ10b2-2 本轮新雷区（补 §AQ10b4）

- `List.length_append` 是**等式**不是取列表的函数：写 `:= List.length_append`
  （不带参数），不能 `List.length_append l1 l2`。
- `List.getElem?_append` 之后 `simp` 出的是 `S[0]?.getD Y`（不是 `S.getD 0 Y`），
  需 `rw [← List.getD_eq_getElem?_getD]` 折回再套 `head!` 引理。
- `cases expr with` 的 nil 支要带等式假设（`cases hEq : expr with | nil =>`），
  才能以 `absurd hEq hS` 收口；裸 `cases` 的 `rfl` 与 `hS` 类型不同。
- `omega` 证 `P.length - 1 + 1 = P.length` 需要显式 `0 < P.length`
  （`List.length_pos_of_ne_nil hPne`）。

## AQ10b2-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf10G.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf10G.lean
# 期望：RC=0；1 条探针 = 标准三
```

---

# AQ8 波 0 交付（五件共享地基 —— 3,413 行巨叶的首波）

## AQ8W0-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W0.lean`，**182 行**（≤310）；
  岛编译 **RC=0**（第 2 轮收敛；第 1 轮 3 处语法/参数错，见 §AQ8W0-2）。
- 五件全落，`#print axioms` 逐件（与 `logs/compile_aq8w0.log` 一致）：

  | 件 | axioms |
  |---|---|
  | `flattenRev` | `[propext]` |
  | `memPartsImp` | `[propext, Classical.choice, Quot.sound]` |
  | `nextCatBetwnSame` | `[propext, Classical.choice, Quot.sound]` |
  | `indexfEqInParts` | `[propext, Classical.choice, Quot.sound]` |
  | `sndMemRtran1` | `[propext, Classical.choice, Quot.sound]` |

  零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w0.diff` @c432af6a `git apply --check` PASS；HEAD 漂移到 8feef9cd
  （兄弟车道落库）后复检仍 PASS；scratch 仓库应用后与
  源文件逐字节相同；主仓 tracked 零改动（`git status --porcelain` 仅兄弟车道
  的未跟踪 `JcajyduAqLeaf12A.lean`，非本车道产物）。

## AQ8W0-1 件目 × HOL 锚 × DIFFERS

| 件 | HOL 锚 | DIFFERS |
|---|---|---|
| `memPartsImp` | AQ8.hl:386 | `uniq r`↦`r.Nodup`；`parts`↦`partsSpine` |
| `nextCatBetwnSame` | AQ8.hl:144 | HOL 泛型 → **Dart 专用**（复用 `aq10_nextElPrefix`，其内部走 Dart 专用 `nextElCat1/2/Last1`）；AQ8 消费点全 Dart，语义零损失 |
| `flattenRev` | AQ8.hl:1617 | 泛型纯列表件，`rev o f`↦`fun a => (f a).reverse`，无载体限定 |
| `indexfEqInParts` | AQ8.hl:276 | `normal_list`↦`NormalListSpine hL N` + 显式 `hrN : r ∈ N`；`HD p`↦`p.head!`、`indexl`↦`idxOf` |
| `sndMemRtran1` | AQ8.hl:48 | 条件槽形：只取 `hrN : r ∈ N`（marked_list 合取项）+ `¬finalListSpine`，不拖 marked 全槽 |

## AQ8W0-2 卡点与绕法（第 1 轮 3 处，全部已绕）

- `List.Subperm` 的 `<+~` 记法**不在本库作用域**：源码写 `<+~` 是解析错误，
  Lean 的错误恢复会合成 `sorry`，导致 `#print axioms` 把 `sorryAx` **误报**到
  后续件（本轮 `indexfEqInParts`/`sndMemRtran1` 一度显示 sorryAx，实为解析恢复
  污染，不是真债务）。修法：类型写法 `have hsub : List.Subperm p r := ...`。
- `List.subperm_of_subset` 参数序 = (左件 Nodup) (左 ⊆ 右)，产物经
  `List.Subperm.length_le` 取长度不等式（`Seq.uniq_leq_size` 的 Batteries 面）。
- `induction xs` **不** generalize 与 xs 无关的假设（`hx : x ∈ ys` 留在上下文）：
  归纳假设只吃依赖 xs 的 `hz`，写 `ih h` 而非 `ih h hx`。

## AQ8W0-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W0.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W0.lean
# 期望：RC=0；五条探针 ⊆ 标准三
```

## AQ8W0-4 W0.5 去重勘误（**调度用**）

- HOL 原名 `uniq_fst_split_norm` / `uniq_snd_split_norm` 的**内容已落库**（不同名）：
  - `aq1_split1Nodup`（JcajyduAqLeaf1:331）= `split.1.Nodup`（HOL AQ1.hl:1373）；
  - `hsndClean`（JcajyduAqSnd:188）= `split.2.Nodup`（HOL AQ1.hl:413）。
  两件 axioms 均 = 标准三（机器证据 `logs/probe_aq8w05_dedup.log`）。
- 因此 **W0.5 从 8 件缩到 6 件**：`fstEqNextYtransV0`、`fstEqPrevZtransV0`、
  `fstNListPower`、`goodListUniq`、`listExtPowerInDarts`、`hdMap`——此 6 名在
  c432af6a 仍 Unknown（同一探针）。
- 注意：本次只对前 2 名做了**内容级**去重；后 6 名仅名称核对，W0.5 开波时
  仍应先做一次内容级扫描（防第三个改名落库）。

---

# AQ8 波 0.5 交付（六件共享上游 —— AQ8/AQ9 双收益）

## AQ8W05-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W05.lean`，**203 行**（≤450）；
  岛编译 **RC=0**（第 2 轮收敛；第 1 轮 3 处小错，见 §AQ8W05-2）。
- 六件全落，`#print axioms` 逐件（`logs/compile_aq8w05.log` +
  `logs/probe_aq8w05.log` 两处一致）：

  | 件 | axioms |
  |---|---|
  | `hdMap` | 零公理（`does not depend on any axioms`） |
  | `goodListUniq` | `[propext, Quot.sound]` |
  | `fstNListPower` | `[propext, Classical.choice, Quot.sound]` |
  | `listExtPowerInDarts` | `[propext, Classical.choice, Quot.sound]` |
  | `fstEqNextYtransV0` | `[propext, Classical.choice, Quot.sound]` |
  | `fstEqPrevZtransV0` | `[propext, Classical.choice, Quot.sound]` |

  全部 ⊆ 标准三，零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w05.diff` @f918a54d `git apply --check` PASS；HEAD 再漂移到
  faff69d1（兄弟车道连落）后复检仍 PASS；scratch 裸仓应用后与
  源文件逐字节相同；主仓 tracked 零改动（`git status --porcelain` 空）。

## AQ8W05-1 件目 × HOL 锚 × DIFFERS

| 件 | HOL 锚 | DIFFERS |
|---|---|---|
| `fstEqNextYtransV0` | AQ1.hl:851 | HOL 以 `l'y = y` 命名 y；Lean 直接取具体项 `lYSpine`。`all uniq L` 槽由 `hm.1.1`+`isRestrictedAllUniq` 内部导出，不加前提 |
| `fstEqPrevZtransV0` | AQ1.hl:796 | HOL 的 z/z1 命名等式前件折叠为具体项 `lZSpine`/`prevEl r lZSpine`；hunL 同①内部导出 |
| `fstNListPower` | LEBHIRJ.hl:52 | HOL 无 `good_list_nodes`；Lean 加 `hgn`（nodeEqFstSet 载体需求；AQ8/AQ9 语境恒有） |
| `goodListUniq` | list_hypermap.vhl:820 | 逐字（`uniq`↦`List.Nodup`）；一行合成（见 §AQ8W05-3） |
| `listExtPowerInDarts` | vhl:729 | HOL 的 `*_list_ext L`（限制函数）幂 ↦ 总函数 `eList/nList/fList` 迭代（darts 面同值）；三分量顺序逐字（e,n,f） |
| `hdMap` | tame_list.hl:4772 | HOL `HD (MAP f s) = f (HD s)`；Lean `head!` 需 `Inhabited` 两槽，前提 `s ≠ []` 同 |

## AQ8W05-2 卡点与绕法（第 1 轮 3 处）

- `mem_node_iff` 的两个显式参数是 **dart、dart**（`b ∈ node a ↔ ∃n, nodeMap^n a = b`），
  不是 (dart, 函数, dart)；误传 `nodeMap ^ n` 当第二参报「Type mismatch:
  Equiv.Perm vs ℕ×ℕ」。
- `prevEl_mem_of_mem` 在 `Kepler.Text.TameLp` 命名空间（不在 TameSpine），
  open 列表漏加即 Unknown；`fList_mem_darts` 同理（`Kepler.Text.TameLp.fList_mem_darts`，
  `logs/probe_aq8w05_ns.log` RC=0 实证）。
- `rw [hny, fListFstSnd …]` 后剩 `(eList y).2 = y.1` 需显式 `rfl` 收口
  （rw 不自动闭合成定义面）。

## AQ8W05-3 内容级去重扫描（六名全扫；机器证据 `logs/probe_aq8w05.log`）

| HOL 名 | 内容级结论 | 处理 |
|---|---|---|
| `fst_eq_next_ytrans_v0` | 零命中；AQ1 车道**明知此件**、改用替代证法（`JcajyduAqSplit1D.lean:21` 记档），公开件未落 | 本件用 `loopListSpine` 第二支 + `nextRNotEqF` + `fListFstSnd` 新证 |
| `fst_eq_prev_ztrans_v0` | 同上（Split1D:22 同一记档） | 本件用 `prevRNotEqF` + `nextElPrevElUniq` + `fListFstSnd` 新证 |
| `FST_N_LIST_POWER` | 私有同形两处：`fstNodeOrbit`（TameList7.lean:220）、`fstNodeOrbitT`（TameList16.lean:198），均 private；`fstNList`/`fstNListT` 亦 private（probe 全 Unknown） | 不可导入 → 按 AQ11 捷径③用 `nListPowEqNodeMapPow`+`nodeEqFstSet` 重证（+hgn） |
| `good_list_uniq` | 私件同形 `goodListNodup`（TameCorrFloor.lean:411，private，probe Unknown）；公开面可一行合成 | `List.Nodup.of_map listPairs (uniqListOfFaces hL)`（TameCorrG8:139 同款用法） |
| `list_ext_power_in_darts` | 分量引擎全公开：`nListMemDarts`（Split1B:64）、`goodListEList`（TameList5:336）、`fList_mem_darts`（TameLp:5113）；迭代归纳为新增 | 三分量各三行归纳（n 分量即 nListMember 归纳面） |
| `HD_MAP` | 私件 `headMapLift`（TameList41，专用域两型）不可导入；`List.head!_map` 实测**不在库**（`Unknown constant`，probe 记档） | 本件落公开泛型 3 行 |

## AQ8W05-4 与 AQ11 的边界（按第 2 条情报登记）

- `fstNListPower` / `listExtPowerInDarts` 由 AQ8 独占；本件签名按 AQ8 消费面
  （`listOfDarts` 载体），不引入 AQ11 的 darts/FST 面新槽。
- AQ11 清单捷径③的「FST_N_LIST_POWER +hgn」已按原样落地；
  「list_ext_power_in_darts 6 行」核为三分量闭包归纳（e/n/f 各 3 行，合计 21 行含
  迭代模板），语义逐字，未缩水成单分量。

## AQ8W05-5 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W05.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W05.lean
# 期望：RC=0；六条探针 ⊆ 标准三（hdMap 零公理）
```

---

# AQ8 波 1a 交付（y 族四件 + `AQ_normal_list` 条件槽）

## AQ8W1a-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W1a.lean`，**269 行**（≤450）；
  岛编译 **RC=0**（第 3 轮收敛；前两轮 6 处小错，见 §AQ8W1a-2）。
- 五件全落，`#print axioms` 逐件（`logs/compile_aq8w1a.log` +
  `logs/probe_aq8w1a_post.log` 两处一致）：

  | 件 | axioms |
  |---|---|
  | `aqs_aqNormalList` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w1_lastPartsYNotY` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w1_lastPartsYNotZ` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w1_lastPartsYNotBetwn` | `[propext, Classical.choice, Quot.sound]` |
  | `aqs_lastPartsYNotCat` | `[propext, Classical.choice, Quot.sound]` |

  全部 ⊆ 标准三，零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w1a.diff` @068c8486 `git apply --check` PASS；scratch 裸仓应用后与
  源文件逐字节相同；主仓 tracked 零改动（`git status --porcelain` 空）。

## AQ8W1a-1 件目 × HOL 锚 × 命名 × DIFFERS

| 件 | HOL 锚 | 命名依据 | DIFFERS |
|---|---|---|---|
| `aqs_aqNormalList` | AQ8.hl:39 | 跨叶：AQ9×7 / AQ12×2 / AQ13×2 ⇒ 中立 `aqs_` | 条件槽：`AQ1…AQ5` ↦ `aq1Concl…aq5Concl` 入参 |
| `aq8w1_lastPartsYNotY` | AQ8.hl:185 | 仅 AQ8 | `LAST p ≠ y`（命名 y）↦ 具体项 `p.getLast! ≠ lYSpine` |
| `aq8w1_lastPartsYNotZ` | AQ8.hl:227 | 仅 AQ8 | 同①：`p.getLast! ≠ lZSpine` |
| `aq8w1_lastPartsYNotBetwn` | AQ8.hl:296 | 仅 AQ8（not_cat 内部用） | `~(MEM (LAST p) (betwn r z y))` ↦ `p.getLast! ∉ between r lZ lY` |
| `aqs_lastPartsYNotCat` | AQ8.hl:373 | 跨叶：AQ12.hl:2199 ⇒ 中立 `aqs_` | 右结合 `[z] ++ (betwn r z y ++ [y])` 与 HOL APPEND 形逐位同 |

## AQ8W1a-2 卡点与绕法（前两轮 6 处）

- `normalListNormal` 的 `L` 是 **implicit**（`{L}`），写 `normalListNormal L hgn …`
  会把 hL 位置错位（Type mismatch: fgraph vs GoodList）；正确 `normalListNormal hL hgn hm.1.1 hn`。
- `qrdyxyjList` 的 `hnf` 是 **implicit** 参数，位置传参会被当成 `hmk`；须
  `(hnf := hnf)` 命名传参。
- `indexfAddLeft` 的 `s` 由三个成员前提**同时**决定；只想在 `r` 上用就必须给
  `p.head! ∈ r`（`memPartsImp`）+ `y ∈ r` + `LAST p ∈ r`，不能给 p 内成员（否则 s 被定成 p）。
- `indexfEqInParts`（W0 件）不在 `JcajyduAqLeaf8W05` 的导入闭包里：本件须显式
  `import JcajyduAqLeaf8W0`（AGENTS §7.1 #18 的又一例：**依赖面按内容列，不按名字猜闭包**）。
- `by_cases h : LAST p = y` 分支才是正路（`rcases` 对 Prop 等式无 eliminator）；
  负支 `h : ¬(LAST p = y)` 直接作 `indexfAntisym` 的 `≠` 槽。
- 第 1 轮日志里 `sorryAx` 出现在后续件是**解析/elab 错误恢复合成**（同 W0 的 `<+~` 教训），
  不是真债务；RC=0 后全部消失。

## AQ8W1a-3 去重与债记档勘误

- 5 个目标名在**完整导入闭包**下全 Unknown（`logs/probe_aq8w1a.log`，import 到
  `JcajyduAqLeaf8W05` + TameList18/TameList17/TowerBase），确认零命中。
- y 族四件零命中：AQ1 车道未落（`JcajyduAqSplit1D.lean:21-22` 只记 FST 替代路线）。
- `AQ_normal_list`：HOL 证体 = 一次 SIMP 调 AQ1–AQ5；Lean 五槽与
  `NormalListSpine` 五合取逐位同形 ⇒ 纯组装。组装顺序：flatten-Nodup / 非空 /
  fLast / loop / node 闭包。
- 上游 axioms：`qrdyxyjList`/`markedTranslate`/`markedListMarked`/`normalListNormal`/
  `normalListPartsNextLast` 全标准三（`probe_aq8w1a.log`）——
  **勘误**：`JcajyduAqSplit1G.lean:17-19` 记「`qrdyxyjList` 需 IsMarked，其唯一供给
  `markedListMarked` 吃在案债，不可消费」；TameList16:1109 真证（967ebbb5）后该债已清，
  本批实测可消费（machine evidence 如上）。
- not_betwn 的 indexf 链全用公开件：`indexfBetwnEq`/`indexfAddBetwn`/`indexfAntisym`/
  `indexfAddLeft`/`indexfN` + W0 的 `indexfEqInParts` + `idxOfGetLast`/`nextElPartsPower`/
  `memPowerNextEl`/`betwnMem`/`partsFst`，零新引擎。

## AQ8W1a-4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W1a.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W1a.lean
# 期望：RC=0；五条探针 ⊆ 标准三
```

---

# AQ8 波 1b 交付（`parts_f_betwn_pure` + `uniq_fst_betwn_parts`）

## AQ8W1b-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W1b.lean`，**201 行**（≤450）；
  岛编译 **RC=0**（第 3 轮收敛；前两轮 5 类小错，见 §AQ8W1b-2）。
- 两件全落，`#print axioms`（`logs/compile_aq8w1b.log` +
  `logs/probe_aq8w1b_post.log` 两处一致）：

  | 件 | axioms |
  |---|---|
  | `aqs_partsFBetwnPure` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w1_uniqFstBetwnParts` | `[propext, Classical.choice, Quot.sound]` |

  零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w1b.diff` @a0b479be `git apply --check` PASS；HEAD 再漂移到
  3bae1599 后复检仍 PASS；scratch 裸仓应用后与
  源文件逐字节相同；主仓 tracked 零改动（`git status --porcelain` 空）。

## AQ8W1b-1 件目 × HOL 锚 × 命名 × DIFFERS

| 件 | HOL 锚 | 命名依据 | DIFFERS |
|---|---|---|---|
| `aqs_partsFBetwnPure` | AQ8.hl:399 | 跨叶：AQ13.hl:252（+AQ8 自身）⇒ 中立 `aqs_` | `betwn`↦`between`；`LAST f`↦`getLast!`；`MAP (\x.[x])`逐字 |
| `aq8w1_uniqFstBetwnParts` | AQ8.hl:462 | 仅 AQ8（8 处） | `FST o HD`↦`fun q => q.head!.1`（parts 成员非空） |

## AQ8W1b-2 卡点与绕法（前两轮 5 类）

- `betwnMem` 在 TameList3（TameSpine 命名空间）**不在 TameLp**；误放进
  `open Kepler.Text.TameLp (…)` 会使整条 open 失败并级联 Unknown（`GoodListNodesTl`/
  `findFaceDarts` 等全部报错）。`findFaceDarts` 在 **Kepler.Assembly**，
  `mem_darts_of_mem_findFace`/`findFaceDarts_nodup` 在 TameLp。
- `uniqBetwn` 的形参序是 `(hnd) (hz : z ∈ r) (hy : y ∈ r) (hzy : z ≠ y)`，
  结论是 `(between r z y).Nodup`；要 `between f lY lZ` 就传 `hyf`（y 位）再
  `hzf`（z 位）+ `hyz`（y ≠ z）。
- `fListInjDarts` 的 `L` 是 **explicit**（`(L) (hL) …`），不能只给 `hL`。
- `aq8w1_getLast!_eq_getLast` 的方向是 `getLast! = getLast h`；与 `h : getLast h = d`
  复合要 `h.symm.trans hgl.symm`。
- `partsImpure` 的辅助前提里 `x = f.getLast!` 与 `EQ_MEM_NEXT_EL_LAST` 的
  `getLast (ne_nil_of_mem hd)` 不是同一形式：需私件 `getLast! = getLast` 桥
  （`h.symm.trans hgl.symm`），否则 `mpr` 的 `≠` 槽类型不匹配。

## AQ8W1b-3 去重/解禁记账

- 2 名目标在完整闭包下全 Unknown（`logs/probe_aq8w1b.log`）；旧驼峰名亦 Unknown。
- **IsMarked 解禁直接受益**：本批 `parts_f_betwn_pure` 未用 `qrdyxyjList`
  （不需要 IsMarked 证人），两件均为**无条件常态形**，无 condition 槽、无绕行。
- 引擎 axioms 实测全标准三（`probe_aq8w1b.log`）：`partsImpure`、
  `aq10_eqMemNextElLast`、`aq10_nextElBetwnSame`、`fListInjDarts`、
  `simpleHypermapList`、`TameCorrCard.faceTableSubset`。
- 路线：parts_f = `partsImpure` + 辅助件（`EQ_MEM_NEXT_EL_LAST` 保 `next_el f d ∈ W`
  → `next_el_betwn_same` 桥出 `next_el f d = f_list(e_list d)` → 面相等 + `F_LIST_INJ`
  → `d = e_list d` 撞边缘非退化）；uniq_fst = parts_f 改写 + `uniq_map` 化归逐点
  单射（同 node + 同 face + Simple 的 `node ∩ face = {u}`）。

## AQ8W1b-4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W1b.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W1b.lean
# 期望：RC=0；两条探针 ⊆ 标准三
```

---

# AQ8 波 2a-i 交付（z1 族前半 + `aqs_fstYNeFstZ` 公共提升）

## AQ8W2ai-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2a.lean`，**158 行**（≤450）；
  岛编译 **RC=0（第 1 轮，零修正）**。
- 三件全落，`#print axioms`（`logs/compile_aq8w2ai.log` +
  `logs/probe_aq8w2ai_post.log` 两处一致）：

  | 件 | axioms |
  |---|---|
  | `aqs_fstYNeFstZ` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w2a_lastPartsZ1NotY1` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w2a_lastPartsZ1NotZ1` | `[propext, Classical.choice, Quot.sound]` |

  零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w2a_i.diff` @094febd4 PASS；HEAD 漂移 3ca2a280 后复检仍 PASS；
  scratch 裸仓应用逐字节相同；主仓 tracked 零改动（`git status` 仅兄弟车道
  未跟踪 `LocalAuto7W12K.lean`）。

## AQ8W2ai-1 件目 × HOL 锚 × 命名 × 形态

| 件 | HOL 锚 | 命名依据 | 形态 |
|---|---|---|---|
| `aq8w2a_lastPartsZ1NotY1` | AQ8.hl:1397 | z1 族跨叶消费者 0（AQ9/AQ12/AQ13）⇒ `aq8w2a_` | **无条件/常态形**，无 condition 槽 |
| `aq8w2a_lastPartsZ1NotZ1` | AQ8.hl:1449 | 同上 | 无条件/常态形 |
| `aqs_fstYNeFstZ` | QRDYXYJ_list FST 分量（tame_list.hl:10307） | 跨件公共（W1a 私件 `aq8w1_fstYNeFstZ` 的公开提升，W2a-i/ii 与后续波共用）⇒ 中立 `aqs_` | 常态形（hm/hf/hgn/hunL） |

DIFFERS：HOL 的 y/y1/z/z1 命名等式前件折叠为具体项
（y1 = `nextEl r (lYSpine)`、z1 = `prevEl r (lZSpine)`、`LAST` ↦ `getLast!`）；
`MEM z1 p` 保留显式槽 `hz1p`。

## AQ8W2ai-2 去重与解禁

- 全闭包负探针（import 到 `JcajyduAqLeaf8W1b` + Split1C/TameList10/TameList7/
  TameList59）：3 个目标名 + 2 个旧驼峰名全 Unknown（`logs/probe_aq8w2ai.log`）。
- 引擎 axioms 标准三：`fstEqNextYtransV0`、`fstEqPrevZtransV0`、`prevRNotEqF`。
- **IsMarked 解禁兑现**：两件均无条件槽；`aqs_fstYNeFstZ` 单点封装
  `markedTranslate`+`qrdyxyjList`，后续波不再重复写 IsMarked 证人。

## AQ8W2ai-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2a.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W2a.lean
# 期望：RC=0；三条探针 ⊆ 标准三
```

---

# AQ8 波 2a-ii 交付（z1 族后半 —— W2a 完成）

## AQ8W2aii-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2aB.lean`，**199 行**（≤450）；
  岛编译 **RC=0（第 1 轮，零修正）**。
- 两件全落，`#print axioms`（`logs/compile_aq8w2aii.log` +
  `logs/probe_aq8w2aii_post.log` 两处一致）：

  | 件 | axioms |
  |---|---|
  | `aq8w2a_lastPartsZ1NotBetwn` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w2a_lastPartsZ1NotCat` | `[propext, Classical.choice, Quot.sound]` |

  零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w2a_ii.diff` @3ca2a280 PASS；scratch 裸仓应用逐字节相同；
  主仓 tracked 零改动。i/ii 两 patch 同为新增文件、互不依赖（均可独立 apply）。

## AQ8W2aii-1 件目 × HOL 锚 × DIFFERS

| 件 | HOL 锚 | DIFFERS |
|---|---|---|
| `aq8w2a_lastPartsZ1NotBetwn` | AQ8.hl:1506 | 结论 `~(MEM (LAST p) (betwn r y1 z1))` ↦ `getLast! ∉ between r (nextEl r l'Y) (prevEl r l'Z)` |
| `aq8w2a_lastPartsZ1NotCat` | AQ8.hl:1597 | 右结合 `[y1] ++ (betwn r y1 z1 ++ [z1])` 与 HOL APPEND 形同 |

## AQ8W2aii-2 路线与关键判断

- not_betwn：反设 LAST ∈ betwn r y1 z1。
  - **分支 y1 = z1 不能靠「区间为空」收**：Lean `between r a a`（a ∈ r）是
    `drop(idx+1) ++ take idx` = 整个环去掉 a，非空——HOL 同语义。故该分支
    走 FST 链：y1.1 = y.1、z1.1 = z.1，撞 `aqs_fstYNeFstZ`（这正是 HOL
    `SET_RULE A ∨ ¬A` 分支的实质）。
  - 主支：`indexfBetwnEq` → `indexfAddBetwn` → `indexfAntisym`（not_z1 保
    LAST≠z1、y1≠z1）→ `indexfEqInParts`/`idxOfGetLast`/`indexfAddLeft` →
    `indexfN`/`nextElPartsPower`/`memPowerNextEl` 把 y1 拉进 p → `partsFst`
    两侧同首点 → 同 FST 矛盾。
- not_cat：MEM_APPEND 三段分解交 not_y1/not_betwn/not_z1。
- 首轮零修正；仅记一条语义陷阱（见上「区间非空」）入陷阱档。

## AQ8W2aii-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2aB.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W2aB.lean
# 期望：RC=0；两条探针 ⊆ 标准三
```

---

# AQ8 波 2b-i-1 交付（`parts_rev_f_betwn_pure` 前置 + 形状半；i-2 余量报告）

## AQ8W2bi-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2b.lean`，**138 行**（≤450）；
  岛编译 **RC=0（第 1 轮，零修正）**。
- 四件全落，`#print axioms`（`logs/compile_aq8w2bi.log` +
  `logs/probe_aq8w2bi_post.log` 一致）：

  | 件 | axioms |
  |---|---|
  | `aq8w2b_fstMemRtran1` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w2b_flattenRevBlocks` | `[propext, Quot.sound]` |
  | `aq8w2b_blockNonnil` | `[propext, Quot.sound]` |
  | `aq8w2b_blocksNonnil` | `[propext, Quot.sound]` |

  零 `sorryAx`、零新公理、零新定义。
- `patch_aq8w2b_i.diff` @9237e57e PASS；scratch 裸仓应用逐字节相同；
  主仓 tracked 零改动。

## AQ8W2bi-1 件目 × HOL 锚 × 本波定位

| 件 | HOL 锚 | 定位 |
|---|---|---|
| `aq8w2b_fstMemRtran1` | AQ8.hl:1357（40 行） | i-2 硬前置（HOL 证体直接调它） |
| `aq8w2b_flattenRevBlocks` | AQ8.hl:1627 的 g 形状半 | `flatten (rev (map (rev∘F) W)) = rev (flatten (map F W))` |
| `aq8w2b_blockNonnil` | AQ8.hl:1627 的 all-nonnil 单块件 | `0<k ⇒ 块 ≠ []` |
| `aq8w2b_blocksNonnil` | AQ8.hl:1627 的 all-nonnil 全表件 | `partsCharacterize` 的 `hall` 槽形 |

DIFFERS：`FST (split…)` ↦ `.1`；`upt 1 k` ↦ `range' 1 k`、`POWER` ↦ iterate、
`rev` ↦ reverse；`LAST` ↦ `getLast!`；`fst_mem_rtran1` 的 HOL 全前件在 Lean 侧只
用 `¬final`（结构成员关系与 good 无关），条件槽显式 `hnf`。

## AQ8W2bi-2 为何拆 + W2b-i-2 剩余义务（**交班清单**）

`parts_rev_f_betwn_pure` 主体（AQ8.hl:1627-2118，**490 HOL 行**）内部分两步：
构造 `prt` 的形状/非空（本波已交）与**块边界判别**（下波）。预估 Lean >450，
按放行条款拆 i-1/i-2。

i-2 义务清单（按依赖顺序）：

1. **实例化形状**：W := `between (findFaceDarts L x) (lYSpine L r x) (lZSpine L N r x)`，
   sz d := `(L.flatten.filter (fun t => decide (t = d.1))).length`；
   `aq8w2b_flattenRevBlocks` + 假设 `g = rev(flatten(map F W))` 直接给 `prt.flatten = g`
   （注意 `rev/map` 方向与 `g` 的定义式对齐）。
2. **sz 正性**：`∀ d ∈ W, 0 < sz d` —— 需 `d.1 ∈ L.flatten`（d ∈ listOfDarts →
   listPairs 面的 FST 分量）；此小件未落，i-2 内联（估 15–25 行）。
3. **hall**：由 2 + `aq8w2b_blocksNonnil` 直取。
4. **hH 边界判别（核心，估 300–400 行）**：
   `∀ p∈prt, d∈p, d≠g.getLast! → (nextEl g d ≠ fList L (eList d) ↔ d = p.getLast!)`。
   引擎：`la7_nextEl_reverse`/`la7_prevEl_reverse`（块内 nextEl 换 prevEl）、
   块内 nList 幂（`nListPowEqNodeMapPow`）、`countNodeFace`（块长 = 节点计数）、
   `aq4Concl` 条件槽（HOL `Aq4.AQ4` 供 loop_list；塔齐后自动消去）。
5. **总装**：`partsCharacterize`（TameList39:161，前件逐字同形）。

依赖状态：`partsCharacterize`/`countNodeFace`/`la7_nextEl_reverse`/`flattenRev`/
`fstMemRtran1` 均已在库且标准三（probe）；**未落仅有 2 的 sz 正性小件**（i-2 内联）。
建议 i-2 估 350–450、紧线；若实测超线再拆 i-2a（1–3 + hH 前半）/i-2b（hH 后半 + 总装）。

## AQ8W2bi-3 卡点与绕法

- 本版 Lean **无 `List.reverse_map`**（探针 `Unknown constant`）⇒ 私件
  `aq8w2b_mapReverse`（`(l.map f).reverse = l.reverse.map f`）自证，供
  `flattenRevBlocks` 换向。
- `la7_nextEl_reverse` 等 `la7_*` 在 `Kepler.Text.TameLp`（探针命名空间修正）。
- `List.range'_eq_nil` 亦无此名；`blockNonnil` 改走 `length_range'` 算术。

## AQ8W2bi-4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2b.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W2b.lean
# 期望：RC=0；四条探针 ⊆ 标准三
```

---

# AQ8 波 2b-i-2a 交付（`parts_rev_f_betwn_pure` 主体上半；hH 分支表 + E3 报告）

## AQ8W2bii-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bB.lean`，**119 行**（≤450）；
  岛编译 **RC=0（第 2 轮；1 处 `List.mem_map_of_mem` 参数序修正）**。
- 六件全落（`logs/compile_aq8w2bii.log` + `probe_aq8w2bii_post.log` 一致）：

  | 件 | 内容 | axioms |
  |---|---|---|
  | `aq8w2b_fstMemFlatten` | `d ∈ listOfDarts ⇒ d.1 ∈ L.flatten` | `[propext, Quot.sound]` |
  | `aq8w2b_szPos` | 抽象节点计数正性 | `[propext, Quot.sound]` |
  | `aq8w2bB_WDarts` | 窗口 darts 落 listOfDarts | 标准三 |
  | `aq8w2bB_szPosBetwn` | 窗口计数正性（步 2） | 标准三 |
  | `aq8w2bB_hall` | 窗口块表 all-nonnil（步 3） | 标准三 |
  | `aq8w2bB_flattenEq` | `prt.flatten = g`（步 1） | `[propext, Quot.sound]` |

  零 sorryAx、零新公理、零新定义。`patch_aq8w2b_ii.diff` @f4d1326d PASS；
  scratch 逐字节相同；主仓零改动。

## AQ8W2bii-1 步 1–3 完成状态（§AQ8W2bi-2 五步）

1. 实例化形状：**已交**（`aq8w2bB_flattenEq`，吃 `g` 的正序定义等式）。
2. sz 正性：**已交**（`aq8w2b_fstMemFlatten` + `fstListPairs` + filter 成员）。
3. hall：**已交**（`aq8w2bB_hall`，复用 i-1 `blocksNonnil`）。
4. hH 边界判别：**未动笔（BLOCKED on E3，按指令先报）**。
5. `partsCharacterize` 总装：依赖 4。

## AQ8W2bii-2 hH 目标形与判别分支表（动笔前侦察，供 i-2b）

目标形（`partsCharacterize` 的 `hH` 槽，W/sz 如上）：
`∀ p ∈ prt, ∀ d ∈ p, d ≠ g.getLast! →
  (nextEl g d ≠ fList L (eList d) ↔ d = p.getLast!)`，其中
`prt = rev (map G W)`、`G d = rev (range' 1 (sz d)).map (nList^i d)`、
`g = rev (flatten (map F W))`、`F d = range' 1 (sz d).map (nList^i d)`。

判别分支表（HOL 对应段）： 
| 支 | 情形 | 需要的引擎 | 状态 |
|---|---|---|---|
| B1 | `d = p.getLast!`（块尾） | 块内 `nextEl (rev F) = prevEl F`（`la7_nextEl_reverse` ✓）+ **E3：`prevEl ((range' 1 k).map f) (f i) = f (i-1)` 的块内一步** + 跨块 `nextEl` 拼接（`nextElCatLast1/2` ✓） | **E3 缺** |
| B2 | `d ≠ p.getLast!` 且块内后继 | nList 幂一步（`nListPowEqNodeMapPow`/`la7_nextEl_reverse`）+ 面/节点分离（HOL 用 `!u v. F u = F v ⇒ u = v` 注入性 + `countNodeFace`） | 引擎在库，组装未写 |
| B3 | 跨块边界 | `nextElCat*` 逐层 `l₂` + `uniq_betwn` | 引擎在库 |

**E3 报告（BLOCKED，按指令不等待）**：AQ4 车道 E1/E2/E3 公开件（`aq4_` 前缀）
在库内 grep 为零命中；hH 的 B1 支需要 E3 的块内一步（`fList`/`prevEl` 在
`range'` 映射上的单步换向）。建议 i-2b 以**条件槽**形式落 hH：
`(hE3 : ∀ (k) (f : ℕ → ℕ × ℕ), 0 < k → ∀ i, 1 ≤ i → i ≤ k → prevEl ((List.range' 1 k).map f) (f i) = f (i-1))`
（或 AQ4 落库后的 `aq4_e3` 直接代入），塔齐后自动消去；其余 B2/B3 可先写。

## AQ8W2bii-3 卡点

- `List.mem_map_of_mem` 的 `f` 是 implicit，且第一个显式参数是成员证明：
  正确形 `List.mem_map_of_mem (f := Prod.fst) hd`（误写 `Prod.fst hd` 报
  「Function expected / Application type mismatch」）。
- `fstListPairs` 在 TameList50（TameSpine 星空间），`mem_darts_of_mem_findFace`
  在 TameLp（open 列表）。

## AQ8W2bii-4 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bB.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bB.lean
# 期望：RC=0；六条探针 ⊆ 标准三
```

---

# AQ8 波 2b-i-2b 交付（`partsCharacterize` 总装，hH 条件槽）

## AQ8W2biii-0 结论

- 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bC.lean`，**88 行**（≤450）；
  岛编译 **RC=0（第 1 轮，零修正）**。
- 两件（`logs/compile_aq8w2biii.log`）：

  | 件 | axioms |
  |---|---|
  | `aq8w2bC_partsCharacterizeAssembly` | `[propext, Classical.choice, Quot.sound]` |
  | `aq8w2bC_partsRevFBetwnPure` | `[propext, Classical.choice, Quot.sound]` |

  零 sorryAx、零新公理、零新定义。
- `patch_aq8w2b_iii.diff` @7e0ace7b PASS；scratch 逐字节相同；主仓零改动。

## AQ8W2biii-1 范围与条件槽口径

- `aq8w2bC_partsCharacterizeAssembly`：`partsCharacterize`（TameList39:161）
  五前件逐字同形的装配骨架。
- `aq8w2bC_partsRevFBetwnPure`：具体形。`hfl` 由 i-2a `aq8w2bB_flattenEq`
  真证（吃 `g` 的正序块展平等式 `hg`）；`hall` 由 i-1 `aq8w2b_blocksNonnil`
  + `List.mem_reverse` 真证；**`hH` 为条件槽**（本体属 i-2c）。
- **DIFFERS 口径**（按批准）：`hE3 : ∀ k f, 0 < k → ∀ i, 1 ≤ i → i ≤ k →
  prevEl ((range' 1 k).map f) (f i) = f (i-1)` 与 `hH` 均为 AQ4 车道对接面，
  非新前提；`parts_rev_f_betwn_pure` 无条件形 = hH 落库后
  `aq8w2bC_partsRevFBetwnPure … hH_req` 一行代入。`hE3` 数学上即 HOL
  `PREV_EL_UPT` 的 map 形，已按编排者要求转 AQ4 车道（W1 交付须含此陈述形）。

## AQ8W2biii-2 剩余（i-2c = hH 本体）

- B1（块尾）：吃 `hE3` + `la7_nextEl_reverse` + `nextElCatLast1/2`；
- B2（块内非尾）：nList 幂一步 + 面/节点分离（HOL 注入性 + `countNodeFace`）；
- B3（跨块边界）：`nextElCat*` 逐层 `l₂` + `uniq_betwn`。
- 估 300–400；`parts_rev_f_betwn_pure` 的其余全部前件已在库（本文件+前两波）。

## AQ8W2biii-3 复跑

```sh
cd ~/repos/kepler-conjecture-lean4/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/j3-t6d \
  -o /tmp/j3-t6d/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bC.olean \
  /tmp/j3-t6d/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bC.lean
# 期望：RC=0；两条探针 ⊆ 标准三
```

---

# AQ8 波 2b-i-2c：UNRESOLVED（hE3 接口反证；停线报告）

## AQ8W2biv-0 结论

- **本波未交代码 patch**：B1/B2/B3 本体未动笔即触止损（工时边界），
  按 AGENTS §7「不确定就标 UNRESOLVED」处理。
- 但对编排者指定的前置检查「hE3 形状是否够用」给出**机器反证**：
  **hE3 原陈述在 `i = 1` 处为假**。

## AQ8W2biv-1 hE3 反证（机器证据 `logs/probe_he3_counter.log`，RC=0）

反证件（`by decide` 全过）：
- `(List.range' 1 1).map (fun i : ℕ => (i, i)) = [(1,1)]`；
- `¬ (prevEl [(1,1)] (1,1) = (0,0))`。

即 k=1、f i = (i,i) 时 `prevEl ((range' 1 1).map f) (f 1) = f 1`（prevEl 在首元
处回卷到末元 `f k`），而 hE3 声称 `= f 0`——**假**。

## AQ8W2biv-2 送 AQ4 车道的接口修正

- E3 的正确陈述形应为 **`2 ≤ i` 界**：
  `hE3 : ∀ k f, 0 < k → ∀ i, 2 ≤ i → i ≤ k →
     prevEl ((List.range' 1 k).map f) (f i) = f (i-1)`；
- `i = 1` 的回卷实例 `prevEl ((range' 1 k).map f) (f 1) = f k` 是**定义级**
  （首元 prevEl = getLastD），无需 E3，建议 AQ4 侧单列一条（或我们按需私证）。
- 数学上 HOL `PREV_EL_UPT` 的 map 形应只覆盖非首元；原提案的 `1 ≤ i` 是
  把首元回卷误当降一步。

## AQ8W2biv-3 剩余与续接

- B1（块尾）/B2（块内非尾，吃修正后的 hE3 + `la7_nextEl_reverse`）/
  B3（跨块，`nextElCat*` + `uniq_betwn`）均未写；`partsCharacterize` 总装
  已在 W2b-i-2b 落成（hH 条件槽），只需 hH 本体即可一行代入。
- 建议下一批从 B2 起（修正后的 hE3 已可钉死块内降一步），B1/B3 后续；
  预估 hH 本体仍 250–350 行。

---

# AQ8 波 2b-i-2c-续：UNRESOLVED（B2 未动笔；止损）

## AQ8W2biv2-0 结论

- 本波**无代码交付、无 patch**：B2（nList 幂一步 + 面/节点分离）未动笔即触
  工时止损；按 AGENTS §7 与「再卡 2 轮交可独立闭环部分 + UNRESOLVED」处置。
- `patch_aq8w2b_iv.diff` **不存在**（无新文件，主仓零改动）。

## AQ8W2biv2-1 修正后 hE3 的消费方式（B2 接口，已锁定）

- 入参形：`hE3 : ∀ k f, 0 < k → ∀ i, 2 ≤ i → i ≤ k →
    prevEl ((List.range' 1 k).map f) (f i) = f (i-1)`（`2 ≤ i` 界）。
- B2 内块降一步：`s := (List.range' 1 k).map f` 时，
  `nextEl s.reverse (f i) = prevEl s (f i) = f (i-1)`（`la7_nextEl_reverse`
  第一段 + `hE3` 第二段），适用 `2 ≤ i ≤ k`；需 `s.Nodup` 与 `f i ∈ s`
  （由 d ∈ 块/块映射成员给出）。
- 首元回卷分支（`i = 1`）：不进 hE3。`prevEl s (f 1) = s.getLastD (f 1)`
  定义级，目标等价值 `= f k`；计划私证 `aq8w2d_prevElFirstEqLast`
  （`range'_succ` 拆 cons + `idxOf_cons_self` + `getLast_map`；本波未及
  编译验证 `getLastD` 面，留待下批第一件，1–3 行即可）。
- B2 的「面/节点分离」：块内后继 = nList 一步；若与 `fList L (eList d)`
  相等，则经 HOL 注入性条件（块映射单射，建议复用 `uniq` 块 + `countNodeFace`
  计数）导出同面同节点矛盾；具体形式下批再钉。

## AQ8W2biv2-2 续接

- 下批建议顺序：① `aq8w2d_prevElFirstEqLast`（1–3 行，先 compile 验证
  `getLastD` 面）→ ② B2 块内降一步（吃修正 hE3，~30 行）→ ③ B2 分离
  （~80–120）→ ④ B1（修正 hE3 + 首元回卷 + `nextElCatLast1/2`）→ ⑤ B3。
- `partsCharacterize` 总装已在 W2b-i-2b（hH 条件槽），hH 落库后一行代入。
