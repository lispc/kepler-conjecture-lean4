# 批 72 交付报告 — TameList72（DANGEYJ 收章）

日期：2026-10-21
工作目录：/tmp/p4t21（clone，源同步主仓批 71：TameList71.lean md5 403ac5b12b818c39d2b9c3c1e7e87e0d ✓）
HOL 对账段：`reference/flyspeck/text_formalization/tame/DANGEYJ.hl :739-:949`（文件末 :949）

## 0. 交付文件

| 位置 | 路径 | md5 |
|---|---|---|
| clone | /tmp/p4t21/lean/Kepler/Text/TameSpine/TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |
| 主仓 | ~/repos/kepler-conjecture-lean4/lean/Kepler/Text/TameSpine/TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |
| 快照 | ~/c17_backup/lane_snapshots/t72/TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |

- 规模：639 行 / 18 声明（3 公开 + 15 私有辅件）
- 零 sorry、零新 axiom、未用 native_decide；未改任何既有文件（只新增 TameList72.lean，import TameList71）
- 快照另有：TameList72.final.lean / TameList72.split_normal_list_cases.lean / TameList72.dangeyj.lean（后两者为终稿状态副本）、t72_axiom_audit.log、t72_build.log

## 1. 逐件清单（HOL 锚点 + 行号 + 陈述要点）

### 1.1 census（本批涉及 HOL 件的在册状态）

| HOL 件 / 定义 | 来源 | Lean 在册件 | 状态 |
|---|---|---|---|
| `split_normal_list`（tame_defs2.hl:167-180） | DANGEYJ 全部 | TameList17 `splitNormalListSpine` | **在册可消费**（批 17 逐句镜像，本批零重定义） |
| `ntrans`/`rtrans`（tame_defs2.hl:469-473） | :821-:949 | TameList17 `ntransSpine`/`rtransSpine` | 在册 |
| `transform_list`（tame_defs2.hl:458-467） | 归纳步 | TameList17 `transformListSpine` | 在册 |
| `transform_assumption_v2`（tame_defs2.hl:568-571） | :813 | TameList17 `transformAssumptionSpine L hL` | 在册（hL 显式） |
| `marked_list`（tame_defs2.hl:550-570） | :813 | TameList13 `MarkedListSpineFull hL N r x`（全量九合取） | 在册 |
| `good_list`（list_hypermap-compiled.hl:62-65） | :813 | GoodListDefs `GoodList L` | 在册 |
| `good_list_nodes`（tame_defs2.hl:33-36） | :813 | TameLp `GoodListNodesTl L hL` | 在册 |
| `set_of_list`（Seq.set_of_list） | :819 | TameList11 `setOfListSpine` | 在册 |
| `AQIUNPP3`（tame_list.hl:10026-10047） | :823 | TameList17 `aqiunpp3` | **在册可消费**（本批直引） |
| `betwn_cases`（tame_list.hl:2744） | :739 证明 | TameList3 `betwnCases` | 在册 |
| `betwn_nil`（tame_list.hl:13449） | :739 证明 | TameList53 `betwnNil` | 在册 |
| `set_between_id`（ListAux.thy） | :739 证明 | ListAuxLemmas `set_between_id` | 在册 |
| `betwn_take_drop`（tame_list.hl:2433） | :739 证明 | TameList3 `betwnTakeDrop` | 在册 |
| `MEM2_replace`/`MEM3_replace`（tame_list.hl:566/:583） | 归纳步 | 本批新增私有 `mem_replaceSpine_of_mem`/`_of_ne` | **未在册，按 HOL 定义补证** |

结论：`split_normal_list` 定义面与 AQIUNPP3 均已由批 17 落地，本批无需补定义层；`MEM2/MEM3_replace` 未在册，按 HOL 原句（tame_list.hl:566/:583）在 TameList72 内私有落地。

### 1.2 公开件（3）

| # | Lean 件 | HOL 锚点 | 陈述要点 |
|---|---|---|---|
| 1 | `SPLIT_NORMAL_LIST_CASES` | DANGEYJ.hl:739 | `x ∈ r → r.Nodup → x ∈ (splitNormalListSpine L r f ram1 ram2).1 ∨ x ∈ (…).2`（逐字对应 `MEM x r /\ uniq r ==> MEM x (FST …) \/ MEM x (SND …)`） |
| 2 | `DANGEYJ_concl`（def） | DANGEYJ.hl:813-819 | `∀ N r x i j, MarkedListSpineFull hL N r x → i ≤ j → setOfListSpine (ntrans … i).flatten ⊆ setOfListSpine (ntrans … j).flatten`；hta/hgn 为载体显式参 |
| 3 | `DANGEYJ` | DANGEYJ.hl:821-949 | `DANGEYJ_concl L hL hta hgn`（对 j 归纳、i 全称；真/假 final_list 两分支） |

### 1.3 私有辅件（15）

| # | Lean 件 | 对应 HOL/作用 | 陈述要点 |
|---|---|---|---|
| 1 | `between_of_not_mem_right` | 支撑 :739（`not_betwn` 同族） | `v ∉ s → between s u v = SND (split_at u s) ++ FST (split_at u s)` |
| 2 | `mem_cons_splitAt_append` | split_at 前缀覆盖 | `x ∈ s → x ∈ [u] ++ (SND (split_at u s) ++ FST (split_at u s)) ++ [w]` |
| 3 | `idxOf_getElem_self` | next_el 指标 | 无重表中 `s.idxOf s[i] = i` |
| 4 | `idxOf_headD` | `next_el_alt` 回绕面 | 无重表 `s.idxOf (s.headD u) = 0` |
| 5 | `idxOf_getD_succ` | `next_el_alt` 直进面 | 界内 `s.idxOf (s.getD (i+1) u) = i+1` |
| 6 | `nextEl_eq_headD_of_idx` | 定义展开 | `idxOf u = len-1 → nextEl s u = headD` |
| 7 | `nextEl_eq_getD_of_idx` | 定义展开 | `idxOf u ≠ len-1 → nextEl s u = getD (idx+1)` |
| 8 | `mem_between_iff_idx` | `betwn_take_drop`（:2433）的 if-区间刻画 | `x ∈ between s u v ↔ if iu<iv then (iu<ix ∧ ix<iv) else (iu<ix ∨ ix<iv)` |
| 9 | `betwn_succ_subset` | 弧首段（支撑 `betwn_cases` 覆盖） | `between s u v ⊆ [nextEl s u] ++ between s (nextEl s u) v` |
| 10 | `betwn_next_subset` | 右端点后继弧 | `u≠v → between s u (nextEl s v) ⊆ between s u v ++ [v]` |
| 11 | `mem_between_of_nextEl` | 紧邻端点回绕弧 | `u = nextEl s v → x∈s → x≠u → x≠v → x ∈ between s u v` |
| 12 | `betwn_or_betwn_cover` | :739 集合内核 | `f1 = [next ram1]++betwn r next ram1 ram2++[ram2]`、`f2 = [next ram2]++betwn r next ram2 ram1++[ram1]` 满足 `f1 ++ f2 ⊇ r`（四情形） |
| 13 | `mem_replaceSpine_of_ne` | `MEM3_replace`（tame_list.hl:583） | `x∈xs → x≠z → x ∈ replaceSpine z ys xs` |
| 14 | `mem_replaceSpine_of_mem` | `MEM2_replace`（tame_list.hl:566） | `z∈xs → x∈ys → x ∈ replaceSpine z ys xs` |
| 15 | `DANGEYJ_step` | DANGEYJ 归纳步 | `setOfListSpine (ntrans j).flatten ⊆ setOfListSpine (ntrans (j+1)).flatten` |

### 1.4 诚实记账（证明路线偏离，语句保真）

- :739 的 HOL 证明走 `next_el_outside`/`next_el_refl`/`not_in_mem_betwn`/`in_uniq_betwn`/`HD_BETWN1`/`BETWN_TWO_MEM` 逐分支 MEM 推导；本批改证集合内核「f1++f2 覆盖 r」（`betwn_or_betwn_cover`）+ 索引刻画，未消费 `next_el_outside`。陈述逐字对应 HOL。
- DANGEYJ 归纳序与 HOL 一致（对 j 归纳、i 全称）；恒等/替换两支同构，`MEM2/MEM3_replace` 按原句补证。
- `transform_assumption_v2`/`good_list`/`good_list_nodes` 按批 17/69 载体约定以显式证明参（hta/hgn/hL）入参，`DANGEYJ_concl` 的 ∀ 只量化 N r x i j。

## 2. axiom 探针全文

命令：`lake env lean /tmp/t72_probe.lean`（import TameList72 后 `#print axioms`）

```
'Kepler.Text.TameSpine.SPLIT_NORMAL_LIST_CASES' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.DANGEYJ_concl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.DANGEYJ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

结论：3/3 公开件均 ⊆ {propext, Classical.choice, Quot.sound}，零 sorryAx；全文件零 `sorry`、零 `axiom` 声明（构建无 sorry 警告）。快照 `t72_axiom_audit.log` 全文。

## 3. build 记录

- 命令：`cd /tmp/p4t21/lean && lake build Kepler.Text.TameSpine.TameList72`（无 -j/-K 任何旗标，单发串行）
- jobs：**9504**；rc：**0**；墙钟：**real 6.19s / user 4.73s / sys 4.99s**（终稿 touch 后单模块重建；另一次含 lake 检查的构建报告 24s）
- 本模块 linter 警告：**0**（日志中 TameList72 零告警；其余为依赖模块既有告警）
- 内存检查：构建前 free 约 2.8GB / 36GB（未触发 >50% 停线）
- 日志尾：

```
✔ [9504/9504] Built Kepler.Text.TameSpine.TameList72 (24s)
Build completed successfully (9504 jobs).
...
Build completed successfully (9504 jobs).
real 6.19
user 4.73
sys 4.99
```

## 4. 新雷区（#195 起，承批 71 的 #194）

- **#195** `Function.iterate_succ_apply`（`f^[n+1] a = f^[n] (f a)`）与 `Function.iterate_succ_apply'`（`f (f^[n] a)`）方向不同：`ntrans (j+1)` 展开必须用带撇版，否则得到 `f^[j] (f (N,r))` 错嵌套。
- **#196** `x ∈ F1 ++ F2` 是成员命题而非析取；`rcases` 前必须 `List.mem_append.mp`，否则会去拆 `List.Mem` 归纳，第二支绑定名 "Unknown identifier"。
- **#197** `TameLp.nextEl_mem_of_mem` 所在 section 带 `[DecidableEq α]`（TameLp.lean:3524）；泛型 `[BEq] [LawfulBEq]` 私件引用它须补 `[DecidableEq α]`。
- **#198** `rw [if_pos hlt]` 后若 RHS 已是合取，不可再按析取模式 `rintro (⟨_,_⟩ | ⟨_,_⟩)`/`rcases ... | ...`；误用报伪指数级 "Dependent elimination failed … List.findIdx.go … at case Nat.le.refl"。
- **#199** `next_el` 回绕指标桥免对 `s` 做 `cases`（`hpos : 0 < s.length` 依赖 `s` 触发 dependent elimination 失败）：走 `List.idxOf_eq_zero_iff_head_eq hsne` + `List.headD_eq_head?` 再分 `s.head?`；"none" 引理名是 `List.head?_eq_none_iff`（无 `head?_eq_none`）。
- **#200** `List.getElem_drop` 正向是 `(l.drop n)[i] → l[n+i]`；把 `s[m+j]` 换成 drop 形须 `rw [← List.getElem_drop]`。
- **#201** DANGEYJ 归纳步 `replaceSpine R [sp.2] M` 的 α 是 `List (ℕ×ℕ)`：`MEM2_replace` 第二前提是 `sp.2 ∈ [sp.2]`（`by simp`），`w ∈ sp.2` 只用于最后 `mem_flatten` 取 `l = sp.2`，不可混用。

## 5. md5 三处对照

| 位置 | md5 |
|---|---|
| clone /tmp/p4t21/lean/.../TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |
| 主仓 ~/repos/kepler-conjecture-lean4/lean/.../TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |
| 快照 ~/c17_backup/lane_snapshots/t72/TameList72.lean | 4855ed1d85de46538fc153bd5d2f4239 |

一致 ✓。开工核对：TameList71.lean md5 = 403ac5b12b818c39d2b9c3c1e7e87e0d 与主仓一致 ✓。

## 6. 批 73 接续点

- **DANGEYJ.hl :949 `end;;` = 文件末，本批收章完成**；DANGEYJ 章无遗留子目标。
- 下一章：`reference/flyspeck/text_formalization/tame/PWSSRAT.hl`（759 行）。
- 首件：`:50 min_not_eq_imp_eq`（`min_num {m | ~((f POWER SUC(SUC m)) x = g ((f POWER SUC m) x))} = n ==> !i. i<=n ==> (f POWER SUC i) x = (g POWER i) (f x)`，纯迭代引理）。
- 前置 :22 `AQIUNPP3_concl` / :28 `HQYMRTX1_list` 仅为陈述重绑（对应 TameList17 `aqiunpp3` / `hqymrtx1List`，零重证）；PWSSRAT 余件消费本批 DANGEYJ + 批 17 l'/ntrans/rtrans/marked 桥。
- 编排者待办：闸（auto_gate.sh）、落库、git 写操作（本棒均未执行）。
