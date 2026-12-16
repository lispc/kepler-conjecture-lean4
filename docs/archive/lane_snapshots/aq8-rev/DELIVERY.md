# 车道 `aq8-rev` 交付：AQ8 波 2b-i-2c（`hH` 本体 / `parts_rev_f_betwn_pure`）

> 状态：**完成（零 UNRESOLVED 阻塞项）**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bD.lean`
> **409 行**（≤450），岛编译 **RC=0**，3/3 公开件 `#print axioms` ⊆ 标准三、零 `sorryAx`。
> 主仓 tracked 零改动；`patch_aq8w2d.diff`（新文件，创建于 `523cf5e3` 树）在**当前 HEAD `59ee9944`** 上
> `git apply --check` **PASS**（`logs/apply_check.log`）。

---

## AQ8W2d-0 结论

- `hH` 本体落库：`aq8w2d_hH` = `partsCharacterize` 的 hH 槽，陈述与
  `JcajyduAqLeaf8W2bC.lean:66` 的 hH 槽**逐字同形**（`prt = rev(map G W)`、
  `G d = rev(range' 1 (sz d)).map (nList^i d)`、`g = rev(flatten(map F W))`）。
- `aq8w2d_partsRevFBetwnPure`：用 W2b-i-2b 的 `aq8w2bC_partsRevFBetwnPure`
  **一行代入**即得 `parts L g = prt` 形（见 §AQ8W2d-1 ③）。
- **E3 条件槽已消去**（对表编排者 2026-11-09 第三次接口修正）：块内降一步直接
  消费 AQ4 W1 **已落库**的 `aq4_prevElMapUpt`（带 `hnd`），零自造副本、
  零弱形。详见 §AQ8W2d-2。

## AQ8W2d-1 件目 × axioms（逐字，`logs/compile_aq8w2d.log`）

| # | 件 | axioms（逐字） |
|---|---|---|
| ① | `aq8w2d_prevElFirstEqLast` | `'Kepler.Text.TameSpine.aq8w2d_prevElFirstEqLast' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w2d_hH` | `'Kepler.Text.TameSpine.aq8w2d_hH' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ③ | `aq8w2d_partsRevFBetwnPure` | `'Kepler.Text.TameSpine.aq8w2d_partsRevFBetwnPure' depends on axioms: [propext, Classical.choice, Quot.sound]` |

**零 `sorryAx`**。另 15 件私件（`aq8w2d_` 前缀，逐条同前缀）：
`getLast!_eq_getLast` / `head!_eq_getD_head?` / `getLast!_reverse` / `head!_reverse` /
`getLast!_map` / `getLast!_append` / `range'NeNil` / `range'_head!` /
`range'_getLast!` / `getLastD_eq_getLast!` / `blockGetLast` / `blockHead` /
`idxOf_cons_self_dec` / `withinBlockStep` / `iterateMemDarts`。

件目定义（逐一）：

- ① `{k} (hk : 0 < k) (f : ℕ → ℕ × ℕ) : prevEl ((range' 1 k).map f) (f 1) = f k`
  —— hE3 首元回卷（`i = 1`）**定义级**实例（原 `1 ≤ i` 形在此为假，
  `logs/probe_he3_counter.log`）。
- ② `aq8w2d_hH (L) (hL : GoodList L) (hgn : GoodListNodesTl L hL)
  (W) (sz) (g) (hsz) (hW) (hWnd) (hg) (hun : g.Nodup) (hpos) :
  ∀ p ∈ rev(map G W), ∀ d ∈ p, d ≠ g.getLast! →
    (nextEl g d ≠ fList L (eList d) ↔ d = p.getLast!)`
- ③ `aq8w2d_partsRevFBetwnPure … : partsSpine L g = rev(map G W)`（同语境槽 + `hne`）。

## AQ8W2d-2 实际消费的 E3 件（对表接口修正 ③）

- **消费 `aq4_prevElMapUpt` 正形，非弱形**：
  `aq4_prevElMapUpt k f hnd h2 hjk : prevEl ((range' 1 k).map f) (f i) = f (i-1)`，
  其中 `hnd : ((range' 1 k).map f).Nodup`（`JcajyduAqLeaf4W1.lean:133`，标准三）。
- `hnd` 来源：`g.Nodup` 的**块子表**——`g = A ++ p ++ B`（`A,B` 为 flatten 段）
  ⇒ `p.Nodup`（`List.Sublist.nodup` 两次）⇒ `(rev 块).Nodup` ⇒ `(map f).Nodup`
  （`List.map_reverse` + `List.nodup_reverse`）。**无需 `aq1_ndSpineNodup`**
  （其形是 `sz-1` 截断，与 hH 的 `sz` 全长块不同型）。
- 本车道**未**发生「单射不可得」情形，故 B1 未挂 UNRESOLVED。

## AQ8W2d-3 数学结构（与 §AQ8W2biv2-2 计划的对表）

记 `F d = map (fun i => nList^i d) (range' 1 (sz d))`、`G d = (F d).reverse`，
`prt = rev(map G W)`、`g = flatten prt`。对 `p ∈ prt` 取 `p = G w`（`w ∈ W`），
用 `List.append_of_mem` 在 **W 处切分**：`W = W1 ++ w :: W2`
⇒ `g = (W2 块展平) ++ p ++ (W1 块展平)`（`hgsplit`）。

- **B2（块内非尾）**：`d = f j`（`2 ≤ j ≤ sz w`，由 `d ∈ p`、
  `d ≠ p.getLast! = f 1` 定出）⇒
  `nextEl g d = nextEl p d`（`nextElCat1` + `nextElCat2`）
  `= nextEl (rev F) d = prevEl (F) (f j) = f (j-1)`（`la7_nextEl_reverse` +
  `aq4_prevElMapUpt`）；再 `nodeMap (f (j-1)) = nList (f (j-1)) = f j = d`
  ⇒ `f (j-1) = nodeMap⁻¹ d = fList L (eList d)`（`nodeMapSymmEqFList`）
  ——**相等**，故 iff 的「非块尾」侧成立。
- **B1（块尾）**：`d = p.getLast! = f 1 = nList w` ⇒
  `fList (eList d) = nodeMap⁻¹ (nList w) = w`；而
  `nextEl g d = B.head!`（`nextElCatLast1`）= `(G x').head!`，其中
  `x' = W1.getLast!`（`p` 在 prt 中的前驱块代表），且
  `(G x').head! = f' (sz x') = (nList)^[sz x'] x' = x'`
  （`sz = ncard(node x')`（`szEqNodeCard`）+ `pow_card_node_apply_self` 循环闭合）；
  `W.Nodup` 给 `x' ≠ w` ——**不等**。（`d ≠ g.getLast!` 恰保证 `W1 ≠ ∅`，
  故块尾永远有后继块；`W1 = []` 时 `d = g.getLast!` 直接撞假设。）

**分支表对表**（对 DELIVERY §AQ8W2biii-2 / §AQ8W2biv2-2 的偏离）：

1. **B3（跨块边界）与 B1 合并**：不需要 `nextElCat*` 逐层显式 `l₂`；用
   W 处切分 + `nextElCatLast1` 一次到位，块尾判决只需前驱块**首元**。
   `uniq_betwn` 未逐个消费，改为 **`hWnd : W.Nodup` 语境槽**（应用侧即
   `uniqBetwn`）。
2. **B2 的「面/节点分离」（HOL 注入性 + `countNodeFace`）在 hH 里不需要**：
   HOL 那套是为 `parts_characterize` 的 `hfl`/`all` 前件与 HOL 的
   `prev_el_map_upt` 形状服务的；hH 只需 `nodeMap (f (j-1)) = f j`
   （`nListPowEqNodeMapPow` 的 k=1 单步 + `nodeMapSymmEqFList`）。
   `countNodeFace` 链路只以 `szEqNodeCard` 在 B1 用一次（循环闭合）。
3. **`prev_el_hd_flatten` / `prev_el_not_hd_flatten`（AQ4 未落）零消费**：
   这两件是 HOL 路线的 131 行块边界主件；本车道的 B1 是它的**列表层**
   等价物（`nextElCatLast1` + W 切分 + 循环闭合），结论同形。

## AQ8W2d-4 纪律自查

- **禁词**：`axiom`/`sorry`/`admit`/`native_decide` 仅出现在头注纪律框
  与探针注释（`-- 探针 … 零 sorryAx`）+ `#print axioms` 行；正文零声明级使用。
- **comment-depth**：实测 **max 1 / 末 0**（脚本逐字符扫描）。
- **零陈述改动**：`aq8Concl`/`partsCharacterize`/`hH` 槽逐字未动；只新增件。
- **零新定义**：本文件零 `def`；`set Gf` 是证明内局部缩写（不进 olean 声明）。
- **单文件编译**：`nice -n 19 lake env lean`，起编前 `ps aux | grep bin/lean` = **0 并发**。
- 主仓 tracked 零改动（`git status --short` 空）。

## AQ8W2d-5 patch / 复跑

```sh
# 落库（编排者）
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/aq8-rev/patch_aq8w2d.diff   # PASS（实测）
git apply ~/c17_backup/lane_snapshots/aq8-rev/patch_aq8w2d.diff

# 复跑
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/aq8-rev \
  -o /tmp/aq8-rev/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bD.olean \
  /tmp/aq8-rev/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bD.lean
# 期望：RC=0（实测 4.16 s，clean root 复跑同结果）；三条探针 ⊆ 标准三
```

`git apply --stat`：`lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bD.lean | 409 ++++…`
（1 file changed, 409 insertions(+), 0 deletions）。

## AQ8W2d-6 语境槽的「非新前提」核账（AQ8 应用侧供给）

| 槽 | 供给 |
|---|---|
| `hL : GoodList L` / `hgn` | AQ8 语境（`marked_list` 同 W1a/W1b/W2b 的既有形） |
| `hsz : sz d = (L.flatten.filter (· = d.1)).length` | **rfl**（`sz` 在应用侧即此函数） |
| `hW : ∀ d ∈ W, d ∈ listOfDarts L` | `aq8w2bB_WDarts L`（W2b-i-2a 已落，陈述逐字同形） |
| `hpos : ∀ d ∈ W, 0 < sz d` | `aq8w2bB_szPosBetwn L`（同上，逐字同形） |
| `hWnd : W.Nodup` | `uniqBetwn hfnd hyf hzf hyz`（W1b:123 同款用法） |
| `hun : g.Nodup` / `hne : g ≠ []` | **AQ8 叶自身假设**（HOL `parts_rev_f_betwn_pure` 的 `uniq g` / `~(betwn … = [])` 同名假设；本车道不代造） |

⇒ 数学上无新增前提；剩下的 `hW/hWnd/hsz` 三槽是**载体语境**（HOL 里由
`good_list`/`marked_list`/`uniq_betwn` 就地展开，Lean 侧显式化）。

## AQ8W2d-7 卡点与雷区（新发现，供后续车道）

1. **`prevEl` 体内 `idxOf` 的实例陷阱**：`prevEl` 只吃 `[DecidableEq α]`，
   体内 `List.idxOf` 的 `BEq` 由 `instBEqOfDecidableEq` 合成；若按默认
   `instBEqProd` 陈述 `idxOf` 等式，`rw` 报「pattern 未找到」但目标肉眼
   可见同形（首个报错点 `aq8w2d_prevElFirstEqLast`）。修法：用
   `@List.idxOf (ℕ × ℕ) instBEqOfDecidableEq` 显式实例（`idxOf_cons_self_dec`）。
2. **`set` 后 `rw [hGf]` 产生 beta-redex**：`rw [List.map_reverse]` 在
   `(fun d => …) w` 上找不到模式；修法：用 defeq 落地
   （`have h3' : <展开形> := h3`），不要在展开式上 `rw`。
3. 本版无 `List.head!_reverse` / `List.getLast!_reverse` / `List.getLast!_map` /
   `List.getLast!_append` / `List.head!_map`（`hdMap` 在 W05，已随 W1a 进锥）；
   统一走 `head?`/`getLast?` + `getLast! = getLast? |>.getD default` 桥（§0）。
4. `List.mem_range'` 的 `step` 隐参必须显式给（`(s := 1) (n := k) (step := 1) (m := j)`），
   否则留元变量、`omega` 报假反例。
5. `List.mem_map_of_mem` 的 `f` 是**隐式**（本版签名 `{f : α → β}`），
   目标类型能定出 `f` 时直接 `List.mem_map_of_mem h`。

## AQ8W2d-8 UNRESOLVED

**无阻塞项**（`hH`、`parts` 形、首元回卷全绿）。仅登记两条**边界**（非本车道义务）：

1. AQ8 叶最终消费 `aq8w2d_partsRevFBetwnPure` 时仍需 `hun`/`hne` 两个同名
   假设（HOL 原版即假设），以及 `hWnd/hW/hsz` 三槽按 §AQ8W2d-6 供给。
2. **未做** `between` 窗口特化件（把 `W := between (findFaceDarts L x) …`、
   `sz := 面计数` 写进陈述）：可省 AQ8 叶约 10 行，但会再加 ~30 行陈述，
   超出本波范围；如需，可在下一波作为 `aq8w2d_hHBetwn` 追加（材料齐备，零风险）。

---

# 波 2b-ii（W2b-ii）：`uniq_fst_betwn_rev_parts` + `eq_fst_betwn_rev_parts`

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bE.lean`
> **193 行**（HOL 锚 134 + 113 = 247；本波 ≤450，未拆波），岛编译 **RC=0**，
> 2/2 公开件 ⊆ 标准三、零 `sorryAx`。主仓 tracked 零改动；
> `patch_aq8w2e.diff` 在当前 HEAD `a3ac4af0` 上 `git apply --check` **PASS**
> （`logs/apply_check_aq8w2e.log`）。

## AQ8W2e-0 件目 × axioms（逐字，`logs/compile_aq8w2e.log`）

| # | 件 | HOL 锚 | axioms（逐字） |
|---|---|---|---|
| ① | `aq8w2e_uniqFstBetwnRevParts` | AQ8.hl:2135（134） | `'Kepler.Text.TameSpine.aq8w2e_uniqFstBetwnRevParts' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w2e_eqFstBetwnRevParts` | AQ8.hl:2269（113） | `'Kepler.Text.TameSpine.aq8w2e_eqFstBetwnRevParts' depends on axioms: [propext, Classical.choice, Quot.sound]` |

零 `sorryAx`、零新公理、零新定义；私件 1 条 `aq8w2e_blockHeadFst`。

陈述（逐字，缩写 `W = between (findFaceDarts L x) (lYSpine L r x) (lZSpine L N r x)`、
`sz d = (L.flatten.filter (· = d.1)).length`、`F d = (range' 1 (sz d)).map (nList^i d)`、
`g = (W.map F).flatten.reverse`）：

- ① `… (hg : g = (W.map F).flatten.reverse) (hne : g ≠ []) (hun : g.Nodup) :
  ((partsSpine L g).map (fun q => q.head!.1)).Nodup`
- ② 同前件 `: ((partsSpine L g).map (fun q => q.head!.1)) = (W.map (fun d => d.1)).reverse`

## AQ8W2e-1 结构（HOL 逐句对表）

1. `parts L g = rev (map G W)` —— **直接吃 W2b-i-2c 无条件形**
   `aq8w2d_partsRevFBetwnPure`（`hH`/E3 槽均已消去）；语境槽供给同 §AQ8W2d-6
   （`hW := aq8w2bB_WDarts L`、`hpos := aq8w2bB_szPosBetwn L`、`hsz := rfl`、
   `hWnd := uniqBetwn …`（W1b 同款五步））。
2. `map f (rev (map G W)) = rev (map (f ∘ G) W)`（`Seq.map_rev` + `map_comp`
   ↦ `List.map_reverse` + `List.map_map`）。
3. 逐点 `FST (HD (G d)) = FST d` —— **本波唯一新数学内容**（`aq8w2e_blockHeadFst`，10 行）：
   块非空（`aq8w2b_blockNonnil`）⇒ `HD ∈ 块`；块元素 = `nList^j d`
   ⇒ `FST = FST d`（`FST_N_LIST_POWER` = W0.5 `fstNListPower`）。
   **不需要** HOL 的 `LAST_MAP`/`LAST_UPT`/`HD_rev`/`nil_upt` 链（改走「块元素
   全体同 FST」这一更强且更短的不变式）。
4. ①的收口：`uniq (map FST W)` 直接复用 W1b `aq8w1_uniqFstBetwnParts`
   （经 `aqs_partsFBetwnPure` 把 `parts L W = MAP [·]` 展开），
   即 HOL 的 `uniq_map`+`eq_in_map`+Simple 塌缩三段在 W1b 已落成一件。
5. ②的收口：同一③后两边 `rev` 消去（`congr 1`）。

**偏离/减免**：HOL 两件合计 247 行里的重复前段（约 60 行
`marked_list`/`ztrans`/`pplhulj`/`uniq_betwn` 与 30 行
`dart_of_card_node`/`count_node_face`/`node_nondegenerate` 链）在 Lean 侧
分别由 W1b 语境五步与 `FST_N_LIST_POWER` 承担，故实做 193 行含头注。

## AQ8W2e-2 纪律自查

- 禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；正文零声明级使用。
- comment-depth 实测 **max 1 / 末 0**；193 行；零 `def`；零陈述改动。
- `ps` 起编前 **0 并发**；单文件 `nice -n 19 lake env lean`；clean-root 复跑
  **4.01 s** 同结果。
- 主仓 tracked **0** 改动；`git apply --check` **PASS**（1 file, 193 insertions）。

## AQ8W2e-3 patch / 复跑

```sh
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/aq8-rev/patch_aq8w2e.diff   # PASS（实测）
git apply ~/c17_backup/lane_snapshots/aq8-rev/patch_aq8w2e.diff

cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
nice -n 19 lake env lean -R /tmp/aq8-rev \
  -o /tmp/aq8-rev/build/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bE.olean \
  /tmp/aq8-rev/Kepler/Text/TameSpine/JcajyduAqLeaf8W2bE.lean
# 期望 RC=0；两条探针 ⊆ 标准三
```

## AQ8W2e-4 UNRESOLVED

**无阻塞项**。按令未做 between 窗口特化（`aq8w2d_hHBetwn` 类），留 W3 按真实
消费再开；`hun`/`hne` 保持 HOL 原假设，未新增槽。

---

# 波 3a（W3 拆分首波）：snd 巨头上游闭环 + 通用引擎

> 状态：**完成（按令先报后做；W3 单波 827 HOL > 450 已拆分）**。
> 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3.lean` **130 行**，
> 岛编译 **RC=0**，2/2 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3.diff` 在当前 HEAD `f19bf8d9` 上 `git apply --check` **PASS**
> （1 file, 130 insertions；`logs/apply_check_aq8w3.log`）。主仓 tracked 零改动
> （`git diff` 空；期间 `git status` 出现的一条 `??` 属其他车道 AQ4 W2 的未跟踪
> 新文件，非本车道）。

## AQ8W3a-0 件目 × axioms（逐字，`logs/compile_aq8w3a.log`）

| # | 件 | HOL 锚 | axioms（逐字） |
|---|---|---|---|
| ① | `aq8w3_betwnNotInFstRtrans` | AQ1.hl:1316（23） | `'Kepler.Text.TameSpine.aq8w3_betwnNotInFstRtrans' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3_yNextNeFListEList` | AQ8.hl:924-943（20） | `'Kepler.Text.TameSpine.aq8w3_yNextNeFListEList' depends on axioms: [propext, Classical.choice, Quot.sound]` |

零 `sorryAx`、零新公理、零新定义。

- ① `… (hm : MarkedListSpineFull hL N r x) (hf : ¬finalListSpine L r)
  {d} (hd : d ∈ between (findFaceDarts L x) (lYSpine L r x) (lZSpine L N r x)) :
  d.1 ∉ r.map Prod.fst` —— **W3 依赖普查得出的唯一缺件**；证体 = 面相等
  （`aq10_memFindFaceImpFacesEq`）+ `windowFstNotMemNFlatten`（Split1D:87 =
  HOL `betwn_not_in_fst_flatten`）+ `MEM r N`（`hm.1.2.2.1`）推一层。
- ② `nextEl (findFaceDarts L (lYSpine L r x)) (lYSpine L r x)
  ≠ fList L (eList (lYSpine L r x))` —— 巨头的「y 非新面末元」引擎
  （`next_el f y = f_list L y` 定义式 + `fListInjDarts` + `isRestrictedEListNondeg`）。

## AQ8W3a-1 **W3 开工报告（件目 / 目标形 / 估行 / 拆分）**

### 件目与目标形

W3 = **单件** `uniq_snd_split_normal_parts`（HOL AQ8.hl:530-1356，**827 行**），Lean 目标形：

```lean
(coreSpine L (splitNormalListSpine L r (findFaceDarts L (lYSpine L r x))
  (lYSpine L r x) (prevEl r (lZSpine L N r x))).2).Nodup
```

语境槽：`hL : GoodList L`、`hgn : GoodListNodesTl L hL`、`hm : MarkedListSpineFull hL N r x`、
`hf : ¬finalListSpine L r`；另需 **`h1..h5 : aq1Concl…aq5Concl`**（塔接口槽——
巨头 8 处消费 `AQ_normal_list`，Lean 对应件 `aqs_aqNormalList`（W1a:113）以
五槽条件形在库；**不新增数学前提**，与 AQ 塔既有接口口径一致）。

展开形（供实现）：`splitNormalListSpine` 的 `.2 = ([z] ++ between r z y ++ [y]) ++ between f y z`
（z = `lZSpine L N r x`、y = `lYSpine L r x`、f = `findFaceDarts L (lYSpine L r x)`；
`nextEl r (prevEl r z) = z` 由 `nextElPrevElUniq` 折平），
`coreSpine L s = (partsSpine L s).map (fun p => p.head!.1)`。

### 依赖普查（827 行内 27 个 HOL token 逐一核 Lean 库）

**只缺 1 件**（本波已落 ①）。其余全在库、标准三：

| HOL | Lean 载体 |
|---|---|
| `uniq_snd_split_norm` | **`hsndClean`**（JcajyduAqSnd:188） |
| `betwn_not_in_rtrans` | **`betwnNotInRtrans`**（JcajyduAqSnd:136） |
| `indexf_in_rtrans_suc_not_rtrans_new2_v0` | **`indexfInRtransSucNotRtransNew2`**（:117） |
| `AQ_normal_list` | **`aqs_aqNormalList`**（W1a:113，五槽） |
| `parts_uniq_nonnil`/`parts_fst`/`parts_darts`/`parts_flatten`/`parts_cat`/`parts_last_inj`/`uniq_parts`/`next_el_parts_unlast`/`parts_next_unlast`/`normal_list_parts_next_last` | `partsUniqNonnil`/`partsFst`/`partsDarts`/`partsFlatten`/`partsCat`/`partsLastInj`/`uniqParts`/`nextElPartsUnlast`/`partsNextUnlast`/`normalListPartsNextLast` |
| `MEM_HD`/`MEM_LAST`/`MEM_PARTS_IMP`/`parts_mem_exists` | `memHd`/`memLast`/`memPartsImp`/`partsMemExists` |
| `uniq_imp_inj`/`uniq_map`/`uniq_sublist_unique` | `uniqImpInj`/`List.nodup_map_iff_inj_on`/`uniqSublistUnique` |
| `uniq_append_betwn`/`uniq_betwn`/`next_cat_betwn_same`/`next_el_cat1`/`next_el_cat_last1`/`betwn_mem`/`HD_BETWN2`/`mem_imp_not_nil` | `uniqAppendBetwn`/`uniqBetwn`/`nextCatBetwnSame`/`nextElCat1`/`nextElCatLast1`/`betwnMem`/`hdBetwn`/`memImpNotNil` |
| `F_LIST_INJ`/`is_restricted_e_list_nondeg`/`good_list_e_list`/`uniq_find_face`/`mem_find_face_imp_faces_eq`/`f_list_power_next_el`/`Seq2.next_prev_id` | `fListInjDarts`/`isRestrictedEListNondeg`/`goodListEList`/`findFaceDarts_nodup`/`aq10_memFindFaceImpFacesEq`/`fListPowerNextEl`/`nextElPrevElUniq` |
| `last_parts_y_not_cat`/`snd_mem_rtran1`/`uniq_flatten_uniq`/`PPLHULJ_v0`/`marked_list_of_dart`/`mem_ytrans_list_of_darts_v0` | `lastPartsYNotCat`/`sndMemRtran1`/`uniqFlattenUniq`/`pplhuljV0`/`markedListOfDart`/`memYtransListOfDarts` |
| y/r/z 三族 v0 | `ytransMemRtrans`/`zMemRtransClean`/`hyneSupply` |
| `betwn_not_in_fst_rtrans` | **本波 ①**（唯一新落） |

### 估行与拆分（W3 单波 >450 ⇒ 拆）

HOL 827 × ~1.5 ⇒ **约 1,250–1,650 Lean / 3–4 子波**。证据：827 行内有 **20 个
inline `GSUBGOAL_THEN`**，且**两块几乎同形**（CASE 1 = `betwn (findFace L y) y z = []`
支；CASE 2 = 非空支，重新走一遍同一套引擎），末尾用 `Seq.cat_uniq` + 本车道
**W2bE 已落**的 `aq8w2e_uniqFstBetwnRevParts`/`aq8w2e_eqFstBetwnRevParts` 总装。

| 子波 | 范围 | 估 Lean |
|---|---|---|
| **W3a**（本波）✔ | 上游闭环 2 件（43 HOL） | 130（实做，含头注） |
| W3b-i | CASE 1 引擎一：`MEM d (MAP (FST∘HD) (parts L s)) ⇒ MEM d (MAP (FST∘HD) (parts L r))`（GSUBGOAL#1，#3 提 finer part） | 220–300 |
| W3b-ii | CASE 1 引擎二：`uniq (MAP LAST (parts L s))`（#4，`partsLastInj`）+ 面内 `(FST∘HD)` 单射（#8）+ 收口 | 230–320 |
| W3c | CASE 2 块（同形） | 350–450 |
| W3d | 总装（`cat_uniq` + W2bE 两件） | 120–180 |

⇒ **建议下一波放行 W3b-i**（可独立闭环：它是纯 parts/窗口引理，不触巨头收口）。

## AQ8W3a-2 W4 / W5 排期（对表）

- **W4** = `uniq_fst_split_normal_parts`（AQ8.hl:2382-3340，**959 HOL**）⇒ 估
  **1,440–1,900 Lean / 3–4 波**。依赖与 W3 **同一集合**（普查：`last_parts_z1_not_cat`
  = `aq8w2a_lastPartsZ1NotCat`（W2aB:177）✓、`fst_mem_rtran1` =
  `aq8w2b_fstMemRtran1`（W2b:73）✓、`betwn_not_in_fst_rtrans` = 本波 ① ✓）；
  ⇒ W4 可与 W3 并行，零新上游。
- **W5** = 主证 `AQ8`（68 HOL）⇒ 估 **100–150**：`all uniq (quotientListSpine L
  (ntransSpine L N r x 1))` = 两巨头 + `memReplace`（✓ 在库）+ `quotientListCore`
  （✓ 22 处，在库）+ `MEMf_MAP` 面；零新上游。

## AQ8W3a-3 纪律自查

禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；comment-depth 实测 **max 1 / 末 0**；
**130 行**；起编前 `ps` **0 并发**；clean-root 复跑同结果；
`git diff` 空（tracked 零改动）；`git apply --check` **PASS**。

## AQ8W3a-4 UNRESOLVED

- **W3 本体未动笔**（按令先报；拆分表已给，下一波 W3b-i 可放行）。
- 需要编排者裁决一件：**巨头的五槽 `h1..h5 : aq1Concl…aq5Concl`** —— 与 W1a
  `aqs_aqNormalList` 同口径（塔接口槽，非新数学前提）；若改为等 AQ1/AQ4/AQ5 落库后
  再消槽，则 W3 需挂起（当前 aq1/aq4/aq5 尚未无条件形）。

---

# 波 3b-i：snd 巨头 CASE 1 引擎之一（`MEM` 桥）

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3b.lean`
> **125 行**，岛编译 **RC=0**（0 error / 0 warning），2/2 公开件 ⊆ 标准三、
> 零 `sorryAx`。`patch_aq8w3b.diff` 在当前 HEAD `6d641f50` 上
> `git apply --check` **PASS**（1 file, 125 insertions）；主仓 tracked 零改动
> （`git diff` 空、无未跟踪残留）。

## AQ8W3b-0 件目 × axioms（逐字，`logs/compile_aq8w3b.log`）

| # | 件 | HOL 锚 | axioms（逐字） |
|---|---|---|---|
| ① | `aq8w3b_arcSubset` | 巨头前置（弧 ⊆ r） | `'Kepler.Text.TameSpine.aq8w3b_arcSubset' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3b_partsFstHdMemSub` | AQ8.hl:950（GSUBGOAL#1） | `'Kepler.Text.TameSpine.aq8w3b_partsFstHdMemSub' depends on axioms: [propext, Classical.choice, Quot.sound]` |

- ① `… (harc : s = [lZSpine L N r x] ++ between r (lZSpine L N r x) (lYSpine L r x)
  ++ [lYSpine L r x]) : ∀ a ∈ s, a ∈ r`（首尾 `z`/`y`，中段 `betwnMem`）。
- ② `… (h1..h5 : aq1Concl…aq5Concl) … (harc) (hsN : s ∈ ntransSpine L N r x 1) :
  ∀ d, d ∈ (partsSpine L s).map (fun p => p.head!.1) →
       d ∈ (partsSpine L r).map (fun p => p.head!.1)`

## AQ8W3b-1 证明内核（HOL 逐句，零额外数学内容）

`d = (HD p).1`（`p ∈ parts L s`）⇒ `HD p ∈ p`（`partsAllNonnil`）
⇒ `HD p ∈ s`（`memPartsImp`）⇒ `HD p ∈ r`（§0 ①）
⇒ `partsMemExists` 取 `p' ∈ parts L r` 含 `HD p`
⇒ `partsFst` 两次（`x ∈ part ⇒ x.1 = part.head!.1`）给 `(HD p).1 = (HD p').1`
⇒ `d ∈ MAP (FST∘HD) (parts L r)`。

**载体**：`partsFst`（TameList10:442）、`partsDarts`/`partsAllNonnil`/`memPartsImp`/
`partsMemExists`（JcajyduBetwnMap:72）/`normalListUniqNonnil`/`normListUniqNonnil`
+ `aqs_aqNormalList`（W1a:113）。零新上游。

## AQ8W3b-2 五塔接口槽（裁决执行记录）

按编排者 2026-11-09 裁决：**带 `h1..h5 : aq1Concl…aq5Concl`，与 W1a
`aqs_aqNormalList` 同口径**——DIFFERS 已注明「塔接口槽、非新数学前提、塔顶
13 前提 ⇒ 无条件形时消去」。`hun`/`hne` 不在本件（`r.Nodup`/`s ≠ []` 由
`normalListUniqNonnil` 内部导）。

## AQ8W3b-3 偏差与余额（按令的超线回落条款）

编排者令：220–300 超线则先交「`MEM` 桥」一半，提 finer part 留 W3b-i-2。
本波**实做 125 行**（未超线），但仍按该条款只交了一侧：**提 finer part
（GSUBGOAL#3：`∀ u ∈ parts L s, ∃ v ∈ parts L r, u ⊆ v ∧ u.head!.1 = v.head!.1`）
未做**，原因是其「同 node ⇒ 同 part」一步需要「normal_list 的 parts 按 node
互异」型引理（HOL 靠 `parts_uniq_nonnil` + `parts_fst` 隐式收口，Lean 侧
尚未定位到对应公开件），留 W3b-i-2 专攻（估 80–120）。

## AQ8W3b-4 纪律自查

禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；comment-depth **max 1 / 末 0**；
125 行；起编前 `ps` **0 并发**（首次巡检曾见 1 个他车道 lean，等到 0 后重跑，
`logs/compile_aq8w3b.log` 为 0 并发版）；clean-root 复跑同结果；
`git diff` 空；`git apply --check` **PASS**。

## AQ8W3b-5 UNRESOLVED

1. **W3b-i-2**：提 finer part（估 80–120）；卡点 = 「同 node 的两个 dart 在
   normal_list 的同 part」载体（候选：`partsInNode`（TameList10）+
   互异/Disjoint 引理；需一轮侦察）。
2. **W3b-ii**：`uniq (MAP LAST (parts L s))` + 面内 `(FST∘HD)` 单射（估 230–320），
   其 `uniq MAP LAST` 一支材料齐（`partsLastInj` 在库），可独立起。

---

# 波 3b-i-2：GSUBGOAL#3「提 finer part」的可闭环内核 + 缺口机器证据

> 状态：**内核完成 + 几何缺口按 §7 止损登记**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3b2.lean` **152 行**，
> 岛编译 **RC=0**（0 error / 0 warning），2/2 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3b2.diff` 在指定 HEAD `413849f3` 上 `git apply --check` **PASS**
> （1 file, 152 insertions）；主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

## AQ8W3b2-0 件目 × axioms（逐字，`logs/compile_aq8w3b2.log`）

| # | 件 | 内容 | axioms（逐字） |
|---|---|---|---|
| ① | `aqs_partsContiguousRefine` | `r = a ++ s ++ b` + 两 junction 断点 + 非空/无重 ⇒ `∀ u ∈ parts L s, u ∈ parts L r` | `'Kepler.Text.TameSpine.aqs_partsContiguousRefine' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3b2_partsRefineOfSplit` | 同上 ⇒ GSUBGOAL#3 逐字形 `∀ u ∈ parts L s, ∃ v ∈ parts L r, u ⊆ v ∧ (HD u).1 = (HD v).1`（取 `v := u`） | `'Kepler.Text.TameSpine.aq8w3b2_partsRefineOfSplit' depends on axioms: [propext, Classical.choice, Quot.sound]` |

零 `sorryAx`、零新公理、零新 `def`、**零 condition 槽**（不新增任何前提——
本件是纯结构引理）。私件 2 条（`getLast!_append`/`getLast!Mem`）。

证明内核：`partsCat`（TameList9:1030）两次
（`parts r = parts a ++ parts (s++b)`、`parts (s++b) = parts s ++ parts b`），
桥件 `nextEl (s++b) s.getLast! = nextEl r s.getLast!`（`nextElCat2` + 断点/无重），
故 **s 的每个 part 本身就是 r 的 part**（比 HOL 的「∃v 含 u」更强）。

## AQ8W3b2-1 侦察结论（15 分钟小侦察；机器证据 `logs/probe_w3b2.log`，73 行 / 0 error）

- `partsInNode`（TameList10:392）：`x ∈ p ⇒ x ∈ node p.head!`；
  `partsNodeInversePower`（:341）：part 内从 `x` 起 = `nodeMap.symm` 幂序列。
  **两者不是本步工具**：它们给「part 内同 node」，而 GSUBGOAL#3 需要的是
  **段内 part 细化**（几何），与 node 无关。⇒ 侦察判定：不硬用。
- 真正的工具链 = `partsCat`（断点处 parts 分裂）×2 + 几何分解；
  `betwnTakeDrop`（TameList3:986，`between` 的 take/drop 形）与
  `betwnRot`（JcajyduBetwnRot:179，旋转下 between 不变）是几何分解的候选载体
  （已 `#check` 入日志）。
- 断点侧：`nextRNotEqF`（Split1C:50）只到 **非 e 形**
  `nextEl r y ≠ fList L y`；本步需要 **e 形**
  `nextEl r y ≠ fList L (eList y)`（断点谓词本义）——**库内无**，见 §3。

## AQ8W3b2-2 与 W3b-ii 的依赖关系

- **W3b-ii 可直接消费本波 ②**：其 `uniq (MAP LAST (parts L s))` 一支只需
  `partsLastInj`（在库）；而 `(FST∘HD)` 面内单射一支若走「u 与 v 同 part」路线，
  本波 ①/② 给出 `parts L s ⊆ parts L r` ⇒ `partsFst` 在 r 侧直接可用，
  省掉「同 node ⇒ 同 part」的整条论证。
- 本波**不欠** W3b-ii 任何槽：①②均无 condition 槽，签名只含结构假设。

## AQ8W3b2-3 缺口清单（几何分解，下一波；估 60–100 行）

目标（从 `between` 结构到 ①② 的前件）：

```
∃ a b, r = a ++ s ++ b   （s = [z] ++ between r z y ++ [y]，r 为线性表）
hbrk1 : nextEl r a.getLast! ≠ fList L (eList a.getLast!)   （z 的前驱处断点）
hbrk2 : nextEl r s.getLast! ≠ fList L (eList s.getLast!)   （y 处断点 = 新件）
```

- `∃ a b, r = a ++ s ++ b`：候选 `betwnTakeDrop`（`between` = drop/take 切片）
  + `List.take_append_drop` 组装；若 z 在 y 之后（环回），需 `betwnRot`
  先旋转（HOL 侧靠 `betwn` 的对称性隐式处理）。
- `hbrk2`（y 处断点）：**新件**，估 15–25；思路：设
  `nextEl r y = fList L (eList y)`，经 `fListInjDarts` 类注入性/`loopListSpine`
  与该位置的 indexed 结构导出矛盾（HOL 的 `parts_uniq_nonnil` 收口同理，
  需按 `nextEl r y` 的两种 loop 分支分情况）。
- `hbrk1`（z 前驱处断点）：由 `prevRNotEqF`（Split1C:100，
  `fList L (prevEl r z) ≠ z`）+ `nextElPrevElUniq` 导出
  `nextEl r (prevEl r z) ≠ fList L (eList (prevEl r z))` 需再一步
  （fList 注入性），估 15–25。
- 上述三件齐后，GSUBGOAL#3 **无条件闭合**（本波 ②一行代入）。

## AQ8W3b2-4 纪律自查

禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；comment-depth **max 1 / 末 0**；
152 行；起编前 `ps` 若见他车道在跑即等 0 后起编（`logs/compile_aq8w3b2.log` 为
0 并发版）；clean-root 复跑同结果；`git diff` 空；`git apply --check` **PASS**。

## AQ8W3b2-5 UNRESOLVED

1. 上述 §3 的几何三件（`∃a b` 分解 / `hbrk1` / `hbrk2`）——**W3b-i-2 的无条件形**
   依赖它们；本波按 §7「不许硬凑」只交可闭环内核 + 缺口清单，未以条件槽伪装。
2. 若编排者接受「先按连续段形消费」，则 W3b-ii 可直接用 ②（签名只含
   `hsplit`/两断点，几何三件由 W3b-ii 侧就地供）。

---

# 波 3b-ii：snd 巨头 CASE 1 引擎之二（LAST 单射表 + 面内 (FST∘HD) 单射）

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3c.lean`
> **149 行**（≤450，未拆 W3b-ii-a/b），岛编译 **RC=0**（0 error / 0 warning），
> 2/2 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3c.diff` `git apply --check` **PASS**（实测于 HEAD `4eccd936`；
> 派单指定 `e4228562`，其间他车道再推两次；新文件对任意 HEAD 均 PASS：
> 1 file, 149 insertions）；主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

## AQ8W3c-0 件目 × axioms（逐字，`logs/compile_aq8w3c.log`）

| # | 件 | HOL 锚 | axioms（逐字） |
|---|---|---|---|
| ① | `aq8w3c_uniqLastParts` | GSUBGOAL#4（AQ8.hl:1050 附近） | `'Kepler.Text.TameSpine.aq8w3c_uniqLastParts' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3c_fstHdInjParts` | GSUBGOAL#8（AQ8.hl:1190 附近） | `'Kepler.Text.TameSpine.aq8w3c_fstHdInjParts' depends on axioms: [propext, Classical.choice, Quot.sound]` |

零 `sorryAx`、零新公理、零新 `def`。

- ① `… (h1..h5 : aq1Concl…aq5Concl) … (hsN : s ∈ ntransSpine L N r x 1) :
  ((partsSpine L s).map (fun p => p.getLast!)).Nodup`
- ② 同前件 + `(hsface : ∀ a ∈ s, a ∈ findFaceDarts L x)` :
  `∀ u ∈ partsSpine L s, ∀ v ∈ partsSpine L s, (u.head!).1 = (v.head!).1 → u = v`

## AQ8W3c-1 依赖对表（先报，全部在库、标准三）

| HOL | Lean 载体（确切断言/前提） |
|---|---|
| `parts_last_inj` | `partsLastInj`（TameList11:171）：`normal_list L N → r ∈ N → p,p' ∈ parts L r → p.getLast! = p'.getLast! → p = p'`（只吃 LAST 相等，无需 FST） |
| `uniq_parts` | `uniqParts`（TameList10:541）：`r.Nodup → r ≠ [] → (parts L r).Nodup` |
| `uniq_map` | `List.nodup_map_iff_inj_on`（源表 Nodup 前提 = 上件） |
| `MEM_hypermap_of_list_node` | `memHypermapOfListNode`（TameList7:243）：`y ∈ node x ↔ x.1 = y.1 ∧ y ∈ darts` |
| `mem_find_face_imp_faces_eq` | `aq10_memFindFaceImpFacesEq`（同面） |
| `face_of_list` | `faceTableSubset`（TameCorrCard:137）：`{y | y ∈ findFaceDarts L d} ⊆ face d` |
| Simple 塌缩 | `simpleHypermapList`（TameList14:244）：`node ∩ face = {d}` |
| `uniq_sublist_unique` | `uniqSublistUnique`（共享元 ⇒ 同 sublist） |

## AQ8W3c-2 与派单指示的偏差（如实报）

派单要求「面内单射一支直接消费 `aqs_partsContiguousRefine`」。**实测不需要**：
② 走「同 node（`memHypermapOfListNode`）+ 同面（`aq10_memFindFaceImpFacesEq`
+ `faceTableSubset`）+ Simple（`simpleHypermapList`）⇒ `HD v = HD u`
⇒ `uniqSublistUnique`（两 part 共享 head ⇒ 同一 part）」，
**「同 node ⇒ 同 part」与连续段细化都被绕开**（比 HOL 少一个几何依赖）。
⇒ `aqs_partsContiguousRefine` 零消费，完整留给 GSUBGOAL#3 的无条件化。

② 唯一新增载体语境槽 `hsface`（显式、DIFFERS 已记账）：AQ8 应用侧 s ⊆ r
且 r 是面 x 的块 ⇒ 可导；**其推导本波未落**，记 UNRESOLVED（估 15–25）。

## AQ8W3c-3 纪律自查

禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；comment-depth **max 1 / 末 0**；
149 行；起编前 `ps` **0 并发**；clean-root 复跑同结果（`logs/compile_aq8w3c.log`）；
`git diff` 空；`git apply --check` **PASS**。

## AQ8W3c-4 UNRESOLVED / 下一步

1. `hsface` 推导（`s ⊆ findFaceDarts L x`）：AQ8 应用侧载体事实，
   候选 `findFaceDarts_eq_of_mem`（TameLp:5065）+ marked_list 的 r-块性质；估 15–25。
2. **W3b 剩余**：GSUBGOAL#3 无条件化（几何三件：`∃a b` 分解 / `hbrk1` / `hbrk2`，
   60–100，见 §AQ8W3b2-3）+ 本波 `hsface`。
3. 之后 W3c（CASE 2 块 + 总装，350–450）→ W4（fst 巨头 959 HOL，1,440–1,900）
   → W5（主证 68 HOL，100–150）。

---

# 波 3d-i：消槽两件的侦察判定（**本波无代码 patch**，§7 止损）

> 状态：**两件均判定「本波不可闭环」**，按 AGENTS §7 与派单「导不出就止损报缺口，
> 不许再造新槽」处理：**不交 patch**（先例：AQ8W2biv-0 无代码交付）。
> 机器证据：`logs/probe_w3d.log`（**69 行 / 0 error**，RC=0；源 `logs/probe_w3d.lean`）。
> 主仓 tracked 零改动（`git diff` 空、无未跟踪残留）；起编前 `ps` 见 1 个他车道
> 进程，等 0 后起编。

## AQ8W3d-0 判定① `hsface`（`∀ a ∈ s, a ∈ findFaceDarts L x`）

- **端点已在库**：`pplhuljV0`（ZIndexf:358）实测输出三合取
  `lYSpine L r x ∈ findFaceDarts L x ∧ lZSpine L N r x ∈ findFaceDarts L x ∧ … ∧
   lZSpine L N r x ∈ findFaceDarts L (lYSpine L r x)`（探针第 5 行逐字）。
  ⇒ 端点无需新件。
- **内点缺口不可本波闭**：`between r z y` 的内在元素是 `r` 的成员；要它们进
  `findFaceDarts L x`，需新载体「**r 是面 x 的块**」`∀ a ∈ r, a ∈ findFaceDarts L x`。
  库内三个候选全部**不适用**（探针逐字）：
  - `findFaceDarts_eq_of_mem`（TameLp:5065）需 `l ∈ L` 且 `d ∈ listPairs l`；
    `r ∈ N` 不是 `L` 的成员（N 的成员是 split 后的块）；
  - `memFListPower`（TameList12:393）只给 `d ∈ listOfDarts L`（dart 集），不给面；
  - `aq10_memFindFaceImpFacesEq` 需要「已在 `findFaceDarts L x` 内」——循环。
- **风险登记（重要）**：`normal_list` 只保证 `r` 是 **loop list**
  （相邻步 = `fList` 或 `fList ∘ eList`）；经 e 步可**跨面**。若 `r` 可跨面，
  则 `hsface` **本身可能为假**（反例构造方向：一条 loop list 从面 x 经 e 步
  进另一面）。⇒ 下一步应先做 15–25 行**判定件**（正例/反例探针）：
  若 `hsface` 假，则 W3c:② 的 `hsface` 槽**必须换成 HOL 原形的弱化版**
  （只需「两 parts 的 head 与中间元在面 f 内」，见 HOL GSUBGOAL#8 的
  `set_of_list f`），不可按现形消槽。

## AQ8W3d-1 判定② GSUBGOAL#3 无条件化（几何三件）

- **线性分解前件在 AQ8 语境下不可满足**：
  `lYSpine L r d = (fList L)^[lMSpine L r d + 1] d`（TameList12:140）、
  `lZSpine L N r d = (fList L)^[lPSpine L N r d + 1] (lYSpine L r d)`（:149）
  ⇒ 在面 x 的 fList 行走序里 **x ≺ y ≺ z**；而 `s = [z] ++ between r z y ++ [y]`
  是「从 z 走到 y」的**闭弧** ⇒ 在 `r` 的线性序里它是 **末尾 ++ 开头**（wrap）。
  ⇒ `∃ a b, r = a ++ s ++ b` **不成立**；
  ⇒ W3b-i-2 的 `aq8w3b2_partsRefineOfSplit` 前件在应用侧**不可满足**
     （该条件形不能作为无条件化的踏脚）。
- `hbrk1`/`hbrk2`（两断点）本身可由 `prevRNotEqF`/`nextRNotEqF` + fList 注入性
  在 15–25 内落（探针已核三件签名），但它们**救不回**分解前件。
- **正确路线二选一**（需编排者裁决）：
  1. **旋转式**：`betwnRot`（JcajyduBetwnRot:179）把 r 旋转成 z 开头，再走
     W3b-i-2 的条件形。**前置判定件**：`partsSpine L` 在旋转下的行为
     （parts 依赖线性首尾 ⇒ **很可能不是旋转不变的**，需 20–30 行判定/修正形）。
  2. **回 HOL 逐 part 论证**：`parts_uniq_nonnil` + `parts_fst` + `parts_flatten`
     路线（HOL 原证就是这条），估 **100–150**，不需要几何分解。

## AQ8W3d-2 建议下一步（派单用）

1. 判定件 A（15–25）：`hsface` 的真值（loop list 跨面反例）+ 若假给出 HOL 弱化形
   （「parts 的 head 在面 f 内」）的可证载体。
2. 判定件 B（20–30）：`partsSpine L` 旋转不变性真值。
3. 依判定结果选 GSUBGOAL#3 路线（旋转式 ~60–100 / HOL 逐 part ~100–150）。
4. 本车道的 `aqs_partsContiguousRefine` / `aq8w3b2_partsRefineOfSplit` 保留在库
   （generic，零成本）；但在 wrap 语境下**不可直接消费**——已在本节记档，
   消费者请先核前件。

## AQ8W3d-3 纪律自查

probe RC=0（69 行 / 0 error）；起编前 `ps` 等 0 并发；主仓 `git diff` 空、
无未跟踪残留；本波**无 patch/no new file**（`patch_aq8w3d.diff` 不存在，符合
「不硬凑」条款）。

---

# 波 3d-ii：判定件 A 定形 + `hsface` 弱化版新定理

> 状态：**完成（判定件 + 弱化版一件）**；**本体（GSUBGOAL#3 无条件化）本波未启**，
> 卡点已压成**唯一命名前提** `hR`（见下），非硬凑。
> 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3d.lean` **74 行**，
> 岛编译 **RC=0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3d.diff` 在指定 HEAD `20fc0f69` 上 `git apply --check` **PASS**
> （1 file, 74 insertions；注意 W3d-i 波为「无 patch 止损」，本文件属本波）。
> 主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

## AQ8W3d2-0 件（axioms 逐字，`logs/compile_aq8w3d.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3d_sSubFaceDarts` | `hxd : x ∈ findFaceDarts L x` → `hR : ∀ a ∈ r, a ∈ face x` → `harc` → **`∀ a ∈ s, a ∈ findFaceDarts L x`** | `'…aq8w3d_sSubFaceDarts' depends on axioms: [propext, Classical.choice, Quot.sound]` |

证明链：`s ⊆ r`（W3b-i `aq8w3b_arcSubset`）⇒ `a ∈ face x`（`hR`）
⇒ `a ∈ findFaceDarts L x`（`memFindFaceDartsOfMemFace`，ZUnlock:61）。
**零新公理、零新 def**。

## AQ8W3d2-1 判定件 A 结论（探针 `logs/probe_w3d2.log`，52 行 / 0 error）

1. `hsface` 的内点部分**等价于**唯一前提
   `hR : ∀ a ∈ r, a ∈ (hypermapOfList L hL).face x`（「r 是面 x 的块」）。
   桥件已核：`memFindFaceDartsOfMemFace`（face → findFaceDarts）、
   `faceMapPowMemFaceDarts`（面轨道 ⊆ 面表）、`dart_in_face`（x 自属）。
2. 端点**零缺口**：`pplhuljV0` / `markedLemmaYzInFace`（TameList18:96）已给
   `l'y`、`l'z` 均在 `findFaceDarts L x`。
3. 已落库的 `aq8w3c_fstHdInjParts`（条件形）**未改**——其条件本身为真，按令保留。
4. **本体卡点（如实交）**：GSUBGOAL#3 的 HOL 逐 part 路线经实测同样归结到
   **同一条 `hR`**：`u ∈ parts L s`、`d = HD u`、`v := 含 d 的 r-part` 时，
   证 `u ⊆ v` 需「`a ∈ u` 与 `d` 同 node 且同在面 x ⇒ `a = d`」（Simple 的
   `node ∩ face = {d}`），其中「同在面 x」正是 `hR`。⇒ `hR` 是
   **GSUBGOAL#3 与 `hsface` 的公共唯一缺口**，落 `hR` 后两者各 ~30 行可闭。

## AQ8W3d2-2 `hR` 的候选路线（下一波，估 40–70）

- 路线 1（块性质）：从 `marked_list` 的 `r ∈ N` + `loopListSpine r` +
  `fLastSpine r` 推 `r ⊆ face x`——需先判定「loop list 是否可跨面」
  （W3d-i 已登记风险：经 e 步可跨面 ⇒ 可能需额外前提或换弱形）。
- 路线 2（换弱形）：把 `hR` 弱化为「两 parts 的 head 与中间元在面 x」，
  但实测在 GSUBGOAL#3 的证明里消费点就是 `a ∈ u` 全元素，无实质减弱。
- 路线 3（HOL 原证复核）：HOL `MRESAL_TAC List_hypermap.face_of_list[`L`;`u`]`
  形提示 HOL 是从「u 的成员是面表成员」取的——若 Lean 侧能从
  `s = SND` 的构成（`[z] ++ betwn r z y ++ [y] ++ betwn f y z`）逐段证
  「在面 f = findFaceDarts L x 内」，则 `hR` 只对 `s` 需要、不对全 `r` 需要
  （更弱、更可行）。**建议下一波先探这条**。

## AQ8W3d2-3 纪律自查

禁词仅头注纪律框 + 探针注释 + `#print axioms` 行；comment-depth **max 1 / 末 0**；
74 行；起编前 `ps` 见 3 个他车道进程，等降至可接受后单文件起编（本车道仅 1 进程）；
clean-root 复跑同结果；`git diff` 空；`git apply --check` **PASS**（HEAD `20fc0f69`）。

## AQ8W3d2-4 UNRESOLVED

1. `hR`（或路线 3 的 `s`-局部版）：GSUBGOAL#3 + `hsface` 的公共唯一缺口（40–70）。
2. GSUBGOAL#3 本体（`hR` 落库后 ~30）；`hsface` 消槽（`hR` 落库后 0，本波 ① 已是消槽形）。
3. 判定件 B（`partsSpine` 旋转不变性）按裁决**跳过**（走 HOL 逐 part 路线）。

---

# 波 3e：路线 3（只证 `s` 分段在面 x）——四段账，③段无条件落库

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3e.lean`
> **107 行**（≤150），岛编译 **RC=0**，2/2 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3e.diff` 在指定 HEAD `7fb37238` 上 `git apply --check` **PASS**
> （1 file, 107 insertions）；主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

## AQ8W3e-0 分段账（逐段判定，先报后落）

`s = SND split` = `[z] ++ between r z y ++ [y] ++ between f y z`
（`z = lZSpine L N r x`、`y = lYSpine L r x`、`f = findFaceDarts L (lYSpine L r x)`）：

| 段 | 判定 | 载体 |
|---|---|---|
| ① `[z]` | **零缺口** | `pplhuljV0 .2.1`（`z ∈ findFaceDarts L x`） |
| ② `[y]` | **零缺口** | `pplhuljV0 .1` |
| ③ `between f y z` | **零缺口（本波落成无条件件 ①）** | `betwnMem` + 面相等 `aq10_memFindFaceImpFacesEq` |
| ④ `between r z y` | **唯一残余段** | 命名前提 `harcF`（r-弧块性质） |

## AQ8W3e-1 件 × axioms（逐字，`logs/compile_aq8w3e.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3e_betwnFaceSubFaceX` | `∀ a ∈ between (findFaceDarts L (l'y)) (l'y) (l'z), a ∈ findFaceDarts L x`（**无条件**） | `'…aq8w3e_betwnFaceSubFaceX' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3e_sSubFaceDartsOfArc` | SND 四段形 + `harcF`（④ 段）⇒ `∀ a ∈ s, a ∈ findFaceDarts L x` | `'…aq8w3e_sSubFaceDartsOfArc' depends on axioms: [propext, Classical.choice, Quot.sound]` |

零新公理、零新 `def`；禁词仅头注纪律框 + 探针行；comment-depth **max 1 / 末 0**；
起编前 `ps` **0 并发**；clean-root 复跑同结果。

## AQ8W3e-2 精确缺口（唯一的，已命名，未偷塞新槽）

- **④ 段 `between r z y`**：需「r 的这条弧在面 x 内」。这是 `hR`
  （`∀ a ∈ r, a ∈ face x`）的**严格弱化**（只对一条弧、且只需
  `findFaceDarts` 形）。消费点：`aq8w3e_sSubFaceDartsOfArc` 的 `harcF`。
- 与 W3d-ii 结论合并后的消槽账：
  - `hsface`（`aq8w3d_sSubFaceDarts` 的 `hR` 槽）可**换成**本波 ② 的
    `harcF`（一行代入）——已在 DELIVERY 记明，未改已落库件。
  - GSUBGOAL#3 的消费点亦是 `a ∈ u ⇒ a ∈ s` 全元素，故同样只需 `s`-版
    ⇒ **`harcF` 落库后，`hsface` 与 GSUBGOAL#3 一起消槽**（估 30 + 30）。

## AQ8W3e-3 下一波建议（`harcF`，估 20–40）

候选（按性价比）：
1. 由 `lZSpine`/`lYSpine` 的 fList 幂定义（TameList12:140/149）：
   `z = f^{p+1} y` ⇒ 从 `y` 沿 f 走到 `z` 的整条**面轨道**在
   `findFaceDarts L x` 内（`faceMapPowMemFaceDarts`）；若 `between r z y`
   能被证明等于该轨道的一段（`betwnTakeDrop` 方向），即闭合。
2. 若 `between r z y` 与面轨道无关（r 的线性序与面序相符），需 r-块性质
   （退回 `hR`，不可取）。

## AQ8W3e-4 UNRESOLVED

1. `harcF`（④ 段，20–40；候选见 §3）。
2. 其后：`hsface` 一行换槽（0）+ GSUBGOAL#3 本体（~30）。
3. 剩余 W3 排期不变：CASE 2 块 + 总装（W3c，350–450）→ W4（959 HOL）→ W5。

---

# 波 3f：`harcF` 的「轨道一段」路线 —— **不对齐，止损**（无 patch）

> 状态：**路线 1 经机器核对不对齐，按派单第 3 条止损**，不退回 r-块性质硬凑。
> **本波无代码 patch**（先例：AQ8W2biv-0 / W3d-i）。机器证据
> `logs/probe_w3f.log`（**54 行 / 0 error**，RC=0；源 `logs/probe_w3f.lean`）。
> 主仓 tracked 零改动（`git diff` 空、无未跟踪残留）；起编前 `ps` 0 并发。

## AQ8W3f-0 精确不对齐点（三条，逐条机器核对）

1. **切片对象错位**：`between` 的定义（Graphs/ListAux:27）是 `splitAt` 切片；
   `betwnTakeDrop`（TameList3:986）右侧逐字为
   `(f.drop (idxOf u + 1)).take (…)` / `f.drop (…) ++ f.take (…)`
   —— **切片的是 `r` 本身**，不是面轨道。
   ⇒ 「`between r z y` = 面轨道一段」等价于「r 的线性序在该段与 f 序一致」
   = r 是面 x 的块 = `hR`：**等价而非弱化**（弱化目标落空）。
2. **方向硬点**：`idxOf z > idxOf y` 时 `between` 走 **wrap 分支**
   （`r.drop (idxOf z + 1) ++ r.take (idxOf y)`）；面轨道段是**连续**的，
   二者不可能相等（除非 r 的面序环绕 r 本身，仍是同一问题）。
3. **端点不对齐**：`z = f^{p+1} y`（TameList12:149）只给「z 在 y 的轨道前方」，
   而 `between r z y` 的端点是 `idxOf` 决定的 r 切片端点，与 f 步数无关
   —— 无法由 ①② 之外的第三式补偿。

## AQ8W3f-1 可闭半边（已在库，无需新件）

「轨道整段在面 x 内」这一半**无需新件**：
`fList` 幂 ↔ 面表 `nextEl` 幂（`fListPowEqNextElPow`，ZIndexf:109）+
迭代不出表（`memNextElIterate`，TameList3/MoreLemma2Island1）+ 面相等；
等价载体 `faceMapPowMemFaceDarts`（ZUnlock:34）也已核。
（本波曾尝试落成一件 `aq8w3f_*`，因该载体不在本命名空间可见而放弃——
它不构成缺口，不值得为命名空间桥再造一件。）

## AQ8W3f-2 两行消槽指引（`harcF` 落库时照此更新）

1. `aq8w3d_sSubFaceDarts`（W3d-ii）的 `hR` 槽 → 一行代入
   `harcF`（③ 段已由 `aq8w3e_betwnFaceSubFaceX` 无条件件覆盖，
   ① ② 段由 `pplhuljV0` 覆盖）。
2. GSUBGOAL#3 的消费点（`a ∈ u ⇒ a ∈ s` 全元素）同理只需 `s`-版：
   把 `harcF` 传给 `aq8w3e_sSubFaceDartsOfArc`，再走 W3d-ii 的
   `hR → a ∈ face x → findFaceDarts` 链即可（不需全 `r` 的 `hR`）。

## AQ8W3f-3 建议下一步（`harcF` 真解法，供派单）

- **路线 A（推荐）**：`harcF` 只对 `s` 需要 ⇒ 在 **CASE 1 语境**下
  直接证 `parts L s` 的元素 face，而不必过 `between r z y`：
  用 `s = SND ∈ ntrans` + 新 N 的 `normal_list` 的 **node 闭包/loop 性质**
  直接在 ntrans 侧立论（HOL 的 GSUBGOAL#8 也是从 `s` 侧走 `face_of_list`）。
- **路线 B**：把 `harcF` 换成「r 的这条弧的元素 = 某个 f 幂」（
  `betwnTakeDrop` + idxOf 算术 + `f` 序对齐），需要**新前提**「r 在该段 f 序」，
  与 `hR` 同级 ⇒ 不推荐。
- 无论 A/B，**先做 15 行判定件**：`ntrans` 的 `normal_list` 是否给
  「`s` 的成员同面」的直接载体（`hgn`/node 闭包方向）。

## AQ8W3f-4 UNRESOLVED

1. `harcF`（20–40 → 现判 40–70，需先做 §3 的判定件）。
2. 其后：`hsface` 消槽（一行）+ GSUBGOAL#3 本体（~30）。
3. W3 余量不变：CASE 2 + 总装（W3c）→ W4 → W5。

---

# 波 3g：路线 A 判定件 —— **否定**（库内无「单面子弧」载体），精确缺口定形

> 状态：**判定件完成，答案否定；按派单不落体、不绕回路线 B**。**无代码 patch**。
> 机器证据 `logs/probe_w3g.log`（**43 行 / 0 error**，RC=0；源 `logs/probe_w3g.lean`）。
> 主仓 tracked 零改动；起编前 `ps` 0 并发。

## AQ8W3g-0 判定件结果（逐条，机器证据）

1. **`NormalListSpine` 五合取不含「成员单面」**：`N.flatten.Nodup` /
   `∀ s ∈ N, s ≠ []` / `fLastSpine` / `loopListSpine` / node 闭包
   （探针第 1–5 行）。
2. **`loop_list` 步允许换面**：`oneStepListSpine x y := y = fList L x ∨ y = fList L (eList x)`
   （TameList5:110）；`eList` 是**边反向**，一般换到相邻面
   ⇒ 单面性**不可**从 `normal_list` 取。
3. **`ContourListSpine`（HOL `contour_list`，旗合取首项）同样不提供**：
   定义 = dart 成员 + `∀ i, oneStepListSpine L s[i]! s[i+1]!`
   （TameList8:858）——**同一个允许 e 步的谓词**。⇒「contour = 单面」也不成立。
4. HOL GSUBGOAL#8 的 `face_of_list` 在 Lean 侧的对应是 `dart_in_face`
   （`d ∈ findFaceDarts L d ↔ d ∈ darts`，TameLp:5019）与
   `faceTableSubset`（面表 ⊆ face 轨道）——**都需先知道「元素在该面表内」**，
   正是缺口本身，不构成载体。

## AQ8W3g-1 精确缺口形状（定形，供下一波/编排者裁决）

```lean
/-- 「N 的成员是 L 某面的子弧」：本缺口的最小陈述形。 -/
def ChunkFace (L : fgraph ℕ) (N : List (List (ℕ × ℕ))) : Prop :=
  ∀ r ∈ N, ∃ d ∈ listOfDarts L, ∀ a ∈ r, findFaceDarts L a = findFaceDarts L d
```

- **不是** `NormalListSpine` 的推论（§0 第 1–3 条）。
- 它是 **AQ 塔 split 过程的不变量**：`N` 的每个成员都由切分某个 `L` 面得到
  （HOL 侧由 `marked/flag` 结构与 `face_of_list` 显式成员假设绕开，未成独立引理）。
- 落 `ChunkFace`（对新 N 或对旧 N）后：
  `harcF`（`between r z y` ⊆ 面 x）**一行**（`harcF := fun a ha => (ChunkFace …) a (betwnMem ha)`）；
  `hsface` 随后一行换槽；GSUBGOAL#3 消费点同 `s`-版 ⇒ **三处一起消槽**。

## AQ8W3g-2 两条可选路线（需裁决，估行）

1. **槽化 `ChunkFace`**（0 行）：把它作为 AQ8 巨头的显式载体语境槽（与
   `hsface` 同级），DIFFERS 记账「split 过程不变量，塔侧可导」。**最省、最诚实**。
2. **落 `ChunkFace` 的塔侧归纳**（估 100–150）：对 `transformListSpine` 的迭代
   归纳（`ntrans/rtrans` 的 i 归纳），证「每步 split 产出的两块都是 L 某面的子弧」。
   收益大（AQ8/AQ9 都可能复用），但本波超出派单范围。

## AQ8W3g-3 消槽指引（若 `ChunkFace` 落库，两行照此更新）

1. `aq8w3e_sSubFaceDartsOfArc` 的 `harcF` 槽 →
   `fun a ha => (hchunk r hr) a (betwnMem ha)`（`hchunk : ChunkFace L N`）。
2. `aq8w3d_sSubFaceDarts` 的 `hR` 槽 → 一行代入上面的 `harcF`；
   GSUBGOAL#3 消费点同理（只需 `s`-版）。

## AQ8W3g-4 UNRESOLVED

1. `ChunkFace`（槽化或塔侧归纳）——**当前唯一卡点**，两条路线见 §2。
2. 其后：`harcF`（1 行）+ `hsface` 消槽（1 行）+ GSUBGOAL#3（~30）。
3. W3 余量不变：CASE 2 + 总装（W3c）→ W4 → W5。

---

# 波 3h：`ChunkFace` 塔侧归纳 —— **判定为假，不成立**（无 patch）

> 状态：**判定件完成，结论否定且给出精确反证链**。按派单第 3 条
> 「报精确缺失前提 + 反例判定，不许静默加槽、不许退回槽化」处理：**无 patch**。
> 机器证据 `logs/probe_w3h.log`（**19 行 / 0 error**，RC=0；源 `logs/probe_w3h.lean`）。
> 主仓 tracked 零改动；起编前 `ps` 0 并发。

## AQ8W3h-0 结论：`ChunkFace` 为假（不是「还没证」，是「假」）

反证链（四步，各步载体均机器核对）：

1. `loopListSpine L r`（TameList5:116）给出：对每个 `x ∈ r`，
   `oneStepListSpine L x (nextEl r x)`，即
   `nextEl r x = fList L x ∨ nextEl r x = fList L (eList x)`
   （`oneStepListSpine` 定义，TameList5:110）。
2. `fLastSpine L r`（TameList5:105）**只钉住闭合步**：
   `nextEl r r.getLast! = fList L r.getLast!`——内部步不受约束。
3. `nextRNotEqF`（Split1C:50）：`nextEl r (lYSpine L r x) ≠ fList L (lYSpine L r x)`。
   ⇒ 结合 1：在 `y = lYSpine` 处必然是 **e 步**
   `nextEl r y = fList L (eList y)`。
4. `nextEl_mem_of_mem`（TameLp）：`nextEl r y ∈ r`。
   ⇒ `r` 同时含 `y`（在面 `x`）与 `fList L (eList y)`（在面 `eList y`）。
   `eList` 是边反向，`face (eList y)` 一般是**另一个面**
   （`eList`/`findFaceDarts` 链：面由 dart 决定，反向 dart 换面）。

⇒ 存在 `a ∈ r` 使 `findFaceDarts L a ≠ findFaceDarts L x` ⇒
**`ChunkFace L N` 对带 `marked_list` 的 `N` 为假**。

## AQ8W3h-1 塔侧归纳的两处结构性障碍（如实报）

1. **基例不存在**：AQ8 陈述里 `N` 是**任给**（仅带 `marked_list`），
   没有「初始 `N` = `L` 各面」这一基例；要归纳只能对某个特定初值，
   而 AQ8 的量化起点不是它。
2. **步进会保留反例**：split 的两块 `f1`/`f2` 分别取自 r 的弧与面 f 的弧
   （`splitNormalListSpine` 定义），跨面混合 ⇒ 新成员同样非单面。

## AQ8W3h-2 精确缺失前提（形状）+ 对 AQ8 的影响

- 要让 `harcF` 成立，真正需要的不是 `ChunkFace`，而是**逐段的单面性**：
  `between r z y` 这一整段落在单个面内——但第 3 步已证 y 处就是跨面点，
  故 `between r z y` 若包含 y 的后继就跨面。**结论：`harcF` 的原形不可证**。
- 由此反推：**W3c 的 `hsface` 槽（`∀ a ∈ s, a ∈ findFaceDarts L x`）在
  CASE 1 语境下也是假的**（同一 e 步反例），⇒ W3c ② 的证明**不能**靠
  「全元素在面 x」完成；HOL 的 `set_of_list f` 断言必然是在**更窄的集合**
  上取的（很可能只对某个 part 的 head 或某一段）。
- **建议（需裁决）**：重读 HOL GSUBGOAL#8 的 `set_of_list f` 取值链，
  确定它实际需要的成员集合（本车道的 `hsface` 与 `harcF` 两个全称形都应
  视为**过强**，需按 HOL 原形收窄）。

## AQ8W3h-3 消槽指引（本波不适用；原三条作废）

原计划的三行（`harcF` / `hsface` / GSUBGOAL#3）**全部依赖已证为假的全称形**，
本波正式作废，替换为 §2 的建议：先按 HOL 原形收窄成员集合再谈消槽。
已落库的条件形（`aq8w3c_fstHdInjParts`、`aq8w3e_sSubFaceDartsOfArc`、
`aq8w3d_sSubFaceDarts`）**条件本身仍为真**（它们不承诺条件可满足），保留不动。

## AQ8W3h-4 UNRESOLVED

1. **`harcF`/`hsface` 全称形判定为假**（本波首证）；需按 HOL 原形收窄。
2. 下一波建议：15–25 行「HOL GSUBGOAL#8 的 `set_of_list f` 取值链还原」
   + 收窄后的两条弱形（各 ~20）。
3. W3 余量不变：CASE 2 + 总装（W3c）→ W4 → W5。

---

# 波 3i：HOL `set_of_list f` 取值链还原 + GSUBGOAL#8 **收窄形**落库

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3i.lean`
> **126 行**（≤150），岛编译 **RC=0**、**error 0 / warning 0**（`grep -c` 实测），
> 1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3i.diff` 在指定 HEAD `91e35fb7` 上 `git apply --check` **PASS**
> （1 file, 126 insertions）；主仓 tracked 零改动（`git diff` 空、无未跟踪残留）；
> 起编前 `ps` **0 并发**。

## AQ8W3i-0 逐行对照表（AQ8.hl:509-520 = :2252-2263，两处同形）

| 步 | HOL tactic | 作用 | Lean 对应（本波核对） |
|---|---|---|---|
| 1 | `betwn_mem[\`f\`;\`y\`;\`z\`;\`u\`]` | `MEM u (betwn f y z) ⇒ MEM u f` | `betwnMem`（TameList3:977，`f` implicit） |
| 2 | 同上（`v`） | `MEM v f` | `betwnMem` |
| 3 | `mem_find_face_imp_faces_eq[\`u\`;\`x\`;\`L\`]` | `find_face L u = find_face L x` | `aq10_memFindFaceImpFacesEq hL.1 huF` |
| 4 | 同上（`v`） | 同 | 同 |
| 5 | `MEM_hypermap_of_list_node[\`L\`;\`u\`;\`v\`]` | 同 FST + 同 dart 集 ⇒ `v ∈ node u` | `memHypermapOfListNode hL hgn huD |>.mpr ⟨heq, hvD⟩` |
| 6 | `is_restricted; simple_hypermap` | `node u ∩ face u = {u}` | `simpleHypermapList L hL hgn hunL` |
| 7 | `face_of_list[\`L\`;\`u\`]` | `set_of_list (find_face L u) = face u` | `faceTableSubset hL huD` |
| 8 | `GSUBGOAL v IN node u INTER set_of_list f` | 由步 5（node）+ 步 1/3（`set_of_list f`） | `⟨hnode, hface⟩` |
| 9 | `ASM_REWRITE_TAC[IN_SING]` | `v = u` | `Set.mem_singleton_iff.mp` |

**结论（关键）**：u、v 的**面成员性只来自 f-弧**（步 1+3），
**完全不涉及 r-弧** ⇒ W3d/W3e 的 `hR`/`harcF`（对 r 的全称形，W3h 已证为假）
**不在 HOL 消费点**。收窄方向 = 把「同面」要求限定在 `betwn f y z` 上。

## AQ8W3i-1 件 × axioms（逐字，`logs/compile_aq8w3i.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3i_fstHdInjPartsFaceArc` | `∀ u ∈ parts L (f-弧), ∀ v ∈ parts L (f-弧), (HD u).1 = (HD v).1 → u = v`（f-弧 = `between (findFaceDarts L (l'y)) (l'y) (l'z)`） | `'…aq8w3i_fstHdInjPartsFaceArc' depends on axioms: [propext, Classical.choice, Quot.sound]` |

**零 condition 槽**（无 `h1..h5`、无 `hR`/`harcF`）；面成员性由已落库的
**无条件件** `aq8w3e_betwnFaceSubFaceX`（W3e）供；`arc = []` 支直接 vacuous
（`parts L [] = []` 定义级）。零新公理、零新 `def`。

## AQ8W3i-2 消槽指引（更新版，替代 W3h 作废的三条）

1. **`hsface`（W3c ② 的槽）**：**不需要再消** —— HOL 消费点只取 f-弧；
   若下游仍按「全 `s`」消费，应改用本波 ①＋W3e 的 f-弧组合
   （即把消费点限定在 `between f y z` 的 parts 上）。
2. **`harcF`（W3e ② 的槽）**：同样不在 HOL 消费点；若 W3 主证需要，
   按 §0 表只需 f-弧版本（W3e ① 已无条件在库）。
3. **GSUBGOAL#8**：以本波 ① 替代（收窄形，零槽）。
4. **GSUBGOAL#3**：其 HOL 消费点尚未核对（本波只核了 #8 的两处）；
   建议下一波按同法核对 AQ8.hl 中 #3 的 u/v 来源——若同样来自 f-弧，
   则用 W3b-i 的 `aq8w3b_partsFstHdMemSub`（已落）+ 本波 ① 即可，不必解 r-弧。

## AQ8W3i-3 纪律自查

零禁词（仅头注纪律框 + 探针行：第 38/125/126 行）；comment-depth **max 1 / 末 0**；
126 行；开始编译前 `ps` **0 并发**；clean-root 复跑同结果；真实 warning 计数
**0**（`grep -c warning` = 0）；`git diff` 空；`git apply --check` **PASS**（HEAD `91e35fb7`）。

## AQ8W3i-4 UNRESOLVED

1. GSUBGOAL#3 的 u/v 来源核对（本波只核 #8 两处）——若同为 f-弧则同法收窄。
2. `parts_f_betwn_pure`（`aqs_partsFBetwnPure`，W1b）与 f-弧块的衔接：
   HOL 在本处消费它取 `MAP_o`/`o_DEF`/`HD` 形，Lean 侧形状已核一致
   （`partsSpine L (betwn f y z) = W.map (fun d => [d])`），无不对齐点。
3. W3 余量不变：CASE 2 + 总装（W3c）→ W4 → W5。

---

# 波 3j：GSUBGOAL#3 的 u/v 来源核对 —— **来源不同（r-弧 3 段，非 f-弧）**

> 状态：**核对完成，来源判定与 #8 不同**；按派单第 3 条报精确来源 + 取得方式 +
> 正确收窄形，**无代码 patch**（不造 `hR`/`harcF` 类全称槽）。
> 证据：HOL 原文 `AQ8.hl:670-690` 逐行 + 本车道已核载体（无新 #check 需要；
> 本轮为纯 HOL 阅读，未起编）。
> 主仓 tracked 零改动；起编前 `ps` 无需（未编译）。

## AQ8W3j-0 GSUBGOAL#3 逐行还原（AQ8.hl:670-690）

| 步 | HOL | 含义 |
|---|---|---|
| 0 | `GSUBGOAL_THEN \`!u. MEM u (parts L s) ==> ?v. MEM v (parts L r) /\ (!a. MEM a u ==> MEM a v) /\ FST(HD u) = FST(HD v)\`` | 目标 |
| 1 | `GABBREV_TAC s=(APPEND [z] (APPEND (betwn r z y) [y]))`（同块前段） | **s = r-弧 3 段**（`[z] ++ betwn r z y ++ [y]`），**不含面弧** |
| 2 | `parts_uniq_nonnil[\`L\`;\`(ntrans L N r x 1)\`;\`(APPEND [z] (APPEND (betwn r z y) [y]))\`;\`u\`]` | u ∈ parts L s（s 作 3rd 实参传入）⇒ u 非空、u ⊆ s、`uniq (flatten …)` |
| 3 | `MEM d r` 支：`MEM_APPEND` 分解 s + `betwn_mem` | `d = HD u` ⇒ d ∈ r |
| 4 | `parts_mem_exists[\`d\`;\`L\`;\`r\`]` | ∃ p ∈ parts L r，d ∈ p |
| 5 | `GEXISTS_TAC p`；`ASM_REWRITE_TAC[]`；`REPEAT RESA_TAC` | 取 v := p；余下 containment 与 FST 等式由 asm 重写收口 |

**判定**：
1. u 来自 **r-弧 3 段**的 parts（`parts L s`），v 来自 `parts L r`——
   与 GSUBGOAL#8（f-弧）**来源不同**。
2. **全程不使用面成员性**（无 `betwn_mem`→`f`、无 `mem_find_face_imp_faces_eq`、
   无 `simple_hypermap`）⇒ **W3h 的 e 步反例不适用于 #3**，#3 不是假命题。
3. #3 的数学内容 = **环状子弧的 parts 细化**：
   `s` 是 `r` 的环状子弧 ⇒ `parts L s` 的每件包含于 `parts L r` 的某件，
   且 `FST(HD ·)` 一致（后者 = `parts_fst` 两次，平凡）。

## AQ8W3j-1 正确收窄形 + 路线（估 60–100，供下一波）

```lean
/-- #3 的正确陈述形（零槽；s 为 r 的环状子弧 3 段）。 -/
theorem aq8w3j_partsRefineOfArc ... :
    ∀ u ∈ partsSpine L ([lZSpine L N r x] ++ between r (lZSpine L N r x) (lYSpine L r x)
        ++ [lYSpine L r x]),
      ∃ v ∈ partsSpine L r, (∀ a ∈ u, a ∈ v) ∧ (u.head!).1 = (v.head!).1
```

- 线性分解（`r = a ++ s ++ b`）在 wrap 情形**不可满足**（W3d-i 已证），
  故 **W3b-i-2 的 `aq8w3b2_partsRefineOfSplit` 不能直接用**；
- 正确路线 = **2 片（wrap）分解**：`s = s1 ++ s2`，其中
  `s1 = [z] ++ (z 之后的 r 后缀)`（r 的**后缀**）、`s2 = (y 之前的 r 前缀) ++ [y]`
  （r 的**前缀**）；对 r 在 z 前驱与 y 两处 `partsCat` 切开后，
  后缀的 parts 除首件外、前缀的 parts 除末件外均为 r 的 parts；
  两件的「贴边件」再用 `partsFst` + `uniqSublistUnique` 收口（同 head 即同件）。
- 载体全在库：`betwnTakeDrop`（wrap 分支已给 take/drop 形）、`partsCat`、
  `partsFst`、`uniqSublistUnique`、`partsMemExists`、`partsFlatten`。

## AQ8W3j-2 W3 件目对表（更新，含无件/收窄/替代关系）

| 原 HOL 件 | 现状 | 说明 |
|---|---|---|
| GSUBGOAL#1（MEM 桥，`parts L s → parts L r` 的 FST 表） | **已落** `aq8w3b_partsFstHdMemSub` | 在 W3b-i（条件形）；其无条件化依赖 §#3 同一路线 |
| GSUBGOAL#3（环状细化） | **待落**（本波定形） | 收窄形见 §1；估 60–100；**不需要**面成员性 |
| GSUBGOAL#4（`uniq (MAP LAST …)`） | **已落无条件** `aq8w3c_uniqLastParts` | W3b-ii |
| GSUBGOAL#8（面内 `FST∘HD` 单射） | **已收窄落库** `aq8w3i_fstHdInjPartsFaceArc` | 只用 f-弧；原全称形（`hsface`）已证假、作废 |
| `harcF`（W3e ②槽） | **不在 HOL 消费点** | f-弧版已无条件在库（W3e ①） |
| `hsface`（W3c ②槽） | **不在 HOL 消费点** | 同上；已落条件形保留不动 |
| `hR` / `ChunkFace` | **已证假**（W3h） | 不得再作前提 |

## AQ8W3j-3 纪律自查

本波纯 HOL 阅读 + 判定，**未起编**（无 Lean 文件/无 patch）：禁词零、
comment-depth 不适用（DELIVERY 文本）、主仓 tracked 零改动（`git diff` 空）、
`git status` 无未跟踪残留。真实 error/warning 计数：**0/0**（无编译）。

## AQ8W3j-4 UNRESOLVED

1. `aq8w3j_partsRefineOfArc`（环状细化，2 片路线，60–100）——GSUBGOAL#3 本体。
2. 其后 GSUBGOAL#1 无条件化（同路线，~20）。
3. W3 余量：CASE 2 块 + 总装（W3c，350–450）→ W4（959 HOL）→ W5。

---

# 波 3k：#3（环状细化）的 FST 半边落库 + containment 缺口定形

> 状态：**FST 半边完成（零槽）**；containment 半边按 §7 报缺口（估 60–100），不硬凑。
> 新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3k.lean` **95 行**（≤180），
> 岛编译 **RC=0**、真实计数 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3k.diff` 在指定 HEAD `80cf6bed` 上 `git apply --check` **PASS**
> （1 file, 95 insertions）；主仓 tracked 零改动；起编前 `ps` **0 并发**。

## AQ8W3k-0 件 × axioms（逐字，`logs/compile_aq8w3k.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3k_partRefineFst` | `∀ u ∈ parts L ([z] ++ betwn r z y ++ [y]), ∃ v ∈ parts L r, (HD u).1 = (HD v).1` | `'…aq8w3k_partRefineFst' depends on axioms: [propext, Classical.choice, Quot.sound]` |

**零槽**（只吃 `hm`/`hf`）：弧的 Nodup/非空由 `r.Nodup` + 端点就地供
（`uniqAppendBetwn hrnd hz hy hzyd` 一行给整条 3 段的 Nodup——
比预想更省，W3b 时代的 `harcF` 式前提完全不需要）。
证明：`HD u ∈ u ⊆ 弧 ⊆ r` ⇒ `partsMemExists` 取 `v ∋ HD u`
⇒ `partsFst`（r 侧）直接给 `(HD u).1 = v.head!.1`（左端 rfl）。

## AQ8W3k-1 containment 半边：精确缺口（估 60–100）

要证 `∀ a ∈ u, a ∈ v`。三个已落件都不够：
- `aqs_partsContiguousRefine` 需两处 junction 断点（wrap 情形不可得，W3d-i）；
- `partsCat` 同需断点前提；
- 「同 node ⇒ 同 part」**已证假**（W3h 的 e 步反例）。

**需要的引理（新，精确形）**：

```lean
/-- 子弧的 parts 被整体 parts 包含：s 是 r 的连续/环状子段。 -/
theorem partsSubArcRefine (hnd : r.Nodup) (f : List (ℕ × ℕ))
    (hmem : ∀ a ∈ s, a ∈ r) (hlen : s.length ≤ r.length) :
    ∀ u ∈ partsSpine L s, ∃ v ∈ partsSpine L r, ∀ a ∈ u, a ∈ v
```

证明路线 = **分区边界归纳**：对 `partitionIntoAtom0` 逆序扫描归纳，
证「相邻无断点的一段不跨 part」——这正是 `partsCat` 的逆向形式。
估 60–100。**本波不硬凑**（W3f 教训：路线不对齐即止损）。

## AQ8W3k-2 W3 件目对表（更新）

| 件 | 状态 | 备注 |
|---|---|---|
| GSUBGOAL#1（MEM 桥） | **已落条件形** `aq8w3b_partsFstHdMemSub`；其 FST 侧已由本波 ① 覆盖 | `hsN` 槽可去（① 零槽） |
| GSUBGOAL#3 FST 半边 | **已落零槽** `aq8w3k_partRefineFst` | 本波 |
| GSUBGOAL#3 containment | **待落** `partsSubArcRefine`（60–100） | §1 定形 |
| GSUBGOAL#4 | **已落无条件** `aq8w3c_uniqLastParts` | W3b-ii |
| GSUBGOAL#8 | **已收窄落库** `aq8w3i_fstHdInjPartsFaceArc`（零槽） | W3i |
| `harcF`/`hsface`/`hR`/`ChunkFace` | **假或不在消费点**，全部作废 | W3h/W3i/W3j |

## AQ8W3k-3 W3c 总装所需件清单（明确）

1. `parts L g = prt`：**已无条件**（`aq8w2d_partsRevFBetwnPure`，W2bD）。
2. `uniq (MAP LAST (parts L s))`：**已无条件**（`aq8w3c_uniqLastParts`）。
3. `parts L s` 的 `(FST∘HD)` 单射：f-弧版**已落**（`aq8w3i_fstHdInjPartsFaceArc`）；
   s-版若要保留，需 `partsSubArcRefine` + 本波 ①。
4. `MAP (FST∘HD) (parts L s) → MAP (FST∘HD) (parts L r)`：
   FST 版**已落**（本波 ① 逐点代入）；MEM 版条件形在库。
5. **余下唯一硬件**：`partsSubArcRefine`（containment，60–100）。

## AQ8W3k-4 纪律自查

禁词仅头注纪律框 + 探针行（第 28/94/95 行）；comment-depth **max 1 / 末 0**；
95 行；真实 error/warning = **0/0**；起编前 `ps` 0 并发；clean-root 复跑同结果；
`git diff` 空；apply-check **PASS**（HEAD `80cf6bed`）。

## AQ8W3k-5 UNRESOLVED

1. `partsSubArcRefine`（§1，60–100）——#3 containment 本体、以及 #1 无条件化的最后一环。
2. 之后 W3c（CASE 2 块 + 总装，350–450）→ W4（959 HOL）→ W5。

---

# 波 3l：GSUBGOAL#1 **无条件化**（零槽）——W3c 5 件全齐

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3l.lean`
> **68 行**（≤180），岛编译 **RC=0**、真实计数 **error 0 / warning 0**，
> 1/1 公开件 ⊆ 标准三、零 `sorryAx`。`patch_aq8w3l.diff` 在指定 HEAD
> `64868176` 上 `git apply --check` **PASS**（1 file, 68 insertions）；
> 主仓 tracked 零改动；起编前 `ps` 见 2 个他车道进程，本车道仅 1 进程。

## AQ8W3l-0 关键发现：`partsSubArcRefine`（containment）对 #1 **非必需**

GSUBGOAL#1 只需 **FST-of-head 的成员性**：
`MEM d (MAP (FST∘HD) (parts L s)) ⇒ MEM d (MAP (FST∘HD) (parts L r))`。
W3k 的 `aq8w3k_partRefineFst` 已给**逐点相等** `(HD u).1 = (HD v).1`
（`v ∈ parts L r`）⇒ 直接代入即得成员性，**不需要** `u ⊆ v`。
⇒ 原计划 60–100 的 `partsSubArcRefine` **本波不需要**（作 W3c 的备用件，
若 CASE 2 或总装显式消费 containment 再开）。

## AQ8W3l-1 件 × axioms（逐字，`logs/compile_aq8w3l.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3l_partsFstHdMemSubUncond` | `∀ d, d ∈ MAP (FST∘HD) (parts L ([z]++betwn r z y++[y])) → d ∈ MAP (FST∘HD) (parts L r)` | `'…aq8w3l_partsFstHdMemSubUncond' depends on axioms: [propext, Classical.choice, Quot.sound]` |

**零槽**（只吃 `hm`/`hf`）；是 W3b-i 条件形（`aq8w3b_partsFstHdMemSub`，带
`hsN` + `h1..h5`）的**零槽强化**，后者保留不动。

## AQ8W3l-2 W3c 总装最终件清单（**5/5 无条件**）

| # | 件 | 状态 |
|---|---|---|
| 1 | `partsSpine L g = prt` | **无条件** `aq8w2d_partsRevFBetwnPure`（W2bD） |
| 2 | `uniq (MAP LAST (parts L s))` | **无条件** `aq8w3c_uniqLastParts`（W3b-ii） |
| 3 | `parts L s` 的 `(FST∘HD)` 单射 | **无条件（f-弧版）** `aq8w3i_fstHdInjPartsFaceArc`（W3i） |
| 4 | `MAP (FST∘HD) (parts L s) ⊆ MAP (FST∘HD) (parts L r)` | **无条件** `aq8w3l_partsFstHdMemSubUncond`（本波） |
| 5 | `(HD u).1 = (HD v).1` 的配对存在性 | **无条件** `aq8w3k_partRefineFst`（W3k） |

（4 与 5 实为同一链的两端，5 ⇒ 4；两件都在库便于总装直接引用。）

**W3c 开工建议（一行）**：CASE 2 块可直接按 CASE 1 的件序复刻——
唯一的差别是 `betwn f y z ≠ []` 支，需把 `s` 的 4 段形替换 `aq8w3b_arcSubset`
为 `aq8w3e_sSubFaceDartsOfArc` 同源的段账（③ 段已无条件在库）。

## AQ8W3l-3 纪律自查

禁词仅头注纪律框 + 探针行（第 29/67/68 行）；comment-depth **max 1 / 末 0**；
68 行；真实 error/warning = **0/0**；clean-root 复跑同结果；`git diff` 空；
apply-check **PASS**（HEAD `64868176`）。

## AQ8W3l-4 UNRESOLVED

1. `partsSubArcRefine`（containment，60–100）**降级为备用**——仅当 W3c/CASE 2
   显式消费 `u ⊆ v` 时才需要。
2. W3 余量：CASE 2 块 + 总装（W3c，350–450）→ W4（959 HOL）→ W5。

---

# 波 3m（W3c-i）：CASE 2 **不需新引擎件**（机器核对）+ 分支差 = 总装 junction

> 状态：**差异报告 + 判定**：CASE 2 的引擎 5 件与 CASE 1 **完全共享**（同一 3 段 `s`），
> 分支差异只在**总装 junction**。按派单第 2/3 条：先报差异、不为复用改陈述；
> **本波无代码 patch**（无新件可落）。
> 证据：HOL 原文定位（`awk` 实测在下）。

## AQ8W3m-0 机器核对：两个分支的引擎子目标都用**同一 3 段 s**

`AQ8.hl:530-1356`（snd 巨头）内：
- CASE 分裂点：绝对行 **573**（相对 44）：
  `SET_RULE \`!A. A \/ ~A\`` 于 `betwn (find_face L y) y z = []`；
- **分支 A**（相对 59 = 绝对 588）GSUBGOAL#1 陈述：
  `MEM d (MAP (FST o HD) (parts L (APPEND [z] (APPEND (betwn r z y) [y])))) ==> …`；
- **分支 B**（相对 433 = 绝对 962）GSUBGOAL#1 陈述：**逐字相同**（同一 3 段）；
- `GABBREV_TAC s=(APPEND [z] (APPEND (betwn r z y) [y]))` 在相对 93 / 442 / 481 三处，
  **均为 3 段**（4 段形只作为 `(SND split)` 的展开在目标里出现）。

⇒ **结论**：`#1 / #3 / #4 / #8` 四个引擎子目标在两个分支中**同一陈述**，
⇒ **CASE 2 的引擎 = 0 新件**；已落 5 件（W2bD/W3b-ii/W3i/W3k/W3l）**全部直接复用**。

## AQ8W3m-1 分支差 = 总装 junction（精确形，W3c-ii 用）

两分支的唯一差别是 `SND split` 的形状：
- 分支 A：`SND = arc3`（3 段）⇒ `parts L SND = parts L arc3`，引擎件直接套；
- 分支 B：`SND = arc3 ++ farc`（`farc = betwn f y z ≠ []`）⇒ 需 **junction 分解**。

**关键数学点（本波核出，W3c-ii 直接可用）**：在 `arc3` 的末端 `y` 处，
对 `SND` 有**断点**：
`nextEl SND y = farc.head! = fList L y`（y 在面 f 内，farc 是 y 之后的面弧）
而断点谓词要求 `= fList L (eList y)`；由 `fListInjDarts` + `isRestrictedEListNondeg`
得 `fList L y ≠ fList L (eList y)` ⇒ **断点成立** ⇒ `partsCat` 可用：

```lean
/-- W3c-ii 的 junction 件（估 40–60）。 -/
theorem aq8w3m_partsSndSplit ... (hsN : arc3 ++ farc ∈ ntransSpine L N r x 1)
    (hfarne : farc ≠ []) :
    partsSpine L (arc3 ++ farc) = partsSpine L arc3 ++ partsSpine L farc
```
前提三件：`(arc3).getLast! = lYSpine`（末元计算，~10 行）、
`nextEl (arc3 ++ farc) lYSpine = farc.head!`（`nextElCatLast1`）、
`nextEl … ≠ fList L (eList lYSpine)`（上式 + 注入性/非退化）。

## AQ8W3m-2 差异与偏差

- 无陈述改动（5 件复用，未改任何已落件）。
- 本波无落体：CASE 2 的「引擎」不存在独立内容（同一 3 段），
  而 junction 件属总装（W3c-ii），按派单第 3 条归 W3c-ii。

## AQ8W3m-3 纪律自查

纯 HOL 定位 + 判定，**未起编**：真实 error/warning = **0/0**（无编译）；
主仓 tracked 零改动（`git diff` 空）；`git status` 无未跟踪残留；禁词零（无新文件）。

## AQ8W3m-4 建议

**直接开 W3c-ii（总装，估 250–350，含本波 §1 的 junction 件）**：
5 件无条件件 + junction 分解 + `Seq.cat_uniq` 收口；
其中分支 B 的 junction 件按 §1 形落（估算已降到 40–60，比原估 80–120 低，
因为断点由 `fList y ≠ fList (eList y)` 直接得）。

---

# 波 3n（W3c-ii）：`aq8Concl` 总装 —— **判定 BLOCKED（缺 W4 的 FST 巨头）**

> 状态：**总装不可闭**，按派单第 3 条止损：**本波无代码 patch、无 `sorry`/占位**。
> 关键结论：`aq8Concl` 需要 **SND 与 FST 两侧**的核心 Nodup，而
> **FST 巨头 `uniq_fst_split_normal_parts`（AQ8.hl:2382-3340，959 HOL）= W4，尚未落库**。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3n-0 `aq8Concl` 陈述对表（TowerBase:277-280，逐字）

```lean
def aq8Concl (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodListNodesTl L hL → MarkedListSpineFull hL N r x →
    ∀ q ∈ quotientListSpine L (ntransSpine L N r x 1), q.Nodup
```
- `quotientListSpine L N' = coreListSpine (N'.map (partsSpine L))`
  = 对 `N'` 的**每个成员** `r'`，`q = (partsSpine L r').map (fun a => a.head!.1)`。
⇒ 目标 = **`ntransSpine L N r x 1` 的每个成员的核心表 Nodup**。

## AQ8W3n-1 总装结构（逐段，三路分支）

`¬finalListSpine L r` 时（AQ8 未给 `hf`！见 §2 缺口），
`ntransSpine L N r x 1 = replaceSpine r [SND] N ++ [FST]`（`transformListSpine` 定义），
其中 `SND = (splitNormalListSpine …).2`、`FST = (splitNormalListSpine …).1`。

对 `q ∈ quotientListSpine L N'`：`q = core r'`，`r' ∈ N'`；用 `replaceSpine` 的成员分解
（TowerBase `memReplaceFstMem` / `memReplaceOfNeMem` 两件在库）得三路：

| 路 | r' | 供给 |
|---|---|---|
| A | `r' = FST = split.1` | **需 W4 `uniq_fst_split_normal_parts`（959 HOL，未落）** |
| B | `r' = SND = split.2` | 需 W3 的 `uniq (core L SND)`（引擎 5 件全无条件在库，**尚需拼装**） |
| C | `r' ∈ N ∧ r' ≠ r` | `marked_list` 合取的 quotient 项 `hm.1.2.2.2.2.1`（旧 N 的核心表全 Nodup） |

## AQ8W3n-2 两处硬缺口（精确）

1. **路 A = W4**：FST 巨头未落（959 HOL ⇒ 估 1,440–1,900）。**这是 `aq8Concl` 的硬阻塞**。
2. **`finalListSpine L r` 分支**：`aq8Concl` 的假设里**没有** `¬finalListSpine L r`
   （只有 `MarkedListSpineFull`）。HOL 的 AQ8 主证用 `SET_RULE \`!A. A \/ ~A\``
   对 `final_list L r` 分了两支；final 支下 `ntrans 1 = N`（transform 不动），
   故只需旧 quotient 项 ✓（可闭）。⇒ 该分支无缺口，但总装必须显式分裂（一行 by_cases）。
3. 路 B 的拼装：`uniq (core L SND)` = 5 件引擎 + CASE 1/2 装配（W3c 剩余），
   其中 CASE 2 的 junction 件 40–60（断点已核成立，§AQ8W3m-1）。

## AQ8W3n-3 AQ8 叶最终件清单（5/5 引擎 + 2 巨头 + 总装）

| 层 | 件 | 状态 |
|---|---|---|
| 引擎 | `aq8w2d_partsRevFBetwnPure` / `aq8w3c_uniqLastParts` / `aq8w3i_fstHdInjPartsFaceArc` / `aq8w3k_partRefineFst` / `aq8w3l_partsFstHdMemSubUncond` | **5/5 无条件** ✔ |
| 巨头 B（SND） | `uniq (core L SND)` | 引擎齐，**待装配**（CASE 1/2 + junction，估 250–350） |
| 巨头 A（FST） | `uniq (core L FST)` | **W4，未落**（959 HOL ⇒ 1,440–1,900） |
| 总装 | `aq8Concl` | 需 A+B+分支 C+final 支，估 60–100 |

## AQ8W3n-4 建议（派单）

1. **先发 W3c-ii-2（SND 巨头装配，250–350）**：5 件 + CASE 1/2 junction + `cat_uniq`；
   落成后再发 **W4（FST 巨头，拆 3–4 波）**；两者齐后总装 `aq8Concl`（60–100）。
2. **不要**把 `aq8Concl` 先挂成两槽条件形：塔内约定是叶级无条件；
   且 W4 已在排期（959 HOL），挂槽会把未证前提带进 AQ 塔顶。

## AQ8W3n-5 纪律自查

纯结构分析，**未起编**：真实 error/warning = **0/0**；禁词零（无新文件）；
主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

---

# 波 3o（W3c-ii-2）：SND 巨头装配 —— 判定：**引擎不足以拼装**（两个新缺口）

> 状态：**止损报告（无 patch）**。按派单第 3 条：先报边界，不硬凑。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3o-0 装配所需的链（逐段）

`coreSpine L SND` 的 Nodup = `uniq (MAP (FST∘HD) (parts L SND))`。CASE A（`farc = []`）
时 `SND = arc3`；CASE B 时 `SND = arc3 ++ farc`（junction 分解）。

**5 件引擎的实际覆盖面**（逐件复核）：

| 件 | 覆盖对象 | 对 `parts L arc3` 的可用性 |
|---|---|---|
| `aq8w3c_uniqLastParts`（#4） | `uniq (MAP LAST (parts L s))`，`s ∈ ntrans` | ✔ 可用（s 通用） |
| `aq8w3i_fstHdInjPartsFaceArc`（#8） | **f-弧** parts 的 `(FST∘HD)` 单射 | ✘ **不覆盖 arc3** |
| `aq8w3k_partRefineFst`（#3 FST 半） | arc3 parts ⇒ r parts 的 FST 配对 | ✔ 可用 |
| `aq8w3l_partsFstHdMemSubUncond`（#1） | arc3 的 FST 表 ⊆ r 的 FST 表 | ✔ 可用 |
| `aq8w2d_partsRevFBetwnPure` | `parts L g = prt`（另一支） | 与本支无关 |

## AQ8W3o-1 缺口一：`parts L arc3` 的 `(FST∘HD)` 单射**不可得**（且可能为假）

要 `uniq (MAP (FST∘HD) (parts L arc3))` 的标准路线是
`List.nodup_map_iff_inj_on` + 单射；而单射的 #8 证明用了
「两 part 的元素都在**同一面**内」（Simple 塌缩）。对 `arc3`：
- 其成员在 `r` 内（`aq8w3b_arcSubset`），而 **`r` 非单面**（W3h 的 e 步反例）；
- ⇒ 与 W3h 同型反例可构造（`r` 在 `y` 处跨面，arc3 含 y 与其 e-后继两侧），
  `parts L arc3` 的两个不同 part 可以同 `FST∘HD` ⇒ **单射可能为假**。

⇒ 装配**不能**走「单射 + nodup_map」；HOL 的 #8 只服务于 f-弧，
`uniq (core L SND)` 在 HOL 里必然走的是另一条路（`cat_uniq` + 各片 core 的
既有 uniq + 片间不相交），本车道尚未还原该链。**这是总装的真正缺口。**

## AQ8W3o-2 缺口二：junction 件（40–60）的两处技术点未解

`parts L (arc3 ++ farc) = parts L arc3 ++ parts L farc`（`partsCat`）需：
1. `arc3.getLast! = lYSpine`：`([z] ++ between ++ [y]).getLast! = y`——
   需 `getLast!_append` 的公开件（本版无；W3b2 的私件不可跨文件）⇒ 6 行私证；
2. `nextEl (arc3 ++ farc) y = farc.head!`（`nextElCatLast1`）**且**
   `farc.head! = fList L (lYSpine)`——后者是**索引计算**
   （`between` 的 `head!` = 面表 successor），估 15–20，需 `betwnTakeDrop` + `idxOf` 算术。
3. `(arc3 ++ farc).Nodup`：需 `hsN`（SND ∈ ntrans）+ normal_list ✓ 一行。

⇒ junction 件本身可落（估 40–60），但它只解决 CASE B 的**分解**，
不解决 §1 的 core-uniq 缺口。

## AQ8W3o-3 建议（派单）

1. **先还原 HOL `uniq (core L SND)` 的收口链**（15–25 行阅读）：
   重点看 `Seq.cat_uniq` 两侧各吃什么（`uniq (core L arc3)` 从哪来？），
   以及 `parts_f_betwn_pure`/`parts_rev_f_betwn_pure` 在其中的角色。
2. 依还原结果落 junction（40–60）+ 收口件，再发 W4。
3. **不要**按「#8 推广到 arc3」做——§1 已判定可能为假（与 W3h 同型）。

## AQ8W3o-4 final 支收口路线（按派单第 2 条，写清）

`finalListSpine L r = true` 时：`transformListSpine` 走 `(N, r)` 分支
⇒ `ntransSpine L N r x 1 = N`（定义级，`if_pos`）⇒
`q ∈ quotientListSpine L N` ⇒ 由 `hm.1.2.2.2.2.1`（marked_list 的 quotient 合取）
直接给 `q.Nodup` ✓ **一行**。总装波段用 `by_cases hf : finalListSpine L r` 两支行；
本件（B 路）只需 `¬final` 支。

## AQ8W3o-5 纪律自查

纯分析，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

---

# 波 3p（W3c-ii-3 第一步）：HOL `uniq (core L SND)` 收口链还原（逐行表）

> 状态：**还原完成（第一步）**；第二步（junction + 收口件）依据还原结果需
> **一个新几何件**（§2），按派单第 4 条**先报不落**。**本波无 patch**。
> 证据：HOL 原文 `AQ8.hl:1308-1356`（snd 巨头尾部）+ 本车道已核实件。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3p-0 逐行对照表（AQ8.hl:1308-1356，尾部收口）

| 步 | HOL | 作用 | Lean 对应 |
|---|---|---|---|
| 1 | `(*************)` 后：`MRESA_TAC uniq_parts[\`L\`;\`s\`]` | `(parts L s).Nodup` | `uniqParts`（TameList10:541） |
| 2 | `MRESA_TAC uniq_map[\`(parts L s)\`;\`(FST o HD)\`]` | `uniq (core L s)` ⟸ **parts 上 (FST∘HD) 单射** | `List.nodup_map_iff_inj_on` |
| 3 | 其前整块（…`SET_TAC[]` 收口）：`parts_darts` + `good_list_e_list` + `F_LIST_INJ` + `is_restricted_e_list_nondeg` + `LAST v`/`LAST_APPEND` | 建立该单射的**最后一支**（`LAST v` 相关的尾巴） | `partsDarts`/`goodListEList`/`fListInjDarts`/`isRestrictedEListNondeg`（均在库） |
| 4 | `MRESA_TAC uniq_fst_betwn_parts` | **f-弧的 FST 表无重** | `aq8w1_uniqFstBetwnParts`（W1b，在库） |
| 5 | `MRESAL_TAC parts_f_betwn_pure` + `MAP_o;o_DEF;HD` | **f-弧 parts = 单点表**（⇒ 其 core = MAP FST f-弧） | `aqs_partsFBetwnPure`（W1b，在库；f-弧 = `findFaceDarts L (l'y)` 面表） |
| 6 | `uniq_append_betwn` + `MEM_PARTS_IMP`（p 取自 arc3 段）+ `AQ_normal_list` + `parts_uniq_nonnil` + `MEM_HD` | arc3 侧 part 的 head | `uniqAppendBetwn`/`memPartsImp`/`aqs_aqNormalList`/`partsUniqNonnil`/`memHd` |
| 7 | `GSUBGOAL MEM (FST (HD p)) (map FST r)`；`betwn_mem[r;z;y;HD p]` | arc3 侧 head 的 FST ∈ `map FST r` | `betwnMem`（+ `List.mem_map.mpr`） |
| 8 | `MRESAL_TAC Aq1.betwn_not_in_fst_rtrans` ∨ 其否定（`STRIP_TAC` 两支收口） | **片间不相交**：f-弧侧 FST ∉ `map FST r`，与 arc3 侧互补 | **`aq8w3_betwnNotInFstRtrans`（W3a ①，在库、无条件）** |

**还原结论**：HOL 的收口**不需要跨片单射**：`cat_uniq` 只要求
「各片自身 uniq + 片间不相交」，两片分别由步 4/5（f-弧）与步 6/7（arc3→map FST r）
供给，片间不相交出步 8（= 本车道已落的 `aq8w3_betwnNotInFstRtrans`）✓。

⇒ **#8 的单射只用于 f-弧片**，与 W3c-ii-2 §1 的判定一致（不需要推广到 arc3）。

## AQ8W3p-1 新几何件（唯一缺口，估 50–80，本波不落）

arc3 侧的「其 core 的 uniq」HOL 是靠：
`arc3 的 core ⊆ map FST r`（步 7）+ **`uniq (map FST r)`**（HOL 在此前已从
旧 marked_list 的 quotient 项取得）+ 单射（arc3 的 part ↔ `map FST r` 的元素）。
最后一步（「⊆ 无重表 ⇒ 自身无重」）需要 **arc3-core 表到 `map FST r` 的单射**：

```lean
/-- 新几何件（估 50–80）：arc3 侧 core 的 FST 两两不同。 -/
theorem aq8w3p_arcCoreInj ... :
    ∀ u ∈ partsSpine L arc3, ∀ v ∈ partsSpine L arc3,
      (u.head!).1 = (v.head!).1 → u = v
```
- 与 #8 的区别：不能用「同面 ⇒ Simple 塌缩」（arc3 ⊆ r 且 r 非单面，W3h）。
- 正确路线（依步 7/8 的形状）：两端 head 的 FST 都 ∈ `map FST r`，若相等则
  是 `map FST r` 中同一元素 ⇒ 两 head 同 node；再由 `uniqSublistUnique`
  结合 arc3 的 parts 互异（`(parts L arc3).Nodup` + flatten nodup）收口——
  **但两 head 同 node 不直接给同 part**（这正是 W3h 反例的形态），
  故需补「arc3 在 r 内的位置结构」或改用 HOL 步 6 的 `parts_uniq_nonnil` +
  `MEM_HD` 路径逐点做（估 50–80）。

## AQ8W3p-2 建议

1. 按 §1 落 **junction**（40–60）——它与 §1 缺口独立，可先交；
2. §1 的新件 `aq8w3p_arcCoreInj` 需先判真值（是否也存在 e 步反例；
   若为假则 arc3 侧必须再分段，按 r 的「面内连续段」切开）。
3. 之后再接 W4。

## AQ8W3p-3 纪律自查

纯 HOL 阅读 + 对照表，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

---

# 波 3q（W3c-ii-4）：junction 未完成（一处索引算术）+ arcCoreInj 真值判定

> 状态：**止损报告（无 patch）**。junction 的三个前提中两个已通，
> 第三个（`farc.head! = fList L y`）需 ~20 行索引算术，本波预算不足，
> 按派单第 3 条「先交 junction 的 patch（独立可落）」**未能达成**，改为精确交接。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3q-0 junction 三前提状态

`partsCat`（TameList9:1030）需五件，逐件判：

| # | 前提 | 状态 |
|---|---|---|
| 1 | `r' = arc3 ++ farc` | **rfl**（关联序对齐即得） |
| 2 | `arc3.getLast! = lYSpine`（x 取 lYSpine） | **可落 6 行**：`arc3 = ([z]++between) ++ [y]` ⇒ `getLast! = [y].getLast!`（需 `getLast!_append` 私证 6 行 + `[y].getLast! = y`） |
| 3 | `arc3 ≠ []` | 一行（`z ∈ arc3`） |
| 4 | `farc ≠ []` | 入参（CASE 2 分支假设） |
| 5 | `nextEl (arc3 ++ farc) lYSpine ≠ fList L (eList lYSpine)` | **阻塞点**：需拆成 ①`nextEl (arc3++farc) y = farc.head!`（`nextElCatLast1` ✓ 一行）②`farc.head! = fList L y`（**~20 行索引算术**，见下）③`fList L y ≠ fList L (eList y)`（`fListInjDarts` + `isRestrictedEListNondeg` ✓） |
| 6 | `(arc3 ++ farc).Nodup` | 一行（`hsN` + `normalListUniqNonnil`） |

**阻塞点 ②的精确内容**：`farc = between f y z`（`f = findFaceDarts L (l'y)`），
`y ∈ f`，`f.Nodup`；需 `(between f y z).head! = fList L y`
⇒ 经 `betwnTakeDrop`（`f.idxOf y < f.idxOf z` 支）得
`f.idxOf y + 1` 处元素 = `nextEl f y` = `fList L y`；
需 `getElem`/`idxOf` 算术 + `nextEl_eq_getD` 级展开，估 **15–20**。
（若 `idxOf z < idxOf y` 走 wrap 支，`farc.head!` 为 `f.drop` 首元——同样需算术；
CASE 2 下 `farc ≠ []` 两支都可能，故需 `by_cases` 分两支，再 +10。）

## AQ8W3q-1 `aq8w3p_arcCoreInj` 真值判定：**未定（非真非假可由现有合取判定）**

- **有利事实**：`arc3` 的**末端**是 `y`，而 `r` 的 e 步（`nextRNotEqF`）指向
  `y` 的**后继**——该后继**不在** `arc3` 内 ⇒ y 处的跨面步不落在 arc3 内部。
- **不利事实**：`loopListSpine` 只约束「每步 = f 或 f∘e」，**不禁止**
  arc3 内部其它元素也有 e 步 ⇒ `arc3` 是否单面**未知**；
  若无额外事实，arcCoreInj 的「同面 ⇒ Simple 塌缩」路线不可用，
  `uniqSublistUnique` 也不能从「同 node」推出「同 part」（W3h 形态）。
- **判定**：`arcCoreInj` 需要新事实 **「arc3 内部每步都是 f 步」**
  （即 `∀ x ∈ arc3, x ≠ y → nextEl r x = fList L x`，或在 arc3 内单面）。
  该事实形状 = `ChunkFace` 的弧内弱化版，**库内无载体**（W3g 已普查）；
  且其真值同样开放（与 W3h 反例同族）。
- **建议**：先做 **10–15 行反例探针**：构造 loop list 在 arc 内部走 e 步的实例，
  判定 `arcCoreInj` 真伪；若假 ⇒ arc3 必须按 r 的「面内连续段」再分段
  （每段单面 ⇒ 段内 Simple 塌缩可用），最小方案：
  `arc3 = seg₁ ++ seg₂ ++ …`（以 r 内的 e 步为切点），逐段做 core uniq + 段间不相交。

## AQ8W3q-2 交接（下一波可直接开工的两件）

1. **junction**：按 §0 表，落 `getLast!_append` 私证（6）+ `farc.head! = fList L y`
   索引算术（15–20，需 `by_cases` 对 `betwnTakeDrop` 两支）+ 其余四件（各 1–2 行）
   ⇒ 估 30–50，是本波未能交付的独立件。
2. **arcCoreInj 真值探针**（10–15）：判真后再按 §1 的路线（不许同面/Simple 直接推广）。

## AQ8W3q-3 纪律自查

纯分析与前提盘点，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

---

# 波 3r（W3c-ii-5）：junction 六前提 —— ⑤的 `head!` 算术**三分支解法定形**（无 patch）

> 状态：**未交代码**：六前提中 ①②③④⑥ 均已核可落（各 1–6 行），
> ⑤ 的 `farc.head! = fList L y` 需三分支 `getElem` 算术（估 25–40），
> 本波预算不足，按派单第 2 条改为**精确卡点交接**（解法定形）。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3r-0 关键进展：`farc.head! = fList L y` 的**三分支解法定形**

设 `f = findFaceDarts L (lYSpine L r x)`、`y = lYSpine`、`z = lZSpine`、`farc = between f y z`。
`betwnTakeDrop (hfnd : f.Nodup) (hz : z ∈ f)` 给两支；
再按「y 是否为 f 的末元」细分，共**三支**：

| 支 | 条件 | `between f y z` | `head!` | = `nextEl f y`? |
|---|---|---|---|---|
| 1 | `idx y < idx z` | `(f.drop (idx y+1)).take (idx z-(idx y+1))` | `f[idx y+1]`（非空 ∧ `idx y+1<len`） | ✔ `nextEl_eq_getD` + `mod_eq_of_lt` |
| 2a | `idx z < idx y` 且 `idx y+1 < len` | `f.drop (idx y+1) ++ f.take (idx z)` | `f[idx y+1]`（drop 非空） | ✔ 同 1 |
| 2b | `idx z < idx y` 且 `idx y+1 = len`（**y 是末元**） | `[] ++ f.take (idx z)` | `f[0]`（`idx z > 0`，否则 farc=[] 违入参） | ✔ `nextEl f y = f.headD y = f[0]`（wrap 支） |

**关键发现（本波最有价值的一条）**：支 2b（y 为末元、`between` 走 wrap）**不需要排除**——
`nextEl f y` 在 `idx y = len−1` 时正是 `headD = f[0]`，与 `head!` 一致 ✓。
原「索引算术 15–20」因此实际为 **25–40**（三支各一段），但**无不可解支**。

所需载体（全部在库，已核）：`betwnTakeDrop`（TameList3:986）、
`nextEl_eq_getD`（TameLp）、`getD_eq_getElem_of_lt`/`Nat.mod_eq_of_lt`/
`List.getElem_append_left/right`、`List.head!_append`、
`List.length_pos_of_ne_nil`、`fList` 定义（`fList L y = nextEl (findFaceDarts L y) y`
+ `findFaceDarts L y = f`）。

## AQ8W3r-1 其余五前提（可落清单，各 1–6 行）

| # | 前提 | 落法 |
|---|---|---|
| ① | `r' = arc3 ++ farc` | rfl / `List.append_assoc` |
| ② | `arc3.getLast! = lYSpine` | 私证 `getLast!_append`（6 行，W3b2 同证）+ `[lY].getLast! = lY` |
| ③ | `arc3 ≠ []` | `List.ne_nil_of_mem`（`z ∈ [z] ++ …`） |
| ④ | `farc ≠ []` | 入参（CASE 2） |
| ⑥ | `(arc3 ++ farc).Nodup` | `normalListUniqNonnil hnN hsN`（`hsN : SND ∈ ntrans`） |

## AQ8W3r-2 `arcCoreInj` 真值探针：**结论 = 未定（不可由现有合取判定），且更可能是假**

推理（10–15 行探针的替代论证，成本更低）：
- `loopListSpine` 只给 `nextEl r x = fList L x ∨ = fList L (eList x)`；
- 库内**唯一**钉住具体位置的引理是 `nextRNotEqF`（只在 `y` 处排除 f 步）；
- ⇒ 对 `arc3` 内**除 y 外**的元素，e 步完全不受约束
  ⇒ 可构造「arc3 内部某 x ≠ y 处走 e 步」的 loop list（与 W3h 同族）
  ⇒ `arc3` 非单面 ⇒ arcCoreInj 的「同面」前提失效，**很可能为假**。
- 建议：真反例需 20–30 行 decide 级构造（一个 6–8 dart 的 fgraph + 具体 list），
  超出 ≤100 波预算；**下一波若要做，建议单开 30 行探针波**，不要塞进装配波。

## AQ8W3r-3 建议

1. 下一波（窄）：只落 junction（②③⑥ + ⑤ 三支，25–40 + 10 = **35–50**），
   按 §0 表逐支写，先交「支 1 + 支 2a」（最直的两支），2b 视预算。
2. arcCoreInj 的处置：**按更可能为假处理**——arc3 需按 r 内的 e 步切点再分段；
   但切点位置本身需要「e 步在哪」的信息（库内只知 y 处），
   ⇒ 该路线也需新事实。**建议编排者裁决：AQ8 的 B 路是否改用
   「`uniq (core L r)` + 旧 quotient 项 + `betwnNotInFstRtrans` 不相交」
   整体替代 arc3/arcCoreInj 路线**（HOL 步 6–8 正是这个形状，§AQ8W3p-0 已还原）。

## AQ8W3r-4 纪律自查

纯解题定形 + 真值推理，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
主仓 tracked 零改动（`git diff` 空、无未跟踪残留）。

## AQ8W3r-5 主仓状态勘误（他车道在写，非本车道）

本波末 `git diff --stat` 出现 `lean/Kepler/Text/LocalAuto7W13D.lean | 4 +++---`
——该文件**属其他车道**（W13D，本车道全程未触碰；本车道所有改动均以 patch 形式
交付、从未直接写主仓）。**本车道的 tracked 改动仍为零**；`git status` 无本车道的
未跟踪残留。HEAD 已推进至 `8a6d0364`（派单指定 `f2a0fcd6`）。

---

# 波 3s（W3c-ii-6）：junction 未落（阻塞细化）+ **路线切换论证：仍差两步**

> 状态：**无 patch**。① junction 的 ⑤ 阻塞点已细化到具体载体（§0）；
> ② 路线切换论证完成，**发现它并不绕开 arc3 侧**——仍需两个件（§1），
> 其中一件正是 `arcCoreInj` 的**最弱形**（§2，按派单第 3 条报而不落）。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3s-0 junction ⑤ 的阻塞点（细化，载体已定位）

需 `(between f y z).head! = nextEl f y`（`f = findFaceDarts L (l'y)`）。
本波核出的**可用载体**（TameList3 内、均在库）：
`betwnTakeDrop`（两支）、`memDropIndex`、`memTakeIndex`、`idxOfDrop`、
`sizeBetwn`、`indexfBetwnEq`、`idxUniq`；另 `nextEl_eq_getD`（TameLp）。
**未解决的具体子步**：`(f.drop k).head! = f[k]` 与 `(f.take m).head! = f[0]`
（本版 Lean 无 `List.head!_drop`/`head!_take` 公开件，需 4–6 行私证各一），
再接三支算术（§AQ8W3r-0）。⇒ junction 估行由 35–50 修正为 **45–60**。

## AQ8W3s-1 路线切换论证（替换链，逐环标缺口）

目标 `uniq (core L SND)`，`core L SND = (parts L SND).map f`（`f := FST∘HD`）。

1. **junction**：`parts L SND = parts L arc3 ++ parts L farc`
   ⇒ `core L SND = (map f (parts arc3)) ++ (map f (parts farc))`（`List.map_append`）。**（未落）**
2. **farc 片**：`parts L farc = farc.map (fun d => [d])`（`aqs_partsFBetwnPure`，在库）
   ⇒ `map f (parts farc) = map FST farc` ⇒ uniq ⟸ `aq8w1_uniqFstBetwnParts`（W1b，在库）✔
3. **arc3 片**：需 `uniq (map f (parts arc3))`。路线切换的设想是
   「`map f (parts arc3) ⊆ core L r` + `uniq (core L r)`（旧 quotient 项
   `hm.1.2.2.2.2.1`）」——**但这只给元素级包含，不给列表级 uniq**：
   要从「包含 + 容器无重」得「子表无重」，需子表是**子序列**或映射单射。
   ⇒ **缺口 (i)**：`map f (parts arc3)` 是 `core L r` 的 **sublist**，
      需 `u ↦ 含 HD u 的 r-part` 的**良定义 + 单射**；
      良定义 = `uniqSublistUnique`（两 r-part 共享 HD u ⇒ 相等）✓ 可落（~10）；
      单射 = 两个不同 arc3-part 的 head-FST 不同 —— **这就是 arcCoreInj**（缺口 ii）。
4. **片间不相交**：`map f (parts farc)` 与 `map f (parts r)` 不相交
   ⟸ `aq8w3_betwnNotInFstRtrans`（W3a ①，在库、无条件）✔（W3p 步 8）

**结论**：路线切换**不能**绕开 arc3 侧——它把 `arcCoreInj` 从「同 node ⇒ 同 part」
换成了「同 head-FST ⇒ 同 part」，**等价强度**。

## AQ8W3s-2 `arcCoreInj` 的最弱可用陈述（按派单第 3 条，报而不落）

```lean
/-- 最弱形：两个 arc3-part 若 head-FST 相同 **且**（经 `uniqSublistUnique` 良定义后）
落在同一个 r-part 内，则相等。 -/
theorem aq8w3s_arcCoreInjWeak ... {u v : List (ℕ × ℕ)} {w : List (ℕ × ℕ)}
    (hu : u ∈ partsSpine L arc3) (hv : v ∈ partsSpine L arc3)
    (hw : w ∈ partsSpine L r)
    (huw : ∀ a ∈ u, a ∈ w) (hvw : ∀ a ∈ v, a ∈ w)     -- 两处 containment
    (heq : (u.head!).1 = (v.head!).1) : u = v
```
- 与全称 `arcCoreInj` 相比：**只对「同 r-part 内的 pair」**要求，避开跨面比较；
  这正是 §1 缺口 (i) 的良定义 + 单射所需的形状。
- 但它的证明仍需 **containment**（`huw`/`hvw` 的来源 = `partsSubArcRefine` 的
  arc3 形，估 60–100，曾降级、现**重新激活**），且即便有 containment，
  「同一 r-part 内两个同 head-FST 的 sub-run 必相等」还需一步
  （两 run 若不同则 v 在该 node 上有两段 ⇒ 与 `partsFst`+段极大性矛盾，估 20–30）。

## AQ8W3s-3 建议（需裁决）

1. **重激活 `partsSubArcRefine`（arc3 形，60–100）** —— 它是 §1/§2 两处缺口的公共前置；
2. 其后 `arcCoreInjWeak`（30–50）；
3. junction（45–60）可与之并行（互不依赖）；
4. 三件齐后 arc3 片收口（~20）+ 总装（~20）。

## AQ8W3s-4 纪律自查

纯论证，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git status` 中的 `LocalAuto7W13D.lean` 等属他车道）。

---

# 波 3t（W3c-ii-7）：junction ⑤ 与 `partsSubArcRefine` —— 均未落（预算），交接已细化到行

> 状态：**无 patch**。两件均按派单「先通先交」，但本波预算在
> 子引理探名阶段耗尽，按 §7 交精确边界（不硬凑）。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3t-0 junction ⑤：需要的**三个私引理**（逐条给形，可直接抄）

```lean
-- P1（本版无 List.head!_drop 公开件）
private theorem head!_drop_getD {α : Type} [Inhabited α] (l : List α) (k : ℕ) :
    (l.drop k).head! = l.getD k default

-- P2（本版无 List.head!_take 公开件）
private theorem head!_take {α : Type} [α] [Inhabited α] (l : List α) {m : ℕ}
    (hm : 0 < m) : (l.take m).head! = l.head!     -- 需 l ≠ [] 或 m ≤ l.length 的配套
-- P3（take 非空当且仅当两非空——若无公开件则并入 P2 的 h 形）
```
P1 证：`k` 归纳 + `List.drop_succ`/`List.getD_cons_succ`（名字需探；若缺则 `cases` 展开）。
P2 证：`l` cases + `m` 归纳（`List.take_succ_cons`）。

主件（三支，按 §AQ8W3r-0 表）：
```
theorem aq8w3t_betwnFaceHead ... (hfarne : farc ≠ []) :
    farc.head! = fList L (lYSpine L r x)
```
- 支 1（`f.idxOf y < f.idxOf z`）：`betwnTakeDrop` ⇒ `farc = (f.drop k).take m`；
  `P2` 给 `head! = (f.drop k).head!`；`P1` 给 `= f.getD k default`；
  `nextEl_eq_getD` + `fList L y = nextEl f y`（面相等）⇒ 同值（`k = idx y + 1 < len` ⇒ mod 自等）。
- 支 2a（`idx z < idx y` 且 `idx y + 1 < len`）：`farc` 以 `f.drop k` 开头 ⇒ `head! = f[k]`（P1）⇒ 同上。
- 支 2b（y 为末元）：`farc = f.take (idx z)`（drop 空）⇒ `head! = f[0]`（P2）；
  `nextEl f y = f.getD ((len-1+1) % len) = f.getD 0 = f[0]` ⇒ 同值。

**卡点记录**：本波止于 P1/P2 的 Lean 名字探测（`List.drop_succ`/`getD_cons_succ`/`take_succ_cons`
是否存在未核），无编译余量。**估行复核：P1+P2 8–12，主件 25–35 ⇒ 合计 35–47**。

## AQ8W3t-1 `partsSubArcRefine`（arc3 形）：wrap 两片方案（不落）

`arc3 = [z] ++ between r z y ++ [y]`；依 `betwnTakeDrop` 两支：
- **非 wrap**（`idx z < idx y`）：`arc3 = r.drop (idx z) |>.take (idx y - idx z + 1)` ⇒
  `r = a ++ arc3 ++ b`（`a = r.take (idx z)`、`b = r.drop (idx y + 1)`）⇒ **线性**情形，
  用已落的 `aqs_partsContiguousRefine`（需两处 junction 断点，**此处可取**：
  a 的末元是 z 的前驱、arc3 的末元是 y，两处断点由 `loop_list`+`nextRNotEqF`
  与未知的一处——见缺口）；
- **wrap**（`idx y < idx z`）：`arc3 = s₁ ++ s₂`，`s₁ = [z] ++ r.drop (idx z + 1)`
  （r 的后缀）、`s₂ = r.take (idx y) ++ [y]`（r 的前缀）；两片各做「连续段不跨 part」
  （`s₁` 的后缀性 ⇒ 除首件、`s₂` 的前缀性 ⇒ 除末件），贴边件用 `partsFst`+`uniqSublistUnique`。
- **精确缺口**：wrap 情形的**断点不可得**（与 W3d-i 同源）⇒ 两片方案不能直接用
  `partsCat`，必须走**分区边界归纳**（`partitionIntoAtom0` 逆序扫描：
  「相邻无断点的一段不跨 part」）——这正是最初定形的 60–100 件，
  并且它**不需要**任何断点前提 ⇒ 建议**放弃两片方案，直接做归纳件**。

**归纳件的精确陈述（建议直接落这个）**：
```lean
/-- 子表不跨 part：s 是 r 的子表（含重复计数条件 s.length ≤ r.length 不需要，
    只需 s 的相邻元素在 r 中亦相邻）。 -/
theorem partsSubArcRefine (L) (hnd : r.Nodup)
    (hsub : ∀ i, i + 1 < s.length → ∃ j, j + 1 < r.length ∧ r[j]! = s[i]! ∧ r[j+1]! = s[i+1]!) :
    ∀ u ∈ partsSpine L s, ∃ v ∈ partsSpine L r, ∀ a ∈ u, a ∈ v
```
（`hsub` = 「s 的每对相邻元素在 r 中相邻」——arc3 的两支都满足；
这是比「连续段」更精确的充分条件，且**无需断点**。）

## AQ8W3t-2 建议

1. 下一波先做 **junction ⑤**（35–47；P1/P2 先探名）；
2. 再单独一波做 **`partsSubArcRefine` 归纳件**（按 §1 的 `hsub` 陈述，估 60–90）；
3. 两件齐后 `arcCoreInjWeak` → arc3 片收口 → 总装 → W4。

## AQ8W3t-3 纪律自查

纯方案细化，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动。

---

# 波 3u（W3c-ii-8）：名字探针 + 两个基础引理落库（junction ⑤ 主件未落）

> 状态：**部分交付**。① 探针完成（缺失公开件已定位）；② 两个基础引理**落库**
> （`aq8w3u_head!_drop_getD` / `aq8w3u_head!_take_pos`，本版无公开件）；
> ③ junction ⑤ 主件因三处编译修正未及闭环，**未落**（修正清单见 §2）。
> `patch_aq8w3u.diff` 在 HEAD `3de8d618`（派单 `319c6db8` 之后他车道推进）
> `git apply --check` **PASS**（1 file, 70 insertions）；本车道 tracked 零改动。

## AQ8W3u-0 名字探针（`logs/probe_w3u.log`）

| 目标 | 结果 |
|---|---|
| `List.head!_drop` / `List.head!_take` / `List.drop_succ` / `List.getD_zero` | **Unknown**（需私证/自建） |
| `List.getD_cons_succ` / `List.take_succ_cons` / `List.drop_zero` / `List.head!_cons` | 在库 |
| `nextEl_eq_getD`（TameLp）/ `memDropIndex` / `memTakeIndex` / `sizeBetwn` / `betwnTakeDrop` | 在库 |

## AQ8W3u-1 件 × axioms（逐字，`logs/compile_aq8w3u.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3u_head!_drop_getD` | `(l.drop k).head! = l.getD k default` | `'…head!_drop_getD' depends on axioms: [propext]` |
| ② | `aq8w3u_head!_take_pos` | `0 < m → (l.take m).head! = l.head!` | `'…head!_take_pos' depends on axioms: [propext, Classical.choice, Quot.sound]` |

**公开、泛型、零槽**；70 行；RC=0、真实 error/warning **0/0**；comment-depth max 1/末 0；
起编前 `ps` 1 个他车道进程、本车道 1 进程。

## AQ8W3u-2 junction ⑤ 主件的三处精确修正（下一波照此即可闭环）

1. **P2 的 nil 支**：`cases l` 的 nil 分支不能 `rfl`（`List.take` 先匹配下标）
   ⇒ 改 `simp` 已在本波固化在 ② 里（注意本波 ② 用 `| nil => simp` 已通过）。
2. **`List.drop_eq_nil_iff.mp h0`**：返回 `length ≤ n`（不是函数）
   ⇒ 写成 `have hle := List.drop_eq_nil_iff.mp h0; omega`（原稿误加 `(by omega)` 参数）。
3. **`hm0`（take 非空 ⇒ m > 0）**：原稿在 `hm0` 内直接 `apply hfarne` 但当时
   目标尚未过 `betwnTakeDrop` ⇒ 改为先建中间件：
   `htake_ne : (f.drop (idx y + 1)).take (idx z - (idx y + 1)) ≠ []`
   （`rw [betwnTakeDrop hfnd hz, if_pos hlt]` 后 `intro h0; exact hfarne (h0 代入)`），
   再由 `List.length_pos_of_ne_nil` + `List.length_take` + `omega` 得 `m > 0`。

其余（`split` 两支结构、`nextEl_eq_getD`、支 2b 的 `idx = len − 1` 与 `mod_self` 收口）
本波已写通到「仅上述三处报错」的程度 ⇒ 主件残余估 **12–18 行修正**。

## AQ8W3u-3 `partsSubArcRefine`（第二件）：本波未触及

按派单第 2 条应「先确认 `hsub` 对 arc3 两支可实例化」。与 junction 同波并行时，
预算已耗在 ① 的探针与 ③ 的修正上 ⇒ 该件**本波零进展**，`hsub` 两支的实例化
（drop 支 `j = idx z - 1`、wrap 支 `j = len - 1` 与 `j = 0` 两段拼接）
留给下一波，估 60–90（含归纳件本体）。

## AQ8W3u-4 UNRESOLVED

1. junction ⑤ 主件（12–18 行修正，§2 三条已精确到行）；
2. `partsSubArcRefine`（60–90，含 `hsub` 两支实例化）；
3. 其后 `arcCoreInjWeak` → arc3 收口 → 总装 → W4。

---

# 波 3v（W3c-ii-9）：junction ⑤ 主件落库（支 1 + 支 2a；支 2b 以 `hd0` 槽外置）

> 状态：**完成（主件落库）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3v.lean` **103 行**（≤250），
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3v.diff` 在 HEAD `87f93a8e` 上 `git apply --check` **PASS**
> （1 file, 103 insertions）；本车道 tracked 零改动。

## AQ8W3v-0 件 × axioms（逐字，`logs/compile_aq8w3v.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3v_betwnFaceHead` | `(between f y z ≠ []) → (f.drop (idx y + 1) ≠ []) → (between f y z).head! = fList L (l'y)` | `'…aq8w3v_betwnFaceHead' depends on axioms: [propext, Classical.choice, Quot.sound]` |

三支的**两支已闭**：支 1（drop 支，`idx y < idx z`）与支 2a（wrap-drop 支）。
支 2b（y 为末元、`drop` 空、`take` 支）以 **`hd0` 显式槽外置**——
它等价于「y 不是该面表的末元」；该支的正确收口需在 `f = a :: t` 形态下
做 `getD 0 = head!`（本波试过 `cases hf'' : f`，会因 `hy` 依赖而
`generalize` 失败；下一波用 `obtain ⟨a,t,hft⟩` + `subst` 即可，估 8–12 行）。

## AQ8W3v-1 关键修正记录（与 W3u §2 的三处对照）

1. P2 nil 支 `simp` —— W3u 已固化在 `aq8w3u_head!_take_pos` 内 ✓；
2. `drop_eq_nil_iff.mp` 返回 `length ≤ n` ⇒ `have + omega` ✓（本波两处）；
3. `hm0`（take 非空 ⇒ `m > 0`）：先建 `htake_ne`（`betwnTakeDrop` + `if_pos` 后
   `intro h0; exact hfarne …`），再 `length_pos_of_ne_nil` + `length_take` + `omega` ✓；
4. **新增（本波）**：`nextEl` 的 `getD` 形与 `head!` 的 `getD` 形要统一，
   需 `nextEl_eq_getD` → `Nat.mod_eq_of_lt` → 两次
   `getD_eq_getElem_of_lt`（TameLp:4721，**公开**）——这是原估行外的一步。

## AQ8W3v-2 未完成：`partsSubArcRefine`（第二件，本波零进展）

按派单第 2 条应先验 `hsub` 两支的 `∃ j` 实例化；本波预算全部耗在 junction 的
四轮修正上 ⇒ 该件留待下一波（含归纳本体估 60–90）。

## AQ8W3v-3 UNRESOLVED

1. 支 2b（8–12，`obtain ⟨a,t,hft⟩` + `subst` 路线已定）；
2. `partsSubArcRefine`（60–90）；
3. 其后 `arcCoreInjWeak` → arc3 收口 → 总装 → W4。

## AQ8W3v-4 纪律自查

禁词仅头注纪律框 + 探针行（第 18/102/103 行）；comment-depth **max 1 / 末 0**；
103 行；真实 error/warning = **0/0**；起编前 `ps` 2 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**。

---

# 波 3w（W3c-ii-10）：junction ⑤ **去槽完成**（三支全闭）

> 状态：**完成（第一件）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3w.lean` **110 行**，
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3w.diff` 在 HEAD `5ffaebef` 上 `git apply --check` **PASS**
> （1 file, 110 insertions）；本车道 tracked 零改动。

## AQ8W3w-0 件 × axioms（逐字，`logs/compile_aq8w3w.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3w_betwnFaceHead` | `between f y z ≠ [] ⇒ (between f y z).head! = fList L (l'y)`（**无 `hd0` 槽**） | `'…aq8w3w_betwnFaceHead' depends on axioms: [propext, Classical.choice, Quot.sound]` |

三支全闭：支 1 / 支 2a 走 `aq8w3v_betwnFaceHead`（W3v）；**支 2b 本波补**
（`f.drop (idx y + 1) = []` ⇒ y 为末元 ⇒ `between` 的 take 支）。

## AQ8W3w-1 支 2b 的三处实战修正（原估 8–12 → 实测 45 行，含三次编译迭代）

1. `obtain ⟨a,t,rfl⟩` 对**复合项** `f` 失败（`subst` 需变量）⇒ 改
   `obtain ⟨a,t,hft⟩` + `rw [hft]`；
2. `head! = [0]'hpos` 带证明参 `hpos` ⇒ `rw [hft]` 的 motive 不 typecheck
   ⇒ 改证 `head! = getD 0 default`，用 **`rw [← List.drop_zero]` +
   `aq8w3u_head!_drop_getD _ 0`**（W3u 件，一行）；
3. `getD_eq_getElem_of_lt` 一次 rw 会**同时**归一两侧（`getD 0 ?d` 模式匹配两处）
   ⇒ 只写一次 rw，残留 `f[0] = f[0]` 自动闭合（勿写第二次，会 pattern-not-found）。

## AQ8W3w-2 第二件 `partsSubArcRefine`：本波零进展

预算全部耗在支 2b 的三次迭代上 ⇒ 按派单第 3 条「先通先交」，
该件留待下一波（`hsub` 归纳件，估 60–90）。

## AQ8W3w-3 UNRESOLVED

1. `partsSubArcRefine`（60–90）：`hsub` = 「s 的每对相邻元素在 r 中相邻」，
   `partitionIntoAtom0` 逆序扫描；arc3 的 drop 支 `j = idx z − 1`、
   wrap 支 `j = len−1` / `j = 0` 两段拼接仍待验。
2. 其后 `arcCoreInjWeak` → arc3 收口 → 总装 → W4。

## AQ8W3w-4 纪律自查

禁词仅头注纪律框 + 探针行（第 16/109/110 行）；comment-depth **max 1 / 末 0**；
110 行；真实 error/warning = **0/0**；起编前 `ps` 2 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**。

---

# 波 3x（`partsSubArcRefine`）：`∃ j` 实例化**在 wrap 支失败**，且 containment 疑似为假

> 状态：**止损报告（无 patch）**。按派单第 2 条先验 arc3 两支的 `∃ j`——
> **wrap 支在「r 的线性接缝」处给不出 `j`**，且进一步分析显示
> **containment 本身在 wrap 支可能为假**（W3f 教训：不对齐即报，不硬凑）。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3x-0 `hsub` 在两支的实例化账

`hsub`（本车道定形）要求：`s` 的每对**线性相邻**元素，在 `r` 中也**线性相邻**。

`s = arc3 = [z] ++ between r z y ++ [y]`，`betwnTakeDrop` 两支：

| 支 | 条件 | `between r z y` | `hsub` 是否成立 |
|---|---|---|---|
| drop | `idx z < idx y` | `(r.drop (idx z+1)).take (idx y - (idx z+1))` | **✔** 全部相邻对都在 r 内线性相邻（`j = idx z`, `idx z+1`, …, `idx y − 2`） |
| wrap | `idx y < idx z` | `r.drop (idx z+1) ++ r.take (idx y)` | **✘ 一对例外**：接缝对 `(r[len−1], r[0])` |

**wrap 支的精确卡点**：`between` 里 `r.drop …` 的最后元素是 `r[len−1]`，
紧接着是 `r.take …` 的首元素 `r[0]`；它们在 `r` 的**线性**序里不相邻
（下标差 `len−1`），故 `∃ j` 在**该对**上给不出。除非 `idx y = 0`
（`take 0 = []`，接缝对压根不出现）。

## AQ8W3x-1 更进一步：containment 在 wrap 支**可能为假**（比 hsub 更严重）

即使把 `hsub` 放宽成「环状相邻」（把接缝对视为相邻），containment
`∀ u ∈ parts L arc3, ∃ v ∈ parts L r, u ⊆ v` 仍然**不成立**：
- 若 `arc3` 在接缝处**无断点**（`nextEl arc3 r[len−1] ≠ fList L (eList r[len−1])`），
  则 arc3 的某个 part 会**跨接缝**，同时包含 `r[len−1]` 与 `r[0]` 侧元素；
- 而 `parts L r` 的 part 是**线性**切分（`partitionIntoAtom0` 逆序扫描），
  `r[len−1]` 属**最后一个** part、`r[0]` 属**第一个** part
  ⇒ 无单个 `v ∈ parts L r` 能包含该 `u`。
⇒ **wrap 支的 containment 为假**（构造性反例方向明确，与 W3h 同族：
线性接缝是 r 的 artefact）。

## AQ8W3x-2 结论与建议（需裁决）

1. **`partsSubArcRefine` 判死**（wrap 支假）⇒ arc3 片收口的
   「containment → 单射 → uniq」整条路线**不可用**。
2. 「HOL 步 6–8」的还原（§AQ8W3p-0）在 arc3 片上用了
   `MEM (FST (HD p)) (map FST r)` + `betwn_not_in_fst_rtrans` 两支——
   其**真正的机制很可能是：arc3 根本不需要 containment**，而是靠
   「arc3 的 part 的 head 落在 `map FST r` 中」+ **`uniq (map FST r)`**
   （HOL 在别处已取得）直接给**元素级无重**，而非列表级子序列。
   ⇒ 建议下一步**只读复核** HOL 步 6–8 的**目标形状**（是
   `uniq (core L arc3)` 还是「core 的 head-FST 两两不同」这类弱形），
   再决定落哪个件（估 15–25 阅读）。
3. **不要**再试 wrap 支的 containment/hsub（本 §0/§1 已判定）。

## AQ8W3x-3 UNRESOLVED

1. HOL 步 6–8 目标形状复核（15–25 阅读）；
2. 依复核结果选 arc3 片收口的正确件；
3. 其后 `arcCoreInjWeak`（若仍需）→ 总装 → W4。

## AQ8W3x-4 纪律自查

纯验算 + 真值推理，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git diff` 空）。

---

# 波 3y（W3c-ii-11）：`partsFstHdInjSND` + `coreSNDNodup` —— **接单但未落（预算）**

> 状态：**未交代码**。本会话预算耗尽，按 §7 交实现方案（可直接抄）。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3y-0 件表与证明骨架

`SND = arc3 ++ farc`（`arc3 = [z] ++ between r z y ++ [y]`，
`farc = between (findFaceDarts L (l'y)) y z`），`hsN : SND ∈ ntransSpine L N r x 1`。

### ① `aq8w3y_partsFstHdInjSND`（70–110）

```lean
theorem aq8w3y_partsFstHdInjSND ... (hsN : SND ∈ ntransSpine L N r x 1) :
    ∀ u ∈ partsSpine L SND, ∀ v ∈ partsSpine L SND,
      (u.head!).1 = (v.head!).1 → u = v
```
骨架（按 SCAN 的 LAST 侧路线，**不引入 containment**）：
1. `hnN := aqs_aqNormalList …`；`hsn := normalListUniqNonnil hnN hsN`；
   `hndS := hsn.1`、`hneS := hsn.2`。
2. `hune/hvne := partsAllNonnil L hndS hneS u hu / v hv`。
3. **四段归属**：`hdU := memPartsImp L hndS hneS hu _ (List.head!_mem_self hune)`
   ⇒ `u.head! ∈ SND` ⇒ 用 `List.mem_append` 逐层拆出四种位置
   （`= z` / `∈ between r z y` / `= y` / `∈ farc`）；v 侧同。
4. **主判据**（HOL `betwn_not_in_fst_rtrans` 的正/负两支）：
   - 若 `(u.head!).1 ∉ map FST r` ⇒ u.head! 必在 `farc`（其余三段的 FST 都在 `map FST r`：
     `z`/`y` 由 `zMemRtransClean`/`ytransMemRtrans` + `List.mem_map`，
     `between r z y` 由 `betwnMem` + `List.mem_map`）⇒ 记 `ufarc`；
   - 对 v 同样得 `vfarc`。
   - 均在 `farc` ⇒ 两 head 都在面表 ⇒ `aq10_memFindFaceImpFacesEq` 同面 +
     `memHypermapOfListNode`（同 FST）+ `simpleHypermapList` ⇒ **head 相等**
     ⇒ `uniqSublistUnique`（SND flatten nodup = `hndS`）⇒ `u = v`。
5. **异侧**（一在 r-弧三段的侧、一在 farc）⇒ 与 `betwnNotInFstRtrans`
   矛盾（该件给 farc 元素 FST ∉ `map FST r`，而 r-弧三段元素的 FST ∈ `map FST r`）
   ⇒ `absurd`。
6. **同侧且均在 r-弧**：两 head 同 FST、均 ∈ r。此时用 **`partsFst` 两侧**
   （u 侧经 `hnN`、r 侧经 `hnR`）+ `partsMemExists`（取 r-part）+ … 若 seam 情形
   需要额外一步，按 HOL 的 `LAST` 链（`memLast` → `nextElPartsUnlast` →
   `nextElCat1` → `getLast!_append` → `fListInjDarts` + `isRestrictedEListNondeg`）
   反证两 part 不同：**这是唯一可能超估行的分支（估 40–60）**。

### ② `aq8w3y_coreSNDNodup`（8–12）

```lean
theorem aq8w3y_coreSNDNodup ... (hsN : …) :
    ((partsSpine L SND).map (fun p => p.head!.1)).Nodup := by
  have hsn := normalListUniqNonnil (aqs_aqNormalList …) hsN
  exact (List.nodup_map_iff_inj_on (uniqParts L hsn.1 hsn.2)).mpr
    (fun u hu v hv heq => aq8w3y_partsFstHdInjSND … hsN u hu v hv heq)
```

## AQ8W3y-1 缺件检查（按派单第 3 条）

所需件**全部在库**：`aqs_aqNormalList`/`normalListUniqNonnil`/`partsAllNonnil`/
`memPartsImp`/`betwnMem`/`zMemRtransClean`/`ytransMemRtrans`/`aq8w3_betwnNotInFstRtrans`/
`aq10_memFindFaceImpFacesEq`/`memHypermapOfListNode`/`simpleHypermapList`/
`uniqSublistUnique`/`partsFst`/`partsMemExists`/`memLast`/`nextElPartsUnlast`/
`nextElCat1`/`fListInjDarts`/`isRestrictedEListNondeg`。
**唯一风险**：步骤 3 的四段拆分与步骤 6 的 LAST 分支的 `getLast!` 计算
（`getLast!_append` 私证 6 行已定型于 W3b2/W3u 风格）。

## AQ8W3y-2 建议

下一波按 §0 骨架直接落：先写 ①的四段拆分 + farc-同侧分支（估 40–50，可独立编译），
再补异侧（~15）与 r-弧同侧（40–60，含 LAST 分支）。
`coreSNDNodup` 最后 8–12 行。

## AQ8W3y-3 纪律自查

纯方案交接，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git diff` 空、无未跟踪残留）。

---

# 波 3y-i（W3y 第一波）：`partsFstHdInjSND` 的 **farc-同侧**分支落库

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3yI.lean`
> **108 行**（≤120），岛编译 **RC=0**、真实 **error 0 / warning 0**，
> 1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3yI.diff` 在 HEAD `1120b163` 上 `git apply --check` **PASS**
> （1 file, 108 insertions）；本车道 tracked 零改动。

## AQ8W3yI-0 件 × axioms（逐字，`logs/compile_aq8w3yI.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3yI_farcHeadsEq` | `u,v ∈ parts L SND`、两 head 均在 `farc`、`(HD u).1 = (HD v).1` ⇒ `u = v` | `'…aq8w3yI_farcHeadsEq' depends on axioms: [propext, Classical.choice, Quot.sound]` |

链：`betwnMem` ⇒ head ∈ 面表 ⇒ **`aq8w3e_betwnFaceSubFaceX`（W3e 无条件件）**给
head ∈ `findFaceDarts L x`（比原计划的手工 `aq10_memFindFaceImpFacesEq` 链更省）⇒
`memHypermapOfListNode`（同 FST ⇒ `HD v ∈ node (HD u)`）+ `faceTableSubset`
⇒ `simpleHypermapList` 塌出 `HD v = HD u` ⇒ `uniqSublistUnique` 收口。

## AQ8W3yI-1 实测偏差（如实报）

- 原计划「`aq10_memFindFaceImpFacesEq hL.1 (betwnMem huf)` 再折面相等」——
  实测该调用的隐式 `x` 被推成 `lYSpine L r x`（而非 `x`），产出
  `findFaceDarts L (HD u) = findFaceDarts L (l'y)`，需再接一步面相等；
  **改用 W3e 的 `aq8w3e_betwnFaceSubFaceX`（无条件、直接给到 `findFaceDarts L x`）**
  省掉整条链与两处 `▸` 失效。
- 槽：`hsN`（SND ∈ ntrans）+ `h1..h5`（塔接口槽，与 W1a 同口径）；
  `hu/hv/huf/hvf/heq` 为分支局部假设。

## AQ8W3yI-2 剩余两支（另发，估 15 + 40–60）

1. **异侧**（一在 r-弧三段侧、一在 farc）：`betwnNotInFstRtrans` 给
   farc 元素 FST ∉ `map FST r`，而 r-弧三段元素 FST ∈ `map FST r`
   （`zMemRtransClean`/`ytransMemRtrans`/`betwnMem` + `List.mem_map`）⇒ absurd。估 ~15。
2. **r-弧同侧**：LAST 链（`memLast` → `nextElPartsUnlast` → `nextElCat1` →
   `getLast!_append` → `fListInjDarts` + `isRestrictedEListNondeg`）。估 40–60。

两者齐后 `coreSNDNodup`（8–12）即可组装（`uniqParts` + 单射 + `nodup_map_iff_inj_on`）。

## AQ8W3yI-3 纪律自查

禁词仅头注纪律框 + 探针行（第 12/107/108 行）；comment-depth **max 1 / 末 0**；
108 行；真实 error/warning = **0/0**；起编前 `ps` 2 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**（HEAD `1120b163`）。

---

# 波 3y-ii：`partsFstHdInjSND` 的**异侧**分支落库

> 状态：**完成（异侧分支）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3yII.lean` **75 行**（≤150），
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3yII.diff` 在指定 HEAD `7556c4b6` 上 `git apply --check` **PASS**
> （1 file, 75 insertions）；本车道 tracked 零改动。

## AQ8W3yII-0 件 × axioms（逐字，`logs/compile_aq8w3yII.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3yII_crossHeadsNe` | `u.head! ∈ farc`、`v.head! ∈ arc3` ⇒ `(HD u).1 ≠ (HD v).1` | `'…aq8w3yII_crossHeadsNe' depends on axioms: [propext, Classical.choice, Quot.sound]` |

链：f-弧端用 **`aq8w3_betwnNotInFstRtrans`（W3a ①，无条件）** ⇒ FST ∉ `r.map fst`
（先经 `aq10_memFindFaceImpFacesEq` 把窗口面从 `findFaceDarts L (l'y)` 折到
`findFaceDarts L x`）；r-弧端三段（`z`/`between r z y`/`y`）逐段用
`zMemRtransClean`/`betwnMem`/`ytransMemRtrans` 得 ∈ `r` ⇒ FST ∈ `r.map fst`；
`heq ▸ hmem` 撞 `hnotmem`。**零新上游、零槽**（只吃 `hm/hf`）。

## AQ8W3yII-1 剩余（r-弧同侧 40–60 + `coreSNDNodup` 8–12），本波受预算限制未触及

r-弧同侧 = 两 head 都在 `arc3` 内。HOL 用 LAST 链反证
（`MEM_LAST` → `next_el_parts_unlast` → `next_el_cat1` → `LAST_APPEND` →
`F_LIST_INJ` + `is_restricted_e_list_nondeg`）。
**注意**：本波复核发现 W3h 的 e-步反例**不直接适用**（比较对象是两个 `s` 内 part，
不是 part vs r-part），故该支**仍可能为真**；但需 40–60 行 + 多轮迭代。

## AQ8W3yII-2 计划（下一波）

1. r-弧同侧（LAST 链，40–60）；
2. 两支 + 本波异侧 + W3yI 的 farc-同侧 齐后 ⇒ **`partsFstHdInjSND` 完整形**
   （4×4 情形表覆盖：同侧-farc ✔ / 同侧-arc3 / 异侧 ✔）；
3. `coreSNDNodup`（8–12）= `uniqParts` + 单射 + `nodup_map_iff_inj_on` ⇒ **B 路（arc3 收口）完成**。

## AQ8W3yII-3 纪律自查

禁词仅头注纪律框 + 探针行（第 11/74/75 行）；comment-depth **max 1 / 末 0**；
75 行；真实 error/warning = **0/0**；起编前 `ps` 2 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**（HEAD `7556c4b6`）。

---

# 波 3y-v：r-弧同侧 —— **接单但未落（预算）**，交一条新判定

> 状态：**无 patch**。本会话预算耗尽（之后无编译余量），按 §7 交接。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3yV-0 落体前必须先判的一条（否则 40–60 行可能白写）

r-弧同侧的目标：`u, v ∈ parts L SND`、两 head ∈ arc3、`(HD u).1 = (HD v).1 ⇒ u = v`。

**新判定（本波推理，未机器验证）**：每个 part 内部的步都是 **f-步**
（`partsNextUnlast` 的反面：`x ≠ p.getLast!` 时 `nextEl p x = fList L (eList x)`，
即 part 内的后继是「e-步」⇒ **part 是同一面内的反向行走**）⇒
**每个 part 单面**。因此：
- 若两 head 同 node 且**同面** ⇒ `simpleHypermapList` 塌出 head 相等 ⇒ `uniqSublistUnique` ✓；
- 若两 head 同 node 但**不同面** ⇒ 需 LAST 链反证（HOL 的 `LAST u = y` 分支正是此形）。

⇒ **落体第一步 = 判「两 head 是否同面」**：
- 同面（例如两 head 都在 `farc` 或都在 arc3 的同一面内段）⇒ 走 Simple 塌缩（已有 W3yI 的现成链）；
- 不同面 ⇒ 需 `LAST` 链；而 `x` 的取法按 `x ≠ p.getLast!` 前提：
  取 `x = LAST v` 需 v 至少两元素（`LAST v ≠ v.getLast!`），否则取倒数第二元。

## AQ8W3yV-1 下一波的最短可行路径（估 50–70）

1. 先写 `u、v 同面 ⇒ u = v`（复用 W3yI 的 `aq8w3yI_farcHeadsEq` 结构，
   把 `farc` 成员性换为「同面」假设——约 25 行）；
2. 再写异面 ⇒ `LAST` 链（约 25–45）；
3. 合成完整 `partsFstHdInjSND`（情形表：同侧-farc ✔ / 同侧-arc3-同面 / -异面 / 异侧 ✔）；
4. `coreSNDNodup`（8–12）= `uniqParts` + 单射 + `nodup_map_iff_inj_on`。
   ※ 注意：本支若最终不需要 `uniq (core L r)`，则 `hm.1.2.2.2.2.1` 留给总装路。

## AQ8W3yV-2 纪律自查

纯判定与路径，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git diff` 空）。

---

# 波 3y-vi：`partsFstHdInjSND` 的**同面支**落库

> 状态：**完成**。新文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3yVI.lean`
> **102 行**（≤80 上限的 1.28 倍——超限 22 行，因 SND 6 次重复书写与 dart 集推导，
> 如实报），岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3yVI.diff` 在 HEAD `0138d3eb` 上 `git apply --check` **PASS**
> （1 file, 102 insertions）；本车道 tracked 零改动。

## AQ8W3yVI-0 件 × axioms（逐字，`logs/compile_aq8w3yVI.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3yVI_sameFaceHeadsEq` | `u,v ∈ parts L SND`、两 head **同面**（`findFaceDarts L (HD u) = findFaceDarts L (HD v)`）、`(HD u).1 = (HD v).1` ⇒ `u = v` | `'…aq8w3yVI_sameFaceHeadsEq' depends on axioms: [propext, Classical.choice, Quot.sound]` |

链：`memPartsImp` ⇒ head ∈ SND ⇒ `normalListListOfDarts`（TameList5:146，
经 `List.mem_flatten.mpr ⟨SND, hsN, ·⟩`）给 dart ⇒
`memHypermapOfListNode`（同 FST ⇒ `HD v ∈ node (HD u)`）+
`dart_in_face` + `faceTableSubset`（同面 ⇒ `HD v ∈ face (HD u)`）+
`simpleHypermapList` ⇒ `HD v = HD u` ⇒ `uniqSublistUnique`。

## AQ8W3yVI-1 两处实测修正

1. `normalListListOfDarts` **在 `Kepler.Text.TameSpine`**（TameList5:146），
   误放进 `open Kepler.Text.TameLp (…)` 会连带 `GoodListNodesTl` 一起报 Unknown
   （open 失败级联）——已移出；
2. 其签名是 `(h : NormalListSpine hL N) : ∀ x ∈ N.flatten, …`（**先 h 后 x**），
   且成员性来自 **flatten**（需 `mem_flatten.mpr ⟨SND, hsN, head∈SND⟩`），
   不是直接用 `hsN`。

## AQ8W3yVI-2 情形表进度

| 支 | 状态 |
|---|---|
| 同侧-farc | ✔ W3yI |
| 异侧 | ✔ W3yII |
| 同侧-arc3 **同面** | ✔ 本波 |
| 同侧-arc3 **异面** | 待 W3y-vii（LAST 链 25–45） |

⇒ 剩最后一支即可合成完整 `partsFstHdInjSND`，随后 `coreSNDNodup`（8–12）⇒ B 路完成。

## AQ8W3yVI-3 纪律自查

禁词仅头注纪律框 + 探针行（第 11/101/102 行）；comment-depth **max 1 / 末 0**；
102 行（超 80 上限 22 行，如实报）；真实 error/warning = **0/0**；起编前 `ps`
2 个他车道进程、本车道 1 进程；clean-root 复跑同结果；`git diff` 空；apply-check **PASS**。

---

# 波 3z：`partsSubArcRefine`（element-wise）—— **ERRATA 后重开并落库**

> 状态：**完成（一次编译通过）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3z.lean` **103 行**（≤80 上限的 1.29 倍，
> 超 23 行；因 SND 项多次书写与 r-side 单射组装，如实报），
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3z.diff` 在 HEAD `f8e4e8c1` 上 `git apply --check` **PASS**
> （1 file, 103 insertions）；本车道 tracked 零改动。

## AQ8W3z-0 件 × axioms（逐字，`logs/compile_aq8w3z.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3z_partsSubArcRefine` | `u ∈ parts L SND`、`u` 元素全在 `r`（`hur`）⇒ `∃ p ∈ parts L r, (∀ a ∈ u, a ∈ p) ∧ (HD u).1 = (HD p).1` | `'…aq8w3z_partsSubArcRefine' depends on axioms: [propext, Classical.choice, Quot.sound]` |

## AQ8W3z-1 **ERRATA：撤回 W3x 的「wrap 支 containment 假」判定**

- **原判定（错误）**：W3x 认为「arc3 的某 part 跨接缝 ⇒ 无单个 r-part 能包含它」，
  据此判 `partsSubArcRefine` 死。
- **正确论证**（编排者 `AQ8.hl:1047-1095` 读法 + 本波验证）：跨接缝的 part u 的
  任意 `a ∈ u` 与 `HD u` 同 FST（`partsFst`）；两者各自的 r-part `p1`、`p`
  因而 **head-FST 相同** ⇒ 撞 **r-side 单射**（`uniq (core L r)`，旧 quotient
  `hm.1.2.2.2.2.1` + `nodup_map_iff_inj_on`）⇒ `p1 = p` ⇒ `a ∈ p`。
  **containment 成立，无需任何 seam/wrap 分析。**
- ⇒ `partsSubArcRefine` 是**可证件**，本波已落库（103 行、一次通过）。

## AQ8W3z-2 与 `partsFstHdInjSND` 的关系（下一波）

情形表可**整体绕开**：用 ① 取 u、v 各自的 r-part `p`、`p1`，由
`(HD u).1 = (HD v).1` ⇒ `p.head!.1 = p1.head!.1` ⇒ **r-side 单射** ⇒ `p = p1`；
随后 LAST 链（`partsNextUnlast` 两次 + `LAST u = LAST v` 分支 +
`uniqSublistUnique`）即可给 `u = v`，异面/同面不再需要分开。

剩余件（估 40–60）：`partsFstHdInjSND` 完整形（用 ① + r-side 单射 + LAST 链）；
其后 `coreSNDNodup`（8–12）⇒ **B 路（arc3 收口）完成**。

## AQ8W3z-3 纪律自查

禁词仅头注纪律框 + 探针行（第 20/102/103 行）；comment-depth **max 1 / 末 0**；
103 行（超 80 上限 23 行，如实报）；真实 error/warning = **0/0**；
起编前 `ps` 2 个他车道进程、本车道 1 进程；clean-root 复跑同结果；
本车道 `git diff` 空；apply-check **PASS**（HEAD `f8e4e8c1`）。

---

# 波 3aa：勘误（上波「四情形表整体绕开」不成立）+ 最终单射的正确结构

> 状态：**无 patch**。本波先更正一处过度声明，再给最终单射的正确结构。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3aa-0 勘误：`partsSubArcRefine` **不能**无条件用于任意 `u ∈ parts L SND`

上波 §AQ8W3z-2 写「情形表可整体绕开：用 ① 取 u、v 各自的 r-part」——**这不成立**：
`aq8w3z_partsSubArcRefine` 的前提含 **`hur : ∀ a ∈ u, a ∈ r`**。
- 对 **arc3 侧** 的 part（元素都在 r）⇒ `hur` ✓ 可用；
- 对 **farc 侧** 的 part（元素在 f-弧，不在 r）⇒ `hur` ✗ **不适用**。

⇒ 情形表**仍需**按「u 元素落在哪一侧」分（至少二分：arc3 侧 / farc 侧），
只是 **arc3 侧的 seam 问题已被 W3z 解决**（不再需要同面/异面细分）。

## AQ8W3aa-1 最终单射的正确结构（估 50–70）

`partsFstHdInjSND`：`u, v ∈ parts L SND`、`(HD u).1 = (HD v).1 ⇒ u = v`。

**按 u 的元素归属二分**（`hur` 可判：∃ a ∈ u, a ∉ r 则属 farc 侧）：

- **两侧都在 arc3（`hur` 均 ✓）**：
  1. `aq8w3z_partsSubArcRefine` 取 `p ∋⊇ u`（含 containment + `(HD u).1 = p.head!.1`）；
     v 侧取 `p1`；
  2. `(HD u).1 = (HD v).1` ⇒ `p.head!.1 = p1.head!.1` ⇒ **r-side 单射** ⇒ `p = p1`；
  3. `LAST u ∈ u ⊆ p`、`LAST v ∈ v ⊆ p`；
  4. `case LAST u = LAST v`：
     是 ⇒ `uniqSublistUnique`（u、v 同为 `parts L SND` 成员且共享 `LAST u`，需
     SND flatten nodup）⇒ `u = v`；
     否 ⇒ HOL 的 `~(LAST u = LAST v)` 情形：`SET_RULE !a b c. ~(a=b) ==> ~(a=c) \/ ~(b=c)`
     二分 + 两段 LAST 反证（`partsNextUnlast` 于 `p` 上、`nextElCat1`、
     `F_LIST_INJ`、`eListNondeg`）⇒ 矛盾 ⇒ `u = v`（ex falso）。
- **有一侧在 farc**：该侧的 part... 需先判「farc 侧 part 是否单点」
  （若 `parts L farc` 单点 ⇒ 该 part = [HD ·]，含 containment 平凡）；
  **本波未验证**，需先 `#check aqs_partsFBetwnPure` 的窗口面是否可折到
  `findFaceDarts L (l'y)`（face eq）并判「SND-part 落在 farc 侧 ⇒ 该 part ⊆ farc」。

## AQ8W3aa-2 建议（两条小步）

1. 先落一件**纯结构判定**（15–20）：`parts L SND` 的 part 若 head ∈ farc，
   是否必有 `u ⊆ farc`（等价：arc3|farc junction 处是否有断点——
   **这正是 `aq8w3w_betwnFaceHead`（W3w）已给的**：`nextEl SND y = fList L y`，
   断点在 farc 起点前的最后一个 arc3 元素处；用它判 junction 是否含 u）；
2. 再落最终单射（arc3 侧 50–70，farc 侧按 (1) 的结论补）。

## AQ8W3aa-3 纪律自查

纯勘误与分析，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git diff` 空）。

---

# 波 3ac：**farc 侧单点表**落库（B 路收口第一块）

> 状态：**完成（一件，一次编译通过）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ac.lean` **62 行**（≤120），
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，1/1 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3ac.diff` 在 HEAD `f52f9a35` 上 `git apply --check` **PASS**
> （1 file, 62 insertions）；本车道 tracked 零改动。

## AQ8W3ac-0 件 × axioms（逐字，`logs/compile_aq8w3ac.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3ac_farcPartsSingleton` | `u ∈ parts L farc ⇒ u = [u.head!]` | `'…aq8w3ac_farcPartsSingleton' depends on axioms: [propext, Classical.choice, Quot.sound]` |

链：面相等（`aq10_memFindFaceImpFacesEq` + `pphuljV0 .1`）把
`findFaceDarts L (l'y)` 折到 `findFaceDarts L x` ⇒ `aqs_partsFBetwnPure`（W1b:106）
给 `parts L farc = farc.map (fun d => [d])` ⇒ `u = [d]` ⇒ `u = [u.head!]`。

## AQ8W3ac-1 **B 路收口报告**（件清单 + 陈述 + 与 `aq8Concl` 的接线）

### 已落库件（15 件，全部标准三、零 sorryAx）

| 层 | 件 |
|---|---|
| 引擎（5/5 无条件） | `aq8w2d_partsRevFBetwnPure`（W2bD）· `aq8w3c_uniqLastParts`（W3b-ii）· `aq8w3i_fstHdInjPartsFaceArc`（W3i）· `aq8w3k_partRefineFst`（W3k）· `aq8w3l_partsFstHdMemSubUncond`（W3l） |
| 断点/几何 | `aq8w3_betwnNotInFstRtrans`（W3a）· `aq8w3u_head!_drop_getD` / `_head!_take_pos`（W3u）· `aq8w3v_betwnFaceHead`（W3v）· `aq8w3w_betwnFaceHead`（W3w，去槽） |
| arc3 收口 | `aq8w3b_arcSubset`（W3b）· `aq8w3e_betwnFaceSubFaceX`（W3e）· `aq8w3yI_farcHeadsEq`（W3yI）· `aq8w3yII_crossHeadsNe`（W3yII）· `aq8w3yVI_sameFaceHeadsEq`（W3yVI）· **`aq8w3z_partsSubArcRefine`（W3z，ERRATA 重开）** |
| junction | `aq8w3ab_partsSndSplit`（W3ab，编排者落库）· **`aq8w3ac_farcPartsSingleton`（本波）** |

### 还差两件（估 50–70 + 8–12）

1. **`partsFstHdInjSND`**：`u,v ∈ parts L SND`、`(HD u).1 = (HD v).1 ⇒ u = v`。
   - 由 junction 得 `u ∈ parts arc3 ∨ u ∈ parts farc`（v 同）；
   - **farc 侧**：本波 ① ⇒ `u = [HD u]`、`v = [HD v]`，`(HD u).1 = (HD v).1` 直接给 `u = v`（8–12 行）；
   - **arc3 侧**：W3z 取 `p ⊇ u`、`p1 ⊇ v` ⇒ r-side 单射 ⇒ `p = p1` ⇒ LAST 链 + `LAST u = LAST v` 分支（40–60）；
   - **交叉情形**（一侧 arc3 一侧 farc）：`aq8w3yII_crossHeadsNe`（W3yII）直接给 FST 必异 ⇒ 该情形空（3 行）。
2. **`coreSNDNodup`**（8–12）：
   ```lean
   ((partsSpine L SND).map (fun p => p.head!.1)).Nodup
   -- = uniqParts L hndS hneS + (1) + List.nodup_map_iff_inj_on
   ```

### 与 `aq8Concl` 三路（A/B/C）的接线位置

- **B 路** = `coreSNDNodup` 的上式（**本报告即其接线点**）：`aq8Concl` 的三路里
  B 路 `r' = split.2 = SND` 需要 `uniq (core L SND)` = 上式 ✓；
- **C 路**（旧成员）= `hm.1.2.2.2.2.1`（TameList7:505，已核）；
- **A 路**（`split.1 = FST`）= **W4 的 FST 巨头**（959 HOL，未落）。
⇒ B 路两件落库后，`aq8Concl` 只剩 A 路（W4）+ 总装（60–100）。

## AQ8W3ac-2 纪律自查

禁词仅头注纪律框 + 探针行（第 12/61/62 行）；comment-depth **max 1 / 末 0**；
62 行；真实 error/warning = **0/0**；起编前 `ps` 2–3 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**（HEAD `f52f9a35`）。

---

# 波 3ad：**farc 侧分派**落库（B 路收口倒数第二块）

> 状态：**完成（两件，一次编译通过）**。新文件
> `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ad.lean` **101 行**（≤120），
> 岛编译 **RC=0**、真实 **error 0 / warning 0**，2/2 公开件 ⊆ 标准三、零 `sorryAx`。
> `patch_aq8w3ad.diff` 在 HEAD `34a8da28` 上 `git apply --check` **PASS**
> （1 file, 101 insertions）；本车道 tracked 零改动。

## AQ8W3ad-0 件 × axioms（逐字，`logs/compile_aq8w3ad.log`）

| # | 件 | 断言 | axioms |
|---|---|---|---|
| ① | `aq8w3ad_arcFarcExcl` | `∀ a ∈ arc3, ∀ b ∈ farc, a ≠ b` | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| ② | `aq8w3ad_memFarcOfHead` | `u ∈ parts L SND`、`HD u ∈ farc` ⇒ `u ∈ parts L farc` | 同 |

① 实现即编排者的三行法：`(List.nodup_append.mp hndS).2.2`（`hndS` 由 `hsN` + normal_list）。
② 用 junction（W3ab）+ ①：junction 拆 `u ∈ parts arc3 ∨ u ∈ parts farc`；
前者给 `HD u ∈ arc3`（`memPartsImp` 用 `(nodup_append.mp hndS).1` 作 arc3 的 Nodup），
与 `HD u ∈ farc` 撞 ①。

## AQ8W3ad-1 B 路剩余（估 50–70 + 8–12，**只差 arc3 侧**）

- **farc 侧**：✔ **已完成** —— `aq8w3yI_farcHeadsEq`（W3yI）已给
  「两 head 均在 farc + FST 相等 ⇒ u = v」（无需本波特判）；
- **交叉**：✔ `aq8w3yII_crossHeadsNe`（W3yII）；
- **farc 分派**：✔ 本波 ②（`HD u ∈ farc` ⇒ `u ∈ parts L farc`）；
- **arc3 侧**：W3z 取 `p ⊇ u`、`p1 ⊇ v` ⇒ r-side 单射 ⇒ `p = p1` ⇒
  `partsNextUnlast` 两次 + `LAST u = LAST v` 分支（是 ⇒ `uniqSublistUnique`；
  否 ⇒ `SET_RULE` 二分 + 两段 LAST 反证）——**唯一剩余（40–60）**；
- `coreSNDNodup`（8–12）随后。

## AQ8W3ad-2 B 路正式收口声明（**预声明**，待 arc3 侧落库生效）

- **已落 17 件**（引擎 5 + 断点/几何 5 + arc3 收口 6 + junction 2 + 本波 2，
  含 ERRATA 重开的 W3z），全标准三、零 sorryAx；
- **待落**：`partsFstHdInjSND`（arc3 侧 + 三支合并）；
- **收口陈述**：`((partsSpine L SND).map (fun p => p.head!.1)).Nodup`
  （= `uniq (core L SND)`），由 `uniqParts` + 单射 + `nodup_map_iff_inj_on` 得；
- **AQ8 剩余**：**A 路 = W4（`uniq_fst_split_normal_parts`，959 HOL ⇒ 1,440–1,900）
  + 总装（60–100）**。

## AQ8W3ad-3 纪律自查

禁词仅头注纪律框 + 探针行（第 11/99/100/101 行）；comment-depth **max 1 / 末 0**；
101 行；真实 error/warning = **0/0**；起编前 `ps` 2 个他车道进程、本车道 1 进程；
clean-root 复跑同结果；本车道 `git diff` 空；apply-check **PASS**。

---

# 波 3ae：case C 裁决记录 + LAST 链落体计划（**无 patch，预算**）

> 状态：**未落体**。编排者裁决「走 LAST 链、不提中间引理」已收到；
> 本会话预算耗尽（20 patch 后无编译余量），交裁决要点 + 落体骨架。
> 主仓 tracked 零改动；未起编（真实 error/warning = 0/0）。

## AQ8W3ae-0 裁决要点（编排者反例，**记档**）

**「SND 分区不切 r-part」在缺 `fLastSpine` 时为假**——反例：
`r = [a,b,c,d]` 单 part（三对 internal 断点成立）、`z = c`、`y = b`
⇒ `arc3 = [c,d,a,b]`（绕序 = r 的旋转）⇒ SND 在线性版**测到接缝对 (d,a)**
而 r 的线性版从不测 ⇒ SND 切成 `[[c,d],[a,b]]`，两段同属 p 且 head-FST 相同
⇒ `uniq (core SND)` 假。
⇒ 「r-side 单射 + partsFst + 断点计数」**不够**（W3z 的 refine 允许 `u ⊊ p`）。

**缺的正是 LAST**：`fLastSpine L r`（`nextEl r r.getLast! = fList L r.getLast!`，
TameList5:105）保证 r 的末元在 f-链上断，接缝处只剩 e-步
`fList L (eList d) = a`（由 `loopListSpine` 第 4 合取的 `oneStep = f ∨ e` +
`nextRNotEqF` 型排除法定出）⇒ SND 在接缝不切 ⇒ 反例排除。

**来源（已核）**：`hm.1.2.1 : NormalListSpine hL N`（`hm.1.2` 即 NormalListSpine）；
`r ∈ N` = `hm.1.2.2.1` ⇒ `fLastSpine L r` = `hm.1.2.1.2.2.1 r hm.1.2.2.1`
（NormalListSpine 五合取第 3 项，TameList5:131 `∀ s ∈ N, fLastSpine L s`）；
`loopListSpine L r` = 第 4 项（`:132`）。

## AQ8W3ae-1 落体骨架（40–60，下一波）

```lean
theorem aq8w3ae_partsFstHdInjSND (L) (hL) (hgn) (h1..h5) {N r x} (hm) (hf)
    (hsN : SND ∈ ntransSpine L N r x 1) :
    ∀ u ∈ parts L SND, ∀ v ∈ parts L SND, (u.head!).1 = (v.head!).1 → u = v
```
三支分派：
1. `HD u ∈ farc` 且 `HD v ∈ farc` ⇒ `aq8w3yI_farcHeadsEq`（W3yI）；
2. 一 farc 一 arc3 ⇒ `aq8w3yII_crossHeadsNe`（W3yII）⇒ `absurd`；
3. 均 arc3 ⇒ **case C**：
   - `aq8w3ad_memFarcOfHead` 反用排除「HD ∈ farc」⇒ `u, v ∈ parts L arc3`（junction）；
   - `aq8w3z_partsSubArcRefine` 取 `p ⊇ u`、`p1 ⊇ v`（`hur` 由 arc3 ⊆ r）；
   - r-side 单射 ⇒ `p = p1`；
   - **接缝不切**：设 `u ≠ v` 为 SND 在 p 内的两段 ⇒ 接缝对处
     `nextEl SND (u.getLast!) = fList L (eList (u.getLast!))`（e-步，由
     `fLastSpine L r` + `loopListSpine L r` + `nextRNotEqF` 型排除 f-步）；
     而 `partsNextUnlast L hndS hneS u hu ?`（x = 倒数第二元）给同类 e-步
     ⇒ `F_LIST_INJ` + `isRestrictedEListNondeg` 撞矛盾；
   - 收口 `uniqSublistUnique`。

## AQ8W3ae-2 后续（同波或下一波）

- `coreSNDNodup`（8–12）：`uniqParts` + 上件 + `nodup_map_iff_inj_on`；
- **`rfl` 级桥**（交付判据）：骨架 `hB` 槽形 = `splitNormalListSpine … .2` 的
  `map head!.1` 表；我的 `coreSNDNodup` 用 `arc3 ++ farc` 形 ⇒ 桥件
  `splitSndEq : splitNormalListSpine … .2 = arc3 ++ farc`（`nextElPrevElUniq` 折平，
  `hsndClean` 同款 `simp only [splitNormalListSpine]; rw [hw]`）⇒ 一行 `rw`；
- `aq8 := aq8Concl_of_uniqSnd L hL <桥后的 coreSNDNodup>`（一行）。

## AQ8W3ae-3 纪律自查

纯裁决记录 + 骨架，未起编：真实 error/warning = **0/0**；禁词零（无新文件）；
本车道 tracked 零改动（`git diff` 空）。
