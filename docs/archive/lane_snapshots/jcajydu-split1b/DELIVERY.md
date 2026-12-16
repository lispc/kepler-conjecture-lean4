# E4d-a-3（新批交付 2026-11-09）：`JcajyduAqSplit1F.lean`（130 行，9 件）——f_last 件层

HEAD 基线：`96b817ad`（E4d-a-2 落库版）｜ 工作目录：`/tmp/jcajydu-split1b/`
**结论：f_last 接线的件层 9 件全真证，RC=0、零 error、9 条探针 ⊆ 标准三、零 sorryAx。**
f_last **本体**（四支装配）按授权口径止损：本批只交件层，剩余装配 ~90-120 行，
原料已全部在树（装配清单见 §2）。

## E4d-a-3 件表

| 件 | 陈述 | 对应段 |
|---|---|---|
| `split1Unfold` | `split.1 = new1.reverse ++ f1`（`splitNormalListSpine` 的 `nd` = `ndSpine`，`rfl` 级） | 段1 展开 |
| `eList_eList` | `eList (eList d) = d` | 空窗支 |
| `head!Reverse` | `l.reverse.head! = l.getLast!` | 段2 |
| `getLast!AppendRight` | `(a ++ b).getLast! = b.getLast!`（b ≠ []） | 段1 末元 |
| `z1NotMemF1Body` | `ra ≠ z1 → z1 ∉ [ra] ++ betwn r ra z1` | 段2 |
| `idxOfF1OfNe` | `ra ≠ z1 → f1.idxOf z1 = f1.length − 1` | 段2 |
| `idxOfF1OfEq` | `ra = z1 → f1.idxOf z1 = 0` | 段3 |
| `getD_zero_eq_head!` | `l.getD 0 d = l.head!`（l ≠ []） | 通用 |
| **`nextElF1Z1OfEq`** | **`ra = z1` ⇒ `nextEl f1 z1 = nextEl r z1`**（`betweenSelfNeNil` + `HD_BETWN1`） | 段3 |

**验收**：`cd /tmp/jcajydu-split1b && LEAN_PATH="$(cd <repo>/lean && lake env printenv LEAN_PATH)" \
  nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1F.olean JcajyduAqSplit1F.lean`
→ RC=0、0 error（`logs/split1f_r1_final.log`）；`patch_split1f.diff`（130 行新增、带
`lean/` 前缀）`git apply --check` **PASS**；主仓 tracked 无改动。

## §2 f_last 本体的装配清单（下一批 ~90-120 行，全部原料已在树）

`theorem fLastSplit1 (L) (hL) (hgn) (hunL) {N r x} (hm) (hf) :
    fLastSpine L (splitNormalListSpine L r (findFaceDarts L (lYSpine L r x)) (lYSpine L r x)
      (prevEl r (lZSpine L N r x))).1`

| 步 | 内容 | 原料 |
|---|---|---|
| 1 | `split.1 = new1.reverse ++ f1`（`set y z z1 f new2 new1 ra f1` + `split1Unfold`） | 本批 `split1Unfold` |
| 2 | `split.1.getLast! = z1` | `getLast!AppendRight` + `getLast_singleton'` |
| 3 | `new1 ≠ []`：`hwin : new2 ≠ []` ⇒ 每块 `ndSpine` 非空（`two_le_sz_of_restricted` + `ndSpineNeNil`）⇒ flatten 非空 | E4b/E4d-a-1 |
| 4 | `ra ≠ z1` 支：`z1 ∉ new1`（`z1NotMemNew1`）⇒ `idxOf z1 split.1 = new1.length + (f1.length−1)`（`List.idxOf_append_of_notMem` + `idxOfF1OfNe`）⇒ `nextEl = head! split.1`（`nextElOfIdxLast`）⇒ `head! split.1 = LAST new1`（`List.head!_append` + `head!Reverse`）⇒ **`lastNew1EqFList`**（`lastWindowEqEListZ1` 供 `d1 = eList z1`） | E4b + E4d-a-1/a-2 + 本批 |
| 5 | `ra = z1` 支：`idxOf z1 split.1 = new1.length`（`idxOfF1OfEq`）⇒ `nextEl split.1 z1 = nextEl f1 z1 = nextEl r z1 = z`（`nextElAppendOfNotMem` + `nextElF1Z1OfEq` + `nextElPrevElUniq`）⇒ 目标给 `z = fList z1`，撞 **`prevRNotEqF`** ⇒ 支空 | E4c + E4d-a-2 + 本批 |
| 6 | 空窗支（`new1 = []` ⇒ `new2 = []`）：`split.1 = f1`；`betwnNilNextOfNodup` 给 `fList y = z`；`loopListSpine` y/z1 二择一 + `nextRNotEqF`/`prevRNotEqF` 排除 ⇒ `nextEl r y = fList (eList y)`、`fList (eList z1) = z` ⇒ `fListInjDarts` 给 `y = eList z1` ⇒ `nextEl r y = fList z1`；`nextEl f1 z1 = ra`（`nextElF1Z1OfNe`） | E2/E4c/E4d-a-2 + 本批 |

⚠ 第 6 步注意：`new1 = [] → new2 = []` 需 `ndSpineNeNil` 的逆否（块非空 ⇒ flatten 非空）；
`ra = z1` 与空窗可同时发生，此时第 6 步的 `nextEl f1 z1` 仍走 `nextElF1Z1OfEq`（第 5 步已覆盖），
故空窗支只需在 `ra ≠ z1` 下做第 6 步——**两支优先级：先 `ra = z1`（否证），再按 `new1` 空/非空**。

**估工**：第 1-3 步 30；第 4 步 30；第 5 步 30；第 6 步 45 ⇒ **~135**（略高于 120，主要是空窗支
的 `fListInjDarts` 两向合流）。E4d-b（`aq3Concl`）20-30 不变，仍单批。


---

# E4d-a-2（新批交付 2026-11-09）：`JcajyduAqSplit1E.lean`（173 行，7 件）——f_last 前全部铺垫

HEAD 基线：`4b859592`（E4d-a-1 落库版）｜ 工作目录：`/tmp/jcajydu-split1b/`
**结论：ⓤ2（idxOf/nextEl 收口）+ ⓑ（`d1 = eList z1`）共 7 件全真证，RC=0、零 error、
7 条探针全 ⊆ 标准三、零 sorryAx。** f_last 接线（ⓓ）**BLOCKED**（预算止损，
按授权口径交到 f_last 前；剩余结构与可用件见 §2）。

## E4d-a-2 件表

| 件 | 陈述 | 用途 |
|---|---|---|
| `nextElOfIdxLast` | `s.idxOf x = s.length-1 → nextEl s x = s.head!`（s ≠ []） | ⓤ2 末位回绕 |
| `nextElAppendOfNotMem` | `x ∉ a → b.idxOf x + 1 < b.length → nextEl (a++b) x = nextEl b x` | ⓤ2 前缀剥离（`getD_append_right` 避免 dependent getElem） |
| `nextElAppendSingletonOfNotMem` | `a ≠ [] → x ∉ a → nextEl (a ++ [x]) x = a.head!` | ⓤ2 主形 |
| `z1NotMemF1Prefix` | `z1 ∉ [ra] ++ betwn r ra z1`（ra ≠ z1） | ⓤ1 |
| **`nextElF1Z1OfNe`** | **`ra ≠ z1 → nextEl f1 z1 = ra`** | ⓤ2 收口（f_last `ra ≠ z1` 支直接可用） |
| `betweenSelfNeNil` | `x ∈ r → r.Nodup → r ≠ [x] → betwn r x x ≠ []` | `ra = z1` 支的 `HD_BETWN1` 前置 |
| **`lastWindowEqEListZ1`** | **`(betwn f y z).getLast = eList z1`（窗口非空）** | **ⓑ**：`fList d1 = z`（`nextLastBetwn`+同面等表）∧ `fList (eList z1) = z`（`loopListSpine` z1 二择一，`prevRNotEqF` 排除一支）→ `fListInjDarts` |

**验收**：`cd /tmp/jcajydu-split1b && LEAN_PATH="$(cd <repo>/lean && lake env printenv LEAN_PATH)" \
  nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1E.olean JcajyduAqSplit1E.lean`
→ RC=0、0 error（`logs/split1e_r1_final.log`）；`patch_split1e.diff`（173 行新增、带
`lean/` 前缀）`git apply --check` **PASS**；主仓 tracked 零改动。

## §2 f_last 接线（ⓓ）剩余边界——**结构已钉死，~90-130 行**

已备齐的件：
- split.1 展开：`splitNormalListSpine` 的局部 `nd` 与 `ndSpine` 同体（E4b），
  `split.1 = new1.reverse ++ f1`（`new1 = (betwn f y z).map ndSpine |>.flatten`，
  `f1 = [nextEl r y] ++ betwn r (nextEl r y) z1 ++ [z1]`）——一条 `simp only
  [splitNormalListSpine, ndSpine]` 级引理（~10）；
- `getLast! split.1 = z1`：`List.getLast_append_of_right_ne_nil` + `getLast!EqGetLast`（~10）；
- `z1 ∉ new1`：E4d-a-1 `z1NotMemNew1` ✓；
- `ra ≠ z1` 支：`nextElF1Z1OfNe` ✓ + `nextElAppendOfNotMem`（消去 `new1.reverse` 前缀）
  + `lastNew1EqFList`（E4b）给 `LAST new1 = fList z1`（~25）；
- `ra = z1` 支：`f1 = [z1] ++ betwn r z1 z1 ++ [z1]`，`z1 ∉ betwn r z1 z1`（`notBetwn2`）
  ⇒ `idxOf z1 f1 = 0` ⇒ `nextEl f1 z1 = head (betwn r z1 z1) = nextEl r z1 = z`
  （`betweenSelfNeNil` ✓ + `HD_BETWN1`（TameList70 ✓，需 `r ≠ [z1]`：由 `y ∈ r`、`y ≠ z1`）），
  与 f_last 目标合流得 `z = fList z1`，撞 `prevRNotEqF` ⇒ **该支空**（~30-40）；
- 空窗支（`new1 = []`，即 `betwn f y z = []`）：`split.1 = f1`，
  `betwnNilNextOfNodup`（E2 ✓）给 `fList y = z`；`loopListSpine` y/z1 二择一 +
  `nextRNotEqF`/`prevRNotEqF` 排除 ⇒ `nextEl r y = fList (eList y)` 且
  `fList (eList z1) = z` ⇒ `fListInjDarts` 给 `y = eList z1` ⇒ `nextEl r y = fList z1`
  （~45-60；件全在树，纯装配）。
- ⚠ 空窗支还有一个前置：`new1 = [] → betwn f y z = []`（否则每块 `nd` 非空，
  `two_le_sz_of_restricted` ✓ + `ndSpineNeNil` ✓）——~15。

**估工**：ⓓ = 展开/末元（20）+ `ra≠z1` 支（25）+ `ra=z1` 支（35）+ 空窗支（60）
≈ **140**（若超 130 按授权先交 `ra` 两支、空窗支另批）。E4d-b（`aq3Concl`）20-30 不变。


---

# E4d-a-1（新批交付 2026-11-09）：`JcajyduAqSplit1D.lean`（159 行，5 件）——共享子树 ⓒ1

HEAD 基线：`9147c4ec`（E4c 落库版）｜ 工作目录：`/tmp/jcajydu-split1b/`
**结论：ⓒ1 共享子树 5 件全真证，RC=0、零 error、5 条探针 ⊆ 标准三、零 sorryAx。**
ⓤ1/ⓤ2/ⓑ/f_last 接线 **BLOCKED**（本批按编排者授权口径"ⓒ1 超预算先单交"，且
侦察出一个 E4d 原估**漏掉的必需支**，见 §2）。

## E4d-1 件表

| 件 | 陈述 | HOL 锚 | 说明 |
|---|---|---|---|
| `fListPowYtransNotMemFlatten` | `j < l'p → (fList)^[j+1] l'y ∉ flatten N` | `f_list_power_ytrans_not_mem_flatten_v0` AQ1:261 | min_num 极小性直投（6 行；确认 E4b 勘误） |
| `nodeEqFstSet` | `node d = {d' ∈ darts │ d'.1 = d.1}`（d ∈ darts） | `GoodListNodesTl` 展开 | node 首点刻画（`szEqNodeCard` 内部 hnode 独立化） |
| `ndSpineFstEq` | `x' ∈ nd x → x'.1 = x.1` | —— | node 幂同首点（`nListPowEqNodeMapPow` + ②） |
| `windowFstNotMemNFlatten` | `d ∈ betwn f y z → d.1 ∉ (flatten N).map FST` | **`betwn_not_in_fst_flatten`** AQ1:1247 | `indexfBetwn` 给 d = f^j y（j<l'p）⇒ d ∉ flatten N（①）；若 d1.1=d.1（d1∈flatten N）则 d ∈ node d1（②）→ normal_list node 闭包给 d ∈ flatten N，矛盾 |
| `z1NotMemNew1` | `z1 ∉ new1` | AQ1:1434-:1448 | new1 元素 = 窗口 darts 的 node 幂（③）首点 ∉ flatten N 首点表（④）；`z1 ∈ r ⊆ flatten N` |

**验收**：`cd /tmp/jcajydu-split1b && LEAN_PATH="$(cd <repo>/lean && lake env printenv LEAN_PATH)" \
  nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1D.olean JcajyduAqSplit1D.lean`
→ RC=0、0 error（`logs/split1d_r1_final.log`）；补丁 `patch_split1d.diff`（159 行新增、
带 `lean/` 前缀）`git apply --check` **PASS**；主仓 tracked 零改动。

## E4d 余额（BLOCKED）与**估计更正**

### §1 新发现的必需支（E4d 原估漏项）：`nextEl r y ≠ prevEl r z`

`ⓤ1 z1 ∉ f1.dropLast` 的一个子支是 `ra ≠ z1`（`ra = nextEl r y`，`z1 = prevEl r z`）。
若 `ra = z1`，则 `f1 = [z1] ++ betwn r z1 z1 ++ [z1]`，`z1` 在 f1 头尾各一次，
`idxOf z1 split.1 = |new1| ≠ len−1`，于是 `nextEl split.1 z1 = head (betwn r z1 z1) = nextEl r z1 = z`，
而 `prevRNotEqF` 说 `fList L z1 ≠ z` ⇒ **该支使 f_last 结论为假**，故必须排除。

两条排除路线：
- **(A) FST 路线（HOL 原路，90-120 行）**：`ra = z1` ⇒ `FST ra = FST z1`，而
  `FST ra = FST y`（HOL `FST_EQ_NEXT_YTRANS_v0` AQ1:851）+ `FST z1 = FST z`
  （HOL `FST_EQ_PREV_ZTRANS_v0` AQ1:796）⇒ `FST y = FST z`，撞 `QRDYXYJ_list` 末合取
  （AQ1 用 tame_list.hl:10316 `~(FST l'y = FST l'z)`）。
  **树内现状**：`qrdyxyjList` 已在 TameList18:212，但带 3 个 Skolem 证明参
  （`hnf : IsNormalFamily`/`hmk : IsMarked`/`hl : ∉ finalLoops`），需另配供给；
  `FST_EQ_NEXT/PREV_ZTRANS` 与 `(fList d).1 = d.2`、同面首点互异**均不在树**。
- **(B) 证明内闭合（推荐，35-55 行）**：不必单独证 `ra ≠ z1`；在 f_last 的
  `new1 ≠ []` 支里对 `ra = z1` 直接算 `nextEl split.1 z1 = z`（`idxOf z1 split.1 = |new1|`，
  用 ⓒ1d 的 `z1 ∉ new1` + `betwn r z1 z1` 的头部 = `nextEl r z1`），
  则由 f_last 目标得 `fList L z1 = z`，撞 `prevRNotEqF` ⇒ 该支空。
  需新件：`betwnSelfHead`（`betwn r x x` 非空时头部 = `nextEl r x`，~15-20）+
  `idxOf` 计算（~20-30，与 ⓤ2 共用）。

### §2 剩余件与修正估工

| 件 | 内容 | 估行 | 备注 |
|---|---|---|---|
| ⓤ2 `idxOfSplit1Z1` | `z1 ∉ split.1.dropLast → split.1.idxOf z1 = split.1.length − 1` → `nextEl split.1 z1 = head!` | 30-45 | 与 (B) 共用大半 |
| `betwnSelfHead`（若走 B） | `betwn r x x` 非空 ⇒ head = `nextEl r x` | 15-20 | |
| ⓑ `d1 = eList z1` | `new2.getLast = eList z1`：`fList d1 = z`（`nextLastBetwn`+`findFaceDarts_congr_of_mem`）+ `fList (eList z1) = z`（`loopListSpine` z1 + `nextElPrevElZ` + `prevRNotEqF`）+ `fListInjDarts` | 45-65 | 原估准确（无新件） |
| ⓓ f_last 接线 | `getLast! split.1 = z1`（`List.getLast!_append`）→ `nextEl split.1 z1 = head!`（ⓤ2）→ `head! = LAST new1`（`new1 ≠ []`，已落 `lastNew1EqFList`）/ 空窗支链（`betwn f y z = []` ⇒ `fList y = z`；`loopListSpine` y,z1 二择一 + `nextRNotEqF`/`prevRNotEqF` 排除 + `fListInjDarts` 给 `nextEl r y = fList z1`，50-60） | 90-130 | 空窗支是新增块（HOL AQ23:344-:420 同款） |
| ⓔ `aq3Concl` | 全式装配（split.2 槽 `aq3Split2FLastClean` + split.1 槽 + `s ∈ N` 槽） | 20-30 | 两槽同口径：都调 `splitNormalListSpine L r (findFaceDarts L (lYSpine L r x)) (lYSpine L r x) (prevEl r (lZSpine L N r x))`，split.2 = `.2`、split.1 = `.1` |
| — | **E4d 余额合计** | **200-290** | 拆 E4d-a-2（ⓤ2+`betwnSelfHead`+ⓑ+ⓓ，180-260）与 E4d-b（ⓔ，20-30） |

**建议**：E4d-a-2 走 (B) 路线（省 FST 三件 ~90-120），先落 ⓑ（无新件、独立可验），
再落 ⓤ2/`betwnSelfHead`，最后 f_last 两分支接线。


---

# E4c（新批交付 2026-11-09）：`JcajyduAqSplit1C.lean`（190 行，2 件）

HEAD 基线：`fb3ad896`（E4b `07ab2994` 落库版）｜ 工作目录：`/tmp/jcajydu-split1b/`
**结论：`nextRNotEqF`（AQ1:612）+ `prevRNotEqF`（AQ1:690）全真证，RC=0、零 error、
两条 `#print axioms` = `[propext, Classical.choice, Quot.sound]`、零 sorryAx。**
比 HOL 路线短得多、零新几何件（HOL 两件 ~80 行 SML 索引机，Lean 140 行证明体）。

## E4c-1 件表

| 件 | 陈述 | HOL 锚 | 证体路线 |
|---|---|---|---|
| `nextRNotEqF` | `nextEl r (l'y) ≠ fList L (l'y)` | `next_r_not_eq_f_v0` AQ1:612 | **偏离集非空直证**：¬final 给 `u ∈ r` 使 `fList u ≠ nextEl r u`；`u ≠ x`（marked 排除）；`indexfN` 给 `u = (nextEl r)^[k] x`（k≥1）⇒ `k−1 ∈ {m | (nextEl r)^[m+2] x ≠ fList ((nextEl r)^[m+1] x)}`；`Nat.sInf_mem` 得 `l'm` 在该集 ⇒ 与 `lYRepPower`（`l'y = (nextEl r)^[l'm+1] x`）合流即结论。省掉 HOL 的 `next_mark_mem_r_trans_v0`/`MIN_LEAST`/`indexf_n` 三件 |
| `prevRNotEqF` | `fList L (prevEl r (l'z)) ≠ l'z` | `prev_r_not_eq_f_v0` AQ1:690 | `fList z1 = z` ⇒ 同面等表链 `face z1 = face z = face y`（`findFaceDarts_congr_of_mem`）⇒ `z1 ∈ f`、`nextEl f z1 = z`；`nextElIndexf`（`1 < |f|` 由 y≠z 两成员）给 `indexf z1 z f = 1`；`indexfYtransSucLp` + `indexfAddRight` 给 `indexf y z1 f = l'p`；两支：`l'p=0` → `y=z1`、`fList y = z`、`nextEl r y = z` 撞 `nextRNotEqF`；`l'p≥1` → `z1 = (fList)^[l'p] y ∉ r` 撞 `z1 ∈ r`。HOL 的 `sizel f` 三分叉被 `l'p` 两支替代 |

**依赖方向**：`prevRNotEqF` 的 `l'p=0` 支吃 `nextRNotEqF`（与 HOL 同序：AQ1 文件里
`next_r_not_eq_f_v0` 在前、`prev_r_not_eq_f_v0` 在后，后者证体第 ~779 行调用前者）。

**验收**：`cd /tmp/jcajydu-split1b && LEAN_PATH="$(cd <repo>/lean && lake env printenv LEAN_PATH)" \
  nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1C.olean JcajyduAqSplit1C.lean`
→ RC=0、0 error（`logs/split1c_r2_final.log`）；补丁 `patch_split1c.diff`（190 行新增，
带 `lean/` 前缀）`git apply --check` **PASS**；主仓 tracked 零改动。

## E4d 侦察结论（编排者两问的答复，先于动笔）

### ① `f_list_power_ytrans_not_mem_flatten_v0` 的规模——**勘误：不是大件，~6-10 行**

HOL 证体只有 9 行（AQ1:261-:275）：它是 `l'p` 的 min_num 极小性直接搬到
`N.flatten`（`l'p := minNumSpine {p | (fList)^[p+1] l'y ∈ N.flatten}`），
与已落 `fListPowYtransNotMem`（r 版，JcajyduAqZIndexf:188，证体 8 行）**同构**：

```lean
theorem fListPowYtransNotMemFlatten (L : fgraph ℕ) (hL : GoodList L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedListSpineFull hL N r x) :
    ∀ j : ℕ, j < lPSpine L N r x → (fList L)^[j + 1] (lYSpine L r x) ∉ N.flatten := by
  intro j hj hmem
  exact absurd (Nat.sInf_le hmem) (by omega)
```

⇒ **< 120 行，不需要单批**，直接并入 E4d。
（E4b DELIVERY §4-ⓒ 里把它估成 50-70 是**错的**，此处更正。）

### ② "z1 唯一出现"替代 vs 全 `uniqFstSplitNorm`——**只省 ~40-60 行，不是"省一半"（更正 E4b §4-ⓒ 的判断）**

关键更正：`uniqFstSplitNorm` 的**贵不在**每块 `nd` 的 Nodup / 块间不交（那部分可省 ~40-50），
**贵在共享子树**——"窗口 darts 的首点不出现在 `N.flatten` 的首点表里"。这条对替代路线**同样必需**：
`new1` 的元素都是窗口 darts 的 node 幂（首点相同，靠 E4b 的 `szEqNodeCard` node 刻画），
而 `z1 ∈ r ⊆ N.flatten`，故 `z1 ∉ new1` 必须走同一条 FST 排除。

| 子件 | 内容 | 估行 | 两条路线 |
|---|---|---|---|
| ⓒ1a `fListPowYtransNotMemFlatten` | 见上 | 6-10 | 共享 |
| ⓒ1b `windowFstNotMemNFlatten` | `d ∈ betwn f y z → d.1 ∉ (N.flatten.map Prod.fst)`：`indexfBetwnEq` 给 `d = f^{j+1} y`（j<l'p）⇒ d ∉ N.flatten（ⓒ1a）；若 `d.1 = d1.1`（d1∈N.flatten）则 d ∈ node d1（node 刻画）→ normal_list 的 node 闭包给 d ∈ N.flatten，矛盾 | 45-60 | 共享 |
| ⓒ1c `new1NodeFst` | `nd x` 的元素与 x 首点相同（`nListPowEqNodeMapPow` + nodeMap 成员 + node 刻画，E4b 已落） | 10-15 | 共享 |
| ⓒ1d `z1NotMemNew1` | `z1 ∉ new1`（ⓒ1b+ⓒ1c + `z1 ∈ r ⊆ N.flatten`） | 25-35 | 共享 |
| ⓤ1 `z1NotMemF1DropLast` | `z1 ∉ f1.dropLast`（`uniqBetwn`+`notBetwn2`+`nextEl r y = z1` 支 case split） | 30-45 | 仅替代 |
| ⓤ2 `nextElSplit1IdxOf` | `split.1.idxOf z1 = split.1.length − 1` → `nextEl split.1 z1 = head!` | 20-30 | 仅替代 |
| ⓝ1 `ndSpineNodup` | 每块 `nd` Nodup（`injOrbit_of_lt_ncard` + `sz = ncard`） | 25-35 | 仅全 Nodup |
| ⓝ2 `ndBlocksDisjoint` | 不同窗口 darts 首点互异（f 来自 `listPairs` of Nodup 行） | 15-20 | 仅全 Nodup |
| ⓝ3 `uniqFstSplitNorm` | 总装（`uniqAppendBetwn`/`nextElAppendLastOfNodup` 均已落） | 25-40 | 仅全 Nodup |

- **全 Nodup 路线**：ⓒ1(85-120) + ⓝ1-3(65-95) ≈ **150-215**；
- **替代路线**：ⓒ1(85-120) + ⓤ1-2(50-75) ≈ **135-195**；
⇒ 替代省 **~15-35 行**（不是我 E4b 说的"省一半"）。**建议仍走替代**（少一个归纳/轨道件，
证明面更浅），但预算应按 135-195 估。

### ③ E4d 建议拆批（总 220-320 → 修正为 175-270）

- **E4d-a**（~140-190）：ⓒ1 + ⓤ1-2 + f_last 接线（`getLast! split.1 = z1` +
  `nextEl split.1 z1 = head!` + `head! = LAST new1`/空窗支 + 已落 `lastNew1EqFList`）
  + ⓑ 的 `d1 = eList z1`（`fList d1 = z` + `fList (eList z1) = z` + `fListInjDarts` + `prevRNotEqF`，~45-65，
  现在比 E4b 估计便宜，因为 `prev/nextRNotEqF` 已由 E4c 落地）；
- **E4d-b**（~20-30）：`aq3Concl` 全式（split.2 槽 `aq3Split2FLastClean` + split.1 槽 + `s ∈ N` 槽）。
- 单文件仍 ≤450 可行；若 ⓒ1 超预算就先只交 ⓒ1（共享子树），E4d-b 押后。


---

# DELIVERY — lane `jcajydu-split1b`（AQ/E4b 第一批：`aq3Concl` split.1 支的幂循环机核）

日期：2026-11-09 ｜ HEAD 基线：`2427169b`（E4a `lastRange` 落库版）｜ 工作目录：`/tmp/jcajydu-split1b/`
**本批结论：15 声明全真证、RC=0、全标准三零 sorryAx。** E4b 的**类型层前置已判定（无层差）**，
幂族四件 + `countNodeFace` + `sz=node ncard` 新桥 + **`LAST new1 = f_list L z1` 全链**落地。
`f_lastSpine L split.1` 与 `aq3Concl` 全式 **BLOCKED**（精确缺口见 §4，按 AGENTS §7 止损）。

## 0. `countNodeFace` 类型层判定（工单要求"动笔前先核、报一句结论"）

**结论：无层差——HOL `count_node_face` 的 `L` 与 Lean `fgraph ℕ` 是同一层（顶点面表），直落不需要桥。**

- HOL 原文（`Hojodcm.hl:607-626`）：
  `!L. uniq L /\ all uniq L ==> sizel(filter (\t. t = FST (d:A#A)) (flatten L)) = sizel (filter (MEM (FST d)) L)`。
  filter 比较在 **`A`** 上做（`t = FST d`），故 `flatten L : A list`、`L : ((A)list)list` = **顶点面表**；
  右式 `filter (MEM (FST d)) L` 取的是"含该顶点的面行数"。
- HOL 的 `good_list` 签名自带同证（`tame_defs2.hl:31-36`：`!(L:((A)list)list). good_list L <=> ...`）。
- 本树同层：`Kepler/Graphs/PlaneGraphIso.lean:80` `abbrev fgraph (α) := List (List α)`，
  故 `fgraph ℕ = List (List ℕ)`（顶点表）；dart 是派生量 `listOfDarts L = (L.map listPairs).flatten`
  （`Assembly/GoodListDefs.lean:34-38`）。**全树不存在 `(A#A) list list` 形的 fgraph**。
- E4a 交班里的"疑为顶点表层 vs fgraph 层"担心基于把 HOL `L` 读成 `(A#A) list list`；按 HOL 定义本身
  就是顶点表，**两层合一**。`countNodeFace` 已按此直落（`hojodcm` 的 `LIST_INDUCT` 两分支）。

## 1. 交付清单（`JcajyduAqSplit1B.lean`，366 行；15 声明 = 9 组）

| # | 件 | 陈述（Lean 形） | HOL 锚 / 说明 |
|---|---|---|---|
| 1 | `nListMemDarts` | `d ∈ listOfDarts L → nList L d ∈ listOfDarts L` | `list_ext_power_in_darts` 单步核（`bijOn_nList.1`） |
| 2 | `nListPowEqNodeMapPow` | `(nList L)^[k] d = (nodeMap^k) d`（d ∈ darts） | **`Lebhirj.n_list_ext_n_list_power`**（×19 零命中件）；归纳 + `nodeMap_hypermapOfList` |
| 3 | `nodeMapSymmEqFList` | `nodeMap.symm d = fList L (eList d)`（d ∈ darts） | **`inverse_n_list_ext`** 环回；`inverse_hypermap_maps.2.1` + edge/face 两桥 |
| 4 | `nodeMapPowPredEqFList` | `(nodeMap^(node.ncard−1)) d = fList L (eList d)` | **`lemma_node_cycle`** 终点合流；`pow_card_node_apply_self` + 逆元唯一性 |
| 5 | `fListInjDarts` | `fList L y = fList L z ↔ y = z`（y,z ∈ darts） | **`F_LIST_INJ`**（AQ23:210）＝`bijOn_fList.2.1` |
| 6 | `countNodeFace` | `sizel(flatten L │filter (=v)) = sizel(L │filter (v∈·))` | **`Hojodcm.count_node_face`**（HOJODCM:607）；`uniq L`+逐面 `uniq`，两分支 `lenFilterEqOfNodup` |
| 7 | `countDartsFst` | `sizel(darts │filter (.1=v)) = sizel(flatten L │filter (=v))` | **新桥件**（`listPairs l = l.zip (l.drop 1 ++ l.take 1)` 的 fst-count 运输） |
| 7 | `szEqNodeCard` | `sizel(flatten L │filter (=d.1)) = (node d).ncard`（d ∈ darts） | **新桥件**：`GoodListNodesTl` 给 `node d = {d' ∈ darts │ d'.1 = d.1}`，再 `countDartsFst` + ncard↔toFinset |
| 7 | `two_le_sz_of_restricted` | `IsRestricted → 2 ≤ sz x.1`（x ∈ darts） | `IsRestricted.nodeNondegenerate` + `nodeNondegenerate_two_le` + `szEqNodeCard` |
| 8 | `ndSpine` | `def ndSpine L x = (range' 1 (sz x.1 − 1)).map (fun i => (nList L)^[i] x)` | `splitNormalListSpine` 的**局部 `nd` 独立形**（新 def，与新语义 `5628f300` 逐字同体；f_last 可直接 `simp [splitNormalListSpine, ndSpine]` 对接） |
| 8 | `ndSpineNeNil` | `2 ≤ sz x.1 → ndSpine L x ≠ []` | `range'` 长度 ≥ 1 → map 非空 |
| 8 | `lastNdSpine` | `(ndSpine L x).getLast! = (nList L)^[sz x.1 − 1] x` | **`LAST_UPT`/`LAST_MAP` 链**：E4a `lastRange` + `List.getLast_map` |
| 8 | `lastNdSpineEqFList` | `(nList L)^[sz d.1 − 1] d = fList L z1`（d = eList z1） | **循环合流**：② + ⑦ + ④ + `eList∘eList=id` |
| 9 | `getLast?_flatten_of_ne`（private） | `l.flatten.getLast? = (l.getLast hl).getLast?`（外层/每块非空） | **`LAST_FLATTEN_2` 的 Option 形**（零证明参搬运，绕开 dependent-rewrite） |
| 9 | `lastFlattenMapNdSpine` | `LAST ((new2.map nd).flatten) = LAST (nd (LAST new2))` | **`LAST_FLATTEN_2` + `LAST_MAP`** 的组合（`new2 ≠ []` + 每块非空） |
| 9 | **`lastNew1EqFList`** | **`LAST new1 = f_list L z1`**（`new2 ≠ []`、每块非空、`LAST new2 = e_list z1`） | **HOL AQ23:502-:669 的循环合流内核**：⑨+⑧ 三段 |

**验收口径**：`cd <lane> && LEAN_PATH="$(cd <repo>/lean && lake env printenv LEAN_PATH)" \
  nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1B.olean JcajyduAqSplit1B.lean`
→ **RC=0、零 `error` 行**；15 条 `#print axioms` 全 ⊆ `[propext, Classical.choice, Quot.sound]`、零 `sorryAx`
（r7 终验全文见 `logs/build_r7_final.log`）。`git apply --check` **PASS**；主仓 tracked 零改动。

## 2. 路线差异（相对交班设计）

1. **`dart_of_card_node` BIJ 路线 → 计数桥**。设计表把 `countNodeFace` 视为"sz 的 flatten-filter ↔ facesAt 计数"。
   实际 f_last 需要的是 `sz d.1 = (node d).ncard`（HOL 用 `dart_of_card_node` 的 `BIJ (dart_of L · v)` +
   `BIJ_CARD`）。本批改用**纯计数**：`szEqNodeCard = countDartsFst ∘ (GoodListNodesTl ⟹ node d = {首点=d.1 的 darts})`。
   好处：不需要 `dart_of`/`facesAt_list`/`BIJ_CARD` 任何新件；`countNodeFace` 只作对账面（两式合成即 EQUAL）。
2. **`nd` 独立化**：`splitNormalListSpine` 的 `nd` 是局部 `let`，无法在定理里点名；新增 `ndSpine`（同体 def）
   作 f_last 的对接面，避免后续车道重写 `range'/sz` 表达式。
3. **`LAST new1` 链全落（比设计多走一步）**：设计的"lastRange + lastFlatten2 + lastMap 新语义"三步
   在 Lean 里被拆成 `getLast?_flatten_of_ne`（`LAST_FLATTEN_2` 的 `getLast?` 形——**Option 化绕开
   `getLast` 证明参的 dependent-rewrite**，实测 `rw` 在 `(map nd).getLast hmapne` 上必炸）+
   `lastFlattenMapNdSpine` + `lastNdSpine` + `lastNdSpineEqFList`，四件合成
   **`lastNew1EqFList : LAST new1 = f_list L z1`**（`d1 = e_list z1` 前提下）。

## 3. 探针原文（r7 终验）

```
'Kepler.Text.TameSpine.nListMemDarts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.nListPowEqNodeMapPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.nodeMapSymmEqFList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.nodeMapPowPredEqFList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.fListInjDarts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.countNodeFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.countDartsFst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.szEqNodeCard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.ndSpine' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TameSpine.ndSpineNeNil' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TameSpine.lastNdSpine' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TameSpine.lastNdSpineEqFList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.lastFlattenMapNdSpine' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TameSpine.lastNew1EqFList' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.two_le_sz_of_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. 未了清单（BLOCKED，缺口精确到件 + 修法）

f_last `split.1` 的剩余链条（`split.1 = new1.reverse ++ f1`，`f1=[nextEl r y]++betwn r (nextEl r y) z1++[z1]`，
`d1 = LAST (betwn f y z)`，`z1 = prevEl r z`）：

- ⓐ **（已在本批落地）** `LAST new1 = f_list L z1`（`lastNew1EqFList`）：前提是
  `new2 = betwn f y z ≠ []`、每个窗口块 `nd` 非空（`two_le_sz_of_restricted` + `IsRestricted` 供给）、
  以及 **`d1 = LAST new2 = e_list z1`**——最后这条是下面的 ⓑ。
- ⓑ **`d1 = eList z1`**（HOL `F_LIST_INJ` + `next_last_betwn` + `prev/next_r_not_eq_f` 的汇合）：
  `fList L d1 = fList L (eList z1)` 由 `fListInjDarts`（✅已落，件 5）归约到 `d1 = eList z1`；
  HOL 是反方向从 `f_list L z1 = z`/`next_el r y = f_list L y` 的排除走，需：
  - **`prevRNotEqF`**（AQ1:612，~50-70）：`fList L z1 ≠ z`。逐条对应已具备：`pplhuljV0`（AQ/ZIndexf ✅）、
    `indexfYtransSucLp`（✅）、`fListPowYtransNotMem`（✅）、`indexfN`/`indexfAddRight`/`nextElIndexf`
    （TameList3:471/:239/:419 ✅）、`zMemRtransClean`（✅）、`loopListSpine`（✅）。HOL 的
    `sizel f` 三分叉（0/1/>1）在 Lean 用 `Nat.eq_zero_or_pos` + `List.length_eq_one_iff` 等价形。
  - **`nextRNotEqF`**（AQ1:690，~50-70）：`nextEl r y ≠ fList L y`。同套原料 + `uniqBetwn` +
    `findFaceDarts_congr_of_mem`；HOL 末尾用 `F_LIST_INJ` 现在有 Lean 版（件 5）。
  - 空窗支（`betwn f y z = []`）的 f_last 只需这两个排除 + `betwnNilNextOfNodup`（E2 ✅）+
    `fListInjDarts`（✅）+ `nextElAppendLastOfNodup`（E2 ✅），**不需要** uniqFstSplitNorm。
- ⓒ **`uniqFstSplitNorm`**（AQ1:1373，~150-200 行，最大的坑）：`split.1.Nodup`。它在 f_last 里只为
  `nextEl split.1 z1` 的 `idxOf` 服务（`z1` 必须在 `split.1` 中只出现一次且在末位；等价形 `split.1.idxOf z1 = len-1`）。
  前置三件全部不在树里：
  - HOL `uniq_flatten_map_upt_betwn`（AQ1:1135）：每块 `nd` 幂不重复（`injOrbit_of_lt_ncard` +
    `pow_card_node_apply_self` 的 Lean 对等物 **✅ 已有**）+ 块间不交（首点不同；窗口 darts 首点互异
    因 `all uniq L`）。HOL 还吃 `betwn_in_dart`/`EQ_LIST_NODE_HY`/`lemma_node_identity`/
    `simple_hypermap` 的 `node∩face={d}`——Lean 有 `Hypermap.simple` 与 `face_of_list` 类件，**需先普查**。
  - HOL `node_betwn_not_in_rtrans`（AQ1:1339）：窗口 darts 的 node 与 r 不交。依赖
    `FST_EQ_UPT_FLATTEN`（HOL 用 `lemma_via_node_map` + `FST_N_LIST_POWER`）与
    `betwn_not_in_fst_rtrans ← betwn_not_in_fst_flatten ← f_list_power_ytrans_not_mem_flatten_v0`
    ——**后者是 flatten-N 强化版，本树只有 r 版（`fListPowYtransNotMem`），必须新证（~50-70）**。
  - `MEM_hypermap_of_list_node` 之类 node-成员桥（Lean 侧 `node` = `orbitMap nodeMap`，可用
    `orbitMap_eq_of_mem` + `mem_darts` 直接做）。
  **更低成本的替代**（建议下一车道优先试）：不证全 `Nodup`，只证
  `z1 ∉ new1`（用 ②的 node∩r 不交）∧ `z1 ∉ f1.dropLast`（`uniqBetwn` + `notBetwn2` + `nextEl r y ≠ z1`
  的 `y1=z1` 支排除——HOL 在 AQ1:1425 也做同一 case split）。两件合计估 60-90 行，比全 `Nodup` 省一半。
- ⓓ **`f_lastSpine L split.1`**（~40-60 行，= ⓑ+ⓒ 的接线 + 已落 `lastNew1EqFList`）：`getLast! split.1 = z1`（`List.getLast!_append`
  + f1 末元）→ `nextEl split.1 z1 = head! split.1`（`nextElAppendLastOfNodup`，吃 ⓒ 的 `idxOf` 事实）
  → `head! split.1 = LAST new1`（new1≠[]）或 `= nextEl r y`（空窗支，走 ⓑ）→ 已落
  `lastNew1EqFList` 给 `= fList L z1`。
- ⓔ **`aq3Concl` 全式**（~20-30 行）：`ntrans1` 展开 + `memReplaceCases` 双源，`split.2` 槽已由
  `aq3Split2FLastClean`（✅ 落库）供给；`s ∈ N` 槽由 `normal_list` 的 `fLastSpine` 合取供给；只差 split.1 支（= ⓓ）。

**估工**：ⓑ 100-140 + ⓒ(替代路线) 60-90 + ⓓ 40-60 + ⓔ 20-30 ≈ **220-320 行**（一个文件 ≤450 可行；
建议 E4c = ⓑ（`prev/nextRNotEqF` + `d1 = eList z1`），E4d = ⓒ+ⓓ+ⓔ 两笔）。

## 5. 雷区（本批实测，写进交接）

1. **错误仍入环境并带 `sorryAx`**：Lean 对"有未解目标"的声明会以 `sorryAx` 落环境——**即使文件里只有
   另一处 error**，`#print axioms` 也会对**该错误声明及其下游**报 `sorryAx`。本批首轮就是因此把
   `countDartsFst/szEqNodeCard` 误报成债。**规程**：先确保 `error` 计数为 0（`grep -c error logs/...`），
   再看 axioms；两者缺一不算验收。
2. **`Set.ncard_eq_toFinset_card` 的 autoParam 会静默插 `sorryAx`**（Finiteness 解不出时）。必须显式给
   `(Finset.finite_toSet _)`，并再用 `ext x; simp` 把 `(finite_toSet F).toFinset = F` 显式化。
3. **`rw` 在部分目标上只重写首个匹配**（本机 Lean 实测）：`(a::l).length` 两侧都出现时只改一侧。
   一律改 `simp only [List.length_cons, ...]` 再 `omega`。
4. **`if_pos`/`if_neg` 的隐参推断会按期望类型选错命题**（`v ∈ l` vs `decide (v ∈ l) = true`）：
   必须显式 `(c := ...)`；`decide (p) = true` 的证明用 `decide_eq_true hp`（`simp [hp]` 不保证）。
5. **`simpa using h` 不能做 beta-归约后的 `rw` 目标**：`nodesOfListSet` 的成员形是
   `(fun x => {..|x}) x = H.node d`，`rw` 匹配不到 `{..|x}`；先
   `have hxeq' : {..|x} = H.node d := hxeq` 再用。
6. **`-o` 与 root 限制**：`lean -o <path> <绝对路径 /tmp/...>` 会被拒（"input file must be contained in
   root directory"）。本批用法：`cd /tmp/jcajydu-split1b && LEAN_PATH="$(cd <repo>/lean && lake env
   printenv LEAN_PATH)" lean -o build/.../F.olean F.lean`，olean 落在 /tmp 的 `build/`（交付件）。
7. 泛型 binder：`countNodeFace` 的 `[DecidableEq]`、`lengthFilterFstZip` 的 `[DecidableEq]` 是本树必需
   （HOL 无此伪参，记档）；`countDartsFst` 的 `ih` 会被 `simp only [listOfDarts]` 展开后失效（linter 提示
   unused），现证走 simp 自动闭包。

## 6. 复跑命令

```bash
# 岛编译（RC=0）
cd <repo>/lean && LP="$(lake env printenv LEAN_PATH)" && cd /tmp/jcajydu-split1b
LEAN_PATH="$LP" nice -n 19 ~/.elan/bin/lean -o build/Kepler/Text/TameSpine/JcajyduAqSplit1B.olean \
  JcajyduAqSplit1B.lean; echo RC=$?
# 公理审计（13 条，见 audit.lean 头注的落库后跑法）
LEAN_PATH="$LP" nice -n 19 ~/.elan/bin/lean <含 #print axioms 的副本>
# 补丁
cd <repo> && git apply --check ~/c17_backup/lane_snapshots/jcajydu-split1b/patch_split1b.diff
```

## 7. 记账与纪律自查

- 行数 366 ≤ 450 ✓（单文件）；15 声明 = 9 组（设计表 9 项中：幂族 ✓、`countNodeFace` ✓ + 额外 3 桥件、
  `fListInjDarts` ✓、**`LAST new1` 全链 ✓**；`prev/nextRNotEqF`/`uniqFstSplitNorm`/f_last 接线/`aq3Concl` ✗ 见 §4）。
- 编译轮次：r1（装配语法）→ r2（`if_pos` 显式 c）→ r3（`length_cons` 单侧 + `eList` 对合）→ r4（`simp only` 收口）→
  r5（13 件终验）→ r6（+⑨ 三件）→ r7（终验，RC=0/0 error/15 探针）。**机械类**轮次，无"需新几何定义"信号，
  §7 结构性止损未触发；真正止损点是 §4 的量级（220-320 行 ≫ 本批剩余预算）。
- 主仓 tracked 零改动、主仓树零写入（patch 交付）；单编译串行 + `nice -n 19`；无 `lake build`/
  `auto_gate.sh`/仪器 ✓；零 sorry/admit/native_decide/axiom ✓；注释深度 0（2 组 `/- -/`，正文无字面 `-/`）✓。

---

## 给 aqfin 的交接备注（2026-11-09，最新；本车道收尾核对，**可执行细节**）

> 由 `jcajydu-split1b` 在退役前逐条 `#check` 核对（HEAD `374ee1ec`）。工单若与本备注冲突，以本备注为准。

### ① 段3 否证支：`nextElPrevElUniq` 的准确名字与前提

- **名字是 `nextElPrevElUniq`**（工单里的 `nextElPrevElUni` 少一个 `q`），定义在
  `Kepler/Text/TameSpine/JcajyduRed2Trans.lean:94`，已在 `Split1F` 的闭包里。
- 完整签名：
  ```lean
  nextElPrevElUniq : ∀ {α} [BEq α] [LawfulBEq α] [DecidableEq α] {s : List α},
      s.Nodup → ∀ (x : α), nextEl s (prevEl s x) = x
  ```
  **前提只有 `s.Nodup`，没有成员性前提**（HOL `Seq2.next_prev_id` 的弱化形）。
  段3 用法：`nextElPrevElUniq hrnd z : nextEl r (prevEl r z) = z`（`hrnd : r.Nodup`）。
- 段3 另外两个前提的取法（`nextElF1Z1OfEq` 要求 `hz1 : z1 ∈ r`、`hz1z : z1 ≠ z`、`hz : z ∈ r`）：
  - `z1 ∈ r`：`prevEl_mem_of_mem hzr`（`hzr : z ∈ r` 由 `zMemRtransClean …` 供）；
  - `z1 ≠ z`：反证 —— 若 `prevEl r z = z`，则 `nextEl r z = z`（上一条），
    由 `nextElRefl (s := r) hzr hnext hrnd : r = [z]`（`TameList3.lean`，签名
    `x ∈ s → nextEl s x = x → s.Nodup → s = [x]`），与 `y ∈ r`、`y ≠ z`
    （`ytransMemRtrans` + `hqymrtx3List`）矛盾。

### ② 段4 空窗支：`loopListSpine` 二择一的**具体两支结论形式**

- 定义（`TameList5.lean:116-117`）：
  ```lean
  def oneStepListSpine (L) (x y) : Prop := y = fList L x ∨ y = fList L (eList x)
  def loopListSpine (L) (s) : Prop := ∀ x ∈ s, x ∈ listOfDarts L ∧ oneStepListSpine L x (nextEl s x)
  ```
- 所以 `hloop : loopListSpine L r`、`hx : x ∈ r` 处取 `(hloop x hx).2`，**结论恒为**
  ```lean
  nextEl r x = fList L x  ∨  nextEl r x = fList L (eList x)
  ```
  （方向：`y = fList L x` 里的 `y` 是 `oneStepListSpine L x (nextEl r x)` 的第二参，
  即 `nextEl r x`；**不是** `fList L x = nextEl r x` 的颠倒形。）
- 段4 的两处用法（与 `lastWindowEqEListZ1` 里已跑通的同款）：
  - 在 `y` 处：第一支 `nextEl r y = fList L y` 直接被 **`nextRNotEqF`** 排除
    （该件结论正是 `nextEl r y ≠ fList L y`，方向对齐），故 `nextEl r y = fList L (eList y)`；
  - 在 `z1` 处：先 `rw [hnextz1] at h1`（`hnextz1 : nextEl r z1 = z`）得
    `z = fList L z1 ∨ z = fList L (eList z1)`；第一支被 **`prevRNotEqF`**
    （`fList L z1 ≠ z`）排除，第二支取 `h1.symm : fList L (eList z1) = z`
    （注意是 **`.symm`**，`lastWindowEqEListZ1` 证体里就是这么收的）。
  - 取 `hloop` 本身：`hm.1.2.1.2.2.2.1 r hm.1.2.2.1`（`NormalListSpine` 第 4 合取，作用到 `r ∈ N`）。

### ③ 段2：`lastWindowEqEListZ1` → `d1 = eList z1` 是否需要额外中间步

- **不需要任何中间步/额外前提**：该件的结论**本身就是**
  `(between (findFaceDarts L (lYSpine L r x)) (lYSpine L r x) (lZSpine L N r x)).getLast hne
     = eList (prevEl r (lZSpine L N r x))`，
  即 `d1 = eList z1` 的直接形。`fListInjDarts` 的两向合流已在该件**内部**完成，调用方不用再碰。
- 但有三条**可执行前提/坑**：
  1. **`hne` 必须与 `lastNew1EqFList` 用的是同一个证明项**。两件都带显式 `hne : new2 ≠ []`
     参数；若调用方用不同证明项，用 `List.getLast_congr hne₁ hne₂ rfl` 桥（`getLast` 的
     证明参是 Prop，实际不会被 defeq 卡死，但 syntactically 对齐最省事：`have hne := …` 一次绑好）。
  2. **`new2` 的定义差一个 `nextEl`**：`splitNormalListSpine` 的 `new2` 是
     `between f ram1 (nextEl r ram2)`，本车道 `split1Unfold` 的 RHS 也写成
     `between f ram1 (nextEl r ram2)`。取 `ram1 := y, ram2 := z1` 后是
     **`between f y (nextEl r z1)`**，而 `lastWindowEqEListZ1`/`lastNew1EqFList`/
     `z1NotMemNew1` 三件全部用 **`between f y z`**。故装配第一步必须
     `rw [nextElPrevElUniq hrnd z]` 把 `nextEl r z1` 化成 `z`（`nextElPrevElUniq hrnd _`
     在 `z1 := prevEl r z` 处正给出 `z`）。**漏这步会卡在类型不匹配且报错点很偏**。
  3. `lastNew1EqFList` 还吃两个逐点前提（不是 `lastWindowEqEListZ1` 提供的）：
     - `hmem : ∀ x ∈ new2, x ∈ (hypermapOfList L hL).darts`
       ← `List.mem_toFinset.mpr (mem_darts_of_mem_findFace L (memBetweenOfMem hx))`；
     - `h2 : ∀ x ∈ new2, 2 ≤ (L.flatten.filter (fun t => decide (t = x.1))).length`
       ← `two_le_sz_of_restricted L hL hgn hm.1.1 (List.mem_toFinset.mpr (…同上…))`
       （`hm.1.1 : (hypermapOfList L hL).IsRestricted` 是 `MarkedListSpine` 第一合取）。

### ④ 额外勘误（段2 的**索引收口不能用 `nextElAppendOfNotMem`**）

本车道 `Split1F` 里 `nextElAppendOfNotMem` 的前提是
`b.idxOf x + 1 < b.length`（`b` 不居末位）。而段2（`ra ≠ z1`）里
`f1.idxOf z1 = f1.length − 1`（`idxOfF1OfNe` ✅ **恰在末位** ⇒ `idxOf + 1 = length`，
**不满足** `<`），所以段2 **不能**用它剥 `new1.reverse` 前缀。正确做法：

- 直接对整个 `split1` 用 **`nextElOfIdxLast`**（`s ≠ []` + `idxOf = len − 1`
  ⇒ `nextEl s z1 = s.head!`），其中
  `split1.idxOf z1 = split1.length − 1` 由
  `List.idxOf_append_of_notMem`（`l₁ := new1.reverse`，需先把
  `z1 ∉ new1`（`z1NotMemNew1`）经 `List.mem_reverse` 转成 `z1 ∉ new1.reverse`）
  + `idxOfF1OfNe` + `List.length_append` 算术得到；
  再 `List.head!_append`（`new1.reverse ≠ []`）+ **`head!Reverse`**
  （`l.reverse.head! = l.getLast!`，本车道 `Split1F`）收成 `new1.getLast!`。
- `nextElAppendOfNotMem` 只在**段3**（`ra = z1`，`f1.idxOf z1 = 0`、`f1.length ≥ 2`，
  故 `0 + 1 < length` ✅）可用，用于把 `nextEl (new1.reverse ++ f1) z1` 化成
  `nextEl f1 z1`，再 `nextElF1Z1OfEq` 化成 `nextEl r z1 = z`。

### ⑤ `f1`/`split1` 的非空与末元（段1，一行级）

- `f1 ≠ []`：`by simp [f1]`；`split1 ≠ []` 随之（`List.append_ne_nil_of_right_ne_nil` 或 `simp`）。
- `split1.getLast! = z1`：`getLast!AppendRight new1.reverse f1 hf1`（本车道 `Split1F`）
  + `[z1].getLast! = z1`（`List.getLast_singleton'` + `getLast!EqGetLast`，或 `simp`）。
- `split1 = new1.reverse ++ f1`：`split1Unfold L r f y z1`（**`rfl` 级**，本车道 `Split1F`
  已验：`splitNormalListSpine` 的局部 `nd` 与 `ndSpine` 同体，`rfl` 直接过）。

### ⑥ 支序建议（避免重复展开）

1. `hwin : new2 ≠ []` 与否**不改变** `ra = z1` 支的否证逻辑（`z1 ∉ betwn r z1 z1` 只需
   `r.Nodup`），故**先**做 `ra = z1` 否证支（段3），**再**在 `ra ≠ z1` 下按
   `new2` 空/非空分流。这样空窗支（段4）只有一条路径（不必再处理 `ra = z1`）。
2. `new1 = [] → new2 = []` 的逆否：`new2 ≠ []` + 每块 `ndSpine` 非空
   （`ndSpineNeNil` 需 `2 ≤ sz`，即 `h2`）⇒ `(new2.map ndSpine).flatten ≠ []`；
   用 `List.exists_mem_of_ne_nil` 取块、`List.mem_flatten.mpr` 取元素即可（~8 行）。
