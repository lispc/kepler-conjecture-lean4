# DELIVERY — lane `j3-t9c2`（J 战役 / J3 定理层 / T9C2：`splitFace_props` 本体）

- 车道：`j3-t9c2`；工作区 `/tmp/j3-t9c2/`；交付 `~/c17_backup/lane_snapshots/j3-t9c2/`
- 派工基线：HEAD `faaac9f0`；**实交时 HEAD 已前进到 `a5714eb6`**（他车道落库）。
  本车道只新增 1 个文件、零修改 tracked 文件，patch 与两个 HEAD 都无关冲突。
- 产物：
  - `patch_t9c2.diff`（仓库根相对，`lean/` 前缀，new file，344 行 diff / 338 行源）
  - `Reduction3Thm9C2.lean`（源文件副本）
  - `logs/compile.log`（岛协议编译 RC=0 + 三条 `#print axioms`）
  - `logs/olean_probe.log`（olean 回灌 + `#check` 形状 + 公理面）
  - `logs/census_checks.log`（普查 `#check` 逐条，0 error）
- `git apply --check patch_t9c2.diff`（clean tree，文件已移出）：**PASS**
- 主仓 tracked 改动：**零**；工作区 `git status --porcelain` 为空。

---

## §1 普查（≤15 行，机器证据见 `logs/census_checks.log`）

1. **块 A｜graph/计数侧**：**零缺件**。`VerticesSet2Eq`(:84)/`verticesSet2`/`GoodFacesV3` 在
   `TameCorrList`（已落）；`elementsOfList = flatten.eraseDups`（`TameLp:5264-5267`）；
   链为 `mem_eraseDups` + `List.mem_range` + `hc`。可**立即开写**。
2. **块 B｜f1/f2 顶点成分**：**零缺件**。`t9c_splitFace_fst/snd_vertices`（定义级 rfl 件）+
   `betwnMem`（`TameSpine:977`）+ `hnews` 下界。可立即开写。
3. **块 C｜互斥/边界**：**零缺件**。`betwnDisjoint`（`Reduction4:592`）+
   `between_not_r1/r2`（`FaceDivisionProps1:1316/1359`）+ 块 A① 反查 `j < len`。可立即开写。
4. **块 D｜f1 ≠ f2**：**零缺件**。`getLast?_append` / `getLast?_cons` / `getLast?_concat` /
   `mem_of_getLast?` 全在 Std（已 `#check`），无需自造。
5. 唯一**非缺件的坑**（本轮实测）：`List.mem_append.mp` 的 split 位点在所有
   `append_assoc` 重结合处任取（`[a]++b` 与 `a::b`、`(x++y)++z` 与 `x++(y++z)` 都 defeq），
   直接 `rcases` 分支顺序不可控。对策：两件 `private` 成员刻画 iff（`t9c2_mem_f1v` /
   `t9c2_mem_f2v`，`simp only` + `tauto`）把整表成员折成**固定顺序四元析取**，用例 `mp` 后顺序即语句顺序。
6. **结论**：A–D 四块均**非 BLOCKED**，本轮全部收口；另加送 `all_uniq_faceListAt`(:3452)。

---

## §2 交付件（3 件，全部零 `sorry`，探针标准三）

| Lean 件 | 对应 HOL | 行级 | 探针 |
|---|---|---|---|
| `t9c2_vertices_iff_fgraph` | `splitFace_props` 结论①（splitFace 无关的独立形） | ~18 | `[propext, Quot.sound]` |
| `t9c2_splitFace_props` | `reduction3.hl:3339` **本体**（14 前提 / 17 结论，HOL 证体 ~110 行） | ~200 | `[propext, Classical.choice, Quot.sound]` |
| `t9c2_all_uniq_faceListAt` | `reduction3.hl:3452`（依赖本件 + `t8b_all_uniq_faceListAt_lemma`） | ~35 | `[propext, Classical.choice, Quot.sound]` |

编译（岛协议，RC=0，`vm_stat` 已记入 `logs/compile.log`）：

```
cd <repo>/lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  && nice -n 19 lake env lean -o /tmp/j3-t9c2/build/Kepler/Text/Reduction3Thm9C2.olean \
     Kepler/Text/Reduction3Thm9C2.lean
```

`#print axioms` 实交输出（与 `logs/compile.log` 尾行一致）：

```
'Kepler.Text.Reduction3.t9c2_vertices_iff_fgraph' depends on axioms: [propext, Quot.sound]
'Kepler.Text.Reduction3.t9c2_splitFace_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Reduction3.t9c2_all_uniq_faceListAt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

olean（待装池）：`/tmp/j3-t9c2/build/Kepler/Text/Reduction3Thm9C2.olean`。
回灌验证：`LEAN_PATH=/tmp/j3-t9c2/island:<lake LEAN_PATH>`，island 为
`Kepler/` 全量符号链接镜像（909 个 `Text/*` 入口）+ 本件真 olean；`#check` 形状与公理面
全部复现（`logs/olean_probe.log`）。注：直接 `LEAN_PATH=/tmp/build:<base>` 会因 Lean
「同包 root 锁定」不再回退到 `.lake` 根而报缺 `Reduction3Thm9C.olean`，故走镜像。

---

## §3 `splitFace_props` HOL 陈述逐条折算（17 结论，与源文件同序）

前提（14，Lean 顺序与 HOL 同）：
`good_faces_v3 g` ↦ `TameCorrList.GoodFacesV3 g`；`countVertices g = sizel (faceListAt g)` ↦
`g.countVertices = g.faceListAt.length`；`vertices_set2 g = elements_of_list (fgraph g)` ↦
`TameCorrList.VerticesSet2Eq g`；`MEM oldF (faces g)` ↦ `oldF ∈ g.faces`；
`~MEM f1/f2 (faces g)` ↦ `f₁ ∉ g.faces` / `f₂ ∉ g.faces`；`uniq (FST oldF)` ↦
`oldF.vertices.Nodup`；`uniq (faces g)` ↦ `g.faces.Nodup`；`MEM ram1/2 (FST oldF)` ↦
`ram₁/ram₂ ∈ oldF.vertices`；`~(ram1=ram2)` ↦ `ram₁ ≠ ram₂`；`betwn (FST oldF) … = vs1/2` ↦
`between oldF.vertices … = vs₁/₂`；`(!i. MEM i news <=> sizel(faceListAt g) <= i /\ i < sizel(faceListAt g'))`
↦ `∀ j, j ∈ news ↔ g.faceListAt.length ≤ j ∧ j < s.2.2.faceListAt.length`。

结论（17，顺序逐槽同 HOL）：

| # | HOL | Lean |
|---|---|---|
| ① | `!i. i < sizel (faceListAt g) <=> MEM i (flatten (fgraph g))` | `∀ j, j < g.faceListAt.length ↔ j ∈ g.fgraph.flatten` |
| ②③ | `~MEM f1/f2 (flatten (faceListAt g))` | `f₁ ∉ g.faceListAt.flatten` / `f₂ ∉ …` |
| ④⑤ | `!i. i < sizel /\ MEM i (FST f1) ==> MEM i (FST oldF)` | `∀ j, j < len → j ∈ f₁.vertices → j ∈ oldF.vertices`（同 ⑤ f2） |
| ⑥⑦⑧⑨ | `MEM ram1 (FST f1) /\ MEM ram1 (FST f2) /\ MEM ram2 (FST f1) /\ MEM ram2 (FST f2)` | `ram₁ ∈ f₁.vertices ∧ ram₁ ∈ f₂.vertices ∧ ram₂ ∈ f₁.vertices ∧ ram₂ ∈ f₂.vertices` |
| ⑩⑪ | `!i. MEM i vs2 ==> MEM i (FST f2) /\ ~MEM i (FST f1)`（⑪ vs1 对 f1） | 同形 |
| ⑫⑬ | `ram1 < sizel (faceListAt g)` / ram2 | 同形 |
| ⑭ | `~(f1 = f2)` | `f₁ ≠ f₂` |
| ⑮⑯ | `(MEM i vs1 ==> i < sizel (faceListAt g))` / vs2 | `∀ j, j ∈ vs₁ → j < …`（HOL 的 `i` 是大前提顶层全称，Lean 落成 `∀`） |
| ⑰ | `!i. MEM i news ==> MEM i (FST f1) /\ MEM i (FST f2)` | `∀ j, j ∈ news → j ∈ f₁.vertices ∧ j ∈ f₂.vertices` |

**无陈述弱化**：14 前提一字未减（含 `g.faces.Nodup`——HOL 有此前提、证体内未用，Lean 保留，
`linter.unusedVariables` 已关）；`nondep` 情形零新增。仅两处**记档的表示差异**（非强度变化）：
(a) ④⑤ 用柯里化 `→` 替代 `/\ ==> `；(b) ⑮⑯ 的 HOL 顶层自由 `i` 显式写 `∀ j`。

## §3.1 各块证法（供审计对照）

- **块 A**：① 独立成件 `t9c2_vertices_iff_fgraph`（`verticesSet2` → `Graph.vertices = range` →
  `hc` → `elementsOfList = flatten.eraseDups` → `flatten`，四段 `Iff.trans`）。
  ②③ 反证 + `t9b_mem_flatten_facelistat`（已落 `faaac9f0`）+ 前提 `~MEM f1/f2 (faces g)`。
- **块 B**：④⑤ 按 `t9c2_mem_f1v/mem_f2v` 四支：news 支用 `hnews` 下界与 `j < len` 矛盾
  （`Nat.not_le.mpr`）；`ram₁/ram₂` 支直取；between 支 `betwnMem`。⑥–⑨ `mem_append/mem_cons` 直取。
  ⑰ news 支 `mem_reverse` + 尾部直取。
- **块 C**：⑩⑪ 正支 `simp+tauto`（between 片落在对面表内）；逆支三路排他：
  `betwnDisjoint`（不同端点弧不交）+ `between_not_r1/r2`（端点不在弧内）+ news 下界。
  ⑫⑬ `t9c_mem_fgraph_of_mem_face` → 块 A① ⇒ `j < len`。⑭⑮ `betwnMem` → 同上链。
- **块 D**：`congrArg Face.vertices` + `getLast?` 三支：news=[] 两边末元 `ram₁` vs `ram₂`
  → `ram₁ = ram₂` 矛盾；news=n::ns 得 `f₂` 末元 = `news.getLast`，经 `mem_of_getLast?`
  落 `ram₂ ∈ news`，与 ⑬ `ram₂ < len` + `hnews` 下界矛盾。
- **`all_uniq_faceListAt`**：`splitFace_props` 供 10 条前提，逐槽喂
  `t8b_all_uniq_faceListAt_lemma`（`let`+`dsimp only` 双端对接）。

---

## §4 纪律自查

- 零 `axiom` / `sorry` / `admit` / `native_decide`（唯一字面出现在文件头「纪律」注释行，与前车道
  `Reduction3Thm9C.lean:18` 同款；源文件正文零出现）。
- 零自造定义/公理：仅两条 `private theorem`（成员刻画 iff，可判定的纯 List 事实，标准三已验）。
- 注释：无嵌套块注释（comment-depth 0），正文无字面「减斜杠」。
- 未跑 `lake build` / `auto_gate.sh` / 任何地图仪器；单编译并发，编译前 `vm_stat` 已记。
- 主仓 tracked 零改动，工作区 clean。

## §5 T9 余量（本轮后）

- 已收口：`mem_flatten_facelistat`(:3323, 前车道)、`splitFace_props`(:3339)、`all_uniq_faceListAt`(:3452)。
- 余：`mem_faceListAt_lemma`(:3148, ~35 前提/HOL 证体 ~170 行) → `mem_faceListAt`(:3489, ~40)。
  两件直接消费本件 ⑰（`∀ i, MEM i news → MEM i f1 ∧ MEM i f2`）与 ⑩⑪，建议续派单批。

---

# §6 续派 T9D（T9 收尾）：`mem_faceListAt_lemma` + `mem_faceListAt`

- 派工前提：T9C2 已落库 `e01d6da9`（338 行 3 件）。本批实交时 HEAD 已前进到 `5648df33`
  （他车道），本批仍是**纯新增文件**，与 HEAD 无冲突。
- 产物（`~/c17_backup/lane_snapshots/j3-t9c2/`）：
  - `patch_t9d.diff`（**合并版**，两文件，634 行 diff；`git apply --check` PASS）
  - `patch_t9d_lemma.diff`（仅 D）/ `patch_t9d2.diff`（仅 D2），各自 `--check` PASS
  - `Reduction3Thm9D.lean` / `Reduction3Thm9D2.lean`（源副本）
  - `logs/compile_t9d.log`（两件岛编译 RC=0 + 探针）、`logs/olean_probe_t9d.log`
- 主仓 tracked 改动：**零**；工作区 `git status --porcelain` 为空。

## §6.1 件目（2 件，2 文件；按 ≤450 行纪律拆分）

| 文件 | 行数 | 件 | 对应 HOL | 探针 |
|---|---|---|---|---|
| `Reduction3Thm9D.lean` | 444 | `t9d_mem_faceListAt_lemma` | `reduction3.hl:3148`（24 前提 / 1 双条件，HOL 证体 ~170 行） | `[propext, Classical.choice, Quot.sound]` |
| `Reduction3Thm9D2.lean` | 178 | `t9d_mem_faceListAt` | `reduction3.hl:3489`（13 前提 / 1 双条件，HOL 证体 ~50 行） | 同上 |

拆分理由：合并单文件 617 行 > 450；按派工「`mem_faceListAt_lemma` 单件先交、`mem_faceListAt` 随后」
拆两件。D2 `import Kepler.Text.Reduction3Thm9D`。

D 是重件：`nice -n 19` 岛编译 **115 s**（`set_option maxHeartbeats 12000000`；2M/4M/8M 均在
`i < len` 主分支上打爆，12M 过）；D2 只 4 s（重件已在 D 的 olean 里）。

## §6.2 普查（续 §1，机器证据见 §6.5）

1. **缺件 = 0**：`t8_el_replacefacesAt` / `t8_size_mapAt`（Thm8）、`t9_mem_replace3` /
   `t9_replace_filter3` / `t9_mem_replace`（Thm9）、`t8b_replace_perm_eq`（Thm8B，public）、
   `between_not_r1/r2` / `between_distinct`（FaceDivisionProps1）、`betwnCases`（TameList3）、
   `t9c_splitFace_faces` / `t9c2_vertices_iff_fgraph` / `t9c_mem_fgraph_of_mem_face`（T9C/T9C2）。
   全部 `#check` 核过（`logs/census_checks.log` + 本轮 `olean_probe_t9d.log`）。
2. **`t8b_size_replacefacesAt` / `t8b_uniq_betwn` 是 private**（Thm8B），不可跨文件消费；
   本轮改用 public 的 `t8_size_mapAt` 与 `Kepler.Graphs.between_distinct` 直取，未自造。
3. **两处实测坑（已绕开，记档）**：
   (a) `let (f1,f2,g') = splitFace …` 形语句在最终 defeq 检验里要对 `splitFace` 巨型定义做
       whnf —— 8M heartbeats 仍打爆；改为「显式 `f₁ f₂ g'` + 假设
       `hsplit : splitFace g ram₁ ram₂ oldF news = (f₁, f₂, g')`」，编译降到 115 s 且不再爆。
       `let` 展开是标准形，前提/结论逐条不变（下游传 `rfl` 实例化）。
   (b) 本文件里 `omega` 对某些 `have` 绑定的算术假设不吃（R1 的
       `i - Fs4.length < news.length` 与 R2 的 `i < len ∧ len ≤ i` 两次复现）；
       改用显式 `Nat.sub_lt_left_of_lt_add` / `Nat.lt_of_lt_of_le + Nat.lt_irrefl`。

## §6.3 `mem_faceListAt_lemma` 陈述折算（24 前提，HOL 逐槽同序）

前提：`good_faces_v3` / `countVertices=len` / ④⑤（`k<len ∧ k∈f1/f2 → k∈oldF.vertices`）/
⑥⑦⑧⑨（`ram1/ram2 ∈ f1/f2`）/ ⑩⑪（vs2/vs1 的归属+互斥）/ `MEM oldF faces` /
`uniq (FST oldF)` / `uniq faces` / `MEM ram1 (FST oldF)` / `ram1 < len` / `ram2 < len` /
`MEM ram2 (FST oldF)` / `~(f1=f2)` / `~(ram1=ram2)` / `betwn…=vs1` / `betwn…=vs2` /
⑮⑯（vs1/vs2 成员 `< len`）/ `i < sizel (faceListAt g')`
——**24 条一字未减**（HOL 源里两条 `~MEM f1/f2 (flatten (faceListAt g))` 是注释掉的，故不入册，
已在文件注释记档）。

结论（逐字同 HOL）：
`MEM h (facesAt g' i) ⇔ (len ≤ i ∧ (h = f1 ∨ h = f2)) ∨ (i < len ∧ MEM h (facesAt_v2 g' i))`。

证法（§1，六落区）：R1 尾段 `replicate` 直取 `[f1,f2]`；R2–R6 用
`el_replacefacesAt` 单层件逐层算 `faceListAt g'` 的第 i 项（各支只有一层真正触发），
再用 `good_faces_v3` 的 Perm + `replace_perm_eq` 换到 `facesAt_v2 g i = faces.filter`，
最后 `t9_mem_replace` 折成「删 `oldF` 的过滤表 ∨ h ∈ 替换名单」。R2 的 `P oldF = false`
支走私有件 `t9d_filter_replace_of_false`（`t9_replace_filter3` 只覆盖 `P oldF = true`）。

## §6.4 `mem_faceListAt` 陈述折算（13 前提，HOL 逐槽同序）

前提：`good_faces_v3` / `countVertices=len` / `vertices_set2 = elements_of_list (fgraph g)` /
`~MEM f1 faces` / `~MEM f2 faces` / `news` 索引刻画 / `MEM oldF faces` / `uniq (FST oldF)` /
`uniq faces` / `MEM ram1/ram2 (FST oldF)` / `~(ram1=ram2)` / `i < sizel (faceListAt g')`
——13 条一字未减。

结论：`MEM h (facesAt g' i) ⇔ MEM h (facesAt_v2 g' i)`。

证法：`i < len` 支落 lemma 右支（左支被 `¬ len ≤ i` 排除）；`len ≤ i` 支先把 lemma 化成
`h = f1 ∨ h = f2`，再用 T9C2 ⑰（`i ∈ news ⇒ i ∈ f1 ∧ i ∈ f2`，经 `hnews` 把
`len ≤ i ∧ i < |faceListAt g'|` 转成 `i ∈ news`）算出 `facesAt_v2 g' i` 的过滤值；反方向
`h ∈ faces g ∧ i ∈ h.vertices` 经 `t9c_mem_fgraph_of_mem_face` + `t9c2_vertices_iff_fgraph`
逼出 `i < countVertices = len`，与 `len ≤ i` 由 `Nat.lt_of_lt_of_le + Nat.lt_irrefl` 矛盾。

## §6.5 闸门数据（`logs/compile_t9d.log` / `logs/olean_probe_t9d.log`）

```
D : lake env lean -o /tmp/j3-t9c2/build/Kepler/Text/Reduction3Thm9D.olean  Kepler/Text/Reduction3Thm9D.lean   RC=0  (115 s)
D2: LEAN_PATH=island raw lean -o /tmp/j3-t9c2/build/Kepler/Text/Reduction3Thm9D2.olean Kepler/Text/Reduction3Thm9D2.lean RC=0 (4 s)
'...t9d_mem_faceListAt_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'...t9d_mem_faceListAt'       depends on axioms: [propext, Classical.choice, Quot.sound]
```

olean 回灌：`LEAN_PATH=/tmp/j3-t9c2/island:<lake LEAN_PATH>`（island = `Kepler/` 全符号链接镜像
+ 本两件真 olean），`#check` 形状与公理面全复现。
**注意**：`lake env lean` 会重置 `LEAN_PATH`，D2 的岛编译必须用裸 `lean` 二进制
（`~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean`），已写入日志。

## §6.6 纪律自查

- 零 `axiom`/`sorry`/`admit`/`native_decide`（唯一字面在文件头「纪律」注释行，与前两件同款）。
- 未自造定义：3 个私有助手（`replacefacesAt` 单层 getD 两件 + `P oldF=false` 的 filter-replace
  一件），全是可判定的纯 List 事实，探针标准三。
- 注释块 10/10 配平、无嵌套、正文无字面「减斜杠」；主仓 tracked 零改动；
  未跑 `lake build` / `auto_gate.sh` / 仪器；单编译并发，`vm_stat` 已记。

## §6.7 T9 板 = 全清（0 剩余）

T9 族（reduction3.hl T9 段）四件全部收口：

| 件 | HOL | 落库 |
|---|---|---|
| `mem_flatten_facelistat` | :3323 | `faaac9f0`（jcajydu-j3def T9B） |
| `splitFace_props` | :3339 | `e01d6da9`（本车道 T9C2） |
| `all_uniq_faceListAt` | :3452 | `e01d6da9`（本车道 T9C2，加送） |
| `mem_faceListAt_lemma` | :3148 | 本批 D（待落库） |
| `mem_faceListAt` | :3489 | 本批 D2（待落库） |

**J3 审计增量（T9 段 → 0 剩余）建议文本**（供编排者贴 `docs/` 审计文件；本车道不改 tracked 文档）：

```
### T9（reduction3.hl :3148–:3540）—— 0 剩余（实测 2026-11-09，待落库 e01d6da9 + T9D 批）
- mem_flatten_facelistat :3323 ✅ faaac9f0
- splitFace_props       :3339 ✅ e01d6da9（24 前提/17 结论逐槽同 HOL；④⑤ 柯里化、⑮⑯ ∀j 记档）
- all_uniq_faceListAt   :3452 ✅ e01d6da9
- mem_faceListAt_lemma  :3148 ✅ T9D 批（24 前提逐槽同 HOL；两条被注释前提不入册记档）
- mem_faceListAt        :3489 ✅ T9D 批（13 前提逐槽同 HOL）
- 形态 DIFFERS（2 件同款）：`let (f1,f2,g') = splitFace …` → 显式参数 + `hsplit` 等式
  （`let` 展开标准形，前提/结论零改；下游传 `rfl`）。
```

**`docs/priority-queue.md` 对照建议**（编排者落库时用）：
- §1 在飞：删 T9 行；T10 起接续。
- §8 日志一条：`T9D 落库（<commit>，444+178 行 2 件）：mem_faceListAt_lemma + mem_faceListAt 收口，
  T9 段 0 剩余；D 单件编译 115 s（maxHeartbeats 12M，let-形语句 defeq 爆表的规避记档）`。

## §6.8 未做 / 风险

- 无 BLOCKED 项。
- D 编译 115 s 是已知代价（`auto_gate.sh` 跑该文件约 2 min）。若需缩短，可把 R3–R6 的
  四段 calc 抽成参数化助手（预计省 ~60 行、编译时间不变，收益主要在行数）。
- `docs/priority-queue.md` / J3 审计文件均未改（车道纪律），文本见 §6.7。

---

# §7 T9 段状态核对（退役前只读核账；HEAD `e4843930`，2026-11-09）

**核对方式**：`git log/show` 逐 commit 验文件归属 + `git show <commit>:<path> | grep theorem` 验声明 +
HEAD 重新编译五件 `#print axioms`（`logs/t9_board_audit.log`）。**主仓只读，零改动**。

| # | 件 | HOL | 真实落库 commit | 文件 / 行数 | HEAD 现状 | HEAD 复验公理 |
|---|---|---|---|---|---|---|
| 1 | `t9b_mem_flatten_facelistat` | :3323 | **`647b5a65`**（jcajydu-j3def 链 3 首批，87 行 1 件） | `Reduction3Thm9B.lean` / 87 | 在，文件无后续改动 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `t9c2_splitFace_props` | :3339 | `e01d6da9`（jcajydu-j3-t9c2 T9C 本体） | `Reduction3Thm9C2.lean` / 338 | 在，无后续改动 | 同上 |
| 3 | `t9c2_all_uniq_faceListAt` | :3452 | `e01d6da9` | `Reduction3Thm9C2.lean` / 338 | 在，无后续改动 | 同上 |
| 4 | `t9d_mem_faceListAt_lemma` | :3148 | `e4843930`（j3-t9c2 T9D） | `Reduction3Thm9D.lean` / 444 | 在，无后续改动 | 同上 |
| 5 | `t9d_mem_faceListAt` | :3489 | `e4843930` | `Reduction3Thm9D2.lean` / 178 | 在，无后续改动 | 同上 |

**ERRATA（纠正本 DELIVERY §6.7 的一处误记）**：§6.7 把 `mem_flatten_facelistat` 的落库记为
`faaac9f0`，**实为 `647b5a65`**。`faaac9f0` 是**T9C 支撑层**（`Reduction3Thm9C.lean`，85 行 5 件：
`t9c_splitFace_fst/snd_vertices`、`t9c_splitFace_faces`、`t9c_splitFace_faceListAt_length`、
`t9c_mem_fgraph_of_mem_face`），是 T9 本体批的前置件，不是 T9 语句件本身；
`mem_flatten_facelistat` 属更早的 T9B 批（`647b5a65`，87 行 1 件）。

**T9 段（reduction3.hl :3148–:3540）终态：5/5 收口，0 剩余**；五件在 HEAD 均存在且
`#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。

（§6.7 给出的 J3 审计增量文本请按上表替换第 1 行的 commit：`:3323 ✅ 647b5a65`，
并保留 `faaac9f0` 作为 T9C 支撑层的独立记档。）
