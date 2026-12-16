# tame16-ql 交付 — `markedListIsNodeNondegenerate` ql 侧 sorry 收口

- 车道：`tame16-ql`，工作目录 `/tmp/tame16-ql/`，日期 2026-11-09。
- 落库基线：主仓 HEAD `8abf9b60`（`TameList16.lean` 最后一次触碰 `66e7385`；
  `git diff HEAD -- lean/Kepler/Text/TameSpine/TameList16.lean` 输出为空，补丁对当前内容有效）。
- 改动：**仅** `lean/Kepler/Text/TameSpine/TameList16.lean`，1163 → 1291 行（+128）。
  `patch.diff`：135 增 / 7 删（4 行定理 docstring NEEDS 散文 + 2 行件内 NEEDS 注释 + 1 行 `sorry`）。
  `git apply --check` 通过（见 Evidence §5）。
- 陈述零改动（theorem 签名/结论逐字未动）；零新增 `axiom`/`sorry`/`admit`/`native_decide`；
  块注释开闭不变（新增行只有 `--` 行注释，无 `/-`、`-/`）。

## 1. 猎物与结果

`TameList16.lean:1109` 的唯一 `sorry`（`have hql : (hypermapOfList (quotientListSpine L N) hgood).NodeNondegenerate`）
已换为真证。机器验收（Evidence §2–§4）：

```
'Kepler.Text.TameSpine.markedListIsNodeNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.markedListMarked'              depends on axioms: [propext, Classical.choice, Quot.sound]
```

`markedListIsNodeNondegenerate` 零 `sorryAx`；顺带 `markedListMarked`（TameList17，原含
`sorryAx`）在把新 TameList16 olean 重编进 TameList17 后也转干净（TameList17 RC=0 / 0 error）。

## 2. 路线（与两次止损的差异）

不走 HOL `dart_of` 选择函数章（`tame_defs2.hl:8043-8221` / `dart_of_card_node`，未移植）。
直接路线：

1. **类单点化**：`hfix : nodeMap d = d` ⇒ `orbitMap nodeMap d = {d}`（`orbitMap_eq_singleton`）；
   `hgnq : GoodListNodesTl ql hgood` 把 node 轨道钉成「同首分量 dart 全类」
   （批 7 `memHypermapOfListNode`，已真证、公理标准三）。
   故 `∀ y ∈ listOfDarts ql, y.1 = d.1 → y = d`（`hclass`）。
2. **计数三桥（本件局部 `have`，全真证）**：
   - `hLenFilterEq`：nodup 表按值过滤长度 ≤ 1；
   - `hCountNodeFace`：`(M.flatten.filter (·=v)).length = (M.filter (v∈·)).length`
     （逐面 nodup 即可，不要求面表本身 nodup——重复面在两侧同倍计数）；
   - `hLengthFilterFstZip` + `hCountDartsFst`：
     `((listOfDarts M).filter (fun d => decide (d.1 = v))).length = (M.flatten.filter (·=v)).length`。
   合成：首分量为 `d.1` 的 dart 数 = 含 `d.1` 的面数。
3. **第 5 合取出手**：`hm.2.2.2.2.1` 给 `1 < 含 d.1 的面数`（`d.1 ∈ ql.flatten` 由
   `d ∈ listOfDarts ql` 经 `List.mem_flatten ∪ List.of_mem_zip` 得到），故首点 dart
   过滤表长度 > 1；`d` 本身在其中，`hgood.1.filter`（dart 表 Nodup）排除「全等于 d」，
   取得第二个同首分量 dart `y ≠ d` ⇒ 与 `hclass` 矛盾。

关键洞见：`GoodList + 第 5 合取` 单独**不够**（`ql = [[u],[u,w,x],[x,w,u]]` 型
单点面会造出 `nList (u,u) = (u,u)` 的反例），必须用 `hgnq`（`GoodListNodesTl`）把
「同首分量类」钉成 node 轨道——这正是本定理参数里就有的假设，零新增前提。

## 3. 与后援件的关系

`JcajyduAqSplit1B.countDartsFst/countNodeFace` 的逻辑在计数桥上被**同证重推**为
本件局部 `have`：`TameList16` 的 import 闭包不含该模块，而「加一行 import」在
「其余一行不动」的 diff 面纪律之外，故内联（`countNodeFace` 还放宽了前提：
只要求逐面 nodup，不需要面表 nodup）。若后续要把这三桥提为公共件（供 ChainMarkedQ /
marked_translate 复用），属批次规划决定，非本 lane 权限。

## 4. 对下游

- `ChainMarkedQ.markedQ` 的上游锁（more_lemma2 37/37 的差件）已解；
- `marked_translate` ③⑥ 同一把锁，本件 axiom 面干净可直接消费。

## 5. 记账 / 待办（UNRESOLVED 为零）

- 模块头注记第 35/46 行（「2-strike 止损 sorry+NEEDS」）——本 lane 按「其余一行不动」
  未改；**编排者已按 NOTES-LANE 在同 commit `967ebbb5` 改掉**（→ 已证路线 + 单点面
  反例论证），本条闭环。定理自身 docstring 的 NEEDS 段已按闸门许可改为「已证，路线：…」。
- 主仓 tracked 零改动：`git status --short` 仅见 `?? lean/Kepler/Text/TameSpine/JcajyduAqSplit1G.lean`
  ——那是**另一条车道**在我工作期间新建的未跟踪文件，非本 lane 产物（本 lane 全程只读主仓、
  编译输出一律写 `/tmp/tame16-ql/`）。
- 未跑 `lake build` / `auto_gate.sh`（§3 禁项）；闸门规则 1/2/3/4/5 中，规则 2 的删除面
  已按 `auto_gate.sh` 的 `$cmt`/`$sorbody`/`hard`/rest-loop 代码路径**机械复放**（输入 =
  当前 HEAD 文件 + patch.diff，只读，`rest` 为空、sorry consumed = YES，见 Evidence §5），
  规则 5 的 `#print axioms` 已实测；块注释深度 max=1 / final=0（机器计数）。

## 6. 解锁清单（落库 `967ebbb5` 后的后续动作）

权威口径 = `docs/priority-queue.md` 续529 ④/⑤；本表只补可执行细节与机器出处
（行数标「实测」的来自 `wc -l`，其余为台账数字）。

**(a) `ChainMarkedQ` —— 直通 more_lemma2 37/37**
- 现状：干净部分已落库（`3d015703`）；桥② `markedListIsMarked` + `markedQ` 的
  零改写稿在 `~/c17_backup/lane_snapshots/j1-b4fix/logs/blocked_markedq_body.lean`
  （实测 36 行 / 2 声明；台账 `ml2-marked` 记「~80 行两件」）。
- 动作：整段原样并入 `lean/Kepler/Text/ChainMarkedQ.lean`，头注 BLOCKED → 已解锁；
  跑闸后交付，报 more_lemma2 是否 37/37。派单已在台账（`ml2-marked` 复活）。
- 本 lane 不代劳：属 ChainMarkedQ 车道的件，且必须重跑闸（规则 1/4/4b）。

**(b) `marked_translate` ③⑥ —— 恢复八合取原形**
- 现状：`lean/Kepler/Text/ChainMarkedTranslate.lean` 的 `markedTranslateCleanPart`
  已聚合 ①②④⑤⑦⑧；③ `hyp'q = l'q` 与 ⑥ `is_marked` 为明挂账。
- 动作：③ 接 `ChainMarkedQ.markedQ`（依赖 (a)）；⑥ 接 `ChainMarkedQ.markedListIsMarked`
  或直接 `TameSpine.markedListMarked`（已实测标准三）；两合取补齐即得原形，
  同步撤该文件头的 BLOCKED 注记。

**(c) AQ7 / AQ12 两叶**
- AQ7：吃 `HQYMRTX1_list` ⇒ `TameSpine.hqymrtx1List`（TameList17:330）已实测
  `[propext, Classical.choice, Quot.sound]`，该叶不再被 sorryAx 注入；下一步按
  HOL `AQ7.hl` 收口（条件槽 → 定理）。
- AQ12：吃 `marked_list_is_node_nondegenerate` ⇒ `markedListIsNodeNondegenerate`
  已实测标准三；下一步按 HOL `AQ12.hl` 同型收口。
- 两叶属 AQ 叶波、派单在编排者台账（续529 ⑤）；本 lane 已收尾退役。

**方法论（供台账复用）**：「`GoodList` + `marked_list` 第 5 合取」单独不够——单点面反例
`ql=[[u],[u,w,x],[x,w,u]]` 会给出 `nList (u,u)=(u,u)`；必须由
`hgnq : GoodListNodesTl` 把 node 轨道钉成「同首分量 dart 全类」，再叠计数桥。
（已由编排者写入续529。）
