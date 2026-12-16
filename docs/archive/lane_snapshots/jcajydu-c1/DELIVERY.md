# DELIVERY — lane `jcajydu-c1`（jcajydu 战役 C1 壳波）

日期：2026-11-09。基线：HEAD `569b8f69`。主仓 tracked **零改动**（`git status` 空）。

## 0. 一句话

把 `Assembly.lean:2509 jcajydu`（inline sorry）孪生成**条件形壳**，落在
Assembly-free 私模块 `Kepler.Text.TameSpine.JcajyduShell`：三条陈述槽（纯 `def : Prop`，
零证明义务、零 axiom、零 sorry）+ 三条**真证**壳定理；独立编译 RC=0，公理验收
= 标准三 `[propext, Classical.choice, Quot.sound]`，零 sorryAx。**与 SCOUT 预估有一处
实质出入**（层间跨型缺桥，见 §4）：无桥的壳在本树不可闭合，已立为显式槽
`rxNumTransport`，三条壳全部真消费前提（不存在"HOL 薄壳没用上前提"的情况）。

## 1. 交付物

| 件 | 位置 | 状态 |
|---|---|---|
| 新模块 | `lean/Kepler/Text/TameSpine/JcajyduShell.lean`（212 行） | patch.diff（相对 `569b8f69`），`git apply --check` PASS |
| 壳定理（主交付） | `jcajyduShell` —— HOL `Jcajydu.JCAJYDU`（JCAJYDU.hl:51-90）应用形 | 真证，标准三 |
| 壳定理 | `jcajydu1Shell` —— HOL `Jcajydu.JCAJYDU1`（:23-48）应用形 | 真证，标准三 |
| 层归约胶水 | `restrictedHypermapsArePlaneGraphsV4Set_of_num` | 真证，标准三 |
| num 层前提槽 | `restrictedHypermapsArePlaneGraphsV4 : Prop`（tame_defs2.hl:693 / reduction5.hl:150 孪生） | 纯 def，J5 填证槽 |
| Set 层前提槽 | `restrictedHypermapsArePlaneGraphsV4Set α : Prop`（JCAJYDU1.hl:23 前提孪生） | 纯 def |
| 跨型桥槽 | `rxNumTransport α : Prop`（**J 战役缺口槽**，见 §4/§5） | 纯 def |

验收（AGENTS §1 语言）：本模块编译即执行 `#print axioms` 三条（文件尾锚，
Final.lean:22 惯例；落库时编排者可整体注释），输出见 Evidence.md §2 ——
三定理全部 = `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**。

## 2. `hp` 陈述的 HOL 逐字对照

HOL（JCAJYDU.hl:51-60，= tame_defs2.hl:693 具名 def `restricted_hypermaps_are_planegraphs_v4`）：

```
(!Ln:(num list)list. good_list Ln /\ good_list_nodes Ln /\
  is_restricted (hypermap_of_list Ln) ==>
  (?gn. PlaneGraphs gn /\ good_graph_v4 gn /\
     iso (hypermap_of_list Ln) (hypermap_of_list (fgraph gn))))
```

Lean 孪生（模块 §1 第一个 def，逐槽对照）：

```lean
def restrictedHypermapsArePlaneGraphsV4 : Prop :=
  ∀ (Ln : fgraph ℕ) (hg : GoodList Ln), GoodListNodes Ln →
    (hypermapOfList Ln hg).IsRestricted →
    ∃ gn : Graph, PlaneGraphs gn ∧ GoodGraphV4 gn ∧
      ∃ hg' : GoodList gn.fgraph,
        (hypermapOfList Ln hg).Iso (hypermapOfList gn.fgraph hg')
```

| HOL 槽 | Lean 槽 | 备注 |
|---|---|---|
| `good_list Ln` | `GoodList Ln`（`Kepler.Assembly.GoodListDefs:72`） | list_hypermap-compiled.hl:63 逐句镜像 |
| `good_list_nodes Ln` | `GoodListNodes Ln`（TameCorrList:88 镜像） | = Assembly:2297 **同体**；∀hL 内量化保 arity（SF-57 折算既有惯例） |
| `hypermap_of_list Ln` | `hypermapOfList Ln hg`（TameLp:5188） | Lean 构造依赖 GoodList 见证，`hg` 显式绑定（与 Assembly 依赖式折算一致） |
| `PlaneGraphs gn` | `PlaneGraphs gn`（Kepler.Graphs.Plane1:31） | 同名同体 |
| `good_graph_v4 gn` | `GoodGraphV4 gn`（TameCorrList:93 镜像） | = Assembly:2303 **同体**六合取（顺序逐槽一致） |
| `iso (hol Ln) (hol (fgraph gn))` | `(hypermapOfList Ln hg).Iso (hypermapOfList gn.fgraph hg')` | `Hypermap.Iso`（Hypermap.lean:8249）= Assembly `HypermapIso`（:192）同体展开；`hg'` 是右侧 `hypermap_of_list (fgraph gn)` 的 GoodList 见证显式化（取自 `GoodGraphV4 gn` 首槽的冗余化，语义等价） |

Set α 层槽 `restrictedHypermapsArePlaneGraphsV4Set α` 同构：`good_list` ↦ `rxGoodList`
（TameList66:539）、`good_list_nodes` ↦ `rxGoodListNodes L hL`（TameList67:376，构造
条件化依赖形）、`hypermap_of_list` ↦ `hypermapOfListG`（TameList67:291，泛型 α 层）。

## 3. 壳证明体装配（对应 HOL 逐 tactic）

**`jcajydu1Shell`（HOL JCAJYDU1:30-47）**：

| HOL tactic | Lean 步 |
|---|---|
| :30-31 `REPEAT WEAKER_STRIP_TAC` | 定理参数化（hpSet/H/hres 进 binder） |
| :31-32 `INTRO_TAC Rxokskc.RXOKSKC[H]; ASM_REWRITE_TAC` | `obtain ⟨L, hL, _huniq, hgn, hiso1⟩ := RXOKSKC H hres`（TameList69:605；`all uniq` 槽 HOL 亦不消费，携带不折算） |
| （HOL 类型恒非空） | `haveI hNE : Nonempty α`（从 `hres.1` dart 非空导出；DAKEFCC 的 `[Nonempty α]` 折算） |
| :38-43 `ANTS_TAC; BY(ASM_MESON_TAC[Tame_list.DAKEFCC])` | `have hresL := (DAKEFCC hiso1).1 hres`——DAKEFCC（= iso_restricted，TameList1:631）沿 iso 正向运输 is_restricted |
| :44-45 `TYPIFY g EXISTS_TAC; ASM_REWRITE_TAC` | `obtain ⟨gn, hpg, hgg, hg', hiso2⟩ := hpSet L hL hgn hresL` |
| :46-47 `ASM_MESON_TAC[Hypermap.iso_trans]` | `hiso1.trans hiso2`（Hypermap.lean:8281）+ `IsHypermapOfListTl` 见证槽 = 构造件 `hypermapOfList_isHypermapOfListTl`（TameLp:6139） |

结论槽说明：HOL 直写 `iso H (hypermap_of_list (fgraph gH))`；Lean 孪生按 Assembly
接口形状以 `∃ H' : Hypermap (ℕ × ℕ), IsHypermapOfListTl g.fgraph H' ∧ H.Iso H'`
表达（H' := 构造件本身，规格见证同时给出）。三桥（模块头记账）：GoodGraphV4 镜像
同体 defeq（Assembly:2521 wrapper `exact` 直通先证）、`H.Iso ↔ HypermapIso` 同体
defeq、`IsHypermapOfListTl ↔ IsHypermapOfList` 四字段匿名构造器各一行。

**`restrictedHypermapsArePlaneGraphsV4Set_of_num`（层归约胶水）**：桥给
`Ln/hg/hgnN/hiso2` → DAKEFCC 把前提 antecedent 的 is_restricted 沿 hiso2 运到 num 侧
喂 `hp` → `Iso.trans` 收口。**意义：J 战役只需攻 num 层 reduction 链 + 一座桥，
Set 层槽自动跟随。**

**`jcajyduShell`（HOL JCAJYDU:53-89）**：`DISCH_TAC`（收 hp）→ `MATCH_MP_TAC
JCAJYDU1`（:54）——本证明即 `jcajydu1Shell (restrictedHypermapsArePlaneGraphsV4Set_of_num
hp htx) H hres`：HOL :55-73 的 JXBJOAB 取 Ln + iso_list_good_list/nodes 运输 +
GNBEVVU 补 iso 的**全部跨型内容**收进 `htx` 槽；RXOKSKC/DAKEFCC/iso_trans 在
`jcajydu1Shell` 内逐段对应（如上表）。

## 4. 与 SCOUT.md 预估的出入（勘误，机器证据为准）

**出入 1（实质）：壳的"全部前置已就位"不成立——缺一座 Set α → ℕ 跨型桥。**

- SCOUT §4 前置表：RXOKSKC / JXBJOAB / GNBEVVU / DAKEFCC / isoListRestricted /
  iso_trans。实测分层：RXOKSKC（TameList69:605）产出在 **Set α 层**
  （`L : List (List (Set α))`，`hypermapOfListG` 泛型）；而 JXBJOAB
  （TameList1:175）按其 honest-narrowing 记档（:169-176 原文：「跨类型推广……
  对 spine 消费侧无消费点，不展开——NEEDS 不挂号」）收窄为 **ℕ→ℕ 单态**
  （`JXBJOAB (L : fgraph ℕ) : ∃ Ln : fgraph ℕ, IsoListSpine L Ln [] []`，证人 `id`）；
  iso_list 全族（PEUTLZH/GNBEVVU/isoListRestricted TameList19:342）同域 ℕ→ℕ。
- HOL 壳恰恰消费 JXBJOAB 的**跨型**内容：JCAJYDU.hl:57 `INTRO_TAC JXBJOAB [`L`]`
  把 `(A->bool)list list` 编码到 `num list list`（INJ_NUM_EXISTS，tame_list.hl:3719）。
  该跨型版树内零移植（grep `INJ_NUM_EXISTS|Countable` 于 TameSpine/TameLp：仅
  注释命中；iso_list 层无跨型定理）。
- 结论：SCOUT §6-C1「壳前置全就位，链通即插」对 **HOL 组装表**成立，对 **Lean 树**
  差一座桥。本波不硬凑（AGENTS §2/§7），把桥立为显式槽 `rxNumTransport`。
- SCOUT §2「JXBJOAB（已移植 TameList1）」一条应按上述收窄注记理解——已移植的
  是 ℕ 单态形，跨型形未移植。此勘误建议随 §8 对表入队列日志。

**出入 2（签名）**：任务模板签名 `(hp) {α} [DecidableEq α] (H) (hres)` 实测不可证
（出入 1）；本模块签名加显式参数 `htx : rxNumTransport α`（插在 `[DecidableEq α]`
与 `H` 之间），`hp` 槽位置与模板逐字同形（在 `{α}` 之前）。J5 Assembly 收口时
`htx` 由跨型桥的成品填入。

**补充发现（利好，非出入）**：跨型桥的**编码件**已在树内且泛型无损——
`injNumExists`（TameList5:211，HOL INJ_NUM_EXISTS :3719 的移植：
`Set.Finite A → ∃ j : α → ℕ, Set.InjOn j A`，`Fintype.equivFin` 路线）。桥缺的是
**rx 层跨型运输**：`rxGoodList`/`rxFindFace`/`hypermapOfListG` 沿 `MAP MAP φ`
的保持性（= HOL map_good_list :3403 / find_face_map :3450 / hypermap_of_list_map
:3486 的 rx 层跨型版；树内形全部 ℕ 单态，TameList1:100-123 有可仿写的 ℕ 先例）。

**「壳不吃 hp」检查（工单要求如实报）**：不成立。三条壳定理在证明体直接
`obtain` `hp`/`hpSet` 结论分量（∃gn…），删任一参数即编译失败（类型级消费）；
HOL 侧同构——reduction5.hl:150 是真证定理（`MATCH_MP_TAC Reduction3.reduction_F` +
`assumption_setK10`），非空前提。**无「jcajydu 可直接真闭」的迹象。**

## 5. UNRESOLVED

1. **`rxNumTransport` 填证**（跨型 iso_list 打包）：树内零命中，本波只立槽。
   内容清单 = `MAP MAP φ` 沿 rxGoodList/rxFindFace/rxListOfDarts/rxNodesOfListSet 的
   保持性 + `hypermapOfListG L ≅ hypermapOfListG (MAP MAP φ L)` + num 侧
   GoodList/GoodListNodes 组装。复用件指针：`injNumExists`（TameList5:211）、
   ℕ 形先例逐条可仿写（TameList1:100-123 mapGoodList/findFace/hypermapOfList_iso_map）。
   量级外推 ~300-600 Lean 行（按 TameCorr 密度 2.6x 折 HOL ~120 行映射段），
   **未做逐引理深侦**，开工前需 30 分钟级复核。
2. **Assembly 收口波（J5 wrapper）**：`Assembly.jcajydu := jcajyduShell (reduction5
   孪生) (跨型桥) H hres` + 三桥折算 + 删 :2509 sorry——依赖 reduction 链，本波
   零触碰 Assembly（边界纪律 ✓）。
3. rxNumTransport **不依赖** reduction 链（纯现树件），可与 J0 并行开工——编排者
   排队时可当独立批处理。

## 6. import 面与 olean（内存纪律）

三 imports 全部有 olean（`ls lean/.lake/build/lib/lean/Kepler/...` 实证）：
`Kepler/Text/TameSpine/TameList69.olean`、`.../TameList1.olean`、
`Kepler/Text/TameCorrList.olean`（其余传递：TameLp/Graphs/GoodListDefs/Hypermap/
TameList64-68 链均已有）。**零缺件、零连锁重编需求。** 环安全：闭包 grep 无
`^import Kepler.Assembly$`（唯一 Assembly 触点 = P6-C 非环底座 GoodListDefs）；
独立探针实证闭包不暴露 Assembly 主模块（Evidence.md §3）。

## 7. 编译与验收记录

命令纪律：`cd lean && nice -n 19 lake env lean <单文件>`，严格串行，前置
`vm_stat | head -3`。一处工具链偏差如实记档：纪律模板中的 `-o /tmp/...olean` 形
被本机 lake 拒绝（`input file '...' must be contained in root directory`——输入文件
在仓根之外时），改用无 `-o` 形（TameCorr 岛协议同款探针编译；产物证据 = RC +
log，非 olean 文件）。四次编译全部 RC=0：探针（名字/实例）、壳模块×2（第一轮
1 处真错：`def` 隐式 binder 不可显式应用，改显式后过）、环自检探针（预期 RC=1）。
逐字输出见 `logs/`（probe_names.log / JcajyduShell_compile1.log /
JcajyduShell_compile2.log / ring_check.log）与 Evidence.md。

## 8. 对表建议（编排者）

- `docs/priority-queue.md` §1：jcajydu-c1 壳波 → 已交付（本 DELIVERY）；
  §8 日志一条：C1 壳落地 + 出入 1 勘误（JXBJOAB 跨型形未移植；SCOUT §2/§4 相应
  条目注记）。
- J 战役（方案 A）立项规模更新：J5 波原估「壳 300–450 行」中壳本体已在本波完成；
  新增独立批 = rxNumTransport 桥（~300-600 行，不依赖 J0-J4，可即刻并行）。
- 方案 B（SF 接口化，若用户裁决启用）：本模块 `restrictedHypermapsArePlaneGraphsV4`
  即接口槽原形，壳可直接消费，不返工。
