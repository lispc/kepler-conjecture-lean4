# capstone-refresh-w2 交付（M0b 第二件：45 条增量出口，五根 delta capstone + Assembly 接线）

## 一句话结论

LA14 / LA37 / LA28 / LA34 / LA6 五个文本塔在 w1 基线（HEAD `4a8f8914`）之后新闭的
45 条干净公开出口（5 / 1 / 14 / 9 / 16）已各自收束为一根增量 capstone
（`la14_capstone_w2` / `la37_capstone_w2` / `la28_capstone_w2` /
`la34_capstone_w2` / `la6_capstone_w1`），五根 `#print axioms` 均恰为标准三
`[propext, Classical.choice, Quot.sound]`；LocalConcl 副本 standalone 编译
RC=0 / 0 error，Assembly 副本在 `hla17` 之后纯插入 5 行 `have` 后 RC=0 /
0 error，根定理公理面与 HEAD 基线逐字相同（sha256 `97fba420…`，628 行），
新 Assembly olean 的 strings 中五个新 capstone 名 0→1；两个 kit 均
`git apply -p1` 通过、删除面为 0。

## 1. 五根 delta capstone 与出口表

| capstone | 模块 | 闭件波次 | 出口数 | `#print axioms`（独立探针） |
|---|---|---|---|---|
| `la14_capstone_w2` | LocalAuto14 | W9 + W10 | 5 | propext, Classical.choice, Quot.sound |
| `la37_capstone_w2` | LocalAuto37 | B11 | 1 | propext, Classical.choice, Quot.sound |
| `la28_capstone_w2` | LocalAuto28 | W7 | 14 | propext, Classical.choice, Quot.sound |
| `la34_capstone_w2` | LocalAuto34 | W5 | 9 | propext, Classical.choice, Quot.sound |
| `la6_capstone_w1` | LocalAuto6 | sweep-w3 | 16 | propext, Classical.choice, Quot.sound |
| **合计** | | | **45** | |

出口清单（源声明顺序；括号内为源文件行号）：

```text
la14_capstone_w2 5
YBTASCZ1_p14 (LA14:1757), YBTASCZ2_p14 (LA14:1839), YBTASCZ3_p14 (LA14:1864),
zlz_wedge_refl_p14 (LA14:3621), zlz_wedge_open_p14 (LA14:3666)

la37_capstone_w2 1
SUB_LUNAR_DEFORM_LEMMA_p37 (LA37:2250)

la28_capstone_w2 14
DEFORMATION_AZIM_V3_DEFOR_V1_MK_p28 (2626), V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_p28 (2901),
DEFORMATION_AZIM_V3_DEFOR_SUB_MK_p28 (2938), V3_DEFOR_EQ_IN_FF_SUC_MK_p28 (3156),
V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_p28 (3199), DEFORMATION_AZIM_V3_DEFOR_SUC_MK_p28 (3268),
V3_DEFOR_EQ_IN_FF_NOT_MK_p28 (3487), V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28 (3508),
DEFORMATION_AZIM_V3_DEFOR_NOT_MK_p28 (3528), DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_p28 (3747),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_p28 (3830),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28 (3853),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (5975),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES_p28 (6000)

la34_capstone_w2 9
DEFORMATION_AZIM_V3_DEFOR_V1_p34 (3670), DEFORMATION_AZIM_V3_DEFOR_V1_V1_p34 (3758),
RHO_FUN_DEFORMATION_V3_DEFOR_p34 (4494), DEFORMATION_DIST_LE_V3_DEFOR_A_TWO_CASES_p34 (4625),
DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_TWO_CASES_p34 (4642),
DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_TWO_CASES_p34 (4714),
DEFORMATION_DIST_LE_2_TWO_CASES_p34 (4744), DEFORMATION_V3_DEFOR_EDGE_TWO_CASES_p34 (4778),
DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_p34 (5053)

la6_capstone_w1 16
NOT_COLL_ORTHONORMAL (318), CONTINUOUS_FUN_DISTINCT_FINITE_SET (596),
CONTINUOUS_ATREAL_INJ_PRESERVED (632), CONTINUOUS_ATREAL_DISTINCT_FINITE (669),
DIJ_AFF_GE_PARTITION (719), AFF_GE_WEDGE_DISJOINTION (802),
AZIM_POS_IMP_CYCLIC_SET (919), CROSS_PAIR_NOT_IN_FF (1043),
FACE_MAP_ADD_SET2_EQ (1137), LOCAL_FACE_MAP_RHO_NODE1 (1178),
LOCAL_FAN_SIMPLE_HYP (1237), WEDGE_IN_FAN_LOFA_DETER (1284),
LOCAL_FAN_ORBIT_MAP_VITERFF (1328), WEDGE_IN_FAN_LOFA_DETER2 (1685),
AFF_SUB_PLANE (1698), LUNAR_DEFORM_PRESERVE_NORM (1745)
```

每条出口单独实测的 `#print axioms` 面都**恰为标准三**（不是子集）：45/45 条
均为 `[propext, Classical.choice, Quot.sound]`，因此五根合取的公理面也恰为
标准三。

## 2. 差集方法与去重

基线：w1 生成时 HEAD `4a8f89143522d540fada204a359d0b7ac2ef43c3`。

1. **新闭集合（A/B 源体 sorry 差异）**：对五个模块分别取
   `git show 4a8f8914:lean/Kepler/Text/<mod>.lean` 与当前树，按顶层声明
   （含 `private` 辅助件）切块，计算“基线体含独立 `sorry` 行、当前体不含”
   的公开 `theorem` 名为 `newly_closed`。结果与四个落库提交逐字吻合：
   LA14 W9 `fb2f1ae1` + W10 `d5cb6d96` = 5；LA37 B11 `7802b222` = 1；
   LA28 W7 `3d3c617b` = 14；LA34 W5 `f977018b` = 9；LA6 sweep-w3
   `e9d847fa` = 16（LA6 own-sorry 43→27）。
2. **当前清洁度实测**：五个模块公开顶层 theorem 全量枚举为
   54 / 49 / 105 / 123 / 118 条；用 standalone `#check @FQN` 与
   `#print axioms FQN` 双探针实测。45 条新闭出口全部：
   - `#print axioms` 面恰为标准三，无 `sorryAx`、无其它公理；
   - 无模块私有常量引用（`#check @` 无 `✝`）；
   - 声明 kind 为 `theorem`（无 def-kind）；
   - 非宇宙多态（无自由 `Sort`/`Type`）。
   因此本波机械剔除数 = 0。
3. **与旧 capstone 去重**：从 LocalConcl 中解析旧 capstone 的逐条 conjunct
   注释（`-- N. NAME (TAG:line; ...)`）：`la14_capstone_w1` 39 条、
   `la37_capstone_w1` 38 条、`la28_capstone_w1` 42 条、
   `la34_capstone_w1` 52 条；LA6 无旧 capstone。45 条 delta 与旧集合的
   交集均为 **∅**（LA14 0、LA37 0、LA28 0、LA34 0）。新名字全部首次声明，
   旧定理一行未改。
4. **口径说明（重要）**：若按“当前全量 clean − 旧 capstone”而非“w1 后新闭”
   取差集，会得到 LA14 5 / LA37 1 / LA28 53 / LA34 37 / LA6 89（其中 LA6
   为 w1 前已 clean 的 73 条 + 本波 16 条）。本车道按 workorder 的增量语义
   （“只含 w1 之后新闭且标准三的出口”）只收 45 条；余量见 §8 风险 3。

## 3. 生成器、splice 与环境对齐

- 生成器：`scripts/gen_items.py`（由 `capstone-wire-w1/gen_items.py` /
  `lv56-w1` 机械管线改写）。输入为本车道
  `logs/theorems_<tag>.txt`、`logs/probe_sigs_<tag>.out`、
  `logs/probe_ax_<tag>.out`、`logs/newly_closed_<tag>.txt`；
  conjunct 文本 = 模块源声明签名逐字（在 binder/conclusion 分隔冒号处机械
  切分）；body = 出口常量装配；零新证明义务、零新 import。
- **LocalConcl 纯插入**：在最后一个列 0 `end Kepler.Text` 之前插入 817 行
  （`git diff --numstat` = `817 0`）：一段 section doc + 五根
  `set_option maxHeartbeats 50000000 in` + docstring + 合取 theorem + 每根
  自带的 `#print axioms` 探针。五个模块在 LocalConcl 中均已 import
  （LA14:485 / LA28:499 / LA34:505 / LA37:508 / LA6:511），零 import 变化。
- **环境对齐 scope（纯插入，只作用于紧接声明）**：
  - LA37：`attribute [-instance] dartDecEq2 dartDecEq3 in`，复刻
    LocalAuto37:125 的模块本地实例摘除；
  - LA6：`open Kepler.Text.Fan in`，复刻 LocalAuto6:48 的模块本地 open。
- **printer-form 7 条**（源签名把变量留成 autoImplicit 自由变量）：LA28
  2 条（`V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_p28` / `..._NOT_MK_p28`），LA6 5 条
  （`CROSS_PAIR_NOT_IN_FF` / `LOCAL_FACE_MAP_RHO_NODE1` /
  `LOCAL_FAN_ORBIT_MAP_VITERFF` / `WEDGE_IN_FAN_LOFA_DETER` /
  `WEDGE_IN_FAN_LOFA_DETER2`）。conjunct 取 `#check @` 打印的完整签名，
  capstone 保持无参；逐条注释已标注。其余 38 条为源签名逐字。
- **单 conjunct 特例**：`la37_capstone_w2` 只有一个出口，其类型是裸 forall
  而非 `And`，故 body 直接是出口常量（不用 `⟨…⟩`；`⟨…⟩` 会报
  “expected type is not an inductive type”）。
- **Assembly 纯插入 5 行**（`hla17` 之后，`git diff --numstat` = `5 0`）：

```lean
  have hla14b := la14_capstone_w2
  have hla37b := @la37_capstone_w2
  have hla28b := la28_capstone_w2
  have hla34b := la34_capstone_w2
  have hla6 := la6_capstone_w1
```

  `hla37b` 比 workorder 字面多一个 `@`：`la37_capstone_w2` 的类型以隐式
  binder 开头（裸 forall），无期望类型时 Lean 会立刻为这些隐式参数建
  metavariable 并报 “don't know how to synthesize implicit argument”；`@`
  关闭这一 eager 应用，绑定的是同一个完整证明项，语义零变化。其余四行与
  workorder 逐字相同。旧 `have hla34/hla14/hla37/hla17/hla28` 全部保留未动。

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方仪器）

环境：Lean 4.32.2 原生二进制；`LEAN_PATH=<lane out>:<lake env LEAN_PATH>`；
`out/` 为自主仓 `.lake/build/lib/lean/Kepler` 的 APFS clone 快照
（6091 个 olean，COW，只读主仓），本车道自编译 LocalConcl/Assembly。
主仓 `.lake` 零写入。

1. **LocalConcl 副本**：`lean -R … -o out/Kepler/Text/LocalConcl.olean`，
   RC=0，`error` 行 0，+817 行纯插入。构建日志内含五根探针：

```text
'Kepler.Text.la14_capstone_w2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la37_capstone_w2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la28_capstone_w2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la34_capstone_w2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la6_capstone_w1' depends on axioms: [propext, choice, Quot.sound]
```

   （构建日志在 `open Classical` 上下文中把 `Classical.choice` 打印为
   `choice`；同一常量。）独立探针模块 `logs/probe_capstones_w2.lean`
   重编 RC=0，输出五面均为
   `[propext, Classical.choice, Quot.sound]`，sha256
   `8081774b3d2a29b8a246b35cdbfb5310b45928415b8275184e41bfb96585d404`。
2. **Assembly 副本**（两份都对新 LocalConcl 编译）：
   - HEAD 版基线（`wk_base/`，与 `git show HEAD:` cmp 一致）：RC=0，
     0 error，47.38 s；
   - 插入 5 行版：RC=0，0 error，45.17 s；
   - 两份 `#print axioms Kepler.Assembly.the_kepler_conjecture_from_interfaces`
     输出逐字相同：628 行 / 37,969 字节，sha256 均为
     `97fba4205fd3dd8ec095e8dde9e67c3e56e37b2606d07b7157f9662718181348`；
     根面仍是原有的 `propext, sorryAx, Classical.choice, Quot.sound` +
     `native_decide` 公理集，未因 45 条干净出口改变。
3. **strings 旧→新**（Assembly olean）：

```text
la14_capstone_w2 old=0 new=1
la37_capstone_w2 old=0 new=1
la28_capstone_w2 old=0 new=1
la34_capstone_w2 old=0 new=1
la6_capstone_w1   old=0 new=1
capstone_w2 合计  old=0 new=5
```

4. **kit**：`git apply --check -p1` 两文件均 OK（先在 `0baa7bc9` 通过；
   收工复核时 HEAD 已推进到 `5fe9b91f`，再次 apply-check 仍 OK）；apply 到
   HEAD 副本后与 `Work_LocalConcl.lean` / `Work_Assembly.lean` `cmp` 一致。
   主仓 `git status --porcelain` 在收工时最终为空；施工中曾出现他车道的
   `M lean/Kepler/Text/LocalAuto28.lean`（随后以 `34275b97` 落库），
   **本车道从未写入主仓**；LocalAuto28 的读取发生在开工时 clean 工作树，
   且所有 kit 基线取自 `git show HEAD:`。本车道开工 HEAD `f977018b`，
   收工 committed HEAD `5fe9b91f`；`f977018b..0baa7bc9` 只改 `docs/`
   两个文件，`0baa7bc9..5fe9b91f` 为 LA28 W8 落库（+11 件，own-sorry
   19→8），LocalConcl/Assembly 全程零改动。W8 未改本 delta 14 条 W7
   出口的声明签名（逐条 `:=` 前文本比较 `sig_equal=True`），只把部分锚点
   行号平移（+2，TWO_CASES 两条 +518）。

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
5	0	lean/Kepler/Assembly.lean
817	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处均纯插入）。kit sha256：

```text
3eef3df8103c2f437511cc864e785837388b62fb33999a3ab4f2c9f6d750d654  kit-localconcl.diff
e08218c90aeb2492a49fbf3f297d46b7a9aaa841e2a512cf5fe05e017aface6d  kit-assembly.diff
```

## 6. 预期 cone 增量

45 条新出口。按 LV 经验比 2.59 fresh 节点/exit：45 × 2.59 ≈ **117 个
fresh 节点**；考虑与既有锥的重叠（部分 exit 可能已经由其它路径入锥），
给出区间 **90–150**。精确值由编排者 e2e 闸与仪器实测。

## 7. 预算自报

工具调用约 50 次（上限 120），墙钟约 40 分钟（上限 3 h）；其中 2 轮修正
（探针解析、单 conjunct / 合取顺序）各约 4 次调用。未触发 2-strike；
未跑 `lake build`、`auto_gate.sh`、官方地图仪器。10 个全量探针最终以
单路 `nice -n 19` 复跑，输出与首轮逐字相同（并发纪律的最终证据为 ≤1）。

## 8. 风险

1. **`hla37b` 的 `@` 偏差**：见 §3，`@la37_capstone_w2` 是必需且语义等价；
   若审阅要求逐字 `la37_capstone_w2`，可改为把该 capstone 的隐式 binder
   改成显式 binder（会偏离源签名逐字性），或删掉 LA37 delta（损失 1 出口）。
2. **printer-form 7 条**：LA28 2 + LA6 5 的 conjunct 取 `#check @` 打印签名
   （源文件把 `v`/`w` 等留成 autoImplicit 自由变量）；capstone 无参，语义
   由 `⟨…⟩` 装配的 elaboration 复核。若审阅要求全部 conjunct 来自源码文本，
   这 7 条需剔除（LA28 少 2、LA6 少 5）。
3. **增量口径的余量**：本波只收“w1 后新闭”（测量时点 = 开工 HEAD
   `f977018b`）。当前仍有 w1 前已 clean 但从未进任何 capstone 的出口：
   LA28 39 条、LA34 28 条、LA6 73 条（LA6 无旧 capstone，89 条 statable
   clean 中只接了本波 16 条）。此外收工前 LA28 W8 又闭 11 件
   （`34275b97`，未做公理面探针，故未纳入）；若编排者要“全 clean 覆盖”
   或把 W8 也接入，需再发 w3 增量车道。
4. **HEAD / 工作树漂移**：开工 `f977018b`、收工 committed `0baa7bc9`
   （仅 docs）；收工时 `LocalAuto28.lean` 有他车道未提交 `M`。本车道全部
   读取基于开工时 clean 工作树与 `git show HEAD:` 快照；若 LocalAuto28
   后续落库，本 delta 不会失效，但剔除账本（尤其 19 条仍 sorry / 2 条新增
   辅助件）会过时，重跑 `scripts/newly_closed.py` + `gen_items.py gen` 即可刷新。
5. **根公理面仍含 sorryAx / native_decide**：这是既有 e2e 锥的信任面，
   45 条干净出口不改变它；本车道只保证新 capstone 自身面恰标准三。
6. **验证环境是 olean 快照**：`out/` 克隆自主仓 `.lake`（开工时与源一致的
   构建产物，时间戳均晚于源）；主仓 `.lake` 在并发施工中可能被他人重建，
   本车道未写入。
