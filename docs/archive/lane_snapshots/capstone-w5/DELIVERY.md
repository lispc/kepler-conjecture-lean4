# capstone-w5 交付（M0b 第五件：w4 后新闭/新增 36 条干净出口，五根 delta capstone + Assembly 接线）

## 一句话结论

w4 生成基线 `64959a80` 之后、本车道冻结 HEAD `f51ed20b` 之前，7 个变化
模块的 **512 条**公开 top-level `theorem` 全量实测；机械 A/B 得到 **53 条**
候选（36 条 sorry 新闭 + 17 条新公开件），按 workorder 跳过 LA10 的 17 条后，
`clean ∩ ∉ 既有 capstone` 的 **36 条**出口收束为五根 delta capstone
（`la3_capstone_w1` 8 / `la6_capstone_w4` 3 / `la14_capstone_w4` 16 /
`la16_capstone_w1` 2 / `la34_capstone_w5` 7），五根独立探针均恰为标准三；
LocalConcl 副本 standalone `lean -o` RC=0 / 0 error（+652 行纯插入），
Assembly 副本 HEAD 基线与插入版各编一次均 RC=0，根定理公理面逐字相同
（628 行 / 37,969 字节，sha256 `97fba420…`），新 Assembly olean 的 strings
中五个新名 0→1；两个 kit 在收工 HEAD `4fd0fd4d` 上 `git apply --check -p1`
通过、删除面为 0；主仓零写入（工作树仅有他车 la18-sumazim 的
`M lean/Kepler/Text/LocalAuto18.lean`，本车道未读未写）。

## 1. 五根 delta capstone 与出口表

| capstone | 模块 | 出口数 | `#print axioms`（独立探针） |
|---|---|---|---|
| `la3_capstone_w1` | LocalAuto3 | 8 | propext, Classical.choice, Quot.sound |
| `la6_capstone_w4` | LocalAuto6 | 3 | propext, Classical.choice, Quot.sound |
| `la14_capstone_w4` | LocalAuto14 | 16 | propext, Classical.choice, Quot.sound |
| `la16_capstone_w1` | XivphksKit（LA16 材料） | 2 | propext, Classical.choice, Quot.sound |
| `la34_capstone_w5` | LocalAuto34 | 7 | propext, Classical.choice, Quot.sound |
| **合计** | | **36** | |

出口清单（源声明顺序；括号内为 lane HEAD `f51ed20b` 源文件行号）：

```text
la3_capstone_w1 8
IDENTIFY_AZIM_CYCLE (LA3:751), FIRST_AAUHTVE (LA3:1490),
HYP_LEMMA (LA3:1515), ELMS_OF_HYPERMAP_HYP (LA3:1524),
FAN_IMP_BIJ_V_NODE_OF_HYP (LA3:1919), LOCAL_FAN_IMP_BIJ_FF_NODES (LA3:1990),
WRGCVDR (LA3:2167), IMP_FAN_V_PRIME_E_PRIME (LA3:2247)

la6_capstone_w4 3
HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih (LA6:2809),
CONDS_IN_V_PRIME_NUM2 (LA6:3166), PROVE_THE_SLICE_ASSUMPTION (LA6:3570)

la14_capstone_w4 16
w15_char3 (LA14:5126), w15_affLt_swap (LA14:5191),
OPPOSITE_SIDES_IMP_INTER (LA14:5225), SUCCESSIVE_RHO_NODE1_AFF_LT (LA14:5291),
TWO_SIDES_SUCESSIVE (LA14:5330), w15_clf2 (LA14:5363),
CNVX_IMP_INTERIOR_ANGLE_PI (LA14:5386), CONV02_SU_CONV2 (LA14:5554),
AZIM_EQ_PI_ALT (LA14:5634), w16_affGe_empty_singleton (LA14:5745),
w16_smul_mem_affGe (LA14:5791), w16_smul_mem_affLt (LA14:5798),
w16_affGt_empty_subset (LA14:5805), w16_noWrap (LA14:5867),
MONO_AZIM_AS_BTA_I (LA14:6145), EGHNAVX (LA14:6211)

la16_capstone_w1 2
XIVPHKS_p16 (XivphksKit:360), XIVPHKS_SHIFT_p16 (XivphksKit:620)

la34_capstone_w5 7
DEFORMATION_LUNAR_AFFINE_HULL_p34 (LA34:5128),
DEFORMATION_LUNAR_AFFINE_HULL_V1_p34 (LA34:5164),
V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34 (LA34:5213),
INTERIOR_ANGLE_SAME_V3_DEFOR1_p34 (LA34:5695),
DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34 (LA34:7394),
V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34 (LA34:7432),
INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34 (LA34:7607)
```

每条出口单独实测的 `#print axioms` 面**恰为标准三**（不是子集）：
36/36 条均为 `[propext, Classical.choice, Quot.sound]`
（`logs/delta_faces.txt`），因此五根合取的公理面也恰为标准三。声明 kind
全部为 `theorem`；无 `✝` 私有常量引用；无宇宙多态；无 sorry。

**与 workorder 预期清单的对齐**：LA16 `XIVPHKS_p16`/`XIVPHKS_SHIFT_p16` 2 ✓；
LA34 W9 2 + W10 3 + W11 2 = 7 ✓；LA14 w16 新公开件（`EGHNAVX`/
`MONO_AZIM_AS_BTA_I`/`CONV02_SU_CONV2`/`AZIM_EQ_PI_ALT` 等）16 条 ✓；
LA6 conds2 2 + HAFL 组装定理 1 = 3 ✓；LA10 17 条按 workorder 跳过 ✓；
LA3 实测 **8** 条（workorder 写 w2 5，但机械 A/B 显示 w1 的
`IDENTIFY_AZIM_CYCLE`/`IMP_FAN_V_PRIME_E_PRIME`/`ELMS_OF_HYPERMAP_HYP`
也晚于 w4 基线，故一并纳入）；misc 无（其余模块自基线起无变化）。
w4 交付风险 §1 挂账的 4 条漂移件（XIVPHKS 2 + LA34 W9 2）已由本车道补上。

## 2. 差集方法与去重

- **基线/测量点**：w4 生成基线 `64959a80`；本车道开工冻结 HEAD
  `f51ed20b`。全部枚举、A/B、conjunct 生成只读 `git show <ref>:` 快照，
  不读并发脏工作树（施工期间工作树曾有他车 `M LocalAuto18.lean`，收工时已由其自行落库）。
- **变化模块全集（机械取自 git）**：
  `git diff --name-only 64959a80..f51ed20b -- lean/Kepler/Text/` =
  LocalAuto3 / LocalAuto6 / LocalAuto10 / LocalAuto14 / LocalAuto16 /
  LocalAuto34 / XivphksKit（新模块），共 **7** 个；LocalConcl/Assembly
  的变化是 w4 kit 本身，不作为出口源。
- **全量枚举**：7 个模块公开 top-level `theorem` 共 **512** 条
  （LA3 99 + LA6 119 + LA10 54 + LA14 70 + LA16 44 + LA34 123 + Xivphks 3），
  每模块一份 `#check @` + 一份 `#print axioms` standalone 探针
  （`logs/probe_{sigs,ax}_*`，并发 ≤3、`nice -n 19`，全部 RC=0）。
- **全局名字级 A/B**：基线侧扫描 LocalAuto1–38 共 **5,780** 条公开
  theorem/lemma 声明（`git show 64959a80:`）；HEAD 侧 7 个模块共 867 条声明。
  `(a) 新闭` = 基线声明体含 `sorry`（注释剥离后的 token 检测，覆盖行内
  `:= sorry`）、HEAD 无 `sorry`：**36** 条（LA3 8 / LA6 2 / LA10 17 /
  LA34 7 / Xivphks 2）；`(b) 新公开` = HEAD 存在、基线完全不存在该名字的
  公开 theorem：**17** 条（LA6 HAFL 1 + LA14 16）。候选合计 **53** 条。
  全局名字级比较正确处理了 `XIVPHKS_p16` 从 LocalAuto16 搬到 XivphksKit
  的模块迁移（dcb7f63d 重构）。
- **口径（与 w4 的差异）**：w5 的 delta 定义为
  `(新闭 ∪ 新公开) ∩ clean ∩ (∉ 任何既有 capstone)`。w4 的 52 条已全部被
  w4 四根 capstone 收录；本车道只收 w4 基线的增量，不做"当前全部 clean
  出口 − capstone"（那会重新纳入 w4 §8.6 所述 687 条旧出口，属
  full-residual 车道）。
- **清洁度实测**：候选 53 条中，LA10 的 2 条（`SIMPLE_FACE_DISJOINT_NODE_MAP_2`/
  `DIH2K_FACE_SIMPLIZED`）为宇宙多态，但按 workorder 已整体跳过 LA10；
  其余 36 条 in-scope 全部 `axiom face == {propext, Classical.choice, Quot.sound}`、
  无 `✝`、kind=`theorem`、非宇宙多态（`logs/classify_report.txt`）。
- **严格去重**：解析 lane HEAD LocalConcl 全部 **28** 根 capstone
  （w1/w2/w3/w4 + 旧根 + 三个 wire 根）的 conjunct 注释与 wire 体
  `*_discharged`，成员名 **1,218** 个；再并上 PackingConcl 的 **5** 根
  （**322** 个成员名），合计 **33 根 / 1,540 个成员名**（两文件成员集不交）。
  36 条 delta 与该集合交集 = **0**（`logs/dedup_report.txt`）；五个新根名
  在基线 LocalConcl 中均不存在（首次声明）。workorder 的"30 根 / 1,400+
  成员名"为近似簿记；按实测口径（28+5=33 / 1,540）交叉仍为 0。

各模块候选/入账条数：

```text
la3  8/8   (全部 sorry 新闭)
la6  3/3   (2 新闭 + 1 新公开 HAFL)
la10 0/17  (workorder scope skip；17 条全部 exact-std3，其中 2 条宇宙多态)
la14 16/16 (全部新公开)
la16 0/0   (LA16 自身无新闭；XIVPHKS 2 条在 XivphksKit)
la34 7/7   (全部 sorry 新闭)
xivphks 2/2 (sorry 新闭)
```

## 3. 生成器、splice 与环境对齐

- **生成器**：`scripts/gen_items_w5.py`（由 capstone-w4 同款机械管线改写，
  零手抄；probe 解析、源签名切分、variable 作用域、autoImplicit 泄漏处理、
  splice 全部复用）。输入 `logs/theorems_*`、`logs/newly_closed_*`、
  `logs/delta_*`、`logs/probe_{sigs,ax}_*` 与 `src/`（`git show f51ed20b:`
  的 7 个模块影子源）。conjunct 文本 = 模块源声明签名逐字（在
  binder/conclusion 分隔冒号处机械切分）；body = 出口常量装配；
  零新证明义务、零新 import。重跑一次生成器得到逐字节相同的 Work 文件
  （确定性已验证）。
- **环境对齐 scope（纯插入）**：LA3 复刻模块本地 `open Kepler.Geom
  Kepler.Text.Fan Set Classical` 中的 `Kepler.Text.Fan`
  （LocalAuto3:90）；LA6 复刻 `open Kepler.Text.Fan`（LocalAuto6:50）；
  LA14 复刻 `open Kepler.Text.V3Coe`（LocalAuto14:75）；XivphksKit 与
  LocalAuto34 只有 `open Kepler.Geom Set Classical`（LocalConcl 已全局
  open，无需 scope）。**零 import 变化**：LA3 经
  LocalConcl → LocalAuto14 → LocalAuto6 → LocalAuto3 传递可达，LA10 同理。
- **printer-form 3 条**：LA6 `CONDS_IN_V_PRIME_NUM2`/
  `PROVE_THE_SLICE_ASSUMPTION` 与 LA34 `DEFORMATION_LUNAR_AFFINE_HULL_p34`
  的源签名留下 autoImplicit 自由变量（`v w`/`v w fw n`/`v w1`），conjunct
  用"源签名 + printer 头部隐式 binder 显式化"（保留源码的
  `({v, w} : Set V3)` 类型标注，否则 `Insert`/`Set` 实例会卡住）；
  逐条注释已标注 printer-form。语义由 `⟨…⟩` elaboration 复核。
- **`@` 前缀 4 处**：LA3 `WRGCVDR`/`IMP_FAN_V_PRIME_E_PRIME`、LA14
  `CONV02_SU_CONV2`/`w16_affGt_empty_subset`（单合取裸 forall 型，body 用
  `@` 显式传参）。其余 32 条顶层是隐式 binder 开头的 Pi 或普通合取项，
  由生成器统一判定。
- **LocalConcl 纯插入**：在最后一个列 0 `end Kepler.Text` 之前插入
  **652 行**（kit numstat `652 0`）：section doc + 五根
  `set_option maxHeartbeats 50000000 in` + docstring + 合取 theorem +
  每根自带 `#print axioms` 探针。全部旧行未动（前后缀逐行相同）。
- **Assembly 纯插入 7 行**（`have hmisc := misc_capstone_w1` 之后；
  kit numstat `7 0`；2 行中文注释 + 5 行 `have`）：

```lean
  have hla3d := la3_capstone_w1
  have hla6d := la6_capstone_w4
  have hla14d := la14_capstone_w4
  have hla16d := la16_capstone_w1
  have hla34e := la34_capstone_w5
```

  五根 capstone 的类型都是 `And` 合取（无单合取裸 forall），顶层不是隐式
  binder 开头的 Pi，故**不需要** `@` 前缀。旧 `have` 全部保留未动。

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方地图仪器）

环境：Lean 4.32.2 原生 arm64；`LEAN_PATH=/tmp/capstone-w5/out:<lake env
LEAN_PATH>`；`out/` 为自主仓 `.lake/build/lib/lean/Kepler` 的 APFS COW
clone（开工 04:36 时点，Olean 快照）。因主仓 `.lake` 在 HEAD 后已推进、
部分 olean 早于 `f51ed20b` 的新闭 commit（LA3 03:50 / LA6 04:27 /
LA10 04:25 / LA34 04:21 均早于各自最新落库），本车道在 clone 内按依赖序
**重建** XivphksKit → LA3 → LA10 → LA6 → LA14 → LA16 → LA34（全部 RC=0）
再编 LocalConcl/Assembly；主仓 `.lake` 零写入。

1. **LocalConcl 副本**：`lean -R …/wk/lean -o out/Kepler/Text/LocalConcl.olean`，
   RC=0，`error` 行 0，44.3 s，+652 行纯插入。构建日志内五根探针：

```text
'Kepler.Text.la3_capstone_w1'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la6_capstone_w4'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la14_capstone_w4' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la16_capstone_w1' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la34_capstone_w5' depends on axioms: [propext, choice, Quot.sound]
```

   （`open Classical` 上下文把 `Classical.choice` 打印为 `choice`；同一常量。）
   独立探针模块 `logs/probe_capstones_w5.lean` 重编 RC=0，五面均为
   `[propext, Classical.choice, Quot.sound]`，输出 sha256
   `9218d604d2f63bbf84255b28ca9062ce1d5c56e741510173637d279c372b0917`。
2. **Assembly 副本**（两份都对新 LocalConcl 编译）：
   - HEAD 版基线（`wk_base/`，与 `git show f51ed20b:` cmp 一致）：RC=0，
     0 error，33.1 s；
   - 插入 7 行版：RC=0，0 error，36.6 s；
   - 两份独立探针 `#print axioms Kepler.Assembly.the_kepler_conjecture_from_interfaces`
     输出逐字相同：628 行 / 37,969 字节，sha256 均为
     `97fba4205fd3dd8ec095e8dde9e67c3e56e37b2606d07b7157f9662718181348`
     （与 w4 收工读数逐字相同）；根面仍是原有的 `propext, sorryAx,
     Classical.choice, Quot.sound` + `native_decide` 公理集，36 条干净
     出口未改变它。
3. **strings 旧→新**（Assembly olean）：

```text
la3_capstone_w1   old=0 new=1
la6_capstone_w4   old=0 new=1
la14_capstone_w4  old=0 new=1
la16_capstone_w1  old=0 new=1
la34_capstone_w5  old=0 new=1
```

4. **结构自检**（`logs/verify_output.txt`）：Work LocalConcl 相对基线为
   14775 行公共前缀 + 652 行插入 + 1 行后缀（`end Kepler.Text`），纯插入；
   插入段剥离注释/文档串后 `\bsorry\b` = 0；36 个 conjunct 注释名唯一且
   恰为 delta 全集；每条名字在其所属 capstone 装配体中恰出现一次；
   五个根名在基线不存在；36/36 出口面 exact-std3。
5. **kit**：`git apply --check -p1` 两文件在收工 HEAD `4fd0fd4d` 上 OK
   （`logs/kit_applycheck.txt`）；apply 到 HEAD 副本后与 Work 文件一致。
   Kit sha256：

```text
aa8940084106b02f0e41f22f378982d659a6a74e2f5b7284edcd2bfba117cb45  kit-localconcl.diff
554639dc17ba318f054eddcb6d82c502b29643bccdd70ab8451bfdac306b9372  kit-assembly.diff
```

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
7	0	lean/Kepler/Assembly.lean
652	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处均纯插入）。

## 6. 预期 cone 增量

36 条新出口。按 LV 经验比 2.59 fresh 节点/exit：36 × 2.59 ≈ **93 个
nominal fresh 节点**；但 LA14 的 8 条 `w15_*`/`w16_*` 辅助引理与
`EGHNAVX`/`MONO_AZIM_AS_BTA_I` 的证明体高度重叠（消费 EGHNAVX 时这些
辅助件本就在 proof term 内），LA3 的 `HYP_LEMMA`/`FIRST_AAUHTVE` 也可能
已被同根其它出口消费，边际会低于 nominal。给出区间 **45–110**；精确值由
编排者 e2e 闸与仪器实测。

## 7. 预算自报

工具调用约 50 次（上限 120），墙钟约 20 分钟（上限 3 h）；无 2-strike
（两次自纠：① 初次 `strings`/根面对比误用 in-file `#print axioms` 的
短名输出，改为 w4 同款独立 probe 模块后与 w4 读数逐字一致；② 首轮
delta 顺序把 LA6 的"新闭 + 新公开"拼接后非源序，修正 classify 按源行号
排序后重新生成/重编，Work 确定性不变）。未跑 `lake build`、`auto_gate.sh`、
官方地图仪器；编译并发 ≤3（探针 3 路；模块重建分波 ≤3），全部
`nice -n 19`。

## 8. 风险

1. **HEAD 飞行漂移**：开工/测量 HEAD `f51ed20b`，收工 apply-check 时点 HEAD
   `4fd0fd4d`。窗口内 `git diff f51ed20b..4fd0fd4d -- lean/Kepler/` 仅
   `LocalAuto18.lean`（+443/−8，`1da46426` la18-sumazim-w1 落库：
   `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` 闭，own-sorry 13→12）；LocalConcl /
   Assembly 未变，故 kit 在 `4fd0fd4d` 上 apply-check 通过。该 LA18 新闭
   出口**未纳入**本 kit（与 w4 对漂移件同款处理），是 w6 top-up 的首选；
   飞行中的 la6-hafl-r1-w2 / la34-taUSTAR-w12 / la14-xiv-w17 若继续落库
   新出口，同需 w6。主仓最终 `git status` 干净（他车 la18 改动已自行落库），
   本车道全程零写入。
2. **workorder 计数口径**：workorder 写"30 根 / 约 1,400+ 成员名"，实测
   LocalConcl 28 根 / 1,218 名 + PackingConcl 5 根 / 322 名 = 33 根 /
   1,540 名。36 条 delta 对 LocalConcl-only 与 union 两种集合交集均为 0，
   结论不受影响。
3. **LA10 跳过理由已过时**：workorder 说"LA10 不在 import 图"，但
   `697e3dfc` 已加 `LocalAuto6 → LocalAuto10`，LA10 现经
   LocalConcl → LA14 → LA6 → LA10 传递可达。本车道仍按 workorder 跳过其
   17 条（全部 exact-std3，2 条同时宇宙多态）；未来波次可零 import 接入。
4. **LA3 实测 8 条而非 workorder 的 5 条**：多出的 3 条来自 `1de7a0ba`
   la3-identify-w1（`IDENTIFY_AZIM_CYCLE`/`IMP_FAN_V_PRIME_E_PRIME`/
   `ELMS_OF_HYPERMAP_HYP`），落库时间晚于 w4 基线，按机械 A/B 纳入。
5. **LA14 的 16 条"新公开件"含 8 条辅助引理**（`w15_char3`/
   `w15_affLt_swap`/`w15_clf2`/`w16_affGe_empty_singleton`/
   `w16_smul_mem_affGe`/`w16_smul_mem_affLt`/`w16_affGt_empty_subset`/
   `w16_noWrap`），是证明 `EGHNAVX`/`MONO_AZIM_AS_BTA_I` 时一并公开的
   clean 定理（全部 exact-std3）。若审阅只接受 headline 端口
   （EGHNAVX/MONO/CONV02/AZIM_EQ_PI_ALT + w15 三项），可把 la14 根裁到
   8 条、总数 36→28（生成器机械重跑即可）。
6. **根公理面仍含 sorryAx / native_decide**：这是既有 e2e 锥的信任面，
   36 条干净出口不改变它；本车道只保证新 capstone 自身面恰标准三。
7. **验证环境是 olean COW 快照**：`out/` clone 自主仓 `.lake` 的开工时点；
   由于主仓 olean 部分早于 HEAD 新闭 commit，已在 clone 内按依赖序重建
   7 个变化模块（RC=0），读数对应 `git show f51ed20b:` 源，而非主仓
   `.lake` 的当前状态。并发车道后续重建主仓 `.lake` 不会影响本快照。
8. **`la16_capstone_w1` 的模块归属**：两条出口在 `dcb7f63d` 抽出的
   `XivphksKit.lean`，根名仍按 p16/LA16 命名；conjunct 注释锚点为
   `XIVPHKS:360/620`（该文件无 LocalAuto16 行号）。`FSQKWKK_p16` 已在
   w4 的 `misc_capstone_w1` 中，本车道未重复纳入（去重交集 0）。
