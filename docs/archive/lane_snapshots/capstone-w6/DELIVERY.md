# capstone-w6 交付（M0b 第六件：w5 后 11 条干净新出口，三根 delta capstone + Assembly 接线）

## 一句话结论

w5 生成基线 `f51ed20b` 之后、本车道开工冻结 HEAD `550697b9` 之前，三个变化
模块（LA6 / LA18 / LA34）的 **295 条**公开 top-level `theorem` 全量实测；
机械 A/B 得到 **11 条**候选（5 条 sorry 新闭 + 6 条新公开件），全部
clean / exact-std3 且与**全部 38 根既有 capstone（1,576 个成员名）**交集
为 **0**；收束为三根 delta capstone（`la6_capstone_w6` 8 /
`la18_capstone_w6` 1 / `la34_capstone_w6` 2），三根独立探针均恰为标准三；
LocalConcl 副本 standalone `lean -o` RC=0 / 0 error（+258 行纯插入），
Assembly 副本 HEAD 基线与插入版各编一次均 RC=0，根定理公理面逐字相同
（628 行 / 37,969 字节，sha256 `97fba420…`，与 w5 读数逐字节相同），新
Assembly olean 的 strings 中三个新名 0→1；两个 kit 在收工 HEAD `7fc5add4`
上 `git apply --check -p1` 通过、删除面为 0；主仓零写入（本车道未写主仓；
收工工作树仅有他车 la31-tower-w1 的 `M lean/Kepler/Text/LocalAuto31.lean`，
本车道未读未写）。

## 1. 三根 delta capstone 与出口表

| capstone | 模块 | 出口数 | `#print axioms`（独立探针） |
|---|---|---|---|
| `la6_capstone_w6` | LocalAuto6 | 8 | propext, Classical.choice, Quot.sound |
| `la18_capstone_w6` | LocalAuto18 | 1 | propext, Classical.choice, Quot.sound |
| `la34_capstone_w6` | LocalAuto34 | 2 | propext, Classical.choice, Quot.sound |
| **合计** | | **11** | |

出口清单（源声明顺序；括号内为开工 HEAD `550697b9` 源文件行号）：

```text
la6_capstone_w6 8
w2_slice_hyp_simple (LA6:2976), HAFL_CIRCLE_FORM_LOCAL_FAN (LA6:3366),
HAFL_CIRCLE_FORM_LOCAL_FAN2 (LA6:3387), monoStepCore_p2 (LA6:4221),
monoStepOrbit_p2 (LA6:4270), monoWindowNowrap_p2 (LA6:4293),
w16_noWrap_p2 (LA6:4333), MONO_AZIM_AS_BTA_I_p2 (LA6:4610)

la18_capstone_w6 1
SUM_AZIM_EQ_ANGLE_LE4_FUN_p18 (LA18:1885)

la34_capstone_w6 2
TAUSTAR_V3_DEFOR_p34 (LA34:5938),
TAUSTAR_V3_DEFOR_TWO_CASES_p34 (LA34:7865)
```

逐条实测 `#print axioms`（`logs/delta_faces.txt`）：**11/11 恰为标准三**
`[propext, Classical.choice, Quot.sound]`。声明 kind 全部为 `theorem`；
无 `✝` 私有常量引用；无 sorry；无宇宙多态。三根合取的探针
（`logs/probe_capstones_w6.out`）也均恰为标准三。

**与 workorder 预期对齐**：LA18 `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18` 1 ✓；
LA6 `MONO_AZIM_AS_BTA_I_p2` 及其 4 个配套 public 件（`monoStepCore_p2` /
`monoStepOrbit_p2` / `monoWindowNowrap_p2` / `w16_noWrap_p2`）✓，
`HAFL_CIRCLE_FORM_LOCAL_FAN`（w5 时仍是 sorry，本次首闭）✓，
`HAFL_CIRCLE_FORM_LOCAL_FAN2` ✓；机械 A/B 另发现 `w2_slice_hyp_simple`
（HAFL 关闭时一并公开）也满足 delta 定义，故 LA6 为 8 条；LA34 W12
`TAUSTAR_V3_DEFOR_p34` / `TAUSTAR_V3_DEFOR_TWO_CASES_p34` 2 ✓。LA14 w17
在开工时尚未落库，按 workorder 跳过并记 w7 漂移（见 §8.1）。

## 2. 差集方法与去重

- **基线/测量点**：w5 生成基线 `f51ed20b`；本车道开工冻结 HEAD
  `550697b9`（开工时工作树仅有他车 la14-xiv-w17 的未提交改动，本车道
  全程只读 `git show <ref>:` 快照，不读脏工作树）。
- **变化模块全集（机械取自 git）**：
  `git diff --name-only f51ed20b..550697b9 -- lean/Kepler/Text/` =
  `LocalAuto6` / `LocalAuto18` / `LocalAuto34` / `LocalConcl`，共 4 个；
  LocalConcl 的变化是 w5 kit 本身（b3bec341），不作为出口源。
- **全量枚举**：三个出口模块公开 top-level `theorem` 共 **295** 条
  （LA6 125 + LA18 47 + LA34 123），每模块一份 `#check @` + 一份
  `#print axioms` standalone 探针（`logs/probe_{sigs,ax}_*`，并发 ≤3、
  `nice -n 19`，全部 RC=0）。
- **全局名字级 A/B**（基线侧 LocalAuto1–38 + XivphksKit 共 **5,839** 条
  theorem/lemma 声明；HEAD 侧三模块 540 条声明）：
  `(a) 新闭` = 基线声明体含 `sorry`（注释剥离后的 token 检测）、HEAD 无
  `sorry`：**5** 条（LA6 2 / LA18 1 / LA34 2）；
  `(b) 新公开` = HEAD 存在、基线完全不存在该名字的公开 theorem：**6** 条
  （全部 LA6）。候选合计 **11**。
- **清洁度**：三模块 exact-std3 分别为 LA6 112/125、LA18 25/47、
  LA34 120/123；11 条候选全部落在 exact-std3 集合内（模块内另有 2/3/1
  条宇宙多态、32 条仍 sorry，均与候选不交）；候选无 private 引用、
  kind 全为 `theorem`、非宇宙多态。
- **严格去重**：解析 HEAD LocalConcl **33** 根 capstone（含 3 个 wire 根）
  与 PackingConcl **5** 根，合计 **38 根 / 1,576 个成员名**
  （conjunct 注释 + wire 体 `*_discharged`；两文件成员集不交）。11 条
  delta 与该集合交集 = **0**（`logs/dedup_report.txt`）；三个新根名在
  基线 LocalConcl 中均不存在（首次声明）。workorder 的“约 1,600+”为
  近似簿记，实测 1,576。
- **口径说明（w5 同款 delta 定义）**：本件 delta =
  `(新闭 ∪ 新公开) ∩ clean ∩ (∉ 任何既有 capstone)`，只收 w5 基线之后的
  增量。若按“三个变化模块当前全部 clean 出口 − 38 根 capstone”读，
  实测 **15** 条 exact-std3（多出 4 条 w5 之前就存在、w5 未纳入的历史
  残留：LA6 `SET2_HAS_SIZE2` / `HAS_SIZE_2_EXISTS2`，LA34
  `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_TWO_CASES_p34` /
  `..._EQ_V1_TWO_CASES_p34`）。本车道按 w5 先例只收 11 条新出口；4 条
  历史残留留给 full-residual 车道/编排者裁决（见 §8.3）。

各模块候选/入账条数：

```text
tag    total  clean  exact_std3  sorry  universe  candidates  W6_DELTA  full_clean_not_capstone
la6    125    112    112        13     2         8           8         10
la18   47     29     25         18     3         1           1         1
la34   123    122    120        1      1         2           2         4
合计   295    263    257        32     6         11          11        15
```

## 3. 生成器、splice 与环境对齐

- **生成器**：`scripts/gen_items_w6.py`（由 w5 的
  `gen_items_w5.py` 机械改写，仅换 lane 头、基线/HEAD、ROOTS 与路径；
  probe 解析、源签名切分、variable 作用域、autoImplicit 泄漏处理、
  splice 全部复用）。输入 `logs/theorems_*`、`logs/newly_closed_*`、
  `logs/delta_*`、`logs/probe_{sigs,ax}_*` 与 `src/`（`git show
  550697b9:` 的影子源）。conjunct 文本 = 模块源声明签名逐字（在
  binder/conclusion 分隔冒号处机械切分）；body = 出口常量装配；零新
  证明义务、零新 import。
- **环境对齐 scope（纯插入）**：LA6 复刻模块本地
  `open Kepler.Geom Kepler.Text.Fan Set Classical` 中的
  `open Kepler.Text.Fan`（LocalAuto6:50）；LA18 与 LA34 只有
  `open Kepler.Geom Set Classical`（LocalConcl 已全局 open，无需 scope）。
  **零 import 变化**。
- **printer-form 3 条**：LA6 `w2_slice_hyp_simple` / `HAFL_..._FAN` /
  `HAFL_..._FAN2` 的源签名留下 autoImplicit 自由变量（`v w fv fw`），
  conjunct 用“源签名 + printer 头部隐式 binder 显式化”生成（保留
  `({v, w} : Set V3)` 等源类型标注）；逐条注释已标注 printer-form。
  语义由 `⟨…⟩` elaboration 复核。
- **LocalConcl 纯插入**：在最后一个列 0 `end Kepler.Text` 之前插入
  **258 行**（kit numstat `258 0`）：section doc + 三根
  `set_option maxHeartbeats 50000000 in` + docstring + 合取 theorem +
  每根自带 `#print axioms` 探针。全部旧行未动（前后缀逐行相同）。
- **Assembly 纯插入 5 行**（`have hla34e := la34_capstone_w5` 之后；
  kit numstat `5 0`；2 行中文注释 + 3 行 `have`）：

```lean
  have hla6f := la6_capstone_w6
  have hla18f := @la18_capstone_w6
  have hla34f := la34_capstone_w6
```

  `la6_capstone_w6` / `la34_capstone_w6` 顶层是 `And` 合取；`la18` 是
  单合取裸 forall，按 workorder 用 `@` 显式暴露隐式 binder。旧 `have`
  全部保留未动。
- **环境**：Lean 4.32.2 原生 arm64；`LEAN_PATH=/tmp/capstone-w6/out:<原
  lake env 的包路径>`；`out/` 为开工 06:07 时点主仓
  `.lake/build/lib/lean` 的 APFS COW clone。主仓 `.lake` 在开工时缺
  `LocalAuto35.olean`（仅有 10 月 29 日的 stale `shadow/` 副本），且
  他车正在并发重建 LA14/LA9；本车道在 clone 内按依赖序从 `git show
  550697b9:` 精确源**重建** LocalAuto35 → LocalAuto9 / LocalAuto14 /
  LocalAuto18 / LocalAuto34 / LocalAuto6（全部 RC=0、0 error；LA35 是
  41k 行大文件，重建约 30 min），再编 LocalConcl/Assembly。主仓 `.lake`
  零写入。

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方地图仪器）

1. **LocalConcl 副本**：`lean -R …/wk/lean -o out/Kepler/Text/LocalConcl.olean`，
   RC=0，`error` 行 0，44.12 s，+258 行纯插入。构建日志内三根探针：

```text
'Kepler.Text.la6_capstone_w6'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la18_capstone_w6' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la34_capstone_w6' depends on axioms: [propext, choice, Quot.sound]
```

   （`open Classical` 上下文把 `Classical.choice` 打印为 `choice`；同一
   常量。）独立探针模块 `logs/probe_capstones_w6.lean` 重编 RC=0，三面均为
   `[propext, Classical.choice, Quot.sound]`。
2. **Assembly 副本**（两份都对新 LocalConcl 编译）：
   - HEAD 版基线（`wk_base/`，与 `git show 550697b9:` cmp 一致）：RC=0，
     0 error，40.36 s；
   - 插入 5 行版：RC=0，0 error，31.71 s；
   - 两份独立探针 `#print axioms Kepler.Assembly.the_kepler_conjecture_from_interfaces`
     输出逐字相同：628 行 / 37,969 字节，sha256 均为
     `97fba4205fd3dd8ec095e8dde9e67c3e56e37b2606d07b7157f9662718181348`
     （与 w5 收工读数逐字节相同）；根面仍是原有的 `propext, sorryAx,
     Classical.choice, Quot.sound` + `native_decide` 公理集，11 条干净
     出口未改变它。
3. **strings 旧→新**（Assembly olean）：

```text
la6_capstone_w6    old=0 new=1
la18_capstone_w6   old=0 new=1
la34_capstone_w6   old=0 new=1
```

4. **结构自检**（`logs/verify_output.txt`）：Work LocalConcl 相对基线为
   15427 行公共前缀 + 258 行插入 + 1 行后缀（`end Kepler.Text`），纯插入；
   插入段剥离注释/文档串后 `\bsorry\b` = 0；11 个 conjunct 注释名唯一且
   恰为 delta 全集；每条名字在其所属 capstone 装配体中恰出现一次；
   三个根名在基线不存在；11/11 出口面 exact-std3。
5. **kit**：`git apply --check -p1` 两文件在收工 HEAD `7fc5add4` 上 OK
   （`logs/kit_applycheck.txt`；550697b9..7fc5add4 之间 LocalConcl /
   Assembly 均无变化）；apply 到 HEAD 副本后与 Work 文件逐字节一致。
   Kit sha256：

```text
21993c3c28d16360c2ff595891e26e3f68ce3d1b138ebd5f79a76a7efd9265b5  kit-localconcl.diff
7fdbccfc882d1f9eceef1b52a8d0febaec0454388c8e8decab1097757c4327f3  kit-assembly.diff
```

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
5	0	lean/Kepler/Assembly.lean
258	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处均纯插入）。

## 6. 预期 cone 增量

11 条新出口。按 LV 经验比 2.59 fresh 节点/exit：11 × 2.59 ≈ **28 个
nominal fresh 节点**；但 LA6 的 monotone 簇（`monoStepCore_p2` /
`monoStepOrbit_p2` / `monoWindowNowrap_p2` / `w16_noWrap_p2` /
`MONO_AZIM_AS_BTA_I_p2`）内部高度重叠，且 `w2_slice_hyp_simple` 已被
HAFL 的证明体消费，边际会低于 nominal；LA34 的 W12 两件与 LA18 的
SUM_AZIM 是 headline 闭件，边际较高。给出区间 **15–40**；精确值由编排者
e2e 闸与仪器实测。

## 7. 预算自报

工具调用约 **60** 次（上限 120），墙钟约 **40 分钟**（上限 3 h）；无
2-strike。并发 ≤3（LA9/LA18/LA34 三路并行，LA14 与其中两路并行），
全部 `nice -n 19`；未跑 `lake build`、`auto_gate.sh`、官方地图仪器。
唯一长耗时是 LA35 的 standalone 重建（主仓 `.lake` 缺 olean 且 shadow
副本过期，约 30 min CPU），属环境修复而非 delta 分析开销。

## 8. 风险

1. **HEAD 飞行漂移 / w7 挂账**：开工 HEAD `550697b9`；收工时 HEAD 已到
   `7fc5add4`。窗口内 `2f013ad7`（la14-xiv-w17）落库：LA9 新增公开
   `fw5_continuousAt_dihV_p9`，LA14 新增私有
   `w17_xiv_deformation_strict`（`XIV_DEFORMATION_p14` 公共件仍 sorry）。
   按 workorder“开工未落库则跳过”处理，**未纳入**本 kit；这是 w7 top-up
   的首选。LocalConcl / Assembly 在窗口内未变，故 kit 在 `7fc5add4` 上
   apply-check 通过。主仓收工时工作树仅有他车 la31-tower-w1 的
   `M lean/Kepler/Text/LocalAuto31.lean`（本车道未读未写）；本车道全程
   零写入。
2. **主仓 `.lake` 不完整且飞行重建**：开工时 `LocalAuto35.olean` 缺失
   （只剩 10 月 29 日 stale `shadow/` 副本），他车并发重建 LA14/LA9 使
   `.lake` 处于变动状态。本车道用 06:07 COW clone + 从 `git show
   550697b9:` 重建 6 个模块，读数对应开工 HEAD 源码，而非主仓 `.lake`
   的当前状态；并发车道后续重建不影响本快照。
3. **4 条 w5 前历史残留未纳入**：`SET2_HAS_SIZE2` /
   `HAS_SIZE_2_EXISTS2`（LA6）与
   `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_TWO_CASES_p34` /
   `..._EQ_V1_TWO_CASES_p34`（LA34）也 measured exact-std3 且不在任何
   capstone 内，但它们早于 w5 基线、不属于“w5 之后新闭”。若编排者要
   三个变化模块的 full-residual，总数 15；生成器机械重跑即可扩到 15。
4. **printer-form 3 条**：LA6 三条 conjunct 带重复隐式 binder 组
   （继承 w5 生成器的 variable 预置 quirk；Lean 允许 shadowing），
   `⟨…⟩` elaboration 已复核语义；capstone 本身参数自由。若审阅要求
   零重复 binder，可在未来波次修 generator 的 `binder_declared_names`
   （含嵌套括号的变量组识别）。
5. **根公理面仍含 sorryAx / native_decide**：这是既有 e2e 锥的信任面，
   11 条干净出口不改变它；本车道只保证新 capstone 自身面恰标准三。
6. **LA18 单合取裸 forall**：Assembly 用 `@la18_capstone_w6` 消费；
   编译与根面探针均已验证。若后续把该根扩成多合取，可改回普通 `have`。
7. **LA35 重建警告**：重建日志有未使用变量 linter warning（非 error），
   RC=0、0 error；不影响 olean 或探针读数。
