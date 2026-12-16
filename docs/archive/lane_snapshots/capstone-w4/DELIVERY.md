# capstone-w4 交付（M0b 第四件：w3 后新闭 52 条干净出口，四根 delta capstone + Assembly 接线）

## 一句话结论

w3 基线 `da9b5fd4` 之后新闭、实测 `#print axioms` 恰为标准三
（`[propext, Classical.choice, Quot.sound]`）、且从未被任何既有 capstone
收录的 **52 条**公开出口（15 个模块），已收束为四根 delta capstone
（`la6_capstone_w3` 10 / `la34_capstone_w4` 21 / `la14_capstone_w3` 2 /
`misc_capstone_w1` 19），四根独立探针均恰为标准三；LocalConcl 副本
standalone 编译 RC=0 / 0 error（+807 行纯插入），Assembly 副本在 `hla6b`
之后纯插入 6 行（2 行注释 + 4 行 `have`）后 RC=0 / 0 error，根定理公理面
与 HEAD 基线逐字相同（628 行 / 37,969 字节，sha256 `97fba420…`），新
Assembly olean 的 strings 中四个新名 0→1；两个 kit 在当前 HEAD
`8e0b4597` 上 `git apply -p1` 通过、删除面为 0。

## 1. 四根 delta capstone 与出口表

| capstone | 模块 | 出口数 | `#print axioms`（独立探针） |
|---|---|---|---|
| `la6_capstone_w3` | LocalAuto6 | 10 | propext, Classical.choice, Quot.sound |
| `la34_capstone_w4` | LocalAuto34 | 21 | propext, Classical.choice, Quot.sound |
| `la14_capstone_w3` | LocalAuto14 | 2 | propext, Classical.choice, Quot.sound |
| `misc_capstone_w1` | 12 个模块（见下） | 19 | propext, Classical.choice, Quot.sound |
| **合计** | | **52** | |

出口清单（源声明顺序；括号内为测量 HEAD `64959a80` 源文件行号）：

```text
la6_capstone_w3 10
PROVE_SLICING_FAN (LA6:1924), LOFA_HYP_UNION_CARD_GT2 (LA6:2078),
FACE_MAP_AT_TURNING_DART (LA6:2258), FACE_MAP_SLICING_HYP_TRANS_POINT (LA6:2427),
FACE_MAP_AT_TURNING_DART1 (LA6:2581), DETERMINE_FV (LA6:2613),
POINTS_IN_HAFL_CIRCLE (LA6:2904), CONDS_IN_V_PRIME_NUM (LA6:3039),
DETERMINE_FV2 (LA6:3107), AZIM_COND_FOR_COPLANAR (LA6:3418)

la34_capstone_w4 21
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_p34 (LA34:3847),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_p34 (LA34:3936),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_p34 (LA34:4175),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_p34 (LA34:4295),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_p34 (LA34:4548),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_p34 (LA34:4595),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34 (LA34:4642),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_p34 (LA34:4748),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_p34 (LA34:4853),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_p34 (LA34:4878),
CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34 (LA34:5066), DSV_V3_DEFOR_EQ_p34 (LA34:5123),
DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34 (LA34:5179),
DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34 (LA34:5905),
DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34 (LA34:6063),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34 (LA34:6319),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34 (LA34:6514),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34 (LA34:6710),
DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34 (LA34:6756),
DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34 (LA34:6905),
DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34 (LA34:6974)

la14_capstone_w3 2
KCZXLLE_p14 (LA14:2424), KCZXLLE_SYM_p14 (LA14:2435)

misc_capstone_w1 19
FSQKWKK_p16 (LA16:829), FEKTYIY_p27 (LA27:935), PQCSXWG1_p11 (LA11:1432),
ASSWPOW_p25 (LA25:2050), PQCSXWG1_SYM_p21 (LA21:146), XWITCCN (LA36:2645),
POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15 (LA15:420), ear_acute_p33 (LA33:2002),
sgtrnaf_p12 (LA12:282), LDURDPN (LA2:1922), AXJRPNC_p26 (LA26:1307),
MXQTIED_PRIME_p26 (LA26:1531), MXQTIED_PRIME2_p26 (LA26:1550),
MXQTIED_p26 (LA26:1608), PPBTYDQ_p26 (LA26:1631),
AQICLXA_SLICE (LA20:1347), AQICLXA (LA20:1398),
FUNOUYH_SLICE (LA20:1405), FZIOTEF (LA20:1437)
```

每条出口单独实测的 `#print axioms` 面都**恰为标准三**（不是子集）：
52/52 条均为 `[propext, Classical.choice, Quot.sound]`（`logs/delta_faces.txt`），
因此四根合取的公理面也恰为标准三。

## 2. 差集方法与去重

- w3 生成基线：`da9b5fd4`；本车道测量 HEAD：开工 `64959a80`（开工工作树
  仅他车 `M docs/priority-queue.md`，与本车道无关）。
- **变化模块全集（机械取自 git）**：`git diff --name-only da9b5fd4..HEAD --
  'lean/Kepler/Text/*.lean'` 给出的 LocalAuto 模块 = LA2 / 6 / 11 / 12 / 14 /
  15 / 16 / 20 / 21 / 25 / 26 / 27 / 33 / 34 / 36，共 **15** 个；另有
  `Fan.lean`（新增 public 支持引理 `UNIQUE_SIGMA_FAN`，从未 sorry）与三个
  kernel 模块（支持件，不作为塔出口）。15 个塔模块全部纳入扫描。
- **新闭集合（A/B 源体 sorry 差异）**：对每个模块取
  `git show da9b5fd4:…` 与 `git show 64959a80:…`（**只读提交快照，不读被
  并发车道弄脏的工作树**），按顶层声明切块、去注释后比较 `\bsorry\b`：
  基线有、HEAD 无者 = `newly_closed`。注意 w2 式 `^\s*sorry\s*$` 会漏掉
  行内 `:= sorry`（`ear_acute_p33` 即是），本车道用去注释后的 token 检测。
- **全量枚举 + 清洁度实测**：15 个模块公开顶层 theorem 共 **1,295** 条
  （118+123+54+47+43+64+72+62+163+28+250+51+46+131+43），每模块一份
  `#check @` + 一份 `#print axioms` standalone 探针（并发 ≤3，`nice -n 19`）。
  清洁判据：axiom 面恰为标准三、无 sorryAx/其它公理；语句无 `✝` 私有
  常量；声明 kind = `theorem`；非宇宙多态。测量结果（`logs/classify_report.txt`）：
  clean = LA6 101 / LA34 113 / LA14 48 / LA16 31 / LA27 39 / LA11 39 /
  LA25 61 / LA21 26 / LA36 152 / LA15 16 / LA33 236 / LA2 20 / LA26 41 /
  LA20 126 / LA12 43。
- **delta 定义（口径）**：`newly_closed ∩ clean ∩ (∉ 任何既有 capstone)`
  —— 与 workorder "w3 之后新闭的干净出口"一致。**不是**"当前全部 clean
  公开出口 − capstone"（后者会额外纳入 687 条 w3 之前就已 clean、但从未
  物化的旧出口，例如 LA33 的 235 条、LA20 的 122 条；那属于另一条
  full-residual 车道的范围，本车道按 workorder 的增量语义不收）。
- **严格去重**：解析基线 LocalConcl 中全部 24 根名字含 `capstone` 的根
  （w1/w2/w3 + 旧根 + 两个 wire 根），成员名集合 = 逐条 conjunct 注释
  1,166 个（wire 根的 `*_discharged` 体也纳入）。52 条 delta 与该集合
  交集 = **0**（`logs/dedup_report.txt`）。四个新根名在基线 LocalConcl
  中均不存在（首次声明）。

各模块 delta 条数：

```text
la6 10 | la34 21 | la14 2 | la16 1 | la27 1 | la11 1 | la25 1 | la21 1
la36 1 | la15 1 | la33 1 | la2 1 | la26 5 | la20 4 | la12 1   （合计 52）
```

**与 workorder 预期清单的对齐**：workorder 列举 40 条（LA6 注记"约 9-10"）
+ 本车道实测多出 12 条：`AZIM_COND_FOR_COPLANAR`（LA6，commit 122c1b2d）、
LA2 `LDURDPN`（同 commit；workorder 的模块清单漏了 LocalAuto2，但
`git diff --name-only` 显示该文件在窗口内被改，A/B 实测其 sorry 消失）、
LA26 5 条与 LA20 4 条、LA12 `sgtrnaf_p12`（commits `95947cad` m1a-root-w2
+ `f4e7991d` m1a-root-w3）。LA28 W8 的 11 件经核 `34275b97` 是 `da9b5fd4`
的祖先，已含在 w3，故不在 w4。

## 3. 生成器、splice 与环境对齐

- 生成器：`scripts/gen_items.py`（由 capstone-w3 同款机械管线改写，零手抄）。
  输入 `logs/theorems_*`、`logs/newly_closed_*`、`logs/delta_*`、
  `logs/probe_sigs_*`、`logs/probe_ax_*` 与 `src/`（`git show 64959a80:`
  的 15 个模块影子源，避免并发脏工作树）；conjunct 文本 = 模块源声明签名
  逐字（在 binder/conclusion 分隔冒号处机械切分）；body = 出口常量装配；
  零新证明义务、零新 import。
- **LocalConcl 纯插入**：在最后一个列 0 `end Kepler.Text` 之前插入
  **807 行**（kit numstat `807 0`）：section doc + 四根
  `set_option maxHeartbeats 50000000 in` + docstring + 合取 theorem +
  每根自带 `#print axioms` 探针。
- **环境对齐 scope（纯插入）**：LA6 复刻模块本地 `open Kepler.Text.Fan`
  （LocalAuto6:49）；LA14 复刻 `open Kepler.Text.V3Coe`
  （LocalAuto14:74）；其余模块只有 `open Kepler.Geom Set Classical`
  （LocalConcl 已全局 open），无需 scope。15 个模块的常量在 LocalConcl
  环境中均可用：13 个直接 import（:481–:507 段）；LA6 经 `LocalAuto14`
  （LA14:60）传递、LA2 经 `LocalAuto11`（LA11:117，及 LA5/6/9）传递；
  零 import 变化。
- **printer-form 9 条（全部 LA6）**：源签名把 `v w` / `FF fv` / `n` 等留成
  autoImplicit 自由变量。conjunct 生成方式 = **源签名逐字 + 把 printer
  dump 的头部隐式 binder 串（模块变量 + 泄漏的 autoImplicit，printer 顺序）
  显式写出**，而不是 w3 的 "printer dump 逐字"。原因：printer dump 会丢掉
  源码里的 set-literal 类型标注（如 `z ∈ ({v, w} : Set V3)` 打印成
  `z ∈ {v, w}`），直接复用会让 `Insert V3` 的实例卡住（首轮编译即此
  错误）；改用源签名后强制转换 `({v, w} : Set V3)` 保留，且 binder 顺序
  与出口常量类型一致，`⟨…⟩` 装配的定义等价由 elaboration 复核。逐条注释
  已标注 printer-form 及泄漏名。
- **Assembly 纯插入 6 行**（`hla6b` 之后；kit numstat `6 0`；2 行中文注释 +
  4 行 `have`）：

```lean
  have hla6c := la6_capstone_w3
  have hla34d := la34_capstone_w4
  have hla14c := la14_capstone_w3
  have hmisc := misc_capstone_w1
```

  四根 capstone 的类型都是 `And` 合取（无单合取裸 forall），顶层不是隐式
  binder 开头的 Pi，故**不需要** w2 的 `@` 前缀。旧 `have` 全部保留未动。

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方仪器）

环境：Lean 4.32.2 原生 arm64；`LEAN_PATH=/tmp/capstone-w4/out:<lake env
LEAN_PATH>`；`out/` 为自主仓 `.lake/build/lib/lean/Kepler` 的 APFS COW
clone（6,094 个 olean，开工时点 `64959a80`），本车道自编译 LocalConcl /
Assembly；主仓 `.lake` 零写入。

1. **LocalConcl 副本**：`lean -R …/wk/lean -o out/Kepler/Text/LocalConcl.olean`，
   RC=0，`error` 行 0，41.4 s，+807 行纯插入。构建日志内四根探针：

```text
'Kepler.Text.la6_capstone_w3'   depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la34_capstone_w4'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la14_capstone_w3'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.misc_capstone_w1'  depends on axioms: [propext, choice, Quot.sound]
```

   （`open Classical` 上下文把 `Classical.choice` 打印为 `choice`；同一常量。）
   独立探针模块 `logs/probe_capstones_w4.lean` 重编 RC=0，四面均为
   `[propext, Classical.choice, Quot.sound]`，输出 sha256
   `9ebb70c28d5dafe3ef288ea955d04dbe3da047cbc6774a55f1086bcad0094a30`。
2. **Assembly 副本**（两份都对新 LocalConcl 编译）：
   - HEAD 版基线（`wk_base/`，与 `git show HEAD:` cmp 一致）：RC=0，
     0 error，33.8 s；
   - 插入 6 行版：RC=0，0 error，42.3 s；
   - 两份 `#print axioms Kepler.Assembly.the_kepler_conjecture_from_interfaces`
     输出逐字相同：628 行 / 37,969 字节，sha256 均为
     `97fba4205fd3dd8ec095e8dde9e67c3e56e37b2606d07b7157f9662718181348`
     （与 w2/w3 收工读数逐字相同）；根面仍是原有的 `propext, sorryAx,
     Classical.choice, Quot.sound` + `native_decide` 公理集，52 条干净
     出口未改变它。
3. **strings 旧→新**（Assembly olean）：

```text
la6_capstone_w3   old=0 new=1
la34_capstone_w4  old=0 new=1
la14_capstone_w3  old=0 new=1
misc_capstone_w1  old=0 new=1
```

4. **kit**：`git apply --check -p1` 两文件在收工 HEAD `8e0b4597` 上 OK；
   apply 到 HEAD 副本后与 `Work_LocalConcl.lean` / `Work_Assembly.lean`
   `cmp` 一致。Kit sha256：

```text
7be2523fe06f05b981bd3119024f3a73e5f55ac106f580273657629faf709786  kit-localconcl.diff
cecb08128607820ff79031207e5c956307061de4808a45965f1321d0d27c4163  kit-assembly.diff
```

5. **其它**：插入段去注释后 `\bsorry\b` 计数 = 0（无新 sorry）；52 条
   delta 在生成段中逐名出现恰一次（52 个 conjunct 注释，无缺/重）；主仓
   `git status` 全程无本车道写入（仅有他车改动，见 §8）。

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
6	0	lean/Kepler/Assembly.lean
807	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处均纯插入）。

## 6. 预期 cone 增量

52 条新出口。按 LV 经验比 2.59 fresh 节点/exit：52 × 2.59 ≈ **135 个
fresh 节点**；考虑与既有锥的重叠（其中约 11 条新件的 `*_discharged`
消费体已在 S1 wire capstone 锥内，边际可能偏低），给出区间
**80–180**。精确值由编排者 e2e 闸与仪器实测。

## 7. 预算自报

工具调用约 60 次（上限 120），墙钟约 85 分钟（上限 3 h）；无 2-strike
（一次真正的修正：printer dump 丢 set-literal 标注导致 `Insert` 卡住，
改为 "源签名 + printer 头部 binder 显式化" 后一次通过；一次数据源修正：
发现 LocalAuto2 的 `LDURDPN` 后把 A/B 与枚举改为只读 `git show` 快照，
避免并发脏工作树）。未跑 `lake build`、`auto_gate.sh`、官方地图仪器；
编译并发 ≤3，全部 `nice -n 19`。

## 8. 风险

1. **HEAD 飞行漂移（收工已发生）**：开工/测量 HEAD `64959a80`，收工
   committed HEAD `8e0b4597`。窗口内新落库、且**晚于本车道基线**的闭件：
   `92cfd2ae` LA16 `XIVPHKS_p16` + `XIVPHKS_SHIFT_p16`（双闭，并抽出
   `XivphksKit`）、`8e0b4597` LA34 `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` +
   `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34`（W9 双闭）。这 4 条
   **未纳入**本 kit（与 w3 对漂移件同款处理）；若需全覆盖，可发 w5 top-up。
   收工时工作树还有他车未提交 `M lean/Kepler/Text/LocalAuto6.lean` 与
   `M docs/priority-queue.md`（la6-conds2 在飞），本车道未读其内容、零写入。
2. **workorder 清单外的 12 条**：LA6 `AZIM_COND_FOR_COPLANAR`、LA2
   `LDURDPN`、LA26 5、LA20 4、LA12 1 按"全量实测 − 全部 capstone"规则纳入。
   若审阅只接受 workorder 字面清单，可删这 12 条（misc 根 19→7、LA6 根
   10→9，delta 52→40）。
3. **LA2 的发现**：workorder 的模块清单未列 LocalAuto2，但
   `git diff --name-only da9b5fd4..HEAD` 显示它被 122c1b2d 修改；A/B 实测
   `LDURDPN` 的 sorry 在基线存在、`64959a80` 已消失，且其 axiom 面恰标准三、
   不在任何 capstone 中，故纳入。这也说明 workorder 的手列清单不是穷尽的，
   本车道的机械变化面扫描更可靠。
4. **LA16 重构后的锚点漂移**：`FSQKWKK_p16` 在 HEAD `8e0b4597` 已从
   LocalAuto16:829 移到 `XivphksKit.lean:346`（`dcb7f63d` la14-shared-w16
   重构），签名经逐字比较**完全相同**（`theorem FSQKWKK_p16 (v0 v1 v2 v3 :
   V3) (h : azim v0 v1 v2 v3 ≤ Real.pi) : azim v0 v2 v3 v1 ≤ Real.pi`），
   常量名仍为 `Kepler.Text.FSQKWKK_p16`，capstone 在 HEAD 上仍可陈述；
   conjunct 注释里的 `LA16:829` 是基线锚点（w3 同款保留惯例）。
5. **printer-form 9 条（LA6）**：见 §3，conjunct 用"源签名 + printer 头部
   binder 显式化"，不是 printer dump 逐字；语义由 `⟨…⟩` elaboration
   复核。若审阅要求 conjunct 完全等于 printer dump，需要给 dump 里的
   set-literal 补类型标注（机械后处理），否则无法编译（`Insert` 实例卡住）。
6. **口径余量**：本车道只收"w3 基线之后新闭"。当前仍有 **687** 条 w3
   之前就已 clean、但从未进任何 capstone 的旧出口（LA33 235、LA20 122、
   LA25 60 等，见 `logs/classify_report.txt` 的 `old_uncap` 列）；它们不在
   本 workorder 的增量语义内。
7. **边际锥增量可能偏低**：`FEKTYIY_p27` / `PQCSXWG1_p11` / `ASSWPOW_p25`
   / `XWITCCN` / `AQICLXA` / `FZIOTEF` / `MXQTIED_p26` / `PPBTYDQ_p26` /
   `AXJRPNC_p26` / `sgtrnaf_p12` 的 `*_discharged` 消费体已在 S1 wire
   capstone 内（对应出口原本就经 discharged 链入锥）；把它们本身再接入
   capstone 的边际节点可能显著低于 2.59/exit。
8. **验证环境是 olean 快照**：`out/` COW clone 自主仓 `.lake`（开工
   `64959a80` 时点）；并发车道会继续重建主仓 `.lake`，本次读数只对应
   该快照。由于工作树/HEAD 在施工期间被并发改动，本车道的枚举、A/B、
   conjunct 生成全部改为读 `git show 64959a80:`（`src/` 影子源），不再
   依赖工作树。
9. **根公理面仍含 sorryAx / native_decide**：这是既有 e2e 锥的信任面，
   52 条干净出口不改变它；本车道只保证新 capstone 自身面恰标准三。
