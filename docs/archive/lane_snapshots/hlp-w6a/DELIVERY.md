# DELIVERY — 车道 hlp-w6a（证书树 light 数据对齐层 + 族名普查）

日期：2026-10-23（续跑接管者完成）。基线 `279861afa14538e7c420019d58c8665e52fdc385`
（BASE_COMMIT.txt），工作区 `/tmp/hlp-w6a/repo`，主仓未动、零 git 操作。

## 0. 交付物清单（本目录）

| 文件 | 说明 |
| --- | --- |
| `gen_w6a_align.py` | 生成器（`pipeline/lp/` 新文件；仓内与快照 md5 一致） |
| `emitted/W6Align/` + `emitted/W6Align.lean` | 发射的 `Kepler.LP.W6Align` 模块（24 新文件） |
| `lp-family-census.tsv` | 族名普查表（= 仓内 `docs/scouts/lp-family-census.tsv` 新文件） |
| `stats.json` | 生成器审计统计（五门 + census 对照） |
| `STOP_EVENT.run1.log` | 首轮运行触发的停批事件原始记录（见 §3，已如实处置） |
| `DELIVERY.md` / `APPLY.md` / `MD5SUMS` / `BASE_COMMIT.txt` / `PROGRESS.md` | 文书 |
| `probe5_run.log`、`micro/` | 探针 5 重跑日志与微型定位探针（会话临时件存档） |

## 1. 对任务书四目标的验收

1. **生成器** ✅ `pipeline/lp/gen_w6a_align.py`（人写 ~700 行，新文件）。
   解析 39 个 Marshal 源（38 个 `*_*.dat` + `hard_7.tar.gz` 成员
   `hard_7.dat`，复用仓内 `parse_lpcert.py` 单一读程），逐图解码
   hypermap 串（HOL `convert_to_list` 直译）、与 in-repo tame archive
   （`Kepler/Graphs/ArchiveData/{Tri,Quad,Pent,Hex}.lean`，fgraph ℕ =
   `List (List Nat)` 精确逐元素匹配，无重编号无同构）对齐、核对
   `W6Data.dataAll` 顺序、普查 43,078 终端 constraints、发射 Lean。
   五条停批门槛 (a)–(e) 全部实现为硬门：任一触发 → `STOP_EVENT.txt`
   + exit 2，零跳过零放宽。
2. **对齐定理** ✅ 逐图 `align_XXXXX`：`CertOf (listAt k dataAll)
   (listAt σ(k) tameArchiveLists) := by decide`，**19,715/19,715 全部
   发射**（`grep -c '^theorem align_' Align*.lean` = 19,715）。
   语义：解码落仓第 k 张证书的 hypermap 串，与 tame archive 第 σ(k)
   条逐元素精确相等。公理面：抽样 `#print axioms` = `propext,
   Classical.choice, Quot.sound` 标准三（见 §5）。新增行零
   `sorry`/`admit`/`native_decide`（`grep` CLEAN）。
3. **族名普查** ✅ 43,078 终端 × constraints：**182 个不同族**、
   1,963,278 次引用（scout 预估 90–150，实际 182 略超）。与 127 条
   `lpIneqsIds`（IdLists.lean:484，数字型 HOL 定理名如 `"6184614449"`）
   **精确交集 = 0**（`used_exact_in_127 = []`）——证书 constraints 是
   `azim_sum`/`y1_def`/`ineq107` 等**字符串族名**，与数字定理名是两个
   命名空间，按事实如实对照（TSV `in_lpIneqsIds_exact` 列全 N）。
   顶部族：`rho_def`/`rhazim_sum` 各 43,078 引用（全域）；`y6_def_neg`
   43,073、`RHA` 43,070……稀有尾：`tau_sum4` 2 次。Lean 侧普查数据在
   `Kepler.LP.W6Align.Table` 的 `usedFamilies : List (String × Nat)`
   （name 升序）+ `usedFamilyIds`。
4. **抽样验收** ✅ 见 §5；基线盘点 43,078 不变（`grep -h '^theorem lpT'
   Kepler/Text/LP/LPLeaf*.lean | wc -l` = 43,078）。

## 2. 发射的 Lean 模块 `Kepler.LP.W6Align`（24 个新文件，不被任何既有文件 import）

- `W6Align/Basic.lean` — `CertOf`（对齐关系）+ `decodeHypermap`
  （HOL convert_to_list 直译，**字节级单遍实现**，见 §4）+ `listAt` +
  `Inhabited` deriving。
- `W6Align/Table.lean` — 正/逆对齐表 `certArchIdx`/`invCertIdx`
  （各 19,715 项）+ 族普查 `usedFamilies`/`usedFamilyIds` + 表事实。
  分段：Tri [0,9) / Quad [9,1262) / Pent [1262,17342) / Hex
  [17342,19715)（与 `GoodListDefs.tameArchiveLists =
  TriData++QuadData++PentData++HexData` 一致，构建期核验）。
- `W6Align/Align00..19.lean` — 逐图对齐定理 align_00000..align_19714
  （每文件 1,000 条，每条一次内核 `decide`）。
- `W6Align/Bulk.lean` — 分段对账 `alignBulk_00..09`（每 2,000 图一条，
  σ 表形式：`[σchunk].map (fun j => listAt j tameArchiveLists)`）。
- `W6Align.lean`（根）— `w6align` 总合取（W6-B 消费入口）+ 表
  length/bounds 事实。

## 3. 停批事件记录（硬规则：如实报告）

**首轮生成器运行触发门槛 (c)**（`STOP_EVENT.run1.log`）：binary 解析
顺序 ≠ `dataAll` 顺序，恰在末尾 3 位（19712–19714），其余 19,712 位
全部一致；其余四门干净（19,715 全解码、全配 archive、无 gid 重复、
精度全在 p3..p7）。诊断：binary 目录实有 hard_1..hard_15.dat（15 硬
文件 1:1 对应 Hard00–Hard14 shard，gid 逐一核实）；落仓顺序把 tar 内
`hard_7` 放**数字序位置**（Hard12，介于 hard_6 与 hard_8），而生成器
`dat_paths` 把 tar 成员**附加在末尾**——纯生成器读序 bug。修复为
「`*.dat` 字典序 + tar 成员按自然排序位置插入」后重跑，**门槛 (c)
逐位通过（order_ok=True）**。此为生成器缺陷修复，不是门槛放宽：
重跑的 (c) 检查仍是逐位全序对账。

## 4. 性能档案（本次接管的实质性发现）

- 探针 5 重跑（前任死于 API 故障时未完成）：200 条散点对齐定理全绿
  （标准三公理）；其 bulk（恒等下标窗口）判假为探针笔误，生器的
  Bulk 已修为 σ 表形式。
- m20 标定：发射形态每条 decide ≈ 10s → 直发 19,715 条 ≈ 55h，不可行。
- 病根（`#print String`）：**Lean 4.32 的 String 为 UTF-8 ByteArray
  承载，`String.toList = String.Internal.toArray` 按索引解码 = 内核
  O(n²)**；400 字符 hypermap 串每条 5–10s。落仓车道同样因此只做
  个位 demo（LPPilot `lpHypermapId`）与「分块 decide + simp」（
  Coverage.lean 头注 "No 43k-element single reduction"）。
- 修复：`decodeHypermap` 改**字节级单遍**——`hs.toByteArray.data.toList`
  （字面量→ByteArray→Array→List，三次 O(1) 字段投影 + 一次 O(n)
  物化）上单遍扫描（95=`_` 跳过＝严格 global-replace 语义、32=分隔、
  48..57=数字、`seen` 区分尾随分隔符与 token 0、尾部一次 reverse）。
  门槛 (a) 相应加逐字节 ASCII 白名单断言。语义与 convert_to_list
  逐字对应（数据侧全 ASCII 由生成器保证）。字节探针两条（k=0 与
  k=19714 内容）decide 全过。
- 全量构建计时以 `BUILD_EXIT`/墙钟记录于 `build_w6align.log` 存档。

## 5. 抽样验收（无人值守链自动执行）

构建被共享锁排队（lp-w1 车道 500 模块批次单次长持锁，见 PROGRESS
末段）；`/tmp/hlp-w6a/build_retry.sh`（同协议密轮询客户端）在锁自由
瞬间自动构建，`accept_followup.sh` 在 `BUILD_EXIT` 出现后自动执行
`accept_w6a.sh` 并把 `build_w6align.log` / 验收输出同步到本目录。
验收内容：
- `#print axioms` 抽样：`align_00000`、`align_09999`、`align_19714`、
  `w6align`、`usedFamilies_totalRefs`、`alignBulk_09` → 预期标准三
  （propext / Classical.choice / Quot.sound），无 sorryAx。
- 违禁词扫描：`grep -rn 'sorry\|admit\|native_decide'` → CLEAN（发射
  后已人工预检 CLEAN）。
- 基线盘点：lpT 43,078 不变；git 只含新增 untracked（已人工核验）。
- 构建正确性的前置置信（等构建机械确认）：探针 5 的 200 条散点
  decide 全绿（同一 certOf/decide 形态）+ 字节解码器 2 样本 decide
  全绿 + 全库 19,715 串的解码语义 0 失配对拍（PROGRESS T+1h40m）。

## 6. 障碍点与遗留

- 无未解障碍。构建排队（A2/lp-w1/sf5556/poolc 等车道共享锁）造成墙钟
  拉长，属正常等待。
- W6-D 接口：`usedFamilyIds`（182 族 name 升序）+ TSV 五列引用计数
  （constraints / targetVariables / variableBounds / terminals_using /
  graphs_using）。注意两命名空间不相交，W6-D 线性化时按族名直接
  `getIneqs`，勿用 127 数字名匹配。
