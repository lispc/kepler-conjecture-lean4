# DELIVERY — 车道 hlp-w6b（W6-B 词表 + GoodListNodes 真化勘案）

日期：2026-10-27。基线 `6793ce36f3e251ef320d0b2f40f93b5df777d6b8`
（BASE_COMMIT.txt），工作区 `/tmp/hlp-w6b/repo`（git clone），主仓零写入、
零 git 操作（clone 除外）、零 tracked 文件改动（唯一新文件
`lean/Kepler/LP/LpVocabW6B.lean`，untracked）。

## 0. 交付物清单（本目录）

| 文件 | 说明 |
| --- | --- |
| `LpVocabW6B.lean` | W6-B 词表模块源码（仓内 `lean/Kepler/LP/LpVocabW6B.lean` 同一份，md5 见 APPLY.md） |
| `SF-57-goodlistnodes.md` | 第 0 步 SF 提案草案（六段显式标题 `### (a)`–`### (f)`） |
| `DELIVERY.md` / `APPLY.md` / `BASE_COMMIT.txt` / `PROGRESS.md` | 文书 |
| `w6b_build.log` | 构建排队与验收日志（锁轮询 + lake build + axiom 探针） |

## 1. 对任务书两步的验收

### 第 0 步：GoodListNodes 真化勘案 ✅（SF-57 草案交付）

- **真化内容源已定位（HOL 行锚）**：`good_list_nodes` =
  `node_set (hypermap_of_list L) = set_of_list (nodes_of_list L)`
  （`text_formalization/tame/tame_defs2.hl:33-36`）；组件链
  `hypermap_of_list`（`formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl:60-62`，
  `res` 限制延拓的全函数——非 good 表上 junk 语义）、`nodes_of_list`
  （list_hypermap-compiled.hl:32）、`list_of_nodes`（:30-31）。
- **flip 源无需新造**：仓内已备两件——`TameSpine.GoodListNodesSpine`
  （GoodGraph.lean:105-106，`∀ hL : GoodList L` 内量化 arity 保持形）与
  `TameLp.GoodListNodesTl`（TameLp.lean:5190-5194，实例形；桥
  `goodListNodesSpine_iff_tameLp` GoodGraph.lean:135-138）。import 方向
  阻塞已消失（Assembly.lean:34 已 import TameLp，:1760-1764 三项审计在案）。
- **SF-57**：六段格式（`### (a)` HOL 裁决 / `### (b)` 诊断 / `### (c)` 补丁
  草案 / `### (d)` 消费面影响清单 12 项逐件行锚 / `### (e)` 风险 /
  `### (f)` 状态）。影响面结论：**全树唯一硬破点** =
  `goodGraphV4Spine_implies`（GoodGraph.lean:128-130，证明体第二槽
  `trivial` 需随 flip 一行改 `h.2`）；`jcajydu`/`tameCorrespondenceIso`
  均 sorry 占位（不破，清偿义务升级）；`textCapstone` 位置模式消费
  （`hgg4.2` 未消费，:6297-6303 实测）不破。**proposals 正本未动**。

### 第 1 步：W6-B 词表 ✅（构建状态见 §4）

`lean/Kepler/LP/LpVocabW6B.lean`（唯一新文件，untracked，不被任何既有
文件 import；import 面 = `Kepler.Text.TameLp` + `Kepler.Text.ContraFan`）：

| 件 | 数量 | 内容 |
| --- | --- | --- |
| def | 3 | `LpFan`（定义性别名正本 TameLp.LpFan，零漂移）/ `LpCond`（真新增，七合取直译）/ `LpTau`（真新增，逐面非负直译） |
| 私件 | 1 | `fullySurrounded_of_surroundedNode'`（真证 2 行；LpSemantics:61-64 同型的独立副本，为免 import LpSemantics） |
| theorem | 1 | `contraveningHasLpFan` 真证（无具名假设、零未证原子） |

## 2. HOL 行锚对照表（对照基准 flyspeck @ 1ce0353）

| HOL 件 | 行锚（compiled.hl 同名 .vhl 行号在括号） | Lean 件（LpVocabW6B.lean 内） | 偏差 |
| --- | --- | --- | --- |
| `lp_fan` def | lp_ineqs_proofs-compiled.hl:9-12（vhl:10-14） | `LpFan` = 定义性别名，正本 TameLp.LpFan（TameLp.lean:344-347） | 零漂移（五合取逐字段同构，对照表见 def docstring） |
| `lp_cond` def | :14-21（vhl:16-24） | `LpCond` | 【推断】×2：多 `hL : GoodList L`、`hfan : FAN 0 V E` 两个 proof 参数（`hypermapOfList`/`hypermapOfFanTl` 依赖式构造 vs HOL 全函数）；`good_list_nodes` 槽取 `GoodListNodesTl L hL` 实例形（SF-57 (d)-10 互通） |
| `lp_tau` def | :22-23（vhl:25-26） | `LpTau` | 【推断】×2：`hfan` proof 参数同上；`tauVEF` ↦ `Kepler.Text.tauVEF_p2`（LocalAuto2.lean:369，localization.hl:1559 镜像） |
| `contravening_lp_fan` | :385-392（vhl:341-347） | `contraveningHasLpFan` | 零偏差（结论逐字；证明结构对照见 §3） |
| section Contravening hyp | :371-375（vhl:334-338） | 前提参数 `hc : Contravening V` | Contravening 取 TameLp 版（Assembly:92 与 TameLp:331 逐字同义镜像；关系见模块文件头） |
| `fanV`（section lemma） | :377-381（vhl:336-337） | `have hfan := ContraFan.contraveningFanTl …` | `CONTRAVENING_FAN`（tame_general.hl:247-259）的 CKQOWSA 链折算（ContraFan.lean:1066-1068） |
| `CONTRAVENING_IMP_FULLY_SURROUNDED` | tame_general.hl:266 | 私件 `fullySurrounded_of_surroundedNode'` | 核心步折算；承重件 `dartOfFan_fst_mem`（TameLp.lean:674） |
| `IN_ESTD` | tame_general.hl:327 | `ContraFan.mem_ESTD`（ContraFan.lean:61-63）+ `two_h0`（:72，`2 * h0 = 2.52`） | Lean ESTD 陈述形 `dist ≤ 2 * h0`（h0=1.26，pack_defs.hl:147 忠实）经 two_h0 与 `#2.52` 对齐 |
| `hyp_iso` def | text_formalization/fan/hypermap_iso-compiled.hl:6-11 | `LpCond` 第 4 槽（BijOn + 三映射交换） | `Hypermap.Iso`（Hypermap.lean:8249-8252，hypermap.hl:9614）同形；保留显式 g |
| `contravening` def | tame/tame_defs.hl:248-253 | TameLp.Contravening（:331-336） | 逐字镜像 |
| `contravening_lp_cond` | :394-403（vhl:349-355） | **不在本车道**（W6-E 消费面；LpSemantics 已有装配形 `contraveningLpCond` :1342） | — |
| `good_list` / `good_list_nodes` / `good_graph_v4` | tame_defs2.hl:27-31 / 33-36 / 56-63 | SF-57 对象 | 注：TameLp.lean:5190 注记引 "tame_defs2.hl:67-68" 系陈旧行锚（实际 33-36），落库时可顺带校正 |

## 3. `contraveningHasLpFan` 证明思路（HOL :388-389 四步 ↔ Lean 逐步）

1. **FAN**：`V.ncard = 13 ∨ 14 ∨ 15`（分量 5）⇒ `V ≠ ∅`；`ContraFan.contraveningFanTl V hc.1 hc.2.1 hne`（分量 1 Packing + 分量 2 ballAnnulus + 非空）给 `FAN 0 V (ESTD V)`。
2. **FullySurrounded**：分量 6（`∀ v ∈ V, surroundedNode V (ESTD V) v`）经私件逐 dart 运输（dart 第一分量 ∈ V 由 `dartOfFan_fst_mem`）。
3. **2.52 距离**：反证 `dist v w < 2.52` + `two_h0 : 2 * h0 = 2.52` ⇒ `dist v w ≤ 2 * h0` ⇒ `{v,w} ∈ ESTD V`（`ContraFan.mem_ESTD.mpr`）与 `hnotE : {v,w} ∉ ESTD V` 矛盾（HOL `contraR`+`IN_ESTD` 归谬步的反证折算，语义同构）。
4. **ballAnnulus / Packing**：分量 2 / 分量 1 直取（`hc.2.1` / `hc.1`）。

**消费面**：Contravening 分量 1/2/5/6（任务书"分量 6/7"之 6 即承重件；
分量 7（ECTC 支）与 scriptL 支 3/4 未消费——与 HOL section 证明一致，
HOL 全程不触及 ECTC 支，逐槽对照已写入定理 docstring）。

## 4. 构建与探针结果（✅ 全部通过，2026-10-27 16:25-16:47 实测）

- 环境纪律：33G `.lake` 三件套经 APFS clonefile（`cp -Rc`）私有拷贝入
  `/tmp/hlp-w6b/repo/lean/.lake`（packages + build + config + gitignored
  lake-manifest.json，㊴/㊹ 三件套口径）；未拷主仓任何中间态进共享树。
- 构建：`lake build Kepler.LP.LpVocabW6B` 经
  `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 …`（A2 大构建
  持锁期间后台循环耐心轮询锁窗，不清锁；全程日志 `w6b_build.log`）。
  - attempt 1（13:00 锁窗）失败两处：缺 `open Kepler.Geom`（V3 解析到根
    命名空间）+ ContraFan 三件需全限定（本模块命名空间走不到
    `Kepler.Text`）；修复后 attempt 2 过。
  - **终验通过**（16:25）：`Build completed successfully (8763 jobs)`，
    rc=0 自然退出；日志 :7642 `⚠ [8763/8763] Built Kepler.LP.LpVocabW6B
    (25s)` ——本模块**真实编译**（新文件无拷贝 trace 可依，olean/ilean
    16:25 新鲜产出）；唯一警告 = `push_neg` deprecation（与兄弟文件
    LpSemantics 同款惯用法，非 error，零 sorry 类警告）。
- **axiom 探针**（16:47，`w6b_probe.log`，`#print axioms
  Kepler.LP.LpVocabW6B.contraveningHasLpFan`）：

  ```
  'Kepler.LP.LpVocabW6B.contraveningHasLpFan' depends on axioms:
    [propext, Classical.choice, Quot.sound]
  ```

  **纯标准三**——优于文件头的保守预期（"标准三 + ContraFan 在案骨架"）：
  当前 HEAD 的 `ContraFan.contraveningFanTl`（CKQOWSA → ESTD_fan7 →
  LEMMA_4_POINTS_FINAL 链）已全部真证（ContraFanDeep 车道后续已收口），
  本模块零新增未证原子、零 sorryAx 依赖。模块头注释的"预期"句系探针前
  所写，以本节实测为准（构建产物完整性优先，不因注释回改触发重验）。

## 5. LpTau × TameLp tau 群重复度核查（W6-F 前置）

结论：**零陈述级重复**；`LpTau` 为新词表名，冲突风险低。

| TameLp/LocalAuto2 侧现存 tau 件 | 行锚 | 与 `LpTau`（逐面无条件非负）的关系 |
| --- | --- | --- |
| `tauVEF_p2` | LocalAuto2.lean:369 | 被消费的 tauVEF 函数本体（非命题），共享件，不重复 |
| `sum_tauVEF_upper_bound` | TameLp.lean:1382-1412 | faceSet 上**和的上界**（FullySurrounded+conforming 前提），不同陈述 |
| `ineq_tauK_tauVEF_std`（K=3..6） | TameLp.lean:2016 起逐 K | 逐 **dart**（`face d`、`d ∈ dartsK k`）非负，且带 `JEJTVGB_stdK_concl` 证书前提——前提更强、结论面更窄 |
| `tau_fun_eq_tauVEF` / `tau3_eq_tau_fun` / `f_surr_tau_fun_eq_tauVEF` / `f_surr_tau3_eq_tauVEF` | TameLp.lean:1447-1448 注记（lp_main_estimate :351/:494/:523/:542 锚） | 等式桥（tau_fun/tau3 ↔ tauVEF），非非负性 |
| `wk_*` W2 kit | TameLp.lean:1995-1997 邻域 | 等式桥 |
| `p6g_face_tauVEF`（private） | TameLp.lean:1284-1287 | `tauVEF_alt2_alt` 折算（面上的 sol 表示），非非负性 |
| `KcblrqcIneqDef` 切片 | TameLp.lean:516-537 | 机器不等式消费切片（含 tauVEF 和的数值界），非本陈述 |

W6-F（`ContraveningLpTau` 桥）的通路：`Contravening V` →（本模块
`contraveningHasLpFan`）→ `LpFan V (ESTD V)` → 消费 `lp_main_estimate` +
JEJTVGB 群 + 面表示 → `LpTau V (ESTD V) hfan`（hfan 取 `.1`）。TameLp 侧
无需任何"换正"动作（无冲突）；若 W6-F 需要逐 K 件的中间形态，直接复用
`ineq_tauK_tauVEF_std` 群即可。

## 6. 对 W6-D/E/F 的接口说明

- **取词**：`import Kepler.LP.LpVocabW6B`，名空间 `Kepler.LP.LpVocabW6B`。
  `LpFan` 是 TameLp.LpFan 的定义性别名——TameLp 侧全部 LpFan 引理
  （`ineq_tauK_tauVEF_std`、`lpFan_setOfEdge_ne` 等）对 `h : LpFan V E`
  **defeq 直通**（`exact`/应用零摩擦）。
- **W6-D（族线性化 getIneqs）**：词表相关性集中在 LpFan 的 2.52/ESTD 语境；
  族实例化本体走 W6-A 对齐表（`Kepler.LP.W6Align`，待落库）+ W6-C 析取件，
  不依赖本模块（任务书：W6-B 不依赖 W6-A，反向亦然）。
- **W6-E（树递归）消费 `LpCond` 的路径**：`LpSemantics.lpCondAssembly_nf`
  （LpSemantics.lean:726 起，已真证）的 11 合取 ∃-结论逐槽组装即得
  `LpCond L g h V (ESTD V) hL hfan`：槽 1→`LpFan`、2→`GoodList`、
  3→`GoodListNodesTl`、4/5→BijOn+三映射交换、6→`BijOn h`、7→`g d = (h d.1, h d.2)`、
  8→成员 iff。两形同构（本 def docstring 已注）；hfan 取
  `contraveningHasLpFan V hc |>.1`，hL 为所选归档表。
- **W6-F（ContraveningLpTau）**：见 §5 末段。注意本模块刻意**不 import**
  `Kepler.Text.LP.LpSemantics`（保持词表模块 import 面最小）；W6-E/F 若需
  `lpCondAssembly_nf`/`contraveningLpCond`，自行补该 import（无环：
  LpSemantics 闭包 = TameLp + LPSchema，不触及本模块）。
- **Contravening 二义**：本模块谓词取 **TameLp 版**；Assembly 版消费者
  `exact contraveningHasLpFan V hc` 一步 defeq 透传（两 def 逐字同义，
  模块文件头有完整关系注记）。

## 7. 障碍点与如实记录

1. **锁排队**：A2 大构建持锁（`/tmp/a2_build_retry.log` 实测其 shard 反复
   exit 137=OOM），本车道零锁外编译（含 `lake env lean` 亦不用，严格守
   "构建只用锁"），后台 600s 轮询窗口；等待期间完成全部文书与快照同步。
2. **注释禁词自查**：模块头初版注释含闸门禁词字面（"零 sorry/admit/…"），
   已改写为"零未证原子"并 `grep -c` 归零复核（新增行零禁词，含注释）。
3. **`fullySurrounded_of_surroundedNode'` 副本**：因不 import LpSemantics
   而独立成 private 2 行件（同证同型；若编排者偏好引用而非副本，落库时可
   改为 `import Kepler.Text.LP.LpSemantics` + 转调，两案均零未证原子——
   裁决项，默认交付副本案）。
4. **TameLp.lean:5190 陈旧行锚**（引 tame_defs2.hl:67-68，实际 33-36）：
   非本车道文件，不动；已记 §2 表尾供落库波顺带校正。
5. **构建/探针终态**：✅ 已完成（见 §4）；`w6b_build.log` /
   `w6b_probe.log` 全程留档。
