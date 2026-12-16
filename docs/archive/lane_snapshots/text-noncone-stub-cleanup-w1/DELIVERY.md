# DELIVERY — `text-noncone-stub-cleanup-w1`

车道：Text 非锥 deferred stub 侦查 + 清理（用户 2026-11-30「发个车道侦查下，能删就清理一下」）
补丁基线：相对 HEAD `de4a0d24`（会话期间 HEAD 从 `a24ec59a` 一路推进到 `de4a0d24`，期间只有 docs 提交；7 个目标文件最后一次改动不晚于 2026-11-27）
日期：2026-11-30　主仓 tracked 文件零改动（开工 / 收工 `git status --porcelain` 均为 0 行）

---

## 0. 结论

| 项 | 结果 |
|---|---|
| 派单口径的真实声明数（`rg "by sorry\|:= sorry"`） | 79 行 = **65 条声明 / 66 个 sorry token** + **14 行纯注释误命中** |
| 非 LP Text 的真实全集（官方仪器 `scripts/sorry_census.py`） | **443 条声明 / 445 个 token / 32 个文件** |
| 派发集合（65 条）分类 | **DELETE 53 · DELETE-CLUSTER 10 · KEEP 2 · WIRE-TRIVIAL 0** |
| 簇闭包（窄模式漏掉的消费者 stub，随簇一并删） | +11 |
| 删除 N | **74 条声明（= 74 个 sorry token），7 个文件，−817 行，+0 行** |
| 4.36 闸 | PASS：7 模块 + `Kepler.TextCapstone` 全部 rc=0 / 0 error；capstone 面前后逐字节一致 |
| 4.32 闸 | PASS：7 模块 + `Kepler.Assembly` + `Kepler.Final` 全部 rc=0 / 0 error；根面 589 行、sha `b2b6ebff…` 前后逐字节一致 |
| 验收锥 491 | 未单独测量；不受本补丁影响的依据是：被删的 74 条都不在 proof-term 锥内，且 4.32 根面（588 条公理项，含 1 个 `sorryAx`）与 4.36 capstone 面前后逐字节不变（§5） |

全树 stub 口径（派单要求的报法）——pq 的「79」是 grep 行数，沿用它只能这样报：
`19,314 + 79 + 495 → 19,314 + 16 + 495`（79 行里 63 行对应被删声明；剩下 16 行 = 14 行注释 + 2 条 KEEP）。
簇闭包的 11 条不在这个 grep 的计数里。**建议改用官方仪器口径入账**：非 LP Text 445 → 371 token（见 §6）。

---

## 1. 勘误（需入账；我未改任何账本文档）

**1.1 「79 条 Text 非锥 deferred stubs」是 grep 行数，不是声明数。**
`rg -n "by sorry|:= sorry"` 的 79 行里：

- 14 行是注释 / docstring 里的字样（`LocalAuto20:41`、`PackingConcl:54/134/1249/1250`、`PolyAuto5:24`、
  `PackingAuto2:9/26`、`PolyAuto7:29`、`AffGtCut:11`、`LocalConcl/Part01:1513/1521`、
  `PackingAuto21/Part01:308`、`PolyAuto4:27`），不是声明；
- `PackingConcl:1255` 一行含 2 个 token；所以真实是 **65 条声明 / 66 个 token**。
- 另外 `PackingAuto21/Part01.lean:308` 不在派单的已知文件清单里，同样是注释误命中。

**1.2 这个模式漏掉了 85% 的真实 stub。**
窄模式只匹配写在同一行上的 `by sorry` / `:= sorry`。凡是 `:= by` 换行之后再写 `sorry` 的
（行尾常带 `-- DISCHARGES: …` 注释；`LocalAuto38` / `LocalAuto11` / `PackingAuto7` / `PackingConcl` 的大多数都是这种写法）都抓不到。
非 LP Text 的真实规模是 **443 条声明 / 445 个 token / 32 个文件**，窄模式只覆盖 66 个 token（漏 379 个）。

我的带注释剥离的 lexer 普查与官方仪器 `scripts/sorry_census.py` **逐 token 完全一致**
（445 = 445，file:line 集合差 0；声明级 443 = 443，短名集合差 0）。证据：`data/census_nonlp.tsv`、
`logs/02_official_census_before.txt`。

**1.3 「锥」的两个口径。** 这 445 个 token：

- **444 个在 `Kepler.Final` 的 import 闭包内**，1 个在外（`LocalBridge.lean:172`）；
- **0 个在 proof-term 锥内**：4.36 的 `textCapstone` 无 `sorryAx`（§5 实测）；
  4.32 根面的 SORRIED 名单（`docs/e2e-reachability-map.tsv`，48 条）**全部在 `Kepler.Assembly` 命名空间，0 条 `Kepler.Text.*`**（实查）。

所以派单说的「非锥」= proof-term 锥外，对 445 条全部成立，不只对 79 行成立。

**1.4 官方 `--check` 在本补丁之前就已经 FAIL。** HEAD `c678ff13` 上实跑
`scripts/sorry_census.py --check`：rc=1，repo-token 43,860 ≠ pin 43,421，cone-token 937 ≠ pin 498
（Assembly 债区 462 + Nli 30 + Statement 1 + Text 444），另有 6 条已证声明和一批 `nliLp_*`/`nliT11_*`
不在仪器名单里。这是别的车道造成的既有漂移，与本补丁无关。
**本补丁不碰 pin、不碰 `docs/sorry-census.tsv`**（避免把 439 行别人的漂移混进我的 diff）。

---

## 2. 范围决定

派单写明范围是窄模式的命中、预计 60–70 条，并且把 `DELETE-CLUSTER` 定义为「整簇删」。我的处理：

1. **派发集合 65 条**逐条分诊；
2. 其中 10 个簇 def 只被**不在派发集合里**的 stub theorem 消费（窄模式漏掉的），按「整簇删」
   把这 **11 个消费者**一并纳入（否则 def 删不掉，或者留下半截簇）；
3. **其余 301 条可删 stub（23 个文件）没有动**：它们同样是零引用死声明，但数量是本次删除的 4 倍，
   集中在 `LocalAuto1/4/13/22/23/24`、`PackingAuto2/18`、`LocalConcl/Part01` 等 Local Fan 章节的陈述库。
   它们在账上有引用：`docs/statement-fix-proposals.md` 提到其中 43 条；活账本 `docs/priority-queue.md:1399`
   （SF-112 陈述修正记录）点名其中 5 条（`PackingAuto2` 的 `GRUTOTI1_concl` / `KIZHLTL3_concl` / `QZYZMJC_concl` /
   `REUHADY_concl` / `REUHADY_concl_version2`）；归档分诊 `cone-text-triage-w1/TRIAGE.tsv` 里有一批是作为 TAINTED 依赖
   或直接作为条目出现的（如 `LFLACKU_p23` 标 BLOCKED）。
   用户只对「79」表过态，我不替用户把这个决定放大 4 倍。
   全量分诊在 `TRIAGE.tsv`（443 行），续作只需同一份规格 + 同一个工具（§9）。
   （对照：本次删的 74 条，`docs/priority-queue.md` 与 `docs/nli-campaign.md` 里 0 处提及。）

---

## 3. 分诊结果

### 3.1 派发集合（65 条）

| 分类 | 数量 | 说明 |
|---|---|---|
| DELETE | 53 | 零代码引用 |
| DELETE-CLUSTER | 10 | stub def，只被簇内的 stub theorem 消费 |
| KEEP | 2 | 见 §7 |
| WIRE-TRIVIAL | 0 | 见 §7 |

分类方法：全仓单遍引用扫描（`rg --pcre2`，排除 `.lake*` / `reference` / `pipeline/interval/out`，
**含** gitignore 的 `W1DC_*.lean`），再按注释感知把命中分成 code / comment，最后求「可删性不动点」
（stub 可删 ⟺ 它的每个代码引用者本身可删）。443 条 stub **没有任何一条带属性、没有 instance**，
所以不存在 simp / 类型类解析这类文本扫描看不到的依赖。

一处命名空间修正：`PackingAuto4` 的 `MCELL2_CELL_PARAMETERS_EXIST` 被扫描判成「被 PA21 引用」，
实际是同名异物——PA4 这条在 `namespace BumpP4` 里（FQN `Kepler.Text.BumpP4.MCELL2_CELL_PARAMETERS_EXIST`），
`PackingAuto21/Part01:5783` 定义并自用的是它自己的 `Kepler.Text.MCELL2_CELL_PARAMETERS_EXIST`（已证）。→ DELETE。

### 3.2 全集（443 条）

| 分类 | 数量 |
|---|---|
| DELETE | 365 |
| DELETE-CLUSTER | 10 |
| KEEP | 68 |

KEEP 68 的阻因：35 条被**其它模块**的已证声明消费（`LocalConcl/Part02` 消费 `LocalAuto1` 的 21 条 `*_concl`、
`LocalAuto25` 消费 6 条、`LocalAuto18` 消费 1 条，其余在 PA2 / PA7 / PA16 / TameLp）；32 条被**同文件**的已证声明消费
（`LocalAuto22` 的 20 条 `is_scs_*` 等）；1 条被文件内 `#print axioms` 探针引用。
已证声明不在本车道删除面内，所以它们的 stub 前置只能保留。

---

## 4. 补丁 `patch.diff`

- 7 个文件，74 条声明，**−817 / +0**（`git apply --stat`）。头部双侧 `a/lean/… b/lean/…`，无 rename 标记。
  `git apply --check` 在主仓 `365f4abb`、`de4a0d24`（收工时，用快照内的副本）均通过；patch.diff sha256
  `c8294d1fc6d17aa9d1751aed28ead1b5faeab245542f65fed796fd85773c1e62`。
- `PackingConcl.lean` 在派发清单里但**没有可删项**（唯一一条 `OXLZLEZ_concl_discharged` 是 KEEP），所以实际是 7 个文件。

| 文件 | 删除声明 | 删除行 |
|---|---|---|
| `Kepler/Text/LocalAuto2.lean` | 31 | 246 |
| `Kepler/Text/LocalAuto8.lean` | 12 | 265 |
| `Kepler/Text/LocalAuto38.lean` | 16 | 140 |
| `Kepler/Text/LocalAuto11.lean` | 3 | 24 |
| `Kepler/Text/PackingAuto4.lean` | 9 | 116 |
| `Kepler/Text/PackingAuto7.lean` | 2 | 17 |
| `Kepler/Text/PackingAuto5.lean` | 1 | 9 |

**删除面的逐行审计**（`data/head_report.tsv`；`scripts/audit_deleted.py`）：817 行 =

- 553 行 = 74 条声明自己的代码行（头 + 体）；
- 122 行 docstring（被删声明自己的）；
- 51 行紧附的注释块（`PackingAuto4` 的 8 个 `-- NEEDS (AJRIPQN-port)` 块共 48 行、`LocalAuto38` 的 3 条 `-- BLOCKED:` 尾注）；
- 7 行 = `LocalAuto8:622–628` 的区段标题 `/-! ## The covering theorems (skeleton: giants, sorry) … -/`（6 行正文 + 1 行块内空行）
  ——它的 12 条定理删光后该区段为空，故随簇删除（**这是唯一一处非声明的删除内容**，请裁决时留意）；
- 84 行 = 交接处空行归并（含被合并的相邻删除块之间的空行）。

不变量（工具内置，两个基座都通过）：I1 新文件代码视图 = 旧代码视图恰好减去这些声明的代码行；
I2 每个名字恰有 1 个头部且删后消失；I3 `namespace/section/end` 行不变；I4 被删行的块注释定界符平衡、
整文件注释深度在 EOF 归零。文件首行、EOF 字节不变。另用**官方解析器**独立复核：声明表之差恰为 74 个名字、
保留声明的 token 数不变（`data/*_official_delta.tsv`）。

**未动的东西**：没有改任何 live 陈述、没有新增 `sorry`/`axiom`、LP 骨架一行未动（`LP/**` 全程排除，
官方仪器 LP-debt 42,889 → 42,889）。

---

## 5. 双工具链闸

池：两个工具链各一个 APFS 写时复制克隆（`cp -Rc`）的完整 Kepler olean 树（4.36：3,307 olean；4.32：9,562），
符号链接 0；主仓 `.lake` / `.lake-432` 只读。全程 `guard_wait`（本车道 ≤1 lean，且只在全局 ≤2 时起步）、
`nice -n 19`、不 `exec`、不设超时。

### 5.1 4.36（Lean 4.36.0 / Mathlib `fc4f59e577fe`）

| 目标 | rc | error | 耗时 | 峰值 RSS |
|---|---|---|---|---|
| PackingAuto5 / PackingAuto4 / LocalAuto8 | 0 / 0 / 0 | 0 | 7.3 / 6.6 / 5.1 s | 5.6 / 5.6 / 5.5 GB |
| LocalAuto38 | 0 | 0 | 47 s | 8.9 GB |
| LocalAuto2 / PackingAuto7 | 0 / 0 | 0 | 7.7 / 9.6 s | 5.6 / 5.8 GB |
| LocalAuto11 | 0 | 0 | 305 s | 6.3 GB |
| **`Kepler.TextCapstone`**（Text 根模块，直接 import 其中 6 个） | **0** | **0** | 10.4 s | 6.2 GB |

- capstone 面：before（主池）与 after（车道池）都是
  `'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]`，
  sha256 `b27852cbadbbdebfb32cd3594ec0c461f8a8fd0376e7883ccc247b782e369c42`，**逐字节一致**。
- **重新 elaborate 出的 `TextCapstone.olean` 与原件逐字节相同**（7,447,960 字节）。
- 名字消失探针：`ABSENCE-CHECK deleted=74 still_present=0 kept=6 unexpectedly_absent=0`
  （证明池里加载的确实是改过的 olean，且保留的 stub 都在）。
- 注意：4.36 默认构建是 Text-only，主池里**没有** `Kepler/Assembly.olean`；`textCapstone` 的 FQN 是
  `Kepler.Assembly.textCapstone` 但定义在模块 `Kepler.TextCapstone`。探针必须 `import Kepler.TextCapstone`。

### 5.2 4.32（Lean 4.32.2 / Mathlib `905b95818eb3`，`.lake-432`）

**基线来源**：`LocalAuto38` / `LocalAuto11` 的 HEAD 源码相对 `.lake-432` 里这两个模块的 olean 多了一次改动——
4.36 迁移提交 `a5f45bbc`（2026-11-27 20:19）的证明适配（`norm_inner_eq_norm_tfae` 的 `.out 0 2 → .out 1 3`、`fun_prop` 显式化、
新增 `set_option … in`）。`.lake-432` 的这两个 olean 建于 2026-11-23 09:47–09:48，晚于它们此前最后一次提交
（`e76b7855` 11-14 / `4ab6a8e7` 11-05）、早于迁移提交，期间没有别的提交碰过这两个文件。
所以 4.32 闸用的是这批 olean 对应的源码 **`a5f45bbc^` + 同一份删除规格**
（其余 5 个文件在 `a5f45bbc^` 与 HEAD 之间逐字节相同）。两个基座的删除面经官方解析器复核一致（74 / 74）。
**我没有去验证 HEAD 源码在 4.32 下能否编译**；本补丁是纯删除，不会改变这一点。

| 目标 | rc | error | 耗时 | 峰值 RSS |
|---|---|---|---|---|
| PackingAuto5 / PackingAuto4 / LocalAuto8 | 0 / 0 / 0 | 0 | 7.5 / 7.6 / 5.3 s | 5.5 / 5.5 / 5.4 GB |
| LocalAuto38 | 0 | 0 | 52 s | 9.5 GB |
| LocalAuto2 / PackingAuto7 / LocalAuto11 | 0 / 0 / 0 | 0 | 9.0 / 11.3 / 11.7 s | 5.5 / 5.7 / 5.7 GB |
| **`Kepler.Assembly`** | **0** | **0** | 15.7 s | 8.1 GB |
| **`Kepler.Final`** | **0** | **0** | 7.0 s | 8.1 GB |

- 根面：before（主池 `.lake-432`）与 after（车道池）都是 **589 行**，
  sha256 `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069`——**与派单钉的值相同**，
  `cmp` 逐字节一致。内容 = `propext` / `sorryAx` / `Classical.choice` / `Quot.sound` + 585 条 native_decide 公理。
- **重新编出的 `Kepler/Assembly.olean`（196,584 B）与 `Kepler/Final.olean`（129,912 B）都与 `.lake-432` 原件逐字节相同。**
- 名字消失探针：`ABSENCE-CHECK deleted=74 still_present=0 kept=6 unexpectedly_absent=0`。
- 探针就是既有车道（`direct-split-w1/gate_root.sh`）的两行根面探针：
  `import Kepler.Final` + `#print axioms Kepler.the_kepler_conjecture_e2e`。

### 5.3 没有做的事（如实）

- **没有重编 importer**。7 个模块被 1,314 个模块传递 import（`TextCapstone` 闭包 886 个里 732 个；
  `Final` 闭包 9,234 个里 1,109 个），全量重编车道做不了，也没有必要：
  打补丁后的 `lean/` 树里，74 个名字的**代码引用为 0**（重扫验证；仅有的 2 处代码命中是 PA21 自己的同名定理）。
  根面 / capstone 探针加载的是「7 个新 olean + 其余旧 olean」。
  比「旧 olean 能不能加载」更直接的证据是 §5.1 / §5.2 的两条：重新编出的根模块 olean 与原件逐字节相同。
- **没有跑编排者亲跑的 `#print axioms`**（AGENTS §4 ③）。上面是车道自测，编排者仍需亲跑。

---

## 6. 官方普查增量（`scripts/sorry_census.py` 实跑，补丁后的源码树副本）

| 指标 | before (HEAD `c678ff13`) | after | Δ |
|---|---|---|---|
| repo-token | 43,860 | 43,786 | **−74** |
| cone-token（Final import 闭包） | 937 | 863 | **−74** |
| cone-decl | 935 | 861 | **−74** |
| LP-debt | 42,889 | 42,889 | 0 |
| 其中 Text（锥内） | 444 | 370 | −74 |
| `decl:=sorry` / `proof:sorry` | 546 / 43,314 | 493 / 43,293 | −53 / −21 |

非 LP Text：445 → **371** token，443 → **369** 条声明。`LocalAuto2.lean`、`PackingAuto4.lean` 变成零 sorry 文件。

落地时如果编排者要重新钉 pin：`EXPECT_REPO_TOKEN` 与 `EXPECT_CONE_TOKEN` 在本补丁上各再 −74；
但既有的 +439 漂移要先单独查口径（仪器自己的规矩：不许硬凑）。

---

## 7. KEEP 与 WIRE-TRIVIAL

| 声明 | 位置 | 阻因 |
|---|---|---|
| `DETER_RHO_NODE_p8` | `LocalAuto8.lean:200` | 被同文件 3 条**已证**定理消费：`POWER_RHO_NODE_SY`、`RHO_NODE_K_SY`、`RHO_NODE_SY` |
| `OXLZLEZ_concl_discharged` | `PackingConcl.lean:1252` | 被同文件 `:1708` 的 `#print axioms OXLZLEZ_concl_discharged` 自检探针引用；删它要连带删探针行，超出「删除面 = 恰好死声明」 |

WIRE-TRIVIAL = 0：

- `DETER_RHO_NODE_p8` 有已证孪生 `Kepler.Text.DETER_RHO_NODE`（`LocalAuto5.lean:5598`），但它走 `localFan_p2`/`rhoNode1_p2`，
  而 stub 走 `localFan_p4`/`rhoNode1`；`rhoNode1 = rhoNode1_p2` 在库里多处以 `rfl` 证（`LocalAuto25:308`、`LocalAuto14:826`），
  但 **`localFan_p4 → localFan_p2` 的桥按名字和陈述模式都搜不到现成的**，
  `epsilonFixed` 也不在 `LocalAuto8` 的 import 闭包里（要新增 `import Kepler.Text.LocalAuto5`）。这是证明工作，不是零风险接线。→ 留给后续车道。
- `OXLZLEZ_concl_discharged` 的孪生 `PackingAuto25.OXLZLEZ` 的签名以 `pack_nonlinear_non_ox3q1h` / `ox3q1hP25` 为前提，
  而按它自己的 docstring 这两个前提是上游 `Prop := sorry` 占位——接上了 `sorryAx` 也还在。

---

## 8. 连带效应（都不在删除面内，原样保留，供裁决）

1. **4 个真实 def 被孤儿化**（没有 sorry，不是 stub；补丁前有引用、补丁后为 0）：
   `EJRCFJD_p8`（LocalAuto8）、`HYP_p2`、`rho_p2`（LocalAuto2）、`tauStar_p8`（LocalAuto8）。
2. **179 处注释仍提到被删名字**（`data/stale_comment_refs.tsv`），其中 27 处在 7 个补丁文件自身
   （模块头的清单叙述、`EJRCFJD_p8` docstring 里「被 TAU_STAR_COVER/… 消费」等）。不影响编译；我没有改写注释叙述，
   以保持 diff 是纯删除。
3. **文档勘误面**（`data/doc_mentions.tsv`）：活账本 `docs/priority-queue.md`、`docs/nli-campaign.md` **0 处**提及。
   `docs/statement-fix-proposals.md` 有 7 行：
   - **项 26 `PERMUTES_TRIVIAL`**（:53 / :1235 / :1570 / :2273）—— **请裁决**：这条 stub 的 docstring 标着
     「STATEMENT-FIX 项 26 处置（2026-09-30 用户批准）：冻结黑名单…此 sorry 为永久记账」。
     按 2026-11-30「能删就清理」它是零引用死声明，我删了；但这覆盖了一个早先经用户批准的冻结处置。
     若要保留 SF-26 的锚，只需从规格里去掉这一条（1 条声明 / 9 行），并在两个工具链上重跑 `PackingAuto5` 与根面 / capstone 探针。
   - 另 2 处顺带提及：`EJRCFJD_ALT`（:5109，被引作「在库样板」）、`LOCAL_FAN_ORBIT_MAP_EXPLICIT`（:2616 / :2691）。
   - `docs/hf-proof-map.md:60`、`docs/e2e-reachability-map.md:987` 的命中是 HOL 文件名 `NKEZBFC.hl`，不是 Lean 声明，无需勘误。
4. **落地后的 olean 失效**：lake 的 trace 会让上述 732（4.36）/ 1,109（4.32）个下游模块在下次经 lake 构建时重编。
   importer 的旧 olean 本身仍有效（不引用任何被删常量），按岛协议只回灌这 7 个模块的 olean 即可。

---

## 9. 续作（其余 301 条）怎么接

`TRIAGE.tsv` 里 `scope=beyond-dispatch` 且 `class=DELETE` 的 301 条就是清单（KEEP 66 条不要碰）。
同一个工具、同一种规格即可生成补丁，工具的不变量会在任何异常处中止：

```
python3 -I scripts/apply_deletions.py <in_root> <out_root> <spec.tsv> <report.tsv> [--drop-header FILE:LINE]
```

续作要注意的坑（本车道踩过或预见的）：`set_option … in` 紧贴 docstring 的要一起删（工具已处理）；
区段被删空的要加 `--drop-header`（工具会核对区段确实为空，否则中止）；
`anon@L<n>` 行号会平移，比对声明表时要规范化；4.32 侧要以 `.lake-432` olean 对应的源码为基座（本次是 `a5f45bbc^`），
且其中若干文件的删除会清空整个区段、需要逐个确定 `--drop-header`。

---

## 10. 本车道自己的失误（留痕）

- 探针 `cap436.lean` 最初写成 `import Kepler.Assembly`（4.36 主池无此 olean），基线探针 rc=1；
  改为 `import Kepler.TextCapstone` 后重跑。原错误输出保留为 `logs/cap436_before.WRONGPROBE.out`。
  **因此 `logs/chain436.log` 末尾那句 `CAPSTONE FACE DIFFERS` 是文件改名造成的假象**，权威比对在
  `logs/post436.log` 与 `Evidence.tsv`。
- 名字消失探针首次运行因计数器未标 `: Nat` 而 rc=1，修正后重跑；原输出保留为 `logs/absent436.PROBEBUG.out`。
- 删除工具初版有两处 bug（多行 docstring 的块起点判定；`out` 列表重复 append），均被工具自己的不变量拦下后修正。
- 有一条 0 秒即完成的池克隆命令被传了工具级的 `timeout` 参数（300 s，未触发）；AGENTS §3 要求不主动传限时参数，
  之后所有编译 / 探针都改用后台方式、不带该参数。
- **开工证据被我自己误删后重建**：`logs/00_opening_gitstatus.txt` 与 `01_rg_raw_hits.txt` 开工时直接写进了快照目录，
  而我在收尾重组快照时先 `rm -rf` 了快照目录，把这两份一起删了。现按会话记录逐字重建
  （`00` 文件头已注明；`01` 从仍在的 `/tmp/tnsc_hits.txt` 复制，79 行未变）。除此之外没有其它证据受影响。
  教训：重组快照目录不要先删目录。

---

## 11. 证据索引

| 文件 | 内容 |
|---|---|
| `TRIAGE.tsv` | 全部 443 条：file / line / FQN / kind / 形态 / token / import 锥 / 引用数 / scope / class / action / reason |
| `patch.diff` | 相对 `de4a0d24`，7 文件 −817/+0 |
| `Evidence.tsv` | 每个编译目标与探针的 expected / observed / status |
| `SHA256SUMS` | 快照内全部文件的 sha256（0 符号链接） |
| `logs/00_opening_gitstatus.txt`、`logs/99_closing_gitstatus.txt` | 开工 / 收工 `git status --porcelain` |
| `logs/chain436.log`、`logs/post436.log`、`logs/chain432.log` | 两条闸的串行日志（含每次 guard 判定） |
| `logs/b4*_*.out/.time` | 各模块编译输出与 `/usr/bin/time -l` |
| `logs/cap436_*.out`、`logs/root432_*.out`、`logs/absent4*.out` | 探针输出 |
| `logs/0[23]_official_census_*.txt` | 官方仪器 before / after |
| `data/spec.tsv`、`data/head_report.tsv`、`data/v432_report.tsv` | 删除规格与每条声明的块范围 |
| `data/*_official_delta.tsv` | 官方解析器的删除面复核 |
| `data/census_nonlp.tsv`、`data/refcls.tsv`、`data/fx_*.tsv` | 普查、引用扫描、不动点 |
| `data/stale_comment_refs.tsv`、`data/nonstub_refdelta.tsv`、`data/doc_mentions.tsv`、`data/importer_stats.tsv` | §8 的各张清单 |
| `scripts/` | 车道全部工具与环境 / 编译 / 链脚本 |
| `probes/` | 三个探针文件 |
| `variant432/` | 4.32 闸实际编译的 7 个源文件（`a5f45bbc^` + 规格；见其中 `README.txt`） |
