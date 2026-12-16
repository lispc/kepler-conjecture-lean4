# DELIVERY — cases-swap-c840-w1（C8405387449 结构化换装执行）

车道：`cases-swap-c840-w1`（2026-11-20 用户批「C840批」）。照
`c840-swap-prep-w1/PREP.md` §6 工单执行；工作区
`/tmp/cases-swap-c840-w1/`（岛池复制式，0 symlink，PR-36/9 审计
通过）。**本车道不做根面 / K_REACH 级验收**（锥外家族，编排者池后
统一记账）。相对基准：`6c602ef8`（派单指定；车道期间 HEAD 前移
`388df62b → 3bc1c74c → e1124768`，两笔新增均为纯 docs 提交，本家族
路径全程零差异，patch 对 `6c602ef8` 与当前 `e1124768` 等价——
对 `e1124768` 家族树已在 simtree3 复验 apply PASS + 字节比对，见
§4 末行）。

## 一句话

C8405387449 重放树 **92,064 行 / 499 模块（497 shard + 顶 + Base）**
置换为 **2,003 行 / 3 模块（−97.82%）**：CertP840.lean 1,847 行
（81 系数 pinned Bernstein，PREP 发射件**逐字节**编译）+ 133 行桥
（PREP 131 行 + 微调 #1 两行 + 微调 #2 同位数改写，见 §3 诚实账）+
Base 23 行字节不动。6 件全 RC=0 ∧ error 0，文件尾自审计 +
消费者形状探针 = **恰标准三** `[propext, Classical.choice,
Quot.sound]`；消费者 `T11Proofs.lean` 整文件岛内重编 RC=0 ∧
error 0（:21 import 面不变，零改动可过）。

## 1. 新旧行数对照（wc -l 本车道实测 2026-11-20）

| 件 | 旧 | 新 |
|---|---|---|
| 顶层 `C8405387449.lean` | 531 | 133（桥，PREP 131 + 微调 #1 两行） |
| `Shard1..497.lean` | 91,510 行 / 497 文件 | **整删**（patch 内 497 个 deletion） |
| `Base.lean` | 23 | 23（**字节不动**，不在 patch） |
| `CertP840.lean`（81 系数，(2,2,2,2)） | — | 1,847（新增） |
| **合计** | **92,064 行 / 499 模块** | **2,003 行 / 3 模块（−97.82%）** |

- 92,064 = 531 + 91,510 + 23，与 PREP §4 及编排者 08:15 实测逐位
  一致；`git ls-files` 家族总数 499 实核（497 shard + Base + 顶）。
- 新面 2,003（非 PREP 的 2,001）：微调 #1 给桥加 `open Kepler.Text`
  + 空行两行（§3 诚实账①）；微调 #2 为 8 行同位改写（行数不变）。
  塌缩率如实报 −97.82%（2003/92064）。

## 2. 编译验收（岛协议串行，3 槽信号量 + orch_guard，单槽单 lean）

岛池：**63 模块闭包 62 olean 复制式** + 1 件岛内自编（诚实账③）；
roots = `Kepler.Text.LocalAuto1`（T11Proofs 链 / 探针闭包）∪
`Kepler.Interval.CertBool`（Base 链）；`find -type l` = 0；
岛内零旧 `C8405387449` olean（swap 面全新件，脚本断言）。

| 文件 | RC | error | wall | 峰值 RSS | 文件尾自审计 `#print axioms` |
|---|---|---|---|---|---|
| `C8405387449/Base.lean` | 0 | 0 | 4.2 s | 5.5 GB | （def-only，无声明） |
| `C8405387449/CertP840.lean` | 0 | 0 | 15.9 s | 6.6 GB | peel2 / pos_of_pos_mul / certP840_pos = **恰标准三** |
| `C8405387449.lean`（桥） | 0 | 0 | 4.0 s | 5.7 GB | `C8405387449_pos` = **恰标准三** |
| `Kepler/Text/LocalAuto1.lean`（岛内自编，诚实账③） | 0 | 0 | 9.2 s | 6.3 GB | （registry def 件，无 #print） |
| `ProbeC840Consumer.lean`（消费者形状探针） | 0 | 0 | 12.0 s | 5.8 GB | `consumer_shape` = **恰标准三** |
| `Kepler/T11Proofs.lean`（整文件重编，源=主仓字节） | 0 | 0 | 20.1 s | 5.9 GB | （无 #print；RC=0 ∧ error 0 即验收） |

串行合计 ≈ 65 s（+首轮桥失败 3.9 s，见诚实账②）；峰值 6.6 GB ≪
24 GB 护栏，全程 pressure < 2，`[guard] go` 日志在 `logs/`。PREP
§3-5① 预算（串行 ≈ 30 s / ≤6.5 GB）：量级吻合，峰值命中（探针/
T11Proofs 是 PREP 未计入的消费者复核面）。

**诚实账（编译工具偏离）**：派单指定 `/tmp/land-batch-w1/orch_compile.sh`
已知坑（`input file must be contained in root directory`），按派单
预案直接用 `work/lane_olen.sh`（`-R 岛根`；同一套 3 槽信号量
`/tmp/lean_slot{1,2,3}.d` + orch_guard GUARD_LEAN_MAX=3/24GB/
pressure<2，与池恢复链/iyou 波共享槽，等位正常，PR-50 未杀任何
time 包装对）。

**诚实账①（桥微调 #1，+2 行）**：PREP 发射桥在 `namespace
Kepler.Interval.Cases` 内无 `open Kepler.Text`，`deltaX`/`deltaX4`
（仅 `Kepler.Text` 有定义，SphereKit:46/78；Interval 闭包零
open/export，本车道 rg 实核）无解析路径，直编必败。按 P2 落库桥
同款（`C4717061266.lean:52`）在 namespace 行后加 `open Kepler.Text`
+ 空行两行。PREP §5 预留的 1 行级微调权范围内，陈述零触碰。

**诚实账②（桥微调 #2，8 行同位改写，同一根因）**：PREP 发射桥的
8 条活变元界用无标注 `have h := (hρ i).1/.2`，`h` 的类型停在未展开
的 `(C8405387449Box i).lo.toReal ≤ ρ i`，`rwa [hlit]` 的字面量模式
`{m,e}.toReal` 不匹配 → 首编 8 处 `rewrite failed`（首轮错误全文
`logs/bridge_attempt1.log`；本轮编译中 h0/h3 的**字面量标注**式
（`have hl : Dyadic.toReal ⟨4,0⟩ ≤ ρ 0 := (hρ 0).1`）在同一文件
通过，即正确模式）。P2 落库桥同款全标注式（`C4717061266.lean:80-91`）。
8 行统一改标注式后 RC=0（`logs/bridge.log` 重跑轮）。陈述零触碰。
**注**：首轮失败日志被 retry 的 `>` 重定向覆盖，`bridge_attempt1.log`
为会话捕获的逐字重建（文件尾注记说明），错误行与修复面逐行可复核。

**诚实账③（LocalAuto1 缺 olean）**：主仓 `.lake` 无
`Kepler/Text/LocalAuto1.olean`（池恢复链未到，本车道 08:30 实核；
其 8 个直接 import 的 olean 全部在）。岛内自编 LocalAuto1（源 =
主仓 tracked 字节，只读；olean 落岛池，9.2 s / 6.3 GB RC=0）。
PREP §6-1「p12 build_pool.py 直接复用」在此缺口上不成立，本车道
改为一遍岛内自编后照常复用闭包；编排者池恢复到达 LocalAuto1 后
无需任何动作（岛内件不入主仓）。

**诚实账④（主仓污染事故，08:37 发生、08:38 完全恢复）**：patch
审计时 `build_patch.sh` 的 `git clean -qfd` 删了 scratch 仓内未跟踪
的 sim 目录，后续命令的 `cd` 失败且未加 `|| exit` 守卫，cwd 落回
主仓根，`git apply --check` + `git apply` 在**主仓工作树**执行
（497 D + 1 M + 未跟踪 CertP840.lean；index 未动）。立即发现：
`git checkout --`（index 内容 = HEAD）还原 497 shard + 顶模块、
`rm` 移除误加 CertP840.lean，恢复后 `git status` 非?? 行归零、
家族 tracked 与 HEAD 零差异（iyou 车道未跟踪 Iys* 件全程零触碰；
主仓 `…/C8405387449/Base.olean` 系 Nov 5 17:41 既有 git-ignored
件，非本车道产物，未动）。教训（已写进本车道工具与流程）：一切
`cd` 带 `|| exit 1` 守卫；sim 树移出 scratch 仓防 `git clean`。
**副作用一笔**：该事故 apply 的 PASS 恰好证明 patch 对真 HEAD 树
干净可 apply，但这是事故不是验收——正式验收以 simtree2 为准（§4）。

## 3. 陈述保全核验

- `C8405387449_pos` docstring + binder 行与旧件 byte-equal
  （sed 抽行 diff 实测；仅结论行 `:=` → `:= by`，PREP §3-3 明载的
  P2 落库先例口径）；文件尾 `#print axioms` 行同款保留。
- `Base.lean` 三方字节一致（岛池 = 主仓 = pristine 基树，cmp 实测）。
- `CertP840.lean` 与 PREP 发射件**逐字节一致**（cmp 实测），生成器
  链零改动。
- 桥与 PREP 发射件的全部差异 = 微调 #1（+2 行）+ 微调 #2（8 行
  同位改写，行数不变）——`diff` 全文在 Evidence §4，无其它改动。
- 顶模块旧 Tree/_covers/_sub 与 497 shard 同笔删除（M×1 内含），
  外部代码消费面 rg 全仓 = 仅 `T11Proofs.lean`（PREP §1 已核，
  本车道探针+整文件重编实证其零改可过）。

## 4. 删除面与 patch 形态

- 删除清单：`deletions_C8405387449.txt` 497 条，与
  `git ls-files 'lean/…/C8405387449/Shard*.lean'` sort -V 实数
  **字节一致**（sha1 `aca4201e` 双侧同）；PREP `work/` 原件副本
  附快照 `work/deletions_C8405387449_prep.txt`。
- patch 形态：**标准 git 全内容 deletion**（每 shard 一节
  `deleted file mode` + 全行 `-`；`--irreversible-delete` 紧凑形被
  `git apply --check` 拒收系 P1/P2 已实录，未重试）。
  `patch_C8405387449.diff`：26,044,345 字节 / 499 节
  （497 D + 1 M + 1 A），Base 不出现。
- 头审计：499 节头全部 `a/lean/... b/lean/...` 合规（PR-26）、
  **零 rename 头**（`--no-renames` 生成 + grep 复核）。
- **零 native 触碰**：patch 删除行 `sorry`/`native_decide` 双零
  命中（585 信任基座零触碰——旧树纯内核 decide 面，PREP §1 同判）；
  `+` 行恰 1 命中（新桥 docstring 英文句「No sorry, no
  native_decide, no new axioms」，注释非代码，P1/P2 DELIVERY §5-4
  已立的良性签名）。
- **apply 实证**：第二 pristine 抽取仓 `simtree2`（`git archive
  HEAD` 家族路径）`git apply --check` PASS → 全量 apply PASS →
  apply 产物与本车道**已编译** stage 件**逐字节一致**（顶模块 /
  CertP840 双 cmp）；apply 后 case 目录恰余 Base + CertP840 两文件。
  车道期间 HEAD 前移至 `e1124768`（纯 docs），已在全新 `simtree3`
  对其家族树复验：apply --check PASS → 全量 apply PASS → 顶模块
  字节比对一致。
- 编译件即 patch 件：patch 内顶模块/CertP840 与岛池 RC=0 编译源
  同一文件（cp 而来），无「编译一套、patch 一套」漂移。

## 5. 消费者零感知探针（p12-w1 §8 加强款）

- `ProbeC840Consumer.lean`（本车道新件，`logs/probe.log`）：
  import 新顶 olen + `Kepler.Text.LocalAuto1`，**逐字复刻**
  T11Proofs:115-173 完整使用脚本（私有 eval 恒等式 :116-123、
  hρ0 boxMem 六槽 `fin_cases` 构造 :139-154、:156 obtain、:157-158
  simp 集、:159 `rcases rfl | rfl` 双枝收口；仅定理名
  `t11_8405387449` → `consumer_shape`、namespace 套壳对齐解析）。
  RC=0 ∧ error 0 ∧ `consumer_shape` = **恰标准三** ⇒ 消费者脚本
  对新证明体**零改可过**（witness = goal[0]，第一 rfl 枝接住）。
- `T11Proofs.lean` 整文件岛内重编（源 = 主仓 tracked 字节）RC=0 ∧
  error 0（`:21` import 解析不变、`t11_8405387449` glue 全链过；
  仅 t11_6843920790 节的既有 `push_neg` 弃用警告，与本换装无关），
  PREP §3-5② 第二句验收达成。
- `LocalAuto23Vas.lean:3477` h840 走 V11 聚合假设槽不经本树
  （PREP §1 判），零耦合未动。

## 6. 编排者落库与验收建议（AGENTS §4 三件套口径）

1. `git apply patch_C8405387449.diff`（删除已内含，无需 `git rm`）
   → 模块级 `lake build Kepler.Interval.Cases.C8405387449`
   （shard 已删，闭包 = Base+CertP840+桥 3 模块，无 12 路扇出
   风险；CertP840 峰值 6.6 GB 单占）→ 预期 `git status` =
   **497 D + 1 M + 1 A**，Base 不出现 → 一笔 commit。
2. **编排者亲跑 `#print axioms`**（不许转述；本车道亲跑探针名清单）：
   - `Kepler.Interval.Cases.C8405387449_pos` → 预期恰
     `[propext, Classical.choice, Quot.sound]`；
   - `Kepler.Interval.Cases.C8405387449.CertP840.certP840_pos`（及其
     尾部 peel2 / pos_of_pos_mul）→ 预期恰标准三；
   - T11Proofs 链复核口径：编排者岛内/池后亲跑
     `#print axioms Kepler.Text.T11Proofs.t11_8405387449` → 预期恰
     标准三（私有 `eval_C8405387449` 不可点名，其语义已由桥内同名
     副本 + 探针 `consumer_shape` 双面代证）；
   - 探针复跑（可选）：`stage/Kepler/ProbeC840Consumer.lean` 在
     新 olen 上重编，`consumer_shape` 恰标准三。
3. 根面 `Final.lean:22` 585+标准三逐条不变——本家族锥外（PREP §1
   e2e-reachability-map 零 K_REACH 命中），本 diff 删除行 native/
   sorry 双零（§4）⇒ 不可能触碰 585 面；根面/K_REACH 记账编排者
   池后统一补验（P2 同款口径，非本车道面）。
4. `.lake` 回灌：**新 3 件 repo olean**（Base / CertP840 / 顶层，
   快照 `stage/Kepler/Interval/Cases/` 下，与 RC=0 编译件同字节）
   可直 cp 回灌或落库后重编；LocalAuto1/probe/T11Proofs 的岛内
   olean **不入仓**（LocalAuto1 归池恢复链自建、探针非 repo 模块、
   T11Proofs 随编排者链重编）。497 旧 shard olean + 旧顶层 olean
   变孤儿，编排者清理（p12 实测同族目录已被池恢复清空，预期无
   孤儿，落库前 `ls` 复核即可）。

## 7. 数学摘要（系数与推导出处 = PREP，本车道只做执行）

81 系数 (2,2,2,2) pinned Bernstein：x1=x4=4 钉死（全树 81,074 盒
slot 0/3 = [4,4] 机器取证），x2,x3∈[4,213084065/2²⁵]、x5∈
[9728208299/2³⁰,13531831337/2³⁰]、x6∈[6818690079/2³⁰,
2432052075/2²⁸]，EXACT min +352.4177168373（张量索引 63）、
精确 16 角 min +679.81、2000 随机有理点 +200k float64 五口径一致
（PREP §2，`logs_c840.txt`）；桥把 goal[0] 化归为
`(193/50)·Δ4(4,·)² − 16·Δ(4,·) > 0` 后由 certP840_pos 收口
（linarith 原子线性，hcert 与 rw 后目标同式；hH1 数字实参路径
PREP §5 诚实账面，实测 15.9 s 一次过）。

## 8. 车道工具与复现

- `work/build_pool.py`（63 闭包 62 olean 复制 + LocalAuto1 缺口
  自编预案 + symlink/旧件零审计）、`work/lane_olen.sh`（p12 同款
  3 槽岛编译）、`work/compile_chain.sh` + `retry_chain.sh`（串行
  链）、`work/build_patch.sh`（scratch 仓 git rm/cp/diff
  --no-renames 全流程；教训修正：sim 树移出 scratch 仓防
  `git clean`）。
- 复现：`python3 work/build_pool.py` → `bash work/compile_chain.sh`
  → `bash work/build_patch.sh`；探针/T11Proofs 单件
  `bash work/lane_olen.sh <src> <out>`。
- 预算执行：岛池 ~2 min（+LocalAuto1 自编 9 s）+ 编译 ~65 s +
  patch/审计 ~15 min（含事故恢复 ~2 min）——约 25 min 车道时，
  1 车道时预算内（等槽时间不计，全程让位池恢复链）。
