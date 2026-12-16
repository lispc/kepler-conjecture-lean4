# DELIVERY — interval-p3-c2125-w1（P3-GO 首案 C2125338128M cases-swap）

车道：`interval-p3-c2125-w1`（2026-11-23 用户明批「W3发」，P3-GO 批首案）。
规格正本：`cases-swap-prep-w1/PREP.md` §3 表行 #4（精确 Bernstein min 已由
prep 车道 Fraction 验证，本案照用并复现对照，未重推）。工作区
`/tmp/interval-p3-c2125-w1/`（岛池复制式 65+3 模块闭包，0 symlink，PR-36/9
审计通过）。主仓 HEAD `4028c01a`。**不 commit、不落库**——patch 交编排者按
AGENTS §5 执行。

## 一句话

C2125338128M：132-shard G4 重放树（46,099 叶 / 134 模块 / 95,022 行）置换为
**1 张 729 系数 x-空间 Bernstein 证书 + 纯多项式桥**（16,275 行，
**−78,747 行 / −82.9%**），全链 RC=0 ∧ error 0，`#print axioms` 文件尾自审计
+ 主环境探针 + 消费方槽位探针 = **恰标准三**
`[propext, Classical.choice, Quot.sound]`；桥**一次过零改动**。

## 0. 对象与方法（AGENTS §7.2 四要素）

- **原命题**：HOL `main_estimate_ineq.hl:1949` idv `2125338128`：
  `delta_y y1..y6 > 0` 于 y∈[2,2.52]⁵×[2,3.01]（Lean 消费面
  `mainEstimate_2125338128`，LocalAuto1.lean:1352；T11Glue:61 槽）。
- **方法**：P0/P1/P2/C840 已落库同款发射形态换装——单一 x-空间 Bernstein
  CertD 叶（`peel2` ×6 层角点幸存者）+ 顶层桥（evalReal 恒等式 +
  `certD_pos` 实例化）。**与 P1/P2 的唯一形状差异**：本案 Base 盒**已在
  x-空间**（[4,213084065·2⁻²⁵]⁵×[4,2432052075·2⁻²⁸] = y² 的 dyadic 外扩
  包络；213084065/2²⁵ = 6.3504000008 ≥ 2.52²；2432052075/2²⁸ =
  9.0601000004 ≥ 3.01²），桥**无平方嵌入**，恒等式为直接 deltaX 形式
  （T11Glue:54-59 逐字副本）。
- **证书单位**：1 个 CertD.lean = 多元度 (2,2,2,2,2,2) = 729 条严格正
  Bernstein 常数 / 364 peel 节点，全部 Fraction 精确推导。
- **终止参数**：check_tree 全节点恒等式精确核对 + minleaf > 0 断言 +
  prep 快筛 float 对照（STOP 纪律未触发）。

## 1. 精确 min 与交叉验证（tasks_c2125.py，logs/emit_run.txt）

| 项 | 值（实测本车道 2026-11-23） |
|---|---|
| EXACT min 叶常数 | **82006359017944165301847375 / 2417851639229258349412352** ≈ **33.9170351429** |
| 张量 argmin | 路径 `002002` = 角点指数 (x1lo,x2lo,x3hi,x4lo,x5lo,x6hi) ⇒ **min_j b_j = 角点值 = 全盒真 min**（与 P1/P2 同病征结构） |
| prep 快筛对照 | +33.9170（logs_p3.txt 行 2）vs 33.9170351429，漂移 0.000035 = 显示位数舍入 ⇒ **零漂移 PASS** |
| 精确 64 角枚举 | min = 同一 Fraction @ LLHLLH ✓ |
| 60 位十进制角扫 | min = 33.9170351429 @ L/L/H/L/L/H（与精确枚举一致）✓ |
| 2000 随机点 | min 142.2901856563 ≥ 证书下界 33.917 ✓ |
| check_tree 三重 | 364 节点恒等式精确核对 + 729 叶 vs 单位盒张量（M 支带 C(2,k)=2）逐叶相等 + 随机有理点合成恒等式，全 PASS |
| STOP 纪律 | 未触发（729 常数全严格正，零变号） |

y-空间独立张量交叉检查（P1/P2 有）**不适用**：本案盒是 y² 的 dyadic
包络（sqrt 非有理），无精确 dyadic y-盒可参数化；替代口径 = 精确角点
枚举 + 60 位角扫 + 随机点真值参照 + prep 快筛双覆盖（§1）。

## 2. 新旧对照与文件处置（wc -l 实测）

| 件 | 旧 | 新 |
|---|---|---|
| 顶层 `C2125338128M.lean` | 165 | 152（桥） |
| `Shard1..132.lean` | 94,838 行 / 132 文件 | **整删**（deletions 清单 132 条） |
| `Base.lean` | 19 | 19（**字节不动**，不在 patch） |
| `CertD.lean`（729 系数，(2,2,2,2,2,2)） | — | 16,104（新增） |
| **合计** | **95,022 行 / 134 模块** | **16,275 行 / 3 模块（−82.9%）** |

与 PREP §3 投影「≈16.3k 行（−83%），省 ~78.7k 行」逐项吻合（实省
78,747 行）。删除清单 `work/deletions_C2125338128M.txt` 与
`git ls-files` 实数（132）字节一致（sort -V）。

## 3. 编译验收（岛协议串行 + 直编主 .lake，3 槽信号量 + orch_guard，
单槽单 lean，全程 pressure < 2 无 PAUSE_COST）

| # | 文件 / 动作 | RC | error | wall | 峰值 RSS | 文件尾自审计 `#print axioms` |
|---|---|---|---|---|---|---|
| 1 | `CertD.lean` 岛内 | 0 | 0 | 84.69 s | 9.56 GB | peel2 / pos_of_pos_mul / certD_pos = 恰标准三 |
| 2 | `CertD.lean` 直编主 .lake | 0 | 0 | 88.61 s | 9.56 GB | 同上（直编日志内） |
| 3 | `Base.lean` 直编主 .lake | 0 | 0 | 4.63 s | 5.5 GB | （无声明，def-only） |
| 4 | 顶层 `C2125338128M.lean` 直编主 .lake | 0 | 0 | 5.17 s | 5.7 GB | `evalReal_eq_deltaX` / `C2125338128M_pos` = 恰标准三 |
| 5 | 主环境探针（`lake env lean` 主仓，imports 新顶层 olean） | 0 | — | — | — | `C2125338128M_pos` = 恰标准三（probe_main_lake.txt） |
| 6 | 消费方槽位探针（岛内，T11Glue:48-81 **逐字** + :794 口径） | 0 | 0 | 7.37 s | 5.76 GB | `Terminal11W1.glue_C2125338128M` = 恰标准三（probe_consumer.txt） |

166 条 warning 全为 `Variable name … is not explicitly referenced` 良性
linter 类（雷区口径：warning 不影响 RC；error 计数 0 与 #print axioms
双检均过）。岛池 = 65 Kepler 模块闭包（SphereKit + CertMixed +
LocalAuto1 根）复制式，`find -type l` = 0。

**主仓 .lake 落位**（编排者复核可直接用）：
`.lake/build/lib/lean/Kepler/Interval/Cases/C2125338128M/{CertD,Base}.olean`
+ `…/Cases/C2125338128M.olean`。旧 132 个 `Shard*.olean` 本就不存在
（.lake 无此家族旧件），无孤儿清理面。

## 4. 陈述保全与消费方

- `C2125338128M_pos` docstring + binder + 结论行与旧件 :158-160
  **byte-equal**（diff 仅 `:=` vs `:= by` 收尾形态，证明体换装）。
- 唯一外部消费方 `lean/Kepler/T11Glue.lean`：:29 import（顶层模块名不变，
  **零改动**）、:54-59 私有恒等式（在树已证，不动）、:61-80
  `glue_C2125338128M`（槽名不变）。**消费方 import 替换：不需要**。
- rg 全仓：`C2125338128MTree/_covers/_sub/Shard*` 零外部消费（2026-11-23
  实测，消费面仅 T11Glue 一个 import）。
- **消费方槽位探针**（表 #6）：T11Glue.lean:48-81 逐字拷贝为岛内探针件
  （含 private 恒等式与 glue 全体证式，import 面 = LocalAuto1 + 本家族
  顶层），对换装后家族编译 RC=0 且 glue 定理恰标准三——即消费方证明项
  在新槽上原样成立。

## 5. patch 形态与 apply 实证（p12 §4/§5 同款）

- `patch.diff`（31.5 MB，134 节）：**132 D（Shard 全内容 deletion）+
  1 M（顶层桥）+ 1 A（CertD）**，Base 不出现；双侧 `a/lean/… b/lean/…`，
  `--no-renames` 生成，`grep ^rename` = 0。
- `git apply --check` PASS + 全量 apply PASS（第二个 pristine `git
  archive HEAD` 抽取仓实测）。
- apply 后家族目录恰余 `Base.lean + CertD.lean`；apply 产物 vs 本车道
  **已编译** stage 件字节一致（cmp：顶层 + CertD 两件）。
- patch 审计：`native_decide`/`sorry` 在 `+` 行各恰 1 命中——均为新桥
  docstring 英文句「No sorry, no native_decide, no new axioms」（注释，
  非代码）；**删除行 0 命中** ⇒ 本家族旧面零 native_decide 零 sorry，
  **585 信任基座零触碰**；`axiom` 关键字 `+` 行 0 命中。
- 编译件即 patch 件：patch 中的 CertD/桥与 RC=0 编译源同一文件（cp 而
  来，cmp 实证）。

## 6. 车道裁决与诚实账

1. **主仓 tracked 工作树零改动**（`git status` 非 `??` 行 = 0，全程）。
   主 .lake 三个新 olean 与工作区**一个 untracked 新源**
   `lean/Kepler/Interval/Cases/C2125338128M/CertD.lean` 系工单 §2-P1
   「leaf 文件进主仓工作区」+ §2-P2 直编命令模板的预定流程（untracked
   ≠ tracked 改动）；编排者落库时 patch 的 A 节与之字节同（cmp 可复核）。
   若编排者不愿见工作区未跟踪件：`rm` 之即可，patch 自包含。
2. **顶层模块 olean 直编的输入源 = 岛桥**（非主仓 tracked 顶层）：工单
   直编模板写 `<主仓>/…/<Mod>.lean`，但顶层是 tracked 文件，§0 硬约束
   「主仓 tracked 文件零改动」优先——岛桥与 patch M 节字节同（cmp），
   编排者 apply 后 `lake build` 重建结果一致。c840 车道诚实账④同款
   口径（主树 tracked 改动 = 污染事故）。
3. **T11Glue 全文件重验未做**（表 #6 为槽位探针替代）：主 .lake 缺
   ~600 个 sibling shard oleans（C2073661826/C2485876245b/C6184614449
   等 10 族，池恢复链未到），全文件重验需先编数百个与本 patch 无关的
   模块。按 p12 先例（「本车道不做根面/K_REACH 级验收，编排者池完成后
   补验」）与 c840 先例（消费方重编以可达面为限）留给编排者落库后
   `lake build Kepler.T11Glue` 复核。**标 UNRESOLVED-at-lane**（范围 =
   本车道预算/可达面，非数学判词）。
4. **岛池两次扩容**：SphereKit 闭包 36 → +CertMixed 47 → +LocalAuto1
   闭包 65；期间 Base.olean 首次缺失（桥首编失败，logs/island_bridge.txt
   首轮）→ 扩池后补编。全程无 symlink。
5. **直编顶层首轮踩 `-R` containment 已知坑**（c840 诚实账同款，
   logs/direct_base_top.txt 尾节）：相对路径从主仓 cwd 解析触发
   `input file must be contained in root`——该轮**失败在检查层**，
   未编译任何旧/错内容；改岛内绝对路径后 RC=0（logs/direct_top.txt）。
6. **桥一次过**：PREP §4 预留的「1 行级 tactic 微调」（c840 曾用 2 处）
   未动用——本桥手工预制时已含 `open Kepler.Text` 与全标注式盒界
   have（c840 两处教训直接吸收）。
7. **W4 兼容注**（工单 §1）：本案发射数据 = `(box 端点, 多元度
   (2,2,2,2,2,2), 729 条精确 Fraction Bernstein 常数, peel 序列)`，
   即 P0 管线 `peel_core.Task` 字典口径——W4 通用 Bernstein 底座若以
   同一 (box, degs, coeffs) 三元组为输入即可复用本案证书数据，无需重推。

## 7. 编排者落库建议（AGENTS §4 三件套口径）

1. `git apply --check patch.diff`（已在本车道第二个 pristine 仓实证
   PASS）→ apply（删除已内含，无需 git rm）。
2. `#print axioms Kepler.Interval.Cases.C2125338128M_pos`（主环境探针
   已预演 = 恰标准三，logs/probe_main_lake.txt）+ 亲跑复核。
3. `lake build Kepler.T11Glue`（或模块级等价）复核消费链——池恢复到达
   后即可，本车道表 #6 槽位探针为前置证据。
4. 根面 `Final.lean:22` 585+标准三：本 patch 零触碰 585 面（§5 审计），
   按编排者根面记账口径亲跑。
5. 落库 commit 后更新 `docs/priority-queue.md` §1/§8。

## 8. 预算与止损

发射 ~4 min（729 系数纯 Python，含四重验证）；编译合计 ≈ 190 s 串行；
峰值 RSS 9.56 GB ≪ 24 GB 护栏；pressure 全程 1；无 PAUSE_COST /
BUDGET_EXHAUSTED；无结构性卡死。

## 9. 快照清单

- `DELIVERY.md`（本文件）、`EMIT_PLAN.md`、`STATUS.md`
- `patch.diff`（31.5 MB，134 节）
- `stage/`：`C2125338128M.lean`（桥）+ `C2125338128M/{Base,CertD}.lean`
  + 两个探针件（probe_main_lake / probe_consumer）
- `work/`：`tasks_c2125.py`（发射驱动）、`build_pool.py`、`lane_olen.sh`、
  `direct_*.sh`（直编脚本）、`deletions_C2125338128M.txt`
- `logs/`：emit_run / island_{certd,base,bridge} / direct_{certd,base_top,top}
  / probe_{main_lake,consumer}
- `SHA256SUMS`
