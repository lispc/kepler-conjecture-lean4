# DELIVERY — nli-w1-glue（2026-11-01，基线 HEAD `0b353a34`）

R-W1 粘合工厂化 + P-W1 注册表接线/对账。证据全录见同目录 `Evidence.md`；
工单与侦察底册：`$S/nli-corridor-recon/{WORKORDER,Evidence}.md`。

## 0. 一页账

| 项 | 结果 |
|---|---|
| kit-nliw1.diff | **已产出并验**：2 文件 +156/−8（Assembly.lean 两 hunk + 新件 A2GlueFactory.lean 133 行）；`git apply --check` 干净套上 HEAD 素拷贝、apply 后工厂件与草案 byte-identical |
| R-W1 工厂 | `$S/A2GlueFactory.lean`（= kit 新件）——§1 atn2 桥 + §2 盒嵌入件（`boxMem_intro`/`mem_dyadic_intro`）真实可编译，checklist 0-6 步 + §3 槽位注记；pm12 smoke RC=0，三引理 axiom 面全标准三 |
| P-W1 接线 | `idsLpIneqs := []` → `:= lpIneqsIds`（一行），配两处注记更新（接线点裁决全文 + 骨架 4 资产状态改「实形未闭」）；骨架 4/4' 保持 sorry |
| P-W1 对账 | **3397113841 ∉ lpIneqsIds 成立**（HOL 正本 `skip` 块 + gen_idlists.py 机制 + pm12 探针 contains=false 三重实证）；语义逐字相符，分歧纯在分量归属口径；裁决全文已写入 kit；另产出工单勘误：在库 4 证实为 3+1（4717061266 属 terminal 侧） |
| 候选叶预演 | GCKBQEA / JSPEVYT / QITNPEA4003532128a 三叶槽位级对齐 + 判据初筛：**0/3 过纯 Lean 判据**（与侦察 7% 基率一致）——工厂客户是 R-W3 证书波，非当下刻度 |
| 预算 | 工具调用 **39 次**（≤110 未过半，未触 55 简报线）；墙钟约 50-60 分钟（按探针日志与交付 mtime 推算，无精确时钟戳）；lean 探针 3 次（对账 1 + 工厂 smoke 2 含失败重验），全部单进程串行 + `nice -n 19` + `script` pty |
| 主仓 | **零改动**（status 收尾核验：仅编排者在途 2 个 M，非本车道） |

## 1. 交付物

1. `kit-nliw1.diff` —— 统一 diff（基线 = HEAD 0b353a34）：
   - hunk 1（:255-264 区）：`idsLpIneqs` 接线 + 3397113841 对账裁决全文（docstring）；
   - hunk 2（:1249-1257 区）：骨架 4 注记刷新（占位空洞 → 实形未闭；NEEDS 改查表量产）；
   - 新件：`lean/Kepler/A2GlueFactory.lean`。
2. `A2GlueFactory.lean` —— 工厂草案（与 kit 内新件同文）。
3. `Evidence.md` —— grep 全录（40 文件）、HOL/脚本逐字上下文、探针输出、候选叶判据表、槽位预演。
4. 本文件。

## 2. R-W1 工厂：已验 / 未验（诚实边界）

**已验**：
- smoke 编译（pm12 oleans，`/tmp/nliw1/probe_factory2.log`）：RC=0；
  `#print axioms` 三件 = `[propext, Classical.choice, Quot.sound]`；
- 全文件零 sorry/admit/native_decide（唯一 "sorry" 字符串在 :39 checklist 措辞内）；
- §1 桥与 A2 落库样板逐字同源（样板两验先例：A1 605 分片、A2 964,984 叶）；
- smoke 抓真 bug 实录：`Dyadic` 根环境二义 → 工厂件全名纪律（`Kepler.Interval.Dyadic`）已固化进文件注释。

**未验（明说）**：
- **未做 lake build 落库验证**（车道纪律禁止）——kit 内新件与接线后的 Assembly.lean 全量编译留给编排者；
- §1 现成桥件仅 atn2 族；**sqrt/ups/eta 族桥件未写**（等第一张含该结构的证书实装时按同工序扩展，JSPEVYT 若首批试产会触发）；
- 三候选叶的 **G4 证书均未发射**（HOLD-HW）：预演是源面级形状映射，不是可执行补丁；
- §3 槽位仍是注记模板（未放占位定理——避免 sorry 违禁），per-entry 实例化按 checklist 5 步机械产出。

## 3. P-W1：已验 / 未验（诚实边界）

**已验**：
- 接线点唯一性与依赖面：全树 `idsLpIneqs` 仅 4 处（def/LpIneqs def/两注记），无证明消费 `= []`；LpIneqs 全部消费点为类型位/假设位；
- 3397113841 三重对账实证 + grep 全录（40 文件，含 reference 符号链接目录需 `grep -R` 的坑位记录）；
- pm12 探针 7 项 contains/length 实测 + 正向钉子的内核位置式成员证明；
- kit `git apply --check` + apply + 工厂件 byte-identical 三重验证（/tmp/nliw1/verify2）。

**未验（明说）**：
- **接线后 Assembly.lean 编译未跑**（Assembly 级验证按车道纪律禁止）。风险评估为低：
  改动是数据 def + 注释，`lpIneqsIds` 经 `import Kepler.Assembly.IdLists`（:47）同名空间可见；
  但落库以编排者 build 为准；
- HOL 侧 `!Ineq.ineqs` 运行时行为是**推断**（依 skip 语法语义 + gen_idlists.py 重建逻辑 +
  the_main_statement.hl filter 源码），未在 HOL Light 里实测注册表内容；
- 落库时机受工作树在途车道（la1concl-reroute 改 Assembly.lean）约束——kit 基线是 HEAD，
  两改无行级交集，但谁先落谁 rebase 由编排者裁决。

## 4. 落库验证清单（给编排者）

1. **排序**：确认 la1concl-reroute 是否先落；kit apply 于 HEAD 0b353a34（已验）；若先落他车道，重跑 `git apply --check kit-nliw1.diff` 即可（hunk 上下文若被动到会报，不会脏套）。
2. `git apply kit-nliw1.diff`（或等价手工：接线一行 + 两注记 + cp 工厂件）。
3. `lake build Kepler.A2GlueFactory`（单件先行）→ 全量 build。
4. AxCheck：`#print axioms Kepler.A2GlueFactory.iteTree_eq_atn2` /
   `Kepler.A2GlueFactory.boxMem_intro` / `Kepler.A2GlueFactory.mem_dyadic_intro`
   = 标准三（pm12 已预演同结果）；新件 grep 零 sorry/admit/native_decide。
5. 接线复核：`nliLpIneqs` / `nliLpIneqsIds` 仍 `sorry`（不许经回落分支闭合——防线在案）；
   `certifiedIneqHoldsPilotCase` 不动；`#print axioms Kepler.Assembly.certifiedIneqHoldsPilotCase` 仍标准三。
6. 刻度口径：TSV 781 行**不变**（锥 0）——本 kit 不记直源削减；β 绿后可选重跑本车道两探针（`/tmp/nliw1/*.lean` 在案）。

## 5. 口径纪律声明

6 枚 `nli*Ids` 注册表骨架（含本 kit 接线的 `idsLpIneqs`/既有 `nliLpIneqsIds`）**不在 e2e 锥内**。
P-W1 的价值口径 = 接线卫生（LpIneqs 义务从空洞真升为 127 条字面实形，防回落分支退化）
+ 对账闭环（3397113841 归属挂账销案 + 4717061266 归位勘误）+ 会师链路确认；
R-W1 的价值口径 = R-W3 证书波每证 −1 的粘合兑现路径（工厂 + checklist + 三张首批试产单）。
两者锥刻度均为 **0**，本文与 Evidence 全程照此措辞，无直源削减记功。
