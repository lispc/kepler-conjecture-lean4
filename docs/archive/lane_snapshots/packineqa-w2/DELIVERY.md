# DELIVERY — packineqa-w2（根因定位 + 挽救裁决）

车道：`packineqa-w2`（接管 packineqa-w1 遗局）。日期：2026-11-09。
工作区：`/tmp/packineqa-w2/`。快照：`~/c17_backup/lane_snapshots/packineqa-w2/`。
主仓 tracked/未追踪写入数：**0**（编排者已入账确认）。

---

## 0. 裁决一览（工单第 2 项：5 条件逐条）

工单 = 闭 `nliPackIneqDefA`。Lean 侧本体 = `Assembly:305`
`PackIneqDefA := packIneqDefAP22`，而 `packIneqDefAP22 = UKBRPFE_bank ∧
WAZLDCD_bank ∧ BIEFJHU_bank`（PA22:374–406，3 族 5 条）。

| # | 条件 | 状态 | 裁决 |
|---|------|------|------|
| 1 | UKBRPFE branch 1（`[3,64]×[1,1]⁵`，`asn797k`） | **已在库真闭合** | 可救（零证书工作）：与 `PA21:425 bank_6096597438b` 逐字同文（同盒同函数同常数），`Assembly:1145 nliRest6096597438b` 真证。剩纯接线（`nliPackIneqDefAIds`/组合处代入）。 |
| 2 | UKBRPFE branch 2（`[1,1]` 线性） | **已在库真闭合** | 可救（零证书工作）：同构于 `bank_6096597438a`（PA21:941 rest 合取第二支），`Assembly:1213 nliRest6096597438a` 真证。同上接线。 |
| 3 | WAZLDCD（HOL `8055810915`，盒 `[4,2.52²]×[4±2⁻⁴⁰]×[(2h0)²,·]×[1,1]³`） | **已落库 `105ad469`**（编排者独立双 `#print axioms` = 标准三） | 闭合。本车道核实过其 85 叶 cert/stage-A/glue 一致性（§3）。 |
| 4 | BIEFJHU branch 1（HOL `1965189142 a`，盒 `[1,1.26]×[3,34]×[1,1]⁴`） | **唯一真 blocker**（`Assembly:1227 nliRest1965189142a := sorry`，注释即"NEEDS: G4 证书发射 + 粘合"） | 可救但换路线：slab 路线 **NO-GO**（§2）；直连路线换"h/k 细分重发证书"或 schema-v3 TM 检查器（§5.4）。 |
| 5 | BIEFJHU branch 2（HOL `1965189142 34`，盒 `[1,1.26]×[1,1]⁵`） | **已在库真闭合且零证书** | 可救（零工作）：`Assembly:1235 nliRest1965189142x34` 用 `lfunY1 ≤ 1` + 常数部 −0.5344 主导 linarith 真证（余量 ≈0.0284）；`C1965189142x34` G4 证书在库属冗余。 |

结论：**5 条件里 3 条零工作、1 条（WAZLDCD）差编译验证+胶水落库、只有 1 条
（BIEFJHU-a）需要新证书形态。** 工单不是死局，是 1/5 的局部问题。

---

## 1. 根因定位（工单第 1 项）

### 1.1 引擎语义（判定基准，读自 `pipeline/interval/bb_arb.c` 源码）

- 契约：**证明 `prog(x) > 0` 于盒上**。叶闭合 = 区间球 `lo > 0`；
  **COUNTEREXAMPLE = 在某叶严格证得 `prog hi ≤ 0`**（bb_arb.c L3311 附近：
  "主 prog hi<=0 且无 disj 备选 → COUNTEREXAMPLE（不该发生，说明翻译错）"；
  退出码 1）。引擎求值是可靠的（区间球包含真值域）。
- 反例 ⇒ 该叶上 prog 的真值上确界 ≤ 0。

### 1.2 slab6 反例（13:58）= **生成器假翻译，引擎正确，非真反例**

最小判据：`scripts/repro_cex_min.py`（`python3 -I`，纯标准库）。

- 反例叶 `h∈[1.259873048, 1.260000001], k∈[33.999763, 34]` 恰整落在 134 号板
  （`a_133=1.259765625, b_133=1.26171875`）。
- 该叶上忠实 slab 程序的值 = `E_133(k) ≈ **+0.9479**`（对 h 是常数）；
  原始目标 `G(h,k) ≈ **+0.9510**`。两者严格正 ⇒ 忠实 prog 在该叶**不可能**
  被严格证负。⇒ 13:58 版生成器产出必为错误翻译（引擎"翻译错？"批注正确）。
- 13:58 版 json 已被 14:26 重生成覆盖（旧 prog 不可恢复，**UNRESOLVED**：
  具体是哪一行翻译 bug 无法归档）。
- 14:26 现版（`1965189142a_slab.json`）经本车道 float 栈机逐点验证
  **翻译忠实且处处正**（角点 +0.9479、最紧点 h=1,k=5 处 +0.0072），
  slab7（14:28）不再复现反例——两代行为差佐证 1.2 的归因。

### 1.3 40.7GB + 72GB runaway = **搜索策略病态 + 逐节点深细分打印**

最小判据：`scripts/`（bb_arb 5000 节点小跑 + 单叶独立跑）。

- 忠实链在 5000 节点内不闭合（`logs/bbarb_slab_faithful_5k.log`：59 个未闭叶），
  但把其中任一"未闭叶"（如 leaf54：`h∈[1.2596,1.2598], k∈[34−4e-9,34−9e-9]`）
  **单独作为 case 跑，45 节点即 CLOSED**（`logs/` 内 leaf54 实验）。
  ⇒ "未闭叶"全是 DFS 饿死队列（未处理），不是不可闭。
- 病态机理：134 层嵌套 `ite` 链（669 个 ite 节点）在任何跨界盒上走
  straddle-hull，`else` 支的 `−1`（出板填充值）注入 hull，lo 永远 ≤ −1，
  直到盒宽细到单板内（~2⁻⁹）乃至跨界守卫带 2·2⁻⁴⁰ 以下；引擎"最宽维优先"
  在 x2([3,34]) 与 x1([1,1.26]) 间交替下沉，DFS 先钻 k→34 角谷。
- 日志洪泛机理：每节点打印叶盒的精确有理端点，二分深度 d 的分母 2^d 使行长
  线性于 d；DFS 在角谷连钻上万层 ⇒ 每行 KB 级 × 数十万节点 ⇒ 数十 GB。
  （精确字节账 UNRESOLVED，机制如述。）
- **判词：slab 路线 NO-GO**——不是数学错误，是"134 层条件嵌套 × 本引擎
  搜索策略"结构性不匹配；且即便闭合，产叶数 ~10⁵ 级，比直连 TM 证书
  （184 叶）大三个数量级，Lean 侧收益为负。slab 链唯一动机（绕开
  stage-A 失败）已被 §1.4 的精确定位取代。

### 1.4 真正的全局 blocker：**Lean stage-A plain-interval 丢失 h 反相关性**（与 slab 无关的最深根因）

直连路线 10:16 就已由 bb_arb CLOSED（47415 叶 plain / 184–185 叶 TM，证书在 w1 现场），
但 Lean stage-A（`FillParams` plain-interval 求值）111/184 叶 FAIL
（本车道 15:0x 重跑复现：`logs/stageA_sa2_hyb.err`，111 恒定于
N=12→128、out=−64→−100 全阶梯 ⇒ 非 trans 精度问题）。

最小判据：`scripts/repro_stagea_fail.py` + `scripts/probe_box.lean`。

- 失败段为**连续区间**：FAIL = 叶 73..183（全部 k_hi ≤ 23.344），
  PASS = 叶 0..72（全部 k_lo ≥ 23.344）。
- 单盒 enclosure 探针（box73，`h` 全宽 `[1,1.26]`, `k∈[22.859,23.344]`）：
  enclosure `[-0.3354, +1.4165]`，而真值域 `[+0.506, +0.599]`——
  **sound 无损，lo 虚降 0.84**。box72（k 宽减半）虚降减半至 0.415。
- 机理：目标 `G = 2π − 2k·arcsin(q(h)sin(π/k)) − 591/1000 + 331/10000·k − 506/1000·lfun(h)`
  中 arcsin 项随 h 增、lfun 项随 h 减（反相关）；plain-interval 对 h 全宽盒
  各项独立取 hull，宽度相加（lfun 项独占 0.506，arcsin 项经 2k 放大 ~0.43，
  再加 k 宽放大项）；真余量 min G ≈ 0.52，两线相交即 k ≈ 23.3 阈值。
- 对照：bb_arb 同叶靠 **TM（一阶 Taylor）**闭合（cert `TM closed=176/185`）——
  Arb 侧语义无损，纯 Lean 侧求值器没有 h 的一阶处理。
- 修复方向见 §5.4。

### 1.5 AGENTS §8 原版对照（HOL/Flyspeck 路线）

- 原版陈述：`reference/flyspeck/text_formalization/nonlinear/ineq.hl:1599`
  （`1965189142 a`，doc 给出 `reg(g(h),k) ≥ c0+c1·k+c2·L(h)`，`g(h)=arccos(h/2)−π/6`，
  `q(h)=cos(g(h))=h·√3/4+√(1−h²/4)/2`）——与引擎 prog 逐项吻合（253/500=0.506 等），
  **方向 = 目标函数严格正**（orig_op ">"，引擎证 prog>0）。
- 原版路线 = `break_case_exec.hl:665` 的 `simple_dest_ineq (Ineq.getexact …)`：
  Flyspeck 用同款分支定界 + 区间证书直证，**无 slab/envelope 路线**；
  `formal_tests/ineq_ids.hl:198` 记 `"1965189142 a" → 85`（85 个测试/叶）。
  ⇒ w1 的 slab 链是发明的新路线，非原版路线；原版路线在我们管线的对应物
  就是**直连 B&B 证书 + 逐叶检查**，即本车道建议的修复方向。

---

## 2. 死因链（时间线，全部有档案）

| 时刻 | 事件 | 证据 |
|------|------|------|
| 10:15–10:17 | 直连路线全闭合（plain/TM/hybrid 三版），证书落盘 | `logs/bbarb_1965189142a*.log`（CLOSED） |
| 10:24–10:40 | 8055810915 stage-A 首跑 83/83 全 FAIL → 修盒宽/√ 粒度 → 2/83 | `logs/stageA_8055810915*.err` |
| 11:23–11:38 | 1965a hybrid 化（sin 覆盖修复）→ stage-A 111/184 | `logs/stageA_1965a2.err`（本车道复现同值） |
| 12:01–12:09 | 8055810915 修复环：2 叶对分 → 85 叶 **0 FAIL（PASS）** | `params_r1.txt`（0 行 FAIL） |
| 12:22–12:55 | 1965a 修复环发散（1035→3287 盒，FAIL 率恒 ~75%） | `params_r2/r3/r4.err`（**UNRESOLVED**：其 params 行为 10 字段 2 变量格式，与 6 变量 case 不符，疑 chunk/cert 错位或另一次发射混入） |
| 13:48–13:53 | slab3/4/5 JSON 格式错（ite.else 空数组等） | `logs/bbarb_slab3-5.log` |
| 13:58 | slab6：**COUNTEREXAMPLE**（29 节点，即 §1.2 判定的假翻译代） | `logs/bbarb_slab6.log` |
| ~13:53–14:24 | slab/slab2 runaway 40.7GB+72GB（节点上限 300k/400k 仍在打） | `logs/*.TAIL-KEPT.log` |
| 14:26 | 重生成忠实版 slab json | `1965189142a_slab.json`（mtime）+ `slabgen.py` |
| 14:28 | slab7（现版）：400k 节点超限，57 未闭叶（含叶0 = x2∈[3,18.5]×h 全宽） | `logs/bbarb_slab7.log` |
| 14:40+ | w1 agent（`agent_48c76285`，后证实仍存活）继续写出主仓泄漏件 | 编排者续421/423 归档 |

**死因 = 三层叠加**：①把 stage-A 求值器精度形态问题误诊为"证书形态问题"，
转向 slab 链（南辕北辙）；②slab 第一代生成器有翻译 bug（被引擎反例正确拦截）；
③第二代忠实版撞上引擎搜索策略病态 + 无日志限流 → runaway。**引擎全程无错。**

---

## 3. 8055810915（WAZLDCD）G4 链活性验证（本车道实测）

岛协议编译链（`scripts/compile_chain.sh`，vm_stat 门 ≥200k 页，逐件硬超时，
日志 ≤50MB）：Base.lean（13KB）→ Shard1.lean（208KB，85 叶）→
glue（`evidence/C8055810915.lean`，含 `#print axioms C8055810915_pos`）。
**状态：按编排者分工已撤**（w1 报告其 glue 已编译过并实测
`#print axioms = [propext, Classical.choice, Quot.sound]`，本车道不重复）；
脚本与输入保留在快照 `scripts/`，随时可重放做独立复核
（本车道启动前已完成的静态核对：glue 引用名与 Base/Shard1 导出逐一匹配、
Shard1 `import ...Base`、covers 走 `BBTreeG.coversB_sound (by decide +kernel)`）。

w1 已完成且本车道核实的事实：
- cert `8055810915_fix2.cert.json` = 85 叶，bb_arb 全闭合（`logs/bbarb_8055810915_fix2.log` CLOSED，83→85 叶为修复环对分 2 个边界叶的合法拼接——拼接叶 `hit` 字段统一回 `"main"`，`repair_loop.py:L62`）；
- stage-A 85/85 PASS（`params_r1.txt`，12:09）；
- 盒加宽的 Lean 侧语义已在 glue 注释中声明：x2 简并点 `4` 加宽 ±2⁻⁴⁰（Dyadic.sqrtI e=0 基数粒度）、x1 上端 +1 ulp；
- `module_packineqa.lean`（w1 遗稿，快照 `evidence/`）已写好 `pka_waz_eval`/`pka_waz_mem`/`packIneqAWAZLDCD` 三件胶水（acs/arcsin/atn2 的实分析桥），只差 import 编译验证。

**剩余工作量评估**：编译验证（小时级）+ 胶水模块落库（patch 已具雏形）
+ `packIneqDefAIds` 接线波。无数学风险点。

---

## 4. 引擎/管线勘误（对账用）

1. **bb_arb 无任何 bug**——反例拦截、节点超限、TM 统计全部行为正确。
2. `emit_lean.py`/`FillParams` **sound**（probe 三盒 enclosure 全包含真域），
   但 plain-interval 对"单调反相关双项"表达式的 h 全宽叶系统性过宽——
   建议给 FillParams 结果加"建议 h 细分"提示，或在 stage-A 失败诊断里
   输出 lo 虚降分解（本次 probe 已给出模板）。
3. 修复环 `repair_loop.py` 的 r2–r4 发散 + params 10 字段格式异常
   **UNRESOLVED**——建议下一位使用前先核对 chunk 行字段数 = 6 变量 × 4。
4. `sinGen` 覆盖表 `[-1,1] ∪ [2.25,4.1]`（Trans.lean:1422 docstring）：
   hybridize.py 的 sin→cos|π/2−π/k| 改写是**必要且正确**的（否则 k∈[3,π)
   条带的 sinK 返回 none）；该修复已生效（probe 无 NONE）。

---

## 5. 建议（定稿，含与 w1 状态报告的一致/冲突点）

**与 w1 报告的分工对齐（编排者裁定）**：WAZLDCD glue 收尾归 w1（其
`#print axioms C8055810915_pos = [propext, Classical.choice, Quot.sound]`
已实测过），本车道不重复；BIEFJHU-a 归本车道。

### 5.1 五条件最终裁决词

- **G4 链（WAZLDCD）= 数学闭 + 求解器通**，剩 glue simp 收尾（w1 负责）。
  本车道独立核实：85 叶 cert 全闭（引擎 log CLOSED）、stage-A 85/85 PASS、
  glue 引用名与 Base/Shard1 导出逐一比对一致（Tree/Covers/Box/Expr）。
- **slab 路线（BIEFJHU-a）= 保活、降优先级**；判词：数学上 envelope 论证
  （q 单调 b²<3、lfun 反向、sinH 恒等）**成立且本车道已数值确认忠实版
  处处正**；13:58 的 COUNTEREXAMPLE 是**旧代生成器翻译 bug 的真拦截**
  （§1.2：反例叶忠实值 +0.948，引擎不可能对忠实 prog 证负），不赋"真反例"
  之名、也不赋"引擎误报"之名。**复活前提 = 换求解器形态**：w1 提出的
  精确端点（Dyadic）求解器，或 bb_arb 侧修 ite-guard 的 ball-rounding
  伪 straddle（见 5.2 冲突点②）。在此之前 slab 路线不得上量。
- 其余 3 条件零工作（§0 表）。

### 5.2 与 w1 报告的冲突点（以可复现命令 + 输出为准）

- **① frontier"冻结"机理**：w1 称"Arb ball 无法认证含精确 0 端点的符号 ⇒
  frontier 冻结"。**补充修正**：(a) bb_arb 的 ite 规则本身是精确端点感知的
  （`cond 球 lo>=0 → else`，bb_arb.c 求值语义节），纯"含 0 端点"不致误；
  若有伪 straddle，来源应是 ball 外圆整把 lo=0 推成 lo=−ε（5.2②）。
  (b) "冻结"并非叶不可闭：反例叶同款 frontier 叶单独作 case **45 节点即
  CLOSED**（本车道 leaf54 实验，命令与 log 在 `logs/`）。冻结形态来自
  **遍历路径**（DFS 在钉死边界射线上无限下沉 + 跨板 hull 注入 −1），
  不是"这 57 个叶永远闭不了"。
- **② slab7/8 1.6M 节点零进展**：与 w1 观测一致（本车道 5k 节点即同形态
  frontier）。机理归 UNRESOLVED：候选 = ball-rounding 伪 straddle 射线
  （w1 方向）或 −1 注入 × 维度交替下沉（本车道方向）；两者都指向同一
  修复面（守卫端点处理 / 精确端点求解器），不阻塞裁决。
- **③ 一致点**：stage-A plain-interval 失败 = 两侧共同确认
  （w1：plain 47k 叶证书 142/184 集中 k∈[4,7]；本车道：TM/hybrid 证书
  111/184 = 连续段 k ≤ 23.34，probe 定位到 h 反相关宽度虚增 ~0.5–0.9，
  sound 无损）。修复面也一致：h 细分（两侧都观测到 h-width 减半 →
  lo 虚降减半）或 Lean 侧 TM 检查器（schema-v3 `--hull`，注意 certtm 保留项）。
- **④ COUNTEREXAMPLE 定性差异**：w1 把 slab 反例归"求解器假象"；
  本车道证据链（§1.2）表明 13:58 代是**生成器翻译 bug**（与 w1 自认的
  8055810915"RPN 装配 bug（栈序/符号）"同类），**当前忠实版无任何反例**
  （slab7/8 均无 COUNTEREXAMPLE 输出）。这不改变"slab 数学可救"的结论，
  但排除了"引擎在忠实 prog 上误报反例"的担忧。

### 5.3 其余建议（维持原判）

- WAZLDCD：w1 收尾 glue 后按落库流程走闸（本车道编译链已撤，避免重复）。
- BIEFJHU-a 直连修复（若不走 slab 复活）：h/k 细分重发证书，或 schema-v3
  `--hull`（certtm 协调）。
- 日志纪律：bb_arb 长跑 `--max-nodes` 小步 + 限流（5000 节点/12KB 模板）。
- 修复环 r2–r4 的 10 字段 params 异常（§4.3）UNRESOLVED，用前先核对。

---

## REPRODUCE（一行版）

```bash
# 反例判据（无外部依赖）
python3 -I ~/c17_backup/lane_snapshots/packineqa-w2/scripts/repro_cex_min.py
# stage-A 失败判据（需先重跑 driver，见下）
cd <repo>/lean && nice -n 19 lake env lean --run \
  ~/c17_backup/lane_snapshots/packineqa-w2/scripts/probe_box.lean   # 单盒 enclosure
python3 -I ~/c17_backup/lane_snapshots/packineqa-w2/scripts/repro_stagea_fail.py
# 8055810915 链编译（vm_stat 门 + 岛协议）
zsh ~/c17_backup/lane_snapshots/packineqa-w2/scripts/compile_chain.sh
```

——所有数字均可由上述命令重放；与本文件冲突时以命令输出为准。
