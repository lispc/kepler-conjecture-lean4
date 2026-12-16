# DELIVERY — qitnpea-hol-replay-w1（收线版 2026-11-26）

## 0. 状态与判词

**PARTIAL + OVER-BAND**（AGENTS §7.3：D1 62.2×、D3 25.1×、D5 投影 ≫2×，
均 >2×；设计无效，只能用户明批；本车道无此授权，依「单调不恶化/转差即停」收线）。

- **规格恢复：完成**（全部持久化字段，file:line 在案，SPEC.md）。
- **外部 Taylor pass/glue 复刻：完成**（bb_arb 同盒闭合 14,676–19,234 叶，
  同策略：最宽维精确中点二分 + Taylor 模型 pass + disjunct 按序）。
- **Lean 内核覆盖：0**（无叶判定、无覆盖树、无 case 级 `#print axioms`；
  唯一内核机器证据 = HullTreeD 模块编译 RC=0，其 soundness 定理 typecheck）。
- 不判原命题为假；不判 HOL 路线 NO-GO；不把外部搜索树写成内核覆盖；
  不把 leaf0 stage-A 输出写成内核证据（其参数行实测截断，不可用）。

## 1. 规格恢复（1/8 case 选定）

- 选定：**azure 13031,(prep-QITNPEA1 1 2 9063653052 A split(0/4),0)**。
- 恢复字段：case id、原盒（x 空间逐字）、命题形（f1<0 ∨ f2<0 逐字）、
  case 级分裂树、pp 策略（入口 6/自适应 1..6）、eps=1e-10、max_depth=200、
  max_width=1e-10、pass/glue 计数（309/308）、Time（1003.303690 s）、
  Hash（15390ab99c08fba4ccca0e051fb37bc6）、8 case 合计（2,948/2,947，
  Time 9,083.626115 s）。出处汇总 SPEC.md §1-§6。
- UNRESOLVED：原运行内部逐节点 pp/glue 树（与 qitnpea1-fat1-hol8-w1 同结论）。

## 2. 盒与陈述转录

- 真盒 → 2^-30 外向 dyadic 超集 `out/case_13031_tight.json`（端点推导 SPEC §7；
  hminus 槽 = repo 夹 [1.23175,1.23176]，prog 不引用 var0，已核）。
- RPN prog（emit_rpn 自检通过）：ops=20764、ite=54、disj=1、sqrt=1625、
  div=285、trans=241。
- 真值导航：根中点 g2=+0.211；6^6 浮点网格 min g1=0.0529、min g2=0.0202，
  两支全格为正 —— 数值易、严谨界难（差分锚点）。

## 3. 复刻施工（外部 → 内核件 → 发射器）

1. bb_arb（FLINT，编译本车道 gcc 构建）--tm --ite-hull2 同盒闭合：**19,234
   叶 / 38,467 节点**；--tm-tight 15,535；--tm-tight --gsplit2 14,676；
   g2-only 14,676（cert 经 reconstruct 验证为完备划分）。全部 hit=tm。
   证书：out/case_13031*.cert.json。
2. 新内核件 `src/lean/Kepler/Interval/HullTreeD.lean`（6,699 B）：disjunctive
   hull-TM 覆盖树（posLeaf=checkPosTMHull + varLtLeaf + node；coversB 单
   decide；sound=∃ g ∈ goals, g.eval ρ）。零 sorry/axiom/native_decide。
   编译 RC=0（4.6 s，peak RSS 831 MB，olean 270,704 B，入岛池）。
3. 发射器 `pipeline/emit_hulld.py`（10,211 B；stage-A 探针驱动 + stage-B
   内核模块，复用 emit_lean 的 RPN/reconstruct/sample_leaves/box_lit）。

## 4. 内核验证尝试与卡点（诚实记录）

- stage-A 驱动编译 OK（32 s，olean 1.1 MB）。`lean --run` 解释执行：
  init ~13 min 后逐叶 ~数分钟（20k-op 表达式 + 1,625 sqrt 节点 dyadic TM
  求值）；两次长运行均被平台/资源杀（SIGTERM，RC=143）。
- 唯一完成的叶判定：leaf0 = **PASS 0**（主 γ4 支，rung (128,−80)），但其
  40,960 B 参数行末字节实测截断（tail：…198545333639 截断），**不可用**。
- 由此：**0 条内核叶判定、0 覆盖树、0 case 级公理输出**。stage-B 从未发射。
- stage-B 单叶 decide 成本：UNRESOLVED（无机器证据，不预支）。

## 5. 已覆盖 / 未覆盖 / PAUSE_COST

已覆盖：
- 8 case 全部持久化规格（含选定 case 全字段）；
- 选定 case 的同策略外部 Taylor pass/glue 闭合（14,676–19,234 叶，四组
  旗标，证书可重建树）；
- 差分诊断（§7）：首个发散通道 = error/依赖结构（前向 AD 无 CSE vs HOL
  中心点求值+共享子式），非 value、非 cover；
- 内核件 + 发射器（编译级可用，未实例化）。

未覆盖：
- case 13031 全盒内核覆盖（需 14,676–19,234 叶 × (探针+decide)）；
- 其余 7 case、1_1_2 整体、Assembly 接线（本来就不在授权内）。

PAUSE_COST（资源/平台，非数学）：探针两次被杀（880 s/600 s 工具时限）+
 init 13 min/次；解释探针量产需 ~19k × 数分钟 ≈ 人日级 —— 停。

## 6. 同盒差分（§8 五步摘要）

1. 三方同盒：HOL 309 pass（原版）；bb_arb 19,234 叶（我方）；真值网格
   两支为正（真值）。
2. 通道分解：value 一致（正）；first/second 表示不同构（HOL 二阶+中心点
   +CSE vs 一阶组合 err）；error/依赖 = 首个发散通道；cover 两侧均完备。
3. 解释：HOL 对 f、∇f 在中心点做共享子式区间求值（m_taylor.hl:90
   find_and_replace_all），ddf 盒上，界宽 ~O(w²) 且紧；我方前向 AD 组合
   模型在 20k-op DAG 上区间依赖放大（133 atan、195 div 链）+ 88,051 次
   ite guard 跨 0 hull 合成。叶宽中位 0.13–0.24 ⇒ 线性 ~1.6× ⇒ 体积 ~62×，
   与 19,234/309 吻合。
4. 根因修复 = 表示级（严格原版叶模型，见 PARITY_CARD 修复方向 1），
   非细分/调参可消；--tm-tight/--gsplit2 仅 19%↓/6%↓（已测，转差不恶化即停）。
5. 残余细分：不适用（未修根因前不深究）。

## 7. 边界与合规

- 主仓 tracked/.lake/toolchain 只读，零 commit/push；无新 subagent；
  无 axiom/sorry/admit/native_decide/skipKernelTC 新增；未动 Assembly/585/农场。
- 每车道 ≤1 Lean、三槽/nice/PPID 检查执行；复制式岛池 0 symlink。
- 产物全量入快照（含证书/日志/源/脚本），SHA256SUMS 自验。

## 8. 交付物清单

- SPEC.md / STATUS.md / Evidence.md / PARITY_CARD.md / DELIVERY.md（本文件）
- src/lean/Kepler/Interval/HullTreeD.lean；pipeline/emit_hulld.py；
  lane_compile.sh / lane_run.sh / probe_runner.sh
- out/：case_13031_tight.json、case_13031_g2only.json、case_split_0_4_prep2.json、
  case_13031.cert.json、case_13031_tight2.cert.json、case_13031_g2.cert.json、
  stageA3.lean、probeA.lean、params12.txt（截断）、params_leaf0.txt（截断）
- logs/：bb_13031.log、bb_g2.log、hulltreed_build.log、probeA_compile.log、
  stageA3.log（probeA_run/stageA12/probe3 空日志保留）
- SHA256SUMS（全量，shasum -c 自验）
