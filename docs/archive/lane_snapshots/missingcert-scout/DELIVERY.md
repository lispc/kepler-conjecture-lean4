# DELIVERY — 车道 missingcert-scout

2026-10-27。基线 `1bd6a3fd`。**只查不发已执行到底：bb_arb / emit_lean(gen-11)
/ emit_rpn 全程未运行；主仓零写**（python3 仅只读解析 + 车道本地合成）。

## 一览

| 项 | 结论 |
|---|---|
| 工具链就绪度 | **能直接跑（需 3 分钟自举）**：bb_arb 源在主仓 `pipeline/interval/bb_arb.c`（现役 HEAD，含 spbug2 修复），flint 3.6.0 配方实测可行；旧二进制 /tmp 已灭，按 RUNBOOK §A0 重编。emit_rpn（case 层）与 emit_lean gen-11（发射层）均为主仓 tracked 现役版，var_lt 修复已入库（39251711） |
| 22 条缺失根因 | `out/ineqs_ast.json` 从未含两族 idv（ineq.hl 的 OCaml `make_F4`/`add_QITNPEA1` 循环未被 parse_ineq 抽取）——不是「证书丢了」，是 case 层从未生成 |
| 生成逻辑结论 | **通路 A（推荐）**：车道已合成直配 AST（`ineqs_tmpl_ast.json`，22 记录，过 PA21 机器锚自检），emit_rpn 一条命令出 case；**通路 B（兜底）**：`out/ineqs_prep_ast.json` 已含两族 prep 剖分件 186 条（ZTGIJCF4×162 + QITNPEA1×24），case 层零新代码，但 bank 桥需移植 merge_ineq.hl（无库内先例，数学胶水重） |
| 复核器 | `exact_recheck.py` 全新重建并双向验证（好证书 1/1 PASS；spbug2 历史证书 0/46 FAIL，与 nli-b-toolchain 独立结论一致） |

## 交付物清单（本目录）

- `TASK.md`（任务书）、`PROGRESS.md`（过程快照）
- `EMISSION-RUNBOOK.md` —— 9-20 纪律头部 + 两族命令序列 + 校验 + 回滚 + 量级 + 风险
- `case-format.md` —— case/cert/模块三格式逐字段解剖 + 两族参数锚（含 dyadic 端点词典）
- `gen_tmpl_ast.py` —— 直配通路 AST 合成器（含 PA21 锚自检；已运行，产物见下）
- `ineqs_tmpl_ast.json` —— 22 条合成记录（emit_rpn `--ineqs` 直用）
- `exact_recheck.py` —— 精确有理复核器（Fraction 栈机 + atan 级数/Machin）

## 工具链就绪度

- **bb_arb（求解）**：源 tracked、配方验证过（nli-b-toolchain 全链 E2E）；
  本机无现存二进制 → 需 §A0 两条 clang 命令重编（~1 min）。**能直接跑**。
- **emit_rpn（case 层）**：主仓现役；`--ineqs/--defs/--outdir` 覆盖面齐；
  自检内建。**能直接跑**（本车道未执行，纪律）。
- **emit_lean（gen-11 发射层）**：主仓现役（8f789c60：atan1K 默认 ON +
  kernel decide）；atan/sqrt 案两段式（Stage A → params → Stage B
  `--bbg --disj-gd`），rest 1 N2（78 叶）与 A2（2,775 分片）先例全链在库。
  **能直接跑**（本车道未执行）。
- **lake/构建锁/integrate_lane**：farm-runbook 固化流程原样适用。

## 两族发射量级（详见 RUNBOOK §D）

- **QITNPEA1 ×6**：7 维 case ~21k ops（同形对照案 2134082733 实测 20,940）；
  求解分钟–tens of min/案（Azure 同族 prep split 85–2,313 s 锚）；叶数未知，
  发射+构建百叶级 ≈1 h/案；胶水桥齐后 1.5–2.5 h/案。建议先发。
- **ZTGIJCF4 ×16**：同构，盒含 √8 角最多 4 维；64k→4M→20M 阶梯求解；
  16 条分 3 小批（farm B5）；全簇最重例外 1_1_1_1；校准首例 0_0_0_0
  （盒最窄、w=1、乘子恒 0）。
- 22 条全周期粗估：机器 = 校准 0.5–2 h + 批量求解数机时–1 天量级 +
  构建 1–3 个「百叶级～A2 量级」窗口；人工 = B3 首例 6–10 h + 后续
  1.5–2.5 h/案 ×21。

## 风险三条

1. **直配闭合性未知（最大不确定）**：Azure 原管线只解过 prep 剖分件，
   y-空间直配从未有人解过；ZTGIJCF4 的 √8 角盒可能重演 RQWUDDU 型
   切界层卡死（20M 不闭）。缓解：首两案校准定档 + 通路 B 按例兜底
   （case 层零成本，代价在 bank 桥）。
2. **合成 AST 语义漂移**：QITNPEA1 的 beta_bump_lb 删除、ZTGIJCF4 的
   条件乘子等模板细节若有转录出入，粘合在 evalReal 桥断裂。缓解：
   gen_tmpl_ast.py 已对 PA21 机器锚（example/rfl）逐锚自检；首件发射后
   人工对 bank 逐节点一遍。
3. **prep 通路 bank 桥无先例**：一旦某案必须转通路 B，x-空间 + 2h0 截断
   + β→beta_bumpA_y 近似的 Lean 桥（merge_ineq.hl:1813/:4796 移植）是
   新数学胶水，量级接近一个小车道——排程时给缓冲，勿按机械发射计。

## 残留小项（不阻塞排程）

- exact_recheck.py 的 atan 通道仅经多项式证书端到端验证（两族 main 支含
  atan）；首件 atan 证书复核时人工抽一叶对 bb_arb 日志。
- Azure 直配/prep 求解的叶数无本地记录（results 只有 hash+时间），
  叶数量级在首件发射后回填。
