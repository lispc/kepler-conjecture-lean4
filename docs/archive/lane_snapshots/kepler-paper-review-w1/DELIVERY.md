# DELIVERY — kepler-paper-review-w1

车道：`kepler-paper-review-w1`（零 Lean 研究车道，2026-12-05）
交付：`PAPER-REVIEW-zh.md`（中文，6,788 汉字；4 节：论文元信息、摘要要点、模块族对照、结论）
证据：`Evidence.md`（论文页码索引 + repo `file:line` + 统计 + 零 Lean/零改动证据）
快照：`~/c17_backup/lane_snapshots/kepler-paper-review-w1/`（0 symlink）

## 读的版本

- 主读：*A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi **5** (2017), e2, **29 页**, DOI `10.1017/fmp.2017.1`。Cambridge PDF 直连 403，经 `r.jina.ai` 取得 29 页文本（`kepler-fmp-2017.md`）。
- 交叉核对：`arXiv:1501.02155v1`，2015-01-09，**21 页** PDF（`kepler-v1.pdf`）；arXiv 只有 v1。
- 本地备用：`reference/flyspeck/downloads/DenseSpherePackings.pdf`、`FormalVerifier.pdf`（未作主读本）。

## 最值得先做的 5 条（按优先级）

1. **T2 精度阶梯直方图（零 Lean，P0）**：论文 §5（p.15）明确说 informal search 会找“每个计算所需的最小精度”；我们 f2/Taylor 叶固定 2^-256。先统计每叶闭合所需精度档（2^-32/64/96/128/256）与 op 数；判据 ≥60% 叶 ≤2^-96 且 op 数同量级，再发 Lean A/B。最贴论文、成本最低、不触碰信任。

2. **T1 跨证书字面量表（先 1 叶探针，P0）**：论文 §5（p.14）的 Taylor 例子强调“昂贵的 arctan 只求值一次”；把 atan/sqrt 固定网格值做成一次内核验证的 `List` 表，叶内查表 + 单调插值。与已否的 box memo/`let` 项共享不同；表用 `List` 不用 `Array`。判据：同一声明标准三、零 sorryAx、wall ≤0.7× 基线。

3. **T4 锥组合零 Lean 覆盖率审计（P1）**：对 RIBCYXU 9 析取、WKGUESB 5 析取，用 LP 找 `a_i≥0` 使 `Σa_i f_i<0`；判据 ≥30% 箱可由单条组合式闭且 op 数 ≤1.3×。服务 Ox 107/42 债，不重开 mono 树。

4. **LP 按论文 §9 收线（P1）**：论文 43,078 个 LP 15 h（p.24）；我们 42,889/42,889、46.5 CPU·h，但 `lpArchiveCertificatesDebt` 仍是 1 hLP、42,889 bound 叶未接线。优先 M-05 全量 + `LpCoverBridge` + 全族语义；报告 D5 时把“46.5 CPU·h 局部”与“750–1,250 CPU·h 全链”分开，注明硬件/生成口径。

5. **把论文 §10 审计变成 CI/流程（P2）**：archive 主文件 hash + Lean/Python/AFP 三方指纹（防 18,762 vs 19,715 类漂移）；`Final` 的 `#print axioms` 集合与 585 manifest 逐项对账；退役 `Statement.lean` 重复占位、只保留一个根陈述。不改数学，是“证对定理、信任可见”的最低成本保障。

## 边界

- 不重开：mono/AA/5 节点树、DAG 改写、CSE、Hessian 一阶+界、packed 算术微优化、算术后端 −30%、E2/E3、Variant A、把 585 拉进内核全量重放、W2 合并 585→K+5。
- 已标 `UNRESOLVED`：论文 archive 18,762 vs 本仓 19,715 的逐图差异；期刊版 PDF 本体未保存（只有 29 页代理文本）。
- 已标 `ESTIMATE`：LP 46.5 CPU·h vs 论文 15 h 的 ~3.1×，口径不完全同。
- 零 Lean：未运行 `lean`/`lake`/`lake build`/`auto_gate.sh`/地图仪器；主仓 `git status --porcelain` 为空（HEAD `d1fc3081b`）。
