# DELIVERY — kepler-citation-survey-w1

**车道**：`kepler-citation-survey-w1`（2026-12-04 编排者派发）
**性质**：零 Lean、零 lake、零计算；主仓 `git status` 无改动；仅联网检索 + 写快照。
**主交付**：`SURVEY-KEPLER-CITATIONS.md`（约 380 行）。

## 产出清单

| 路径 | 内容 |
|---|---|
| `SURVEY-KEPLER-CITATIONS.md` | 主报告：5 条结论先行 / 69 条引用清单（分 6 组，13 条 ✓ 标注真实引用 Flyspeck）/ 7 条可迁移思路 / 5 个实验提案 / 12 条别重复清单 / 可信度声明 |
| `raw/openalex_citing_kepler_main.json` | OpenAlex `cites:W1825294361` 全量 455 条（含 abstract 倒排索引） |
| `raw/s2_citations.json` | Semantic Scholar 574 条引用，含 `contexts` / `isInfluential` |
| `raw/openalex_topic_searches.json` | 20 组主题检索 × 40 条 |
| `raw/openalex_topic_searches2.json` | 第二批 20 组主题检索 × 25 条 |
| `raw/selected_works_full.json` | 76 件候选的完整元数据 + 摘要 |
| `raw/openalex_kepler.json` | 本体元数据（W1825294361） |
| `raw/selected_ids.json` | 选件 OpenAlex id 列表 |
| `raw/weil.json` | Weil positivity 两件的摘要（LeanCert 案例） |
| `scripts/fetch_openalex.py` | 可复跑的引用图抓取（page 分页；记录 cursor 需 key 的坑） |
| `scripts/fetch_s2_citations.py` | 可复跑的 S2 抓取（429 退避） |
| `scripts/topic_search.py` | 20 组主题检索脚本 |

## 三条最重要结论

1. **文献里不存在"kernel-only 比 `decide +kernel` 更快的已验证区间检查器"**。Lean 4 的
   LeanCert 同样把 `native_decide` 设默认；唯一的 kernel 级提速（Candle/HOL4 ≈10×）需要改内核。
   ⇒ per-op 微优化不是主战场，与"whnf 归约步数主导"的实测一致。
2. **最强可迁移机制 = 内核验证的参考表（table）**：Erdős–Mollin–Walsh 10^14 在 Lean 4 纯内核
   下实测 **23.8×** 端到端（46 CPU·h、3,524 证书、峰值 7.9 GB）；Hales 2024 回顾也把
   "inverse trig/transcendental 查表"列为未做项。映射到我们 = atan/sqrt 网格表 + 二阶导界表。
3. **减叶的最大杠杆仍是包络紧度**：我们自己的实测（TaylorCert ε_H≤13 ⇒ 100 叶族 ≈0.021 CPU·h）
   已指出 100× 空间；文献三条独立证据（Bernstein 二次收敛 / Chebyshev 比 Taylor 紧 /
   极大点中心展开）正好打这个缺口，且**零 Lean 可测**。

## 最值得先做的两个实验（均零 Lean）

- **E1 精度阶梯直方图**：统计每个叶闭合所需最小精度档（2^-32…2^-256）。判据：≥60% 叶在
  ≤2^-96 闭合 ⇒ 分段精度立项，预期 ≥1.8× 平均 per-leaf。成本数小时。
- **E2 包络烘焙赛（333 箱）**：现状 Taylor-2 vs 极大点中心 vs Bernstein(2,4) vs Chebyshev-2，
  比 (叶数, ε_H, op/叶)。判据：ε_H≤13 且 op/叶≤1.5× ⇒ 进 Lean 发射。

## 边界与免责

- 2026 年单作者 preprint（PBLean、K_8、matrix-mult 等）未见同行评审，仅作线索。
- LeanCert 主干已升 4.36.0，4.32.2 仅有旧 bench 基线；复用需 pin 兼容 rev（未验证具体 rev）。
- LeanCert `Li2` 轻接口含 2 处 allowlist 占位（`sorry`），复用须自跑 `#print axioms`。
- 报告中 T1/T2/T4 的预期倍数是估算，均标 UNVERIFIED，必须以 §3 探针判据替换。
- S2 `contexts` 覆盖不全，故"谁引用 Flyspeck 做什么"的统计是下界。

## 复核

- 0 symlink（见 `SHA256SUMS` 生成前的 `find -type l` 检查，结果 0）。
- `SHA256SUMS` 覆盖除自身外全部文件；可用 `shasum -a 256 -c SHA256SUMS` 校验。
