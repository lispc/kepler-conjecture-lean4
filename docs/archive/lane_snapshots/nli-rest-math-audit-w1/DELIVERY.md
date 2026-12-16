# DELIVERY.md — nli-rest-math-audit-w1

日期：2026-11-16。任务：对 7 条剩余 MATH / MATH-FARM 债做真实余量 + 分支结构 +
路线排序审计（工单 §0–§4 逐条执行完毕）。

## 交付物

| 文件 | 说明 |
|---|---|
| `REST_MATH_AUDIT.tsv` | 7 行 × 12 列：debt/type/branches/margins_min/coverage/argmin/refined_minimax/route/est_lines/est_cpu_h/lean_ready_now |
| `REST_MATH_AUDIT.md` | 逐条分析（数值表、接缝、路线判词）、CONFIRM/ERRATA 表（§3）、排产建议（§4） |
| `EVIDENCE.md` | 标定 pin、数据文件索引、VERIFIED/ESTIMATE 分界、ENGINE 外推口径、复现命令、局限 |
| `STATUS.md` | 车道状态一行账 |
| `scripts/` | `restcore.py`（x-空间三后端评测器）、`calibrate.py`（12 pin）、`audit_farm.py`（债 1–3）、`audit_iyou.py`（债 4）、`audit_rqw.py`（债 5）、`audit_c3.py`（债 6–7） |
| `logs/` | `calibrate.log`、`audit_*.log`、`farm_*.json` ×3、`iyou.json`、`rqw.json`、`c3.json` |

## 一句话结论（逐条路线判词）

1. **nliRestFHBVYXZa**：ENGINE（两支 `γ4>0 ∨ η126²<1.34²` 即足，rad2 支冗余；
   minimax +7.68e−3；ESTIMATE 80–260 叶 / 1.4–4.4 CPU·h；两支归约引理现在可写）。
2. **nliRestFHBVYXZv2a**：ENGINE（同上，接缝最紧 +2.12e−3；100–300 叶 / 1.7–5.0 CPU·h）。
3. **nliRestQITNPEA5400790175a**：ENGINE（两支 `γ4/2+β_lb>0.0057 ∨ η126²<1.34²`；
   主支 min −7.2693e−3 在**双**折点角 y=(2.52,2,2,2.52,2,2)；+4.12e−3；100–280 叶 / 1.7–4.7 CPU·h）。
4. **nliTskIYOUOBFsharpv2**：MATH-REDUCE（hybrid）——归约已在树，hmono 四轴
   +0.13110 / h2d 三件套（条带 ∂/∂y4≥+0.15、底边线性下桥 1.358e−5·(√8−y1)、上方区域
   1.76e−3）；1–1.5k 行 + ≤1.4 CPU·h。
5. **nliRestRQWUDDU**：ENGINE primary（minimax +2.155e−3 三支等振，ERRATA triage 0.00474；
   200–800 叶 / 3.5–13 CPU·h）；MATH-REDUCE 备选高风险（1.5–2.5k 行）。
6. **nliCell3QZECFICwt0sqrt8**：MATH-REDUCE——三轴导数全正（+0.00500/+0.00591/+0.00591），
   NliBanks12 拼接；400–800 行 / 0 CPU·h（ENGINE 兜底 0.5–2 h）。
7. **nliCell3QZECFICwt0corner**：MATH-REDUCE（最便宜）——三轴导数全正 +0.017585 且
   matan 全程正支（无需拼接）；300–500 行 / ~1 周 / 0 CPU·h / 零引擎依赖。

## 排序与前 3 推荐工单

性价比序：**wt0corner > wt0sqrt8 > IYOUOBFsharpv2 > FHBVYXZa > QITNPEA5400790175a >
FHBVYXZv2a > RQWUDDU**。

前 3：① `cell3-corner-mono-w1` ② `cell3-sqrt8-mono-w1` ③ `iyou-sharpv2-slots-w1`
（全部 −1 sorry、纯 MATH、不占 kernel 波）；ENGINE 波等 CertTM2 Gate-0 后按上序吃
4 条 MATH-FARM/名义 MATH。

## 纪律声明

纯 Python（零 lean）；未触碰 `/tmp/lean_global_lock`；主仓 tracked 零改动；
未 commit/push；`nice -n 19`、并发 1；无伪造：所有盒级数字标 ESTIMATE、
区间 enclosure 标 VERIFIED（EVIDENCE §3 分界表）。
