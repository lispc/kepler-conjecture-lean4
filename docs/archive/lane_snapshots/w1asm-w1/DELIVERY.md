# DELIVERY — w1asm-w1

车道：队列 §2 第 11 项 W1 银行·装配波（等窗施工图 + 高置信片草案）。
基点：任务书基线 `8a66cf8a`（勘察实读于 `c155edd5`，只读）。硬约束遵守：
主仓 tracked 文件零写入、零构建零锁、shell 仅 grep/rg/ls/wc/sed -n/awk +
git 只读；全部产出在本快照目录。

## 交付清单

| 文件 | 内容 |
|---|---|
| `w1asm-blueprint.md` | A：波 1 全量施工图 22 节（每件：目标陈述 Lean/HOL 锚 + 模板函数 + 实例化参数表 + 前置缺口 + 预估行数 + 风险级）；C：黄/红滑波判据（对照 bola1 波 2/3 与 FIX 线）+ ZITHLQN→EAPGLE 单点依赖链 + mnt11 单点门汇总；附 3 条对上游报告的差异记档 |
| `drafts/SetEqDiagStab5I1.lean` | SET_EQ_DIAG_STAB_5I1 完整草案（6I1 镜像三段式，逐行可追） |
| `drafts/SetEqDiagStab5I2.lean` | SET_EQ_DIAG_STAB_5I2 完整草案（与草案 1 逐段同构，数值差异 sqrt8） |
| `drafts/SetEqDiagStab5M1.lean` | SET_EQ_DIAG_STAB_5M1 完整草案（三目标五槽位版，HOL OTMTOTJ.hl:1395 逐槽镜像） |
| `drafts/LkgrquiAqiclxaFunouyh.lean` | LKGRQUI（HOL 忠实形装配）→ AQICLXA / FUNOUYH（FZIOTEF 代数）装配件草案 |
| `PROGRESS.md` | 两轮进度快照 |

## 绿/黄/红计数（22 节）

- **绿 7**：AQICLXA、FUNOUYH、SET_EQ_DIAG_STAB_5I1、5I2、BKOSSGE、EAPGLE、
  LA22 is_scs trio。
- **黄 11**：LKGRQUI（FIX 后）、SET_EQ_DIAG_STAB_5M1、HIJQAHA（6 件份额）、
  FEKTYIY、WKEIDFT、JLXFDMJ（形状半）、ASSWPOW、PPBTYDQ、PQCSXWG1、
  LFLACKU、ZITHLQN。
- **红 4**：OTMTOTJ1-4 本体（R 半已由 5I1/5I2/5M1 三件承接；本体被
  BERAK×4 的 mnt11 前提门死，滑波 3）。

## 草案风险总述（≤3 句）

四件草案均未编译、文件头各带一行风险：5I1/5I2 是 6I1 已证母版的逐字数值
实例化，唯一上游缺口为同波 WKEIDFT_concl，另各有 1-2 处 simp 决策步以
EXPECT 注记明示未离线验证；5M1 的 YXIONXL2/OPP_IS_SCS 迁移件与 LKGRQUI 草案
的 QKNVMLB1/3 叶为可见 sorry 占位，缺口归属逐条具名，未静默硬凑。草案中新
发现 LKGRQUI 注册表陈述缺前提（对照 HOL 原形不可证），已按 STATEMENT-FIX
流程标注并改证忠实形。
