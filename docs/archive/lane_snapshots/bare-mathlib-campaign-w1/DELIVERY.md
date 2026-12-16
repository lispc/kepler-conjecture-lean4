# Lane `bare-mathlib-campaign-w1` — DELIVERY

**日期**：2026-12-01
**工具链**：Lean 4.32.2（`.lake-432` 池；复制式 island，0 symlink）
**信任**：全程零新增 `axiom`/`sorry`/`admit`/`native_decide`；`#print axioms` 18 探针全
[propext] ∪ 标准三（Evidence.md §4）；主仓 tracked 零改动（`git status --porcelain` 空）。
**patch**：`patch.diff` = **46 文件，+1,040/−41，仅 import 行**（零陈述/零证明体改动），
`git apply --check` PASS（编排者终验后落库）。

## 一句话结论

41 件裸 `import Mathlib`/`Mathlib.Tactic` 共享模块战役完成：池内 39/41 复编 rc=0
（模块 RSS 普遍 −45%至−55%，如 Statement 5.65→2.70 GB、ListKit 5.63→2.51 GB、
PackingAuto18 7.11→4.26 GB）；另 2 件（`PackingAuto21.Part02` + 其下游
`PackingAuto21`）为**上游预存破损**（Part02 在全伞下同样编译失败，
`lintegral_add_compl` 签名漂移——非本战役引入），slim patch 保留待上游修复；
5 件链上静默依赖件以 import-only 修复一并入 patch。叶地板下降被同一上游件
残挡（旧 olean 记录全伞 import），源图投影 C549 闭包 8,933→3,307（−63%）
待其修复后兑现。

## 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 46 文件 import-only：41 件 campaign（40 裸伞 + SignCert 伞）+ 5 件链上静默依赖修复（LuneVolume/SolidAngle/EulerSimplexGeom/IneqClosureDefs/MatanDDNegTransport） |
| `Evidence.md` | 全部实测数字、逐件 A/B、修复轮台账、axioms、上游破损判定 |
| `analysis/ab_table.tsv` | 41 件逐件 基线/ slim 墙钟+RSS 对照 |
| `analysis/fix_log.md` | 修复轮台账（每件缺什么宿主、怎么定位） |
| `analysis/PHASE0_NOTES.md` | Phase 0 清单勘误 + 解析器修正 + pin 事实 |
| `analysis/landing_risk.md` + `landing_risk_exposed.tsv` | 链外 116 件静默依赖上界 + 落库协议 |
| `analysis/{graph_report,consume_report}.txt`, `slim_plan.tsv`, 脚本 | Phase 0 全套（可复算） |
| `logs/*.tsv`, `logs/*.time`, `logs/*.out` | 全部编译台账（基线 48 行 / 4 批 / 修复轮 / 终局链 98 / 终测） |
| `SHA256SUMS` | 交付物校验 |

## 核心数字（同池 A/B 配对；墙钟受多车道争用膨胀，RSS 为可靠主指标）

- **模块 RSS**：典型 cert 件 5.5-6.5 GB → **2.4-3.5 GB**（−45%至−55%）；
  大件 PackingAuto18 7.11→4.26 GB、PackingAuto20 6.19→3.50 GB、LocalAuto1
  6.21→3.39 GB；超大件 Part01 14.67→15.33 GB（±4%，elaboration 主导）。
- **模块墙钟**（方向性一致，争用噪声大）：PackingAuto18 153.7→103.7 s、
  PackingAuto13 448.8→330.2 s、PackingAuto20 136.8→100.9 s、Statement 14.6→2.9 s、
  SectorArea 6.4→2.8 s、SignCert 3.1→2.1 s。
- **叶/地板金丝雀全零回归**：C549 叶 RSS 6.77→6.75 GB、LP 叶 2.55 GB 持平、
  地板探针 5.56 GB 持平；地板下降被上游破损件残挡（Evidence §5）。
- **axioms**：13 件 campaign 代表声明 + C549/LP/wt0 闸 = 全标准三/propext，零债。

## 陈述/信任不变证据

- patch 只动 `^import` 行（41 行删除全部为 `import Mathlib`/`import Mathlib.Tactic`；
  1,040 行插入全部为 `import <具体件>`；另有 2 行空行）。零陈述/零证明体改动。
- 池内复编 rc=0 的 39+5 件与 18 条 `#print axioms` 探针（§4）。

## 勘误与移交

1. **前车道清单勘误**：41 件清单含 2 个 Mathlib 侧假阳性（注释里的 `import Mathlib`）；
   本战役 actionable = 39（三链共享）+ LocalAuto1（T11 链）+ SignCert（工单点名）。
2. **上游 BLOCKED**：`PackingAuto21.Part02` 在 HEAD 全伞下同样编译失败
   （`lintegral_add_compl` 签名漂移）——需改证明体，走 SF/DEF-FIX 裁定；
   其下游 `PackingAuto21` 连带无法复编。两件 slim patch 已在 diff 中，上游修复后生效。
3. **落库协议**：见 `analysis/landing_risk.md`（链外 116 件静默依赖上界清单 +
   逐件 1 行宿主 import 的修复协议）。
4. **后续战役**（可选）：全库另有 ~140 件裸 `import Mathlib`（Interval Cert*、
   LP/Cert、Nli/Kernels 等，不在本战役三链上），方法同本车道。
