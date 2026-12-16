# DELIVERY — w0prep-w1（W0 桌审静态预分析）

- 车道：w0prep-w1 ｜ 基线：`c200dac9`（2026-10-28 09:37:33 +0800）
- 快照目录：`~/c17_backup/lane_snapshots/w0prep-w1/`
- 硬约束：主仓 tracked 文件零写入；零构建零锁（探针与 run_w0.sh 只生成、
  未运行，仅 `bash -n` 语法检查）；shell 仅 grep/rg/ls/wc/sed -n/awk +
  git 只读。

## 交付清单

| 文件 | 状态 | 内容 |
|---|---|---|
| `w0-wire-inventory.tsv` | 完成，62 行 | {name, wire 锚(LocalConcl.lean:行), 孪生锚(文件:行), 预测, 污染源/依据}；名字与 LocalConcl.lean 尾部 debt ledger 62/62 diff 通过 |
| `w0probe.lean` | 备跑，未运行 | `import Kepler.Text.LocalConcl` + 62 行 `#print axioms Kepler.Text.<name>_discharged`（全限定名，namespace 从实文核实；ledger 序）；头注含用法、预期输出格式、判读金标准 |
| `run_w0.sh` | 备跑，未运行 | 窗口期一键：`cd lean && lake env lean w0probe.lean` → 规范化 `w0-result.tsv` → 与预测表 join 产出 `w0-diff.txt`（MISMATCH=翻案清单）；`bash -n` 通过 |
| `w0-preanalysis.md` | 完成 | 方法说明（引用闭包静态追踪 + 判据 + 深度）、两张条件账、与 bola1「立减 5+」对账、风险 |
| `PROGRESS.md` | 完成 | 进度快照 |

## 预测分布

- **CLEAN 7**：YXIONXL3、EYYPQDW、EYYPQDW2、EYYPQDW3、unadorned_MMs、
  HXHYTIJ、DRNDRDV
- **TAINTED 55**：其余全部（含 CNICGSF1-5——bola1「立减 5」的五条，
  静态实锤其 taint 来自仍 sorried 的 LA18 slice 巨件五件 + LA1 本体
  `YXIONXL3_concl`）
- **UNKNOWN 0**

## 一句话风险

静态追踪只下探约两层而非编译器级 axiom 闭包，CLEAN 7 条存在被实测翻案
成 TAINTED 的残差（反之 TAINTED 55 条锚点高置信）——以窗口期
`run_w0.sh` 产出的 `w0-diff.txt` MISMATCH 清单为最终修订依据。

## 给编排者的三个决策点

1. **立减 5 延后**：bola1 §7/§8 预期的 CNICGSF1-5 直源立减在 W0 不发生
   （预测立减 0）；解锁件 = 波 1 的 LKGRQUI slice 五件 + `YXIONXL3_concl`
   本体灌证，建议把「立减 5」改记到波 1 的闸上。
2. **W0 可裁项**：MXQTIED、YRTAFYH 两条 WIRE 虽预测 TAINTED，但 LA1 本体
   已证——W0 时可决定 e2e 行是否改道本体出口（需本体侧 axiom 审计）。
3. **探针成本**：窗口期一分钟级（单文件 62 行 #print axioms），建议随
   最近的编译窗顺跑，产物 `w0-result.tsv`/`w0-diff.txt` 直接回填本目录。
